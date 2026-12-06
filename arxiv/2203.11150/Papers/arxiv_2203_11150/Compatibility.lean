module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelu I. Pasa, "On the growth rates for a
   three-layer flow in porous media", arXiv:2203.11150, https://arxiv.org/abs/2203.11150. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11150.Dispersion

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Boundary-Ratio Compatibility, Viscosity Constraints, and Constant-Coefficient Obstruction

High-wavenumber boundary-ratio implications Eqs. (22)–(23), surface-tension and
viscosity relations Eqs. (24)–(26) (Proposition 2), and incompatibility of wavenumber-
independent amplitude coefficients (Remark 1) for Gelu I. Pașa, *On the growth rates for a
three-layer flow in porous media* (`arXiv:2203.11150`).

## Main declarations

- Contrapositive boundary-limit implications (Eqs. (22), (23)):
  `proposition2_R9A`, `proposition2_R9B`, `proposition2_boundary_limit_disjunction`.
- Sharp surface-tension and viscosity relations (Eqs. (24), (25), (26)):
  `proposition2_surfaceTensionRatio`, `proposition2_viscosityFormula_iff`,
  `proposition2_viscosityBounds_of_lt`, `proposition2_contradiction_of_gt`,
  `proposition2_impossible_of_eq`.
- Constant-coefficient incompatibility (Remark 1, lines 552–584):
  `tendsto_ratioF_of_ne_zero`, `ratioF_zero_left`, `ratioF_zero_right`,
  `remark1_constant_coeffs_incompatible`.

## Source correspondence

- `main.tex` Section 3 Proposition 2 (Eqs. (21)–(26), lines 467–547):
  `proposition2_R9A`, `proposition2_R9B`, `proposition2_boundary_limit_disjunction`,
  `proposition2_surfaceTensionRatio`, `proposition2_viscosityFormula_iff`,
  `proposition2_viscosityBounds_of_lt`, `proposition2_contradiction_of_gt`,
  `proposition2_impossible_of_eq`.
- `main.tex` Section 3 Remark 1 (lines 552–584): `remark1_constant_coeffs_incompatible`.

## Formalization notes

In `main.tex` lines 512–524, Proposition 2 deduces both `F(b) = 1` and `F(a) = -1` simultaneously
from the two dispersion branches Eqs. (19) and (20); without assuming both limits hold
jointly, only the disjunction `F(b) = 1 ∨ F(a) = -1` holds
(`proposition2_boundary_limit_disjunction`), while `F(b) = 1 ∧ F(a) = -1` yields Eq. (24)
(`proposition2_surfaceTensionRatio`). See `README.md#formalization-notes` and
`Papers/arxiv_2203_11150/Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2203_11150

open Filter Topology

/-- **Proposition 2 (Eq. (22))**: if `F(k, b) → F_b ≠ 1` as `k → +∞` and
`E_b(k) / σ(k) = μ F(k, b) + μ_R` eventually for `μ ≠ 0`, then `E_b(k) / σ(k)` does not converge
to `μ + μ_R`. -/
theorem proposition2_R9A
    {μ μR Tb U b Fb : ℝ} (hμ : μ ≠ 0) (hFb : Fb ≠ 1)
    {A B σ : ℝ → ℝ}
    (hrel : ∀ᶠ k in atTop, Eb μ μR Tb U k / σ k = μ * ratioF (A k) (B k) k b + μR)
    (hlimF : Tendsto (fun k ↦ ratioF (A k) (B k) k b) atTop (nhds Fb)) :
    ¬ Tendsto (fun k ↦ Eb μ μR Tb U k / σ k) atTop (nhds (μ + μR)) := by
  intro hlimE
  have hlim_rhs : Tendsto (fun k ↦ μ * ratioF (A k) (B k) k b + μR) atTop
      (nhds (μ * Fb + μR)) :=
    (tendsto_const_nhds.mul hlimF).add tendsto_const_nhds
  have hlimE' : Tendsto (fun k ↦ μ * ratioF (A k) (B k) k b + μR) atTop (nhds (μ + μR)) :=
    Tendsto.congr' hrel hlimE
  have heq : μ * Fb + μR = μ + μR := tendsto_nhds_unique hlim_rhs hlimE'
  have hmul : μ * (Fb - 1) = 0 := by linear_combination heq
  exact hFb (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hμ))

/-- **Proposition 2 (Eq. (23))**: if `F(k, a) → F_a ≠ -1` as `k → +∞` and
`E_a(k) / σ(k) = μ_L - μ F(k, a)` eventually for `μ ≠ 0`, then `E_a(k) / σ(k)` does not converge
to `μ_L + μ`. -/
theorem proposition2_R9B
    {μL μ Ta U a Fa : ℝ} (hμ : μ ≠ 0) (hFa : Fa ≠ -1)
    {A B σ : ℝ → ℝ}
    (hrel : ∀ᶠ k in atTop, Ea μL μ Ta U k / σ k = μL - μ * ratioF (A k) (B k) k a)
    (hlimF : Tendsto (fun k ↦ ratioF (A k) (B k) k a) atTop (nhds Fa)) :
    ¬ Tendsto (fun k ↦ Ea μL μ Ta U k / σ k) atTop (nhds (μL + μ)) := by
  intro hlimE
  have hlim_rhs : Tendsto (fun k ↦ μL - μ * ratioF (A k) (B k) k a) atTop
      (nhds (μL - μ * Fa)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hlimF)
  have hlimE' : Tendsto (fun k ↦ μL - μ * ratioF (A k) (B k) k a) atTop (nhds (μL + μ)) :=
    Tendsto.congr' hrel hlimE
  have heq : μL - μ * Fa = μL + μ := tendsto_nhds_unique hlim_rhs hlimE'
  have hmul : μ * (Fa + 1) = 0 := by linear_combination -heq
  exact hFa (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left hμ))

/-- **Proposition 2 (sharp disjunctive boundary limit)**: for any continuous dispersion-root
branch `σ` satisfying Eq. (21) for all sufficiently large `k`, if `F(k, b) → F_b` and
`F(k, a) → F_a`, then `F_b = 1 ∨ F_a = -1`. -/
theorem proposition2_boundary_limit_disjunction
    {μL μ μR Ta Tb U a b Fa Fb : ℝ} (h : AdmissibleLayerParams μL μ μR Ta Tb a b)
    {A B σ : ℝ → ℝ} (hcont : Continuous σ)
    (hroot : ∀ᶠ k in atTop, charDet μL μ μR Ta Tb U a b k (σ k) = 0)
    (hrel_b : ∀ᶠ k in atTop, Eb μ μR Tb U k / σ k = μ * ratioF (A k) (B k) k b + μR)
    (hrel_a : ∀ᶠ k in atTop, Ea μL μ Ta U k / σ k = μL - μ * ratioF (A k) (B k) k a)
    (hlimFb : Tendsto (fun k ↦ ratioF (A k) (B k) k b) atTop (nhds Fb))
    (hlimFa : Tendsto (fun k ↦ ratioF (A k) (B k) k a) atTop (nhds Fa)) :
    Fb = 1 ∨ Fa = -1 := by
  by_cases hFb : Fb = 1
  · exact Or.inl hFb
  · by_cases hFa : Fa = -1
    · exact Or.inr hFa
    · exfalso
      rcases proposition1_asymptotic_dichotomy h hcont hroot with ⟨hR4, _, _⟩ | ⟨hR5, _, _⟩
      · have hR4' : Tendsto (fun k ↦ Eb μ μR Tb U k / σ k) atTop (nhds (μ + μR)) := by
          convert hR4 using 2; ring
        exact proposition2_R9A h.mu_ne_zero hFb hrel_b hlimFb hR4'
      · exact proposition2_R9B h.mu_ne_zero hFa hrel_a hlimFa hR5

/-- **Proposition 2 (Eq. (24))**: under the joint boundary-limit condition `F(k, b) → 1` and
`F(k, a) → -1` along Eq. (21) (equivalently Eq. (12)), the surface-tension ratio is uniquely
constrained by `T(b) / T(a) = (μ + μ_R) / (μ_L + μ)`. -/
theorem proposition2_surfaceTensionRatio
    {μL μ μR Ta Tb U a b : ℝ} (h : AdmissibleLayerParams μL μ μR Ta Tb a b)
    {A B : ℝ → ℝ}
    (hrat : ∀ᶠ k in atTop, RatioCompatibility μL μ μR Ta Tb U a b (A k) (B k) k)
    (hlimFb : Tendsto (fun k ↦ ratioF (A k) (B k) k b) atTop (nhds 1))
    (hlimFa : Tendsto (fun k ↦ ratioF (A k) (B k) k a) atTop (nhds (-1))) :
    Tb / Ta = (μ + μR) / (μL + μ) := by
  have hlhs := tendsto_Eb_div_Ea μL μ μR Ta Tb U h.mu_ne_zero h.Ta_pos
  have hden_ne : μL - μ * (-1 : ℝ) ≠ 0 := by
    have := h.muL_pos; have := h.mu_pos; linarith
  have hrhs : Tendsto
      (fun k ↦ (μ * ratioF (A k) (B k) k b + μR) / (μL - μ * ratioF (A k) (B k) k a))
      atTop (nhds ((μ * 1 + μR) / (μL - μ * (-1)))) :=
    ((tendsto_const_nhds.mul hlimFb).add tendsto_const_nhds).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hlimFa)) hden_ne
  have hlhs' : Tendsto
      (fun k ↦ (μ * ratioF (A k) (B k) k b + μR) / (μL - μ * ratioF (A k) (B k) k a))
      atTop (nhds (Tb / Ta)) :=
    Tendsto.congr' (hrat.mono fun k hk ↦ (ratioCompatibility_iff _ _ _ _ _ _ _ _ _ _ _).mp hk)
      hlhs
  have heq := tendsto_nhds_unique hlhs' hrhs
  convert heq using 1
  ring

/-- **Proposition 2 (Eq. (25))**: algebraic equivalence between the surface-tension ratio
condition `T(b)/T(a) = (μ_R + μ)/(μ_L + μ)` and the middle-layer viscosity formula
`μ = (μ_R T(a) - μ_L T(b)) / (T(b) - T(a))` when `0 < T(a)` and `μ_L ≠ μ_R`. -/
theorem proposition2_viscosityFormula_iff
    {μL μ μR Ta Tb : ℝ} (hTa : 0 < Ta) (hμLR : μL ≠ μR)
    (hμL_pos : 0 < μL) (hμ_pos : 0 < μ) :
    Tb / Ta = (μR + μ) / (μL + μ) ↔
      Tb ≠ Ta ∧ μ = (μR * Ta - μL * Tb) / (Tb - Ta) := by
  have hTa0 : Ta ≠ 0 := ne_of_gt hTa
  have hden : μL + μ ≠ 0 := by linarith
  constructor
  · intro hrat
    have hcross : Tb * (μL + μ) = (μR + μ) * Ta := (div_eq_div_iff hTa0 hden).mp hrat
    have hdiff_ne : Tb - Ta ≠ 0 := by
      intro h0
      have hTab : Tb = Ta := sub_eq_zero.mp h0
      rw [hTab] at hcross
      have : μL = μR := by
        refine mul_right_cancel₀ hTa0 ?_
        calc
          μL * Ta = Ta * (μL + μ) - μ * Ta := by ring
          _ = (μR + μ) * Ta - μ * Ta := by rw [hcross]
          _ = μR * Ta := by ring
      exact hμLR this
    refine ⟨sub_ne_zero.mp hdiff_ne, ?_⟩
    rw [eq_div_iff hdiff_ne]
    calc
      μ * (Tb - Ta) = Tb * (μL + μ) - (μR + μ) * Ta + μR * Ta - μL * Tb := by ring
      _ = μR * Ta - μL * Tb := by rw [hcross]; ring
  · rintro ⟨hTab, hμeq⟩
    have hdiff_ne : Tb - Ta ≠ 0 := sub_ne_zero.mpr hTab
    have hcross : μ * (Tb - Ta) = μR * Ta - μL * Tb := (eq_div_iff hdiff_ne).mp hμeq
    rw [div_eq_div_iff hTa0 hden]
    calc
      Tb * (μL + μ) = μ * (Tb - Ta) + μL * Tb + μ * Ta := by ring
      _ = (μR * Ta - μL * Tb) + μL * Tb + μ * Ta := by rw [hcross]
      _ = (μR + μ) * Ta := by ring

/-- **Proposition 2 (Eq. (26))**: under the standing viscosity ordering `0 < μ_L < μ < μ_R`
and `0 < T(a)`, if `T(b)/T(a) = (μ_R + μ)/(μ_L + μ)` then `T(a) < T(b)` and
`0 < μ_L < (μ_R T(a) - μ_L T(b))/(T(b) - T(a)) < μ_R`. -/
theorem proposition2_viscosityBounds_of_lt
    {μL μ μR Ta Tb : ℝ} (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR)
    (hTa : 0 < Ta) (hrat : Tb / Ta = (μR + μ) / (μL + μ)) :
    Ta < Tb ∧ 0 < μL ∧ μL < (μR * Ta - μL * Tb) / (Tb - Ta) ∧
      (μR * Ta - μL * Tb) / (Tb - Ta) < μR := by
  have hμLR : μL < μR := lt_trans hμ hμR
  have hμ_pos : 0 < μ := lt_trans hμL hμ
  have hform := (proposition2_viscosityFormula_iff hTa
    (ne_of_lt hμLR) hμL hμ_pos).mp hrat
  have hden : 0 < μL + μ := by linarith
  have h1 : (1 : ℝ) < (μR + μ) / (μL + μ) := (one_lt_div hden).mpr (by linarith)
  have hTa_lt_Tb : Ta < Tb := (one_lt_div hTa).mp (hrat ▸ h1)
  rw [← hform.2]
  exact ⟨hTa_lt_Tb, hμL, hμ, hμR⟩

/-- **Proposition 2 (lines 541–545)**: when `T(b) < T(a)` and `0 < μ_L < μ < μ_R`, the relation
`T(b)/T(a) = (μ + μ_R)/(μ_L + μ)` implies `μ_R T(a) < μ_L T(b)` and hence `μ_R < μ_L`,
contradicting `μ_L < μ_R`. -/
theorem proposition2_contradiction_of_gt
    {μL μ μR Ta Tb : ℝ} (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR)
    (hTb : 0 < Tb) (hTba : Tb < Ta)
    (hrat : Tb / Ta = (μ + μR) / (μL + μ)) : False := by
  have hTa : 0 < Ta := lt_trans hTb hTba
  have hden : μL + μ ≠ 0 := by linarith
  have hcross : Tb * (μL + μ) = (μ + μR) * Ta :=
    (div_eq_div_iff (ne_of_gt hTa) hden).mp hrat
  have h1 : μR * Ta < μL * Tb := by nlinarith
  have h2 : μR * Tb < μR * Ta := mul_lt_mul_of_pos_left hTba (by linarith)
  have h3 : μR * Tb < μL * Tb := lt_trans h2 h1
  have h4 : μR < μL := lt_of_mul_lt_mul_right h3 (le_of_lt hTb)
  linarith

/-- **Proposition 2 (equal surface tensions case)**: when `T(b) = T(a) > 0` and `μ_L < μ_R`,
`T(b)/T(a) = (μ + μ_R)/(μ_L + μ)` is impossible. -/
theorem proposition2_impossible_of_eq
    {μL μ μR Ta Tb : ℝ} (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR)
    (hTa : 0 < Ta) (hTab : Tb = Ta)
    (hrat : Tb / Ta = (μ + μR) / (μL + μ)) : False := by
  rw [hTab, div_self (ne_of_gt hTa)] at hrat
  have hden : μL + μ ≠ 0 := by linarith
  have hcross : 1 * (μL + μ) = μ + μR := (eq_div_iff hden).mp hrat
  linarith

/-- For wavenumber-independent constants `A ≠ 0` and `B ≠ 0`, `F(k, x) → 1` as `k → +∞` when
`x > 0`, and `F(k, x) → -1` as `k → +∞` when `x < 0` (Remark 1, lines 552–584). -/
theorem tendsto_ratioF_of_ne_zero {A B x : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hx : x ≠ 0) :
    Tendsto (fun k ↦ ratioF A B k x) atTop (nhds (if 0 < x then 1 else -1)) := by
  split_ifs with hxp
  · have hev : (fun k ↦ ratioF A B k x) =ᶠ[atTop]
        fun k ↦ (A - B * Real.exp (-2 * x * k)) / (A + B * Real.exp (-2 * x * k)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with k _
      rw [ratioF_def]
      have hexp : Real.exp (-k * x) = Real.exp (k * x) * Real.exp (-2 * x * k) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      have hne : Real.exp (k * x) ≠ 0 := Real.exp_ne_zero _
      calc
        (A * Real.exp (k * x) - B * (Real.exp (k * x) * Real.exp (-2 * x * k))) /
            (A * Real.exp (k * x) + B * (Real.exp (k * x) * Real.exp (-2 * x * k)))
          = (Real.exp (k * x) * (A - B * Real.exp (-2 * x * k))) /
              (Real.exp (k * x) * (A + B * Real.exp (-2 * x * k))) := by ring
        _ = (A - B * Real.exp (-2 * x * k)) / (A + B * Real.exp (-2 * x * k)) :=
            mul_div_mul_left _ _ hne
    refine Tendsto.congr' hev.symm ?_
    have hexp_lim : Tendsto (fun k ↦ Real.exp (-2 * x * k)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    have hnum : Tendsto (fun k ↦ A - B * Real.exp (-2 * x * k)) atTop (nhds (A - B * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp_lim)
    have hden : Tendsto (fun k ↦ A + B * Real.exp (-2 * x * k)) atTop (nhds (A + B * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hexp_lim)
    have hlim := hnum.div hden (by simpa using hA)
    convert hlim using 2
    field_simp [hA]
    ring
  · push Not at hxp
    have hxn : x < 0 := lt_of_le_of_ne hxp hx
    have hev : (fun k ↦ ratioF A B k x) =ᶠ[atTop]
        fun k ↦ (A - B * Real.exp (-2 * x * k)) / (A + B * Real.exp (-2 * x * k)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with k _
      rw [ratioF_def]
      have hexp : Real.exp (-k * x) = Real.exp (k * x) * Real.exp (-2 * x * k) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      have hne : Real.exp (k * x) ≠ 0 := Real.exp_ne_zero _
      calc
        (A * Real.exp (k * x) - B * (Real.exp (k * x) * Real.exp (-2 * x * k))) /
            (A * Real.exp (k * x) + B * (Real.exp (k * x) * Real.exp (-2 * x * k)))
          = (Real.exp (k * x) * (A - B * Real.exp (-2 * x * k))) /
              (Real.exp (k * x) * (A + B * Real.exp (-2 * x * k))) := by ring
        _ = (A - B * Real.exp (-2 * x * k)) / (A + B * Real.exp (-2 * x * k)) :=
            mul_div_mul_left _ _ hne
    refine Tendsto.congr' hev.symm ?_
    have hexp_lim : Tendsto (fun k ↦ Real.exp (-2 * x * k)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by linarith) tendsto_id)
    have hev2 : (fun k ↦ (A - B * Real.exp (-2 * x * k)) / (A + B * Real.exp (-2 * x * k)))
        =ᶠ[atTop] fun k ↦
          (A * (Real.exp (-2 * x * k))⁻¹ - B) / (A * (Real.exp (-2 * x * k))⁻¹ + B) := by
      filter_upwards [hexp_lim.eventually_gt_atTop (0 : ℝ)] with k hek
      have hne : Real.exp (-2 * x * k) ≠ 0 := ne_of_gt hek
      field_simp [hne]
    refine Tendsto.congr' hev2.symm ?_
    have hinv : Tendsto (fun k ↦ (Real.exp (-2 * x * k))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hexp_lim
    have hnum : Tendsto (fun k ↦ A * (Real.exp (-2 * x * k))⁻¹ - B) atTop (nhds (A * 0 - B)) :=
      (tendsto_const_nhds.mul hinv).sub tendsto_const_nhds
    have hden : Tendsto (fun k ↦ A * (Real.exp (-2 * x * k))⁻¹ + B) atTop (nhds (A * 0 + B)) :=
      (tendsto_const_nhds.mul hinv).add tendsto_const_nhds
    have hlim := hnum.div hden (by simpa using hB)
    convert hlim using 2
    field_simp [hB]
    ring

/-- When `A = 0` and `B ≠ 0`, `F(k, x) = -1` identically for all `k` and `x`. -/
theorem ratioF_zero_left {B : ℝ} (hB : B ≠ 0) (k x : ℝ) :
    ratioF 0 B k x = -1 := by
  rw [ratioF_def]
  have hne : B * Real.exp (-k * x) ≠ 0 := mul_ne_zero hB (Real.exp_ne_zero _)
  calc
    (0 * Real.exp (k * x) - B * Real.exp (-k * x)) /
        (0 * Real.exp (k * x) + B * Real.exp (-k * x))
      = -(B * Real.exp (-k * x)) / (B * Real.exp (-k * x)) := by ring
    _ = -1 := neg_div_self hne

/-- When `A ≠ 0` and `B = 0`, `F(k, x) = 1` identically for all `k` and `x`. -/
theorem ratioF_zero_right {A : ℝ} (hA : A ≠ 0) (k x : ℝ) :
    ratioF A 0 k x = 1 := by
  rw [ratioF_def]
  have hne : A * Real.exp (k * x) ≠ 0 := mul_ne_zero hA (Real.exp_ne_zero _)
  calc
    (A * Real.exp (k * x) - 0 * Real.exp (-k * x)) /
        (A * Real.exp (k * x) + 0 * Real.exp (-k * x))
      = (A * Real.exp (k * x)) / (A * Real.exp (k * x)) := by ring
    _ = 1 := div_self hne

/-- **Remark 1 (incompatibility of wavenumber-independent `(A, B)`, lines 552–584)**:
for constants `A, B` independent of `k` with `(A, B) ≠ (0, 0)`, if
`T(b)/T(a) ≠ (μ_R - μ)/(μ_L + μ)`, then `RatioCompatibility` (Eq. (12)) cannot hold for all
sufficiently large `k`. -/
theorem remark1_constant_coeffs_incompatible
    {μL μ μR Ta Tb U a b A B : ℝ} (h : AdmissibleLayerParams μL μ μR Ta Tb a b)
    (hAB : A ≠ 0 ∨ B ≠ 0)
    (hrat_ne : Tb / Ta ≠ (μR - μ) / (μL + μ)) :
    ¬ (∀ᶠ k in atTop, RatioCompatibility μL μ μR Ta Tb U a b A B k) := by
  intro hcomp
  have hcomp' : ∀ᶠ k in atTop,
      Eb μ μR Tb U k / Ea μL μ Ta U k =
        (μ * ratioF A B k b + μR) / (μL - μ * ratioF A B k a) :=
    hcomp.mono fun k hk ↦ (ratioCompatibility_iff _ _ _ _ _ _ _ _ _ _ _).mp hk
  have hadm := (admissibleLayerParams_iff μL μ μR Ta Tb a b).mp h
  have hlhs := tendsto_Eb_div_Ea μL μ μR Ta Tb U h.mu_ne_zero h.Ta_pos
  have hden_ne : μL - μ * (-1 : ℝ) ≠ 0 := by
    have := h.muL_pos; have := h.mu_pos; linarith
  by_cases hA : A = 0
  · have hB : B ≠ 0 := hAB.resolve_left (not_not.mpr hA)
    have hev : (fun k ↦ (μ * ratioF A B k b + μR) / (μL - μ * ratioF A B k a)) =ᶠ[atTop]
        fun _ ↦ (μR - μ) / (μL + μ) := by
      filter_upwards with k
      rw [hA, ratioF_zero_left hB k b, ratioF_zero_left hB k a]
      ring
    have hrhs : Tendsto
        (fun k ↦ (μ * ratioF A B k b + μR) / (μL - μ * ratioF A B k a))
        atTop (nhds ((μR - μ) / (μL + μ))) :=
      (tendsto_const_nhds (x := (μR - μ) / (μL + μ))).congr' hev.symm
    have hlhs' : Tendsto
        (fun k ↦ (μ * ratioF A B k b + μR) / (μL - μ * ratioF A B k a))
        atTop (nhds (Tb / Ta)) :=
      Tendsto.congr' hcomp' hlhs
    exact hrat_ne (tendsto_nhds_unique hlhs' hrhs)
  · by_cases hB : B = 0
    · have hev : (fun k ↦ (μ * ratioF A B k b + μR) / (μL - μ * ratioF A B k a)) =ᶠ[atTop]
          fun _ ↦ (μR + μ) / (μL - μ) := by
        filter_upwards with k
        rw [hB, ratioF_zero_right hA k b, ratioF_zero_right hA k a]
        ring
      have hrhs : Tendsto
          (fun k ↦ (μ * ratioF A B k b + μR) / (μL - μ * ratioF A B k a))
          atTop (nhds ((μR + μ) / (μL - μ))) :=
        (tendsto_const_nhds (x := (μR + μ) / (μL - μ))).congr' hev.symm
      have hlhs' : Tendsto
          (fun k ↦ (μ * ratioF A B k b + μR) / (μL - μ * ratioF A B k a))
          atTop (nhds (Tb / Ta)) :=
        Tendsto.congr' hcomp' hlhs
      have heq : Tb / Ta = (μR + μ) / (μL - μ) := tendsto_nhds_unique hlhs' hrhs
      have hpos : 0 < Tb / Ta := div_pos h.Tb_pos h.Ta_pos
      have hneg : (μR + μ) / (μL - μ) < 0 :=
        div_neg_of_pos_of_neg (by linarith [h.muR_pos, h.mu_pos]) (by linarith [hadm.2.1])
      linarith
    · by_cases hb_neg : b < 0
      · have ha_neg : a < 0 := lt_trans h.a_lt_b hb_neg
        have hFa : Tendsto (fun k ↦ ratioF A B k a) atTop (nhds (-1)) := by
          have hlim := tendsto_ratioF_of_ne_zero (A := A) (B := B) hA hB (ne_of_lt ha_neg)
          have hnot : ¬ (0 < a) := not_lt.mpr (le_of_lt ha_neg)
          simp only [hnot, ↓reduceIte] at hlim
          exact hlim
        have hFb : Tendsto (fun k ↦ ratioF A B k b) atTop (nhds (-1)) := by
          have hlim := tendsto_ratioF_of_ne_zero (A := A) (B := B) hA hB (ne_of_lt hb_neg)
          have hnot : ¬ (0 < b) := not_lt.mpr (le_of_lt hb_neg)
          simp only [hnot, ↓reduceIte] at hlim
          exact hlim
        have hrhs : Tendsto
            (fun k ↦ (μ * ratioF A B k b + μR) / (μL - μ * ratioF A B k a))
            atTop (nhds ((μ * (-1) + μR) / (μL - μ * (-1)))) :=
          ((tendsto_const_nhds.mul hFb).add tendsto_const_nhds).div
            (tendsto_const_nhds.sub (tendsto_const_nhds.mul hFa)) hden_ne
        have hlhs' : Tendsto
            (fun k ↦ (μ * ratioF A B k b + μR) / (μL - μ * ratioF A B k a))
            atTop (nhds (Tb / Ta)) :=
          Tendsto.congr' hcomp' hlhs
        have heq := tendsto_nhds_unique hlhs' hrhs
        apply hrat_ne
        convert heq using 1
        ring
      · have hb0 : b = 0 := le_antisymm h.b_nonpos (not_lt.mp hb_neg)
        have ha_neg : a < 0 := hb0 ▸ h.a_lt_b
        have hFa : Tendsto (fun k ↦ ratioF A B k a) atTop (nhds (-1)) := by
          have hlim := tendsto_ratioF_of_ne_zero (A := A) (B := B) hA hB (ne_of_lt ha_neg)
          have hnot : ¬ (0 < a) := not_lt.mpr (le_of_lt ha_neg)
          simp only [hnot, ↓reduceIte] at hlim
          exact hlim
        let C0 : ℝ := μ * ((A - B) / (A + B)) + μR
        have hratio_b0 : ∀ k, μ * ratioF A B k b + μR = C0 := by
          intro k
          rw [hb0, ratioF_def]
          simp [C0]
        have hden_lim : Tendsto (fun k ↦ μL - μ * ratioF A B k a) atTop (nhds (μL + μ)) := by
          have hsub := (tendsto_const_nhds (x := μL)).sub
            ((tendsto_const_nhds (x := μ)).mul hFa)
          convert hsub using 2
          ring
        have hden_pos : 0 < μL + μ := by linarith [h.muL_pos, h.mu_pos]
        have hrhs : Tendsto
            (fun k ↦ (μ * ratioF A B k b + μR) / (μL - μ * ratioF A B k a))
            atTop (nhds (C0 / (μL + μ))) := by
          have hrew : (fun k ↦ (μ * ratioF A B k b + μR) / (μL - μ * ratioF A B k a)) =
              fun k ↦ C0 / (μL - μ * ratioF A B k a) := by
            ext k; rw [hratio_b0 k]
          rw [hrew]
          exact tendsto_const_nhds.div hden_lim (ne_of_gt hden_pos)
        have hlhs' : Tendsto
            (fun k ↦ (μ * ratioF A B k b + μR) / (μL - μ * ratioF A B k a))
            atTop (nhds (Tb / Ta)) :=
          Tendsto.congr' hcomp' hlhs
        have hC0_eq : Tb / Ta = C0 / (μL + μ) := tendsto_nhds_unique hlhs' hrhs
        have hC0_val : C0 = (Tb / Ta) * (μL + μ) :=
          ((eq_div_iff (ne_of_gt hden_pos)).mp hC0_eq).symm
        have hC0_ne : C0 ≠ 0 := by
          rw [hC0_val]
          exact mul_ne_zero (ne_of_gt (div_pos h.Tb_pos h.Ta_pos)) (ne_of_gt hden_pos)
        have hEa_lim := tendsto_Ea_div_k4 μL μ Ta U h.mu_ne_zero
        have hEb_lim := tendsto_Eb_div_k4 μ μR Tb U h.mu_ne_zero
        have hEa_ne : ∀ᶠ k in atTop, Ea μL μ Ta U k ≠ 0 := by
          have hneg : ∀ᶠ k in atTop, Ea μL μ Ta U k / k ^ 4 < 0 :=
            hEa_lim.eventually (gt_mem_nhds (div_neg_of_neg_of_pos
              (neg_lt_zero.mpr h.Ta_pos) h.mu_pos))
          filter_upwards [eventually_gt_atTop (0 : ℝ), hneg] with k hkp hk4
          have hlt : Ea μL μ Ta U k < 0 := by
            simpa using (div_lt_iff₀ (pow_pos hkp 4)).mp hk4
          exact ne_of_lt hlt
        have hEb_ne : ∀ᶠ k in atTop, Eb μ μR Tb U k ≠ 0 := by
          have hneg : ∀ᶠ k in atTop, Eb μ μR Tb U k / k ^ 4 < 0 :=
            hEb_lim.eventually (gt_mem_nhds (div_neg_of_neg_of_pos
              (neg_lt_zero.mpr h.Tb_pos) h.mu_pos))
          filter_upwards [eventually_gt_atTop (0 : ℝ), hneg] with k hkp hk4
          have hlt : Eb μ μR Tb U k < 0 := by
            simpa using (div_lt_iff₀ (pow_pos hkp 4)).mp hk4
          exact ne_of_lt hlt
        have hden_ev_ne : ∀ᶠ k in atTop, μL - μ * ratioF A B k a ≠ 0 :=
          hden_lim.eventually_ne (ne_of_gt hden_pos)
        have hQ_lim : Tendsto (fun k ↦ Real.exp (2 * k * a)) atTop (nhds 0) := by
          have hc : 0 < -2 * a := by linarith
          have hlim : Tendsto (fun k ↦ 2 * k * a) atTop atBot := by
            have heq : (fun k : ℝ ↦ 2 * k * a) = fun k ↦ (2 * a) * k := by ext k; ring
            rw [heq]
            exact Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
          exact Real.tendsto_exp_atBot.comp hlim
        have hQ_den_lim : Tendsto (fun k ↦ A * Real.exp (2 * k * a) + B) atTop (nhds B) := by
          simpa using (tendsto_const_nhds.mul hQ_lim).add tendsto_const_nhds
        have hQ_den_ne : ∀ᶠ k in atTop, A * Real.exp (2 * k * a) + B ≠ 0 :=
          hQ_den_lim.eventually_ne hB
        have hrel_ev : ∀ᶠ k in atTop,
            -μ * (ratioF A B k a + 1) =
              C0 * (Ea μL μ Ta U k / Eb μ μR Tb U k - Ta / Tb) := by
          filter_upwards [hcomp', hEa_ne, hEb_ne, hden_ev_ne] with k hck hEak hEbk hdk
          rw [hratio_b0 k] at hck
          have hinv : μL - μ * ratioF A B k a = C0 * (Ea μL μ Ta U k / Eb μ μR Tb U k) := by
            have h1 : Eb μ μR Tb U k * (μL - μ * ratioF A B k a) = C0 * Ea μL μ Ta U k :=
              (div_eq_div_iff hEak hdk).mp hck
            field_simp [hEbk]
            linarith
          have hC0_TaTb : C0 * (Ta / Tb) = μL + μ := by
            rw [hC0_val]
            field_simp [ne_of_gt h.Ta_pos, ne_of_gt h.Tb_pos]
          linarith
        let α : ℝ := ((μ - μL) * Tb - (μR - μ) * Ta) * U / μ
        have hdiff_id : ∀ k, Ea μL μ Ta U k * Tb - Eb μ μR Tb U k * Ta = α * k ^ 2 := by
          intro k
          rw [Ea_def, Eb_def]
          dsimp [α]
          ring
        by_cases hα : α = 0
        · have hrat_zero : ∀ᶠ k in atTop, ratioF A B k a = -1 := by
            filter_upwards [hrel_ev, hEb_ne] with k hrel hEbk
            have hE_eq : Ea μL μ Ta U k / Eb μ μR Tb U k = Ta / Tb := by
              have h0 := hdiff_id k
              rw [hα, zero_mul] at h0
              rw [div_eq_div_iff hEbk (ne_of_gt h.Tb_pos)]
              linarith
            rw [hE_eq, sub_self, mul_zero] at hrel
            have hmul0 : -μ * (ratioF A B k a + 1) = 0 := hrel
            have hplus0 : ratioF A B k a + 1 = 0 :=
              (mul_eq_zero.mp hmul0).resolve_left (neg_ne_zero.mpr h.mu_ne_zero)
            linarith
          obtain ⟨k, hk_eq, hk_den⟩ := (hrat_zero.and hQ_den_ne).exists
          have hexp_rel : Real.exp (k * a) =
              Real.exp (-k * a) * Real.exp (2 * k * a) := by
            rw [← Real.exp_add]
            congr 1; ring
          have hsum_ne : A * Real.exp (k * a) + B * Real.exp (-k * a) ≠ 0 := by
            rw [hexp_rel]
            have hfac : A * (Real.exp (-k * a) * Real.exp (2 * k * a)) + B * Real.exp (-k * a) =
                Real.exp (-k * a) * (A * Real.exp (2 * k * a) + B) := by ring
            rw [hfac]
            exact mul_ne_zero (Real.exp_ne_zero _) hk_den
          rw [ratioF_def, div_eq_iff hsum_ne] at hk_eq
          have hA_zero : 2 * A * Real.exp (k * a) = 0 := by linarith
          have hprod_ne : 2 * A * Real.exp (k * a) ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero hA) (Real.exp_ne_zero _)
          exact hprod_ne hA_zero
        · have hLHS_lim : Tendsto (fun k ↦ k ^ 2 * (-μ * (ratioF A B k a + 1)))
              atTop (nhds 0) := by
            have hev : (fun k ↦ k ^ 2 * (-μ * (ratioF A B k a + 1))) =ᶠ[atTop]
                fun k ↦ -2 * μ * A * (Real.exp (2 * k * a) * k ^ 2) /
                  (A * Real.exp (2 * k * a) + B) := by
              filter_upwards [hQ_den_ne] with k hk_den
              have hexp_rel : Real.exp (k * a) =
                  Real.exp (-k * a) * Real.exp (2 * k * a) := by
                rw [← Real.exp_add]
                congr 1; ring
              have hsum_ne : A * Real.exp (k * a) + B * Real.exp (-k * a) ≠ 0 := by
                rw [hexp_rel]
                have hfac : A * (Real.exp (-k * a) * Real.exp (2 * k * a)) +
                    B * Real.exp (-k * a) =
                    Real.exp (-k * a) * (A * Real.exp (2 * k * a) + B) := by ring
                rw [hfac]
                exact mul_ne_zero (Real.exp_ne_zero _) hk_den
              have hplus1 : ratioF A B k a + 1 =
                  2 * A * Real.exp (2 * k * a) / (A * Real.exp (2 * k * a) + B) := by
                rw [ratioF_def, div_add_one hsum_ne, hexp_rel]
                have hnum : A * (Real.exp (-k * a) * Real.exp (2 * k * a)) - B * Real.exp (-k * a) +
                    (A * (Real.exp (-k * a) * Real.exp (2 * k * a)) + B * Real.exp (-k * a)) =
                    Real.exp (-k * a) * (2 * A * Real.exp (2 * k * a)) := by ring
                have hden : A * (Real.exp (-k * a) * Real.exp (2 * k * a)) + B * Real.exp (-k * a) =
                    Real.exp (-k * a) * (A * Real.exp (2 * k * a) + B) := by ring
                rw [hnum, hden, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
              rw [hplus1]
              ring
            refine Tendsto.congr' hev.symm ?_
            have hQ2_lim : Tendsto (fun k ↦ Real.exp (2 * k * a) * k ^ 2) atTop (nhds 0) := by
              have hc : 0 < -2 * a := by linarith
              have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
              have hcomp2 : Tendsto
                  (fun k : ℝ ↦ (-2 * a * k) ^ 2 * Real.exp (-(-2 * a * k)))
                  atTop (nhds 0) :=
                hbase.comp (Tendsto.const_mul_atTop hc tendsto_id)
              have heq : (fun k ↦ Real.exp (2 * k * a) * k ^ 2) =
                  fun k ↦ (-2 * a)⁻¹ ^ 2 *
                    ((-2 * a * k) ^ 2 * Real.exp (-(-2 * a * k))) := by
                ext k
                have hexp : 2 * k * a = -(-2 * a * k) := by ring
                rw [hexp, mul_pow, ← mul_assoc, ← mul_assoc, inv_pow,
                  inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hc)), one_mul, mul_comm]
              rw [heq]
              simpa using tendsto_const_nhds.mul hcomp2
            have hlim := ((tendsto_const_nhds (x := -2 * μ * A)).mul hQ2_lim).div hQ_den_lim hB
            simpa [Pi.div_def] using hlim
          have hRHS_lim : Tendsto
              (fun k ↦ k ^ 2 * (C0 * (Ea μL μ Ta U k / Eb μ μR Tb U k - Ta / Tb)))
              atTop (nhds (C0 * α / (Tb * (-Tb / μ)))) := by
            have hev :
                (fun k ↦ k ^ 2 * (C0 * (Ea μL μ Ta U k / Eb μ μR Tb U k - Ta / Tb))) =ᶠ[atTop]
                  fun k ↦ C0 * α / (Tb * (Eb μ μR Tb U k / k ^ 4)) := by
              filter_upwards [eventually_gt_atTop (0 : ℝ), hEb_ne] with k hkp hEbk
              have hk0 : k ≠ 0 := ne_of_gt hkp
              have h1 : Ea μL μ Ta U k / Eb μ μR Tb U k - Ta / Tb =
                  (α * k ^ 2) / (Eb μ μR Tb U k * Tb) := by
                rw [← hdiff_id k]
                field_simp [hEbk, ne_of_gt h.Tb_pos]
              rw [h1]
              field_simp [hEbk, ne_of_gt h.Tb_pos, hk0]
            refine Tendsto.congr' hev.symm ?_
            have hden_lim2 : Tendsto (fun k ↦ Tb * (Eb μ μR Tb U k / k ^ 4)) atTop
                (nhds (Tb * (-Tb / μ))) :=
              tendsto_const_nhds.mul hEb_lim
            have hden_ne2 : Tb * (-Tb / μ) ≠ 0 :=
              mul_ne_zero (ne_of_gt h.Tb_pos)
                (div_ne_zero (neg_ne_zero.mpr (ne_of_gt h.Tb_pos)) h.mu_ne_zero)
            exact tendsto_const_nhds.div hden_lim2 hden_ne2
          have hLHS_eq_RHS :
              (fun k ↦ k ^ 2 * (-μ * (ratioF A B k a + 1))) =ᶠ[atTop]
                fun k ↦ k ^ 2 * (C0 * (Ea μL μ Ta U k / Eb μ μR Tb U k - Ta / Tb)) := by
            filter_upwards [hrel_ev] with k hk
            rw [hk]
          have hlim_eq : (0 : ℝ) = C0 * α / (Tb * (-Tb / μ)) :=
            tendsto_nhds_unique (Tendsto.congr' hLHS_eq_RHS hLHS_lim) hRHS_lim
          have hne_zero : C0 * α / (Tb * (-Tb / μ)) ≠ 0 := by
            refine div_ne_zero (mul_ne_zero hC0_ne hα) ?_
            exact mul_ne_zero (ne_of_gt h.Tb_pos)
              (div_ne_zero (neg_ne_zero.mpr (ne_of_gt h.Tb_pos)) h.mu_ne_zero)
          exact hne_zero hlim_eq.symm

end Papers.arxiv_2203_11150
