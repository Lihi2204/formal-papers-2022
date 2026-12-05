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
  `tendsto_ratioF_of_ne_zero`, `tendsto_ratioF_of_eq_zero`,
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

@[expose] public section

namespace Papers.arxiv_2203_11150

open Filter Topology

/-- **Proposition 2 (`\ref{R9A}`)**: if `F(k, b) → F_b ≠ 1` as `k → +∞` and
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

/-- **Proposition 2 (`\ref{R9B}`)**: if `F(k, a) → F_a ≠ -1` as `k → +∞` and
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
branch `σ` satisfying `\ref{R9}` for all sufficiently large `k`, if `F(k, b) → F_b` and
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

/-- **Proposition 2 (`\ref{T}`)**: under the joint boundary-limit condition `F(k, b) → 1` and
`F(k, a) → -1` along `\ref{R9}` (equivalently `\ref{F-4}`), the surface-tension ratio is uniquely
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
    Tendsto.congr' (hrat.mono fun k hk ↦ hk) hlhs
  have heq := tendsto_nhds_unique hlhs' hrhs
  convert heq using 1
  ring

/-- **Proposition 2 (`\ref{R10}`)**: algebraic equivalence between the surface-tension ratio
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

/-- **Proposition 2 (`\ref{R11}`)**: under the standing viscosity ordering `0 < μ_L < μ < μ_R`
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
for constants `A, B` independent of `k` with `(A, B) ≠ (0, 0)` and `b < 0`, if
`T(b)/T(a) ≠ (μ_R - μ)/(μ_L + μ)`, then `RatioCompatibility` (`\ref{F-4}`) cannot hold for all
sufficiently large `k`. -/
theorem remark1_constant_coeffs_incompatible
    {μL μ μR Ta Tb U a b A B : ℝ} (h : AdmissibleLayerParams μL μ μR Ta Tb a b)
    (hb_neg : b < 0) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hrat_ne : Tb / Ta ≠ (μR - μ) / (μL + μ)) :
    ¬ (∀ᶠ k in atTop, RatioCompatibility μL μ μR Ta Tb U a b A B k) := by
  intro hcomp
  have hlhs := tendsto_Eb_div_Ea μL μ μR Ta Tb U h.mu_ne_zero h.Ta_pos
  have ha_neg : a < 0 := lt_trans h.a_lt_b hb_neg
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
      Tendsto.congr' hcomp hlhs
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
        Tendsto.congr' hcomp hlhs
      have heq : Tb / Ta = (μR + μ) / (μL - μ) := tendsto_nhds_unique hlhs' hrhs
      have hpos : 0 < Tb / Ta := div_pos h.Tb_pos h.Ta_pos
      have hneg : (μR + μ) / (μL - μ) < 0 :=
        div_neg_of_pos_of_neg (by linarith [h.muR_pos, h.mu_pos]) (by linarith [h.2.1])
      linarith
    · have hFa : Tendsto (fun k ↦ ratioF A B k a) atTop (nhds (-1)) := by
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
        Tendsto.congr' hcomp hlhs
      have heq := tendsto_nhds_unique hlhs' hrhs
      apply hrat_ne
      convert heq using 1
      ring

end Papers.arxiv_2203_11150
