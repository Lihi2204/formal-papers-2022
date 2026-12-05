module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. K. K. Vamsi, C. Bishal Chhetri, D. Bhanu
   Prakash, Seshasainath Ch., D. Surabhi Pandey, "A Mathematical Modeling Study of COVID-19 With
   Reference to Immigration from Urban to Rural Population", arXiv:2205.05618,
   https://arxiv.org/abs/2205.05618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05618.Equilibria

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sensitivity Analysis and 2D Threshold Parameter Regions

Formalization of Chapter 4, Sections 4.4–4.6 and Discussion (`discuission.tex:13`) of Vamsi et al.,
*A Mathematical Modeling Study of COVID-19 With Reference to Immigration from Urban to Rural
Population* (`arXiv:2205.05618`).

## Main declarations

- **Normalized sensitivity indices**: `sensitivityIndex`, `sensitivityIndex_def`,
  `sensitivityIndex_eq_of_hasDerivAt`.
- **Single-parameter slices of `R0u` and `R0r`**: `R0uWithb₁`, `R0rWithb₁`, `R0uWithβ`, `R0rWithβ`,
  `R0uWithk`, `R0rWithk`, `R0uWithγ`, `R0rWithγ`, `R0uWithm`, `R0rWithm`, `R0uWithd₁`, `R0rWithd₁`,
  `R0uWithμc`, `R0rWithμc`, together with exact `HasDerivAt` and `sensitivityIndex` theorems.
- **2D heat-plot threshold regions**: `betaThresholdUrban`, `betaThresholdRural`, `betaThreshold`,
  `R0u_threshold_iff_beta`, `R0_threshold_iff_beta`, `R0u_threshold_iff_k_μc`.
- **Sensitivity & threshold source discrepancies**: `erratum_chapter04_sensitivity_discrepancies`.

## Source correspondence & discrepancies

- `Chapters/chapter04.tex` (Sections 4.4–4.6, lines 291–649) and
  `Appendices/Discussion and Conclusions/discuission.tex` (line 13).
- Source discrepancies: Table 4.4, Section 4.4–4.5 captions/table, and `discuission.tex:13`
  classify `β` as insensitive despite `sensitivityIndex = +1` (strictly exceeding
  `|sensitivityIndex k| < 1` and `|sensitivityIndex γ| < 1`), and `chapter04.tex:620` asserts
  global stability of `E₁` whenever `R₀ > 1` without requiring `R_{0,u} > 1`.
-/

@[expose] public section

namespace Papers.arxiv_2205_05618

open Filter Set
open scoped Topology

/-! ## 1. Normalized Forward Sensitivity Indices of `R0u` and `R0r` -/

section SensitivityIndices

/-- Normalized forward sensitivity index `Υ_θ^f = (θ / f θ) * deriv f θ`. -/
noncomputable def sensitivityIndex (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  θ / f θ * deriv f θ

theorem sensitivityIndex_def (f : ℝ → ℝ) (θ : ℝ) :
    sensitivityIndex f θ = θ / f θ * deriv f θ := rfl

theorem sensitivityIndex_eq_of_hasDerivAt {f : ℝ → ℝ} {θ d : ℝ} (hf : HasDerivAt f d θ) :
    sensitivityIndex f θ = θ / f θ * d := by
  rw [sensitivityIndex_def, hf.deriv]

/-- Parameter-update slice replacing `b₁` by `x`. -/
noncomputable def R0uWithb₁ (params : Params) (x : ℝ) : ℝ :=
  R0u { params with b₁ := x }

/-- Parameter-update slice of `R0r` replacing `b₁` by `x`. -/
noncomputable def R0rWithb₁ (params : Params) (x : ℝ) : ℝ :=
  R0r { params with b₁ := x }

/-- Parameter-update slice of `R0u` replacing `β` by `x`. -/
noncomputable def R0uWithβ (params : Params) (x : ℝ) : ℝ :=
  R0u { params with β := x }

/-- Parameter-update slice of `R0r` replacing `β` by `x`. -/
noncomputable def R0rWithβ (params : Params) (x : ℝ) : ℝ :=
  R0r { params with β := x }

/-- Parameter-update slice of `R0u` replacing `k` by `x`. -/
noncomputable def R0uWithk (params : Params) (x : ℝ) : ℝ :=
  R0u { params with k := x }

/-- Parameter-update slice of `R0r` replacing `k` by `x`. -/
noncomputable def R0rWithk (params : Params) (x : ℝ) : ℝ :=
  R0r { params with k := x }

/-- Parameter-update slice of `R0u` replacing `γ` by `x`. -/
noncomputable def R0uWithγ (params : Params) (x : ℝ) : ℝ :=
  R0u { params with γ := x }

/-- Parameter-update slice of `R0r` replacing `γ` by `x`. -/
noncomputable def R0rWithγ (params : Params) (x : ℝ) : ℝ :=
  R0r { params with γ := x }

/-- Parameter-update slice of `R0u` replacing `m` by `x`. -/
noncomputable def R0uWithm (params : Params) (x : ℝ) : ℝ :=
  R0u { params with m := x }

/-- Parameter-update slice of `R0r` replacing `m` by `x`. -/
noncomputable def R0rWithm (params : Params) (x : ℝ) : ℝ :=
  R0r { params with m := x }

/-- Parameter-update slice of `R0u` replacing `d₁` by `x`. -/
noncomputable def R0uWithd₁ (params : Params) (x : ℝ) : ℝ :=
  R0u { params with d₁ := x }

/-- Parameter-update slice of `R0r` replacing `d₁` by `x`. -/
noncomputable def R0rWithd₁ (params : Params) (x : ℝ) : ℝ :=
  R0r { params with d₁ := x }

/-- Parameter-update slice of `R0u` replacing `μc` by `x`. -/
noncomputable def R0uWithμc (params : Params) (x : ℝ) : ℝ :=
  R0u { params with μc := x }

/-- Parameter-update slice of `R0r` replacing `μc` by `x`. -/
noncomputable def R0rWithμc (params : Params) (x : ℝ) : ℝ :=
  R0r { params with μc := x }

private lemma dfePropUrban_eq_of_indep {params params' : Params}
    (hb : params'.b₁ = params.b₁) (hμ : params'.μc = params.μc) (hm : params'.m = params.m)
    (hp : params'.p = params.p) (hd : params'.d₁ = params.d₁) :
    dfePropUrban params' = dfePropUrban params := by
  rw [dfePropUrban_def, dfePropUrban_def, totalPop_def, totalPop_def, sum_compartment,
    sum_compartment]
  simp only [dfe_Su, dfe_Eu, dfe_Iu, dfe_Ru, dfe_Qr, dfe_Sr, dfe_Er, dfe_Ir, dfe_Rr,
    hb, hμ, hm, hp, hd]

private lemma dfePropRural_eq_of_indep {params params' : Params}
    (hb : params'.b₁ = params.b₁) (hμ : params'.μc = params.μc) (hm : params'.m = params.m)
    (hp : params'.p = params.p) (hd : params'.d₁ = params.d₁) :
    dfePropRural params' = dfePropRural params := by
  rw [dfePropRural_def, dfePropRural_def, totalPop_def, totalPop_def, sum_compartment,
    sum_compartment]
  simp only [dfe_Su, dfe_Eu, dfe_Iu, dfe_Ru, dfe_Qr, dfe_Sr, dfe_Er, dfe_Ir, dfe_Rr,
    hb, hμ, hm, hp, hd]

/-- `R0uWithb₁` is locally constant on `(0, ∞)`, with derivative `0` and sensitivity index `0`. -/
theorem hasDerivAt_R0uWithb₁ {params : Params} (hp : params.IsPos) :
    HasDerivAt (R0uWithb₁ params) 0 params.b₁ ∧
      sensitivityIndex (R0uWithb₁ params) params.b₁ = 0 := by
  have hev : R0uWithb₁ params =ᶠ[𝓝 params.b₁] fun _ ↦ R0u params := by
    filter_upwards [Ioi_mem_nhds hp.1] with x hx
    have hxp : ({ params with b₁ := x } : Params).IsBiological :=
      ⟨hx.le, hp.isBiological.2⟩
    simp only [R0uWithb₁, R0u_eq_explicit hxp hx, R0u_eq_explicit hp.isBiological hp.1]
  have hd : HasDerivAt (R0uWithb₁ params) 0 params.b₁ :=
    (hasDerivAt_const params.b₁ (R0u params)).congr_of_eventuallyEq hev
  exact ⟨hd, by rw [sensitivityIndex_eq_of_hasDerivAt hd, mul_zero]⟩

/-- `R0rWithb₁` is locally constant on `(0, ∞)`, with derivative `0` and sensitivity index `0`. -/
theorem hasDerivAt_R0rWithb₁ {params : Params} (hp : params.IsPos) :
    HasDerivAt (R0rWithb₁ params) 0 params.b₁ ∧
      sensitivityIndex (R0rWithb₁ params) params.b₁ = 0 := by
  have hev : R0rWithb₁ params =ᶠ[𝓝 params.b₁] fun _ ↦ R0r params := by
    filter_upwards [Ioi_mem_nhds hp.1] with x hx
    have hxp : ({ params with b₁ := x } : Params).IsBiological :=
      ⟨hx.le, hp.isBiological.2⟩
    simp only [R0rWithb₁, R0r_eq_explicit hxp hx, R0r_eq_explicit hp.isBiological hp.1]
  have hd : HasDerivAt (R0rWithb₁ params) 0 params.b₁ :=
    (hasDerivAt_const params.b₁ (R0r params)).congr_of_eventuallyEq hev
  exact ⟨hd, by rw [sensitivityIndex_eq_of_hasDerivAt hd, mul_zero]⟩

/-- Exact `HasDerivAt` and unit sensitivity index `+1` for `β ↦ R0u`. -/
theorem hasDerivAt_R0uWithβ {params : Params} (hp : params.IsPos) :
    HasDerivAt (R0uWithβ params) (R0u params / params.β) params.β ∧
      sensitivityIndex (R0uWithβ params) params.β = 1 := by
  let C : ℝ := dfePropUrban params * params.k /
    ((params.γ + params.μc) * (params.k + params.m + params.μc))
  have heq : R0uWithβ params = fun x : ℝ ↦ x * C := by
    funext x
    have hdpu : dfePropUrban { params with β := x } = dfePropUrban params :=
      dfePropUrban_eq_of_indep rfl rfl rfl rfl rfl
    simp only [R0uWithβ, R0u_def, hdpu, C]
    ring
  have hd : HasDerivAt (R0uWithβ params) C params.β := by
    rw [heq]
    exact ((hasDerivAt_id' params.β).mul_const C).congr_deriv (one_mul C)
  have hder_eq : C = R0u params / params.β := by
    dsimp [C]; rw [R0u_def]; field_simp [hp.2.1.ne']
  rw [hder_eq] at hd
  refine ⟨hd, ?_⟩
  have hR0u := (R0u_pos hp).ne'
  rw [sensitivityIndex_eq_of_hasDerivAt hd]
  change params.β / R0u params * (R0u params / params.β) = 1
  field_simp [hp.2.1.ne', hR0u]

/-- Exact `HasDerivAt` and sensitivity index `+1` (when `0 < (1 - p) * m`) for `β ↦ R0r`. -/
theorem hasDerivAt_R0rWithβ {params : Params} (hp : params.IsPos) :
    HasDerivAt (R0rWithβ params) (dfePropRural params * params.k /
        ((params.γ + params.μc) * (params.k + params.μc))) params.β ∧
      (0 < (1 - params.p) * params.m → sensitivityIndex (R0rWithβ params) params.β = 1) := by
  let C : ℝ := dfePropRural params * params.k / ((params.γ + params.μc) * (params.k + params.μc))
  have heq : R0rWithβ params = fun x : ℝ ↦ x * C := by
    funext x
    have hdpr : dfePropRural { params with β := x } = dfePropRural params :=
      dfePropRural_eq_of_indep rfl rfl rfl rfl rfl
    simp only [R0rWithβ, R0r_def, hdpr, C]
    ring
  have hd : HasDerivAt (R0rWithβ params) C params.β := by
    rw [heq]
    exact ((hasDerivAt_id' params.β).mul_const C).congr_deriv (one_mul C)
  refine ⟨hd, fun hpm ↦ ?_⟩
  rw [sensitivityIndex_eq_of_hasDerivAt hd]
  have hdpr : 0 < dfePropRural params := by
    rw [dfePropRural_eq_explicit hp.isBiological hp.1]
    rcases hp with ⟨_, _, hμ, _, _, _, _, _, hd1⟩
    positivity
  rcases hp with ⟨_, hβ, hμ, _, _, _, hk, hγ, _⟩
  have hγμ : params.γ + params.μc ≠ 0 := by positivity
  have hkμ : params.k + params.μc ≠ 0 := by positivity
  change params.β / R0r params * C = 1
  rw [R0r_def]
  dsimp [C]
  field_simp [hβ.ne', hdpr.ne', hk.ne', hγμ, hkμ]

/-- Exact `HasDerivAt` and normalized sensitivity index `(m + μc) / (k + m + μc) ∈ (0, 1)` for
`k ↦ R0u`. -/
theorem hasDerivAt_R0uWithk {params : Params} (hp : params.IsPos) :
    HasDerivAt (R0uWithk params)
        (params.β * dfePropUrban params * (params.m + params.μc) /
          ((params.γ + params.μc) * (params.k + params.m + params.μc) ^ 2)) params.k ∧
      sensitivityIndex (R0uWithk params) params.k =
        (params.m + params.μc) / (params.k + params.m + params.μc) ∧
      0 < sensitivityIndex (R0uWithk params) params.k ∧
      sensitivityIndex (R0uWithk params) params.k < 1 := by
  have hden : params.k + (params.m + params.μc) ≠ 0 := by
    have := hp.2.2.2.2.2.2.1; have := hp.2.2.2.1; have := hp.2.2.1; positivity
  have hγμ : params.γ + params.μc ≠ 0 := by
    have := hp.2.2.2.2.2.2.2.1; have := hp.2.2.1; positivity
  have hev : R0uWithk params =ᶠ[𝓝 params.k] fun x ↦
      (params.β * dfePropUrban params / (params.γ + params.μc)) *
        (x / (x + (params.m + params.μc))) := by
    filter_upwards [Ioi_mem_nhds hp.2.2.2.2.2.2.1] with x (hx : 0 < x)
    have hdpu : dfePropUrban { params with k := x } = dfePropUrban params :=
      dfePropUrban_eq_of_indep rfl rfl rfl rfl rfl
    have hxmμ : x + params.m + params.μc ≠ 0 := by
      have := hp.2.2.2.1; have := hp.2.2.1; positivity
    have hx_eq : x + (params.m + params.μc) = x + params.m + params.μc := by ring
    simp only [R0uWithk, R0u_def, hdpu, hx_eq]
    field_simp [hγμ, hxmμ]
  have hq : HasDerivAt (fun x ↦ x / (x + (params.m + params.μc)))
      ((1 * (params.k + (params.m + params.μc)) - params.k * 1) /
        (params.k + (params.m + params.μc)) ^ 2) params.k :=
    (hasDerivAt_id' params.k).div ((hasDerivAt_id' params.k).add_const _) hden
  have hd : HasDerivAt (R0uWithk params)
      (params.β * dfePropUrban params * (params.m + params.μc) /
        ((params.γ + params.μc) * (params.k + params.m + params.μc) ^ 2)) params.k := by
    refine ((hq.const_mul
      (params.β * dfePropUrban params / (params.γ + params.μc))).congr_of_eventuallyEq
      hev).congr_deriv ?_
    have h1 : params.k + (params.m + params.μc) = params.k + params.m + params.μc := by ring
    rw [h1]
    field_simp [hγμ, (by rw [← h1]; exact hden : params.k + params.m + params.μc ≠ 0)]
    ring
  have hsens : sensitivityIndex (R0uWithk params) params.k =
      (params.m + params.μc) / (params.k + params.m + params.μc) := by
    rw [sensitivityIndex_eq_of_hasDerivAt hd]
    change params.k / R0u params * _ = _
    have hp1 := (dfePropUrban_pos hp.isBiological hp.1).ne'
    have hβ := hp.2.1.ne'; have hk := hp.2.2.2.2.2.2.1.ne'
    rw [R0u_def]; field_simp [hp1, hβ, hk, hγμ, hden]
  rcases hp with ⟨_, _, hμ, hm, _, _, hk, _, _⟩
  refine ⟨hd, hsens, ?_, ?_⟩
  · rw [hsens]; positivity
  · rw [hsens, div_lt_one (by positivity)]; linarith

/-- Exact `HasDerivAt` and normalized sensitivity index `-γ / (γ + μc) ∈ (-1, 0)` for `γ ↦ R0u`.
-/
theorem hasDerivAt_R0uWithγ {params : Params} (hp : params.IsPos) :
    HasDerivAt (R0uWithγ params)
        (-(params.β * dfePropUrban params * params.k /
          ((params.γ + params.μc) ^ 2 * (params.k + params.m + params.μc)))) params.γ ∧
      sensitivityIndex (R0uWithγ params) params.γ = -params.γ / (params.γ + params.μc) ∧
      -1 < sensitivityIndex (R0uWithγ params) params.γ ∧
      sensitivityIndex (R0uWithγ params) params.γ < 0 := by
  have hkmμ : params.k + params.m + params.μc ≠ 0 := by
    have := hp.2.2.2.2.2.2.1; have := hp.2.2.2.1; have := hp.2.2.1; positivity
  have hev : R0uWithγ params =ᶠ[𝓝 params.γ] fun x ↦
      (params.β * dfePropUrban params * params.k / (params.k + params.m + params.μc)) *
        (x + params.μc)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hp.2.2.2.2.2.2.2.1] with x (hx : 0 < x)
    have hdpu : dfePropUrban { params with γ := x } = dfePropUrban params :=
      dfePropUrban_eq_of_indep rfl rfl rfl rfl rfl
    have hxμ : x + params.μc ≠ 0 := by have := hp.2.2.1; positivity
    simp only [R0uWithγ, R0u_def, hdpu]
    field_simp [hkmμ, hxμ]
  have hden : params.γ + params.μc ≠ 0 := by
    have := hp.2.2.2.2.2.2.2.1; have := hp.2.2.1; positivity
  have hinv := ((hasDerivAt_id' params.γ).add_const params.μc).inv hden
  have hd : HasDerivAt (R0uWithγ params)
      (-(params.β * dfePropUrban params * params.k /
        ((params.γ + params.μc) ^ 2 * (params.k + params.m + params.μc)))) params.γ := by
    refine ((hinv.const_mul _).congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp [hkmμ, hden]
  have hsens :
      sensitivityIndex (R0uWithγ params) params.γ = -params.γ / (params.γ + params.μc) := by
    rw [sensitivityIndex_eq_of_hasDerivAt hd]
    change params.γ / R0u params * _ = _
    have hp1 := (dfePropUrban_pos hp.isBiological hp.1).ne'
    have hβ := hp.2.1.ne'; have hk := hp.2.2.2.2.2.2.1.ne'
    rw [R0u_def]; field_simp [hp1, hβ, hk, hden, hkmμ]
  rcases hp with ⟨_, _, hμ, _, _, _, _, hγ, _⟩
  refine ⟨hd, hsens, ?_, ?_⟩
  · rw [hsens, lt_div_iff₀ (by positivity)]; linarith
  · rw [hsens, div_neg_iff]; right; exact ⟨by linarith, by positivity⟩

/-- Exact `HasDerivAt` for `k ↦ R0r` and `γ ↦ R0r`. -/
theorem hasDerivAt_R0rWithk_and_γ {params : Params} (hp : params.IsPos) :
    HasDerivAt (R0rWithk params)
        (params.β * dfePropRural params * params.μc /
          ((params.γ + params.μc) * (params.k + params.μc) ^ 2)) params.k ∧
      HasDerivAt (R0rWithγ params)
        (-(params.β * dfePropRural params * params.k /
          ((params.γ + params.μc) ^ 2 * (params.k + params.μc)))) params.γ := by
  have hkμ : params.k + params.μc ≠ 0 := by
    have := hp.2.2.2.2.2.2.1; have := hp.2.2.1; positivity
  have hγμ : params.γ + params.μc ≠ 0 := by
    have := hp.2.2.2.2.2.2.2.1; have := hp.2.2.1; positivity
  have hevk : R0rWithk params =ᶠ[𝓝 params.k] fun x ↦
      (params.β * dfePropRural params / (params.γ + params.μc)) * (x / (x + params.μc)) := by
    filter_upwards [Ioi_mem_nhds hp.2.2.2.2.2.2.1] with x (hx : 0 < x)
    have hdpr : dfePropRural { params with k := x } = dfePropRural params :=
      dfePropRural_eq_of_indep rfl rfl rfl rfl rfl
    have hxμ : x + params.μc ≠ 0 := by have := hp.2.2.1; positivity
    simp only [R0rWithk, R0r_def, hdpr]
    field_simp [hγμ, hxμ]
  have hevγ : R0rWithγ params =ᶠ[𝓝 params.γ] fun x ↦
      (params.β * dfePropRural params * params.k / (params.k + params.μc)) *
        (x + params.μc)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hp.2.2.2.2.2.2.2.1] with x (hx : 0 < x)
    have hdpr : dfePropRural { params with γ := x } = dfePropRural params :=
      dfePropRural_eq_of_indep rfl rfl rfl rfl rfl
    have hxμ : x + params.μc ≠ 0 := by have := hp.2.2.1; positivity
    simp only [R0rWithγ, R0r_def, hdpr]
    field_simp [hkμ, hxμ]
  refine ⟨?_, ?_⟩
  · refine ((((hasDerivAt_id' params.k).div ((hasDerivAt_id' params.k).add_const params.μc)
      hkμ).const_mul _).congr_of_eventuallyEq hevk).congr_deriv ?_
    field_simp [hkμ, hγμ]; ring
  · refine (((((hasDerivAt_id' params.γ).add_const params.μc).inv hγμ).const_mul
      _).congr_of_eventuallyEq hevγ).congr_deriv ?_
    field_simp [hkμ, hγμ]

/-- Exact `HasDerivAt` for `d₁ ↦ R0u`, showing `0 ≤ deriv` (`0 < deriv` when `0 < p * m`). -/
theorem hasDerivAt_R0uWithd₁ {params : Params} (hp : params.IsPos) :
    let D := params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁
    HasDerivAt (R0uWithd₁ params)
        (params.β * params.k * params.p * params.m * params.μc ^ 2 /
          ((params.γ + params.μc) * (params.k + params.m + params.μc) * D ^ 2)) params.d₁ := by
  have hd_pos := hp.2.2.2.2.2.2.2.2
  have h1p := hp.isBiological.one_sub_p_nonneg
  have hμ := hp.2.2.1; have hm := hp.2.2.2.1; have hp0 := hp.2.2.2.2.1
  have hγμ : params.γ + params.μc ≠ 0 := by
    have := hp.2.2.2.2.2.2.2.1; positivity
  have hkmμ : params.k + params.m + params.μc ≠ 0 := by
    have := hp.2.2.2.2.2.2.1; positivity
  have hev : R0uWithd₁ params =ᶠ[𝓝 params.d₁] fun x ↦
      (params.β * params.k * params.μc /
        ((params.γ + params.μc) * (params.k + params.m + params.μc))) *
        (x / ((params.μc + (1 - params.p) * params.m) * x + params.p * params.m * params.μc)) := by
    filter_upwards [Ioi_mem_nhds hd_pos] with x hx
    have hxp : ({ params with d₁ := x } : Params).IsBiological :=
      ⟨hp.isBiological.1, hp.isBiological.2.1, hp.isBiological.2.2.1, hp.isBiological.2.2.2.1,
        hp.isBiological.2.2.2.2.1, hp.isBiological.2.2.2.2.2.1, hp.isBiological.2.2.2.2.2.2.1,
        hp.isBiological.2.2.2.2.2.2.2.1, hx⟩
    have hden_x : x * params.μc + params.p * params.m * params.μc +
        (1 - params.p) * params.m * x ≠ 0 := by
      have hx0 : 0 < x := hx
      positivity
    rw [R0uWithd₁, R0u_eq_explicit hxp hp.1]
    field_simp [hγμ, hkmμ, hden_x]
    ring
  have hden : (params.μc + (1 - params.p) * params.m) * params.d₁ +
      params.p * params.m * params.μc ≠ 0 := by positivity
  have hq := (hasDerivAt_id' params.d₁).div
    (((hasDerivAt_id' params.d₁).const_mul (params.μc + (1 - params.p) * params.m)).add_const
      (params.p * params.m * params.μc)) hden
  refine ((hq.const_mul _).congr_of_eventuallyEq hev).congr_deriv ?_
  have hD : params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁ ≠ 0 := by positivity
  field_simp [hγμ, hkmμ, hden, hD]; ring

/-- Exact `HasDerivAt` for `m ↦ R0u` at `0 < m` (and strict positivity of `m ↦ R0u` decreasing
rate). -/
theorem hasDerivAt_R0uWithm {params : Params} (hp : params.IsPos) (hm_pos : 0 < params.m) :
    let D := params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁
    let c := params.p * params.μc + (1 - params.p) * params.d₁
    HasDerivAt (R0uWithm params)
        (-(params.β * params.k * params.d₁ * params.μc *
            (D + (params.k + params.m + params.μc) * c) /
          ((params.γ + params.μc) * ((params.k + params.m + params.μc) * D) ^ 2))) params.m := by
  have h1p := hp.isBiological.one_sub_p_nonneg
  have hμ := hp.2.2.1; have hk := hp.2.2.2.2.2.2.1; have hd := hp.2.2.2.2.2.2.2.2
  have hp0 := hp.2.2.2.2.1; have hγ := hp.2.2.2.2.2.2.2.1
  have hγμ : params.γ + params.μc ≠ 0 := by positivity
  have hev : R0uWithm params =ᶠ[𝓝 params.m] fun x ↦
      (params.β * params.k * params.d₁ * params.μc / (params.γ + params.μc)) *
        ((x + (params.k + params.μc)) *
          ((params.p * params.μc + (1 - params.p) * params.d₁) * x +
            params.d₁ * params.μc))⁻¹ := by
    filter_upwards [Ioi_mem_nhds hm_pos] with x hx
    have hxp : ({ params with m := x } : Params).IsBiological :=
      ⟨hp.isBiological.1, hp.isBiological.2.1, hp.isBiological.2.2.1, hx.le,
        hp.isBiological.2.2.2.2.1, hp.isBiological.2.2.2.2.2.1, hp.isBiological.2.2.2.2.2.2.1,
        hp.isBiological.2.2.2.2.2.2.2.1, hp.isBiological.2.2.2.2.2.2.2.2⟩
    have hx0 : 0 < x := hx
    have hx_den1 : params.k + x + params.μc ≠ 0 := by positivity
    have hx_den2 : params.d₁ * params.μc + params.p * x * params.μc +
        (1 - params.p) * x * params.d₁ ≠ 0 := by positivity
    rw [R0uWithm, R0u_eq_explicit hxp hp.1]
    field_simp [hγμ, hx_den1, hx_den2]
    ring
  set c := params.p * params.μc + (1 - params.p) * params.d₁
  have hden : (params.m + (params.k + params.μc)) * (c * params.m + params.d₁ * params.μc) ≠ 0 := by
    positivity
  have hd_prod : HasDerivAt (fun x ↦ (x + (params.k + params.μc)) * (c * x + params.d₁ * params.μc))
      (1 * (c * params.m + params.d₁ * params.μc) + (params.m + (params.k + params.μc)) * c)
      params.m :=
    ((hasDerivAt_id' params.m).add_const (params.k + params.μc)).mul
      ((((hasDerivAt_id' params.m).const_mul c).congr_deriv (mul_one _)).add_const
        (params.d₁ * params.μc))
  have hinv := (hd_prod.inv hden).const_mul
    (params.β * params.k * params.d₁ * params.μc / (params.γ + params.μc))
  refine (hinv.congr_of_eventuallyEq hev).congr_deriv ?_
  have hkmμ : params.k + params.m + params.μc ≠ 0 := by positivity
  have hD : params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁ ≠ 0 := by positivity
  dsimp only [c] at hden ⊢
  field_simp [hγμ, hkmμ, hD, hden]; ring

/-- Exact `HasDerivAt` for `μc ↦ R0u` at `params.IsPos`. -/
theorem hasDerivAt_R0uWithμc {params : Params} (hp : params.IsPos) :
    let A := params.γ + params.μc
    let B := params.k + params.m + params.μc
    let D := params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁
    let dD := params.d₁ + params.p * params.m
    HasDerivAt (R0uWithμc params)
        (params.β * params.k * params.d₁ *
          (A * B * D - params.μc * (B * D + A * D + A * B * dD)) /
          (A * B * D) ^ 2) params.μc := by
  have hev : R0uWithμc params =ᶠ[𝓝 params.μc] fun x ↦
      (params.β * params.k * params.d₁ * x) /
        ((params.γ + x) * (params.k + params.m + x) *
          (params.d₁ * x + params.p * params.m * x + (1 - params.p) * params.m * params.d₁)) := by
    filter_upwards [Ioi_mem_nhds hp.2.2.1] with x hx
    have hxp : ({ params with μc := x } : Params).IsBiological :=
      ⟨hp.isBiological.1, hp.isBiological.2.1, hx, hp.isBiological.2.2.2.1,
        hp.isBiological.2.2.2.2.1, hp.isBiological.2.2.2.2.2.1, hp.isBiological.2.2.2.2.2.2.1,
        hp.isBiological.2.2.2.2.2.2.2.1, hp.isBiological.2.2.2.2.2.2.2.2⟩
    rw [R0uWithμc, R0u_eq_explicit hxp hp.1]
  have h1p := hp.isBiological.one_sub_p_nonneg
  have hμ := hp.2.2.1; have hm := hp.2.2.2.1; have hp0 := hp.2.2.2.2.1
  have hk := hp.2.2.2.2.2.2.1; have hγ := hp.2.2.2.2.2.2.2.1; have hd := hp.2.2.2.2.2.2.2.2
  set A := params.γ + params.μc
  set B := params.k + params.m + params.μc
  set D := params.d₁ * params.μc + params.p * params.m * params.μc +
    (1 - params.p) * params.m * params.d₁
  have hden : A * B * D ≠ 0 := by positivity
  have hnum_d : HasDerivAt (fun x : ℝ ↦ params.β * params.k * params.d₁ * x)
      (params.β * params.k * params.d₁) params.μc :=
    ((hasDerivAt_id' params.μc).const_mul (params.β * params.k * params.d₁)).congr_deriv (mul_one _)
  have hA_d : HasDerivAt (fun x : ℝ ↦ params.γ + x) 1 params.μc :=
    (hasDerivAt_id' params.μc).const_add params.γ
  have hB_d : HasDerivAt (fun x : ℝ ↦ params.k + params.m + x) 1 params.μc :=
    (hasDerivAt_id' params.μc).const_add (params.k + params.m)
  have hD_d : HasDerivAt (fun x : ℝ ↦ params.d₁ * x + params.p * params.m * x +
      (1 - params.p) * params.m * params.d₁) (params.d₁ + params.p * params.m) params.μc := by
    have h1 := ((hasDerivAt_id' params.μc).const_mul params.d₁).congr_deriv (mul_one _)
    have h2 := ((hasDerivAt_id' params.μc).const_mul (params.p * params.m)).congr_deriv (mul_one _)
    exact (h1.add h2).add_const ((1 - params.p) * params.m * params.d₁)
  have hden_d : HasDerivAt (fun x ↦ (params.γ + x) * (params.k + params.m + x) *
      (params.d₁ * x + params.p * params.m * x + (1 - params.p) * params.m * params.d₁))
      ((1 * B + A * 1) * D + (A * B) * (params.d₁ + params.p * params.m)) params.μc :=
    (hA_d.mul hB_d).mul hD_d
  refine ((hnum_d.div hden_d hden).congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [A, B, D] at hden ⊢
  field_simp [hden]

end SensitivityIndices

/-! ## 2. Two-Parameter Heat-Plot Threshold Curves and Regions -/

section ThresholdRegions

/-- Critical transmission rate `β_u^*` at which `R0u = 1`. -/
noncomputable def betaThresholdUrban (params : Params) : ℝ :=
  (params.γ + params.μc) * (params.k + params.m + params.μc) / (dfePropUrban params * params.k)

/-- Critical transmission rate `β_r^*` at which `R0r = 1`. -/
noncomputable def betaThresholdRural (params : Params) : ℝ :=
  (params.γ + params.μc) * (params.k + params.μc) / (dfePropRural params * params.k)

/-- Overall critical transmission threshold `min β_u^* β_r^*` (or `β_u^*` when `p₂ = 0`). -/
noncomputable def betaThreshold (params : Params) : ℝ :=
  if 0 < dfePropRural params then min (betaThresholdUrban params) (betaThresholdRural params)
  else betaThresholdUrban params

/-- Exact threshold characterization of `R0u < 1`, `= 1`, `> 1` in `β`. -/
theorem R0u_threshold_iff_beta {params : Params} (hp : params.IsPos) :
    (R0u params < 1 ↔ params.β < betaThresholdUrban params) ∧
      (R0u params = 1 ↔ params.β = betaThresholdUrban params) ∧
      (1 < R0u params ↔ betaThresholdUrban params < params.β) := by
  have hp1 := dfePropUrban_pos hp.isBiological hp.1
  rcases hp with ⟨_, _, hμ, hm, _, _, hk, hγ, _⟩
  have hden : 0 < (params.γ + params.μc) * (params.k + params.m + params.μc) := by positivity
  have hpk : 0 < dfePropUrban params * params.k := by positivity
  simp only [R0u_def, betaThresholdUrban]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_one hden, lt_div_iff₀ hpk]; constructor <;> intro h <;> linarith
  · rw [div_eq_one_iff_eq hden.ne', eq_div_iff hpk.ne']; constructor <;> intro h <;> linarith
  · rw [one_lt_div hden, div_lt_iff₀ hpk]; constructor <;> intro h <;> linarith

/-- Exact threshold characterization of `R0 < 1` and `1 < R0` in `β` (Section 4.6 heat plots). -/
theorem R0_threshold_iff_beta {params : Params} (hp : params.IsPos) :
    (R0 params < 1 ↔ params.β < betaThreshold params) ∧
      (1 < R0 params ↔ betaThreshold params < params.β) := by
  have hR0u := R0u_threshold_iff_beta hp
  by_cases hp2 : 0 < dfePropRural params
  · have hR0r : (R0r params < 1 ↔ params.β < betaThresholdRural params) ∧
        (1 < R0r params ↔ betaThresholdRural params < params.β) := by
      rcases hp with ⟨_, _, hμ, _, _, _, hk, hγ, _⟩
      have hden : 0 < (params.γ + params.μc) * (params.k + params.μc) := by positivity
      have hpk : 0 < dfePropRural params * params.k := by positivity
      simp only [R0r_def, betaThresholdRural]
      constructor
      · rw [div_lt_one hden, lt_div_iff₀ hpk]; constructor <;> intro h <;> linarith
      · rw [one_lt_div hden, div_lt_iff₀ hpk]; constructor <;> intro h <;> linarith
    simp only [betaThreshold, hp2, ↓reduceIte, R0_def, max_lt_iff, lt_max_iff, lt_min_iff,
      min_lt_iff, hR0u.1, hR0u.2.2, hR0r.1, hR0r.2, and_self]
  · have hp2_zero : dfePropRural params = 0 :=
      le_antisymm (not_lt.mp hp2) (dfePropRural_nonneg hp.isBiological hp.1)
    have hR0r_zero : R0r params = 0 := by simp [R0r_def, hp2_zero]
    simp only [betaThreshold, hp2, ↓reduceIte, R0_def, hR0r_zero, max_lt_iff, lt_max_iff]
    constructor
    · constructor
      · intro h; exact hR0u.1.mp h.1
      · intro h; exact ⟨hR0u.1.mpr h, one_pos⟩
    · constructor
      · intro h
        rcases h with h | h
        · exact hR0u.2.2.mp h
        · exfalso; linarith
      · intro h; exact Or.inl (hR0u.2.2.mpr h)

/-- Exact polynomial characterization of the `(μc, k)` stability/instability regions `R0u < 1`
and `1 < R0u` (Section 4.6, Fig. 4.13). -/
theorem R0u_threshold_iff_k_μc {params : Params} (hp : params.IsPos) :
    (R0u params < 1 ↔
      params.β * params.k * params.d₁ * params.μc <
        (params.γ + params.μc) * (params.k + params.m + params.μc) *
          (params.d₁ * params.μc + params.p * params.m * params.μc +
            (1 - params.p) * params.m * params.d₁)) ∧
    (1 < R0u params ↔
      (params.γ + params.μc) * (params.k + params.m + params.μc) *
          (params.d₁ * params.μc + params.p * params.m * params.μc +
            (1 - params.p) * params.m * params.d₁) <
        params.β * params.k * params.d₁ * params.μc) := by
  have h1p := hp.isBiological.one_sub_p_nonneg
  rw [R0u_eq_explicit hp.isBiological hp.1]
  rcases hp with ⟨_, _, hμ, hm, hp0, _, hk, hγ, hd⟩
  have hden : 0 < (params.γ + params.μc) * (params.k + params.m + params.μc) *
      (params.d₁ * params.μc + params.p * params.m * params.μc +
        (1 - params.p) * params.m * params.d₁) := by positivity
  exact ⟨div_lt_one hden, one_lt_div hden⟩

end ThresholdRegions

/-! ## 3. Chapter 4 Sensitivity & Threshold Source Discrepancy Witnesses -/

section Chapter04SensitivityDiscrepancies

/-- **Source discrepancy witness for `chapter04.tex:457, 556, 582-584, 620` and
`discuission.tex:13`**:
1. Across every `params.IsPos`, `β` has normalized sensitivity index `1`, strictly exceeding
   `|sensitivityIndex (R0uWithk params) params.k|` and
   `|sensitivityIndex (R0uWithγ params) params.γ|` (refuting the classification of `β` as
   insensitive in Table 4.5 and `discuission.tex`).
2. `chapter04.tex:620`: there exist `params.IsPos` with `1 < R0 params` (`R0u params < 1 < R0r
   params`) at which the urban-active endemic equilibrium `endemicEquilibrium` (`Iu > 0`) cannot
   exist as a nonnegative equilibrium (`∀ x ∈ nonnegOrthant, 0 < totalPop x → seirField params x = 0
   → x .Iu = 0`). -/
theorem erratum_chapter04_sensitivity_discrepancies :
    (∀ {params : Params}, params.IsPos →
      sensitivityIndex (R0uWithβ params) params.β = 1 ∧
      |sensitivityIndex (R0uWithk params) params.k| <
        |sensitivityIndex (R0uWithβ params) params.β| ∧
      |sensitivityIndex (R0uWithγ params) params.γ| <
        |sensitivityIndex (R0uWithβ params) params.β|) ∧
    (∃ params : Params, params.IsPos ∧ 1 < R0 params ∧
      ∀ x ∈ ODE.nonnegOrthant Compartment, 0 < totalPop x → seirField params x = 0 →
        x .Iu = 0) := by
  refine ⟨fun {params} hp ↦ ?_, ?_⟩
  · have hβ := (hasDerivAt_R0uWithβ hp).2
    obtain ⟨_, _, hk0, hk1⟩ := hasDerivAt_R0uWithk hp
    obtain ⟨_, _, hγ1, hγ0⟩ := hasDerivAt_R0uWithγ hp
    refine ⟨hβ, ?_, ?_⟩
    · rw [hβ, abs_one, abs_of_pos hk0]; exact hk1
    · rw [hβ, abs_one, abs_of_neg hγ0]; linarith
  · obtain ⟨q, hq, hR0u, hR0r, hR0eq⟩ := erratum_chapter03_R0_not_dominant.2
    refine ⟨q, hq, hR0eq ▸ hR0r, fun x hx_nn hx_pos hx_eq ↦ ?_⟩
    rcases seirField_equilibria_classification hq hx_nn hx_pos hx_eq with
      rfl | ⟨hIu0, _⟩ | ⟨_, hR0u_gt, _⟩
    · rfl
    · exact hIu0
    · linarith

end Chapter04SensitivityDiscrepancies

end Papers.arxiv_2205_05618
