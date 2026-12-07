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

import Papers.arxiv_2205_05618.DFEStability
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
  `R0uWithμc`, `R0rWithμc`, together with exact `HasDerivAt` and `sensitivityIndex` theorems
  across all seven parameters (`hasDerivAt_R0uWith*`, `hasDerivAt_R0rWith*`,
  `sensitivityIndex_R0*`).
- **2D heat-plot threshold regions**: `betaThresholdUrban`, `betaThresholdRural`, `betaThreshold`,
  `R0u_threshold_iff_beta`, `R0_threshold_iff_beta`, `R0u_threshold_iff_k_μc`.
- **Infected-trajectory mean and MSE sensitivity protocol (Section 4.4)**: `totalInfected`,
  `trajectoryMean`, `trajectoryMSE`, `tendsto_trajectoryMean_and_mse_zero_of_tendsto_dfe`,
  `tendsto_trajectoryMean_and_mse_zero_of_beta_k_lt`, `paperParams_table44_beta_k_lt`,
  `R0u_paperParams_beta_one_tenth_gt_one`.
- **Sensitivity & threshold source discrepancies**: `erratum_chapter04_sensitivity_discrepancies`,
  `erratum_chapter04_trajectory_mse_discrepancies`.

## Source correspondence & discrepancies

- `Chapters/chapter04.tex` (Sections 4.4–4.6, lines 291–649) and
  `Appendices/Discussion and Conclusions/discuission.tex` (line 13).
- Source discrepancies:
  1. Under both `R0`-elasticity (`chapter04.tex:292`) and the paper's own infected-trajectory MSE
     protocol (`chapter04.tex:297`) over Table 4.4 Interval II `[0.00028, 0.1]` (Table 4.5
     `[0.0028, 0.1]`), `β` is sensitive (`sensitivityIndex = +1` and endpoint trajectory MSE
     `⊁ 0`), refuting Table 4.5 (`chapter04.tex:457, 582-584`); Figure 4.11 instead plotted
     `[0.0001, 0.0005]` and `[0.0005, 0.001]`, where `R0 < 1` and `trajectoryMSE → 0`.
  2. `chapter04.tex:355` concludes `μc` is insensitive on `[0.1, 0.5]` and `[0.5, 1]`,
     contradicting Table 4.5 (`chapter04.tex:597-599`) and `discuission.tex:13`.
  3. Table 4.4, Table 4.5, and Figures 4.9–4.13 report inconsistent parameter intervals, and
     `chapter04.tex:620` asserts global stability of `E₁` whenever `R₀ > 1` without `R_{0,u} > 1`.
-/

public section

namespace Papers.arxiv_2205_05618

open Filter Set
open scoped Topology

/-! ## 1. Normalized Forward Sensitivity Indices of `R0u` and `R0r` -/

section SensitivityIndices

/-- Normalized forward sensitivity index `Υ_θ^f = (θ / f θ) * deriv f θ`. -/
noncomputable def sensitivityIndex (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  θ / f θ * deriv f θ

theorem sensitivityIndex_def (f : ℝ → ℝ) (θ : ℝ) :
    sensitivityIndex f θ = θ / f θ * deriv f θ := by rfl

theorem sensitivityIndex_eq_of_hasDerivAt {f : ℝ → ℝ} {θ d : ℝ} (hf : HasDerivAt f d θ) :
    sensitivityIndex f θ = θ / f θ * d := by
  rw [sensitivityIndex_def, hf.deriv]

/-- Parameter-update slice replacing `b₁` by `x`. -/
noncomputable def R0uWithb₁ (params : Params) (x : ℝ) : ℝ :=
  R0u { params with b₁ := x }

/-- Defining equality for `R0uWithb₁`. -/
theorem R0uWithb₁_def (params : Params) (x : ℝ) :
    R0uWithb₁ params x = R0u { params with b₁ := x } := by
  exact (rfl : R0uWithb₁ params x = _)

/-- Parameter-update slice of `R0r` replacing `b₁` by `x`. -/
noncomputable def R0rWithb₁ (params : Params) (x : ℝ) : ℝ :=
  R0r { params with b₁ := x }

/-- Defining equality for `R0rWithb₁`. -/
theorem R0rWithb₁_def (params : Params) (x : ℝ) :
    R0rWithb₁ params x = R0r { params with b₁ := x } := by
  exact (rfl : R0rWithb₁ params x = _)

/-- Parameter-update slice of `R0u` replacing `β` by `x`. -/
noncomputable def R0uWithβ (params : Params) (x : ℝ) : ℝ :=
  R0u { params with β := x }

/-- Defining equality for `R0uWithβ`. -/
theorem R0uWithβ_def (params : Params) (x : ℝ) :
    R0uWithβ params x = R0u { params with β := x } := by
  exact (rfl : R0uWithβ params x = _)

/-- Parameter-update slice of `R0r` replacing `β` by `x`. -/
noncomputable def R0rWithβ (params : Params) (x : ℝ) : ℝ :=
  R0r { params with β := x }

/-- Defining equality for `R0rWithβ`. -/
theorem R0rWithβ_def (params : Params) (x : ℝ) :
    R0rWithβ params x = R0r { params with β := x } := by
  exact (rfl : R0rWithβ params x = _)

/-- Parameter-update slice of `R0u` replacing `k` by `x`. -/
noncomputable def R0uWithk (params : Params) (x : ℝ) : ℝ :=
  R0u { params with k := x }

/-- Defining equality for `R0uWithk`. -/
theorem R0uWithk_def (params : Params) (x : ℝ) :
    R0uWithk params x = R0u { params with k := x } := by
  exact (rfl : R0uWithk params x = _)

/-- Parameter-update slice of `R0r` replacing `k` by `x`. -/
noncomputable def R0rWithk (params : Params) (x : ℝ) : ℝ :=
  R0r { params with k := x }

/-- Defining equality for `R0rWithk`. -/
theorem R0rWithk_def (params : Params) (x : ℝ) :
    R0rWithk params x = R0r { params with k := x } := by
  exact (rfl : R0rWithk params x = _)

/-- Parameter-update slice of `R0u` replacing `γ` by `x`. -/
noncomputable def R0uWithγ (params : Params) (x : ℝ) : ℝ :=
  R0u { params with γ := x }

/-- Defining equality for `R0uWithγ`. -/
theorem R0uWithγ_def (params : Params) (x : ℝ) :
    R0uWithγ params x = R0u { params with γ := x } := by
  exact (rfl : R0uWithγ params x = _)

/-- Parameter-update slice of `R0r` replacing `γ` by `x`. -/
noncomputable def R0rWithγ (params : Params) (x : ℝ) : ℝ :=
  R0r { params with γ := x }

/-- Defining equality for `R0rWithγ`. -/
theorem R0rWithγ_def (params : Params) (x : ℝ) :
    R0rWithγ params x = R0r { params with γ := x } := by
  exact (rfl : R0rWithγ params x = _)

/-- Parameter-update slice of `R0u` replacing `m` by `x`. -/
noncomputable def R0uWithm (params : Params) (x : ℝ) : ℝ :=
  R0u { params with m := x }

/-- Defining equality for `R0uWithm`. -/
theorem R0uWithm_def (params : Params) (x : ℝ) :
    R0uWithm params x = R0u { params with m := x } := by
  exact (rfl : R0uWithm params x = _)

/-- Parameter-update slice of `R0r` replacing `m` by `x`. -/
noncomputable def R0rWithm (params : Params) (x : ℝ) : ℝ :=
  R0r { params with m := x }

/-- Defining equality for `R0rWithm`. -/
theorem R0rWithm_def (params : Params) (x : ℝ) :
    R0rWithm params x = R0r { params with m := x } := by
  exact (rfl : R0rWithm params x = _)

/-- Parameter-update slice of `R0u` replacing `d₁` by `x`. -/
noncomputable def R0uWithd₁ (params : Params) (x : ℝ) : ℝ :=
  R0u { params with d₁ := x }

/-- Defining equality for `R0uWithd₁`. -/
theorem R0uWithd₁_def (params : Params) (x : ℝ) :
    R0uWithd₁ params x = R0u { params with d₁ := x } := by
  exact (rfl : R0uWithd₁ params x = _)

/-- Parameter-update slice of `R0r` replacing `d₁` by `x`. -/
noncomputable def R0rWithd₁ (params : Params) (x : ℝ) : ℝ :=
  R0r { params with d₁ := x }

/-- Defining equality for `R0rWithd₁`. -/
theorem R0rWithd₁_def (params : Params) (x : ℝ) :
    R0rWithd₁ params x = R0r { params with d₁ := x } := by
  exact (rfl : R0rWithd₁ params x = _)

/-- Parameter-update slice of `R0u` replacing `μc` by `x`. -/
noncomputable def R0uWithμc (params : Params) (x : ℝ) : ℝ :=
  R0u { params with μc := x }

/-- Defining equality for `R0uWithμc`. -/
theorem R0uWithμc_def (params : Params) (x : ℝ) :
    R0uWithμc params x = R0u { params with μc := x } := by
  exact (rfl : R0uWithμc params x = _)

/-- Parameter-update slice of `R0r` replacing `μc` by `x`. -/
noncomputable def R0rWithμc (params : Params) (x : ℝ) : ℝ :=
  R0r { params with μc := x }

/-- Defining equality for `R0rWithμc`. -/
theorem R0rWithμc_def (params : Params) (x : ℝ) :
    R0rWithμc params x = R0r { params with μc := x } := by
  exact (rfl : R0rWithμc params x = _)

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

/-- Normalized sensitivity index `μc / (k + μc) ∈ (0, 1)` for `k ↦ R0r` when
`0 < (1 - p) * m`. -/
theorem sensitivityIndex_R0rWithk {params : Params} (hp : params.IsPos)
    (hpm : 0 < (1 - params.p) * params.m) :
    sensitivityIndex (R0rWithk params) params.k = params.μc / (params.k + params.μc) ∧
      0 < sensitivityIndex (R0rWithk params) params.k ∧
      sensitivityIndex (R0rWithk params) params.k < 1 := by
  have hd := (hasDerivAt_R0rWithk_and_γ hp).1
  have hdpr : 0 < dfePropRural params := by
    rw [dfePropRural_eq_explicit hp.isBiological hp.1]
    rcases hp with ⟨_, _, hμ, _, _, _, _, _, hd1⟩
    positivity
  rcases hp with ⟨_, hβ, hμ, _, _, _, hk, hγ, _⟩
  have hkμ : params.k + params.μc ≠ 0 := by positivity
  have hγμ : params.γ + params.μc ≠ 0 := by positivity
  have hsens : sensitivityIndex (R0rWithk params) params.k =
      params.μc / (params.k + params.μc) := by
    rw [sensitivityIndex_eq_of_hasDerivAt hd]
    change params.k / R0r params * _ = _
    rw [R0r_def]
    field_simp [hβ.ne', hdpr.ne', hk.ne', hkμ, hγμ]
  refine ⟨hsens, ?_, ?_⟩
  · rw [hsens]; positivity
  · rw [hsens, div_lt_one (by positivity)]; linarith

/-- Normalized sensitivity index `-γ / (γ + μc) ∈ (-1, 0)` for `γ ↦ R0r` when
`0 < (1 - p) * m`. -/
theorem sensitivityIndex_R0rWithγ {params : Params} (hp : params.IsPos)
    (hpm : 0 < (1 - params.p) * params.m) :
    sensitivityIndex (R0rWithγ params) params.γ = -params.γ / (params.γ + params.μc) ∧
      -1 < sensitivityIndex (R0rWithγ params) params.γ ∧
      sensitivityIndex (R0rWithγ params) params.γ < 0 := by
  have hd := (hasDerivAt_R0rWithk_and_γ hp).2
  have hdpr : 0 < dfePropRural params := by
    rw [dfePropRural_eq_explicit hp.isBiological hp.1]
    rcases hp with ⟨_, _, hμ, _, _, _, _, _, hd1⟩
    positivity
  rcases hp with ⟨_, hβ, hμ, _, _, _, hk, hγ, _⟩
  have hkμ : params.k + params.μc ≠ 0 := by positivity
  have hγμ : params.γ + params.μc ≠ 0 := by positivity
  have hsens : sensitivityIndex (R0rWithγ params) params.γ =
      -params.γ / (params.γ + params.μc) := by
    rw [sensitivityIndex_eq_of_hasDerivAt hd]
    change params.γ / R0r params * _ = _
    rw [R0r_def]
    field_simp [hβ.ne', hdpr.ne', hk.ne', hkμ, hγμ]
  refine ⟨hsens, ?_, ?_⟩
  · rw [hsens, lt_div_iff₀ (by positivity)]; linarith
  · rw [hsens, div_neg_iff]; right; exact ⟨by linarith, by positivity⟩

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

/-- Normalized sensitivity index `p * m * μc / D ∈ [0, 1)` for `d₁ ↦ R0u`. -/
theorem sensitivityIndex_R0uWithd₁ {params : Params} (hp : params.IsPos) :
    let D := params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁
    sensitivityIndex (R0uWithd₁ params) params.d₁ = params.p * params.m * params.μc / D := by
  have hd := hasDerivAt_R0uWithd₁ hp
  have hp_bio := hp.isBiological
  have h1p := hp_bio.one_sub_p_nonneg
  rcases hp with ⟨hb₁, hβ, hμ, hm, hp0, _, hk, hγ, hd1⟩
  have hD : params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁ ≠ 0 := by positivity
  have hγμ : params.γ + params.μc ≠ 0 := by positivity
  have hkmμ : params.k + params.m + params.μc ≠ 0 := by positivity
  rw [sensitivityIndex_eq_of_hasDerivAt hd]
  change params.d₁ / R0u params * _ = _
  rw [R0u_eq_explicit hp_bio hb₁]
  field_simp [hβ.ne', hk.ne', hd1.ne', hμ.ne', hγμ, hkmμ, hD]

/-- Exact `HasDerivAt` and normalized sensitivity index `p * m * μc / D` (when
`0 < (1 - p) * m`) for `d₁ ↦ R0r`. -/
theorem hasDerivAt_R0rWithd₁ {params : Params} (hp : params.IsPos) :
    let D := params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁
    HasDerivAt (R0rWithd₁ params)
        (params.β * params.k * (1 - params.p) * params.m * params.p * params.m * params.μc /
          ((params.γ + params.μc) * (params.k + params.μc) * D ^ 2)) params.d₁ ∧
      (0 < (1 - params.p) * params.m →
        sensitivityIndex (R0rWithd₁ params) params.d₁ = params.p * params.m * params.μc / D) := by
  have hd_pos := hp.2.2.2.2.2.2.2.2
  have hp_bio := hp.isBiological
  have h1p := hp_bio.one_sub_p_nonneg
  have hμ := hp.2.2.1; have hm := hp.2.2.2.1; have hp0 := hp.2.2.2.2.1
  have hkμ : params.k + params.μc ≠ 0 := by
    have := hp.2.2.2.2.2.2.1; positivity
  have hγμ : params.γ + params.μc ≠ 0 := by
    have := hp.2.2.2.2.2.2.2.1; positivity
  have hev : R0rWithd₁ params =ᶠ[𝓝 params.d₁] fun x ↦
      (params.β * params.k * (1 - params.p) * params.m /
        ((params.γ + params.μc) * (params.k + params.μc))) *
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
    rw [R0rWithd₁, R0r_eq_explicit hxp hp.1]
    field_simp [hγμ, hkμ, hden_x]
    ring
  have hden : (params.μc + (1 - params.p) * params.m) * params.d₁ +
      params.p * params.m * params.μc ≠ 0 := by positivity
  have hq := (hasDerivAt_id' params.d₁).div
    (((hasDerivAt_id' params.d₁).const_mul (params.μc + (1 - params.p) * params.m)).add_const
      (params.p * params.m * params.μc)) hden
  have hD : params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁ ≠ 0 := by positivity
  have hd : HasDerivAt (R0rWithd₁ params)
      (params.β * params.k * (1 - params.p) * params.m * params.p * params.m * params.μc /
        ((params.γ + params.μc) * (params.k + params.μc) *
          (params.d₁ * params.μc + params.p * params.m * params.μc +
            (1 - params.p) * params.m * params.d₁) ^ 2)) params.d₁ := by
    refine ((hq.const_mul _).congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp [hγμ, hkμ, hden, hD]; ring
  refine ⟨hd, fun hpm ↦ ?_⟩
  rw [sensitivityIndex_eq_of_hasDerivAt hd]
  rcases hp with ⟨hb₁, hβ, _, _, _, _, hk, hγ, hd1⟩
  change params.d₁ / R0r params * _ = _
  rw [R0r_eq_explicit hp_bio hb₁]
  field_simp [hβ.ne', hk.ne', hd1.ne', hpm.ne', left_ne_zero_of_mul hpm.ne', hγμ, hkμ, hD]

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

/-- Normalized sensitivity index `-m * (D + (k + m + μc) * c) / ((k + m + μc) * D) < 0` for
`m ↦ R0u` when `0 < m`. -/
theorem sensitivityIndex_R0uWithm {params : Params} (hp : params.IsPos) (hm_pos : 0 < params.m) :
    let D := params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁
    let c := params.p * params.μc + (1 - params.p) * params.d₁
    sensitivityIndex (R0uWithm params) params.m =
      -(params.m * (D + (params.k + params.m + params.μc) * c) /
        ((params.k + params.m + params.μc) * D)) := by
  have hd := hasDerivAt_R0uWithm hp hm_pos
  have hp_bio := hp.isBiological
  have h1p := hp_bio.one_sub_p_nonneg
  rcases hp with ⟨hb₁, hβ, hμ, hm, hp0, _, hk, hγ, hd1⟩
  have hD : params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁ ≠ 0 := by positivity
  have hγμ : params.γ + params.μc ≠ 0 := by positivity
  have hkmμ : params.k + params.m + params.μc ≠ 0 := by positivity
  rw [sensitivityIndex_eq_of_hasDerivAt hd]
  change params.m / R0u params * _ = _
  rw [R0u_eq_explicit hp_bio hb₁]
  field_simp [hβ.ne', hk.ne', hd1.ne', hμ.ne', hγμ, hkmμ, hD]

/-- Exact `HasDerivAt` and normalized sensitivity index `d₁ * μc / D ∈ (0, 1]` (when
`0 < (1 - p) * m`) for `m ↦ R0r`. -/
theorem hasDerivAt_R0rWithm {params : Params} (hp : params.IsPos) :
    let D := params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁
    HasDerivAt (R0rWithm params)
        (params.β * params.k * (1 - params.p) * params.d₁ ^ 2 * params.μc /
          ((params.γ + params.μc) * (params.k + params.μc) * D ^ 2)) params.m ∧
      (0 < (1 - params.p) * params.m →
        sensitivityIndex (R0rWithm params) params.m = params.d₁ * params.μc / D) := by
  have hp_bio := hp.isBiological
  have h1p := hp_bio.one_sub_p_nonneg
  have hb₁ := hp.1; have hμ := hp.2.2.1; have hm := hp.2.2.2.1; have hp0 := hp.2.2.2.2.1
  have hk := hp.2.2.2.2.2.2.1; have hγ := hp.2.2.2.2.2.2.2.1; have hd1 := hp.2.2.2.2.2.2.2.2
  have hkμ : params.k + params.μc ≠ 0 := by positivity
  have hγμ : params.γ + params.μc ≠ 0 := by positivity
  have hD_pos : 0 < params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁ := by positivity
  have hμm_cont : ContinuousAt (fun x : ℝ ↦ params.μc + x) params.m :=
    continuousAt_const.add continuousAt_id
  have hD_cont : ContinuousAt (fun x : ℝ ↦
      params.d₁ * params.μc + params.p * x * params.μc + (1 - params.p) * x * params.d₁)
      params.m := by fun_prop
  have hev : R0rWithm params =ᶠ[𝓝 params.m] fun x ↦
      (params.β * params.k * (1 - params.p) * params.d₁ /
        ((params.γ + params.μc) * (params.k + params.μc))) *
        (x / ((params.p * params.μc + (1 - params.p) * params.d₁) * x +
          params.d₁ * params.μc)) := by
    filter_upwards [hμm_cont.eventually_ne (by positivity),
      hD_cont.eventually_ne hD_pos.ne'] with x hxμm hxD
    have hD_x : (params.p * params.μc + (1 - params.p) * params.d₁) * x +
        params.d₁ * params.μc ≠ 0 := by
      rwa [show (params.p * params.μc + (1 - params.p) * params.d₁) * x + params.d₁ * params.μc =
        params.d₁ * params.μc + params.p * x * params.μc + (1 - params.p) * x * params.d₁ by ring]
    have htot : totalPop (dfe { params with m := x }) =
        params.b₁ * ((params.p * params.μc + (1 - params.p) * params.d₁) * x +
          params.d₁ * params.μc) / (params.d₁ * params.μc * (params.μc + x)) := by
      rw [totalPop_def, sum_compartment]
      simp only [dfe_Su, dfe_Eu, dfe_Iu, dfe_Ru, dfe_Qr, dfe_Sr, dfe_Er, dfe_Ir, dfe_Rr]
      field_simp [hd1.ne', hμ.ne', hxμm]
      ring
    simp only [R0rWithm, R0r_def, dfePropRural_def, htot, dfe_Sr]
    field_simp [hb₁.ne', hμ.ne', hd1.ne', hkμ, hγμ, hxμm, hD_x]
  set c := params.p * params.μc + (1 - params.p) * params.d₁
  have hden : c * params.m + params.d₁ * params.μc ≠ 0 := by
    rw [show c * params.m + params.d₁ * params.μc =
      params.d₁ * params.μc + params.p * params.m * params.μc +
        (1 - params.p) * params.m * params.d₁ by dsimp [c]; ring]
    exact hD_pos.ne'
  have hq := (hasDerivAt_id' params.m).div
    (((hasDerivAt_id' params.m).const_mul c).add_const (params.d₁ * params.μc)) hden
  have hD : params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁ ≠ 0 := hD_pos.ne'
  have hd : HasDerivAt (R0rWithm params)
      (params.β * params.k * (1 - params.p) * params.d₁ ^ 2 * params.μc /
        ((params.γ + params.μc) * (params.k + params.μc) *
          (params.d₁ * params.μc + params.p * params.m * params.μc +
            (1 - params.p) * params.m * params.d₁) ^ 2)) params.m := by
    refine ((hq.const_mul _).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [c] at hden ⊢
    field_simp [hkμ, hγμ, hden, hD]; ring
  refine ⟨hd, fun hpm ↦ ?_⟩
  rw [sensitivityIndex_eq_of_hasDerivAt hd]
  change params.m / R0r params * _ = _
  rw [R0r_eq_explicit hp_bio hb₁]
  field_simp [hp.2.1.ne', hk.ne', hd1.ne', hpm.ne', hγμ, hkμ, hD]
  rw [mul_comm params.m (1 - params.p), div_self hpm.ne']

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

/-- Normalized sensitivity index for `μc ↦ R0u`. -/
theorem sensitivityIndex_R0uWithμc {params : Params} (hp : params.IsPos) :
    let A := params.γ + params.μc
    let B := params.k + params.m + params.μc
    let D := params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁
    let dD := params.d₁ + params.p * params.m
    sensitivityIndex (R0uWithμc params) params.μc =
      (A * B * D - params.μc * (B * D + A * D + A * B * dD)) / (A * B * D) := by
  have hd := hasDerivAt_R0uWithμc hp
  have hp_bio := hp.isBiological
  have h1p := hp_bio.one_sub_p_nonneg
  rcases hp with ⟨hb₁, hβ, hμ, hm, hp0, _, hk, hγ, hd1⟩
  have hA : params.γ + params.μc ≠ 0 := by positivity
  have hB : params.k + params.m + params.μc ≠ 0 := by positivity
  have hD : params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁ ≠ 0 := by positivity
  rw [sensitivityIndex_eq_of_hasDerivAt hd]
  change params.μc / R0u params * _ = _
  rw [R0u_eq_explicit hp_bio hb₁]
  field_simp [hβ.ne', hk.ne', hd1.ne', hμ.ne', hA, hB, hD]

/-- Exact `HasDerivAt` and normalized sensitivity index (when `0 < (1 - p) * m`, showing `< 0`)
for `μc ↦ R0r` at `params.IsPos`. -/
theorem hasDerivAt_R0rWithμc {params : Params} (hp : params.IsPos) :
    let A := params.γ + params.μc
    let B := params.k + params.μc
    let D := params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁
    let dD := params.d₁ + params.p * params.m
    HasDerivAt (R0rWithμc params)
        (-(params.β * params.k * (1 - params.p) * params.m * params.d₁ *
            (B * D + A * D + A * B * dD) /
          (A * B * D) ^ 2)) params.μc ∧
      (0 < (1 - params.p) * params.m →
        sensitivityIndex (R0rWithμc params) params.μc =
          -(params.μc * (B * D + A * D + A * B * dD) / (A * B * D)) ∧
        sensitivityIndex (R0rWithμc params) params.μc < 0) := by
  have hev : R0rWithμc params =ᶠ[𝓝 params.μc] fun x ↦
      (params.β * params.k * (1 - params.p) * params.m * params.d₁) *
        ((params.γ + x) * (params.k + x) *
          (params.d₁ * x + params.p * params.m * x + (1 - params.p) * params.m * params.d₁))⁻¹ := by
    filter_upwards [Ioi_mem_nhds hp.2.2.1] with x hx
    have hxp : ({ params with μc := x } : Params).IsBiological :=
      ⟨hp.isBiological.1, hp.isBiological.2.1, hx, hp.isBiological.2.2.2.1,
        hp.isBiological.2.2.2.2.1, hp.isBiological.2.2.2.2.2.1, hp.isBiological.2.2.2.2.2.2.1,
        hp.isBiological.2.2.2.2.2.2.2.1, hp.isBiological.2.2.2.2.2.2.2.2⟩
    rw [R0rWithμc, R0r_eq_explicit hxp hp.1, div_eq_mul_inv]
  have hp_bio := hp.isBiological
  have h1p := hp_bio.one_sub_p_nonneg
  have hb₁ := hp.1; have hβ := hp.2.1; have hμ := hp.2.2.1; have hm := hp.2.2.2.1
  have hp0 := hp.2.2.2.2.1; have hk := hp.2.2.2.2.2.2.1; have hγ := hp.2.2.2.2.2.2.2.1
  have hd1 := hp.2.2.2.2.2.2.2.2
  set A := params.γ + params.μc
  set B := params.k + params.μc
  set D := params.d₁ * params.μc + params.p * params.m * params.μc +
    (1 - params.p) * params.m * params.d₁
  have hden : A * B * D ≠ 0 := by positivity
  have hA_d : HasDerivAt (fun x : ℝ ↦ params.γ + x) 1 params.μc :=
    (hasDerivAt_id' params.μc).const_add params.γ
  have hB_d : HasDerivAt (fun x : ℝ ↦ params.k + x) 1 params.μc :=
    (hasDerivAt_id' params.μc).const_add params.k
  have hD_d : HasDerivAt (fun x : ℝ ↦ params.d₁ * x + params.p * params.m * x +
      (1 - params.p) * params.m * params.d₁) (params.d₁ + params.p * params.m) params.μc := by
    have h1 := ((hasDerivAt_id' params.μc).const_mul params.d₁).congr_deriv (mul_one _)
    have h2 := ((hasDerivAt_id' params.μc).const_mul (params.p * params.m)).congr_deriv (mul_one _)
    exact (h1.add h2).add_const ((1 - params.p) * params.m * params.d₁)
  have hden_d : HasDerivAt (fun x ↦ (params.γ + x) * (params.k + x) *
      (params.d₁ * x + params.p * params.m * x + (1 - params.p) * params.m * params.d₁))
      ((1 * B + A * 1) * D + (A * B) * (params.d₁ + params.p * params.m)) params.μc :=
    (hA_d.mul hB_d).mul hD_d
  have hd : HasDerivAt (R0rWithμc params)
      (-(params.β * params.k * (1 - params.p) * params.m * params.d₁ *
          (B * D + A * D + A * B * (params.d₁ + params.p * params.m)) /
        (A * B * D) ^ 2)) params.μc := by
    refine (((hden_d.inv hden).const_mul
      (params.β * params.k * (1 - params.p) * params.m * params.d₁)).congr_of_eventuallyEq
      hev).congr_deriv ?_
    dsimp only [A, B, D] at hden ⊢
    field_simp [hden]
  refine ⟨hd, fun hpm ↦ ?_⟩
  have hsens : sensitivityIndex (R0rWithμc params) params.μc =
      -(params.μc * (B * D + A * D + A * B * (params.d₁ + params.p * params.m)) /
        (A * B * D)) := by
    rw [sensitivityIndex_eq_of_hasDerivAt hd]
    change params.μc / R0r params * _ = _
    rw [R0r_eq_explicit hp_bio hb₁]
    dsimp only [A, B, D] at hden ⊢
    field_simp [hβ.ne', hk.ne', hd1.ne', hpm.ne', hden]
    rw [div_self hpm.ne']
  refine ⟨hsens, ?_⟩
  rw [hsens, neg_lt_zero]
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hD : 0 < D := by positivity
  have hdD : 0 < params.d₁ + params.p * params.m := by positivity
  positivity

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

/-- Defining equality for `betaThresholdUrban`. -/
theorem betaThresholdUrban_def (params : Params) :
    betaThresholdUrban params =
      (params.γ + params.μc) * (params.k + params.m + params.μc) /
        (dfePropUrban params * params.k) := by rfl

/-- Defining equality for `betaThresholdRural`. -/
theorem betaThresholdRural_def (params : Params) :
    betaThresholdRural params =
      (params.γ + params.μc) * (params.k + params.μc) / (dfePropRural params * params.k) := by rfl

/-- Defining equality for `betaThreshold`. -/
theorem betaThreshold_def (params : Params) :
    betaThreshold params =
      if 0 < dfePropRural params then min (betaThresholdUrban params) (betaThresholdRural params)
      else betaThresholdUrban params := by rfl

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
and `1 < R0u` (Section 4.6, Fig. 4.14). -/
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

/-! ## 3. Infected-Trajectory Mean and MSE Sensitivity Protocol (Section 4.4) -/

section TrajectorySensitivity

/-- Total infected population `I_u + I_r` (`chapter04.tex:297, 355`). -/
def totalInfected (x : EuclideanSpace ℝ Compartment) : ℝ :=
  x .Iu + x .Ir

theorem totalInfected_def (x : EuclideanSpace ℝ Compartment) :
    totalInfected x = x .Iu + x .Ir := by rfl

theorem totalInfected_nonneg {x : EuclideanSpace ℝ Compartment}
    (hx : x ∈ ODE.nonnegOrthant Compartment) : 0 ≤ totalInfected x :=
  add_nonneg (hx .Iu) (hx .Ir)

@[simp, grind =]
theorem totalInfected_dfe (params : Params) : totalInfected (dfe params) = 0 := by
  simp [totalInfected_def]

theorem tendsto_totalInfected_zero_of_tendsto_dfe {params : Params}
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : Tendsto x atTop (𝓝 (dfe params))) :
    Tendsto (fun t ↦ totalInfected (x t)) atTop (𝓝 0) := by
  have hIu : Tendsto (fun t ↦ x t .Iu) atTop (𝓝 (dfe params .Iu)) :=
    (PiLp.continuous_apply 2 (fun _ : Compartment ↦ ℝ) Compartment.Iu).continuousAt.tendsto.comp
      hx
  have hIr : Tendsto (fun t ↦ x t .Ir) atTop (𝓝 (dfe params .Ir)) :=
    (PiLp.continuous_apply 2 (fun _ : Compartment ↦ ℝ) Compartment.Ir).continuousAt.tendsto.comp
      hx
  simp only [dfe_Iu, dfe_Ir] at hIu hIr
  simpa only [totalInfected_def, add_zero] using hIu.add hIr

private lemma tendsto_sum_fin_zero : ∀ {n : ℕ} (f : Fin n → ℝ → ℝ),
    (∀ i, Tendsto (f i) atTop (𝓝 0)) → Tendsto (fun t ↦ ∑ i : Fin n, f i t) atTop (𝓝 0)
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    have h0 := hf 0
    have hr := tendsto_sum_fin_zero (fun i : Fin n ↦ f i.succ) (fun i ↦ hf i.succ)
    have hadd : Tendsto (fun t ↦ f 0 t + ∑ i : Fin n, f i.succ t) atTop (𝓝 (0 + 0)) := h0.add hr
    simp only [add_zero] at hadd
    have heq : (fun t ↦ ∑ i : Fin (n + 1), f i t) = fun t ↦ f 0 t + ∑ i : Fin n, f i.succ t := by
      funext t; exact Fin.sum_univ_succ (fun i ↦ f i t)
    rwa [heq]

/-- Sample mean of the total infected population across `n` parameter-varied trajectories at time
`t` (`chapter04.tex:297`), totalized to `0` when `n = 0`. -/
noncomputable def trajectoryMean {n : ℕ}
    (trajs : Fin n → ℝ → EuclideanSpace ℝ Compartment) (t : ℝ) : ℝ :=
  if n = 0 then 0 else (∑ i : Fin n, totalInfected (trajs i t)) / n

theorem trajectoryMean_def {n : ℕ}
    (trajs : Fin n → ℝ → EuclideanSpace ℝ Compartment) (t : ℝ) :
    trajectoryMean trajs t =
      if n = 0 then 0 else (∑ i : Fin n, totalInfected (trajs i t)) / n := by rfl

/-- Mean squared error (sample variance across parameter grid) of the total infected population at
time `t` (`chapter04.tex:297, 355`), totalized to `0` when `n = 0`. -/
noncomputable def trajectoryMSE {n : ℕ}
    (trajs : Fin n → ℝ → EuclideanSpace ℝ Compartment) (t : ℝ) : ℝ :=
  if n = 0 then 0 else (∑ i : Fin n, (totalInfected (trajs i t) - trajectoryMean trajs t) ^ 2) / n

theorem trajectoryMSE_def {n : ℕ}
    (trajs : Fin n → ℝ → EuclideanSpace ℝ Compartment) (t : ℝ) :
    trajectoryMSE trajs t =
      if n = 0 then 0 else
        (∑ i : Fin n, (totalInfected (trajs i t) - trajectoryMean trajs t) ^ 2) / n := by rfl

theorem trajectoryMSE_nonneg {n : ℕ}
    (trajs : Fin n → ℝ → EuclideanSpace ℝ Compartment) (t : ℝ) :
    0 ≤ trajectoryMSE trajs t := by
  rw [trajectoryMSE_def]
  split_ifs with hn
  · exact le_rfl
  · positivity

theorem trajectoryMSE_two (trajs : Fin 2 → ℝ → EuclideanSpace ℝ Compartment) (t : ℝ) :
    trajectoryMSE trajs t =
      (totalInfected (trajs 1 t) - totalInfected (trajs 0 t)) ^ 2 / 4 := by
  simp only [trajectoryMSE_def, trajectoryMean_def, OfNat.ofNat_ne_zero, ↓reduceIte,
    Fin.sum_univ_two, Fin.isValue, Nat.cast_ofNat]
  ring

/-- If every trajectory in an ensemble converges to its DFE, both the mean infected trajectory and
the trajectory MSE converge to `0` as `t → ∞`. -/
theorem tendsto_trajectoryMean_and_mse_zero_of_tendsto_dfe {n : ℕ} (hn : 0 < n)
    (paramGrid : Fin n → Params) (trajs : Fin n → ℝ → EuclideanSpace ℝ Compartment)
    (hconv : ∀ i : Fin n, Tendsto (trajs i) atTop (𝓝 (dfe (paramGrid i)))) :
    Tendsto (trajectoryMean trajs) atTop (𝓝 0) ∧
      Tendsto (trajectoryMSE trajs) atTop (𝓝 0) := by
  have hI : ∀ i : Fin n, Tendsto (fun t ↦ totalInfected (trajs i t)) atTop (𝓝 0) :=
    fun i ↦ tendsto_totalInfected_zero_of_tendsto_dfe (hconv i)
  have hsum : Tendsto (fun t ↦ ∑ i : Fin n, totalInfected (trajs i t)) atTop (𝓝 0) :=
    tendsto_sum_fin_zero (fun i t ↦ totalInfected (trajs i t)) hI
  have hmean : Tendsto (trajectoryMean trajs) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t ↦ (∑ i : Fin n, totalInfected (trajs i t)) / n) atTop (𝓝 0) := by
      simpa only [zero_div] using hsum.div_const (n : ℝ)
    have heq : trajectoryMean trajs = fun t ↦ (∑ i : Fin n, totalInfected (trajs i t)) / n := by
      funext t; simp only [trajectoryMean_def, hn.ne', ↓reduceIte]
    rwa [heq]
  have hsq : ∀ i : Fin n,
      Tendsto (fun t ↦ (totalInfected (trajs i t) - trajectoryMean trajs t) ^ 2) atTop (𝓝 0) := by
    intro i
    simpa only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      ((hI i).sub hmean).pow 2
  have hsum_sq :
      Tendsto (fun t ↦ ∑ i : Fin n, (totalInfected (trajs i t) - trajectoryMean trajs t) ^ 2)
        atTop (𝓝 0) :=
    tendsto_sum_fin_zero (fun i t ↦ (totalInfected (trajs i t) - trajectoryMean trajs t) ^ 2) hsq
  have hmse : Tendsto (trajectoryMSE trajs) atTop (𝓝 0) := by
    have hdiv :
        Tendsto (fun t ↦
          (∑ i : Fin n, (totalInfected (trajs i t) - trajectoryMean trajs t) ^ 2) / n)
          atTop (𝓝 0) := by
      simpa only [zero_div] using hsum_sq.div_const (n : ℝ)
    have heq : trajectoryMSE trajs =
        fun t ↦ (∑ i : Fin n, (totalInfected (trajs i t) - trajectoryMean trajs t) ^ 2) / n := by
      funext t; simp only [trajectoryMSE_def, hn.ne', ↓reduceIte]
    rwa [heq]
  exact ⟨hmean, hmse⟩

/-- Whenever every parameter sample in a finite grid satisfies `Params.IsPos` and
`β * k < (γ + μc) * (k + μc)`, unique global trajectories exist from any `x₀` in
`ODE.nonnegOrthant Compartment ∩ posPopRegion`, and both `trajectoryMean` and `trajectoryMSE`
converge to `0` as `t → ∞` (insensitivity under Section 4.4's MSE criterion). -/
theorem tendsto_trajectoryMean_and_mse_zero_of_beta_k_lt {n : ℕ} (hn : 0 < n)
    (paramGrid : Fin n → Params)
    (hpos : ∀ i : Fin n, (paramGrid i).IsPos)
    (hbk : ∀ i : Fin n, (paramGrid i).β * (paramGrid i).k <
      ((paramGrid i).γ + (paramGrid i).μc) * ((paramGrid i).k + (paramGrid i).μc))
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    (hx₀_pos : 0 < totalPop x₀) :
    (∃ trajs : Fin n → ℝ → EuclideanSpace ℝ Compartment,
      ∀ i : Fin n, IsGlobalSEIRSol (paramGrid i) x₀ (trajs i)) ∧
    (∀ trajs : Fin n → ℝ → EuclideanSpace ℝ Compartment,
      (∀ i : Fin n, IsGlobalSEIRSol (paramGrid i) x₀ (trajs i)) →
      Tendsto (trajectoryMean trajs) atTop (𝓝 0) ∧
        Tendsto (trajectoryMSE trajs) atTop (𝓝 0)) := by
  refine ⟨?_, fun trajs hsol ↦ ?_⟩
  · have hex : ∀ i : Fin n,
        ∃ x : ℝ → EuclideanSpace ℝ Compartment, IsGlobalSEIRSol (paramGrid i) x₀ x := fun i ↦ by
      obtain ⟨x, hx, _⟩ := existsUnique_globalSEIRSol (hpos i).isBiological hx₀ hx₀_pos
      exact ⟨x, hx⟩
    exact ⟨fun i ↦ Classical.choose (hex i), fun i ↦ Classical.choose_spec (hex i)⟩
  · exact tendsto_trajectoryMean_and_mse_zero_of_tendsto_dfe hn paramGrid trajs
      (fun i ↦ dfe_globalAttractor_of_beta_k_lt (hpos i) (hbk i) hx₀ (hsol i))

/-- Across all Table 4.4 / Figures 4.8–4.13 parameter sweeps around `paperParams p` (`p ∈ [0, 1]`)
except `β` Interval II (`[0.00028, 0.1]`), every sampled parameter set satisfies `Params.IsPos`
and `β * k < (γ + μc) * (k + μc)` (covering `b₁ > 0`, `m ≥ 0`, `d₁ > 0`, `μc > 0`,
`k > 0`, `γ > 0`, and `0 < β ≤ 0.001` as in Fig. 4.11). -/
theorem paperParams_table44_beta_k_lt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ b₁ > (0 : ℝ), let q := { paperParams p with b₁ := b₁ };
      q.IsPos ∧ q.β * q.k < (q.γ + q.μc) * (q.k + q.μc)) ∧
    (∀ m ≥ (0 : ℝ), let q := { paperParams p with m := m };
      q.IsPos ∧ q.β * q.k < (q.γ + q.μc) * (q.k + q.μc)) ∧
    (∀ d₁ > (0 : ℝ), let q := { paperParams p with d₁ := d₁ };
      q.IsPos ∧ q.β * q.k < (q.γ + q.μc) * (q.k + q.μc)) ∧
    (∀ μc > (0 : ℝ), let q := { paperParams p with μc := μc };
      q.IsPos ∧ q.β * q.k < (q.γ + q.μc) * (q.k + q.μc)) ∧
    (∀ k > (0 : ℝ), let q := { paperParams p with k := k };
      q.IsPos ∧ q.β * q.k < (q.γ + q.μc) * (q.k + q.μc)) ∧
    (∀ γ > (0 : ℝ), let q := { paperParams p with γ := γ };
      q.IsPos ∧ q.β * q.k < (q.γ + q.μc) * (q.k + q.μc)) ∧
    (∀ β : ℝ, 0 < β → β ≤ 0.001 → let q := { paperParams p with β := β };
      q.IsPos ∧ q.β * q.k < (q.γ + q.μc) * (q.k + q.μc)) := by
  have hbase := paperParams_isPos hp0 hp1
  rcases hbase with ⟨hb₁, hβ, hμ, hm, hp0', hp1', hk, hγ, hd⟩
  refine ⟨fun b₁ hb ↦ ⟨⟨hb, hβ, hμ, hm, hp0', hp1', hk, hγ, hd⟩, ?_⟩,
    fun m hm' ↦ ⟨⟨hb₁, hβ, hμ, hm', hp0', hp1', hk, hγ, hd⟩, ?_⟩,
    fun d₁ hd' ↦ ⟨⟨hb₁, hβ, hμ, hm, hp0', hp1', hk, hγ, hd'⟩, ?_⟩,
    fun μc hμ' ↦ ⟨⟨hb₁, hβ, hμ', hm, hp0', hp1', hk, hγ, hd⟩, ?_⟩,
    fun k hk' ↦ ⟨⟨hb₁, hβ, hμ, hm, hp0', hp1', hk', hγ, hd⟩, ?_⟩,
    fun γ hγ' ↦ ⟨⟨hb₁, hβ, hμ, hm, hp0', hp1', hk, hγ', hd⟩, ?_⟩,
    fun β hβ0 hβ1 ↦ ⟨⟨hb₁, hβ0, hμ, hm, hp0', hp1', hk, hγ, hd⟩, ?_⟩⟩
  · simp only [paperParams_β, paperParams_k, paperParams_γ, paperParams_μc]; norm_num
  · simp only [paperParams_β, paperParams_k, paperParams_γ, paperParams_μc]; norm_num
  · simp only [paperParams_β, paperParams_k, paperParams_γ, paperParams_μc]; norm_num
  · simp only [paperParams_β, paperParams_k, paperParams_γ]; nlinarith [sq_nonneg μc]
  · simp only [paperParams_β, paperParams_γ, paperParams_μc]; nlinarith
  · simp only [paperParams_β, paperParams_k, paperParams_μc]; nlinarith
  · simp only [paperParams_k, paperParams_γ, paperParams_μc]; nlinarith

/-- At the upper endpoint `β = 0.1` of Table 4.4 / Table 4.5 Interval II around `paperParams p`
(`p ∈ [0, 1]`), `{ paperParams p with β := 0.1 }` satisfies `Params.IsPos` and `1 < R0u`. -/
theorem R0u_paperParams_beta_one_tenth_gt_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := { paperParams p with β := 0.1 }
    q.IsPos ∧ 1 < R0u q := by
  have hbase := paperParams_isPos hp0 hp1
  rcases hbase with ⟨hb₁, _, hμ, hm, hp0', hp1', hk, hγ, hd⟩
  have hq : ({ paperParams p with β := 0.1 } : Params).IsPos :=
    ⟨hb₁, by norm_num, hμ, hm, hp0', hp1', hk, hγ, hd⟩
  refine ⟨hq, ?_⟩
  rw [R0u_eq_explicit hq.isBiological hq.1]
  have hden : 0 < ((0.0714 : ℝ) + 0.0062) * (0.1961 + 0.000182 + 0.0062) *
      (0.013 * 0.0062 + p * 0.000182 * 0.0062 + (1 - p) * 0.000182 * 0.013) := by
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    positivity
  simp only [paperParams_μc, paperParams_m, paperParams_p, paperParams_k, paperParams_γ,
    paperParams_d₁] at hden ⊢
  rw [one_lt_div hden]
  nlinarith

end TrajectorySensitivity

/-! ## 4. Chapter 4 Sensitivity & Threshold Source Discrepancy Witnesses -/

section Chapter04SensitivityDiscrepancies

/-- **Source discrepancy witness for `chapter04.tex:292, 457, 556, 582-584, 620` and
`discuission.tex:13`**:
1. Under the reproduction-number divergence criterion of `chapter04.tex:292`, across every
   `params.IsPos`, `β` has normalized sensitivity index `1`, strictly exceeding
   `|sensitivityIndex (R0uWithk params) params.k|` and
   `|sensitivityIndex (R0uWithγ params) params.γ|` (see also
   `erratum_chapter04_trajectory_mse_discrepancies` for the trajectory-MSE protocol of
   `chapter04.tex:297`).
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
    · exact dfe_Iu q
    · exact hIu0
    · linarith

private lemma constant_globalSEIRSol_of_eq_zero {params : Params}
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀_pos : 0 < totalPop x₀)
    (hx₀_eq : seirField params x₀ = 0) :
    IsGlobalSEIRSol params x₀ (fun _ ↦ x₀) := by
  refine ⟨rfl, fun t _ ↦ mem_posPopRegion_iff.mpr hx₀_pos, fun t _ ↦ ?_⟩
  simpa only [hx₀_eq] using hasDerivWithinAt_const t (Ici (0 : ℝ)) x₀

/-- **Trajectory-MSE source discrepancy witness for Section 4.4 (`chapter04.tex:297-609` and
`discuission.tex:13`)**:
1. Under Section 4.4's own trajectory-MSE protocol (`chapter04.tex:297`), across every `p ∈ [0, 1]`,
   on Table 4.4 Interval II `[0.00028, 0.1]` (and Table 4.5 `[0.0028, 0.1]`), setting
   `q₁ := { paperParams p with β := 0.1 }` and `x₀ := endemicEquilibrium q₁`, the endpoint
   trajectory ensemble `![paperParams p, q₁]` (and `![{ paperParams p with β := 0.0028 }, q₁]`)
   starting from `x₀` has `Tendsto (trajectoryMean trajs) atTop (𝓝 (totalInfected x₀ / 2))` and
   `Tendsto (trajectoryMSE trajs) atTop (𝓝 ((totalInfected x₀) ^ 2 / 4))` with
   `0 < (totalInfected x₀) ^ 2 / 4` (so `¬ Tendsto (trajectoryMSE trajs) atTop (𝓝 0)`),
   refuting Table 4.5's classification of `β` as insensitive (`chapter04.tex:457, 582-584`).
   In contrast, on Figure 4.11's plotted intervals `0.0001 ≤ β ≤ 0.001`, every finite sample grid
   satisfies `trajectoryMSE → 0`.
2. On Table 4.4's intervals `[0.1, 0.5]` and `[0.5, 1]` for `μc` around `paperParams p`, every
   finite parameter grid satisfies `trajectoryMSE → 0` (matching `chapter04.tex:355`, which
   contradicts Table 4.5 `chapter04.tex:597-599` and `discuission.tex:13`).
3. Table 4.4, Table 4.5, and Figures 4.9–4.13 disagree numerically on the interval endpoints for
   `k` (`0.05 < 0.2`, `1.33`), `β` (`0.00028 ≠ 0.0028`, `0.001 ≠ 0.1`), and `m` (`0.1 ≠ 1`,
   `1 < 2 < 3`). -/
theorem erratum_chapter04_trajectory_mse_discrepancies :
    (∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      let q₀ := paperParams p
      let q₀' := { paperParams p with β := 0.0028 }
      let q₁ := { paperParams p with β := 0.1 }
      let x₀ := endemicEquilibrium q₁
      x₀ ∈ posFeasibleRegion q₁ ∧ 0 < totalInfected x₀ ∧
        (∀ (q_low : Params), (q_low = q₀ ∨ q_low = q₀') →
          ∃ trajs : Fin 2 → ℝ → EuclideanSpace ℝ Compartment,
            (∀ i : Fin 2, IsGlobalSEIRSol (![q_low, q₁] i) x₀ (trajs i)) ∧
            Tendsto (trajectoryMean trajs) atTop (𝓝 (totalInfected x₀ / 2)) ∧
            Tendsto (trajectoryMSE trajs) atTop (𝓝 ((totalInfected x₀) ^ 2 / 4)) ∧
            ¬ Tendsto (trajectoryMSE trajs) atTop (𝓝 0)) ∧
        (∀ {n : ℕ}, 0 < n → ∀ betas : Fin n → ℝ,
          (∀ i, 0.0001 ≤ betas i ∧ betas i ≤ 0.001) →
          ∀ {y₀ : EuclideanSpace ℝ Compartment},
            y₀ ∈ ODE.nonnegOrthant Compartment → 0 < totalPop y₀ →
            ∀ trajs : Fin n → ℝ → EuclideanSpace ℝ Compartment,
              (∀ i, IsGlobalSEIRSol { paperParams p with β := betas i } y₀ (trajs i)) →
              Tendsto (trajectoryMean trajs) atTop (𝓝 0) ∧
                Tendsto (trajectoryMSE trajs) atTop (𝓝 0))) ∧
    (∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      ∀ {n : ℕ}, 0 < n → ∀ mus : Fin n → ℝ,
        (∀ i, 0.1 ≤ mus i ∧ mus i ≤ 1) →
        ∀ {y₀ : EuclideanSpace ℝ Compartment},
          y₀ ∈ ODE.nonnegOrthant Compartment → 0 < totalPop y₀ →
          ∀ trajs : Fin n → ℝ → EuclideanSpace ℝ Compartment,
            (∀ i, IsGlobalSEIRSol { paperParams p with μc := mus i } y₀ (trajs i)) →
            Tendsto (trajectoryMean trajs) atTop (𝓝 0) ∧
              Tendsto (trajectoryMSE trajs) atTop (𝓝 0)) ∧
    ((0.05 : ℝ) < 0.2 ∧ (0.00028 : ℝ) ≠ 0.0028 ∧ (0.001 : ℝ) < 0.1 ∧
      (0.1 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 3) := by
  refine ⟨fun {p} hp0 hp1 ↦ ?_, fun {p} hp0 hp1 {n} hn mus hmus {y₀} hy₀ hy₀_pos trajs hsol ↦ ?_,
    by norm_num⟩
  · obtain ⟨hq₁, hR0u⟩ := R0u_paperParams_beta_one_tenth_gt_one hp0 hp1
    set q₁ := { paperParams p with β := 0.1 }
    set x₀ := endemicEquilibrium q₁
    obtain ⟨hpop, hfield, hIu_pos, hfeas⟩ := seirField_endemicEquilibrium hq₁ hR0u
    have hx₀_nn : x₀ ∈ ODE.nonnegOrthant Compartment := hfeas.1.1
    have hx₀_pos : 0 < totalPop x₀ := hfeas.2
    have hinf_pos : 0 < totalInfected x₀ :=
      add_pos_of_pos_of_nonneg hIu_pos (hx₀_nn .Ir)
    refine ⟨hfeas, hinf_pos, ?_, ?_⟩
    · intro q_low hql
      have hql_prop : q_low.IsPos ∧ q_low.β * q_low.k <
          (q_low.γ + q_low.μc) * (q_low.k + q_low.μc) := by
        rcases hql with rfl | rfl
        · exact (paperParams_table44_beta_k_lt hp0 hp1).2.2.2.2.2.2 _
            (by norm_num) (by norm_num)
        · have hbase := paperParams_isPos hp0 hp1
          rcases hbase with ⟨hb₁, _, hμ, hm, hp0', hp1', hk, hγ, hd⟩
          exact ⟨⟨hb₁, by norm_num, hμ, hm, hp0', hp1', hk, hγ, hd⟩,
            by simp only [paperParams_k, paperParams_γ, paperParams_μc]; norm_num⟩
      obtain ⟨x_low, hx_low_sol, _⟩ :=
        existsUnique_globalSEIRSol hql_prop.1.isBiological hx₀_nn hx₀_pos
      let trajs : Fin 2 → ℝ → EuclideanSpace ℝ Compartment := ![x_low, fun _ ↦ x₀]
      have hsol : ∀ i : Fin 2, IsGlobalSEIRSol (![q_low, q₁] i) x₀ (trajs i) := fun i ↦ by
        fin_cases i
        · exact hx_low_sol
        · exact constant_globalSEIRSol_of_eq_zero hx₀_pos hfield
      have h0_tend : Tendsto (fun t ↦ totalInfected (trajs 0 t)) atTop (𝓝 0) :=
        tendsto_totalInfected_zero_of_tendsto_dfe
          (dfe_globalAttractor_of_beta_k_lt hql_prop.1 hql_prop.2 hx₀_nn hx_low_sol)
      have h1_const : (fun t ↦ totalInfected (trajs 1 t)) = fun _ ↦ totalInfected x₀ := rfl
      have hmean : Tendsto (trajectoryMean trajs) atTop (𝓝 (totalInfected x₀ / 2)) := by
        have hsum :
            Tendsto (fun t ↦ (totalInfected (trajs 0 t) + totalInfected (trajs 1 t)) / 2)
              atTop (𝓝 ((0 + totalInfected x₀) / 2)) :=
          (h0_tend.add tendsto_const_nhds).div_const 2
        have heq : trajectoryMean trajs =
            fun t ↦ (totalInfected (trajs 0 t) + totalInfected (trajs 1 t)) / 2 := by
          funext t
          simp only [trajectoryMean_def, OfNat.ofNat_ne_zero, ↓reduceIte, Fin.sum_univ_two,
            Fin.isValue, Nat.cast_ofNat]
        rw [heq]
        simpa only [zero_add] using hsum
      have hmse : Tendsto (trajectoryMSE trajs) atTop (𝓝 ((totalInfected x₀) ^ 2 / 4)) := by
        have hsub :
            Tendsto (fun t ↦ (totalInfected (trajs 1 t) - totalInfected (trajs 0 t)) ^ 2 / 4)
              atTop (𝓝 ((totalInfected x₀ - 0) ^ 2 / 4)) :=
          ((tendsto_const_nhds.sub h0_tend).pow 2).div_const 4
        have heq : trajectoryMSE trajs =
            fun t ↦ (totalInfected (trajs 1 t) - totalInfected (trajs 0 t)) ^ 2 / 4 :=
          funext (trajectoryMSE_two trajs)
        rw [heq]
        simpa only [sub_zero] using hsub
      have hne : ¬ Tendsto (trajectoryMSE trajs) atTop (𝓝 0) := by
        intro hzero
        have heq := tendsto_nhds_unique hmse hzero
        have hpos_sq : 0 < (totalInfected x₀) ^ 2 / 4 := by positivity
        linarith
      exact ⟨trajs, hsol, hmean, hmse, hne⟩
    · intro n hn betas hbetas y₀ hy₀ hy₀_pos trajs hsol
      have htbl := (paperParams_table44_beta_k_lt hp0 hp1).2.2.2.2.2.2
      exact (tendsto_trajectoryMean_and_mse_zero_of_beta_k_lt hn
        (fun i ↦ { paperParams p with β := betas i })
        (fun i ↦ (htbl (betas i) (by linarith [(hbetas i).1]) (hbetas i).2).1)
        (fun i ↦ (htbl (betas i) (by linarith [(hbetas i).1]) (hbetas i).2).2)
        hy₀ hy₀_pos).2 trajs hsol
  · have htbl := (paperParams_table44_beta_k_lt hp0 hp1).2.2.2.1
    exact (tendsto_trajectoryMean_and_mse_zero_of_beta_k_lt hn
      (fun i ↦ { paperParams p with μc := mus i })
      (fun i ↦ (htbl (mus i) (by linarith [(hmus i).1])).1)
      (fun i ↦ (htbl (mus i) (by linarith [(hmus i).1])).2)
      hy₀ hy₀_pos).2 trajs hsol

end Chapter04SensitivityDiscrepancies

end Papers.arxiv_2205_05618
