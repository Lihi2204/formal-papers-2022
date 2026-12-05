module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahmoud H. A. Saleh, Tarek M.
   Abed-Elhameed, "A new fractional model in Caputo sense for studying the dynamics of COVID-19
   spread in France", arXiv:2208.07717 (v1), https://arxiv.org/abs/2208.07717. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07717.GlobalStability

/-!
# Normalized Forward Sensitivity Analysis of `R₀` and France Case-Study Parameters

Formalizes Section 6 (`\label{sec111}`) and the analytical results of Section 7 (`\label{sec112}`)
of Saleh and Abed-Elhameed, *A new fractional model in Caputo sense for studying the dynamics of
COVID-19 spread in France* (`arXiv:2208.07717v1`):

- **Sensitivity indices (`\eqref{e112}`)**: closed-form formulas and biological sign theorems for
  $\Omega_\chi^{R_0} = (\partial R_0 / \partial \chi)(\chi / R_0)$ across all 14 parameters.
- **Precautionary-measure ordering (`\label{sec112}`)**: strict monotonicity of $R_0$ across
  $\beta \in \{0.204, 0.254, 0.304, 0.354, 0.404\}$ (`francePrecautionaryBetas`,
  `france_precautionary_basicReproNumber_strictMono`), all exceeding $4 > 1$.
- **French data and Table `\label{t102}` $\gamma_2$ analysis**: $P(0)$ ($N(0) = 65{,}273{,}511$,
  $S(0) = N(0) - (I(0) + H(0) + U(0) + R(0))$), `franceTableParams` ($\mu = 1/(83.13 \times 365)$),
  sign-reversal erratum (`erratum_table2_gamma2_sensitivity_sign_reversal` for
  $\Omega_{\delta_3}, \Omega_{\theta_3}, \Omega_{\gamma_2}, \Omega_m$), nonnegative
  `franceBiologicalParams` ($\gamma_2 = 0$), sensitivity-consistent
  `franceSensitivityConsistentParams` ($\gamma_2 = 1074 / 29440000$) matching all 13 Table 2
  indices (`franceSensitivityConsistentParams_table2_bounds`), and joint non-vacuity witnesses.

## Main declarations

- `Papers.«arxiv-2208.07717».sensitivityIndex`, `sensitivityIndex_basicReproNumber_*`, and sign
  theorems (`*_pos`, `*_nonneg`, `*_nonpos`, `*_μ_neg`, `*_τ_pos_iff`).
- `Papers.«arxiv-2208.07717».basicReproNumber_strictMono_β`, `basicReproNumber_strictMono_β_of_pos`,
  `francePrecautionaryBetas`, `france_precautionary_basicReproNumber_strictMono`.
- `Papers.«arxiv-2208.07717».naturalMortalityOfLifeExpectancy`, `franceInitialState`,
  `franceInitialState_totalPop`, `franceInitialState_S_eq_N_sub`, `franceTableParams`,
  `franceTableParams_μ_eq`, `franceBiologicalParams`, `franceSensitivityConsistentParams`,
  `erratum_table2_gamma2_sensitivity_sign_reversal`,
  `franceSensitivityConsistentParams_table2_bounds`, `subcriticalBiologicalParams`,
  `exists_joint_witness_subcritical_and_supercritical`.

## Formalization notes

Table `\label{t102}` (line 471) prints $\gamma_2 = -7.3793 \times 10^{-4}$, violating
$\gamma_2 \ge 0$ and reversing the signs of $\Omega_{\delta_3}^{R_0}, \Omega_{\theta_3}^{R_0},
\Omega_{\gamma_2}^{R_0}, \Omega_m^{R_0}$ (`erratum_table2_gamma2_sensitivity_sign_reversal`).
Alongside `franceTableParams` and `franceBiologicalParams` ($\gamma_2 = 0$),
`franceSensitivityConsistentParams` ($\gamma_2 = 1074 / 29440000$) satisfies `IsBiological` and
matches all 13 Table 2 sensitivity indices (`franceSensitivityConsistentParams_table2_bounds`).
See `Papers/arxiv-2208.07717/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2208_07717

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Normalized Forward Sensitivity Index `Ω_χ^{R₀}` -/

section SensitivityIndices

/-- Normalized forward sensitivity index of a scalar function `f : ℝ → ℝ` at parameter value `χ`:
`Ω_χ^f = (∂f / ∂χ) * (χ / f(χ))` (`arXiv:2208.07717v1`, Equation `\eqref{e112}`). -/
noncomputable def sensitivityIndex (f : ℝ → ℝ) (χ : ℝ) : ℝ :=
  deriv f χ * (χ / f χ)

/-- Definitional unfolding of `sensitivityIndex`. -/
lemma sensitivityIndex_def (f : ℝ → ℝ) (χ : ℝ) :
    sensitivityIndex f χ = deriv f χ * (χ / f χ) := rfl

/-- Sensitivity index of `R₀` with respect to recruitment rate `Λ`: `Ω_Λ^{R₀} = 0`. -/
theorem sensitivityIndex_basicReproNumber_Λ (p : SIHURParams) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with Λ := x }) p.Λ = 0 := by
  have hconst : (fun x ↦ basicReproNumber { p with Λ := x }) = fun _ ↦ basicReproNumber p := by
    ext x; rfl
  rw [sensitivityIndex_def, hconst, deriv_const, zero_mul]

/-- Sensitivity index of `R₀` with respect to transmission rate `β`: `Ω_β^{R₀} = 1`
(Table `\label{t102}`, line 454). -/
theorem sensitivityIndex_basicReproNumber_β {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with β := x }) p.β = 1 := by
  let c : ℝ := (1 / p.k₁) * (1 + p.q * (p.γ₁ / p.k₂) +
    p.m * ((p.γ₁ * p.τ + p.γ₂ * p.k₂) / (p.k₂ * p.k₃)))
  have hfun : (fun x ↦ basicReproNumber { p with β := x }) = fun x ↦ x * c := by
    ext x
    have hk₁x : ({ p with β := x } : SIHURParams).k₁ = p.k₁ := rfl
    have hk₂x : ({ p with β := x } : SIHURParams).k₂ = p.k₂ := rfl
    have hk₃x : ({ p with β := x } : SIHURParams).k₃ = p.k₃ := rfl
    rw [basicReproNumber_def, hk₁x, hk₂x, hk₃x]; dsimp only [c]; ring
  have hd : HasDerivAt (fun x ↦ basicReproNumber { p with β := x }) c p.β := by
    rw [hfun]; simpa using (hasDerivAt_id' p.β).mul_const c
  have hR₀_pos := basicReproNumber_pos hp
  rw [sensitivityIndex_def, hd.deriv]
  have hR₀_eq : basicReproNumber p = p.β * c := by
    rw [basicReproNumber_def]; dsimp only [c]; ring
  rw [hR₀_eq]
  have hc_ne : c ≠ 0 := by
    intro hc0; rw [hR₀_eq, hc0, mul_zero] at hR₀_pos; exact lt_irrefl 0 hR₀_pos
  field_simp [hp.hβ.ne', hc_ne]

/-- Sensitivity index of `R₀` with respect to hospitalized infectiousness multiplier `q`:
`Ω_q^{R₀} = R₂ / R₀`. -/
theorem sensitivityIndex_basicReproNumber_q {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with q := x }) p.q =
      reproR₂ p / basicReproNumber p := by
  have hk₁ := hp.k₁_pos; have hk₂ := hp.k₂_pos; have hk₃ := hp.k₃_pos
  let a : ℝ := reproR₁ p + reproR₃ p + reproR₄ p
  let b : ℝ := p.β * p.γ₁ / (p.k₁ * p.k₂)
  have hfun : (fun x ↦ basicReproNumber { p with q := x }) = fun x ↦ a + b * x := by
    ext x
    have hk₁x : ({ p with q := x } : SIHURParams).k₁ = p.k₁ := rfl
    have hk₂x : ({ p with q := x } : SIHURParams).k₂ = p.k₂ := rfl
    have hk₃x : ({ p with q := x } : SIHURParams).k₃ = p.k₃ := rfl
    have hsum := basicReproNumber_eq_sum (p := { p with q := x }) (hk₁x ▸ hk₁.ne')
      (hk₂x ▸ hk₂.ne') (hk₃x ▸ hk₃.ne')
    rw [hsum]
    dsimp only [a, b]
    simp only [reproR₁_def, reproR₂_def, reproR₃_def, reproR₄_def, hk₁x, hk₂x, hk₃x]
    ring
  have hd : HasDerivAt (fun x ↦ basicReproNumber { p with q := x }) b p.q := by
    rw [hfun]; simpa using ((hasDerivAt_id' p.q).const_mul b).const_add a
  rw [sensitivityIndex_def, hd.deriv]
  have hb_eq : b * p.q = reproR₂ p := by dsimp only [b]; rw [reproR₂_def]; ring
  calc b * (p.q / basicReproNumber p) = (b * p.q) / basicReproNumber p := by ring
    _ = reproR₂ p / basicReproNumber p := by rw [hb_eq]

private lemma sensitivityIndex_basicReproNumber_m_of_ne {p : SIHURParams}
    (hk₁ : p.k₁ ≠ 0) (hk₂ : p.k₂ ≠ 0) (hk₃ : p.k₃ ≠ 0) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with m := x }) p.m =
      (reproR₃ p + reproR₄ p) / basicReproNumber p := by
  let a : ℝ := reproR₁ p + reproR₂ p
  let b : ℝ := p.β * (p.γ₁ * p.τ / (p.k₁ * p.k₂ * p.k₃) + p.γ₂ / (p.k₁ * p.k₃))
  have hfun : (fun x ↦ basicReproNumber { p with m := x }) = fun x ↦ a + b * x := by
    ext x
    have hk₁x : ({ p with m := x } : SIHURParams).k₁ = p.k₁ := rfl
    have hk₂x : ({ p with m := x } : SIHURParams).k₂ = p.k₂ := rfl
    have hk₃x : ({ p with m := x } : SIHURParams).k₃ = p.k₃ := rfl
    have hsum := basicReproNumber_eq_sum (p := { p with m := x }) (hk₁x ▸ hk₁)
      (hk₂x ▸ hk₂) (hk₃x ▸ hk₃)
    rw [hsum]
    dsimp only [a, b]
    simp only [reproR₁_def, reproR₂_def, reproR₃_def, reproR₄_def, hk₁x, hk₂x, hk₃x]
    ring
  have hd : HasDerivAt (fun x ↦ basicReproNumber { p with m := x }) b p.m := by
    rw [hfun]; simpa using ((hasDerivAt_id' p.m).const_mul b).const_add a
  rw [sensitivityIndex_def, hd.deriv]
  have hb_eq : b * p.m = reproR₃ p + reproR₄ p := by
    dsimp only [b]; rw [reproR₃_def, reproR₄_def]; ring
  calc b * (p.m / basicReproNumber p) = (b * p.m) / basicReproNumber p := by ring
    _ = (reproR₃ p + reproR₄ p) / basicReproNumber p := by rw [hb_eq]

/-- Sensitivity index of `R₀` with respect to ICU infectiousness multiplier `m`:
`Ω_m^{R₀} = (R₃ + R₄) / R₀`. -/
theorem sensitivityIndex_basicReproNumber_m {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with m := x }) p.m =
      (reproR₃ p + reproR₄ p) / basicReproNumber p :=
  sensitivityIndex_basicReproNumber_m_of_ne hp.k₁_pos.ne' hp.k₂_pos.ne' hp.k₃_pos.ne'

/-- Sensitivity index of `R₀` with respect to recovery rate `θ₁`:
`Ω_{θ₁}^{R₀} = -θ₁ / k₁`. -/
theorem sensitivityIndex_basicReproNumber_θ₁ {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with θ₁ := x }) p.θ₁ = -p.θ₁ / p.k₁ := by
  have hk₁ := hp.k₁_pos; have hR₀ := basicReproNumber_pos hp
  let num : ℝ := p.β * (1 + p.q * (p.γ₁ / p.k₂) +
    p.m * ((p.γ₁ * p.τ + p.γ₂ * p.k₂) / (p.k₂ * p.k₃)))
  let rest₁ : ℝ := p.γ₁ + p.γ₂ + p.δ₁ + p.μ
  have hfun : (fun x ↦ basicReproNumber { p with θ₁ := x }) = fun x ↦ num / (x + rest₁) := by
    ext x
    have hk₁x : ({ p with θ₁ := x } : SIHURParams).k₁ = x + rest₁ := by
      rw [SIHURParams.k₁_def]; dsimp only [rest₁]; ring
    have hk₂x : ({ p with θ₁ := x } : SIHURParams).k₂ = p.k₂ := rfl
    have hk₃x : ({ p with θ₁ := x } : SIHURParams).k₃ = p.k₃ := rfl
    rw [basicReproNumber_def, hk₁x, hk₂x, hk₃x]; dsimp only [num]; ring
  have hk₁_eq : p.θ₁ + rest₁ = p.k₁ := by rw [SIHURParams.k₁_def]; dsimp only [rest₁]; ring
  have hd : HasDerivAt (fun x ↦ basicReproNumber { p with θ₁ := x }) (-num / p.k₁ ^ 2) p.θ₁ := by
    rw [hfun]
    have hden : HasDerivAt (fun x ↦ x + rest₁) 1 p.θ₁ := (hasDerivAt_id' p.θ₁).add_const rest₁
    have hdiv := (hasDerivAt_const p.θ₁ num).div hden (by rw [hk₁_eq]; exact hk₁.ne')
    refine hdiv.congr_deriv ?_
    rw [hk₁_eq]; ring
  rw [sensitivityIndex_def, hd.deriv]
  have hR₀_eq : basicReproNumber p = num / p.k₁ := by
    rw [basicReproNumber_def]; dsimp only [num]; ring
  rw [hR₀_eq]
  have hnum_ne : num ≠ 0 := by
    intro h0; rw [hR₀_eq, h0, zero_div] at hR₀; exact lt_irrefl 0 hR₀
  field_simp [hk₁.ne', hnum_ne]

/-- Sensitivity index of `R₀` with respect to COVID-19 mortality rate `δ₁`:
`Ω_{δ₁}^{R₀} = -δ₁ / k₁`. -/
theorem sensitivityIndex_basicReproNumber_δ₁ {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with δ₁ := x }) p.δ₁ = -p.δ₁ / p.k₁ := by
  let p' : SIHURParams := { p with θ₁ := p.δ₁, δ₁ := p.θ₁ }
  have hp' : p'.IsBiological := { hp with hθ₁ := hp.hδ₁, hδ₁ := hp.hθ₁ }
  have hk₁ : p'.k₁ = p.k₁ := by rw [SIHURParams.k₁_def, SIHURParams.k₁_def]; dsimp only [p']; ring
  have hfun : (fun x ↦ basicReproNumber { p' with θ₁ := x }) =
      fun x ↦ basicReproNumber { p with δ₁ := x } := by
    ext x
    simp only [basicReproNumber_def, SIHURParams.k₁_def, SIHURParams.k₂_def, SIHURParams.k₃_def]
    dsimp only [p']; ring
  have hθ : p'.θ₁ = p.δ₁ := rfl
  have hres := sensitivityIndex_basicReproNumber_θ₁ hp'
  rwa [hfun, hθ, hk₁] at hres

/-- Sensitivity index of `R₀` with respect to hospitalized recovery rate `θ₂`:
`Ω_{θ₂}^{R₀} = -(θ₂ / k₂) ((R₂ + R₃) / R₀)`. -/
theorem sensitivityIndex_basicReproNumber_θ₂ {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with θ₂ := x }) p.θ₂ =
      -(p.θ₂ / p.k₂) * ((reproR₂ p + reproR₃ p) / basicReproNumber p) := by
  have hk₁ := hp.k₁_pos; have hk₂ := hp.k₂_pos; have hk₃ := hp.k₃_pos
  let a : ℝ := reproR₁ p + reproR₄ p
  let num : ℝ := p.β * p.q * p.γ₁ / p.k₁ + p.β * p.m * p.γ₁ * p.τ / (p.k₁ * p.k₃)
  let rest₂ : ℝ := p.τ + p.δ₂ + p.μ
  have hk₂_eq : p.θ₂ + rest₂ = p.k₂ := by rw [SIHURParams.k₂_def]; dsimp only [rest₂]; ring
  have hev : (fun x ↦ basicReproNumber { p with θ₂ := x }) =ᶠ[𝓝 p.θ₂]
      fun x ↦ a + num / (x + rest₂) := by
    have hne : ∀ᶠ x in 𝓝 p.θ₂, x + rest₂ ≠ 0 :=
      (isOpen_ne.preimage (continuous_id.add continuous_const)).mem_nhds
        (by change p.θ₂ + rest₂ ≠ 0; rw [hk₂_eq]; exact hk₂.ne')
    filter_upwards [hne] with x hx
    have hk₁x : ({ p with θ₂ := x } : SIHURParams).k₁ = p.k₁ := rfl
    have hk₂x : ({ p with θ₂ := x } : SIHURParams).k₂ = x + rest₂ := by
      rw [SIHURParams.k₂_def]; dsimp only [rest₂]; ring
    have hk₃x : ({ p with θ₂ := x } : SIHURParams).k₃ = p.k₃ := rfl
    have hsum := basicReproNumber_eq_sum (p := { p with θ₂ := x }) (hk₁x ▸ hk₁.ne')
      (hk₂x ▸ hx) (hk₃x ▸ hk₃.ne')
    rw [hsum]
    dsimp only [a, num]
    simp only [reproR₁_def, reproR₂_def, reproR₃_def, reproR₄_def, hk₁x, hk₂x, hk₃x]
    field_simp [hk₁.ne', hx, hk₃.ne']
    ring
  have hd : HasDerivAt (fun x ↦ basicReproNumber { p with θ₂ := x }) (-num / p.k₂ ^ 2) p.θ₂ := by
    have hden : HasDerivAt (fun x ↦ x + rest₂) 1 p.θ₂ := (hasDerivAt_id' p.θ₂).add_const rest₂
    have hdiv := ((hasDerivAt_const p.θ₂ num).div hden (by rw [hk₂_eq]; exact hk₂.ne')).const_add a
    refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hk₂_eq]; ring
  rw [sensitivityIndex_def, hd.deriv]
  have hnum_eq : num / p.k₂ = reproR₂ p + reproR₃ p := by
    dsimp only [num]; rw [reproR₂_def, reproR₃_def]
    field_simp [hk₁.ne', hk₂.ne', hk₃.ne']
  calc (-num / p.k₂ ^ 2) * (p.θ₂ / basicReproNumber p)
    _ = -(p.θ₂ / p.k₂) * ((num / p.k₂) / basicReproNumber p) := by ring
    _ = -(p.θ₂ / p.k₂) * ((reproR₂ p + reproR₃ p) / basicReproNumber p) := by rw [hnum_eq]

/-- Sensitivity index of `R₀` with respect to hospitalized COVID-19 death rate `δ₂`:
`Ω_{δ₂}^{R₀} = -(δ₂ / k₂) ((R₂ + R₃) / R₀)`. -/
theorem sensitivityIndex_basicReproNumber_δ₂ {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with δ₂ := x }) p.δ₂ =
      -(p.δ₂ / p.k₂) * ((reproR₂ p + reproR₃ p) / basicReproNumber p) := by
  let p' : SIHURParams := { p with θ₂ := p.δ₂, δ₂ := p.θ₂ }
  have hp' : p'.IsBiological := { hp with hθ₂ := hp.hδ₂, hδ₂ := hp.hθ₂ }
  have hk₂ : p'.k₂ = p.k₂ := by rw [SIHURParams.k₂_def, SIHURParams.k₂_def]; dsimp only [p']; ring
  have hfun : (fun x ↦ basicReproNumber { p' with θ₂ := x }) =
      fun x ↦ basicReproNumber { p with δ₂ := x } := by
    ext x
    simp only [basicReproNumber_def, SIHURParams.k₁_def, SIHURParams.k₂_def, SIHURParams.k₃_def]
    dsimp only [p']; ring
  have hr₂ : reproR₂ p' = reproR₂ p := by
    simp only [reproR₂_def, SIHURParams.k₁_def, SIHURParams.k₂_def]; dsimp only [p']; ring
  have hr₃ : reproR₃ p' = reproR₃ p := by
    simp only [reproR₃_def, SIHURParams.k₁_def, SIHURParams.k₂_def, SIHURParams.k₃_def]
    dsimp only [p']; ring
  have hR₀ : basicReproNumber p' = basicReproNumber p := by
    simp only [basicReproNumber_def, SIHURParams.k₁_def, SIHURParams.k₂_def, SIHURParams.k₃_def]
    dsimp only [p']; ring
  have hθ : p'.θ₂ = p.δ₂ := rfl
  have hres := sensitivityIndex_basicReproNumber_θ₂ hp'
  rwa [hfun, hθ, hk₂, hr₂, hr₃, hR₀] at hres

private lemma sensitivityIndex_basicReproNumber_θ₃_of_ne {p : SIHURParams}
    (hk₁ : p.k₁ ≠ 0) (hk₂ : p.k₂ ≠ 0) (hk₃ : p.k₃ ≠ 0) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with θ₃ := x }) p.θ₃ =
      -(p.θ₃ / p.k₃) * ((reproR₃ p + reproR₄ p) / basicReproNumber p) := by
  let a : ℝ := reproR₁ p + reproR₂ p
  let num : ℝ := p.β * p.m * (p.γ₁ * p.τ + p.γ₂ * p.k₂) / (p.k₁ * p.k₂)
  let rest₃ : ℝ := p.δ₃ + p.μ
  have hfun : (fun x ↦ basicReproNumber { p with θ₃ := x }) = fun x ↦ a + num / (x + rest₃) := by
    ext x
    have hk₁x : ({ p with θ₃ := x } : SIHURParams).k₁ = p.k₁ := rfl
    have hk₂x : ({ p with θ₃ := x } : SIHURParams).k₂ = p.k₂ := rfl
    have hk₃x : ({ p with θ₃ := x } : SIHURParams).k₃ = x + rest₃ := by
      rw [SIHURParams.k₃_def]; dsimp only [rest₃]; ring
    by_cases hx : x + rest₃ = 0
    · rw [basicReproNumber_def, hk₁x, hk₂x, hk₃x, hx]; dsimp only [a]; rw [reproR₁_def, reproR₂_def]
      simp only [mul_zero, div_eq_mul_inv, mul_inv]; ring
    · have hsum := basicReproNumber_eq_sum (p := { p with θ₃ := x }) (hk₁x ▸ hk₁)
        (hk₂x ▸ hk₂) (hk₃x ▸ hx)
      rw [hsum]
      dsimp only [a, num]
      simp only [reproR₁_def, reproR₂_def, reproR₃_def, reproR₄_def, hk₁x, hk₂x, hk₃x]
      field_simp [hk₁, hk₂, hx]
      ring
  have hk₃_eq : p.θ₃ + rest₃ = p.k₃ := by rw [SIHURParams.k₃_def]; dsimp only [rest₃]; ring
  have hd : HasDerivAt (fun x ↦ basicReproNumber { p with θ₃ := x }) (-num / p.k₃ ^ 2) p.θ₃ := by
    rw [hfun]
    have hden : HasDerivAt (fun x ↦ x + rest₃) 1 p.θ₃ := (hasDerivAt_id' p.θ₃).add_const rest₃
    have hdiv := ((hasDerivAt_const p.θ₃ num).div hden (by rw [hk₃_eq]; exact hk₃)).const_add a
    refine hdiv.congr_deriv ?_
    rw [hk₃_eq]; ring
  rw [sensitivityIndex_def, hd.deriv]
  have hnum_eq : num / p.k₃ = reproR₃ p + reproR₄ p := by
    dsimp only [num]; rw [reproR₃_def, reproR₄_def]; field_simp [hk₁, hk₂, hk₃]
  calc (-num / p.k₃ ^ 2) * (p.θ₃ / basicReproNumber p)
    _ = -(p.θ₃ / p.k₃) * ((num / p.k₃) / basicReproNumber p) := by ring
    _ = -(p.θ₃ / p.k₃) * ((reproR₃ p + reproR₄ p) / basicReproNumber p) := by rw [hnum_eq]

/-- Sensitivity index of `R₀` with respect to ICU recovery rate `θ₃`:
`Ω_{θ₃}^{R₀} = -(θ₃ / k₃) ((R₃ + R₄) / R₀)`. -/
theorem sensitivityIndex_basicReproNumber_θ₃ {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with θ₃ := x }) p.θ₃ =
      -(p.θ₃ / p.k₃) * ((reproR₃ p + reproR₄ p) / basicReproNumber p) :=
  sensitivityIndex_basicReproNumber_θ₃_of_ne hp.k₁_pos.ne' hp.k₂_pos.ne' hp.k₃_pos.ne'

private lemma sensitivityIndex_basicReproNumber_δ₃_of_ne {p : SIHURParams}
    (hk₁ : p.k₁ ≠ 0) (hk₂ : p.k₂ ≠ 0) (hk₃ : p.k₃ ≠ 0) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with δ₃ := x }) p.δ₃ =
      -(p.δ₃ / p.k₃) * ((reproR₃ p + reproR₄ p) / basicReproNumber p) := by
  let p' : SIHURParams := { p with θ₃ := p.δ₃, δ₃ := p.θ₃ }
  have hk₁' : p'.k₁ = p.k₁ := by rw [SIHURParams.k₁_def, SIHURParams.k₁_def]
  have hk₂' : p'.k₂ = p.k₂ := by rw [SIHURParams.k₂_def, SIHURParams.k₂_def]
  have hk₃' : p'.k₃ = p.k₃ := by rw [SIHURParams.k₃_def, SIHURParams.k₃_def]; dsimp only [p']; ring
  have hfun : (fun x ↦ basicReproNumber { p' with θ₃ := x }) =
      fun x ↦ basicReproNumber { p with δ₃ := x } := by
    ext x
    simp only [basicReproNumber_def, SIHURParams.k₁_def, SIHURParams.k₂_def, SIHURParams.k₃_def]
    dsimp only [p']; ring
  have hr₃ : reproR₃ p' = reproR₃ p := by
    simp only [reproR₃_def, SIHURParams.k₁_def, SIHURParams.k₂_def, SIHURParams.k₃_def]
    dsimp only [p']; ring
  have hr₄ : reproR₄ p' = reproR₄ p := by
    simp only [reproR₄_def, SIHURParams.k₁_def, SIHURParams.k₃_def]; dsimp only [p']; ring
  have hR₀ : basicReproNumber p' = basicReproNumber p := by
    simp only [basicReproNumber_def, SIHURParams.k₁_def, SIHURParams.k₂_def, SIHURParams.k₃_def]
    dsimp only [p']; ring
  have hθ : p'.θ₃ = p.δ₃ := rfl
  have hres := sensitivityIndex_basicReproNumber_θ₃_of_ne (by rw [hk₁']; exact hk₁)
    (by rw [hk₂']; exact hk₂) (by rw [hk₃']; exact hk₃)
  rwa [hfun, hθ, hk₃', hr₃, hr₄, hR₀] at hres

/-- Sensitivity index of `R₀` with respect to ICU COVID-19 death rate `δ₃`:
`Ω_{δ₃}^{R₀} = -(δ₃ / k₃) ((R₃ + R₄) / R₀)`. -/
theorem sensitivityIndex_basicReproNumber_δ₃ {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with δ₃ := x }) p.δ₃ =
      -(p.δ₃ / p.k₃) * ((reproR₃ p + reproR₄ p) / basicReproNumber p) :=
  sensitivityIndex_basicReproNumber_δ₃_of_ne hp.k₁_pos.ne' hp.k₂_pos.ne' hp.k₃_pos.ne'

/-- Sensitivity index of `R₀` with respect to hospital-to-ICU transfer rate `τ`:
`Ω_τ^{R₀} = τ β γ₁ (m (θ₂ + δ₂ + μ) - q k₃) / (k₁ k₂² k₃ R₀)`. -/
theorem sensitivityIndex_basicReproNumber_τ {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with τ := x }) p.τ =
      p.τ * p.β * p.γ₁ * (p.m * (p.θ₂ + p.δ₂ + p.μ) - p.q * p.k₃) /
        (p.k₁ * p.k₂ ^ 2 * p.k₃ * basicReproNumber p) := by
  have hk₁ := hp.k₁_pos; have hk₂ := hp.k₂_pos; have hk₃ := hp.k₃_pos
  let a : ℝ := reproR₁ p + reproR₄ p
  let b : ℝ := p.β * p.γ₁ / (p.k₁ * p.k₃)
  let c : ℝ := p.q * p.k₃
  let d : ℝ := p.θ₂ + p.δ₂ + p.μ
  have hk₂_eq : p.τ + d = p.k₂ := by rw [SIHURParams.k₂_def]; dsimp only [d]; ring
  have hev : (fun x ↦ basicReproNumber { p with τ := x }) =ᶠ[𝓝 p.τ]
      fun x ↦ a + b * ((p.m * x + c) / (x + d)) := by
    have hne : ∀ᶠ x in 𝓝 p.τ, x + d ≠ 0 :=
      (isOpen_ne.preimage (continuous_id.add continuous_const)).mem_nhds
        (by change p.τ + d ≠ 0; rw [hk₂_eq]; exact hk₂.ne')
    filter_upwards [hne] with x hx
    have hk₁x : ({ p with τ := x } : SIHURParams).k₁ = p.k₁ := rfl
    have hk₂x : ({ p with τ := x } : SIHURParams).k₂ = x + d := by
      rw [SIHURParams.k₂_def]; dsimp only [d]; ring
    have hk₃x : ({ p with τ := x } : SIHURParams).k₃ = p.k₃ := rfl
    have hsum := basicReproNumber_eq_sum (p := { p with τ := x }) (hk₁x ▸ hk₁.ne') (hk₂x ▸ hx)
      (hk₃x ▸ hk₃.ne')
    rw [hsum]
    dsimp only [a, b, c]
    simp only [reproR₁_def, reproR₂_def, reproR₃_def, reproR₄_def, hk₁x, hk₂x, hk₃x]
    field_simp [hk₁.ne', hx, hk₃.ne']
    ring
  have hd : HasDerivAt (fun x ↦ basicReproNumber { p with τ := x })
      (b * (p.m * d - c) / p.k₂ ^ 2) p.τ := by
    have hnum_d : HasDerivAt (fun x ↦ p.m * x + c) p.m p.τ := by
      simpa using ((hasDerivAt_id' p.τ).const_mul p.m).add_const c
    have hden_d : HasDerivAt (fun x ↦ x + d) 1 p.τ := (hasDerivAt_id' p.τ).add_const d
    have hq_d := (hnum_d.div hden_d (by rw [hk₂_eq]; exact hk₂.ne')).const_mul b |>.const_add a
    refine (hq_d.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [← hk₂_eq]; ring
  rw [sensitivityIndex_def, hd.deriv]
  dsimp only [b, c, d]
  field_simp [hk₁.ne', hk₂.ne', hk₃.ne']

/-- Sensitivity index of `R₀` with respect to hospitalization rate `γ₁`:
`Ω_{γ₁}^{R₀} = (R₂ + R₃) / R₀ - γ₁ / k₁`. -/
theorem sensitivityIndex_basicReproNumber_γ₁ {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with γ₁ := x }) p.γ₁ =
      (reproR₂ p + reproR₃ p) / basicReproNumber p - p.γ₁ / p.k₁ := by
  have hk₁ := hp.k₁_pos; have hk₂ := hp.k₂_pos; have hk₃ := hp.k₃_pos
  have hR₀ := basicReproNumber_pos hp
  let A : ℝ := p.β * (1 + p.m * (p.γ₂ / p.k₃))
  let B : ℝ := p.β * (p.q / p.k₂ + p.m * p.τ / (p.k₂ * p.k₃))
  let d : ℝ := p.γ₂ + p.θ₁ + p.δ₁ + p.μ
  have hfun : (fun x ↦ basicReproNumber { p with γ₁ := x }) =
      fun x ↦ (A + B * x) / (x + d) := by
    ext x
    have hk₁x : ({ p with γ₁ := x } : SIHURParams).k₁ = x + d := by
      rw [SIHURParams.k₁_def]; dsimp only [d]; ring
    have hk₂x : ({ p with γ₁ := x } : SIHURParams).k₂ = p.k₂ := rfl
    have hk₃x : ({ p with γ₁ := x } : SIHURParams).k₃ = p.k₃ := rfl
    by_cases hx : x + d = 0
    · rw [basicReproNumber_def, hk₁x, hk₂x, hk₃x, hx]; simp
    · have hsum := basicReproNumber_eq_sum (p := { p with γ₁ := x }) (hk₁x ▸ hx) (hk₂x ▸ hk₂.ne')
        (hk₃x ▸ hk₃.ne')
      rw [hsum]
      rw [reproR₁_def, reproR₂_def, reproR₃_def, reproR₄_def, hk₁x, hk₂x, hk₃x]; dsimp only [A, B]
      field_simp [hx, hk₂.ne', hk₃.ne']
      ring
  have hk₁_eq : p.γ₁ + d = p.k₁ := by rw [SIHURParams.k₁_def]; dsimp only [d]; ring
  have hR₀_eq : basicReproNumber p = (A + B * p.γ₁) / p.k₁ := by
    rw [basicReproNumber_eq_sum hk₁.ne' hk₂.ne' hk₃.ne']
    rw [reproR₁_def, reproR₂_def, reproR₃_def, reproR₄_def]; dsimp only [A, B]
    field_simp [hk₁.ne', hk₂.ne', hk₃.ne']; ring
  have hd : HasDerivAt (fun x ↦ basicReproNumber { p with γ₁ := x })
      ((B - basicReproNumber p) / p.k₁) p.γ₁ := by
    rw [hfun]
    have hnum_d : HasDerivAt (fun x ↦ A + B * x) B p.γ₁ := by
      simpa using ((hasDerivAt_id' p.γ₁).const_mul B).const_add A
    have hden_d : HasDerivAt (fun x ↦ x + d) 1 p.γ₁ := (hasDerivAt_id' p.γ₁).add_const d
    have hq_d := hnum_d.div hden_d (by rw [hk₁_eq]; exact hk₁.ne')
    refine hq_d.congr_deriv ?_
    rw [hk₁_eq, hR₀_eq]; field_simp [hk₁.ne']
  rw [sensitivityIndex_def, hd.deriv]
  have hBγ₁ : B * p.γ₁ / p.k₁ = reproR₂ p + reproR₃ p := by
    dsimp only [B]; rw [reproR₂_def, reproR₃_def]
    field_simp [hk₁.ne', hk₂.ne', hk₃.ne']
  calc ((B - basicReproNumber p) / p.k₁) * (p.γ₁ / basicReproNumber p)
    _ = (B * p.γ₁ / p.k₁) / basicReproNumber p - p.γ₁ / p.k₁ := by
        field_simp [hk₁.ne', hR₀.ne']
    _ = (reproR₂ p + reproR₃ p) / basicReproNumber p - p.γ₁ / p.k₁ := by rw [hBγ₁]

private lemma sensitivityIndex_basicReproNumber_γ₂_of_ne {p : SIHURParams}
    (hk₁ : p.k₁ ≠ 0) (hk₂ : p.k₂ ≠ 0) (hk₃ : p.k₃ ≠ 0) (hR₀ : basicReproNumber p ≠ 0) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with γ₂ := x }) p.γ₂ =
      reproR₄ p / basicReproNumber p - p.γ₂ / p.k₁ := by
  let A : ℝ := p.β * (1 + p.q * (p.γ₁ / p.k₂) + p.m * (p.γ₁ * p.τ / (p.k₂ * p.k₃)))
  let B : ℝ := p.β * (p.m / p.k₃)
  let d : ℝ := p.γ₁ + p.θ₁ + p.δ₁ + p.μ
  have hfun : (fun x ↦ basicReproNumber { p with γ₂ := x }) =
      fun x ↦ (A + B * x) / (x + d) := by
    ext x
    have hk₁x : ({ p with γ₂ := x } : SIHURParams).k₁ = x + d := by
      rw [SIHURParams.k₁_def]; dsimp only [d]; ring
    have hk₂x : ({ p with γ₂ := x } : SIHURParams).k₂ = p.k₂ := rfl
    have hk₃x : ({ p with γ₂ := x } : SIHURParams).k₃ = p.k₃ := rfl
    by_cases hx : x + d = 0
    · rw [basicReproNumber_def, hk₁x, hk₂x, hk₃x, hx]; simp
    · have hsum := basicReproNumber_eq_sum (p := { p with γ₂ := x }) (hk₁x ▸ hx) (hk₂x ▸ hk₂)
        (hk₃x ▸ hk₃)
      rw [hsum]
      dsimp only [A, B]; rw [reproR₁_def, reproR₂_def, reproR₃_def, reproR₄_def, hk₁x, hk₂x, hk₃x]
      field_simp [hx, hk₂, hk₃]
  have hk₁_eq : p.γ₂ + d = p.k₁ := by rw [SIHURParams.k₁_def]; dsimp only [d]; ring
  have hR₀_eq : basicReproNumber p = (A + B * p.γ₂) / p.k₁ := by
    rw [basicReproNumber_eq_sum hk₁ hk₂ hk₃]
    rw [reproR₁_def, reproR₂_def, reproR₃_def, reproR₄_def]; dsimp only [A, B]
    field_simp [hk₁, hk₂, hk₃]
  have hd : HasDerivAt (fun x ↦ basicReproNumber { p with γ₂ := x })
      ((B - basicReproNumber p) / p.k₁) p.γ₂ := by
    rw [hfun]
    have hnum_d : HasDerivAt (fun x ↦ A + B * x) B p.γ₂ := by
      simpa using ((hasDerivAt_id' p.γ₂).const_mul B).const_add A
    have hden_d : HasDerivAt (fun x ↦ x + d) 1 p.γ₂ := (hasDerivAt_id' p.γ₂).add_const d
    have hq_d := hnum_d.div hden_d (by rw [hk₁_eq]; exact hk₁)
    refine hq_d.congr_deriv ?_
    rw [hk₁_eq, hR₀_eq]; field_simp [hk₁]
  rw [sensitivityIndex_def, hd.deriv]
  have hBγ₂ : B * p.γ₂ / p.k₁ = reproR₄ p := by
    dsimp only [B]; rw [reproR₄_def]; field_simp [hk₁, hk₃]
  calc ((B - basicReproNumber p) / p.k₁) * (p.γ₂ / basicReproNumber p)
    _ = (B * p.γ₂ / p.k₁) / basicReproNumber p - p.γ₂ / p.k₁ := by
        field_simp [hk₁, hR₀]
    _ = reproR₄ p / basicReproNumber p - p.γ₂ / p.k₁ := by rw [hBγ₂]

/-- Sensitivity index of `R₀` with respect to direct ICU rate `γ₂`:
`Ω_{γ₂}^{R₀} = R₄ / R₀ - γ₂ / k₁`. -/
theorem sensitivityIndex_basicReproNumber_γ₂ {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with γ₂ := x }) p.γ₂ =
      reproR₄ p / basicReproNumber p - p.γ₂ / p.k₁ :=
  sensitivityIndex_basicReproNumber_γ₂_of_ne hp.k₁_pos.ne' hp.k₂_pos.ne' hp.k₃_pos.ne'
    (basicReproNumber_pos hp).ne'

/-- Sensitivity index of `R₀` with respect to natural mortality rate `μ`:
`Ω_μ^{R₀} = -μ (1/k₁ + (R₂ + R₃)/(k₂ R₀) + (R₃ + R₄)/(k₃ R₀)) < 0`. -/
theorem sensitivityIndex_basicReproNumber_μ {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with μ := x }) p.μ =
      -p.μ * (1 / p.k₁ + (reproR₂ p + reproR₃ p) / (p.k₂ * basicReproNumber p) +
        (reproR₃ p + reproR₄ p) / (p.k₃ * basicReproNumber p)) := by
  have hk₁ := hp.k₁_pos; have hk₂ := hp.k₂_pos; have hk₃ := hp.k₃_pos
  have hR₀ := basicReproNumber_pos hp
  let d₁ : ℝ := p.γ₁ + p.γ₂ + p.θ₁ + p.δ₁
  let d₂ : ℝ := p.τ + p.θ₂ + p.δ₂
  let d₃ : ℝ := p.θ₃ + p.δ₃
  let f₁ : ℝ → ℝ := fun x ↦ p.β / (x + d₁)
  let f₂ : ℝ → ℝ := fun x ↦ (p.β * p.q * p.γ₁ / (x + d₁)) / (x + d₂)
  let f₃ : ℝ → ℝ := fun x ↦ ((p.β * p.m * p.γ₁ * p.τ / (x + d₁)) / (x + d₂)) / (x + d₃)
  let f₄ : ℝ → ℝ := fun x ↦ (p.β * p.m * p.γ₂ / (x + d₁)) / (x + d₃)
  have hk₁_eq : p.μ + d₁ = p.k₁ := by rw [SIHURParams.k₁_def]; dsimp only [d₁]; ring
  have hk₂_eq : p.μ + d₂ = p.k₂ := by rw [SIHURParams.k₂_def]; dsimp only [d₂]; ring
  have hk₃_eq : p.μ + d₃ = p.k₃ := by rw [SIHURParams.k₃_def]; dsimp only [d₃]; ring
  have hev : (fun x ↦ basicReproNumber { p with μ := x }) =ᶠ[𝓝 p.μ]
      fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x := by
    have h1 : ∀ᶠ x in 𝓝 p.μ, x + d₁ ≠ 0 :=
      (isOpen_ne.preimage (continuous_id.add continuous_const)).mem_nhds
        (by change p.μ + d₁ ≠ 0; rw [hk₁_eq]; exact hk₁.ne')
    have h2 : ∀ᶠ x in 𝓝 p.μ, x + d₂ ≠ 0 :=
      (isOpen_ne.preimage (continuous_id.add continuous_const)).mem_nhds
        (by change p.μ + d₂ ≠ 0; rw [hk₂_eq]; exact hk₂.ne')
    have h3 : ∀ᶠ x in 𝓝 p.μ, x + d₃ ≠ 0 :=
      (isOpen_ne.preimage (continuous_id.add continuous_const)).mem_nhds
        (by change p.μ + d₃ ≠ 0; rw [hk₃_eq]; exact hk₃.ne')
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    have hk₁x : ({ p with μ := x } : SIHURParams).k₁ = x + d₁ := by
      rw [SIHURParams.k₁_def]; dsimp only [d₁]; ring
    have hk₂x : ({ p with μ := x } : SIHURParams).k₂ = x + d₂ := by
      rw [SIHURParams.k₂_def]; dsimp only [d₂]; ring
    have hk₃x : ({ p with μ := x } : SIHURParams).k₃ = x + d₃ := by
      rw [SIHURParams.k₃_def]; dsimp only [d₃]; ring
    rw [basicReproNumber_eq_sum (hk₁x ▸ hx1) (hk₂x ▸ hx2) (hk₃x ▸ hx3)]
    rw [reproR₁_def, reproR₂_def, reproR₃_def, reproR₄_def, hk₁x, hk₂x, hk₃x]
    dsimp only [f₁, f₂, f₃, f₄]
    field_simp [hx1, hx2, hx3]
  have hd1 : HasDerivAt (fun x ↦ x + d₁) 1 p.μ := (hasDerivAt_id' p.μ).add_const d₁
  have hd2 : HasDerivAt (fun x ↦ x + d₂) 1 p.μ := (hasDerivAt_id' p.μ).add_const d₂
  have hd3 : HasDerivAt (fun x ↦ x + d₃) 1 p.μ := (hasDerivAt_id' p.μ).add_const d₃
  have hf1 : HasDerivAt f₁ (-reproR₁ p / p.k₁) p.μ := by
    have h := (hasDerivAt_const p.μ p.β).div hd1 (by rw [hk₁_eq]; exact hk₁.ne')
    refine h.congr_deriv ?_
    rw [hk₁_eq, reproR₁_def]; field_simp [hk₁.ne']; ring
  have hf2 : HasDerivAt f₂ (-(reproR₂ p / p.k₁ + reproR₂ p / p.k₂)) p.μ := by
    have ha := (hasDerivAt_const p.μ (p.β * p.q * p.γ₁)).div hd1 (by rw [hk₁_eq]; exact hk₁.ne')
    have h := ha.div hd2 (by rw [hk₂_eq]; exact hk₂.ne')
    refine h.congr_deriv ?_
    simp only [Pi.div_apply]; rw [hk₁_eq, hk₂_eq, reproR₂_def]; field_simp [hk₁.ne', hk₂.ne']
    ring
  have hf3 : HasDerivAt f₃ (-(reproR₃ p / p.k₁ + reproR₃ p / p.k₂ + reproR₃ p / p.k₃)) p.μ := by
    have ha := (hasDerivAt_const p.μ (p.β * p.m * p.γ₁ * p.τ)).div hd1
      (by rw [hk₁_eq]; exact hk₁.ne')
    have hb := ha.div hd2 (by rw [hk₂_eq]; exact hk₂.ne')
    have h := hb.div hd3 (by rw [hk₃_eq]; exact hk₃.ne')
    refine h.congr_deriv ?_
    simp only [Pi.div_apply]; rw [hk₁_eq, hk₂_eq, hk₃_eq, reproR₃_def]
    field_simp [hk₁.ne', hk₂.ne', hk₃.ne']; ring
  have hf4 : HasDerivAt f₄ (-(reproR₄ p / p.k₁ + reproR₄ p / p.k₃)) p.μ := by
    have ha := (hasDerivAt_const p.μ (p.β * p.m * p.γ₂)).div hd1 (by rw [hk₁_eq]; exact hk₁.ne')
    have h := ha.div hd3 (by rw [hk₃_eq]; exact hk₃.ne')
    refine h.congr_deriv ?_
    simp only [Pi.div_apply]; rw [hk₁_eq, hk₃_eq, reproR₄_def]; field_simp [hk₁.ne', hk₃.ne']
    ring
  have hsum_d := (((hf1.add hf2).add hf3).add hf4).congr_of_eventuallyEq hev
  rw [sensitivityIndex_def, hsum_d.deriv]
  have hR₀_sum := basicReproNumber_eq_sum hk₁.ne' hk₂.ne' hk₃.ne'
  rw [hR₀_sum]
  field_simp [hk₁.ne', hk₂.ne', hk₃.ne', hR₀_sum ▸ hR₀.ne']
  ring

private lemma neg_div_mul_div_nonpos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hc : 0 ≤ c) (hd : 0 < d) : -(a / b) * (c / d) ≤ 0 := by
  rw [neg_mul]; linarith [mul_nonneg (div_nonneg ha hb.le) (div_nonneg hc hd.le)]

/-- Strict positivity of `Ω_β^{R₀}` under `p.IsBiological` (Table `\label{t102}`, line 454). -/
theorem sensitivityIndex_basicReproNumber_β_pos {p : SIHURParams} (hp : p.IsBiological) :
    0 < sensitivityIndex (fun x ↦ basicReproNumber { p with β := x }) p.β := by
  rw [sensitivityIndex_basicReproNumber_β hp]; exact zero_lt_one

/-- Nonnegativity of `Ω_q^{R₀}` under `p.IsBiological` (Table `\label{t102}`, line 475). -/
theorem sensitivityIndex_basicReproNumber_q_nonneg {p : SIHURParams} (hp : p.IsBiological) :
    0 ≤ sensitivityIndex (fun x ↦ basicReproNumber { p with q := x }) p.q := by
  rw [sensitivityIndex_basicReproNumber_q hp]
  exact div_nonneg (reproR₂_nonneg hp) (basicReproNumber_pos hp).le

/-- Strict positivity of `Ω_q^{R₀}` when `p.IsBiological`, `q > 0`, and `γ₁ > 0`. -/
theorem sensitivityIndex_basicReproNumber_q_pos {p : SIHURParams} (hp : p.IsBiological)
    (hq : 0 < p.q) (hγ₁ : 0 < p.γ₁) :
    0 < sensitivityIndex (fun x ↦ basicReproNumber { p with q := x }) p.q := by
  rw [sensitivityIndex_basicReproNumber_q hp, reproR₂_def]
  exact div_pos (mul_pos (mul_pos hp.hβ hq) (div_pos hγ₁ (mul_pos hp.k₁_pos hp.k₂_pos)))
    (basicReproNumber_pos hp)

/-- Nonnegativity of `Ω_m^{R₀}` under `p.IsBiological` (Table `\label{t102}`, line 477). -/
theorem sensitivityIndex_basicReproNumber_m_nonneg {p : SIHURParams} (hp : p.IsBiological) :
    0 ≤ sensitivityIndex (fun x ↦ basicReproNumber { p with m := x }) p.m := by
  rw [sensitivityIndex_basicReproNumber_m hp]
  exact div_nonneg (add_nonneg (reproR₃_nonneg hp) (reproR₄_nonneg hp))
    (basicReproNumber_pos hp).le

/-- Strict positivity of `Ω_m^{R₀}` when `p.IsBiological`, `m > 0`, and `γ₁ * τ > 0 ∨ γ₂ > 0`. -/
theorem sensitivityIndex_basicReproNumber_m_pos {p : SIHURParams} (hp : p.IsBiological)
    (hm : 0 < p.m) (hicu : 0 < p.γ₁ * p.τ ∨ 0 < p.γ₂) :
    0 < sensitivityIndex (fun x ↦ basicReproNumber { p with m := x }) p.m := by
  rw [sensitivityIndex_basicReproNumber_m hp]
  have hnum : 0 < reproR₃ p + reproR₄ p := by
    rcases hicu with hγτ | hγ₂
    · have hr₃ : 0 < reproR₃ p := by
        rw [reproR₃_def]; exact mul_pos (mul_pos hp.hβ hm)
          (div_pos hγτ (mul_pos (mul_pos hp.k₁_pos hp.k₂_pos) hp.k₃_pos))
      linarith [reproR₄_nonneg hp]
    · have hr₄ : 0 < reproR₄ p := by
        rw [reproR₄_def]
        exact mul_pos (mul_pos hp.hβ hm) (div_pos hγ₂ (mul_pos hp.k₁_pos hp.k₃_pos))
      linarith [reproR₃_nonneg hp]
  exact div_pos hnum (basicReproNumber_pos hp)

/-- Nonpositivity of `Ω_{θ₁}^{R₀}` under `p.IsBiological` (Table `\label{t102}`, line 463). -/
theorem sensitivityIndex_basicReproNumber_θ₁_nonpos {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with θ₁ := x }) p.θ₁ ≤ 0 := by
  rw [sensitivityIndex_basicReproNumber_θ₁ hp, neg_div]; linarith [div_nonneg hp.hθ₁ hp.k₁_pos.le]

/-- Nonpositivity of `Ω_{δ₁}^{R₀}` under `p.IsBiological` (Table `\label{t102}`, line 456). -/
theorem sensitivityIndex_basicReproNumber_δ₁_nonpos {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with δ₁ := x }) p.δ₁ ≤ 0 := by
  rw [sensitivityIndex_basicReproNumber_δ₁ hp, neg_div]; linarith [div_nonneg hp.hδ₁ hp.k₁_pos.le]

/-- Nonpositivity of `Ω_{θ₂}^{R₀}` under `p.IsBiological` (Table `\label{t102}`, line 465). -/
theorem sensitivityIndex_basicReproNumber_θ₂_nonpos {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with θ₂ := x }) p.θ₂ ≤ 0 := by
  rw [sensitivityIndex_basicReproNumber_θ₂ hp]
  exact neg_div_mul_div_nonpos hp.hθ₂ hp.k₂_pos
    (add_nonneg (reproR₂_nonneg hp) (reproR₃_nonneg hp)) (basicReproNumber_pos hp)

/-- Nonpositivity of `Ω_{δ₂}^{R₀}` under `p.IsBiological` (Table `\label{t102}`, line 459). -/
theorem sensitivityIndex_basicReproNumber_δ₂_nonpos {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with δ₂ := x }) p.δ₂ ≤ 0 := by
  rw [sensitivityIndex_basicReproNumber_δ₂ hp]
  exact neg_div_mul_div_nonpos hp.hδ₂ hp.k₂_pos
    (add_nonneg (reproR₂_nonneg hp) (reproR₃_nonneg hp)) (basicReproNumber_pos hp)

/-- Nonpositivity of `Ω_{θ₃}^{R₀}` under `p.IsBiological` (Table `\label{t102}`, line 467). -/
theorem sensitivityIndex_basicReproNumber_θ₃_nonpos {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with θ₃ := x }) p.θ₃ ≤ 0 := by
  rw [sensitivityIndex_basicReproNumber_θ₃ hp]
  exact neg_div_mul_div_nonpos hp.hθ₃ hp.k₃_pos
    (add_nonneg (reproR₃_nonneg hp) (reproR₄_nonneg hp)) (basicReproNumber_pos hp)

/-- Nonpositivity of `Ω_{δ₃}^{R₀}` under `p.IsBiological` (Table `\label{t102}`, line 461). -/
theorem sensitivityIndex_basicReproNumber_δ₃_nonpos {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with δ₃ := x }) p.δ₃ ≤ 0 := by
  rw [sensitivityIndex_basicReproNumber_δ₃ hp]
  exact neg_div_mul_div_nonpos hp.hδ₃ hp.k₃_pos
    (add_nonneg (reproR₃_nonneg hp) (reproR₄_nonneg hp)) (basicReproNumber_pos hp)

/-- Strict negativity of `Ω_μ^{R₀}` under `p.IsBiological` (Table `\label{t102}`, line 450). -/
theorem sensitivityIndex_basicReproNumber_μ_neg {p : SIHURParams} (hp : p.IsBiological) :
    sensitivityIndex (fun x ↦ basicReproNumber { p with μ := x }) p.μ < 0 := by
  rw [sensitivityIndex_basicReproNumber_μ hp, neg_mul]
  have h1 : 0 < 1 / p.k₁ := one_div_pos.mpr hp.k₁_pos
  have h2 : 0 ≤ (reproR₂ p + reproR₃ p) / (p.k₂ * basicReproNumber p) := div_nonneg
    (add_nonneg (reproR₂_nonneg hp) (reproR₃_nonneg hp))
    (mul_pos hp.k₂_pos (basicReproNumber_pos hp)).le
  have h3 : 0 ≤ (reproR₃ p + reproR₄ p) / (p.k₃ * basicReproNumber p) := div_nonneg
    (add_nonneg (reproR₃_nonneg hp) (reproR₄_nonneg hp))
    (mul_pos hp.k₃_pos (basicReproNumber_pos hp)).le
  have hpos : 0 < p.μ * (1 / p.k₁ + (reproR₂ p + reproR₃ p) / (p.k₂ * basicReproNumber p) +
      (reproR₃ p + reproR₄ p) / (p.k₃ * basicReproNumber p)) := mul_pos hp.hμ (by linarith)
  linarith

/-- Sign characterization of `Ω_τ^{R₀}` when `p.IsBiological`, `τ > 0`, and `γ₁ > 0`:
`0 < Ω_τ^{R₀} ↔ q k₃ < m (θ₂ + δ₂ + μ)` (Table `\label{t102}`, line 473). -/
theorem sensitivityIndex_basicReproNumber_τ_pos_iff {p : SIHURParams} (hp : p.IsBiological)
    (hτ : 0 < p.τ) (hγ₁ : 0 < p.γ₁) :
    0 < sensitivityIndex (fun x ↦ basicReproNumber { p with τ := x }) p.τ ↔
      p.q * p.k₃ < p.m * (p.θ₂ + p.δ₂ + p.μ) := by
  rw [sensitivityIndex_basicReproNumber_τ hp]
  have hden : 0 < p.k₁ * p.k₂ ^ 2 * p.k₃ * basicReproNumber p :=
    mul_pos (mul_pos (mul_pos hp.k₁_pos (pow_pos hp.k₂_pos 2)) hp.k₃_pos)
      (basicReproNumber_pos hp)
  have hpref : 0 < p.τ * p.β * p.γ₁ := mul_pos (mul_pos hτ hp.hβ) hγ₁
  rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hpref]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- General strict monotonicity of `R₀` in transmission rate `β` whenever `p.β > 0` and
`R₀(p) > 0` (covering parameter sets with `γ₂ < 0` such as `franceTableParams`). -/
theorem basicReproNumber_strictMono_β_of_pos {p : SIHURParams} (hβ₀ : 0 < p.β)
    (hR₀ : 0 < basicReproNumber p) {β₁ β₂ : ℝ} (hβ : β₁ < β₂) :
    basicReproNumber { p with β := β₁ } < basicReproNumber { p with β := β₂ } := by
  let c : ℝ := (1 / p.k₁) * (1 + p.q * (p.γ₁ / p.k₂) +
    p.m * ((p.γ₁ * p.τ + p.γ₂ * p.k₂) / (p.k₂ * p.k₃)))
  have hfactor (b : ℝ) : basicReproNumber { p with β := b } = b * c := by
    have hk₁b : ({ p with β := b } : SIHURParams).k₁ = p.k₁ := rfl
    have hk₂b : ({ p with β := b } : SIHURParams).k₂ = p.k₂ := rfl
    have hk₃b : ({ p with β := b } : SIHURParams).k₃ = p.k₃ := rfl
    rw [basicReproNumber_def, hk₁b, hk₂b, hk₃b]; dsimp only [c]; ring
  have hc_pos : 0 < c := by
    have hR₀_eq : basicReproNumber p = p.β * c := by
      rw [basicReproNumber_def]; dsimp only [c]; ring
    rw [hR₀_eq] at hR₀
    exact (mul_pos_iff_of_pos_left hβ₀).mp hR₀
  rw [hfactor β₁, hfactor β₂]
  exact mul_lt_mul_of_pos_right hβ hc_pos

/-- Strict monotonicity of `R₀` in transmission rate `β`: relaxing precautionary measures
(`β₁ < β₂`) strictly increases `R₀`. -/
theorem basicReproNumber_strictMono_β {p : SIHURParams} (hp : p.IsBiological) {β₁ β₂ : ℝ}
    (hβ : β₁ < β₂) :
    basicReproNumber { p with β := β₁ } < basicReproNumber { p with β := β₂ } :=
  basicReproNumber_strictMono_β_of_pos hp.hβ (basicReproNumber_pos hp) hβ

end SensitivityIndices

/-! ### 2. French COVID-19 Case-Study Data and Joint Non-Vacuity Witnesses -/

section FranceCaseStudy

/-- Natural mortality rate `μ = 1 / (lifeExpectancy * 365)` (`arXiv:2208.07717v1`, Remark on
line 483). -/
noncomputable def naturalMortalityOfLifeExpectancy (lifeExpectancy : ℝ) : ℝ :=
  1 / (lifeExpectancy * 365)

/-- Definitional unfolding of `naturalMortalityOfLifeExpectancy`. -/
lemma naturalMortalityOfLifeExpectancy_def (lifeExpectancy : ℝ) :
    naturalMortalityOfLifeExpectancy lifeExpectancy = 1 / (lifeExpectancy * 365) := rfl

/-- Initial compartmental population vector `P(0) = (19948051, 29440000, 16785, 1074, 15867601)`
for France (`arXiv:2208.07717v1`, Table `\label{t100}`). -/
noncomputable def franceInitialState : SIHURState :=
  mkState 19948051 29440000 16785 1074 15867601

/-- Total initial French population `N(0) = 65,273,511` (`arXiv:2208.07717v1`, `SIURDmodel.tex`,
line 488). -/
theorem franceInitialState_totalPop : totalPop franceInitialState = 65273511 := by
  unfold franceInitialState; rw [totalPop_mkState]; norm_num

/-- Initial susceptible identity `S(0) = N(0) - (I(0) + H(0) + U(0) + R(0))`
(`arXiv:2208.07717v1`, Table `\label{t100}`, line 426). -/
theorem franceInitialState_S_eq_N_sub :
    susceptible franceInitialState =
      totalPop franceInitialState -
        (infected franceInitialState + hospitalized franceInitialState +
          icu franceInitialState + recovered franceInitialState) := by
  rw [totalPop_def]; ring

/-- `franceInitialState` lies in the nonnegative orthant with strictly positive total population. -/
theorem franceInitialState_mem_nonnegOrthant :
    franceInitialState ∈ ODE.nonnegOrthant (Fin 5) ∧ 0 < totalPop franceInitialState := by
  refine ⟨fun i ↦ ?_, by rw [franceInitialState_totalPop]; norm_num⟩
  fin_cases i <;> simp [franceInitialState, mkState_apply]

/-- Exact parameter values listed in Table `\label{t102}` for France (`arXiv:2208.07717v1`,
lines 450–477). -/
noncomputable def franceTableParams : SIHURParams where
  Λ := 11 / 1000
  μ := naturalMortalityOfLifeExpectancy (8313 / 100)
  θ₁ := 45 / 1000
  θ₂ := 4 / 5
  θ₃ := 3 / 5
  δ₁ := 5027 / 1000000
  δ₂ := 1 / 5
  δ₃ := 416 / 1000
  β := 204 / 1000
  γ₁ := 5701 / 10000000
  γ₂ := -73793 / 100000000
  τ := 64 / 1000
  q := 1 / 5
  m := 1 / 2

/-- Remark on natural mortality (`SIURDmodel.tex`, Table `\label{t102}`, line 450, and Remark on
line 483): `franceTableParams.μ = 1 / ((8313 / 100) * 365)`. -/
theorem franceTableParams_μ_eq :
    franceTableParams.μ = 1 / ((8313 / 100 : ℝ) * 365) := by
  unfold franceTableParams; rw [naturalMortalityOfLifeExpectancy_def]

/-- Biologically nonnegative variant of the France parameter set (setting `γ₂ = 0` so all
progression rates satisfy `SIHURParams.IsBiological`). -/
noncomputable def franceBiologicalParams : SIHURParams :=
  { franceTableParams with γ₂ := 0 }

/-- Proof that `franceBiologicalParams` satisfies `SIHURParams.IsBiological`. -/
theorem franceBiologicalParams_isBiological : franceBiologicalParams.IsBiological where
  hΛ := by unfold franceBiologicalParams franceTableParams; norm_num
  hμ := by
    unfold franceBiologicalParams franceTableParams naturalMortalityOfLifeExpectancy; norm_num
  hβ := by unfold franceBiologicalParams franceTableParams; norm_num
  hθ₁ := by unfold franceBiologicalParams franceTableParams; norm_num
  hθ₂ := by unfold franceBiologicalParams franceTableParams; norm_num
  hθ₃ := by unfold franceBiologicalParams franceTableParams; norm_num
  hδ₁ := by unfold franceBiologicalParams franceTableParams; norm_num
  hδ₂ := by unfold franceBiologicalParams franceTableParams; norm_num
  hδ₃ := by unfold franceBiologicalParams franceTableParams; norm_num
  hγ₁ := by unfold franceBiologicalParams franceTableParams; norm_num
  hγ₂ := by unfold franceBiologicalParams; norm_num
  hτ := by unfold franceBiologicalParams franceTableParams; norm_num
  hq := by unfold franceBiologicalParams franceTableParams; norm_num
  hm := by unfold franceBiologicalParams franceTableParams; norm_num

/-- Both `franceTableParams` and `franceBiologicalParams` lie in the supercritical regime
`R₀ > 4`. -/
theorem franceParams_supercritical :
    4 < basicReproNumber franceTableParams ∧ 4 < basicReproNumber franceBiologicalParams := by
  constructor
  · rw [basicReproNumber_def, SIHURParams.k₁_def, SIHURParams.k₂_def, SIHURParams.k₃_def]
    unfold franceTableParams naturalMortalityOfLifeExpectancy
    norm_num
  · rw [basicReproNumber_def, SIHURParams.k₁_def, SIHURParams.k₂_def, SIHURParams.k₃_def]
    unfold franceBiologicalParams franceTableParams naturalMortalityOfLifeExpectancy
    norm_num

/-- Five precautionary-measure transmission levels analyzed in `SIURDmodel.tex` (line 493):
`0.204, 0.254, 0.304, 0.354, 0.404`. -/
noncomputable def francePrecautionaryBetas : Fin 5 → ℝ :=
  ![204 / 1000, 254 / 1000, 304 / 1000, 354 / 1000, 404 / 1000]

lemma francePrecautionaryBetas_def :
    francePrecautionaryBetas = ![204 / 1000, 254 / 1000, 304 / 1000, 354 / 1000, 404 / 1000] :=
  rfl

/-- Strict monotonicity of the five precautionary-measure transmission rates
`francePrecautionaryBetas`. -/
theorem francePrecautionaryBetas_strictMono : StrictMono francePrecautionaryBetas := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  rw [francePrecautionaryBetas_def]
  fin_cases i
  · change (204 / 1000 : ℝ) < 254 / 1000; norm_num
  · change (254 / 1000 : ℝ) < 304 / 1000; norm_num
  · change (304 / 1000 : ℝ) < 354 / 1000; norm_num
  · change (354 / 1000 : ℝ) < 404 / 1000; norm_num

/-- Strict monotonicity of `R₀` across the five precautionary-measure levels
`francePrecautionaryBetas` whenever `p.β > 0` and `R₀(p) > 0`. -/
theorem francePrecautionaryBetas_basicReproNumber_strictMono {p : SIHURParams}
    (hβ : 0 < p.β) (hR₀ : 0 < basicReproNumber p) :
    StrictMono fun i : Fin 5 ↦ basicReproNumber { p with β := francePrecautionaryBetas i } :=
  fun _ _ hij ↦
    basicReproNumber_strictMono_β_of_pos hβ hR₀ (francePrecautionaryBetas_strictMono hij)

/-- Supercritical lower bounds `1 < R₀` and `4 < R₀` across all five precautionary-measure
levels `francePrecautionaryBetas` whenever `R₀ > 4` at baseline `β = 0.204`. -/
theorem francePrecautionaryBetas_basicReproNumber_gt_four {p : SIHURParams}
    (hβ : 0 < p.β) (hR₀ : 0 < basicReproNumber p)
    (h4 : 4 < basicReproNumber { p with β := francePrecautionaryBetas 0 }) (i : Fin 5) :
    1 < basicReproNumber { p with β := francePrecautionaryBetas i } ∧
      4 < basicReproNumber { p with β := francePrecautionaryBetas i } := by
  have hle := (francePrecautionaryBetas_basicReproNumber_strictMono hβ hR₀).monotone
    (Fin.zero_le i)
  exact ⟨by linarith, by linarith⟩

/-- Precautionary-measure mitigation ordering (`SIURDmodel.tex`, line 493): across
`β ∈ {0.204, 0.254, 0.304, 0.354, 0.404}`, `R₀` increases strictly and exceeds `4 > 1` for both
`franceBiologicalParams` and `franceTableParams`. -/
theorem france_precautionary_basicReproNumber_strictMono :
    (4 < basicReproNumber { franceBiologicalParams with β := 204 / 1000 } ∧
      basicReproNumber { franceBiologicalParams with β := 204 / 1000 } <
        basicReproNumber { franceBiologicalParams with β := 254 / 1000 } ∧
      basicReproNumber { franceBiologicalParams with β := 254 / 1000 } <
        basicReproNumber { franceBiologicalParams with β := 304 / 1000 } ∧
      basicReproNumber { franceBiologicalParams with β := 304 / 1000 } <
        basicReproNumber { franceBiologicalParams with β := 354 / 1000 } ∧
      basicReproNumber { franceBiologicalParams with β := 354 / 1000 } <
        basicReproNumber { franceBiologicalParams with β := 404 / 1000 }) ∧
    (4 < basicReproNumber { franceTableParams with β := 204 / 1000 } ∧
      basicReproNumber { franceTableParams with β := 204 / 1000 } <
        basicReproNumber { franceTableParams with β := 254 / 1000 } ∧
      basicReproNumber { franceTableParams with β := 254 / 1000 } <
        basicReproNumber { franceTableParams with β := 304 / 1000 } ∧
      basicReproNumber { franceTableParams with β := 304 / 1000 } <
        basicReproNumber { franceTableParams with β := 354 / 1000 } ∧
      basicReproNumber { franceTableParams with β := 354 / 1000 } <
        basicReproNumber { franceTableParams with β := 404 / 1000 }) := by
  have hbio_eq : { franceBiologicalParams with β := 204 / 1000 } = franceBiologicalParams := rfl
  have htab_eq : { franceTableParams with β := 204 / 1000 } = franceTableParams := rfl
  have htab_β : 0 < franceTableParams.β := by unfold franceTableParams; norm_num
  have htab_R₀ : 0 < basicReproNumber franceTableParams := by
    linarith [franceParams_supercritical.1]
  have hb (a b : ℝ) (h : a < b) :=
    basicReproNumber_strictMono_β franceBiologicalParams_isBiological h
  have ht (a b : ℝ) (h : a < b) := basicReproNumber_strictMono_β_of_pos htab_β htab_R₀ h
  exact ⟨⟨by rw [hbio_eq]; exact franceParams_supercritical.2,
      hb (204 / 1000) (254 / 1000) (by norm_num), hb (254 / 1000) (304 / 1000) (by norm_num),
      hb (304 / 1000) (354 / 1000) (by norm_num), hb (354 / 1000) (404 / 1000) (by norm_num)⟩,
    ⟨by rw [htab_eq]; exact franceParams_supercritical.1,
      ht (204 / 1000) (254 / 1000) (by norm_num), ht (254 / 1000) (304 / 1000) (by norm_num),
      ht (304 / 1000) (354 / 1000) (by norm_num), ht (354 / 1000) (404 / 1000) (by norm_num)⟩⟩

private lemma neg_div_mul_div_pos_of_neg {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : c < 0) (hd : 0 < d) : 0 < -(a / b) * (c / d) := by
  have h : -(a / b) * (c / d) = (a / b) * (-c / d) := by ring
  rw [h]; exact mul_pos (div_pos ha hb) (div_pos (by linarith) hd)

/-- **Table 2 `γ₂` sensitivity sign-reversal erratum (`SIURDmodel.tex`, Table `\label{t102}`,
line 471)**: at `franceTableParams` (`γ₂ = -73793 / 100000000 < 0`), `IsBiological` fails and
the analytical sensitivity formulas `\eqref{e112}` yield opposite signs to Table 2 for all four
ICU-pathway parameters (`Ω_{δ₃} > 0`, `Ω_{θ₃} > 0`, `Ω_{γ₂} > 0`, `Ω_m < 0`). -/
theorem erratum_table2_gamma2_sensitivity_sign_reversal :
    franceTableParams.γ₂ < 0 ∧ ¬ franceTableParams.IsBiological ∧
    0 < sensitivityIndex (fun x ↦ basicReproNumber { franceTableParams with δ₃ := x })
      franceTableParams.δ₃ ∧
    0 < sensitivityIndex (fun x ↦ basicReproNumber { franceTableParams with θ₃ := x })
      franceTableParams.θ₃ ∧
    0 < sensitivityIndex (fun x ↦ basicReproNumber { franceTableParams with γ₂ := x })
      franceTableParams.γ₂ ∧
    sensitivityIndex (fun x ↦ basicReproNumber { franceTableParams with m := x })
      franceTableParams.m < 0 := by
  have hγ₂_neg : franceTableParams.γ₂ < 0 := by unfold franceTableParams; norm_num
  have hk₁ : 0 < franceTableParams.k₁ := by
    rw [SIHURParams.k₁_def]; unfold franceTableParams naturalMortalityOfLifeExpectancy; norm_num
  have hk₂ : 0 < franceTableParams.k₂ := by
    rw [SIHURParams.k₂_def]; unfold franceTableParams naturalMortalityOfLifeExpectancy; norm_num
  have hk₃ : 0 < franceTableParams.k₃ := by
    rw [SIHURParams.k₃_def]; unfold franceTableParams naturalMortalityOfLifeExpectancy; norm_num
  have hR₀_pos : 0 < basicReproNumber franceTableParams := by
    linarith [franceParams_supercritical.1]
  have hR34_neg : reproR₃ franceTableParams + reproR₄ franceTableParams < 0 := by
    rw [reproR₃_def, reproR₄_def, SIHURParams.k₁_def, SIHURParams.k₂_def, SIHURParams.k₃_def]
    unfold franceTableParams naturalMortalityOfLifeExpectancy; norm_num
  have hδ₃_pos : 0 < franceTableParams.δ₃ := by unfold franceTableParams; norm_num
  have hθ₃_pos : 0 < franceTableParams.θ₃ := by unfold franceTableParams; norm_num
  refine ⟨hγ₂_neg, fun hb ↦ by linarith [hγ₂_neg, hb.hγ₂], ?_, ?_, ?_, ?_⟩
  · rw [sensitivityIndex_basicReproNumber_δ₃_of_ne hk₁.ne' hk₂.ne' hk₃.ne']
    exact neg_div_mul_div_pos_of_neg hδ₃_pos hk₃ hR34_neg hR₀_pos
  · rw [sensitivityIndex_basicReproNumber_θ₃_of_ne hk₁.ne' hk₂.ne' hk₃.ne']
    exact neg_div_mul_div_pos_of_neg hθ₃_pos hk₃ hR34_neg hR₀_pos
  · rw [sensitivityIndex_basicReproNumber_γ₂_of_ne hk₁.ne' hk₂.ne' hk₃.ne' hR₀_pos.ne']
    have hR₄_gt : -1 / 100 < reproR₄ franceTableParams := by
      rw [reproR₄_def, SIHURParams.k₁_def, SIHURParams.k₃_def]
      unfold franceTableParams naturalMortalityOfLifeExpectancy; norm_num
    have hR₄_div : -1 / 400 < reproR₄ franceTableParams / basicReproNumber franceTableParams :=
      (lt_div_iff₀ hR₀_pos).mpr (by linarith [franceParams_supercritical.1])
    have hγ₂k₁ : 1 / 100 < -franceTableParams.γ₂ / franceTableParams.k₁ := by
      rw [SIHURParams.k₁_def]; unfold franceTableParams naturalMortalityOfLifeExpectancy; norm_num
    rw [neg_div] at hγ₂k₁; linarith
  · rw [sensitivityIndex_basicReproNumber_m_of_ne hk₁.ne' hk₂.ne' hk₃.ne']
    have hneg : 0 < -(reproR₃ franceTableParams + reproR₄ franceTableParams) /
        basicReproNumber franceTableParams := div_pos (by linarith) hR₀_pos
    rw [neg_div] at hneg; linarith

/-- Biologically nonnegative, sensitivity-consistent French parameter set (`γ₂ = U(0)/I(0) =
1074 / 29440000`, `arXiv:2208.07717v1`, Tables `\label{t100}`–`\label{t102}`), reproducing all 13
Table 2 sensitivity indices to 4–5 significant digits. -/
noncomputable def franceSensitivityConsistentParams : SIHURParams :=
  { franceTableParams with γ₂ := 1074 / 29440000 }

/-- Equality of the sensitivity-consistent progression rate `γ₂` with `U(0) / I(0)` from Table 1. -/
theorem franceSensitivityConsistentParams_γ₂_eq_ratio :
    franceSensitivityConsistentParams.γ₂ =
      icu franceInitialState / infected franceInitialState := by
  unfold franceSensitivityConsistentParams franceInitialState
  simp only [icu_mkState, infected_mkState]

/-- Proof that `franceSensitivityConsistentParams` satisfies `SIHURParams.IsBiological`. -/
theorem franceSensitivityConsistentParams_isBiological :
    franceSensitivityConsistentParams.IsBiological :=
  { franceBiologicalParams_isBiological with
    hγ₂ := by unfold franceSensitivityConsistentParams; norm_num }

private lemma franceSC_k₁ :
    franceSensitivityConsistentParams.k₁ = 56574365888861 / 1116602160000000 := by
  rw [SIHURParams.k₁_def]; unfold franceSensitivityConsistentParams franceTableParams
    naturalMortalityOfLifeExpectancy; norm_num
private lemma franceSC_k₂ :
    franceSensitivityConsistentParams.k₂ = 80713417 / 75856125 := by
  rw [SIHURParams.k₂_def]; unfold franceSensitivityConsistentParams franceTableParams
    naturalMortalityOfLifeExpectancy; norm_num
private lemma franceSC_k₃ :
    franceSensitivityConsistentParams.k₃ = 77072323 / 75856125 := by
  rw [SIHURParams.k₃_def]; unfold franceSensitivityConsistentParams franceTableParams
    naturalMortalityOfLifeExpectancy; norm_num
private lemma franceSC_R₂ :
    reproR₂ franceSensitivityConsistentParams = 428294492398398204 / 992676170760481206095 := by
  rw [reproR₂_def, franceSC_k₁, franceSC_k₂]
  unfold franceSensitivityConsistentParams franceTableParams; norm_num
private lemma franceSC_R₃ :
    reproR₃ franceSensitivityConsistentParams =
      1039640337669902206796784 / 15301571693450992630316681737 := by
  rw [reproR₃_def, franceSC_k₁, franceSC_k₂, franceSC_k₃]
  unfold franceSensitivityConsistentParams franceTableParams; norm_num
private lemma franceSC_R₄ :
    reproR₄ franceSensitivityConsistentParams =
      1260711620866623375 / 17441271205225908376412 := by
  rw [reproR₄_def, franceSC_k₁, franceSC_k₃]
  unfold franceSensitivityConsistentParams franceTableParams; norm_num
private lemma franceSC_R₀ :
    basicReproNumber franceSensitivityConsistentParams =
      1232357273135947507519532750373 / 306031433869019852606333634740 := by
  have hp := franceSensitivityConsistentParams_isBiological
  rw [basicReproNumber_eq_sum hp.k₁_pos.ne' hp.k₂_pos.ne' hp.k₃_pos.ne',
    reproR₁_def, franceSC_k₁, franceSC_R₂, franceSC_R₃, franceSC_R₄]
  unfold franceSensitivityConsistentParams franceTableParams; norm_num

/-- Bounds `4 < R₀ < 4.1` for `franceSensitivityConsistentParams`. -/
theorem franceSensitivityConsistentParams_supercritical :
    4 < basicReproNumber franceSensitivityConsistentParams ∧
      basicReproNumber franceSensitivityConsistentParams < 41 / 10 := by
  rw [franceSC_R₀]; constructor <;> norm_num

/-- Table 2 sensitivity-index consistency brackets (`SIURDmodel.tex`, lines 450–477): at
`franceSensitivityConsistentParams` (`R₀ ≈ 4.0269`), all 13 printed numeric Table 2 indices match
their signs and agree to 4 significant digits (`-7.0207e-4` vs printed `-7.0205e-4` for `γ₂`),
together with `Ω_Λ = 0` (`-` in Table 2). -/
theorem franceSensitivityConsistentParams_table2_bounds :
    let p := franceSensitivityConsistentParams
    sensitivityIndex (fun x ↦ basicReproNumber { p with Λ := x }) p.Λ = 0 ∧
    sensitivityIndex (fun x ↦ basicReproNumber { p with β := x }) p.β = 1 ∧
    (-65048 / 10 ^ 8 < sensitivityIndex (fun x ↦ basicReproNumber { p with μ := x }) p.μ ∧
      sensitivityIndex (fun x ↦ basicReproNumber { p with μ := x }) p.μ < -65047 / 10 ^ 8) ∧
    (-9922 / 10 ^ 5 < sensitivityIndex (fun x ↦ basicReproNumber { p with δ₁ := x }) p.δ₁ ∧
      sensitivityIndex (fun x ↦ basicReproNumber { p with δ₁ := x }) p.δ₁ < -9921 / 10 ^ 5) ∧
    (-2332 / 10 ^ 8 < sensitivityIndex (fun x ↦ basicReproNumber { p with δ₂ := x }) p.δ₂ ∧
      sensitivityIndex (fun x ↦ basicReproNumber { p with δ₂ := x }) p.δ₂ < -2331 / 10 ^ 8) ∧
    (-14258 / 10 ^ 9 < sensitivityIndex (fun x ↦ basicReproNumber { p with δ₃ := x }) p.δ₃ ∧
      sensitivityIndex (fun x ↦ basicReproNumber { p with δ₃ := x }) p.δ₃ < -14257 / 10 ^ 9) ∧
    (-8882 / 10 ^ 4 < sensitivityIndex (fun x ↦ basicReproNumber { p with θ₁ := x }) p.θ₁ ∧
      sensitivityIndex (fun x ↦ basicReproNumber { p with θ₁ := x }) p.θ₁ < -8881 / 10 ^ 4) ∧
    (-93242 / 10 ^ 9 < sensitivityIndex (fun x ↦ basicReproNumber { p with θ₂ := x }) p.θ₂ ∧
      sensitivityIndex (fun x ↦ basicReproNumber { p with θ₂ := x }) p.θ₂ < -93241 / 10 ^ 9) ∧
    (-20564 / 10 ^ 9 < sensitivityIndex (fun x ↦ basicReproNumber { p with θ₃ := x }) p.θ₃ ∧
      sensitivityIndex (fun x ↦ basicReproNumber { p with θ₃ := x }) p.θ₃ < -20563 / 10 ^ 9) ∧
    (-1113 / 10 ^ 5 < sensitivityIndex (fun x ↦ basicReproNumber { p with γ₁ := x }) p.γ₁ ∧
      sensitivityIndex (fun x ↦ basicReproNumber { p with γ₁ := x }) p.γ₁ < -1112 / 10 ^ 5) ∧
    (-70208 / 10 ^ 8 < sensitivityIndex (fun x ↦ basicReproNumber { p with γ₂ := x }) p.γ₂ ∧
      sensitivityIndex (fun x ↦ basicReproNumber { p with γ₂ := x }) p.γ₂ < -70207 / 10 ^ 8) ∧
    (94130 / 10 ^ 10 < sensitivityIndex (fun x ↦ basicReproNumber { p with τ := x }) p.τ ∧
      sensitivityIndex (fun x ↦ basicReproNumber { p with τ := x }) p.τ < 94131 / 10 ^ 10) ∧
    (10714 / 10 ^ 8 < sensitivityIndex (fun x ↦ basicReproNumber { p with q := x }) p.q ∧
      sensitivityIndex (fun x ↦ basicReproNumber { p with q := x }) p.q < 10715 / 10 ^ 8) ∧
    (34822 / 10 ^ 9 < sensitivityIndex (fun x ↦ basicReproNumber { p with m := x }) p.m ∧
      sensitivityIndex (fun x ↦ basicReproNumber { p with m := x }) p.m < 34823 / 10 ^ 9) := by
  intro p
  have hp := franceSensitivityConsistentParams_isBiological
  refine ⟨sensitivityIndex_basicReproNumber_Λ p, sensitivityIndex_basicReproNumber_β hp,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [p]
  · rw [sensitivityIndex_basicReproNumber_μ hp, franceSC_k₁, franceSC_k₂, franceSC_k₃,
      franceSC_R₂, franceSC_R₃, franceSC_R₄, franceSC_R₀]
    unfold franceSensitivityConsistentParams franceTableParams naturalMortalityOfLifeExpectancy
    constructor <;> norm_num
  · rw [sensitivityIndex_basicReproNumber_δ₁ hp, franceSC_k₁]
    unfold franceSensitivityConsistentParams franceTableParams; constructor <;> norm_num
  · rw [sensitivityIndex_basicReproNumber_δ₂ hp, franceSC_k₂, franceSC_R₂, franceSC_R₃,
      franceSC_R₀]; unfold franceSensitivityConsistentParams franceTableParams
    constructor <;> norm_num
  · rw [sensitivityIndex_basicReproNumber_δ₃ hp, franceSC_k₃, franceSC_R₃, franceSC_R₄,
      franceSC_R₀]; unfold franceSensitivityConsistentParams franceTableParams
    constructor <;> norm_num
  · rw [sensitivityIndex_basicReproNumber_θ₁ hp, franceSC_k₁]
    unfold franceSensitivityConsistentParams franceTableParams; constructor <;> norm_num
  · rw [sensitivityIndex_basicReproNumber_θ₂ hp, franceSC_k₂, franceSC_R₂, franceSC_R₃,
      franceSC_R₀]; unfold franceSensitivityConsistentParams franceTableParams
    constructor <;> norm_num
  · rw [sensitivityIndex_basicReproNumber_θ₃ hp, franceSC_k₃, franceSC_R₃, franceSC_R₄,
      franceSC_R₀]; unfold franceSensitivityConsistentParams franceTableParams
    constructor <;> norm_num
  · rw [sensitivityIndex_basicReproNumber_γ₁ hp, franceSC_k₁, franceSC_R₂, franceSC_R₃,
      franceSC_R₀]; unfold franceSensitivityConsistentParams franceTableParams
    constructor <;> norm_num
  · rw [sensitivityIndex_basicReproNumber_γ₂ hp, franceSC_k₁, franceSC_R₄, franceSC_R₀]
    unfold franceSensitivityConsistentParams; constructor <;> norm_num
  · rw [sensitivityIndex_basicReproNumber_τ hp, franceSC_k₁, franceSC_k₂, franceSC_k₃, franceSC_R₀]
    unfold franceSensitivityConsistentParams franceTableParams naturalMortalityOfLifeExpectancy
    constructor <;> norm_num
  · rw [sensitivityIndex_basicReproNumber_q hp, franceSC_R₂, franceSC_R₀]; constructor <;> norm_num
  · rw [sensitivityIndex_basicReproNumber_m hp, franceSC_R₃, franceSC_R₄, franceSC_R₀]
    constructor <;> norm_num

/-- Subcritical biological parameter set (`β = 1/100`, `R₀ < 1`), witnessing joint non-vacuity of
all subcritical stability theorems (`jacobianDFE_eigenvalues_sector_of_basicReproNumber_lt_one`
and `tendsto_dfe_of_basicReproNumber_lt_one`). -/
noncomputable def subcriticalBiologicalParams : SIHURParams :=
  { franceBiologicalParams with β := 1 / 100 }

/-- Proof that `subcriticalBiologicalParams` satisfies `SIHURParams.IsBiological`. -/
theorem subcriticalBiologicalParams_isBiological : subcriticalBiologicalParams.IsBiological :=
  { franceBiologicalParams_isBiological with
    hβ := by unfold subcriticalBiologicalParams; norm_num }

/-- Subcriticality `R₀ < 1` of `subcriticalBiologicalParams`. -/
theorem subcriticalBiologicalParams_lt_one :
    basicReproNumber subcriticalBiologicalParams < 1 := by
  rw [basicReproNumber_def, SIHURParams.k₁_def, SIHURParams.k₂_def, SIHURParams.k₃_def]
  unfold subcriticalBiologicalParams franceBiologicalParams franceTableParams
    naturalMortalityOfLifeExpectancy
  norm_num

/-- Joint non-vacuity witness demonstrating that both the subcritical (`R₀ < 1`) and supercritical
(`R₀ > 1`) regimes of `SIHURParams.IsBiological` and `feasibleRegion` are simultaneously realized
by concrete biological parameter sets and states. -/
theorem exists_joint_witness_subcritical_and_supercritical :
    (subcriticalBiologicalParams.IsBiological ∧
      basicReproNumber subcriticalBiologicalParams < 1 ∧
      dfe subcriticalBiologicalParams ∈ feasibleRegion subcriticalBiologicalParams) ∧
    (franceBiologicalParams.IsBiological ∧
      1 < basicReproNumber franceBiologicalParams ∧
      dfe franceBiologicalParams ∈ feasibleRegion franceBiologicalParams ∧
      franceInitialState ∈ ODE.nonnegOrthant (Fin 5) ∧
      totalPop franceInitialState = 65273511) :=
  ⟨⟨subcriticalBiologicalParams_isBiological, subcriticalBiologicalParams_lt_one,
      dfe_mem_feasibleRegion subcriticalBiologicalParams_isBiological.hΛ.le
        subcriticalBiologicalParams_isBiological.hμ⟩,
    ⟨franceBiologicalParams_isBiological, by linarith [franceParams_supercritical.2],
      dfe_mem_feasibleRegion franceBiologicalParams_isBiological.hΛ.le
        franceBiologicalParams_isBiological.hμ,
      franceInitialState_mem_nonnegOrthant.1, franceInitialState_totalPop⟩⟩

end FranceCaseStudy

end Papers.arxiv_2208_07717
