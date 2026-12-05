module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jixiang Zhang, Yinfei Xu, "On Discrete Age
   of Information of Infinite Size Status Updating System", arXiv:2204.11532 (v1),
   https://arxiv.org/abs/2204.11532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11532.SizeOneComparison

/-!
# Monotonicity Dichotomy and Optimal Traffic Intensity

Comparative monotonicity analysis of average AoI versus traffic intensity $\rho$ for size-1 and
infinite-size status updating systems:

- For size $1$ ($M/M/1/1$ and $Ber/Geo/1/1$), the average AoI is strictly decreasing across the
  admissible load interval.
- For infinite capacity ($Ber/Geo/1/\infty$ and $M/M/1/\infty$), there exists a unique interior
  optimal traffic load $\rho^* \in (0, 1)$ solving $(1 - \rho)^2 = (1 - \gamma) \rho^3 (2 - \rho)$
  (reducing to $(1 - \rho)^2 = \rho^3 (2 - \rho)$ with $\rho^* \in (0.53, 0.54)$ for
  $M/M/1/\infty$), such that average AoI strictly decreases on $(0, \rho^*]$, attains its strict
  global minimum at $\rho^*$, and strictly increases on $[\rho^*, 1)$, with
  $\rho^*_{M/M/1/\infty} < \rho^*_{Ber/Geo/1/\infty}(\gamma)$ for all $0 < \gamma < 1$.

## Main declarations

- `Papers.arxiv_2204_11532.mm11Mean_strictAntiOn`,
  `Papers.arxiv_2204_11532.aoiOneMeanByLoad_strictAntiOn`: strict decrease of average AoI in
  traffic load for continuous $M/M/1/1$ and discrete $Ber/Geo/1/1$.
- `Papers.arxiv_2204_11532.isAoIInfOptimalLoad`, `Papers.arxiv_2204_11532.aoiInfLoadPoly`,
  `Papers.arxiv_2204_11532.existsUnique_isAoIInfOptimalLoad`,
  `Papers.arxiv_2204_11532.aoiInfOptimalLoad`,
  `Papers.arxiv_2204_11532.aoiInfMeanByLoad_sub_optimal`,
  `Papers.arxiv_2204_11532.aoiInfMeanByLoad_lt_of_optimal`,
  `Papers.arxiv_2204_11532.aoiInfMeanByLoad_strictAntiOn_left`,
  `Papers.arxiv_2204_11532.aoiInfMeanByLoad_strictMonoOn_right`: existence, uniqueness, strict
  global optimality, and valley monotonicity around $\rho^*(\gamma)$ for $Ber/Geo/1/\infty$.
- `Papers.arxiv_2204_11532.isMM1InfOptimalLoad`,
  `Papers.arxiv_2204_11532.existsUnique_isMM1InfOptimalLoad`,
  `Papers.arxiv_2204_11532.mm1InfOptimalLoad`,
  `Papers.arxiv_2204_11532.mm1InfOptimalLoad_mem_approx`,
  `Papers.arxiv_2204_11532.mm1InfMean_lt_of_optimal`,
  `Papers.arxiv_2204_11532.mm1InfOptimalLoad_lt_aoiInfOptimalLoad`,
  `Papers.arxiv_2204_11532.aoiInfOptimalLoad_half_mem_approx`: continuous $M/M/1/\infty$ optimal
  load $\rho^* \in (0.53, 0.54)$, global optimality, strict dominance
  $\rho^*_{M/M/1/\infty} < \rho^*_{Ber/Geo/1/\infty}(\gamma)$, and enclosure at $\gamma = 1/2$.

## Source correspondence

Labels below refer to `bare_conf.tex` (`arXiv:2204.11532v1`):

- Section IV Property (ii) and Fig. 2(c) (`\label{sec4}`, lines 876–877):
  `Papers.arxiv_2204_11532.mm11Mean_strictAntiOn`,
  `Papers.arxiv_2204_11532.aoiOneMeanByLoad_strictAntiOn`,
  `Papers.arxiv_2204_11532.existsUnique_isAoIInfOptimalLoad`,
  `Papers.arxiv_2204_11532.aoiInfOptimalLoad`,
  `Papers.arxiv_2204_11532.aoiInfMeanByLoad_lt_of_optimal`,
  `Papers.arxiv_2204_11532.aoiInfMeanByLoad_strictAntiOn_left`,
  `Papers.arxiv_2204_11532.aoiInfMeanByLoad_strictMonoOn_right`,
  `Papers.arxiv_2204_11532.mm1InfOptimalLoad_mem_approx`,
  `Papers.arxiv_2204_11532.mm1InfOptimalLoad_lt_aoiInfOptimalLoad`,
  `Papers.arxiv_2204_11532.aoiInfOptimalLoad_half_mem_approx`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_11532

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology unitInterval

/-- Monotonicity for continuous size 1: for `μ > 0`, `overline{Δ}_{M/M/1/1}(μ, ρ)` is strictly
decreasing in `ρ > 0`. -/
theorem mm11Mean_strictAntiOn {μ : ℝ} (hμ0 : 0 < μ) :
    StrictAntiOn (mm11Mean μ) (Set.Ioi 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  change 0 < ρ₁ at hρ₁
  change 0 < ρ₂ at hρ₂
  rw [← sub_pos, mm11Mean_def, mm11Mean_def]
  have h1p₁ : 0 < 1 + ρ₁ := by linarith
  have h1p₂ : 0 < 1 + ρ₂ := by linarith
  have heq : 1 / μ * (1 + 1 / ρ₁ + ρ₁ / (1 + ρ₁)) -
      1 / μ * (1 + 1 / ρ₂ + ρ₂ / (1 + ρ₂)) =
      (ρ₂ - ρ₁) * (1 + ρ₁ + ρ₂) /
        (μ * ρ₁ * ρ₂ * (1 + ρ₁) * (1 + ρ₂)) := by
    field_simp [hμ0.ne', hρ₁.ne', hρ₂.ne', h1p₁.ne', h1p₂.ne']
    ring
  rw [heq]
  have hdiff : 0 < ρ₂ - ρ₁ := sub_pos.mpr hlt
  positivity

/-- Monotonicity for discrete size 1: for `0 < γ < 1`, `overline{Δ}_{Ber/Geo/1/1}(γ, ρ)` is
strictly decreasing on `0 < ρ ≤ 1 / γ` (and in particular on `0 < ρ < 1`). -/
theorem aoiOneMeanByLoad_strictAntiOn {γ : ℝ} (hq0 : 0 < γ) (hq1 : γ < 1) :
    StrictAntiOn (aoiOneMeanByLoad γ) (Set.Ioc 0 (1 / γ)) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  rcases hρ₁ with ⟨hρ₁0, hρ₁_ub⟩
  rcases hρ₂ with ⟨hρ₂0, hρ₂_ub⟩
  rw [← sub_pos, aoiOneMeanByLoad_def, aoiOneMeanByLoad_def]
  set q : ℝ := 1 - γ
  have hq_pos : 0 < q := sub_pos.mpr hq1
  have hden₁ : 0 < 1 + q * ρ₁ := by positivity
  have hden₂ : 0 < 1 + q * ρ₂ := by positivity
  have hden₁' : 1 / q + ρ₁ ≠ 0 := by
    intro h
    have hmul : q * (1 / q + ρ₁) = 0 := by rw [h, mul_zero]
    have hexp : q * (1 / q + ρ₁) = 1 + q * ρ₁ := by field_simp [hq_pos.ne']
    exact hden₁.ne' (hexp ▸ hmul)
  have hden₂' : 1 / q + ρ₂ ≠ 0 := by
    intro h
    have hmul : q * (1 / q + ρ₂) = 0 := by rw [h, mul_zero]
    have hexp : q * (1 / q + ρ₂) = 1 + q * ρ₂ := by field_simp [hq_pos.ne']
    exact hden₂.ne' (hexp ▸ hmul)
  have heq : 1 / γ * (q + 1 / ρ₁ + ρ₁ / (1 / q + ρ₁)) -
      1 / γ * (q + 1 / ρ₂ + ρ₂ / (1 / q + ρ₂)) =
      (ρ₂ - ρ₁) * (1 + q * (ρ₁ + ρ₂ - γ * ρ₁ * ρ₂)) /
        (γ * ρ₁ * ρ₂ * (1 + q * ρ₁) * (1 + q * ρ₂)) := by
    field_simp [hq0.ne', hq_pos.ne', hρ₁0.ne', hρ₂0.ne', hden₁', hden₂']
    ring
  rw [heq]
  have hγρ₁ : γ * ρ₁ ≤ 1 := (le_div_iff₀' hq0).mp hρ₁_ub
  have hγρ₂ : γ * ρ₂ ≤ 1 := (le_div_iff₀' hq0).mp hρ₂_ub
  have hbr : 0 < 1 + q * (ρ₁ + ρ₂ - γ * ρ₁ * ρ₂) := by
    have h1 : 0 ≤ 1 - γ * ρ₁ := sub_nonneg.mpr hγρ₁
    have hprod : 0 < ρ₁ + ρ₂ - γ * ρ₁ * ρ₂ := by
      have hid : γ * (ρ₁ + ρ₂ - γ * ρ₁ * ρ₂) =
          γ * ρ₁ + γ * ρ₂ * (1 - γ * ρ₁) := by ring
      have hterm1 : 0 < γ * ρ₁ := mul_pos hq0 hρ₁0
      have hterm2 : 0 ≤ γ * ρ₂ * (1 - γ * ρ₁) := mul_nonneg (mul_pos hq0 hρ₂0).le h1
      have hpos : 0 < γ * (ρ₁ + ρ₂ - γ * ρ₁ * ρ₂) := by linarith
      exact (mul_pos_iff_of_pos_left hq0).mp hpos
    positivity
  have hdiff : 0 < ρ₂ - ρ₁ := sub_pos.mpr hlt
  positivity

/-- Stationarity and global optimality condition `(1 - ρ)^2 = (1 - γ) * ρ^3 * (2 - ρ)`
characterizing the unique traffic load minimizing `overline{Δ}_{Ber/Geo/1/∞}(γ, ρ)` on `(0, 1)`. -/
def isAoIInfOptimalLoad (γ ρ : ℝ) : Prop :=
  (1 - ρ) ^ 2 = (1 - γ) * ρ ^ 3 * (2 - ρ)

/-- Definitional equation for `isAoIInfOptimalLoad`. -/
lemma isAoIInfOptimalLoad_def (γ ρ : ℝ) :
    isAoIInfOptimalLoad γ ρ ↔ (1 - ρ) ^ 2 = (1 - γ) * ρ ^ 3 * (2 - ρ) := Iff.rfl

/-- Quartic stationarity polynomial `(1 - ρ)^2 - (1 - γ) * ρ^3 * (2 - ρ)` whose unique root in
`(0, 1)` gives the optimal discrete traffic load `ρ*(γ)`. -/
def aoiInfLoadPoly (γ ρ : ℝ) : ℝ :=
  (1 - ρ) ^ 2 - (1 - γ) * ρ ^ 3 * (2 - ρ)

/-- Definitional equation for `aoiInfLoadPoly`. -/
lemma aoiInfLoadPoly_def (γ ρ : ℝ) :
    aoiInfLoadPoly γ ρ = (1 - ρ) ^ 2 - (1 - γ) * ρ ^ 3 * (2 - ρ) := rfl

/-- Zero locus characterization of `aoiInfLoadPoly`. -/
lemma aoiInfLoadPoly_eq_zero_iff (γ ρ : ℝ) :
    aoiInfLoadPoly γ ρ = 0 ↔ isAoIInfOptimalLoad γ ρ := by
  rw [aoiInfLoadPoly_def, isAoIInfOptimalLoad_def, sub_eq_zero]

/-- Strict decrease of `aoiInfLoadPoly γ` on `(0, 1)` whenever `γ < 1`. -/
theorem aoiInfLoadPoly_strictAntiOn {γ : ℝ} (hq1 : γ < 1) :
    StrictAntiOn (aoiInfLoadPoly γ) (Set.Ioo 0 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  rcases hρ₁ with ⟨hρ₁0, hρ₁1⟩
  rcases hρ₂ with ⟨hρ₂0, hρ₂1⟩
  rw [← sub_pos, aoiInfLoadPoly_def, aoiInfLoadPoly_def]
  have hsq : (1 - ρ₂) ^ 2 < (1 - ρ₁) ^ 2 :=
    sq_lt_sq' (by linarith) (by linarith)
  have hcub : ρ₁ ^ 3 * (2 - ρ₁) < ρ₂ ^ 3 * (2 - ρ₂) := by
    rw [← sub_pos]
    have hfact : ρ₂ ^ 3 * (2 - ρ₂) - ρ₁ ^ 3 * (2 - ρ₁) =
        (ρ₂ - ρ₁) * (ρ₂ ^ 2 * (2 - ρ₂) + ρ₂ * ρ₁ * (2 - ρ₂ - ρ₁) + ρ₁ ^ 2 * (2 - ρ₁)) := by
      ring
    rw [hfact]
    have hdiff : 0 < ρ₂ - ρ₁ := sub_pos.mpr hlt
    have h22 : 0 < 2 - ρ₂ := by linarith
    have h21 : 0 < 2 - ρ₁ := by linarith
    have h221 : 0 < 2 - ρ₂ - ρ₁ := by linarith
    positivity
  have hq_pos : 0 < 1 - γ := sub_pos.mpr hq1
  have hmul : (1 - γ) * (ρ₁ ^ 3 * (2 - ρ₁)) < (1 - γ) * (ρ₂ ^ 3 * (2 - ρ₂)) :=
    mul_lt_mul_of_pos_left hcub hq_pos
  linarith

/-- Existence and uniqueness of the optimal traffic intensity `ρ* ∈ (0, 1)` minimizing
`overline{Δ}_{Ber/Geo/1/∞}(γ, ρ)` for `γ < 1`. -/
theorem existsUnique_isAoIInfOptimalLoad {γ : ℝ} (hq1 : γ < 1) :
    ∃! ρ : ℝ, ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ isAoIInfOptimalLoad γ ρ := by
  have hcont : ContinuousOn (aoiInfLoadPoly γ) (Set.Icc 0 1) := by
    change ContinuousOn (fun ρ : ℝ ↦ (1 - ρ) ^ 2 - (1 - γ) * ρ ^ 3 * (2 - ρ)) (Set.Icc 0 1)
    fun_prop
  have h0 : aoiInfLoadPoly γ 0 = 1 := by simp [aoiInfLoadPoly_def]
  have h1 : aoiInfLoadPoly γ 1 = -(1 - γ) := by
    rw [aoiInfLoadPoly_def]
    ring
  have hivt : (0 : ℝ) ∈ aoiInfLoadPoly γ '' Set.Ioo 0 1 := by
    refine intermediate_value_Ioo' zero_le_one hcont ?_
    rw [h0, h1]
    exact ⟨by linarith, zero_lt_one⟩
  rcases hivt with ⟨ρ, hρ_mem, hρ_eq⟩
  refine ⟨ρ, ⟨hρ_mem, (aoiInfLoadPoly_eq_zero_iff γ ρ).mp hρ_eq⟩, ?_⟩
  rintro ρ' ⟨hρ'_mem, hρ'_opt⟩
  exact (aoiInfLoadPoly_strictAntiOn hq1).injOn hρ'_mem hρ_mem
    (((aoiInfLoadPoly_eq_zero_iff γ ρ').mpr hρ'_opt).trans hρ_eq.symm)

/-- The unique optimal discrete traffic intensity `ρ*(γ) ∈ (0, 1)` minimizing
`overline{Δ}_{Ber/Geo/1/∞}(γ, ρ)` for `γ < 1`. -/
noncomputable def aoiInfOptimalLoad {γ : ℝ} (hq1 : γ < 1) : ℝ :=
  Classical.choose (existsUnique_isAoIInfOptimalLoad hq1).exists

/-- `aoiInfOptimalLoad` lies strictly in `(0, 1)`. -/
theorem aoiInfOptimalLoad_mem_Ioo {γ : ℝ} (hq1 : γ < 1) :
    aoiInfOptimalLoad hq1 ∈ Set.Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec (existsUnique_isAoIInfOptimalLoad hq1).exists).1

/-- `aoiInfOptimalLoad` satisfies `isAoIInfOptimalLoad`. -/
theorem isAoIInfOptimalLoad_aoiInfOptimalLoad {γ : ℝ} (hq1 : γ < 1) :
    isAoIInfOptimalLoad γ (aoiInfOptimalLoad hq1) :=
  (Classical.choose_spec (existsUnique_isAoIInfOptimalLoad hq1).exists).2

/-- Uniqueness characterization of `aoiInfOptimalLoad`. -/
theorem eq_aoiInfOptimalLoad {γ : ℝ} (hq1 : γ < 1) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hopt : isAoIInfOptimalLoad γ ρ) :
    ρ = aoiInfOptimalLoad hq1 :=
  (existsUnique_isAoIInfOptimalLoad hq1).unique ⟨⟨hρ0, hρ1⟩, hopt⟩
    ⟨aoiInfOptimalLoad_mem_Ioo hq1, isAoIInfOptimalLoad_aoiInfOptimalLoad hq1⟩

/-- Exact nonnegativity identity around the optimal load `ρ*`: for any `γ < 1`, `γ ≠ 0`,
`ρ ∈ (0, 1)`, and `ρ* ∈ (0, 1)` satisfying `isAoIInfOptimalLoad γ ρ*`, the excess average AoI is a
positive multiple of `(ρ - ρ*)^2`. -/
theorem aoiInfMeanByLoad_sub_optimal {γ ρ ρStar : ℝ}
    (hq0 : γ ≠ 0) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hStar0 : 0 < ρStar) (hStar1 : ρStar < 1)
    (hopt : isAoIInfOptimalLoad γ ρStar) :
    aoiInfMeanByLoad γ ρ - aoiInfMeanByLoad γ ρStar =
      (ρ - ρStar) ^ 2 *
        ((1 - ρStar) + (1 - γ) * ρStar * ((1 - ρStar) * ρ + (2 - ρStar) * ρStar)) /
        (γ * ρ * ρStar * (1 - ρ) * (1 - ρStar)) := by
  rw [aoiInfMeanByLoad_def, aoiInfMeanByLoad_def]
  have hpoly : (1 - ρStar) ^ 2 = (1 - γ) * ρStar ^ 3 * (2 - ρStar) := hopt
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.mpr hρ1).ne'
  have h1Star : 1 - ρStar ≠ 0 := (sub_pos.mpr hStar1).ne'
  field_simp [hq0, hρ0.ne', hρ1.ne, hStar0.ne', hStar1.ne, h1ρ, h1Star]
  linear_combination -(ρ - ρStar) * hpoly

/-- Global optimality of `aoiInfOptimalLoad` on `(0, 1)`: for all `ρ ∈ (0, 1)` with
`ρ ≠ aoiInfOptimalLoad hq1`, `aoiInfMeanByLoad γ (aoiInfOptimalLoad hq1) < aoiInfMeanByLoad γ ρ`. -/
theorem aoiInfMeanByLoad_lt_of_optimal {γ ρ : ℝ}
    (hq0 : 0 < γ) (hq1 : γ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hne : ρ ≠ aoiInfOptimalLoad hq1) :
    aoiInfMeanByLoad γ (aoiInfOptimalLoad hq1) < aoiInfMeanByLoad γ ρ := by
  set ρStar := aoiInfOptimalLoad hq1
  obtain ⟨hStar0, hStar1⟩ := aoiInfOptimalLoad_mem_Ioo hq1
  have hopt := isAoIInfOptimalLoad_aoiInfOptimalLoad hq1
  rw [← sub_pos, aoiInfMeanByLoad_sub_optimal hq0.ne' hρ0 hρ1 hStar0 hStar1 hopt]
  have hsq : 0 < (ρ - ρStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have h1q : 0 < 1 - γ := sub_pos.mpr hq1
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1Star : 0 < 1 - ρStar := sub_pos.mpr hStar1
  have h2Star : 0 < 2 - ρStar := by linarith
  positivity

private lemma optimalLoad_rec_eq {γ ρStar : ℝ} (hStar0 : ρStar ≠ 0) (h1Star : 1 - ρStar ≠ 0)
    (hp : (1 - ρStar) ^ 2 = (1 - γ) * ρStar ^ 3 * (2 - ρStar)) :
    (1 - γ) / (1 - ρStar) ^ 2 = 1 / ρStar ^ 2 + (1 - γ) := by
  rw [show (1 : ℝ) / ρStar ^ 2 + (1 - γ) = (1 + (1 - γ) * ρStar ^ 2) / ρStar ^ 2 by
    field_simp [hStar0]]
  rw [div_eq_div_iff (pow_ne_zero 2 h1Star) (pow_ne_zero 2 hStar0)]
  linear_combination -hp

/-- Strict valley monotonicity to the left of `ρ*`: `aoiInfMeanByLoad γ` is strictly decreasing on
`(0, aoiInfOptimalLoad hq1]`. -/
theorem aoiInfMeanByLoad_strictAntiOn_left {γ : ℝ} (hq0 : 0 < γ) (hq1 : γ < 1) :
    StrictAntiOn (aoiInfMeanByLoad γ) (Set.Ioc 0 (aoiInfOptimalLoad hq1)) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  set ρStar := aoiInfOptimalLoad hq1
  obtain ⟨hStar0, hStar1⟩ := aoiInfOptimalLoad_mem_Ioo hq1
  rcases hρ₁ with ⟨hρ₁0, _⟩
  rcases hρ₂ with ⟨hρ₂0, hρ₂_le⟩
  have hρ₁1 : ρ₁ < 1 := by linarith
  have hρ₂1 : ρ₂ < 1 := by linarith
  rw [← sub_pos, aoiInfMeanByLoad_def, aoiInfMeanByLoad_def]
  have h1ρ₁ : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁1
  have h1ρ₂ : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂1
  have h1Star : 0 < 1 - ρStar := sub_pos.mpr hStar1
  have h1q : 0 < 1 - γ := sub_pos.mpr hq1
  have hopt := optimalLoad_rec_eq hStar0.ne' h1Star.ne'
    ((isAoIInfOptimalLoad_def _ _).mp (isAoIInfOptimalLoad_aoiInfOptimalLoad hq1))
  have hprod_rho : ρ₁ * ρ₂ < ρStar ^ 2 := by nlinarith
  have hprod_one : (1 - ρStar) ^ 2 ≤ (1 - ρ₁) * (1 - ρ₂) := by nlinarith
  have h1 : 1 / ρStar ^ 2 < 1 / (ρ₁ * ρ₂) :=
    div_lt_div_of_pos_left zero_lt_one (mul_pos hρ₁0 hρ₂0) hprod_rho
  have h2 : (1 - γ) / ((1 - ρ₁) * (1 - ρ₂)) ≤ (1 - γ) / (1 - ρStar) ^ 2 :=
    div_le_div_of_nonneg_left h1q.le (sq_pos_of_pos h1Star) hprod_one
  have hbr : 0 < 1 / (ρ₁ * ρ₂) + (1 - γ) - (1 - γ) / ((1 - ρ₁) * (1 - ρ₂)) := by linarith
  have heq : 1 / γ * (1 - γ + 1 / ρ₁ + ρ₁ ^ 2 * (1 - γ) / (1 - ρ₁)) -
      1 / γ * (1 - γ + 1 / ρ₂ + ρ₂ ^ 2 * (1 - γ) / (1 - ρ₂)) =
      (ρ₂ - ρ₁) / γ * (1 / (ρ₁ * ρ₂) + (1 - γ) - (1 - γ) / ((1 - ρ₁) * (1 - ρ₂))) := by
    field_simp [hq0.ne', hρ₁0.ne', hρ₂0.ne', h1ρ₁.ne', h1ρ₂.ne']
    ring
  rw [heq]
  exact mul_pos (div_pos (sub_pos.mpr hlt) hq0) hbr

/-- Strict valley monotonicity to the right of `ρ*`: `aoiInfMeanByLoad γ` is strictly increasing on
`[aoiInfOptimalLoad hq1, 1)`. -/
theorem aoiInfMeanByLoad_strictMonoOn_right {γ : ℝ} (hq0 : 0 < γ) (hq1 : γ < 1) :
    StrictMonoOn (aoiInfMeanByLoad γ) (Set.Ico (aoiInfOptimalLoad hq1) 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  set ρStar := aoiInfOptimalLoad hq1
  obtain ⟨hStar0, hStar1⟩ := aoiInfOptimalLoad_mem_Ioo hq1
  rcases hρ₁ with ⟨hρ₁_ge, hρ₁1⟩
  rcases hρ₂ with ⟨_, hρ₂1⟩
  have hρ₁0 : 0 < ρ₁ := by linarith
  have hρ₂0 : 0 < ρ₂ := by linarith
  rw [← sub_pos, aoiInfMeanByLoad_def, aoiInfMeanByLoad_def]
  have h1ρ₁ : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁1
  have h1ρ₂ : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂1
  have h1Star : 0 < 1 - ρStar := sub_pos.mpr hStar1
  have h1q : 0 < 1 - γ := sub_pos.mpr hq1
  have hopt := optimalLoad_rec_eq hStar0.ne' h1Star.ne'
    ((isAoIInfOptimalLoad_def _ _).mp (isAoIInfOptimalLoad_aoiInfOptimalLoad hq1))
  have hprod_rho : ρStar ^ 2 < ρ₁ * ρ₂ := by nlinarith
  have hprod_one : (1 - ρ₁) * (1 - ρ₂) ≤ (1 - ρStar) ^ 2 := by nlinarith
  have h1 : 1 / (ρ₁ * ρ₂) < 1 / ρStar ^ 2 :=
    div_lt_div_of_pos_left zero_lt_one (sq_pos_of_pos hStar0) hprod_rho
  have h2 : (1 - γ) / (1 - ρStar) ^ 2 ≤ (1 - γ) / ((1 - ρ₁) * (1 - ρ₂)) :=
    div_le_div_of_nonneg_left h1q.le (mul_pos h1ρ₁ h1ρ₂) hprod_one
  have hbr : 0 < (1 - γ) / ((1 - ρ₁) * (1 - ρ₂)) - 1 / (ρ₁ * ρ₂) - (1 - γ) := by linarith
  have heq : 1 / γ * (1 - γ + 1 / ρ₂ + ρ₂ ^ 2 * (1 - γ) / (1 - ρ₂)) -
      1 / γ * (1 - γ + 1 / ρ₁ + ρ₁ ^ 2 * (1 - γ) / (1 - ρ₁)) =
      (ρ₂ - ρ₁) / γ * ((1 - γ) / ((1 - ρ₁) * (1 - ρ₂)) - 1 / (ρ₁ * ρ₂) - (1 - γ)) := by
    field_simp [hq0.ne', hρ₁0.ne', hρ₂0.ne', h1ρ₁.ne', h1ρ₂.ne']
    ring
  rw [heq]
  exact mul_pos (div_pos (sub_pos.mpr hlt) hq0) hbr

/-- Stationarity condition `(1 - ρ)^2 = ρ^3 * (2 - ρ)` characterizing the unique optimal load
minimizing `overline{Δ}_{M/M/1/∞}(μ, ρ)` on `(0, 1)`. -/
def isMM1InfOptimalLoad (ρ : ℝ) : Prop :=
  isAoIInfOptimalLoad 0 ρ

/-- Definitional equation for `isMM1InfOptimalLoad`. -/
lemma isMM1InfOptimalLoad_def (ρ : ℝ) :
    isMM1InfOptimalLoad ρ ↔ (1 - ρ) ^ 2 = ρ ^ 3 * (2 - ρ) := by
  simp [isMM1InfOptimalLoad, isAoIInfOptimalLoad_def]

/-- Existence and uniqueness of the optimal traffic intensity `ρ* ∈ (0, 1)` minimizing
`overline{Δ}_{M/M/1/∞}(μ, ρ)`. -/
theorem existsUnique_isMM1InfOptimalLoad :
    ∃! ρ : ℝ, ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ isMM1InfOptimalLoad ρ :=
  existsUnique_isAoIInfOptimalLoad zero_lt_one

/-- The unique optimal continuous traffic intensity `ρ* ∈ (0, 1)` minimizing
`overline{Δ}_{M/M/1/∞}(μ, ρ)`. -/
noncomputable def mm1InfOptimalLoad : ℝ :=
  aoiInfOptimalLoad zero_lt_one

/-- `mm1InfOptimalLoad` lies strictly in `(0, 1)`. -/
theorem mm1InfOptimalLoad_mem_Ioo :
    mm1InfOptimalLoad ∈ Set.Ioo (0 : ℝ) 1 :=
  aoiInfOptimalLoad_mem_Ioo zero_lt_one

/-- `mm1InfOptimalLoad` satisfies `isMM1InfOptimalLoad`. -/
theorem isMM1InfOptimalLoad_mm1InfOptimalLoad :
    isMM1InfOptimalLoad mm1InfOptimalLoad :=
  isAoIInfOptimalLoad_aoiInfOptimalLoad zero_lt_one

private lemma optimalLoad_mem_Ioo_of_poly_signs {γ a b : ℝ} (hq1 : γ < 1)
    (ha_mem : a ∈ Set.Ioo (0 : ℝ) 1) (hb_mem : b ∈ Set.Ioo (0 : ℝ) 1)
    (ha_pos : 0 < aoiInfLoadPoly γ a) (hb_neg : aoiInfLoadPoly γ b < 0) :
    aoiInfOptimalLoad hq1 ∈ Set.Ioo a b := by
  obtain ⟨h0, h1⟩ := aoiInfOptimalLoad_mem_Ioo hq1
  have hpoly0 : aoiInfLoadPoly γ (aoiInfOptimalLoad hq1) = 0 :=
    (aoiInfLoadPoly_eq_zero_iff γ (aoiInfOptimalLoad hq1)).mpr
      (isAoIInfOptimalLoad_aoiInfOptimalLoad hq1)
  have hanti := aoiInfLoadPoly_strictAntiOn hq1
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · have hlt' := hanti ⟨h0, h1⟩ ha_mem hlt
      linarith
    · rw [heq] at hpoly0
      linarith
  · by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with hlt | heq
    · have hlt' := hanti hb_mem ⟨h0, h1⟩ hlt
      linarith
    · rw [← heq] at hpoly0
      linarith

/-- Numerical enclosure `0.53 < ρ* < 0.54` for `mm1InfOptimalLoad`. -/
theorem mm1InfOptimalLoad_mem_approx :
    mm1InfOptimalLoad ∈ Set.Ioo (53 / 100 : ℝ) (54 / 100) := by
  refine optimalLoad_mem_Ioo_of_poly_signs zero_lt_one
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_ ?_ <;>
    · rw [aoiInfLoadPoly_def]
      norm_num

/-- Global optimality of `mm1InfOptimalLoad` on `(0, 1)`: for all `ρ ∈ (0, 1)` with
`ρ ≠ mm1InfOptimalLoad`, `mm1InfMean μ mm1InfOptimalLoad < mm1InfMean μ ρ`. -/
theorem mm1InfMean_lt_of_optimal {μ ρ : ℝ}
    (hμ0 : 0 < μ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hne : ρ ≠ mm1InfOptimalLoad) :
    mm1InfMean μ mm1InfOptimalLoad < mm1InfMean μ ρ := by
  obtain ⟨hStar0, hStar1⟩ := mm1InfOptimalLoad_mem_Ioo
  have hopt : (1 - mm1InfOptimalLoad) ^ 2 = mm1InfOptimalLoad ^ 3 * (2 - mm1InfOptimalLoad) :=
    (isMM1InfOptimalLoad_def _).mp isMM1InfOptimalLoad_mm1InfOptimalLoad
  rw [← sub_pos, mm1InfMean_def, mm1InfMean_def]
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.mpr hρ1).ne'
  have h1Star : 1 - mm1InfOptimalLoad ≠ 0 := (sub_pos.mpr hStar1).ne'
  have hdiff_eq : 1 / μ * (1 + 1 / ρ + ρ ^ 2 / (1 - ρ)) -
      1 / μ * (1 + 1 / mm1InfOptimalLoad +
        mm1InfOptimalLoad ^ 2 / (1 - mm1InfOptimalLoad)) =
      (ρ - mm1InfOptimalLoad) ^ 2 *
        ((1 - mm1InfOptimalLoad) + mm1InfOptimalLoad *
          ((1 - mm1InfOptimalLoad) * ρ + (2 - mm1InfOptimalLoad) * mm1InfOptimalLoad)) /
        (μ * ρ * mm1InfOptimalLoad * (1 - ρ) * (1 - mm1InfOptimalLoad)) := by
    field_simp [hμ0.ne', hρ0.ne', hρ1.ne, hStar0.ne', hStar1.ne, h1ρ, h1Star]
    linear_combination -(ρ - mm1InfOptimalLoad) * hopt
  rw [hdiff_eq]
  have hsq : 0 < (ρ - mm1InfOptimalLoad) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have h1ρ' : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1Star' : 0 < 1 - mm1InfOptimalLoad := sub_pos.mpr hStar1
  have h2Star' : 0 < 2 - mm1InfOptimalLoad := by linarith
  positivity

/-- Strict comparison of optimal loads: for every `0 < γ < 1`, the discrete optimal load
`aoiInfOptimalLoad hq1` is strictly greater than the continuous optimal load `mm1InfOptimalLoad`. -/
theorem mm1InfOptimalLoad_lt_aoiInfOptimalLoad {γ : ℝ} (hq0 : 0 < γ) (hq1 : γ < 1) :
    mm1InfOptimalLoad < aoiInfOptimalLoad hq1 := by
  obtain ⟨hc0, hc1⟩ := mm1InfOptimalLoad_mem_Ioo
  obtain ⟨hd0, hd1⟩ := aoiInfOptimalLoad_mem_Ioo hq1
  have hc_opt : (1 - mm1InfOptimalLoad) ^ 2 = mm1InfOptimalLoad ^ 3 * (2 - mm1InfOptimalLoad) :=
    (isMM1InfOptimalLoad_def _).mp isMM1InfOptimalLoad_mm1InfOptimalLoad
  have hd_poly : aoiInfLoadPoly γ (aoiInfOptimalLoad hq1) = 0 :=
    (aoiInfLoadPoly_eq_zero_iff γ _).mpr (isAoIInfOptimalLoad_aoiInfOptimalLoad hq1)
  have hc_poly : aoiInfLoadPoly γ (aoiInfOptimalLoad hq1) <
      aoiInfLoadPoly γ mm1InfOptimalLoad := by
    rw [hd_poly, aoiInfLoadPoly_def]
    have hval : (1 - mm1InfOptimalLoad) ^ 2 -
        (1 - γ) * mm1InfOptimalLoad ^ 3 * (2 - mm1InfOptimalLoad) =
        γ * mm1InfOptimalLoad ^ 3 * (2 - mm1InfOptimalLoad) := by
      linear_combination hc_opt
    rw [hval]
    have h2 : 0 < 2 - mm1InfOptimalLoad := by linarith
    positivity
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have hlt' := aoiInfLoadPoly_strictAntiOn hq1 ⟨hd0, hd1⟩ ⟨hc0, hc1⟩ hlt
    linarith
  · rw [heq] at hc_poly
    linarith

/-- Numerical enclosure at `γ = 1 / 2`: `0.60 < aoiInfOptimalLoad (1 / 2) < 0.61`. -/
theorem aoiInfOptimalLoad_half_mem_approx :
    aoiInfOptimalLoad (by norm_num : (1 / 2 : ℝ) < 1) ∈
      Set.Ioo (3 / 5 : ℝ) (61 / 100) := by
  refine optimalLoad_mem_Ioo_of_poly_signs (by norm_num : (1 / 2 : ℝ) < 1)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_ ?_ <;>
    · rw [aoiInfLoadPoly_def]
      norm_num

end Papers.arxiv_2204_11532
