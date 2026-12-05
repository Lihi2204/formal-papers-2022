module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Isaiah Meyers, "Harmonic
   Oscillators of Mathematical Biology: Many Faces of a Predator-Prey Model", arXiv:2206.09561,
   https://arxiv.org/abs/2206.09561, DOI: https://doi.org/10.1080/0025570X.2022.2055424.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09561.Basic
public import Papers.arxiv_2206_09561.LyapunovTheory
public import Papers.arxiv_2206_09561.PredatorPrey

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Virus Dynamics: Reproductive Ratio, Outbreak Peak Bound, and Large-Infection-Rate Limit

Formalization under standard Lean axioms of Section 7 ("Virus Dynamics") of Sergiy Koshkin
and Isaiah Meyers, *"Harmonic Oscillators of Mathematical Biology: Many Faces of a Predator-Prey
Model"* (`arXiv:2206.09561`):

1. **Basic reproductive ratio and bifurcation**: definition `basicReprodRatio α γ δ σ = γ * δ /
   (α * σ)`, parameter relation `a = α * (R - 1)` and coexistence viral load
   `a / β = (γ / β) * (δ / σ) * (1 - 1 / R)`, virus extinction for `R ≤ 1`, virus persistence
   for `1 < R`, and the immune-killing modification `β = γ + q` (`γ / (γ + q) < 1`, limit `1` as
   `γ → ∞`).
2. **Trapping oval, tangency, and peak upper bound**: the trapping Lyapunov level
   `trappingLevel α β γ δ σ = V(δ / α, a / β)`, exact tangency of the level curve to
   `x = δ / α` at `(δ / α, a / β)`, unique existence of the upper vertical crossing
   `peakUpperBound α β γ δ σ > a / β` at `x = σ / γ`, its transcendental equation in `R`, and
   exact rectangular confinement `x ≤ δ / α` and `y ≤ peakUpperBound α β γ δ σ` on the sublevel.
3. **Trapping region, positive invariance, and outbreak peak estimate**: definition of
   `virusTrappingRegion α β γ δ σ`, proof of its positive invariance under `dampedPPField`, the
   uniform peak bound `y(t) ≤ peakUpperBound α β γ δ σ` for all `t ≥ 0` along any trajectory
   starting in `virusTrappingRegion`, and specialization to introducing a small viral load
   `0 < y₀ ≤ a / β` into a susceptible cell population `0 < x₀ ≤ δ / α`.
4. **Large-infection-rate asymptotic limit**: unique existence of `peakLimit α δ σ > δ / σ`,
   convergence `peakUpperBound α (β γ) γ δ σ → peakLimit α δ σ` whenever `γ / β γ → 1` as
   `γ → ∞`, and specialization to `β γ = γ + q`.
5. **Concrete witnesses**: parameter witnesses for the outbreak peak bound and the
   large-infection-rate limit.

## Main declarations

* `basicReprodRatio`, `basicReprodRatio_def`, `basicReprodRatio_pos`,
  `one_lt_basicReprodRatio_iff`, `basicReprodRatio_le_one_iff`,
  `dampedPPA_eq_mul_basicReprodRatio_sub_one`, `coexEquilibrium_snd_eq_basicReprodRatio`,
  `virus_extinction_of_basicReprodRatio_le_one`, `virus_persistence_of_one_lt_basicReprodRatio`,
  `gamma_div_gamma_add_lt_one`, `tendsto_div_add_const_atTop`
* `trappingLevel`, `trappingLevel_def`, `trappingLevel_tangency_fderiv`,
  `existsUnique_peakUpperBound`, `peakUpperBound`, `peakUpperBound_def`, `peakUpperBound_spec`,
  `a_div_beta_lt_peakUpperBound`, `peakUpperBound_eq_iff`, `lvLyapunov_eq_trappingLevel_iff`,
  `peakUpperBound_transcendental_eq`, `le_delta_div_alpha_of_lvLyapunov_le_trappingLevel`,
  `le_peakUpperBound_of_lvLyapunov_le_trappingLevel`
* `virusTrappingRegion`, `virusTrappingRegion_def`, `mem_virusTrappingRegion_iff`,
  `isPositivelyInvariant_virusTrappingRegion`, `virus_peak_bound_of_mem_virusTrappingRegion`,
  `virus_outbreak_peak_bound`
* `existsUnique_peakLimit`, `peakLimit`, `peakLimit_def`, `peakLimit_spec`,
  `delta_div_sigma_lt_peakLimit`, `peakLimit_eq`, `tendsto_peakUpperBound_atTop`,
  `tendsto_peakUpperBound_add_atTop`
* Witnesses: `witness_virus_outbreak_peak`, `witness_virus_large_gamma_limit`

## Source correspondence

* `main.tex`:
  * Section 7 ("Virus Dynamics", lines 245--276):
    * Lines 255--257: `basicReprodRatio`, `virus_extinction_of_basicReprodRatio_le_one`,
      `virus_persistence_of_one_lt_basicReprodRatio`, `gamma_div_gamma_add_lt_one`,
      `tendsto_div_add_const_atTop`.
    * Lines 259--270: `trappingLevel`, `trappingLevel_tangency_fderiv`, `peakUpperBound`,
      `lvLyapunov_eq_trappingLevel_iff`, `peakUpperBound_transcendental_eq`,
      `virusTrappingRegion`, `isPositivelyInvariant_virusTrappingRegion`,
      `virus_peak_bound_of_mem_virusTrappingRegion`, `virus_outbreak_peak_bound`.
    * Lines 271--275: `peakLimit`, `tendsto_peakUpperBound_atTop`,
      `tendsto_peakUpperBound_add_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2206_09561

/-! ### 1. Basic Reproductive Ratio, Bifurcation, and Immune Killing Modification -/

section ReproductiveRatio

/-- Basic reproductive ratio $R = \gamma \delta / (\alpha \sigma)$ of the virus dynamics model,
representing the average number of susceptible cells infected by a single virus-producing cell. -/
noncomputable def basicReprodRatio (α γ δ σ : ℝ) : ℝ := γ * δ / (α * σ)

/-- Defining equality for `basicReprodRatio`. -/
theorem basicReprodRatio_def (α γ δ σ : ℝ) :
    basicReprodRatio α γ δ σ = γ * δ / (α * σ) := rfl

/-- Positivity of `basicReprodRatio α γ δ σ` when `α, γ, δ, σ > 0`. -/
theorem basicReprodRatio_pos {α γ δ σ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ) :
    0 < basicReprodRatio α γ δ σ := by
  rw [basicReprodRatio_def]
  positivity

/-- Supercritical regime characterization `1 < R ↔ α * σ < γ * δ` when `0 < α * σ`. -/
theorem one_lt_basicReprodRatio_iff {α γ δ σ : ℝ} (hασ : 0 < α * σ) :
    1 < basicReprodRatio α γ δ σ ↔ α * σ < γ * δ := by
  rw [basicReprodRatio_def, one_lt_div hασ]

/-- Subcritical/critical regime characterization `R ≤ 1 ↔ γ * δ ≤ α * σ` when `0 < α * σ`. -/
theorem basicReprodRatio_le_one_iff {α γ δ σ : ℝ} (hασ : 0 < α * σ) :
    basicReprodRatio α γ δ σ ≤ 1 ↔ γ * δ ≤ α * σ := by
  rw [basicReprodRatio_def, div_le_one hασ]

/-- Strict subcritical regime characterization `R < 1 ↔ γ * δ < α * σ` when `0 < α * σ`. -/
theorem basicReprodRatio_lt_one_iff {α γ δ σ : ℝ} (hασ : 0 < α * σ) :
    basicReprodRatio α γ δ σ < 1 ↔ γ * δ < α * σ := by
  rw [basicReprodRatio_def, div_lt_one hασ]

/-- Expressing the effective Lotka–Volterra parameter `a = γ * δ / σ - α` in terms of `R` as
`a = α * (R - 1)` when `α ≠ 0`. -/
theorem dampedPPA_eq_mul_basicReprodRatio_sub_one {α : ℝ} (hα : α ≠ 0) (γ δ σ : ℝ) :
    dampedPPA α γ δ σ = α * (basicReprodRatio α γ δ σ - 1) := by
  rw [dampedPPA_def, basicReprodRatio_def, mul_sub, mul_one, mul_div_assoc',
    mul_div_mul_left _ _ hα]

/-- Coexistence infected-cell level `a / β = (γ / β) * (δ / σ) * (1 - 1 / R)` when
`γ, δ, σ ≠ 0`. -/
theorem coexEquilibrium_snd_eq_basicReprodRatio {α β γ δ σ : ℝ}
    (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hσ : σ ≠ 0) :
    (coexEquilibrium α β γ δ σ).2 =
      (γ / β) * (δ / σ) * (1 - 1 / basicReprodRatio α γ δ σ) := by
  rw [coexEquilibrium_snd, dampedPPA_def, basicReprodRatio_def]
  by_cases hα : α = 0
  · simp [hα]; ring
  · by_cases hβ : β = 0
    · simp [hβ]
    · field_simp [hα, hβ, hγ, hδ, hσ]

/-- **Virus extinction at or below threshold** (`R ≤ 1`): when `α, β, γ, δ, σ > 0` and
`basicReprodRatio α γ δ σ ≤ 1`, every global forward trajectory starting in `openFirstQuadrant`
converges to `extinctEquilibrium α δ = (δ / α, 0)` and the virus-producing population `y(t)`
tends to `0`. -/
theorem virus_extinction_of_basicReprodRatio_le_one {α β γ δ σ : ℝ}
    {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : basicReprodRatio α γ δ σ ≤ 1) (hp₀ : p₀ ∈ openFirstQuadrant)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    Tendsto p atTop (𝓝 (extinctEquilibrium α δ)) ∧
      Tendsto (fun t ↦ (p t).2) atTop (𝓝 0) := by
  have hsub : γ * δ ≤ α * σ := (basicReprodRatio_le_one_iff (mul_pos hα hσ)).mp hR
  have hlim : Tendsto p atTop (𝓝 (extinctEquilibrium α δ)) :=
    dampedPP_extinction_tendsto hα hβ hγ hδ hsub hp₀ hp
  have h2 := continuous_snd.continuousAt.tendsto.comp hlim
  rw [extinctEquilibrium_snd] at h2
  exact ⟨hlim, h2⟩

/-- Specialization of `virus_extinction_of_basicReprodRatio_le_one` to `dampedPPSol`. -/
theorem dampedPPSol_virus_extinction_of_basicReprodRatio_le_one {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : basicReprodRatio α γ δ σ ≤ 1) (hp₀ : p₀ ∈ openFirstQuadrant) :
    Tendsto (dampedPPSol α β γ δ σ p₀) atTop (𝓝 (extinctEquilibrium α δ)) ∧
      Tendsto (fun t ↦ (dampedPPSol α β γ δ σ p₀ t).2) atTop (𝓝 0) :=
  virus_extinction_of_basicReprodRatio_le_one hα hβ hγ hδ hσ hR hp₀
    (dampedPPSol_isGlobalForwardODESol hα.le hβ hγ hδ hσ
      (openFirstQuadrant_subset_closedFirstQuadrant hp₀))

/-- **Virus persistence above threshold** (`1 < R`): when `α, β, γ, δ, σ > 0` and
`1 < basicReprodRatio α γ δ σ`, the virus-producing population `y(t)` along any global forward
trajectory starting in `openFirstQuadrant` converges to `(γ / β) * (δ / σ) * (1 - 1 / R)`. -/
theorem virus_persistence_of_one_lt_basicReprodRatio {α β γ δ σ : ℝ}
    {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : 1 < basicReprodRatio α γ δ σ) (hp₀ : p₀ ∈ openFirstQuadrant)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    Tendsto (fun t ↦ (p t).2) atTop
      (𝓝 ((γ / β) * (δ / σ) * (1 - 1 / basicReprodRatio α γ δ σ))) := by
  have hgt : α * σ < γ * δ := (one_lt_basicReprodRatio_iff (mul_pos hα hσ)).mp hR
  have hlim : Tendsto p atTop (𝓝 (coexEquilibrium α β γ δ σ)) :=
    dampedPP_globalAttraction hα hβ hγ hδ hσ hgt hp₀ hp
  rw [← coexEquilibrium_snd_eq_basicReprodRatio (α := α) (β := β) hγ.ne' hδ.ne' hσ.ne']
  exact continuous_snd.continuousAt.tendsto.comp hlim

/-- Full-state convergence to `coexEquilibrium α β γ δ σ` when `1 < basicReprodRatio α γ δ σ`. -/
theorem virus_coexistence_of_one_lt_basicReprodRatio {α β γ δ σ : ℝ}
    {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : 1 < basicReprodRatio α γ δ σ) (hp₀ : p₀ ∈ openFirstQuadrant)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    Tendsto p atTop (𝓝 (coexEquilibrium α β γ δ σ)) :=
  dampedPP_globalAttraction hα hβ hγ hδ hσ
    ((one_lt_basicReprodRatio_iff (mul_pos hα hσ)).mp hR) hp₀ hp

/-- Specialization of `virus_persistence_of_one_lt_basicReprodRatio` to `dampedPPSol`. -/
theorem dampedPPSol_virus_persistence_of_one_lt_basicReprodRatio {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : 1 < basicReprodRatio α γ δ σ) (hp₀ : p₀ ∈ openFirstQuadrant) :
    Tendsto (fun t ↦ (dampedPPSol α β γ δ σ p₀ t).2) atTop
      (𝓝 ((γ / β) * (δ / σ) * (1 - 1 / basicReprodRatio α γ δ σ))) :=
  virus_persistence_of_one_lt_basicReprodRatio hα hβ hγ hδ hσ hR hp₀
    (dampedPPSol_isGlobalForwardODESol hα.le hβ hγ hδ hσ
      (openFirstQuadrant_subset_closedFirstQuadrant hp₀))

/-- For positive infection rate `γ > 0` and immune-killing rate `q > 0` (`β = γ + q`), the
ratio `γ / (γ + q)` is strictly less than `1`. -/
theorem gamma_div_gamma_add_lt_one {γ q : ℝ} (hγ : 0 < γ) (hq : 0 < q) :
    γ / (γ + q) < 1 := by
  rw [div_lt_one (by linarith)]
  linarith

/-- As the infection rate `γ → ∞` with fixed immune-killing rate `q : ℝ`, `γ / (γ + q) → 1`. -/
theorem tendsto_div_add_const_atTop (q : ℝ) :
    Tendsto (fun γ : ℝ ↦ γ / (γ + q)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun γ : ℝ ↦ 1 - q / (γ + q)) atTop (𝓝 1) := by
    have hq : Tendsto (fun γ : ℝ ↦ q / (γ + q)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub hq
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (-q)] with γ hγ
  have hne : γ + q ≠ 0 := by linarith
  field_simp [hne]
  ring

end ReproductiveRatio

/-! ### 2. Trapping Oval, Tangency, and Peak Upper Bound -/

section TrappingOval

/-- Level value `C_* = V(δ / α, a / β)` defining the Lotka–Volterra trapping oval whose right
extremum is tangent to the line `x = δ / α`. -/
noncomputable def trappingLevel (α β γ δ σ : ℝ) : ℝ :=
  lvLyapunov β γ σ (dampedPPA α γ δ σ) (δ / α, dampedPPA α γ δ σ / β)

/-- Defining equality for `trappingLevel`. -/
theorem trappingLevel_def (α β γ δ σ : ℝ) :
    trappingLevel α β γ δ σ =
      lvLyapunov β γ σ (dampedPPA α γ δ σ) (δ / α, dampedPPA α γ δ σ / β) := rfl

/-- **Tangency at the right tip `(δ / α, a / β)`**: when `α, β, γ, δ, σ > 0` and
`1 < basicReprodRatio α γ δ σ`, the Fréchet derivative of `lvLyapunov β γ σ (dampedPPA α γ δ σ)`
at `(δ / α, a / β)` vanishes in the vertical direction `(0, 1)` (making the level curve tangent
to `x = δ / α`) and has horizontal component `γ * (1 - 1 / R) > 0`. -/
theorem trappingLevel_tangency_fderiv {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : 1 < basicReprodRatio α γ δ σ) :
    fderiv ℝ (lvLyapunov β γ σ (dampedPPA α γ δ σ))
        (δ / α, dampedPPA α γ δ σ / β) (0, 1) = 0 ∧
      fderiv ℝ (lvLyapunov β γ σ (dampedPPA α γ δ σ))
        (δ / α, dampedPPA α γ δ σ / β) (1, 0) = γ * (1 - 1 / basicReprodRatio α γ δ σ) ∧
      0 < γ * (1 - 1 / basicReprodRatio α γ δ σ) := by
  have hgt : α * σ < γ * δ := (one_lt_basicReprodRatio_iff (mul_pos hα hσ)).mp hR
  have ha : 0 < dampedPPA α γ δ σ := (dampedPPA_pos_iff hσ).mpr hgt
  have hx : 0 < δ / α := div_pos hδ hα
  have hy : 0 < dampedPPA α γ δ σ / β := div_pos ha hβ
  rw [fderiv_lvLyapunov β γ σ (dampedPPA α γ δ σ) hx hy]
  refine ⟨?_, ?_, ?_⟩
  · simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_zero, mul_one, zero_add]
    field_simp [hβ.ne', ha.ne']
    ring
  · simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_one, mul_zero, add_zero]
    rw [basicReprodRatio_def]
    field_simp [hα.ne', hγ.ne', hδ.ne', hσ.ne']
  · have hinv : 1 / basicReprodRatio α γ δ σ < 1 :=
      div_lt_one (zero_lt_one.trans hR) |>.mpr hR
    exact mul_pos hγ (sub_pos.mpr hinv)

/-- Unique existence of the upper vertical crossing `y > a / β` solving
`lvLyapunov β γ σ a (σ / γ, y) = trappingLevel α β γ δ σ` when `α, β, γ, δ, σ > 0` and
`α * σ < γ * δ`. -/
theorem existsUnique_peakUpperBound {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) :
    ∃! y : ℝ, dampedPPA α γ δ σ / β < y ∧
      lvLyapunov β γ σ (dampedPPA α γ δ σ) (σ / γ, y) = trappingLevel α β γ δ σ := by
  set a : ℝ := dampedPPA α γ δ σ
  have ha : 0 < a := (dampedPPA_pos_iff hσ).mpr hR
  set C : ℝ := trappingLevel α β γ δ σ
  set f : ℝ → ℝ := fun y ↦ lvLyapunov β γ σ a (σ / γ, y)
  have hf_eq : ∀ y : ℝ, f y = (γ * (σ / γ) - σ * Real.log (σ / γ)) + (β * y - a * Real.log y) :=
    fun y ↦ by dsimp [f]; ring
  set y₁ : ℝ := a / β
  have hy₁_pos : 0 < y₁ := div_pos ha hβ
  have hne_x : δ / α ≠ σ / γ := by
    intro heq
    have : γ * δ = α * σ := by
      have h1 := congrArg (· * (α * γ)) heq
      field_simp [hα.ne', hγ.ne'] at h1
      linarith
    linarith
  have hmin_x : γ * (σ / γ) - σ * Real.log (σ / γ) < γ * (δ / α) - σ * Real.log (δ / α) := by
    have hlt := linearSubLogMin_lt_of_ne hγ hσ (div_pos hδ hα) hne_x
    calc γ * (σ / γ) - σ * Real.log (σ / γ)
        = σ * (1 - Real.log (σ / γ)) := by field_simp [hγ.ne']
      _ < γ * (δ / α) - σ * Real.log (δ / α) := hlt
  have hf_y₁ : f y₁ < C := by
    have hC : C = (γ * (δ / α) - σ * Real.log (δ / α)) + (β * y₁ - a * Real.log y₁) := by
      dsimp [C, y₁]; rw [trappingLevel_def, lvLyapunov_apply]; ring
    rw [hf_eq y₁, hC]
    linarith
  set M : ℝ := C - (γ * (σ / γ) - σ * Real.log (σ / γ)) + 1
  obtain ⟨ymin, ymax, hymin, _, hbox⟩ := exists_compactBox_of_linearSubLog_le hβ ha M
  set y₂ : ℝ := max (y₁ + 1) (ymax + 1)
  have hy₁_lt_y₂ : y₁ < y₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hy₂_pos : 0 < y₂ := hy₁_pos.trans hy₁_lt_y₂
  have hy₂_gt_ymax : ymax < y₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hM_lt : M < β * y₂ - a * Real.log y₂ := by
    by_contra hle
    push Not at hle
    exact absurd (hbox y₂ hy₂_pos hle).2 (not_le_of_gt hy₂_gt_ymax)
  have hf_y₂ : C < f y₂ := by
    rw [hf_eq y₂]
    dsimp [M] at hM_lt
    linarith
  have hf_cont : ContinuousOn f (Icc y₁ y₂) := by
    have hsub : Icc y₁ y₂ ⊆ {y : ℝ | y ≠ 0} := fun y hy ↦ (lt_of_lt_of_le hy₁_pos hy.1).ne'
    have hfun : EqOn f (fun y ↦ (γ * (σ / γ) - σ * Real.log (σ / γ)) +
        (β * y - a * Real.log y)) (Icc y₁ y₂) := fun y _ ↦ hf_eq y
    refine ContinuousOn.congr ?_ hfun
    exact continuousOn_const.add ((continuousOn_const.mul continuousOn_id).sub
      (continuousOn_const.mul (Real.continuousOn_log.mono hsub)))
  obtain ⟨y, hy_mem, hy_eq⟩ :=
    intermediate_value_Icc hy₁_lt_y₂.le hf_cont ⟨hf_y₁.le, hf_y₂.le⟩
  have hy_gt : y₁ < y := lt_of_le_of_ne hy_mem.1 fun heq ↦ by
    rw [← heq] at hy_eq
    linarith
  refine ⟨y, ⟨hy_gt, hy_eq⟩, fun u ⟨hu_gt, hu_eq⟩ ↦ ?_⟩
  have heq_y : β * u - a * Real.log u = β * y - a * Real.log y := by
    have h1 : C = (γ * (σ / γ) - σ * Real.log (σ / γ)) + (β * u - a * Real.log u) := by
      have hfu := hf_eq u
      dsimp [f] at hfu hu_eq
      linarith
    have h2 : C = (γ * (σ / γ) - σ * Real.log (σ / γ)) + (β * y - a * Real.log y) := by
      have hfy := hf_eq y
      dsimp [f] at hfy hy_eq
      linarith
    linarith
  exact (linearSubLog_strictMonoOn hβ ha).injOn hu_gt.le hy_gt.le heq_y

/-- Canonical upper vertical crossing `overlineY = peakUpperBound α β γ δ σ` of the trapping
oval at `x = σ / γ`, defined as the unique `y > a / β` satisfying
`lvLyapunov β γ σ a (σ / γ, y) = trappingLevel α β γ δ σ` when `α, β, γ, δ, σ > 0` and
`α * σ < γ * δ` (and `0` otherwise). -/
noncomputable def peakUpperBound (α β γ δ σ : ℝ) : ℝ := by
  classical
  exact if h : 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧ 0 < σ ∧ α * σ < γ * δ then
    (existsUnique_peakUpperBound h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).choose
  else 0

/-- Defining equality for `peakUpperBound`. -/
theorem peakUpperBound_def (α β γ δ σ : ℝ) :
    peakUpperBound α β γ δ σ = by
      classical
      exact if h : 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧ 0 < σ ∧ α * σ < γ * δ then
        (existsUnique_peakUpperBound h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
          h.2.2.2.2.2).choose
      else 0 := rfl

/-- Specification of `peakUpperBound α β γ δ σ`: when `α, β, γ, δ, σ > 0` and `α * σ < γ * δ`,
it satisfies `a / β < peakUpperBound α β γ δ σ` and
`lvLyapunov β γ σ a (σ / γ, peakUpperBound α β γ δ σ) = trappingLevel α β γ δ σ`. -/
theorem peakUpperBound_spec {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) :
    dampedPPA α γ δ σ / β < peakUpperBound α β γ δ σ ∧
      lvLyapunov β γ σ (dampedPPA α γ δ σ) (σ / γ, peakUpperBound α β γ δ σ) =
        trappingLevel α β γ δ σ := by
  classical
  rw [peakUpperBound_def]
  split_ifs with h'
  · exact (existsUnique_peakUpperBound h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1
      h'.2.2.2.2.2).choose_spec.1
  · exact False.elim (h' ⟨hα, hβ, hγ, hδ, hσ, hR⟩)

/-- Strict inequality `a / β < peakUpperBound α β γ δ σ` when `α, β, γ, δ, σ > 0` and
`α * σ < γ * δ`. -/
theorem a_div_beta_lt_peakUpperBound {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) :
    dampedPPA α γ δ σ / β < peakUpperBound α β γ δ σ :=
  (peakUpperBound_spec hα hβ hγ hδ hσ hR).1

/-- Level-set equation `lvLyapunov β γ σ a (σ / γ, peakUpperBound α β γ δ σ) = trappingLevel`. -/
theorem lvLyapunov_peakUpperBound {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) :
    lvLyapunov β γ σ (dampedPPA α γ δ σ) (σ / γ, peakUpperBound α β γ δ σ) =
      trappingLevel α β γ δ σ :=
  (peakUpperBound_spec hα hβ hγ hδ hσ hR).2

/-- Positivity `0 < peakUpperBound α β γ δ σ` when `α, β, γ, δ, σ > 0` and `α * σ < γ * δ`. -/
theorem peakUpperBound_pos {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) :
    0 < peakUpperBound α β γ δ σ :=
  lt_trans (div_pos ((dampedPPA_pos_iff hσ).mpr hR) hβ)
    (a_div_beta_lt_peakUpperBound hα hβ hγ hδ hσ hR)

/-- Uniqueness characterization for `peakUpperBound α β γ δ σ`. -/
theorem peakUpperBound_eq_iff {α β γ δ σ y : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) :
    y = peakUpperBound α β γ δ σ ↔
      dampedPPA α γ δ σ / β < y ∧
      lvLyapunov β γ σ (dampedPPA α γ δ σ) (σ / γ, y) = trappingLevel α β γ δ σ := by
  constructor
  · rintro rfl
    exact peakUpperBound_spec hα hβ hγ hδ hσ hR
  · intro hy
    classical
    rw [peakUpperBound_def]
    split_ifs with h'
    · exact (existsUnique_peakUpperBound h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1
        h'.2.2.2.2.2).choose_spec.2 y hy
    · exact False.elim (h' ⟨hα, hβ, hγ, hδ, hσ, hR⟩)

/-- Exact equivalence between the trapping-oval vertical-cross equation
`lvLyapunov β γ σ a (σ / γ, y) = trappingLevel α β γ δ σ` and the explicit transcendental
equation in terms of `R = basicReprodRatio α γ δ σ`. -/
theorem lvLyapunov_eq_trappingLevel_iff {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ) (y : ℝ) :
    lvLyapunov β γ σ (dampedPPA α γ δ σ) (σ / γ, y) = trappingLevel α β γ δ σ ↔
      y - (α / β) * (basicReprodRatio α γ δ σ - 1) * Real.log y =
        (σ / β) * (basicReprodRatio α γ δ σ - 1 - Real.log (basicReprodRatio α γ δ σ)) +
          (α / β) * (basicReprodRatio α γ δ σ - 1) *
            (1 - Real.log ((α / β) * (basicReprodRatio α γ δ σ - 1))) := by
  have hlog_sg : Real.log (σ / γ) = Real.log σ - Real.log γ := Real.log_div hσ.ne' hγ.ne'
  have hlog_da : Real.log (δ / α) = Real.log δ - Real.log α := Real.log_div hδ.ne' hα.ne'
  have hlog_R : Real.log (basicReprodRatio α γ δ σ) =
      (Real.log γ + Real.log δ) - (Real.log α + Real.log σ) := by
    rw [basicReprodRatio_def, Real.log_div (mul_pos hγ hδ).ne' (mul_pos hα hσ).ne',
      Real.log_mul hγ.ne' hδ.ne', Real.log_mul hα.ne' hσ.ne']
  have ha_eq : dampedPPA α γ δ σ / β =
      (α / β) * (basicReprodRatio α γ δ σ - 1) := by
    rw [dampedPPA_eq_mul_basicReprodRatio_sub_one hα.ne']
    ring
  rw [trappingLevel_def, lvLyapunov_apply, lvLyapunov_apply, hlog_sg, hlog_da, hlog_R,
    ha_eq, dampedPPA_eq_mul_basicReprodRatio_sub_one hα.ne', basicReprodRatio_def]
  constructor <;> intro h
  · have h' := congrArg (· / β) h
    field_simp [hα.ne', hβ.ne', hγ.ne', hδ.ne', hσ.ne'] at h' ⊢
    linarith
  · have h' := congrArg (· * β) h
    field_simp [hα.ne', hβ.ne', hγ.ne', hδ.ne', hσ.ne'] at h' ⊢
    linarith

/-- Transcendental equation satisfied by `y = peakUpperBound α β γ δ σ` in terms of
`R = basicReprodRatio α γ δ σ`. -/
theorem peakUpperBound_transcendental_eq {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) :
    peakUpperBound α β γ δ σ -
        (α / β) * (basicReprodRatio α γ δ σ - 1) * Real.log (peakUpperBound α β γ δ σ) =
      (σ / β) * (basicReprodRatio α γ δ σ - 1 - Real.log (basicReprodRatio α γ δ σ)) +
        (α / β) * (basicReprodRatio α γ δ σ - 1) *
          (1 - Real.log ((α / β) * (basicReprodRatio α γ δ σ - 1))) :=
  (lvLyapunov_eq_trappingLevel_iff hα hβ hγ hδ hσ _).mp
    (lvLyapunov_peakUpperBound hα hβ hγ hδ hσ hR)

/-- **Horizontal oval containment**: every point `p ∈ openFirstQuadrant` inside the trapping
oval `lvLyapunov β γ σ a p ≤ trappingLevel α β γ δ σ` satisfies `p.1 ≤ δ / α`. -/
theorem le_delta_div_alpha_of_lvLyapunov_le_trappingLevel {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) {p : ℝ × ℝ} (hp : p ∈ openFirstQuadrant)
    (hV : lvLyapunov β γ σ (dampedPPA α γ δ σ) p ≤ trappingLevel α β γ δ σ) :
    p.1 ≤ δ / α := by
  set a : ℝ := dampedPPA α γ δ σ
  have ha : 0 < a := (dampedPPA_pos_iff hσ).mpr hR
  have hpy := linearSubLogMin_le hβ ha hp.2
  have hmin_y : a * (1 - Real.log (a / β)) = β * (a / β) - a * Real.log (a / β) := by
    field_simp [hβ.ne']
  rw [trappingLevel_def, lvLyapunov_apply, lvLyapunov_apply] at hV
  have hx_le : γ * p.1 - σ * Real.log p.1 ≤ γ * (δ / α) - σ * Real.log (δ / α) := by
    linarith [hpy, hmin_y]
  have hsg_lt : σ / γ < δ / α := by
    rw [div_lt_div_iff₀ hγ hα]
    linarith
  by_contra hgt
  push Not at hgt
  have hstrict := (linearSubLog_strictMonoOn hγ hσ) (le_of_lt hsg_lt)
    (le_of_lt (hsg_lt.trans hgt)) hgt
  linarith

/-- **Vertical oval containment**: every point `p ∈ openFirstQuadrant` inside the trapping oval
`lvLyapunov β γ σ a p ≤ trappingLevel α β γ δ σ` satisfies `p.2 ≤ peakUpperBound α β γ δ σ`. -/
theorem le_peakUpperBound_of_lvLyapunov_le_trappingLevel {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) {p : ℝ × ℝ} (hp : p ∈ openFirstQuadrant)
    (hV : lvLyapunov β γ σ (dampedPPA α γ δ σ) p ≤ trappingLevel α β γ δ σ) :
    p.2 ≤ peakUpperBound α β γ δ σ := by
  set a : ℝ := dampedPPA α γ δ σ
  set ybar : ℝ := peakUpperBound α β γ δ σ
  have ha : 0 < a := (dampedPPA_pos_iff hσ).mpr hR
  have hybar_gt : a / β < ybar := a_div_beta_lt_peakUpperBound hα hβ hγ hδ hσ hR
  have hV_ybar := lvLyapunov_peakUpperBound hα hβ hγ hδ hσ hR
  have hpx := linearSubLogMin_le hγ hσ hp.1
  have hmin_x : σ * (1 - Real.log (σ / γ)) = γ * (σ / γ) - σ * Real.log (σ / γ) := by
    field_simp [hγ.ne']
  rw [← hV_ybar, lvLyapunov_apply, lvLyapunov_apply] at hV
  have hy_le : β * p.2 - a * Real.log p.2 ≤ β * ybar - a * Real.log ybar := by
    linarith [hpx, hmin_x]
  by_cases hle : p.2 ≤ a / β
  · exact hle.trans hybar_gt.le
  · push Not at hle
    exact ((linearSubLog_strictMonoOn hβ ha).le_iff_le hle.le hybar_gt.le).mp hy_le

end TrappingOval

/-! ### 3. Trapping Region, Positive Invariance, and Outbreak Peak Bound -/

section VirusTrappingRegion

/-- Trapping region in `openFirstQuadrant ∩ halfStrip α δ` bounded by the upper-left rectangle
`x ≤ σ / γ ∧ y ≤ peakUpperBound α β γ δ σ`, the lower strip `y ≤ a / β`, and the trapping oval
`lvLyapunov β γ σ a p ≤ trappingLevel α β γ δ σ`. -/
def virusTrappingRegion (α β γ δ σ : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ openFirstQuadrant ∩ halfStrip α δ |
    (p.1 ≤ σ / γ ∧ p.2 ≤ peakUpperBound α β γ δ σ) ∨
      p.2 ≤ dampedPPA α γ δ σ / β ∨
      lvLyapunov β γ σ (dampedPPA α γ δ σ) p ≤ trappingLevel α β γ δ σ}

/-- Defining equality for `virusTrappingRegion`. -/
theorem virusTrappingRegion_def (α β γ δ σ : ℝ) :
    virusTrappingRegion α β γ δ σ =
      {p ∈ openFirstQuadrant ∩ halfStrip α δ |
        (p.1 ≤ σ / γ ∧ p.2 ≤ peakUpperBound α β γ δ σ) ∨
          p.2 ≤ dampedPPA α γ δ σ / β ∨
          lvLyapunov β γ σ (dampedPPA α γ δ σ) p ≤ trappingLevel α β γ δ σ} := rfl

/-- Membership characterization for `virusTrappingRegion`. -/
@[simp, grind =]
theorem mem_virusTrappingRegion_iff {α β γ δ σ : ℝ} {p : ℝ × ℝ} :
    p ∈ virusTrappingRegion α β γ δ σ ↔
      p ∈ openFirstQuadrant ∩ halfStrip α δ ∧
        ((p.1 ≤ σ / γ ∧ p.2 ≤ peakUpperBound α β γ δ σ) ∨
          p.2 ≤ dampedPPA α γ δ σ / β ∨
          lvLyapunov β γ σ (dampedPPA α γ δ σ) p ≤ trappingLevel α β γ δ σ) := Iff.rfl

/-- Every point of `virusTrappingRegion α β γ δ σ` has `y ≤ peakUpperBound α β γ δ σ`. -/
theorem snd_le_peakUpperBound_of_mem_virusTrappingRegion {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) {p : ℝ × ℝ} (hp : p ∈ virusTrappingRegion α β γ δ σ) :
    p.2 ≤ peakUpperBound α β γ δ σ := by
  rcases hp.2 with h1 | h2 | h3
  · exact h1.2
  · exact h2.trans (a_div_beta_lt_peakUpperBound hα hβ hγ hδ hσ hR).le
  · exact le_peakUpperBound_of_lvLyapunov_le_trappingLevel hα hβ hγ hδ hσ hR hp.1.1 h3

/-- Any initial state with `0 < x₀ ≤ δ / α` and `0 < y₀ ≤ a / β` lies in
`virusTrappingRegion α β γ δ σ`. -/
theorem mem_virusTrappingRegion_of_le_equilibrium {α β γ δ σ x₀ y₀ : ℝ}
    (hx₀_pos : 0 < x₀) (hx₀_le : x₀ ≤ δ / α)
    (hy₀_pos : 0 < y₀) (hy₀_le : y₀ ≤ dampedPPA α γ δ σ / β) :
    (x₀, y₀) ∈ virusTrappingRegion α β γ δ σ :=
  ⟨⟨⟨hx₀_pos, hy₀_pos⟩, hx₀_pos.le, hx₀_le, hy₀_pos.le⟩, Or.inr (Or.inl hy₀_le)⟩

private lemma trappingLevel_of_pos_gap {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ (p 0) p)
    (hp₀ : p 0 ∈ virusTrappingRegion α β γ δ σ)
    {T : ℝ} (hT : 0 ≤ T)
    (hY : ∀ s ∈ Icc 0 T, (p s).2 ≤ peakUpperBound α β γ δ σ)
    (hxT : σ / γ < (p T).1) (hyT : dampedPPA α γ δ σ / β < (p T).2) :
    lvLyapunov β γ σ (dampedPPA α γ δ σ) (p T) ≤ trappingLevel α β γ δ σ := by
  set a : ℝ := dampedPPA α γ δ σ
  have ha : 0 < a := (dampedPPA_pos_iff hσ).mpr hR
  have hV_anti : AntitoneOn (lvLyapunov β γ σ a ∘ p) (Ici 0) :=
    lvLyapunov_antitoneOn_dampedPP hα.le hβ hγ hδ hσ hp₀.1.1 hp
  by_cases hbr3 : lvLyapunov β γ σ a (p 0) ≤ trappingLevel α β γ δ σ
  · exact (hV_anti le_rfl hT hT).trans hbr3
  · have hg0 : min ((p 0).1 - σ / γ) ((p 0).2 - a / β) ≤ 0 := by
      rcases hp₀.2 with hbr1 | hbr2 | h3
      · exact min_le_of_left_le (sub_nonpos.mpr hbr1.1)
      · exact min_le_of_right_le (sub_nonpos.mpr hbr2)
      · exact False.elim (hbr3 h3)
    have hgT : 0 < min ((p T).1 - σ / γ) ((p T).2 - a / β) :=
      lt_min (sub_pos.mpr hxT) (sub_pos.mpr hyT)
    have hg_cont : ContinuousOn (fun s ↦ min ((p s).1 - σ / γ) ((p s).2 - a / β)) (Icc 0 T) :=
      (continuous_fst.min continuous_snd).comp_continuousOn
        (((continuous_fst.comp_continuousOn (hp.continuousOn.mono Icc_subset_Ici_self)).sub
          continuousOn_const).prodMk
          ((continuous_snd.comp_continuousOn (hp.continuousOn.mono Icc_subset_Ici_self)).sub
            continuousOn_const))
    obtain ⟨s₀, hs₀, hgs₀⟩ := intermediate_value_Icc hT hg_cont ⟨hg0, hgT.le⟩
    have hV_s₀ : lvLyapunov β γ σ a (p s₀) ≤ trappingLevel α β γ δ σ := by
      rcases min_cases ((p s₀).1 - σ / γ) ((p s₀).2 - a / β) with ⟨heq, hle⟩ | ⟨heq, hle⟩
      · have hxs₀ : (p s₀).1 = σ / γ := by linarith
        have hys₀_lo : a / β ≤ (p s₀).2 := by linarith
        have hys₀_hi : (p s₀).2 ≤ peakUpperBound α β γ δ σ := hY s₀ hs₀
        have hmono : β * (p s₀).2 - a * Real.log (p s₀).2 ≤
            β * peakUpperBound α β γ δ σ - a * Real.log (peakUpperBound α β γ δ σ) :=
          (linearSubLog_strictMonoOn hβ ha).monotoneOn hys₀_lo
            (a_div_beta_lt_peakUpperBound hα hβ hγ hδ hσ hR).le hys₀_hi
        rw [← lvLyapunov_peakUpperBound hα hβ hγ hδ hσ hR, lvLyapunov_apply, lvLyapunov_apply,
          hxs₀]
        linarith
      · have hys₀ : (p s₀).2 = a / β := by linarith
        have hxs₀_lo : σ / γ ≤ (p s₀).1 := by linarith
        have hstrip := mem_halfStrip_of_hasDerivWithinAt_Ici hα hβ.le hδ.le hp₀.1.2 hp.2.2 s₀ hs₀.1
        have hxs₀_hi : (p s₀).1 ≤ δ / α := (mem_halfStrip_iff.mp hstrip).2.1
        have hsg_le : σ / γ ≤ δ / α := (div_le_div_iff₀ hγ hα).mpr (by linarith)
        have hmono : γ * (p s₀).1 - σ * Real.log (p s₀).1 ≤
            γ * (δ / α) - σ * Real.log (δ / α) :=
          (linearSubLog_strictMonoOn hγ hσ).monotoneOn hxs₀_lo hsg_le hxs₀_hi
        rw [trappingLevel_def, lvLyapunov_apply, lvLyapunov_apply, hys₀]
        linarith
    exact (hV_anti hs₀.1 hT hs₀.2).trans hV_s₀

private lemma snd_le_peakUpperBound_along {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ (p 0) p)
    (hp₀ : p 0 ∈ virusTrappingRegion α β γ δ σ) :
    ∀ t ≥ 0, (p t).2 ≤ peakUpperBound α β γ δ σ := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨T, hT, hYT⟩ := hnot
  set ybar : ℝ := peakUpperBound α β γ δ σ
  have hp0_le : (p 0).2 ≤ ybar :=
    snd_le_peakUpperBound_of_mem_virusTrappingRegion hα hβ hγ hδ hσ hR hp₀
  have hT_pos : 0 < T := lt_of_le_of_ne hT fun h0 ↦ by rw [← h0] at hYT; linarith
  set S : Set ℝ := {t ∈ Icc 0 T | ybar < (p t).2}
  have hS_ne : S.Nonempty := ⟨T, ⟨hT, le_rfl⟩, hYT⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  set t₁ : ℝ := sInf S
  have ht₁_ge : 0 ≤ t₁ := le_csInf hS_ne fun _ ht ↦ ht.1.1
  have ht₁_le : t₁ ≤ T := csInf_le hS_bdd ⟨⟨hT, le_rfl⟩, hYT⟩
  have hbelow_Ico : ∀ s ∈ Ico 0 t₁, (p s).2 ≤ ybar := fun s hs ↦ by
    by_contra hs_gt
    push Not at hs_gt
    exact not_le_of_gt hs.2 (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_le⟩, hs_gt⟩)
  have ht₁_le_ybar : (p t₁).2 ≤ ybar := by
    rcases ht₁_ge.eq_or_lt with h0 | ht₁_pos
    · exact h0 ▸ hp0_le
    · have hcont : ContinuousWithinAt (fun s ↦ (p s).2) (Ico 0 t₁) t₁ :=
        (continuous_snd.continuousAt.comp_continuousWithinAt
          (hp.continuousOn t₁ ht₁_ge)).mono (fun _ hs ↦ hs.1)
      have hne : (𝓝[Ico 0 t₁] t₁).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ht₁_pos]
        infer_instance
      exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall hbelow_Ico)
  have hex_seq : ∀ n : ℕ, ∃ u : ℝ, t₁ < u ∧ u ≤ T ∧ ybar < (p u).2 ∧
      u < t₁ + 1 / (n + 1 : ℝ) := fun n ↦ by
    obtain ⟨u, huS, hu_lt⟩ := exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right t₁ (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
    have hu_ge : t₁ ≤ u := csInf_le hS_bdd huS
    have hu_ne : u ≠ t₁ := fun heq ↦ by rw [heq] at huS; linarith [huS.2]
    exact ⟨u, lt_of_le_of_ne hu_ge hu_ne.symm, huS.1.2, huS.2, hu_lt⟩
  let s : ℕ → ℝ := fun n ↦ (hex_seq n).choose
  have hs_gt : ∀ n, t₁ < s n := fun n ↦ (hex_seq n).choose_spec.1
  have hs_y : ∀ n, ybar < (p (s n)).2 := fun n ↦ (hex_seq n).choose_spec.2.2.1
  have hs_ub : ∀ n, s n < t₁ + 1 / (n + 1 : ℝ) := fun n ↦ (hex_seq n).choose_spec.2.2.2
  have hs_lim : Tendsto s atTop (𝓝 t₁) := by
    have hadd : Tendsto (fun n : ℕ ↦ t₁ + 1 / ((n : ℝ) + 1)) atTop (𝓝 t₁) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := t₁)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
      (fun n ↦ (hs_gt n).le) (fun n ↦ (hs_ub n).le)
  have ht₁_ge_ybar : ybar ≤ (p t₁).2 := by
    have hcont : Tendsto (fun n ↦ (p (s n)).2) atTop (𝓝 (p t₁).2) :=
      (continuous_snd.continuousAt.comp_continuousWithinAt
        (hp.continuousOn t₁ ht₁_ge)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
          (Eventually.of_forall fun n ↦ ht₁_ge.trans (hs_gt n).le))
    exact ge_of_tendsto hcont (Eventually.of_forall fun n ↦ (hs_y n).le)
  have ht₁_eq : (p t₁).2 = ybar := le_antisymm ht₁_le_ybar ht₁_ge_ybar
  have hd_snd : HasDerivWithinAt (fun t ↦ (p t).2)
      (γ * (p t₁).1 * (p t₁).2 - σ * (p t₁).2) (Ici 0) t₁ := by
    have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t₁
      (hp.hasDerivWithinAt ht₁_ge)
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', dampedPPField_apply] using hd
  have hslope_lim : Tendsto (fun n ↦ slope (fun t ↦ (p t).2) t₁ (s n)) atTop
      (𝓝 (γ * (p t₁).1 * (p t₁).2 - σ * (p t₁).2)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd_snd).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
        (Eventually.of_forall fun n ↦ ⟨ht₁_ge.trans (hs_gt n).le, (hs_gt n).ne'⟩))
  have hslope_nn : ∀ n, 0 ≤ slope (fun t ↦ (p t).2) t₁ (s n) := fun n ↦ by
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (by linarith [ht₁_eq, hs_y n])) (sub_nonneg.mpr (hs_gt n).le)
  have hderiv_nn : 0 ≤ (γ * (p t₁).1 - σ) * (p t₁).2 := by
    have h0 := ge_of_tendsto hslope_lim (Eventually.of_forall hslope_nn)
    linarith
  have hp_open := mem_openFirstQuadrant_of_hasDerivWithinAt_Ici hα.le hβ.le hδ hp₀.1.1 hp.2.2
  have hx_ge : σ / γ ≤ (p t₁).1 := by
    have hy_pos : 0 < (p t₁).2 := (hp_open t₁ ht₁_ge).2
    have hnonneg : 0 ≤ γ * (p t₁).1 - σ := nonneg_of_mul_nonneg_left hderiv_nn hy_pos
    exact (div_le_iff₀' hγ).mpr (by linarith)
  have hV_anti : AntitoneOn (lvLyapunov β γ σ (dampedPPA α γ δ σ) ∘ p) (Ici 0) :=
    lvLyapunov_antitoneOn_dampedPP hα.le hβ hγ hδ hσ hp₀.1.1 hp
  have hV_t₁ : lvLyapunov β γ σ (dampedPPA α γ δ σ) (p t₁) ≤ trappingLevel α β γ δ σ := by
    rcases hx_ge.eq_or_lt with hxeq | hxlt
    · have hp_eq : p t₁ = (σ / γ, ybar) := Prod.ext hxeq.symm ht₁_eq
      rw [hp_eq, lvLyapunov_peakUpperBound hα hβ hγ hδ hσ hR]
    · have hY_Icc : ∀ u ∈ Icc 0 t₁, (p u).2 ≤ ybar := fun u hu ↦ by
        rcases hu.2.eq_or_lt with rfl | hlt
        · exact ht₁_eq.le
        · exact hbelow_Ico u ⟨hu.1, hlt⟩
      have ha_lt : dampedPPA α γ δ σ / β < (p t₁).2 := by
        rw [ht₁_eq]
        exact a_div_beta_lt_peakUpperBound hα hβ hγ hδ hσ hR
      exact trappingLevel_of_pos_gap hα hβ hγ hδ hσ hR hp hp₀ ht₁_ge hY_Icc hxlt ha_lt
  have hV_T : lvLyapunov β γ σ (dampedPPA α γ δ σ) (p T) ≤ trappingLevel α β γ δ σ :=
    (hV_anti ht₁_ge hT ht₁_le).trans hV_t₁
  have hT_le := le_peakUpperBound_of_lvLyapunov_le_trappingLevel hα hβ hγ hδ hσ hR
    (hp_open T hT) hV_T
  linarith

/-- **Positive invariance of `virusTrappingRegion`**: when `α, β, γ, δ, σ > 0` and
`α * σ < γ * δ`, any global forward ODE solution of `dampedPPField α β γ δ σ` starting in
`virusTrappingRegion α β γ δ σ` stays in `virusTrappingRegion α β γ δ σ` for all `t ≥ 0`. -/
theorem isPositivelyInvariant_virusTrappingRegion {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) :
    ODE.IsPositivelyInvariant (dampedPPField α β γ δ σ) (virusTrappingRegion α β γ δ σ) := by
  intro p hp hp₀ t ht
  have hY : ∀ s ≥ 0, (p s).2 ≤ peakUpperBound α β γ δ σ :=
    snd_le_peakUpperBound_along hα hβ hγ hδ hσ hR hp hp₀
  have hp_open := mem_openFirstQuadrant_of_hasDerivWithinAt_Ici hα.le hβ.le hδ hp₀.1.1 hp.2.2 t ht
  have hp_strip := mem_halfStrip_of_hasDerivWithinAt_Ici hα hβ.le hδ.le hp₀.1.2 hp.2.2 t ht
  refine ⟨⟨hp_open, hp_strip⟩, ?_⟩
  by_cases hx : (p t).1 ≤ σ / γ
  · exact Or.inl ⟨hx, hY t ht⟩
  · push Not at hx
    by_cases hy : (p t).2 ≤ dampedPPA α γ δ σ / β
    · exact Or.inr (Or.inl hy)
    · push Not at hy
      exact Or.inr (Or.inr (trappingLevel_of_pos_gap hα hβ hγ hδ hσ hR hp hp₀ ht
        (fun s hs ↦ hY s hs.1) hx hy))

/-- **Peak outbreak upper bound** along any global forward trajectory starting in
`virusTrappingRegion α β γ δ σ`: `∀ t ≥ 0, (p t).2 ≤ peakUpperBound α β γ δ σ`. -/
theorem virus_peak_bound_of_mem_virusTrappingRegion {α β γ δ σ : ℝ}
    {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) (hp₀ : p₀ ∈ virusTrappingRegion α β γ δ σ)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    ∀ t ≥ 0, (p t).2 ≤ peakUpperBound α β γ δ σ := fun t ht ↦ by
  have hp' : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ (p 0) p := by
    simpa only [hp.apply_zero] using hp
  have hp₀' : p 0 ∈ virusTrappingRegion α β γ δ σ := hp.apply_zero.symm ▸ hp₀
  exact snd_le_peakUpperBound_of_mem_virusTrappingRegion hα hβ hγ hδ hσ hR
    (isPositivelyInvariant_virusTrappingRegion hα hβ hγ hδ hσ hR p hp' hp₀' t ht)

/-- Specialization of `virus_peak_bound_of_mem_virusTrappingRegion` to `dampedPPSol`. -/
theorem dampedPPSol_virus_peak_bound_of_mem_virusTrappingRegion {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) (hp₀ : p₀ ∈ virusTrappingRegion α β γ δ σ) :
    ∀ t ≥ 0, (dampedPPSol α β γ δ σ p₀ t).2 ≤ peakUpperBound α β γ δ σ :=
  virus_peak_bound_of_mem_virusTrappingRegion hα hβ hγ hδ hσ hR hp₀
    (dampedPPSol_isGlobalForwardODESol hα.le hβ hγ hδ hσ
      (openFirstQuadrant_subset_closedFirstQuadrant hp₀.1.1))

/-- **Peak outbreak bound on viral introduction**: when virus-producing cells `0 < y₀ ≤ a / β`
are introduced into a susceptible cell population `0 < x₀ ≤ δ / α` (at or below the uninfected
equilibrium `δ / α`), the virus-producing cell count never exceeds `peakUpperBound α β γ δ σ`. -/
theorem virus_outbreak_peak_bound {α β γ δ σ x₀ y₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) (hx₀_pos : 0 < x₀) (hx₀_le : x₀ ≤ δ / α)
    (hy₀_pos : 0 < y₀) (hy₀_le : y₀ ≤ dampedPPA α γ δ σ / β) :
    ∀ t ≥ 0, (dampedPPSol α β γ δ σ (x₀, y₀) t).2 ≤ peakUpperBound α β γ δ σ :=
  dampedPPSol_virus_peak_bound_of_mem_virusTrappingRegion hα hβ hγ hδ hσ hR
    (mem_virusTrappingRegion_of_le_equilibrium hx₀_pos hx₀_le hy₀_pos hy₀_le)

end VirusTrappingRegion

/-! ### 4. Large Infection Rate Asymptotic Bound (`γ → ∞`) -/

section LargeGammaAsymptotics

/-- Unique existence of the limiting peak outbreak level `y > δ / σ` solving
`y - (δ / σ) * Real.log y = δ / α + (δ / σ) * (1 - Real.log (δ / σ))` when `α, δ, σ > 0`. -/
theorem existsUnique_peakLimit {α δ σ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hσ : 0 < σ) :
    ∃! y : ℝ, δ / σ < y ∧
      y - (δ / σ) * Real.log y = δ / α + (δ / σ) * (1 - Real.log (δ / σ)) := by
  set d : ℝ := δ / σ
  have hd : 0 < d := div_pos hδ hσ
  set C : ℝ := δ / α + d * (1 - Real.log d)
  set g : ℝ → ℝ := fun y ↦ y - d * Real.log y
  have hg_d : g d < C := by
    dsimp [g, C]
    have hda : 0 < δ / α := div_pos hδ hα
    linarith [show d - d * Real.log d = d * (1 - Real.log d) by ring]
  obtain ⟨_, ymax, _, _, hbox⟩ := exists_compactBox_of_linearSubLog_le one_pos hd (C + 1)
  set y₂ : ℝ := max (d + 1) (ymax + 1)
  have hd_lt_y₂ : d < y₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hy₂_pos : 0 < y₂ := hd.trans hd_lt_y₂
  have hy₂_gt_ymax : ymax < y₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hC_lt_y₂ : C < g y₂ := by
    by_contra hle
    push Not at hle
    have hle' : 1 * y₂ - d * Real.log y₂ ≤ C + 1 := by dsimp [g] at hle; linarith
    exact absurd (hbox y₂ hy₂_pos hle').2 (not_le_of_gt hy₂_gt_ymax)
  have hg_cont : ContinuousOn g (Icc d y₂) := by
    have hsub : Icc d y₂ ⊆ {y : ℝ | y ≠ 0} := fun y hy ↦ (lt_of_lt_of_le hd hy.1).ne'
    exact continuousOn_id.sub (continuousOn_const.mul (Real.continuousOn_log.mono hsub))
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hd_lt_y₂.le hg_cont ⟨hg_d.le, hC_lt_y₂.le⟩
  have hy_gt : d < y := lt_of_le_of_ne hy_mem.1 fun heq ↦ by
    rw [← heq] at hy_eq
    linarith
  refine ⟨y, ⟨hy_gt, hy_eq⟩, fun u ⟨hu_gt, hu_eq⟩ ↦ ?_⟩
  have heq_1 : 1 * u - d * Real.log u = 1 * y - d * Real.log y := by
    dsimp [g] at hu_eq hy_eq
    linarith
  exact (linearSubLog_strictMonoOn one_pos hd).injOn
    (by simpa using hu_gt.le) (by simpa using hy_gt.le) heq_1

/-- Limiting peak outbreak bound `peakLimit α δ σ` as `γ → ∞` with `γ / β γ → 1`, defined as
the unique `y > δ / σ` solving `y - (δ / σ) * Real.log y = δ / α + (δ / σ) * (1 - Real.log
(δ / σ))` when `α, δ, σ > 0` (and `0` otherwise). -/
noncomputable def peakLimit (α δ σ : ℝ) : ℝ := by
  classical
  exact if h : 0 < α ∧ 0 < δ ∧ 0 < σ then
    (existsUnique_peakLimit h.1 h.2.1 h.2.2).choose
  else 0

/-- Defining equality for `peakLimit`. -/
theorem peakLimit_def (α δ σ : ℝ) :
    peakLimit α δ σ = by
      classical
      exact if h : 0 < α ∧ 0 < δ ∧ 0 < σ then
        (existsUnique_peakLimit h.1 h.2.1 h.2.2).choose
      else 0 := rfl

/-- Specification of `peakLimit α δ σ` for `α, δ, σ > 0`. -/
theorem peakLimit_spec {α δ σ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hσ : 0 < σ) :
    δ / σ < peakLimit α δ σ ∧
      peakLimit α δ σ - (δ / σ) * Real.log (peakLimit α δ σ) =
        δ / α + (δ / σ) * (1 - Real.log (δ / σ)) := by
  classical
  rw [peakLimit_def]
  split_ifs with h'
  · exact (existsUnique_peakLimit h'.1 h'.2.1 h'.2.2).choose_spec.1
  · exact False.elim (h' ⟨hα, hδ, hσ⟩)

/-- Strict lower bound `δ / σ < peakLimit α δ σ` for `α, δ, σ > 0`. -/
theorem delta_div_sigma_lt_peakLimit {α δ σ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hσ : 0 < σ) :
    δ / σ < peakLimit α δ σ :=
  (peakLimit_spec hα hδ hσ).1

/-- Limiting transcendental equation satisfied by `peakLimit α δ σ`. -/
theorem peakLimit_eq {α δ σ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hσ : 0 < σ) :
    peakLimit α δ σ - (δ / σ) * Real.log (peakLimit α δ σ) =
      δ / α + (δ / σ) * (1 - Real.log (δ / σ)) :=
  (peakLimit_spec hα hδ hσ).2

/-- Uniqueness characterization for `peakLimit α δ σ`. -/
theorem peakLimit_eq_iff {α δ σ y : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hσ : 0 < σ) :
    y = peakLimit α δ σ ↔
      δ / σ < y ∧ y - (δ / σ) * Real.log y = δ / α + (δ / σ) * (1 - Real.log (δ / σ)) := by
  constructor
  · rintro rfl
    exact peakLimit_spec hα hδ hσ
  · intro hy
    classical
    rw [peakLimit_def]
    split_ifs with h'
    · exact (existsUnique_peakLimit h'.1 h'.2.1 h'.2.2).choose_spec.2 y hy
    · exact False.elim (h' ⟨hα, hδ, hσ⟩)

private lemma tendsto_log_mul_div_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (fun γ : ℝ ↦ Real.log (k * γ) / γ) atTop (𝓝 0) := by
  have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨max 0 b ^ 2, fun x hx ↦
      (le_max_right 0 b).trans (Real.le_sqrt_of_sq_le hx)⟩
  have h2sqrt : Tendsto (fun γ : ℝ ↦ 2 / Real.sqrt γ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  have hlog_div : Tendsto (fun γ : ℝ ↦ Real.log γ / γ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2sqrt ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with γ hγ
      exact div_nonneg (Real.log_nonneg hγ) (zero_le_one.trans hγ)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with γ hγ
      have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
      have hs_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
      have hlog_le : Real.log γ ≤ 2 * Real.sqrt γ := by
        have hsq : Real.log γ = 2 * Real.log (Real.sqrt γ) := by
          conv_lhs => rw [← Real.mul_self_sqrt hγ_pos.le]
          rw [Real.log_mul hs_pos.ne' hs_pos.ne', two_mul]
        have h1 := Real.log_le_sub_one_of_pos hs_pos
        linarith
      calc Real.log γ / γ ≤ (2 * Real.sqrt γ) / γ := div_le_div_of_nonneg_right hlog_le hγ_pos.le
        _ = 2 / Real.sqrt γ := by
          conv_lhs => arg 2; rw [← Real.mul_self_sqrt hγ_pos.le]
          field_simp [hs_pos.ne']
  have hk_div : Tendsto (fun γ : ℝ ↦ Real.log k / γ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsum : Tendsto (fun γ : ℝ ↦ Real.log k / γ + Real.log γ / γ) atTop (𝓝 0) := by
    simpa only [add_zero] using hk_div.add hlog_div
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  rw [Real.log_mul hk.ne' hγ.ne', add_div]

private lemma eventually_pos_of_div_tendsto_one {β : ℝ → ℝ}
    (hβ : Tendsto (fun γ ↦ γ / β γ) atTop (𝓝 1)) :
    ∀ᶠ γ in atTop, 0 < β γ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hβ (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with γ hγ hratio
  have hratio' : (1 : ℝ) / 2 < γ / β γ := hratio
  by_contra hle
  push Not at hle
  have : γ / β γ ≤ 0 := div_nonpos_of_nonneg_of_nonpos hγ.le hle
  linarith

/-- **Large-infection-rate asymptotic bound**: for `α, δ, σ > 0` and any `β : ℝ → ℝ` with
`γ / β γ → 1` as `γ → ∞`, `peakUpperBound α (β γ) γ δ σ → peakLimit α δ σ` as `γ → ∞`. -/
theorem tendsto_peakUpperBound_atTop {α δ σ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hσ : 0 < σ) (β : ℝ → ℝ)
    (hβ : Tendsto (fun γ ↦ γ / β γ) atTop (𝓝 1)) :
    Tendsto (fun γ ↦ peakUpperBound α (β γ) γ δ σ) atTop (𝓝 (peakLimit α δ σ)) := by
  set yinf : ℝ := peakLimit α δ σ
  set d : ℝ := δ / σ
  have hd : 0 < d := div_pos hδ hσ
  have hyinf_gt : d < yinf := delta_div_sigma_lt_peakLimit hα hδ hσ
  have hyinf_eq : yinf - d * Real.log yinf = δ / α + d * (1 - Real.log d) :=
    peakLimit_eq hα hδ hσ
  set c : ℝ → ℝ := fun γ ↦ (α / β γ) * (basicReprodRatio α γ δ σ - 1)
  have hβ_ev : ∀ᶠ γ in atTop, 0 < β γ := eventually_pos_of_div_tendsto_one hβ
  have hc_lim : Tendsto c atTop (𝓝 d) := by
    have h1 : Tendsto (fun γ : ℝ ↦ (γ / β γ) * d - (α / γ) * (γ / β γ)) atTop (𝓝 d) := by
      have ha_div : Tendsto (fun γ : ℝ ↦ α / γ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa only [one_mul, zero_mul, sub_zero] using (hβ.mul tendsto_const_nhds).sub (ha_div.mul hβ)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hβ_ev] with γ hγ hβ_pos
    dsimp [c, d]
    rw [basicReprodRatio_def]
    field_simp [hα.ne', hγ.ne', hσ.ne', hβ_pos.ne']
  set rhs : ℝ → ℝ := fun γ ↦
    (σ / β γ) * (basicReprodRatio α γ δ σ - 1 - Real.log (basicReprodRatio α γ δ σ)) +
      c γ * (1 - Real.log (c γ))
  have hrhs_lim : Tendsto rhs atTop (𝓝 (δ / α + d * (1 - Real.log d))) := by
    have hlog_R : Tendsto (fun γ : ℝ ↦ Real.log (basicReprodRatio α γ δ σ) / γ) atTop (𝓝 0) := by
      have hk : 0 < δ / (α * σ) := div_pos hδ (mul_pos hα hσ)
      refine (tendsto_log_mul_div_atTop hk).congr' (Eventually.of_forall fun γ ↦ ?_)
      dsimp only
      rw [basicReprodRatio_def]
      congr 2
      ring
    have hterm1 : Tendsto (fun γ : ℝ ↦ (σ / β γ) *
        (basicReprodRatio α γ δ σ - 1 - Real.log (basicReprodRatio α γ δ σ)))
        atTop (𝓝 (δ / α)) := by
      have h0 : Tendsto (fun γ : ℝ ↦ (γ / β γ) * (δ / α) - (σ / γ) * (γ / β γ) -
          (γ / β γ) * (σ * (Real.log (basicReprodRatio α γ δ σ) / γ))) atTop (𝓝 (δ / α)) := by
        have hσ_div : Tendsto (fun γ : ℝ ↦ σ / γ) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hp1 : Tendsto (fun γ : ℝ ↦ (γ / β γ) * (δ / α)) atTop (𝓝 (δ / α)) := by
          simpa only [one_mul] using hβ.mul tendsto_const_nhds
        have hp2 : Tendsto (fun γ : ℝ ↦ (σ / γ) * (γ / β γ)) atTop (𝓝 0) := by
          simpa only [zero_mul] using hσ_div.mul hβ
        have hp3 : Tendsto (fun γ : ℝ ↦
            (γ / β γ) * (σ * (Real.log (basicReprodRatio α γ δ σ) / γ))) atTop (𝓝 0) := by
          simpa only [mul_zero, one_mul] using hβ.mul (tendsto_const_nhds.mul hlog_R)
        simpa only [sub_zero] using (hp1.sub hp2).sub hp3
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hβ_ev] with γ hγ hβ_pos
      rw [basicReprodRatio_def]
      field_simp [hα.ne', hγ.ne', hσ.ne', hβ_pos.ne']
    have hlog_c : Tendsto (fun γ : ℝ ↦ Real.log (c γ)) atTop (𝓝 (Real.log d)) :=
      (Real.continuousAt_log hd.ne').tendsto.comp hc_lim
    have hterm2 : Tendsto (fun γ : ℝ ↦ c γ * (1 - Real.log (c γ))) atTop
        (𝓝 (d * (1 - Real.log d))) :=
      hc_lim.mul (tendsto_const_nhds.sub hlog_c)
    exact hterm1.add hterm2
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' : ℝ := min (ε / 2) ((yinf - d) / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos (sub_pos.mpr hyinf_gt))
  have hε'_lt_ε : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hε'_lt_gap : ε' < yinf - d :=
    (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hyinf_gt))
  set ylo : ℝ := yinf - ε'
  set yhi : ℝ := yinf + ε'
  have hd_lt_ylo : d < ylo := by dsimp [ylo]; linarith
  have hylo_lt_yinf : ylo < yinf := by dsimp [ylo]; linarith
  have hyinf_lt_yhi : yinf < yhi := by dsimp [yhi]; linarith
  have hg_lo : 1 * ylo - d * Real.log ylo < 1 * yinf - d * Real.log yinf :=
    (linearSubLog_strictMonoOn one_pos hd) (by simpa using hd_lt_ylo.le)
      (by simpa using hyinf_gt.le) hylo_lt_yinf
  have hg_hi : 1 * yinf - d * Real.log yinf < 1 * yhi - d * Real.log yhi :=
    (linearSubLog_strictMonoOn one_pos hd) (by simpa using hyinf_gt.le)
      (by simpa using (hyinf_gt.trans hyinf_lt_yhi).le) hyinf_lt_yhi
  have hflo_lim : Tendsto (fun γ : ℝ ↦ ylo - c γ * Real.log ylo) atTop
      (𝓝 (ylo - d * Real.log ylo)) :=
    tendsto_const_nhds.sub (hc_lim.mul tendsto_const_nhds)
  have hfhi_lim : Tendsto (fun γ : ℝ ↦ yhi - c γ * Real.log yhi) atTop
      (𝓝 (yhi - d * Real.log yhi)) :=
    tendsto_const_nhds.sub (hc_lim.mul tendsto_const_nhds)
  have hev_lo : ∀ᶠ γ in atTop, ylo - c γ * Real.log ylo < rhs γ := by
    have hdiff : Tendsto (fun γ : ℝ ↦ rhs γ - (ylo - c γ * Real.log ylo)) atTop
        (𝓝 ((δ / α + d * (1 - Real.log d)) - (ylo - d * Real.log ylo))) :=
      hrhs_lim.sub hflo_lim
    have hpos : 0 < (δ / α + d * (1 - Real.log d)) - (ylo - d * Real.log ylo) := by
      rw [← hyinf_eq]; linarith
    filter_upwards [hdiff (Ioi_mem_nhds hpos)] with γ hγ
    have hγ' : 0 < rhs γ - (ylo - c γ * Real.log ylo) := hγ
    linarith
  have hev_hi : ∀ᶠ γ in atTop, rhs γ < yhi - c γ * Real.log yhi := by
    have hdiff : Tendsto (fun γ : ℝ ↦ (yhi - c γ * Real.log yhi) - rhs γ) atTop
        (𝓝 ((yhi - d * Real.log yhi) - (δ / α + d * (1 - Real.log d)))) :=
      hfhi_lim.sub hrhs_lim
    have hpos : 0 < (yhi - d * Real.log yhi) - (δ / α + d * (1 - Real.log d)) := by
      rw [← hyinf_eq]; linarith
    filter_upwards [hdiff (Ioi_mem_nhds hpos)] with γ hγ
    have hγ' : 0 < yhi - c γ * Real.log yhi - rhs γ := hγ
    linarith
  have hev_all : ∀ᶠ γ in atTop,
      0 < γ ∧ 0 < β γ ∧ α * σ < γ * δ ∧ 0 < c γ ∧ c γ < ylo ∧
      ylo - c γ * Real.log ylo < rhs γ ∧ rhs γ < yhi - c γ * Real.log yhi := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      eventually_gt_atTop (α * σ / δ), hβ_ev,
      hc_lim (Ioo_mem_nhds (by linarith : 0 < d) hd_lt_ylo),
      hev_lo, hev_hi] with γ hγ_pos hγ_sup hβ_pos hcmem hlo hhi
    have hR : α * σ < γ * δ := (div_lt_iff₀ hδ).mp hγ_sup
    exact ⟨hγ_pos, hβ_pos, hR, hcmem.1, hcmem.2, hlo, hhi⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
  refine ⟨N, fun γ hγN ↦ ?_⟩
  obtain ⟨hγ_pos, hβ_pos, hR, hc_pos, hc_lt_ylo, hlo, hhi⟩ := hN γ hγN
  set yγ : ℝ := peakUpperBound α (β γ) γ δ σ
  have hyγ_eq : yγ - c γ * Real.log yγ = rhs γ := by
    have htr := peakUpperBound_transcendental_eq hα hβ_pos hγ_pos hδ hσ hR
    dsimp [c, rhs, yγ]
    rw [show (α / β γ) * (basicReprodRatio α γ δ σ - 1) = c γ from rfl] at htr
    exact htr
  have hyγ_gt_c : c γ < yγ := by
    have h1 := a_div_beta_lt_peakUpperBound hα hβ_pos hγ_pos hδ hσ hR
    have h2 : dampedPPA α γ δ σ / β γ = c γ := by
      dsimp [c]; rw [dampedPPA_eq_mul_basicReprodRatio_sub_one hα.ne']; ring
    linarith
  have hmono := linearSubLog_strictMonoOn one_pos hc_pos
  have hlt_lo : ylo < yγ :=
    (hmono.lt_iff_lt (by simpa using hc_lt_ylo.le) (by simpa using hyγ_gt_c.le)).mp (by
      change 1 * ylo - c γ * Real.log ylo < 1 * yγ - c γ * Real.log yγ
      linarith)
  have hlt_hi : yγ < yhi :=
    (hmono.lt_iff_lt (by simpa using hyγ_gt_c.le)
      (by simpa using (hc_lt_ylo.trans (hylo_lt_yinf.trans hyinf_lt_yhi)).le)).mp (by
      change 1 * yγ - c γ * Real.log yγ < 1 * yhi - c γ * Real.log yhi
      linarith)
  rw [Real.dist_eq, abs_lt]
  change yinf - ε' < yγ at hlt_lo
  change yγ < yinf + ε' at hlt_hi
  exact ⟨by linarith, by linarith⟩

/-- Specialization of `tendsto_peakUpperBound_atTop` to `β(γ) = γ + q`. -/
theorem tendsto_peakUpperBound_add_atTop {α δ σ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hσ : 0 < σ) (q : ℝ) :
    Tendsto (fun γ : ℝ ↦ peakUpperBound α (γ + q) γ δ σ) atTop (𝓝 (peakLimit α δ σ)) :=
  tendsto_peakUpperBound_atTop hα hδ hσ (fun γ ↦ γ + q) (tendsto_div_add_const_atTop q)

end LargeGammaAsymptotics

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- **Virus outbreak peak witness** (`α = 1, β = 2, γ = 2, δ = 2, σ = 1`, `R = 4`,
`p₀ = (2, 1 / 4)`): positive invariance of `virusTrappingRegion`, strict separation
`3 / 2 < peakUpperBound 1 2 2 2 1`, transcendental equation, uniform outbreak peak bound
`(dampedPPSol 1 2 2 2 1 (2, 1 / 4) t).2 ≤ peakUpperBound 1 2 2 2 1` for all `t ≥ 0`, and
asymptotic stabilization of the infected cell population to `3 / 2`. -/
theorem witness_virus_outbreak_peak :
    basicReprodRatio (1 : ℝ) 2 2 1 = 4 ∧
    ((2 : ℝ), (1 / 4 : ℝ)) ∈ virusTrappingRegion (1 : ℝ) 2 2 2 1 ∧
    (3 : ℝ) / 2 < peakUpperBound (1 : ℝ) 2 2 2 1 ∧
    peakUpperBound (1 : ℝ) 2 2 2 1 - (3 : ℝ) / 2 * Real.log (peakUpperBound 1 2 2 2 1) =
      (1 : ℝ) / 2 * (3 - Real.log 4) + (3 : ℝ) / 2 * (1 - Real.log ((3 : ℝ) / 2)) ∧
    ODE.IsPositivelyInvariant (dampedPPField (1 : ℝ) 2 2 2 1)
      (virusTrappingRegion 1 2 2 2 1) ∧
    (∀ t ≥ 0, (dampedPPSol (1 : ℝ) 2 2 2 1 (2, 1 / 4) t).2 ≤ peakUpperBound 1 2 2 2 1) ∧
    Tendsto (fun t ↦ (dampedPPSol (1 : ℝ) 2 2 2 1 (2, 1 / 4) t).2) atTop (𝓝 ((3 : ℝ) / 2)) := by
  have hR_val : basicReprodRatio (1 : ℝ) 2 2 1 = 4 := by
    rw [basicReprodRatio_def]; norm_num
  have hR : (1 : ℝ) * 1 < 2 * 2 := by norm_num
  have ha : dampedPPA (1 : ℝ) 2 2 1 = 3 := by rw [dampedPPA_def]; norm_num
  have hmem : ((2 : ℝ), (1 / 4 : ℝ)) ∈ virusTrappingRegion (1 : ℝ) 2 2 2 1 :=
    mem_virusTrappingRegion_of_le_equilibrium (by norm_num) (by norm_num) (by norm_num)
      (by rw [ha]; norm_num)
  have hgt : (3 : ℝ) / 2 < peakUpperBound (1 : ℝ) 2 2 2 1 := by
    simpa [ha] using a_div_beta_lt_peakUpperBound (α := 1) (β := 2) (γ := 2) (δ := 2) (σ := 1)
      one_pos (by norm_num) (by norm_num) (by norm_num) one_pos hR
  have htrans : peakUpperBound (1 : ℝ) 2 2 2 1 -
      (3 : ℝ) / 2 * Real.log (peakUpperBound 1 2 2 2 1) =
      (1 : ℝ) / 2 * (3 - Real.log 4) + (3 : ℝ) / 2 * (1 - Real.log ((3 : ℝ) / 2)) := by
    have h0 := peakUpperBound_transcendental_eq (α := 1) (β := 2) (γ := 2) (δ := 2) (σ := 1)
      one_pos (by norm_num) (by norm_num) (by norm_num) one_pos hR
    rw [hR_val] at h0
    norm_num at h0 ⊢
    exact h0
  have hinv := isPositivelyInvariant_virusTrappingRegion (α := 1) (β := 2) (γ := 2) (δ := 2)
    (σ := 1) one_pos (by norm_num) (by norm_num) (by norm_num) one_pos hR
  have hpeak := virus_outbreak_peak_bound (α := 1) (β := 2) (γ := 2) (δ := 2) (σ := 1)
    one_pos (by norm_num) (by norm_num) (by norm_num) one_pos hR
    (x₀ := 2) (y₀ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by rw [ha]; norm_num)
  have hlim : Tendsto (fun t ↦ (dampedPPSol (1 : ℝ) 2 2 2 1 (2, 1 / 4) t).2) atTop
      (𝓝 ((3 : ℝ) / 2)) := by
    have h1 := dampedPPSol_virus_persistence_of_one_lt_basicReprodRatio
      (α := 1) (β := 2) (γ := 2) (δ := 2) (σ := 1) (p₀ := (2, 1 / 4))
      one_pos (by norm_num) (by norm_num) (by norm_num) one_pos
      (by rw [hR_val]; norm_num) (mem_openFirstQuadrant_iff.mpr ⟨by norm_num, by norm_num⟩)
    rw [hR_val] at h1
    norm_num at h1
    exact h1
  exact ⟨hR_val, hmem, hgt, htrans, hinv, hpeak, hlim⟩

/-- **Large-infection-rate limit witness** (`α = 1, δ = 2, σ = 1, q = 1`, `β(γ) = γ + 1`):
sub-unit ratio `γ / (γ + 1) < 1` for `γ > 0`, `γ / (γ + 1) → 1`, strict lower bound
`2 < peakLimit 1 2 1`, limiting equation, and convergence
`peakUpperBound 1 (γ + 1) γ 2 1 → peakLimit 1 2 1` as `γ → ∞`. -/
theorem witness_virus_large_gamma_limit :
    (∀ γ : ℝ, 0 < γ → γ / (γ + 1) < 1) ∧
    Tendsto (fun γ : ℝ ↦ γ / (γ + 1)) atTop (𝓝 1) ∧
    (2 : ℝ) < peakLimit (1 : ℝ) 2 1 ∧
    peakLimit (1 : ℝ) 2 1 - 2 * Real.log (peakLimit (1 : ℝ) 2 1) =
      2 + 2 * (1 - Real.log 2) ∧
    Tendsto (fun γ : ℝ ↦ peakUpperBound (1 : ℝ) (γ + 1) γ 2 1) atTop
      (𝓝 (peakLimit (1 : ℝ) 2 1)) := by
  have h1 : ∀ γ : ℝ, 0 < γ → γ / (γ + 1) < 1 := fun γ hγ ↦
    gamma_div_gamma_add_lt_one hγ one_pos
  have h2 : Tendsto (fun γ : ℝ ↦ γ / (γ + 1)) atTop (𝓝 1) :=
    tendsto_div_add_const_atTop 1
  have h3 : (2 : ℝ) < peakLimit (1 : ℝ) 2 1 := by
    simpa using delta_div_sigma_lt_peakLimit (α := 1) (δ := 2) (σ := 1) one_pos (by norm_num)
      one_pos
  have h4 : peakLimit (1 : ℝ) 2 1 - 2 * Real.log (peakLimit (1 : ℝ) 2 1) =
      2 + 2 * (1 - Real.log 2) := by
    simpa using peakLimit_eq (α := 1) (δ := 2) (σ := 1) one_pos (by norm_num) one_pos
  have h5 : Tendsto (fun γ : ℝ ↦ peakUpperBound (1 : ℝ) (γ + 1) γ 2 1) atTop
      (𝓝 (peakLimit (1 : ℝ) 2 1)) :=
    tendsto_peakUpperBound_add_atTop (α := 1) (δ := 2) (σ := 1) one_pos (by norm_num) one_pos 1
  exact ⟨h1, h2, h3, h4, h5⟩

end Witnesses

end Papers.arxiv_2206_09561

end
