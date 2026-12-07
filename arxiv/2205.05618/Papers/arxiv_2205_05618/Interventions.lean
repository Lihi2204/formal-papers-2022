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

public import Papers.arxiv_2205_05618.ReproductionNumber

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Control Interventions and Comparative Effectiveness Analysis

Formalization of Chapter 5 of Vamsi et al., *A Mathematical Modeling Study of COVID-19 With
Reference to Immigration from Urban to Rural Population* (`arXiv:2205.05618`).

## Main declarations

- **Intervention controls & controlled ODE**: `InterventionControls`,
  `InterventionControls.IsAdmissible`, `InterventionControls.IsEfficacyBounded`,
  `InterventionControls.zero`, `InterventionControls.maxNine`, `InterventionControls.Dominates`,
  `InterventionControls.StrictDominates`, `controlledSEIRField`, `controlledSEIRField_zero`,
  `sum_controlledSEIRField`, `controlledSEIRField_inward`.
- **Controlled reproduction numbers & percentage reduction**: `controlledR0u`, `controlledR0r`,
  `controlledR0`, `effectiveR0Pooled`, `effectiveR0PaperPrinted`, `percentReductionR0`.
- **Monotonicity & Table 5.1 optimality**: `controlledR0u_antitone_of_dominates`,
  `controlledR0r_antitone_of_dominates`, `controlledR0_antitone_of_dominates`,
  `effectiveR0Pooled_antitone_of_dominates`, `effectiveR0Pooled_strict_antitone`,
  `table51Controls`, `table51_row17_dominates_all`, `maxNine_strictly_beats_table51_row17`.
- **Chapter 5 source discrepancies**: `erratum_chapter05_discrepancies`.

## Source correspondence & discrepancies

- `Chapters/chapter05.tex` (Chapter 5, lines 1–160).
- Source discrepancies: (1) `chapter05.tex:32` includes an extraneous `N (m + μ_c)` factor in
  the denominator of `ℛ_E`, so `effectiveR0PaperPrinted params 0 ≠ R0u params` whenever
  `totalPop (dfe params) * (m + μ_c) ≠ 1`; (2) Table 5.2 (`chapter05.tex:114–136`) assigns
  duplicate `CE = 4` to Rows 4 and 6, omits `CE = 5`, and prints percentages inconsistent with
  `table51Controls` (e.g. Row 2 gives `> 60%` rather than `4.00%`, Row 5 gives `> 85%` rather than
  `15.35%` and strictly outperforms Rows 10–12 despite printed ranks `CE = 8` vs `CE = 10, 11, 12`,
  and Row 4 strictly outperforms Row 7 despite `CE = 4` vs `CE = 6`); (3) Recommendations 1–2
  (`chapter05.tex:155–157`) are refuted across all `params.IsPos` since `maxNine` (`0.9` in all 6
  controls) strictly outperforms Row 17 (`0.9, 0.9, 0.9, 0.6, 0.9, 0.6`).
-/

public section

namespace Papers.arxiv_2205_05618

open Filter Set

/-! ## 1. Control Interventions and Controlled SEIR Vector Field -/

section Controls

/-- Six-component intervention control profile `(ε₁₁, ε₁₂, ε₂₁, ε₂₂, ε₃₁, ε₃₂)` for
urban/rural vaccination (`ε₁₁, ε₁₂`), antiviral drugs (`ε₂₁, ε₂₂`), and immunotherapy
(`ε₃₁, ε₃₂`). -/
@[ext] structure InterventionControls where
  /-- Urban vaccination efficacy `ε₁₁ ∈ [0, 1)`. -/ ε₁₁ : ℝ
  /-- Rural vaccination efficacy `ε₁₂ ∈ [0, 1)`. -/ ε₁₂ : ℝ
  /-- Urban antiviral efficacy `ε₂₁ ≥ 0`. -/ ε₂₁ : ℝ
  /-- Rural antiviral efficacy `ε₂₂ ≥ 0`. -/ ε₂₂ : ℝ
  /-- Urban immunotherapy efficacy `ε₃₁ ≥ 0`. -/ ε₃₁ : ℝ
  /-- Rural immunotherapy efficacy `ε₃₂ ≥ 0`. -/ ε₃₂ : ℝ

namespace InterventionControls

/-- Zero-intervention baseline `ε = (0, 0, 0, 0, 0, 0)`. -/
def zero : InterventionControls := ⟨0, 0, 0, 0, 0, 0⟩

/-- Defining equality for `InterventionControls.zero`. -/
theorem zero_def : zero = ⟨0, 0, 0, 0, 0, 0⟩ := by rfl

/-- Uniform high-efficacy profile `(0.9, 0.9, 0.9, 0.9, 0.9, 0.9)`. -/
noncomputable def maxNine : InterventionControls :=
  ⟨9 / 10, 9 / 10, 9 / 10, 9 / 10, 9 / 10, 9 / 10⟩

/-- Defining equality for `InterventionControls.maxNine`. -/
theorem maxNine_def : maxNine = ⟨9 / 10, 9 / 10, 9 / 10, 9 / 10, 9 / 10, 9 / 10⟩ := by rfl

/-- Admissibility of control parameters: `0 ≤ ε₁ᵢ < 1` and `0 ≤ ε₂ᵢ, ε₃ᵢ`. -/
def IsAdmissible (u : InterventionControls) : Prop :=
  0 ≤ u.ε₁₁ ∧ u.ε₁₁ < 1 ∧ 0 ≤ u.ε₁₂ ∧ u.ε₁₂ < 1 ∧
    0 ≤ u.ε₂₁ ∧ 0 ≤ u.ε₂₂ ∧ 0 ≤ u.ε₃₁ ∧ 0 ≤ u.ε₃₂

theorem isAdmissible_def (u : InterventionControls) :
    u.IsAdmissible = (0 ≤ u.ε₁₁ ∧ u.ε₁₁ < 1 ∧ 0 ≤ u.ε₁₂ ∧ u.ε₁₂ < 1 ∧
      0 ≤ u.ε₂₁ ∧ 0 ≤ u.ε₂₂ ∧ 0 ≤ u.ε₃₁ ∧ 0 ≤ u.ε₃₂) := by rfl

@[grind =] theorem isAdmissible_iff {u : InterventionControls} :
    u.IsAdmissible ↔ 0 ≤ u.ε₁₁ ∧ u.ε₁₁ < 1 ∧ 0 ≤ u.ε₁₂ ∧ u.ε₁₂ < 1 ∧
      0 ≤ u.ε₂₁ ∧ 0 ≤ u.ε₂₂ ∧ 0 ≤ u.ε₃₁ ∧ 0 ≤ u.ε₃₂ := by exact Iff.rfl

/-- Efficacy-bounded controls: admissible with `ε₂ᵢ, ε₃ᵢ ≤ 1`. -/
def IsEfficacyBounded (u : InterventionControls) : Prop :=
  u.IsAdmissible ∧ u.ε₂₁ ≤ 1 ∧ u.ε₂₂ ≤ 1 ∧ u.ε₃₁ ≤ 1 ∧ u.ε₃₂ ≤ 1

theorem isEfficacyBounded_def (u : InterventionControls) :
    u.IsEfficacyBounded = (u.IsAdmissible ∧ u.ε₂₁ ≤ 1 ∧ u.ε₂₂ ≤ 1 ∧ u.ε₃₁ ≤ 1 ∧ u.ε₃₂ ≤ 1) := by
  rfl

@[grind =] theorem isEfficacyBounded_iff {u : InterventionControls} :
    u.IsEfficacyBounded ↔ u.IsAdmissible ∧ u.ε₂₁ ≤ 1 ∧ u.ε₂₂ ≤ 1 ∧ u.ε₃₁ ≤ 1 ∧ u.ε₃₂ ≤ 1 := by
  exact Iff.rfl

/-- Zero-intervention controls are efficacy-bounded. -/
theorem zero_isEfficacyBounded : zero.IsEfficacyBounded := by
  simp [isEfficacyBounded_iff, isAdmissible_iff, zero]

/-- Uniform `0.9` controls `maxNine` are efficacy-bounded. -/
theorem maxNine_isEfficacyBounded : maxNine.IsEfficacyBounded := by
  simp [isEfficacyBounded_iff, isAdmissible_iff, maxNine]; norm_num

/-- Componentwise dominance `u ≤ v` across all six intervention efficacies. -/
def Dominates (v u : InterventionControls) : Prop :=
  u.ε₁₁ ≤ v.ε₁₁ ∧ u.ε₁₂ ≤ v.ε₁₂ ∧ u.ε₂₁ ≤ v.ε₂₁ ∧
    u.ε₂₂ ≤ v.ε₂₂ ∧ u.ε₃₁ ≤ v.ε₃₁ ∧ u.ε₃₂ ≤ v.ε₃₂

theorem dominates_def (v u : InterventionControls) :
    v.Dominates u = (u.ε₁₁ ≤ v.ε₁₁ ∧ u.ε₁₂ ≤ v.ε₁₂ ∧ u.ε₂₁ ≤ v.ε₂₁ ∧
      u.ε₂₂ ≤ v.ε₂₂ ∧ u.ε₃₁ ≤ v.ε₃₁ ∧ u.ε₃₂ ≤ v.ε₃₂) := by rfl

@[grind =] theorem dominates_iff {v u : InterventionControls} :
    v.Dominates u ↔ u.ε₁₁ ≤ v.ε₁₁ ∧ u.ε₁₂ ≤ v.ε₁₂ ∧ u.ε₂₁ ≤ v.ε₂₁ ∧
      u.ε₂₂ ≤ v.ε₂₂ ∧ u.ε₃₁ ≤ v.ε₃₁ ∧ u.ε₃₂ ≤ v.ε₃₂ := by exact Iff.rfl

/-- Strict componentwise dominance: `v.Dominates u` with at least one strict component. -/
def StrictDominates (v u : InterventionControls) : Prop := v.Dominates u ∧ v ≠ u

theorem strictDominates_def (v u : InterventionControls) :
    v.StrictDominates u = (v.Dominates u ∧ v ≠ u) := by rfl

@[grind =] theorem strictDominates_iff {v u : InterventionControls} :
    v.StrictDominates u ↔ v.Dominates u ∧ v ≠ u := by exact Iff.rfl

end InterventionControls

/-- Controlled SEIR vector field incorporating urban/rural vaccination (`k (1 - ε₁ᵢ)`), antiviral
drugs, and immunotherapy (`γ (1 + ε₂ᵢ) (1 + ε₃ᵢ)`). -/
noncomputable def controlledSEIRField (params : Params) (u : InterventionControls)
    (x : EuclideanSpace ℝ Compartment) : EuclideanSpace ℝ Compartment :=
  let N := totalPop x
  let ku := params.k * (1 - u.ε₁₁)
  let kr := params.k * (1 - u.ε₁₂)
  let γu := params.γ * (1 + u.ε₂₁) * (1 + u.ε₃₁)
  let γr := params.γ * (1 + u.ε₂₂) * (1 + u.ε₃₂)
  mkState
    (params.b₁ - params.β * x .Su * x .Iu / N - params.μc * x .Su - params.m * x .Su)
    (params.β * x .Su * x .Iu / N - ku * x .Eu - params.μc * x .Eu - params.m * x .Eu)
    (ku * x .Eu - γu * x .Iu - params.μc * x .Iu)
    (γu * x .Iu - params.μc * x .Ru)
    (params.p * params.m * (x .Su + x .Eu) - params.d₁ * x .Qr)
    ((1 - params.p) * params.m * x .Su - params.β * x .Sr * x .Ir / N - params.μc * x .Sr)
    ((1 - params.p) * params.m * x .Eu + params.β * x .Sr * x .Ir / N - kr * x .Er -
      params.μc * x .Er)
    (kr * x .Er - γr * x .Ir - params.μc * x .Ir)
    (γr * x .Ir - params.μc * x .Rr)

/-- Defining equality for `controlledSEIRField`. -/
theorem controlledSEIRField_def (params : Params) (u : InterventionControls)
    (x : EuclideanSpace ℝ Compartment) :
    controlledSEIRField params u x =
      let N := totalPop x
      let ku := params.k * (1 - u.ε₁₁)
      let kr := params.k * (1 - u.ε₁₂)
      let γu := params.γ * (1 + u.ε₂₁) * (1 + u.ε₃₁)
      let γr := params.γ * (1 + u.ε₂₂) * (1 + u.ε₃₂)
      mkState
        (params.b₁ - params.β * x .Su * x .Iu / N - params.μc * x .Su - params.m * x .Su)
        (params.β * x .Su * x .Iu / N - ku * x .Eu - params.μc * x .Eu - params.m * x .Eu)
        (ku * x .Eu - γu * x .Iu - params.μc * x .Iu)
        (γu * x .Iu - params.μc * x .Ru)
        (params.p * params.m * (x .Su + x .Eu) - params.d₁ * x .Qr)
        ((1 - params.p) * params.m * x .Su - params.β * x .Sr * x .Ir / N - params.μc * x .Sr)
        ((1 - params.p) * params.m * x .Eu + params.β * x .Sr * x .Ir / N - kr * x .Er -
          params.μc * x .Er)
        (kr * x .Er - γr * x .Ir - params.μc * x .Ir)
        (γr * x .Ir - params.μc * x .Rr) := by rfl

/-- Under zero interventions `InterventionControls.zero`, `controlledSEIRField` reduces to
`seirField`. -/
theorem controlledSEIRField_zero (params : Params) (x : EuclideanSpace ℝ Compartment) :
    controlledSEIRField params InterventionControls.zero x = seirField params x := by
  ext c
  rw [seirField_def, seirFieldFixedN_def]
  cases c <;> simp [controlledSEIRField, InterventionControls.zero]

/-- Total population derivative along `controlledSEIRField`: internal transitions and disease
incidence cancel, leaving `b₁ - μc (N - Q_r) - d₁ Q_r`. -/
theorem sum_controlledSEIRField (params : Params) (u : InterventionControls)
    (x : EuclideanSpace ℝ Compartment) :
    (∑ c : Compartment, controlledSEIRField params u x c) =
      params.b₁ - params.μc * (totalPop x - x .Qr) - params.d₁ * x .Qr := by
  rw [sum_compartment, totalPop_def, sum_compartment]
  simp only [controlledSEIRField, mkState_Su, mkState_Eu, mkState_Iu, mkState_Ru, mkState_Qr,
    mkState_Sr, mkState_Er, mkState_Ir, mkState_Rr]
  ring

/-- Inward-pointing boundary condition for `controlledSEIRField` on `ODE.nonnegOrthant Compartment`
within `posPopRegion`. -/
theorem controlledSEIRField_inward {params : Params} (hp : params.IsBiological)
    {u : InterventionControls} (hu : u.IsAdmissible) {x : EuclideanSpace ℝ Compartment}
    (hx_nn : x ∈ ODE.nonnegOrthant Compartment) (hx_pos : x ∈ posPopRegion)
    {c : Compartment} (hc : x c = 0) : 0 ≤ controlledSEIRField params u x c := by
  have hN : 0 < totalPop x := mem_posPopRegion_iff.mp hx_pos
  have h1p := hp.one_sub_p_nonneg
  rcases hp with ⟨hb₁, hβ, hμ, hm, hp0, _, hk, hγ, _⟩
  rcases hu with ⟨h11, h11', h12, h12', h21, h22, h31, h32⟩
  have h1u : 0 < 1 - u.ε₁₁ := sub_pos.mpr h11'
  have h1r : 0 < 1 - u.ε₁₂ := sub_pos.mpr h12'
  have hsu := hx_nn .Su; have heu := hx_nn .Eu; have hiu := hx_nn .Iu
  have hsr := hx_nn .Sr; have her := hx_nn .Er; have hir := hx_nn .Ir
  cases c <;>
    simp only [controlledSEIRField, mkState_Su, mkState_Eu, mkState_Iu, mkState_Ru, mkState_Qr,
      mkState_Sr, mkState_Er, mkState_Ir, mkState_Rr, hc, mul_zero, zero_mul, zero_div, sub_zero,
      add_zero, zero_add] <;>
    positivity

end Controls

/-! ## 2. Controlled Reproduction Numbers, Monotonicity, and Table 5.1 -/

section EffectiveR0

/-- Controlled urban reproduction number under `u : InterventionControls`. -/
noncomputable def controlledR0u (params : Params) (u : InterventionControls) : ℝ :=
  params.β * dfePropUrban params * (params.k * (1 - u.ε₁₁)) /
    ((params.γ * (1 + u.ε₂₁) * (1 + u.ε₃₁) + params.μc) *
      (params.k * (1 - u.ε₁₁) + params.m + params.μc))

/-- Controlled rural reproduction number under `u : InterventionControls`. -/
noncomputable def controlledR0r (params : Params) (u : InterventionControls) : ℝ :=
  params.β * dfePropRural params * (params.k * (1 - u.ε₁₂)) /
    ((params.γ * (1 + u.ε₂₂) * (1 + u.ε₃₂) + params.μc) *
      (params.k * (1 - u.ε₁₂) + params.μc))

/-- Exact controlled reproduction number `max (controlledR0u params u) (controlledR0r params u)`.
-/
noncomputable def controlledR0 (params : Params) (u : InterventionControls) : ℝ :=
  max (controlledR0u params u) (controlledR0r params u)

/-- Dimensionally consistent pooled effective reproduction number from Chapter 5
(without the extraneous `N (m + μc)` denominator factor). -/
noncomputable def effectiveR0Pooled (params : Params) (u : InterventionControls) : ℝ :=
  params.β * dfePropUrban params * params.k * (1 - u.ε₁₁) * (1 - u.ε₁₂) /
    ((params.k * (1 - u.ε₁₁) * (1 - u.ε₁₂) + params.m + params.μc) *
      (params.γ * (1 + u.ε₂₁) * (1 + u.ε₂₂) * (1 + u.ε₃₁) * (1 + u.ε₃₂) + params.μc))

/-- Literal formula for `ℛ_E` printed at `chapter05.tex:32` (containing `N (m + μc)` in the
denominator). -/
noncomputable def effectiveR0PaperPrinted (params : Params) (u : InterventionControls) : ℝ :=
  params.β * dfePropUrban params * params.k * (1 - u.ε₁₁) * (1 - u.ε₁₂) /
    (totalPop (dfe params) * (params.m + params.μc) *
      (params.k * (1 - u.ε₁₁) * (1 - u.ε₁₂) + params.m + params.μc) *
      (params.γ * (1 + u.ε₂₁) * (1 + u.ε₂₂) * (1 + u.ε₃₁) * (1 + u.ε₃₂) + params.μc))

/-- Percentage reduction `((R₀ - R_E) / R₀) * 100` (`chapter05.tex:45`). -/
noncomputable def percentReductionR0 (baseR0 effR0 : ℝ) : ℝ :=
  (baseR0 - effR0) / baseR0 * 100

/-- Defining equality for `controlledR0u`. -/
theorem controlledR0u_def (params : Params) (u : InterventionControls) :
    controlledR0u params u =
      params.β * dfePropUrban params * (params.k * (1 - u.ε₁₁)) /
        ((params.γ * (1 + u.ε₂₁) * (1 + u.ε₃₁) + params.μc) *
          (params.k * (1 - u.ε₁₁) + params.m + params.μc)) := by rfl

/-- Defining equality for `controlledR0r`. -/
theorem controlledR0r_def (params : Params) (u : InterventionControls) :
    controlledR0r params u =
      params.β * dfePropRural params * (params.k * (1 - u.ε₁₂)) /
        ((params.γ * (1 + u.ε₂₂) * (1 + u.ε₃₂) + params.μc) *
          (params.k * (1 - u.ε₁₂) + params.μc)) := by rfl

/-- Defining equality for `controlledR0`. -/
theorem controlledR0_def (params : Params) (u : InterventionControls) :
    controlledR0 params u = max (controlledR0u params u) (controlledR0r params u) := by rfl

/-- Defining equality for `effectiveR0Pooled`. -/
theorem effectiveR0Pooled_def (params : Params) (u : InterventionControls) :
    effectiveR0Pooled params u =
      params.β * dfePropUrban params * params.k * (1 - u.ε₁₁) * (1 - u.ε₁₂) /
        ((params.k * (1 - u.ε₁₁) * (1 - u.ε₁₂) + params.m + params.μc) *
          (params.γ * (1 + u.ε₂₁) * (1 + u.ε₂₂) * (1 + u.ε₃₁) * (1 + u.ε₃₂) +
            params.μc)) := by rfl

/-- Defining equality for `effectiveR0PaperPrinted`. -/
theorem effectiveR0PaperPrinted_def (params : Params) (u : InterventionControls) :
    effectiveR0PaperPrinted params u =
      params.β * dfePropUrban params * params.k * (1 - u.ε₁₁) * (1 - u.ε₁₂) /
        (totalPop (dfe params) * (params.m + params.μc) *
          (params.k * (1 - u.ε₁₁) * (1 - u.ε₁₂) + params.m + params.μc) *
          (params.γ * (1 + u.ε₂₁) * (1 + u.ε₂₂) * (1 + u.ε₃₁) * (1 + u.ε₃₂) +
            params.μc)) := by rfl

/-- Defining equality for `percentReductionR0`. -/
theorem percentReductionR0_def (baseR0 effR0 : ℝ) :
    percentReductionR0 baseR0 effR0 = (baseR0 - effR0) / baseR0 * 100 := by rfl

@[simp, grind =] theorem controlledR0u_zero (params : Params) :
    controlledR0u params InterventionControls.zero = R0u params := by
  simp [controlledR0u, InterventionControls.zero, R0u_def]

@[simp, grind =] theorem controlledR0r_zero (params : Params) :
    controlledR0r params InterventionControls.zero = R0r params := by
  simp [controlledR0r, InterventionControls.zero, R0r_def]

@[simp, grind =] theorem controlledR0_zero (params : Params) :
    controlledR0 params InterventionControls.zero = R0 params := by
  simp [controlledR0, R0_def]

@[simp, grind =] theorem effectiveR0Pooled_zero (params : Params) :
    effectiveR0Pooled params InterventionControls.zero = R0u params := by
  simp only [effectiveR0Pooled, InterventionControls.zero, sub_zero, add_zero, mul_one, R0u_def]
  ring

@[simp, grind =] theorem percentReductionR0_self (baseR0 : ℝ) :
    percentReductionR0 baseR0 baseR0 = 0 := by
  simp [percentReductionR0]

private lemma frac_monotone_aux {c a₁ a₂ d₁ d₂ M₁ M₂ : ℝ} (hc : 0 ≤ c) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (ha_le : a₂ ≤ a₁) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd_le : d₁ ≤ d₂)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM_le : M₁ ≤ M₂) :
    c * a₂ / ((a₂ + d₂) * M₂) ≤ c * a₁ / ((a₁ + d₁) * M₁) := by
  rw [div_le_div_iff₀ (mul_pos (by linarith) hM₂) (mul_pos (by linarith) hM₁)]
  have had : a₂ * d₁ ≤ a₁ * d₂ := mul_le_mul ha_le hd_le hd₁.le ha₁
  have h1 : c * a₂ * (a₁ + d₁) ≤ c * a₁ * (a₂ + d₂) := by nlinarith
  have h2 : c * a₂ * (a₁ + d₁) * M₁ ≤ c * a₁ * (a₂ + d₂) * M₁ :=
    mul_le_mul_of_nonneg_right h1 hM₁.le
  have h3 : c * a₁ * (a₂ + d₂) * M₁ ≤ c * a₁ * (a₂ + d₂) * M₂ :=
    mul_le_mul_of_nonneg_left hM_le (by positivity)
  linarith

private lemma frac_strict_aux {c a₁ a₂ d M₁ M₂ : ℝ} (hc : 0 < c) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha_le : a₂ ≤ a₁) (hd : 0 < d) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM_le : M₁ ≤ M₂)
    (hne : a₂ < a₁ ∨ M₁ < M₂) :
    c * a₂ / ((a₂ + d) * M₂) < c * a₁ / ((a₁ + d) * M₁) := by
  rw [div_lt_div_iff₀ (mul_pos (by linarith) hM₂) (mul_pos (by linarith) hM₁)]
  rcases hne with ha_lt | hM_lt
  · have hmul : c * (a₂ * d) < c * (a₁ * d) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right ha_lt hd) hc
    have h1 : c * a₂ * (a₁ + d) < c * a₁ * (a₂ + d) := by linarith
    have h2 : c * a₂ * (a₁ + d) * M₁ < c * a₁ * (a₂ + d) * M₁ :=
      mul_lt_mul_of_pos_right h1 hM₁
    have h3 : c * a₁ * (a₂ + d) * M₁ ≤ c * a₁ * (a₂ + d) * M₂ :=
      mul_le_mul_of_nonneg_left hM_le (by positivity)
    linarith
  · have had : a₂ * d ≤ a₁ * d := mul_le_mul_of_nonneg_right ha_le hd.le
    have h1 : c * a₂ * (a₁ + d) ≤ c * a₁ * (a₂ + d) := by nlinarith
    have h2 : c * a₂ * (a₁ + d) * M₁ ≤ c * a₁ * (a₂ + d) * M₁ :=
      mul_le_mul_of_nonneg_right h1 hM₁.le
    have hpos : 0 < c * a₁ * (a₂ + d) := by positivity
    have h3 : c * a₁ * (a₂ + d) * M₁ < c * a₁ * (a₂ + d) * M₂ :=
      mul_lt_mul_of_pos_left hM_lt hpos
    linarith

/-- `controlledR0u` is antitone with respect to `InterventionControls.Dominates`. -/
theorem controlledR0u_antitone_of_dominates {params : Params} (hp : params.IsPos)
    {u v : InterventionControls} (hu : u.IsAdmissible) (hv : v.IsAdmissible)
    (hdom : v.Dominates u) : controlledR0u params v ≤ controlledR0u params u := by
  rcases hdom with ⟨h11, _, h21, _, h31, _⟩
  have hp1 := dfePropUrban_pos hp.isBiological hp.1
  rcases hp with ⟨_, hβ, hμ, hm, _, _, hk, hγ, _⟩
  rcases hu with ⟨hu11, hu11', _, _, hu21, _, hu31, _⟩
  rcases hv with ⟨hv11, hv11', _, _, hv21, _, hv31, _⟩
  dsimp only [controlledR0u]
  have h1 : (1 + u.ε₂₁) * (1 + u.ε₃₁) ≤ (1 + v.ε₂₁) * (1 + v.ε₃₁) := by nlinarith
  have hM : params.γ * (1 + u.ε₂₁) * (1 + u.ε₃₁) + params.μc ≤
      params.γ * (1 + v.ε₂₁) * (1 + v.ε₃₁) + params.μc := by nlinarith
  have hstep := frac_monotone_aux (mul_nonneg hβ.le hp1.le)
    (mul_nonneg hk.le (sub_nonneg.mpr hu11'.le)) (mul_nonneg hk.le (sub_nonneg.mpr hv11'.le))
    (mul_le_mul_of_nonneg_left (by linarith) hk.le) (by positivity : 0 < params.m + params.μc)
    (by positivity : 0 < params.m + params.μc) le_rfl (by positivity) (by positivity) hM
  calc params.β * dfePropUrban params * (params.k * (1 - v.ε₁₁)) /
        ((params.γ * (1 + v.ε₂₁) * (1 + v.ε₃₁) + params.μc) *
          (params.k * (1 - v.ε₁₁) + params.m + params.μc))
      = params.β * dfePropUrban params * (params.k * (1 - v.ε₁₁)) /
          ((params.k * (1 - v.ε₁₁) + (params.m + params.μc)) *
            (params.γ * (1 + v.ε₂₁) * (1 + v.ε₃₁) + params.μc)) := by ring
    _ ≤ params.β * dfePropUrban params * (params.k * (1 - u.ε₁₁)) /
          ((params.k * (1 - u.ε₁₁) + (params.m + params.μc)) *
            (params.γ * (1 + u.ε₂₁) * (1 + u.ε₃₁) + params.μc)) := hstep
    _ = params.β * dfePropUrban params * (params.k * (1 - u.ε₁₁)) /
          ((params.γ * (1 + u.ε₂₁) * (1 + u.ε₃₁) + params.μc) *
            (params.k * (1 - u.ε₁₁) + params.m + params.μc)) := by ring

/-- `controlledR0r` is antitone with respect to `InterventionControls.Dominates`. -/
theorem controlledR0r_antitone_of_dominates {params : Params} (hp : params.IsPos)
    {u v : InterventionControls} (hu : u.IsAdmissible) (hv : v.IsAdmissible)
    (hdom : v.Dominates u) : controlledR0r params v ≤ controlledR0r params u := by
  rcases hdom with ⟨_, h12, _, h22, _, h32⟩
  have hp2 := dfePropRural_nonneg hp.isBiological hp.1
  rcases hp with ⟨_, hβ, hμ, _, _, _, hk, hγ, _⟩
  rcases hu with ⟨_, _, hu12, hu12', _, hu22, _, hu32⟩
  rcases hv with ⟨_, _, hv12, hv12', _, hv22, _, hv32⟩
  dsimp only [controlledR0r]
  have h1 : (1 + u.ε₂₂) * (1 + u.ε₃₂) ≤ (1 + v.ε₂₂) * (1 + v.ε₃₂) := by nlinarith
  have hM : params.γ * (1 + u.ε₂₂) * (1 + u.ε₃₂) + params.μc ≤
      params.γ * (1 + v.ε₂₂) * (1 + v.ε₃₂) + params.μc := by nlinarith
  have hstep := frac_monotone_aux (mul_nonneg hβ.le hp2)
    (mul_nonneg hk.le (sub_nonneg.mpr hu12'.le)) (mul_nonneg hk.le (sub_nonneg.mpr hv12'.le))
    (mul_le_mul_of_nonneg_left (by linarith) hk.le) hμ hμ le_rfl
    (by positivity) (by positivity) hM
  calc params.β * dfePropRural params * (params.k * (1 - v.ε₁₂)) /
        ((params.γ * (1 + v.ε₂₂) * (1 + v.ε₃₂) + params.μc) *
          (params.k * (1 - v.ε₁₂) + params.μc))
      = params.β * dfePropRural params * (params.k * (1 - v.ε₁₂)) /
          ((params.k * (1 - v.ε₁₂) + params.μc) *
            (params.γ * (1 + v.ε₂₂) * (1 + v.ε₃₂) + params.μc)) := by ring
    _ ≤ params.β * dfePropRural params * (params.k * (1 - u.ε₁₂)) /
          ((params.k * (1 - u.ε₁₂) + params.μc) *
            (params.γ * (1 + u.ε₂₂) * (1 + u.ε₃₂) + params.μc)) := hstep
    _ = params.β * dfePropRural params * (params.k * (1 - u.ε₁₂)) /
          ((params.γ * (1 + u.ε₂₂) * (1 + u.ε₃₂) + params.μc) *
            (params.k * (1 - u.ε₁₂) + params.μc)) := by ring

/-- Exact `controlledR0` is antitone with respect to `InterventionControls.Dominates`. -/
theorem controlledR0_antitone_of_dominates {params : Params} (hp : params.IsPos)
    {u v : InterventionControls} (hu : u.IsAdmissible) (hv : v.IsAdmissible)
    (hdom : v.Dominates u) : controlledR0 params v ≤ controlledR0 params u :=
  max_le_max (controlledR0u_antitone_of_dominates hp hu hv hdom)
    (controlledR0r_antitone_of_dominates hp hu hv hdom)

/-- `effectiveR0Pooled` is antitone with respect to `InterventionControls.Dominates`. -/
theorem effectiveR0Pooled_antitone_of_dominates {params : Params} (hp : params.IsPos)
    {u v : InterventionControls} (hu : u.IsAdmissible) (hv : v.IsAdmissible)
    (hdom : v.Dominates u) : effectiveR0Pooled params v ≤ effectiveR0Pooled params u := by
  rcases hdom with ⟨h11, h12, h21, h22, h31, h32⟩
  have hp1 := dfePropUrban_pos hp.isBiological hp.1
  rcases hp with ⟨_, hβ, hμ, hm, _, _, hk, hγ, _⟩
  rcases hu with ⟨hu11, hu11', hu12, hu12', hu21, hu22, hu31, hu32⟩
  rcases hv with ⟨hv11, hv11', hv12, hv12', hv21, hv22, hv31, hv32⟩
  have ha_le : params.k * (1 - v.ε₁₁) * (1 - v.ε₁₂) ≤
      params.k * (1 - u.ε₁₁) * (1 - u.ε₁₂) := by
    have h1 : (1 - v.ε₁₁) * (1 - v.ε₁₂) ≤ (1 - u.ε₁₁) * (1 - u.ε₁₂) :=
      mul_le_mul (by linarith) (by linarith) (sub_pos.mpr hv12').le (sub_pos.mpr hu11').le
    nlinarith
  have hprod_le : (1 + u.ε₂₁) * (1 + u.ε₂₂) * (1 + u.ε₃₁) * (1 + u.ε₃₂) ≤
      (1 + v.ε₂₁) * (1 + v.ε₂₂) * (1 + v.ε₃₁) * (1 + v.ε₃₂) := by
    have p1 : (1 + u.ε₂₁) * (1 + u.ε₂₂) ≤ (1 + v.ε₂₁) * (1 + v.ε₂₂) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have p2 : (1 + u.ε₃₁) * (1 + u.ε₃₂) ≤ (1 + v.ε₃₁) * (1 + v.ε₃₂) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    simpa only [mul_assoc] using
      mul_le_mul p1 p2 (by positivity) (by positivity)
  have hM_le : params.γ * (1 + u.ε₂₁) * (1 + u.ε₂₂) * (1 + u.ε₃₁) * (1 + u.ε₃₂) + params.μc ≤
      params.γ * (1 + v.ε₂₁) * (1 + v.ε₂₂) * (1 + v.ε₃₁) * (1 + v.ε₃₂) + params.μc := by
    nlinarith
  have hstep := frac_monotone_aux (mul_nonneg hβ.le hp1.le)
    (mul_nonneg (mul_nonneg hk.le (sub_pos.mpr hu11').le) (sub_pos.mpr hu12').le)
    (mul_nonneg (mul_nonneg hk.le (sub_pos.mpr hv11').le) (sub_pos.mpr hv12').le)
    ha_le (by positivity : 0 < params.m + params.μc) (by positivity : 0 < params.m + params.μc)
    le_rfl (by positivity) (by positivity) hM_le
  simpa only [effectiveR0Pooled, mul_assoc, add_assoc] using hstep

private lemma prod4_eq_imp_eq {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄)
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (h4 : a₄ ≤ b₄)
    (heq : a₁ * a₂ * a₃ * a₄ = b₁ * b₂ * b₃ * b₄) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  have hb₁ : 0 < b₁ := ha₁.trans_le h1
  have hb₂ : 0 < b₂ := ha₂.trans_le h2
  have hb₃ : 0 < b₃ := ha₃.trans_le h3
  have hb₄ : 0 < b₄ := ha₄.trans_le h4
  have h1' : a₁ = b₁ := by
    by_contra hne
    have hlt : a₁ < b₁ := lt_of_le_of_ne h1 hne
    have h12 : a₁ * a₂ < b₁ * b₂ :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt ha₂) (mul_le_mul_of_nonneg_left h2 hb₁.le)
    have h34 : a₃ * a₄ ≤ b₃ * b₄ := mul_le_mul h3 h4 ha₄.le hb₃.le
    have hlt4 : a₁ * a₂ * (a₃ * a₄) < b₁ * b₂ * (b₃ * b₄) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right h12 (mul_pos ha₃ ha₄))
        (mul_le_mul_of_nonneg_left h34 (mul_pos hb₁ hb₂).le)
    linarith
  have h2' : a₂ = b₂ := by
    by_contra hne
    have hlt : a₂ < b₂ := lt_of_le_of_ne h2 hne
    have h12 : a₁ * a₂ < b₁ * b₂ := by rw [← h1']; exact mul_lt_mul_of_pos_left hlt ha₁
    have h34 : a₃ * a₄ ≤ b₃ * b₄ := mul_le_mul h3 h4 ha₄.le hb₃.le
    have hlt4 : a₁ * a₂ * (a₃ * a₄) < b₁ * b₂ * (b₃ * b₄) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right h12 (mul_pos ha₃ ha₄))
        (mul_le_mul_of_nonneg_left h34 (mul_pos hb₁ hb₂).le)
    linarith
  have h34_eq : a₃ * a₄ = b₃ * b₄ := by
    have : (a₁ * a₂) * (a₃ * a₄) = (a₁ * a₂) * (b₃ * b₄) := by
      calc (a₁ * a₂) * (a₃ * a₄) = a₁ * a₂ * a₃ * a₄ := by ring
        _ = b₁ * b₂ * b₃ * b₄ := heq
        _ = (a₁ * a₂) * (b₃ * b₄) := by rw [← h1', ← h2']; ring
    exact mul_left_cancel₀ (mul_pos ha₁ ha₂).ne' this
  have h3' : a₃ = b₃ := by
    by_contra hne
    have hlt : a₃ < b₃ := lt_of_le_of_ne h3 hne
    have hlt34 : a₃ * a₄ < b₃ * b₄ :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt ha₄) (mul_le_mul_of_nonneg_left h4 hb₃.le)
    linarith
  have h4' : a₄ = b₄ := by
    rw [← h3'] at h34_eq; exact mul_left_cancel₀ ha₃.ne' h34_eq
  exact ⟨h1', h2', h3', h4'⟩

/-- Strict monotonicity: whenever `v.StrictDominates u` (admissible controls, `v ≠ u`, `v ≥ u`
coordinatewise), `effectiveR0Pooled params v < effectiveR0Pooled params u` and
`percentReductionR0 (R0u params) (effectiveR0Pooled params u) < percentReductionR0 ... v`
for every `params.IsPos`. -/
theorem effectiveR0Pooled_strict_antitone {params : Params} (hp : params.IsPos)
    {u v : InterventionControls} (hu : u.IsAdmissible) (hv : v.IsAdmissible)
    (hdom : v.StrictDominates u) :
    effectiveR0Pooled params v < effectiveR0Pooled params u ∧
      percentReductionR0 (R0u params) (effectiveR0Pooled params u) <
        percentReductionR0 (R0u params) (effectiveR0Pooled params v) := by
  have hR0u : 0 < R0u params := R0u_pos hp
  rcases hdom with ⟨⟨h11, h12, h21, h22, h31, h32⟩, hne⟩
  have hp1 := dfePropUrban_pos hp.isBiological hp.1
  rcases hp with ⟨_, hβ, hμ, hm, _, _, hk, hγ, _⟩
  rcases hu with ⟨hu11, hu11', hu12, hu12', hu21, hu22, hu31, hu32⟩
  rcases hv with ⟨hv11, hv11', hv12, hv12', hv21, hv22, hv31, hv32⟩
  have ha₁ : 0 < params.k * (1 - u.ε₁₁) * (1 - u.ε₁₂) :=
    mul_pos (mul_pos hk (sub_pos.mpr hu11')) (sub_pos.mpr hu12')
  have ha₂ : 0 < params.k * (1 - v.ε₁₁) * (1 - v.ε₁₂) :=
    mul_pos (mul_pos hk (sub_pos.mpr hv11')) (sub_pos.mpr hv12')
  have ha_le : params.k * (1 - v.ε₁₁) * (1 - v.ε₁₂) ≤
      params.k * (1 - u.ε₁₁) * (1 - u.ε₁₂) := by
    have h1 : (1 - v.ε₁₁) * (1 - v.ε₁₂) ≤ (1 - u.ε₁₁) * (1 - u.ε₁₂) :=
      mul_le_mul (by linarith) (by linarith) (sub_pos.mpr hv12').le (sub_pos.mpr hu11').le
    nlinarith
  have hprod_le : (1 + u.ε₂₁) * (1 + u.ε₂₂) * (1 + u.ε₃₁) * (1 + u.ε₃₂) ≤
      (1 + v.ε₂₁) * (1 + v.ε₂₂) * (1 + v.ε₃₁) * (1 + v.ε₃₂) := by
    have p1 : (1 + u.ε₂₁) * (1 + u.ε₂₂) ≤ (1 + v.ε₂₁) * (1 + v.ε₂₂) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have p2 : (1 + u.ε₃₁) * (1 + u.ε₃₂) ≤ (1 + v.ε₃₁) * (1 + v.ε₃₂) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    simpa only [mul_assoc] using mul_le_mul p1 p2 (by positivity) (by positivity)
  have hM_le : params.γ * (1 + u.ε₂₁) * (1 + u.ε₂₂) * (1 + u.ε₃₁) * (1 + u.ε₃₂) + params.μc ≤
      params.γ * (1 + v.ε₂₁) * (1 + v.ε₂₂) * (1 + v.ε₃₁) * (1 + v.ε₃₂) + params.μc := by
    nlinarith
  have hstrict : params.k * (1 - v.ε₁₁) * (1 - v.ε₁₂) < params.k * (1 - u.ε₁₁) * (1 - u.ε₁₂) ∨
      params.γ * (1 + u.ε₂₁) * (1 + u.ε₂₂) * (1 + u.ε₃₁) * (1 + u.ε₃₂) + params.μc <
        params.γ * (1 + v.ε₂₁) * (1 + v.ε₂₂) * (1 + v.ε₃₁) * (1 + v.ε₃₂) + params.μc := by
    by_contra hnot; push Not at hnot
    apply hne
    have ha_eq : (1 - v.ε₁₁) * (1 - v.ε₁₂) = (1 - u.ε₁₁) * (1 - u.ε₁₂) := by
      have : params.k * ((1 - v.ε₁₁) * (1 - v.ε₁₂)) = params.k * ((1 - u.ε₁₁) * (1 - u.ε₁₂)) :=
        le_antisymm (by linarith) (by linarith)
      exact mul_left_cancel₀ hk.ne' this
    have hM_eq : (1 + u.ε₂₁) * (1 + u.ε₂₂) * (1 + u.ε₃₁) * (1 + u.ε₃₂) =
        (1 + v.ε₂₁) * (1 + v.ε₂₂) * (1 + v.ε₃₁) * (1 + v.ε₃₂) := by
      have : params.γ * ((1 + u.ε₂₁) * (1 + u.ε₂₂) * (1 + u.ε₃₁) * (1 + u.ε₃₂)) =
          params.γ * ((1 + v.ε₂₁) * (1 + v.ε₂₂) * (1 + v.ε₃₁) * (1 + v.ε₃₂)) := by
        linarith
      exact mul_left_cancel₀ hγ.ne' this
    have he₁₁ : v.ε₁₁ = u.ε₁₁ := by
      by_contra hne11
      have hlt : 1 - v.ε₁₁ < 1 - u.ε₁₁ := lt_of_le_of_ne (by linarith) fun h ↦ hne11 (by linarith)
      have hprod : (1 - v.ε₁₁) * (1 - v.ε₁₂) < (1 - u.ε₁₁) * (1 - u.ε₁₂) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt (sub_pos.mpr hv12'))
          (mul_le_mul_of_nonneg_left (by linarith) (sub_pos.mpr hu11').le)
      linarith
    have he₁₂ : v.ε₁₂ = u.ε₁₂ := by
      have h1 : (1 - v.ε₁₁) * (1 - v.ε₁₂) = (1 - v.ε₁₁) * (1 - u.ε₁₂) := by
        simpa only [he₁₁] using ha_eq
      have h2 := mul_left_cancel₀ (sub_pos.mpr hv11').ne' h1
      linarith
    obtain ⟨h21_eq, h22_eq, h31_eq, h32_eq⟩ := prod4_eq_imp_eq
      (by linarith : 0 < 1 + u.ε₂₁) (by linarith : 0 < 1 + u.ε₂₂)
      (by linarith : 0 < 1 + u.ε₃₁) (by linarith : 0 < 1 + u.ε₃₂)
      (by linarith) (by linarith) (by linarith) (by linarith) hM_eq
    ext <;> linarith
  have hRE_lt : effectiveR0Pooled params v < effectiveR0Pooled params u := by
    have hstep := frac_strict_aux (mul_pos hβ hp1) ha₁ ha₂ ha_le
      (by positivity : 0 < params.m + params.μc) (by positivity) (by positivity) hM_le hstrict
    simpa only [effectiveR0Pooled, mul_assoc, add_assoc] using hstep
  refine ⟨hRE_lt, ?_⟩
  simp only [percentReductionR0]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (sub_lt_sub_left hRE_lt _) hR0u)
    (by norm_num)

/-- Exact 17 efficacy combinations from Table 5.1 (`chapter05.tex:58-101`; Row 7 `06.` denotes
`0.6`). -/
noncomputable def table51Controls (i : Fin 17) : InterventionControls :=
  match i.val with
  | 0  => ⟨0, 0, 0, 0, 0, 0⟩
  | 1  => ⟨0, 0, 3 / 10, 3 / 10, 3 / 10, 3 / 10⟩
  | 2  => ⟨0, 0, 3 / 10, 6 / 10, 3 / 10, 6 / 10⟩
  | 3  => ⟨0, 0, 6 / 10, 6 / 10, 6 / 10, 6 / 10⟩
  | 4  => ⟨0, 0, 9 / 10, 6 / 10, 9 / 10, 6 / 10⟩
  | 5  => ⟨3 / 10, 3 / 10, 3 / 10, 3 / 10, 3 / 10, 3 / 10⟩
  | 6  => ⟨3 / 10, 3 / 10, 6 / 10, 3 / 10, 6 / 10, 3 / 10⟩
  | 7  => ⟨3 / 10, 3 / 10, 6 / 10, 6 / 10, 6 / 10, 6 / 10⟩
  | 8  => ⟨3 / 10, 3 / 10, 9 / 10, 6 / 10, 9 / 10, 6 / 10⟩
  | 9  => ⟨6 / 10, 6 / 10, 3 / 10, 3 / 10, 3 / 10, 3 / 10⟩
  | 10 => ⟨6 / 10, 6 / 10, 6 / 10, 3 / 10, 6 / 10, 3 / 10⟩
  | 11 => ⟨6 / 10, 6 / 10, 6 / 10, 6 / 10, 6 / 10, 6 / 10⟩
  | 12 => ⟨6 / 10, 6 / 10, 9 / 10, 6 / 10, 9 / 10, 6 / 10⟩
  | 13 => ⟨9 / 10, 9 / 10, 3 / 10, 3 / 10, 3 / 10, 3 / 10⟩
  | 14 => ⟨9 / 10, 9 / 10, 6 / 10, 3 / 10, 6 / 10, 3 / 10⟩
  | 15 => ⟨9 / 10, 9 / 10, 6 / 10, 6 / 10, 6 / 10, 6 / 10⟩
  | _  => ⟨9 / 10, 9 / 10, 9 / 10, 6 / 10, 9 / 10, 6 / 10⟩

/-- Defining equality for `table51Controls`. -/
theorem table51Controls_def (i : Fin 17) :
    table51Controls i = match i.val with
      | 0  => ⟨0, 0, 0, 0, 0, 0⟩
      | 1  => ⟨0, 0, 3 / 10, 3 / 10, 3 / 10, 3 / 10⟩
      | 2  => ⟨0, 0, 3 / 10, 6 / 10, 3 / 10, 6 / 10⟩
      | 3  => ⟨0, 0, 6 / 10, 6 / 10, 6 / 10, 6 / 10⟩
      | 4  => ⟨0, 0, 9 / 10, 6 / 10, 9 / 10, 6 / 10⟩
      | 5  => ⟨3 / 10, 3 / 10, 3 / 10, 3 / 10, 3 / 10, 3 / 10⟩
      | 6  => ⟨3 / 10, 3 / 10, 6 / 10, 3 / 10, 6 / 10, 3 / 10⟩
      | 7  => ⟨3 / 10, 3 / 10, 6 / 10, 6 / 10, 6 / 10, 6 / 10⟩
      | 8  => ⟨3 / 10, 3 / 10, 9 / 10, 6 / 10, 9 / 10, 6 / 10⟩
      | 9  => ⟨6 / 10, 6 / 10, 3 / 10, 3 / 10, 3 / 10, 3 / 10⟩
      | 10 => ⟨6 / 10, 6 / 10, 6 / 10, 3 / 10, 6 / 10, 3 / 10⟩
      | 11 => ⟨6 / 10, 6 / 10, 6 / 10, 6 / 10, 6 / 10, 6 / 10⟩
      | 12 => ⟨6 / 10, 6 / 10, 9 / 10, 6 / 10, 9 / 10, 6 / 10⟩
      | 13 => ⟨9 / 10, 9 / 10, 3 / 10, 3 / 10, 3 / 10, 3 / 10⟩
      | 14 => ⟨9 / 10, 9 / 10, 6 / 10, 3 / 10, 6 / 10, 3 / 10⟩
      | 15 => ⟨9 / 10, 9 / 10, 6 / 10, 6 / 10, 6 / 10, 6 / 10⟩
      | _  => ⟨9 / 10, 9 / 10, 9 / 10, 6 / 10, 9 / 10, 6 / 10⟩ := by rfl

/-- Every row of Table 5.1 (`table51Controls i`) is efficacy-bounded. -/
theorem table51Controls_isEfficacyBounded (i : Fin 17) :
    (table51Controls i).IsEfficacyBounded := by
  fin_cases i <;>
    simp [table51Controls, InterventionControls.isEfficacyBounded_iff,
      InterventionControls.isAdmissible_iff] <;>
    norm_num

/-- Across all `params.IsPos`, Row 17 (`table51Controls 16`) strictly outperforms every earlier
row `i < 16` of Table 5.1 in `effectiveR0Pooled` and `percentReductionR0`, and attains the minimum
`controlledR0` among Table 5.1. -/
theorem table51_row17_dominates_all {params : Params} (hp : params.IsPos) (i : Fin 17)
    (hi : i.val < 16) :
    effectiveR0Pooled params (table51Controls 16) <
        effectiveR0Pooled params (table51Controls i) ∧
      percentReductionR0 (R0u params) (effectiveR0Pooled params (table51Controls i)) <
        percentReductionR0 (R0u params) (effectiveR0Pooled params (table51Controls 16)) ∧
      controlledR0 params (table51Controls 16) ≤ controlledR0 params (table51Controls i) := by
  have hdom : (table51Controls 16).StrictDominates (table51Controls i) := by
    have hdom_le : (table51Controls 16).Dominates (table51Controls i) := by
      fin_cases i <;> simp only [table51Controls, InterventionControls.dominates_iff] <;> norm_num
    have hne : table51Controls 16 ≠ table51Controls i := by
      intro heq
      have hsum : (table51Controls 16).ε₁₁ + (table51Controls 16).ε₂₁ =
          (table51Controls i).ε₁₁ + (table51Controls i).ε₂₁ := by
        rw [heq]
      fin_cases i
      · simp only [table51Controls] at hsum; norm_num at hsum
      · simp only [table51Controls] at hsum; norm_num at hsum
      · simp only [table51Controls] at hsum; norm_num at hsum
      · simp only [table51Controls] at hsum; norm_num at hsum
      · simp only [table51Controls] at hsum; norm_num at hsum
      · simp only [table51Controls] at hsum; norm_num at hsum
      · simp only [table51Controls] at hsum; norm_num at hsum
      · simp only [table51Controls] at hsum; norm_num at hsum
      · simp only [table51Controls] at hsum; norm_num at hsum
      · simp only [table51Controls] at hsum; norm_num at hsum
      · simp only [table51Controls] at hsum; norm_num at hsum
      · simp only [table51Controls] at hsum; norm_num at hsum
      · simp only [table51Controls] at hsum; norm_num at hsum
      · simp only [table51Controls] at hsum; norm_num at hsum
      · simp only [table51Controls] at hsum; norm_num at hsum
      · simp only [table51Controls] at hsum; norm_num at hsum
      · exact absurd hi (by decide)
    exact ⟨hdom_le, hne⟩
  have hu := (table51Controls_isEfficacyBounded i).1
  have hv := (table51Controls_isEfficacyBounded 16).1
  obtain ⟨hlt1, hlt2⟩ := effectiveR0Pooled_strict_antitone hp hu hv hdom
  exact ⟨hlt1, hlt2, controlledR0_antitone_of_dominates hp hu hv hdom.1⟩

/-- Uniform `0.9` controls (`InterventionControls.maxNine`) strictly outperform Row 17
(`table51Controls 16`) across all `params.IsPos`. -/
theorem maxNine_strictly_beats_table51_row17 {params : Params} (hp : params.IsPos) :
    effectiveR0Pooled params InterventionControls.maxNine <
        effectiveR0Pooled params (table51Controls 16) ∧
      percentReductionR0 (R0u params) (effectiveR0Pooled params (table51Controls 16)) <
        percentReductionR0 (R0u params) (effectiveR0Pooled params InterventionControls.maxNine) ∧
      controlledR0 params InterventionControls.maxNine ≤
        controlledR0 params (table51Controls 16) := by
  have hdom : InterventionControls.maxNine.StrictDominates (table51Controls 16) := by
    refine ⟨by simp [InterventionControls.maxNine, table51Controls,
        InterventionControls.dominates_iff]; norm_num, fun heq ↦ ?_⟩
    have := congrArg InterventionControls.ε₂₂ heq
    simp [InterventionControls.maxNine, table51Controls] at this
  have hu := (table51Controls_isEfficacyBounded 16).1
  have hv := InterventionControls.maxNine_isEfficacyBounded.1
  obtain ⟨hlt1, hlt2⟩ := effectiveR0Pooled_strict_antitone hp hu hv hdom
  exact ⟨hlt1, hlt2, controlledR0_antitone_of_dominates hp hu hv hdom.1⟩

end EffectiveR0

/-! ## 3. Chapter 5 Source Discrepancy Witnesses -/

section Chapter05Discrepancies

/-- **Source discrepancy witness for `chapter05.tex:32, 114-136, 155-157`**:
1. `chapter05.tex:32`: at `u = 0`, `effectiveR0PaperPrinted params zero ≠ R0u params` whenever
   `params.IsPos` and `totalPop (dfe params) * (params.m + params.μc) ≠ 1` (e.g. at
   `paperBaselineParams`).
2. `chapter05.tex:114-136` (Table 5.2, where `CE = 1` is lowest and `CE = 17` is highest per
   `chapter05.tex:54`): at `paperBaselineParams`,
   - Row 2 (`table51Controls 1`) yields `percentReductionR0 > 60` (vs printed `4.00%`);
   - Row 5 (`table51Controls 4`) yields `percentReductionR0 > 85` (vs printed `15.35%`);
   - Row 5 (`table51Controls 4`, printed `CE = 8`) strictly outperforms Rows 10, 11, and 12
     (`table51Controls 9, 10, 11`, printed `CE = 10, 11, 12`) in `effectiveR0Pooled`;
   - Row 4 (`table51Controls 3`, printed `CE = 4`) strictly outperforms Row 7
     (`table51Controls 6`, printed `CE = 6`) as well as Row 6 (`table51Controls 5`, also printed
     with duplicate `CE = 4` while omitting `CE = 5`).
3. `chapter05.tex:155-157` (Recommendations 1–2): across every `params.IsPos`, `maxNine` strictly
   outperforms the mixed high/medium Row 17 (`table51Controls 16`). -/
theorem erratum_chapter05_discrepancies :
    (∀ {params : Params}, params.IsPos →
      totalPop (dfe params) * (params.m + params.μc) ≠ 1 →
      effectiveR0PaperPrinted params InterventionControls.zero ≠ R0u params) ∧
    (effectiveR0PaperPrinted paperBaselineParams InterventionControls.zero ≠
        R0u paperBaselineParams ∧
      60 < percentReductionR0 (R0u paperBaselineParams)
        (effectiveR0Pooled paperBaselineParams (table51Controls 1)) ∧
      85 < percentReductionR0 (R0u paperBaselineParams)
        (effectiveR0Pooled paperBaselineParams (table51Controls 4)) ∧
      effectiveR0Pooled paperBaselineParams (table51Controls 4) <
        effectiveR0Pooled paperBaselineParams (table51Controls 9) ∧
      effectiveR0Pooled paperBaselineParams (table51Controls 4) <
        effectiveR0Pooled paperBaselineParams (table51Controls 10) ∧
      effectiveR0Pooled paperBaselineParams (table51Controls 4) <
        effectiveR0Pooled paperBaselineParams (table51Controls 11) ∧
      effectiveR0Pooled paperBaselineParams (table51Controls 3) <
        effectiveR0Pooled paperBaselineParams (table51Controls 6) ∧
      effectiveR0Pooled paperBaselineParams (table51Controls 3) <
        effectiveR0Pooled paperBaselineParams (table51Controls 5)) ∧
    (∀ {params : Params}, params.IsPos →
      effectiveR0Pooled params InterventionControls.maxNine <
        effectiveR0Pooled params (table51Controls 16)) := by
  have hzero_fac (params : Params) :
      effectiveR0PaperPrinted params InterventionControls.zero =
        R0u params / (totalPop (dfe params) * (params.m + params.μc)) := by
    simp only [effectiveR0PaperPrinted, InterventionControls.zero, sub_zero, add_zero, mul_one,
      R0u_def, div_div]
    congr 1
    ring
  have hbase_ne :
      totalPop (dfe paperBaselineParams) *
        (paperBaselineParams.m + paperBaselineParams.μc) ≠ 1 := by
    rw [totalPop_dfe paperBaselineParams_isBiological, paperBaselineParams_def]
    simp only [paperParams_b₁, paperParams_μc, paperParams_m, paperParams_p, paperParams_d₁]
    norm_num
  have hgeneral : ∀ {params : Params}, params.IsPos →
      totalPop (dfe params) * (params.m + params.μc) ≠ 1 →
      effectiveR0PaperPrinted params InterventionControls.zero ≠ R0u params := by
    intro params hp hN1 heq
    have hR0_pos := R0u_pos hp
    rw [hzero_fac] at heq
    have hden : totalPop (dfe params) * (params.m + params.μc) ≠ 0 := by
      have htot := totalPop_dfe_pos hp.isBiological hp.1
      have hμ := hp.2.2.1; have hm := hp.2.2.2.1; positivity
    have hmul : R0u params = R0u params * (totalPop (dfe params) * (params.m + params.μc)) :=
      (div_eq_iff hden).mp heq
    exact hN1 ((mul_right_injective₀ hR0_pos.ne') (by simpa [mul_one] using hmul.symm))
  have hc_pos : 0 < paperBaselineParams.β * dfePropUrban paperBaselineParams *
      paperBaselineParams.k := by
    have hp1 := dfePropUrban_pos paperBaselineParams_isBiological paperBaselineParams_isPos.1
    rcases paperBaselineParams_isPos with ⟨_, hβ, _, _, _, _, hk, _, _⟩
    positivity
  have hfac (u : InterventionControls) :
      effectiveR0Pooled paperBaselineParams u =
        (paperBaselineParams.β * dfePropUrban paperBaselineParams * paperBaselineParams.k) *
          ((1 - u.ε₁₁) * (1 - u.ε₁₂) /
            ((paperBaselineParams.k * (1 - u.ε₁₁) * (1 - u.ε₁₂) + paperBaselineParams.m +
                paperBaselineParams.μc) *
              (paperBaselineParams.γ * (1 + u.ε₂₁) * (1 + u.ε₂₂) * (1 + u.ε₃₁) *
                (1 + u.ε₃₂) + paperBaselineParams.μc))) := by
    rw [effectiveR0Pooled]
    ring
  have hR0_eq : R0u paperBaselineParams =
      (paperBaselineParams.β * dfePropUrban paperBaselineParams * paperBaselineParams.k) *
        (1 / ((paperBaselineParams.γ + paperBaselineParams.μc) *
          (paperBaselineParams.k + paperBaselineParams.m + paperBaselineParams.μc))) := by
    rw [R0u_def]; ring
  refine ⟨fun {params} hp hN1 ↦ hgeneral hp hN1, ⟨hgeneral paperBaselineParams_isPos hbase_ne, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, fun {params} hp ↦ (maxNine_strictly_beats_table51_row17 hp).1⟩
  · rw [percentReductionR0, hfac (table51Controls 1), hR0_eq, ← mul_sub]
    rw [mul_div_mul_left _ _ hc_pos.ne']
    simp only [table51Controls, paperBaselineParams_def, paperParams_γ, paperParams_μc,
      paperParams_m, paperParams_k]
    norm_num
  · rw [percentReductionR0, hfac (table51Controls 4), hR0_eq, ← mul_sub]
    rw [mul_div_mul_left _ _ hc_pos.ne']
    simp only [table51Controls, paperBaselineParams_def, paperParams_γ, paperParams_μc,
      paperParams_m, paperParams_k]
    norm_num
  · rw [hfac, hfac]
    refine mul_lt_mul_of_pos_left ?_ hc_pos
    simp only [table51Controls, paperBaselineParams_def, paperParams_k, paperParams_γ,
      paperParams_μc, paperParams_m]
    norm_num
  · rw [hfac, hfac]
    refine mul_lt_mul_of_pos_left ?_ hc_pos
    simp only [table51Controls, paperBaselineParams_def, paperParams_k, paperParams_γ,
      paperParams_μc, paperParams_m]
    norm_num
  · rw [hfac, hfac]
    refine mul_lt_mul_of_pos_left ?_ hc_pos
    simp only [table51Controls, paperBaselineParams_def, paperParams_k, paperParams_γ,
      paperParams_μc, paperParams_m]
    norm_num
  · rw [hfac, hfac]
    refine mul_lt_mul_of_pos_left ?_ hc_pos
    simp only [table51Controls, paperBaselineParams_def, paperParams_k, paperParams_γ,
      paperParams_μc, paperParams_m]
    norm_num
  · rw [hfac, hfac]
    refine mul_lt_mul_of_pos_left ?_ hc_pos
    simp only [table51Controls, paperBaselineParams_def, paperParams_k, paperParams_γ,
      paperParams_μc, paperParams_m]
    norm_num

end Chapter05Discrepancies

end Papers.arxiv_2205_05618
