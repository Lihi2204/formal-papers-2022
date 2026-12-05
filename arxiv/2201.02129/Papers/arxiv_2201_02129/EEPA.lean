module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kusuma Priya P., Pavan Reddy M., Abhinav
   Kumar, "Spectral and Energy Efficient User Pairing for RIS-assisted Uplink NOMA Systems with
   Imperfect Phase Compensation", arXiv:2201.02129 (v1), https://arxiv.org/abs/2201.02129.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2201_02129.MPA
public import Papers.arxiv_2201_02129.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Energy-Efficient Power Allocation (EEPA) and Strict Pseudoconcavity

Formalization of Section 3.2 ( and `\eqref{prob:eepa}`) of
`arXiv:2201.02129v1`:

1. Worst-case strong-user power lower bound `alpha1WorstCaseLB` (`κ + η`, `\eqref{eqn:alpha1ub}`),
   EEPA pairing threshold right-hand sides `eepaThreshold1RHS` (`\eqref{eqn:delub1}`) and
   `eepaThreshold2RHS` (`\eqref{eqn:delub2}`), and maximum tolerable phase-error bound
   `eepaDeltaUB = min δ_ub,1 δ_ub,2` (`\eqref{eqn:delubeepa}`).
2. Directional strict pseudoconcavity (`eeNOMA_strictPseudoconcave`) and strict quasiconcavity
   (`strictQuasiconcaveOn_eeNOMA`, `strictQuasiconcaveOn_eeNOMA_feasible`) of the energy-efficiency
   objective `eeNOMA` on the positive power quadrant and on the feasible power allocation set.
3. Compactness and convexity of the feasible set (`isCompact_feasibleSet`, `convex_feasibleSet`),
   existence and uniqueness of the EEPA maximizer (`existsUnique_isMaxOn_eeNOMA`, `alpha1EEPA`,
   `alpha2EEPA`, `eepa_strict_unique`), upper-right boundary characterization
   (`eepa_on_upper_right_boundary`), and Dinkelbach fractional-programming equivalence
   (`dinkelbachObj`, `dinkelbach_optimal_iff`, `dinkelbach_step_monotone`).

## Main declarations

* `alpha1WorstCaseLB`, `alpha1WorstCaseLB_eq`, `eepaThreshold1RHS`, `eepaThreshold2RHS`,
  `alpha1WorstCaseLB_le_one_iff`, `alpha2LB_le_one_iff`: EEPA threshold conditions.
* `eepaDeltaUB1`, `eepaDeltaUB2`, `eepaDeltaUB`, `eepaDeltaUB_mem_Icc`, `delta_le_eepaDeltaUB_iff`,
  `isFeasiblePowerAlloc_one_one_of_le_eepaDeltaUB`: EEPA phase-error upper bound.
* `eeNOMA_strictPseudoconcave`, `strictQuasiconcaveOn_eeNOMA`,
  `strictQuasiconcaveOn_eeNOMA_feasible`: strict pseudoconcavity and strict quasiconcavity of EE.
* `feasibleSet`, `isCompact_feasibleSet`, `convex_feasibleSet`, `existsUnique_isMaxOn_eeNOMA`,
  `alpha1EEPA`, `alpha2EEPA`, `isFeasiblePowerAlloc_eepa`, `isMaxOn_eeNOMA_eepa`,
  `eepa_strict_unique`, `eepa_on_upper_right_boundary`: unique EEPA solution and boundary property.
* `dinkelbachObj`, `eeNOMA_le_iff_dinkelbachObj`, `dinkelbach_optimal_iff`,
  `dinkelbach_step_monotone`: Dinkelbach parametric characterization.

## Source correspondence

* `main.tex`:
  - Eq. `\eqref{prob:eepa}`: `feasibleSet`, `existsUnique_isMaxOn_eeNOMA`, `alpha1EEPA`,
    `alpha2EEPA`, `isFeasiblePowerAlloc_eepa`, `isMaxOn_eeNOMA_eepa`, `eepa_strict_unique`.
  - Eq. `\eqref{eqn:alpha1ub}`: `alpha1WorstCaseLB`, `alpha1WorstCaseLB_eq`.
  - Eq. `\eqref{eqn:delub1}`, `\eqref{eqn:delub2}`, `\eqref{eqn:delubeepa}`:
    `eepaThreshold1RHS`, `eepaThreshold2RHS`, `alpha1WorstCaseLB_le_one_iff`,
    `alpha2LB_le_one_iff`, `eepaDeltaUB1`, `eepaDeltaUB2`, `eepaDeltaUB`,
    `delta_le_eepaDeltaUB_iff`.
  - Section 3.2.2 (`\cite{prop6,eepa}`): `eeNOMA_strictPseudoconcave`,
    `strictQuasiconcaveOn_eeNOMA`, `strictQuasiconcaveOn_eeNOMA_feasible`, `dinkelbachObj`,
    `eeNOMA_le_iff_dinkelbachObj`, `dinkelbach_optimal_iff`, `dinkelbach_step_monotone`.
-/

public section

noncomputable section

open Real Set
open scoped Topology

namespace Convex

/-- A function `f` is strictly quasiconcave on `s` if `s` is convex and for any distinct
`x, y ∈ s` and `0 < a, b` with `a + b = 1`, `f x < f (a • x + b • y) ∨ f y < f (a • x + b • y)`.
-/
structure StrictQuasiconcaveOn (𝕜 : Type*) {E β : Type*}
    [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E] [LT β]
    (s : Set E) (f : E → β) : Prop where
  convex : Convex 𝕜 s
  strict_quasiconcave :
    ∀ ⦃x : E⦄, x ∈ s → ∀ ⦃y : E⦄, y ∈ s → x ≠ y →
      ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1 →
        f x < f (a • x + b • y) ∨ f y < f (a • x + b • y)

theorem StrictQuasiconcaveOn.mono {𝕜 E β : Type*}
    [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E] [LT β]
    {s t : Set E} {f : E → β} (hf : StrictQuasiconcaveOn 𝕜 s f)
    (hts : t ⊆ s) (ht : Convex 𝕜 t) : StrictQuasiconcaveOn 𝕜 t f :=
  ⟨ht, fun _ hx _ hy hxy _ _ ha hb hab ↦
    hf.strict_quasiconcave (hts hx) (hts hy) hxy ha hb hab⟩

theorem StrictQuasiconcaveOn.lt_of_isMaxOn {𝕜 E β : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    [Preorder β] {s : Set E} {f : E → β} (hf : StrictQuasiconcaveOn 𝕜 s f)
    {p₀ p : E} (hp₀ : p₀ ∈ s) (hmax : IsMaxOn f s p₀) (hp : p ∈ s) (hne : p ≠ p₀) :
    f p < f p₀ := by
  have h2 : (0 : 𝕜) < 2 := two_pos
  have ha : (0 : 𝕜) < 2⁻¹ := inv_pos.mpr h2
  have hab : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ h2.ne']
  have hz : (2⁻¹ : 𝕜) • p + (2⁻¹ : 𝕜) • p₀ ∈ s := hf.convex hp hp₀ ha.le ha.le hab
  rcases hf.strict_quasiconcave hp hp₀ hne ha ha hab with hlt | hlt
  · exact lt_of_lt_of_le hlt (hmax hz)
  · exact absurd hlt (not_lt_of_ge (hmax hz))

theorem StrictQuasiconcaveOn.existsUnique_isMaxOn_of_isMaxOn {𝕜 E β : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    [Preorder β] {s : Set E} {f : E → β} (hf : StrictQuasiconcaveOn 𝕜 s f)
    {p₀ : E} (hp₀ : p₀ ∈ s) (hmax : IsMaxOn f s p₀) :
    ∃! p ∈ s, IsMaxOn f s p :=
  ⟨p₀, ⟨hp₀, hmax⟩, fun _ ⟨hp, hmax'⟩ ↦ by
    by_contra hne
    exact absurd (hf.lt_of_isMaxOn hp₀ hmax hp hne) (not_lt_of_ge (hmax' hp₀))⟩

end Convex

namespace Papers.arxiv_2201_02129

/-! ### 1. EEPA Pairing Thresholds and Phase-Error Upper Bound -/

/-- Worst-case strong-user power lower bound `κ + η` obtained at `α₂ = 1`
(`\eqref{eqn:alpha1ub}`). -/
def alpha1WorstCaseLB (γ₁ γ₂ δ r₁Bar : ℝ) : ℝ :=
  mpaKappa γ₁ γ₂ r₁Bar + mpaEta γ₁ δ r₁Bar

/-- Definitional equality for `alpha1WorstCaseLB`. -/
theorem alpha1WorstCaseLB_def (γ₁ γ₂ δ r₁Bar : ℝ) :
    alpha1WorstCaseLB γ₁ γ₂ δ r₁Bar = mpaKappa γ₁ γ₂ r₁Bar + mpaEta γ₁ δ r₁Bar := by
  rfl

/-- Factored form `\eqref{eqn:alpha1ub}`:
`κ + η = ((2^{R̄₁} - 1) / γ₁) * (γ₂ + 1 / sinc(δ)^2)`. -/
theorem alpha1WorstCaseLB_eq (γ₁ γ₂ δ r₁Bar : ℝ) :
    alpha1WorstCaseLB γ₁ γ₂ δ r₁Bar =
      ((2 ^ r₁Bar - 1) / γ₁) * (γ₂ + 1 / Real.sinc δ ^ 2) := by
  rw [alpha1WorstCaseLB_def, mpaKappa_def, mpaEta_def]
  ring

/-- Right-hand side of the first EEPA pairing threshold `\eqref{eqn:delub1}`:
`1 / (γ₁ / (2^{R̄₁} - 1) - γ₂)`. -/
def eepaThreshold1RHS (γ₁ γ₂ r₁Bar : ℝ) : ℝ :=
  1 / (γ₁ / (2 ^ r₁Bar - 1) - γ₂)

/-- Definitional equality for `eepaThreshold1RHS`. -/
theorem eepaThreshold1RHS_def (γ₁ γ₂ r₁Bar : ℝ) :
    eepaThreshold1RHS γ₁ γ₂ r₁Bar = 1 / (γ₁ / (2 ^ r₁Bar - 1) - γ₂) := by
  rfl

/-- Right-hand side of the second EEPA pairing threshold `\eqref{eqn:delub2}`:
`(2^{R̄₂} - 1) / γ₂`. -/
def eepaThreshold2RHS (γ₂ r₂Bar : ℝ) : ℝ :=
  (2 ^ r₂Bar - 1) / γ₂

/-- Definitional equality for `eepaThreshold2RHS`. -/
theorem eepaThreshold2RHS_def (γ₂ r₂Bar : ℝ) :
    eepaThreshold2RHS γ₂ r₂Bar = (2 ^ r₂Bar - 1) / γ₂ := by
  rfl

/-- Positivity of `eepaThreshold1RHS` when `0 < γ₁`, `0 < r₁Bar`, and `mpaKappa γ₁ γ₂ r₁Bar < 1`. -/
theorem eepaThreshold1RHS_pos {γ₁ γ₂ r₁Bar : ℝ} (hγ₁ : 0 < γ₁) (hr₁ : 0 < r₁Bar)
    (hkap : mpaKappa γ₁ γ₂ r₁Bar < 1) :
    0 < eepaThreshold1RHS γ₁ γ₂ r₁Bar := by
  have hpow₁ : 0 < (2 : ℝ) ^ r₁Bar - 1 := sub_pos.mpr (one_lt_rpow one_lt_two hr₁)
  rw [mpaKappa_def, div_lt_one hγ₁] at hkap
  have hlt : γ₂ < γ₁ / (2 ^ r₁Bar - 1) := (lt_div_iff₀ hpow₁).mpr (by linarith)
  rw [eepaThreshold1RHS_def]
  exact one_div_pos.mpr (sub_pos.mpr hlt)

/-- Nonnegativity of `eepaThreshold2RHS` when `0 < γ₂` and `0 ≤ r₂Bar`. -/
theorem eepaThreshold2RHS_nonneg {γ₂ r₂Bar : ℝ} (hγ₂ : 0 < γ₂) (hr₂ : 0 ≤ r₂Bar) :
    0 ≤ eepaThreshold2RHS γ₂ r₂Bar := by
  have hpow₂ : 0 ≤ (2 : ℝ) ^ r₂Bar - 1 := sub_nonneg.mpr (one_le_rpow one_le_two hr₂)
  rw [eepaThreshold2RHS_def]
  positivity

/-- Equivalence between `κ + η ≤ 1` and the first EEPA threshold condition
`1 / (γ₁ / (2^{R̄₁} - 1) - γ₂) ≤ sinc(δ)^2` (`\eqref{eqn:delub1}`). -/
theorem alpha1WorstCaseLB_le_one_iff {γ₁ γ₂ δ r₁Bar : ℝ} (hγ₁ : 0 < γ₁)
    (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) (hkap : mpaKappa γ₁ γ₂ r₁Bar < 1) :
    alpha1WorstCaseLB γ₁ γ₂ δ r₁Bar ≤ 1 ↔
      eepaThreshold1RHS γ₁ γ₂ r₁Bar ≤ Real.sinc δ ^ 2 := by
  have hpow₁ : 0 < (2 : ℝ) ^ r₁Bar - 1 := sub_pos.mpr (one_lt_rpow one_lt_two hr₁)
  have hkap_lt : ((2 : ℝ) ^ r₁Bar - 1) * γ₂ < γ₁ := by
    rw [mpaKappa_def, div_lt_one hγ₁] at hkap
    exact hkap
  have hsub_pos : 0 < γ₁ - ((2 : ℝ) ^ r₁Bar - 1) * γ₂ := sub_pos.mpr hkap_lt
  have hden_pos : 0 < γ₁ / (2 ^ r₁Bar - 1) - γ₂ := by
    have hlt : γ₂ < γ₁ / (2 ^ r₁Bar - 1) := (lt_div_iff₀ hpow₁).mpr (by linarith)
    exact sub_pos.mpr hlt
  have hgs : 0 < γ₁ * Real.sinc δ ^ 2 := mul_pos hγ₁ hs
  rw [alpha1WorstCaseLB_def, mpaKappa_def, mpaEta_def, eepaThreshold1RHS_def,
    one_div_le hden_pos hs]
  have h1 : ((2 : ℝ) ^ r₁Bar - 1) * γ₂ / γ₁ + (2 ^ r₁Bar - 1) / (γ₁ * Real.sinc δ ^ 2) ≤ 1 ↔
      (2 ^ r₁Bar - 1) / (γ₁ * Real.sinc δ ^ 2) ≤ 1 - ((2 ^ r₁Bar - 1) * γ₂) / γ₁ := by
    constructor <;> intro h <;> linarith
  rw [h1, div_le_iff₀ hgs]
  have hid : (1 - ((2 : ℝ) ^ r₁Bar - 1) * γ₂ / γ₁) * (γ₁ * Real.sinc δ ^ 2) =
      (2 ^ r₁Bar - 1) * ((γ₁ / (2 ^ r₁Bar - 1) - γ₂) * Real.sinc δ ^ 2) := by
    field_simp [hγ₁.ne', hpow₁.ne']
  rw [hid]
  nth_rw 1 [← mul_one ((2 : ℝ) ^ r₁Bar - 1)]
  rw [mul_le_mul_iff_right₀ hpow₁, div_le_iff₀ hs]

/-- Equivalence between `α₂^lb ≤ 1` and the second EEPA threshold condition
`(2^{R̄₂} - 1) / γ₂ ≤ sinc(δ)^2` (`\eqref{eqn:delub2}`). -/
theorem alpha2LB_le_one_iff {γ₂ δ r₂Bar : ℝ} (hγ₂ : 0 < γ₂)
    (hs : 0 < Real.sinc δ ^ 2) :
    alpha2LB γ₂ δ r₂Bar ≤ 1 ↔ eepaThreshold2RHS γ₂ r₂Bar ≤ Real.sinc δ ^ 2 := by
  have hgs : 0 < γ₂ * Real.sinc δ ^ 2 := mul_pos hγ₂ hs
  rw [alpha2LB_def, eepaThreshold2RHS_def, div_le_one hgs, div_le_iff₀ hγ₂]
  constructor <;> intro h <;> linarith

private lemma exists_sinc_sq_eq_Icc {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ x ∈ Set.Icc (0 : ℝ) π, Real.sinc x ^ 2 = y := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.sinc x ^ 2) (Set.Icc 0 π) :=
    (Real.continuous_sinc.pow 2).continuousOn
  have hy : y ∈ Set.Icc ((fun x : ℝ ↦ Real.sinc x ^ 2) π) ((fun x : ℝ ↦ Real.sinc x ^ 2) 0) := by
    simpa [Real.sinc_pi, Real.sinc_zero] using And.intro hy0 hy1
  exact intermediate_value_Icc' pi_pos.le hcont hy

/-- First EEPA phase-error bound `δ_ub,1 ∈ [0, π]` solving
`sinc(δ_ub,1)^2 = eepaThreshold1RHS γ₁ γ₂ r₁Bar` on `(0, 1]`. -/
def eepaDeltaUB1 (γ₁ γ₂ r₁Bar : ℝ) : ℝ :=
  (exists_sinc_sq_eq_Icc
    (le_max_left (0 : ℝ) (min (1 : ℝ) (eepaThreshold1RHS γ₁ γ₂ r₁Bar)))
    (max_le zero_le_one (min_le_left (1 : ℝ) (eepaThreshold1RHS γ₁ γ₂ r₁Bar)))).choose

/-- Second EEPA phase-error bound `δ_ub,2 ∈ [0, π]` solving
`sinc(δ_ub,2)^2 = eepaThreshold2RHS γ₂ r₂Bar` on `[0, 1]`. -/
def eepaDeltaUB2 (γ₂ r₂Bar : ℝ) : ℝ :=
  (exists_sinc_sq_eq_Icc
    (le_max_left (0 : ℝ) (min (1 : ℝ) (eepaThreshold2RHS γ₂ r₂Bar)))
    (max_le zero_le_one (min_le_left (1 : ℝ) (eepaThreshold2RHS γ₂ r₂Bar)))).choose

/-- Combined EEPA phase-error upper bound `δ_ub^EEPA = min{δ_ub,1, δ_ub,2}`
(`\eqref{eqn:delubeepa}`). -/
def eepaDeltaUB (γ₁ γ₂ r₁Bar r₂Bar : ℝ) : ℝ :=
  min (eepaDeltaUB1 γ₁ γ₂ r₁Bar) (eepaDeltaUB2 γ₂ r₂Bar)

/-- Definitional equality for `eepaDeltaUB`. -/
theorem eepaDeltaUB_def (γ₁ γ₂ r₁Bar r₂Bar : ℝ) :
    eepaDeltaUB γ₁ γ₂ r₁Bar r₂Bar =
      min (eepaDeltaUB1 γ₁ γ₂ r₁Bar) (eepaDeltaUB2 γ₂ r₂Bar) := by
  rfl

/-- `eepaDeltaUB1` lies in `[0, π]`. -/
theorem eepaDeltaUB1_mem_Icc (γ₁ γ₂ r₁Bar : ℝ) :
    eepaDeltaUB1 γ₁ γ₂ r₁Bar ∈ Set.Icc 0 π :=
  (exists_sinc_sq_eq_Icc
    (le_max_left (0 : ℝ) (min (1 : ℝ) (eepaThreshold1RHS γ₁ γ₂ r₁Bar)))
    (max_le zero_le_one (min_le_left (1 : ℝ) (eepaThreshold1RHS γ₁ γ₂ r₁Bar)))).choose_spec.1

/-- `eepaDeltaUB2` lies in `[0, π]`. -/
theorem eepaDeltaUB2_mem_Icc (γ₂ r₂Bar : ℝ) :
    eepaDeltaUB2 γ₂ r₂Bar ∈ Set.Icc 0 π :=
  (exists_sinc_sq_eq_Icc
    (le_max_left (0 : ℝ) (min (1 : ℝ) (eepaThreshold2RHS γ₂ r₂Bar)))
    (max_le zero_le_one (min_le_left (1 : ℝ) (eepaThreshold2RHS γ₂ r₂Bar)))).choose_spec.1

/-- `eepaDeltaUB` lies in `[0, π]`. -/
theorem eepaDeltaUB_mem_Icc (γ₁ γ₂ r₁Bar r₂Bar : ℝ) :
    eepaDeltaUB γ₁ γ₂ r₁Bar r₂Bar ∈ Set.Icc 0 π := by
  have h1 := eepaDeltaUB1_mem_Icc γ₁ γ₂ r₁Bar
  have h2 := eepaDeltaUB2_mem_Icc γ₂ r₂Bar
  rw [eepaDeltaUB_def]
  exact ⟨le_min h1.1 h2.1, (min_le_left _ _).trans h1.2⟩

/-- Defining equation `sinc(δ_ub,1)^2 = eepaThreshold1RHS γ₁ γ₂ r₁Bar` when the threshold lies in
`[0, 1]`. -/
theorem sinc_sq_eepaDeltaUB1 {γ₁ γ₂ r₁Bar : ℝ} (h0 : 0 ≤ eepaThreshold1RHS γ₁ γ₂ r₁Bar)
    (h1 : eepaThreshold1RHS γ₁ γ₂ r₁Bar ≤ 1) :
    Real.sinc (eepaDeltaUB1 γ₁ γ₂ r₁Bar) ^ 2 = eepaThreshold1RHS γ₁ γ₂ r₁Bar := by
  have hspec := (exists_sinc_sq_eq_Icc
    (le_max_left (0 : ℝ) (min (1 : ℝ) (eepaThreshold1RHS γ₁ γ₂ r₁Bar)))
    (max_le zero_le_one (min_le_left (1 : ℝ) (eepaThreshold1RHS γ₁ γ₂ r₁Bar)))).choose_spec.2
  have hy : max (0 : ℝ) (min (1 : ℝ) (eepaThreshold1RHS γ₁ γ₂ r₁Bar)) =
      eepaThreshold1RHS γ₁ γ₂ r₁Bar := by
    rw [min_eq_right h1, max_eq_right h0]
  exact hspec.trans hy

/-- When `1 ≤ eepaThreshold1RHS γ₁ γ₂ r₁Bar`, the clamped threshold `eepaDeltaUB1` satisfies
`sinc(δ_ub,1)^2 = 1`. -/
theorem sinc_sq_eepaDeltaUB1_eq_one_of_one_le {γ₁ γ₂ r₁Bar : ℝ}
    (h1 : 1 ≤ eepaThreshold1RHS γ₁ γ₂ r₁Bar) :
    Real.sinc (eepaDeltaUB1 γ₁ γ₂ r₁Bar) ^ 2 = 1 := by
  have hspec := (exists_sinc_sq_eq_Icc
    (le_max_left (0 : ℝ) (min (1 : ℝ) (eepaThreshold1RHS γ₁ γ₂ r₁Bar)))
    (max_le zero_le_one (min_le_left (1 : ℝ) (eepaThreshold1RHS γ₁ γ₂ r₁Bar)))).choose_spec.2
  have hy : max (0 : ℝ) (min (1 : ℝ) (eepaThreshold1RHS γ₁ γ₂ r₁Bar)) = 1 := by
    rw [min_eq_left h1, max_eq_right zero_le_one]
  exact hspec.trans hy

/-- Defining equation `sinc(δ_ub,2)^2 = eepaThreshold2RHS γ₂ r₂Bar` when the threshold lies in
`[0, 1]`. -/
theorem sinc_sq_eepaDeltaUB2 {γ₂ r₂Bar : ℝ} (h0 : 0 ≤ eepaThreshold2RHS γ₂ r₂Bar)
    (h1 : eepaThreshold2RHS γ₂ r₂Bar ≤ 1) :
    Real.sinc (eepaDeltaUB2 γ₂ r₂Bar) ^ 2 = eepaThreshold2RHS γ₂ r₂Bar := by
  have hspec := (exists_sinc_sq_eq_Icc
    (le_max_left (0 : ℝ) (min (1 : ℝ) (eepaThreshold2RHS γ₂ r₂Bar)))
    (max_le zero_le_one (min_le_left (1 : ℝ) (eepaThreshold2RHS γ₂ r₂Bar)))).choose_spec.2
  have hy : max (0 : ℝ) (min (1 : ℝ) (eepaThreshold2RHS γ₂ r₂Bar)) =
      eepaThreshold2RHS γ₂ r₂Bar := by
    rw [min_eq_right h1, max_eq_right h0]
  exact hspec.trans hy

private lemma delta_le_of_sinc_sq_eq {u δ : ℝ} (hu : u ∈ Set.Icc 0 π) (hδ : δ ∈ Set.Icc 0 π)
    {rhs : ℝ} (hsq_eq : Real.sinc u ^ 2 = rhs) :
    δ ≤ u ↔ rhs ≤ Real.sinc δ ^ 2 := by
  have hs_δ : 0 ≤ Real.sinc δ :=
    Real.sinc_nonneg_of_abs_le_pi (abs_le.mpr ⟨by linarith [hδ.1, pi_pos], hδ.2⟩)
  have hs_u : 0 ≤ Real.sinc u :=
    Real.sinc_nonneg_of_abs_le_pi (abs_le.mpr ⟨by linarith [hu.1, pi_pos], hu.2⟩)
  rw [← hsq_eq]
  have hsq : Real.sinc u ^ 2 ≤ Real.sinc δ ^ 2 ↔ Real.sinc u ≤ Real.sinc δ := by
    constructor
    · intro h
      nlinarith
    · intro h
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hs_u, abs_of_nonneg hs_δ])
  rw [hsq]
  exact (Real.strictAntiOn_sinc_Icc.le_iff_ge hu hδ).symm

/-- Angular equivalence `δ ≤ δ_ub,1 ↔ eepaThreshold1RHS ≤ sinc(δ)^2`. -/
theorem delta_le_eepaDeltaUB1_iff {γ₁ γ₂ r₁Bar δ : ℝ} (hδ : δ ∈ Set.Icc 0 π)
    (h0 : 0 ≤ eepaThreshold1RHS γ₁ γ₂ r₁Bar) (h1 : eepaThreshold1RHS γ₁ γ₂ r₁Bar ≤ 1) :
    δ ≤ eepaDeltaUB1 γ₁ γ₂ r₁Bar ↔ eepaThreshold1RHS γ₁ γ₂ r₁Bar ≤ Real.sinc δ ^ 2 :=
  delta_le_of_sinc_sq_eq (eepaDeltaUB1_mem_Icc γ₁ γ₂ r₁Bar) hδ (sinc_sq_eepaDeltaUB1 h0 h1)

/-- Angular equivalence `δ ≤ δ_ub,2 ↔ eepaThreshold2RHS ≤ sinc(δ)^2`. -/
theorem delta_le_eepaDeltaUB2_iff {γ₂ r₂Bar δ : ℝ} (hδ : δ ∈ Set.Icc 0 π)
    (h0 : 0 ≤ eepaThreshold2RHS γ₂ r₂Bar) (h1 : eepaThreshold2RHS γ₂ r₂Bar ≤ 1) :
    δ ≤ eepaDeltaUB2 γ₂ r₂Bar ↔ eepaThreshold2RHS γ₂ r₂Bar ≤ Real.sinc δ ^ 2 :=
  delta_le_of_sinc_sq_eq (eepaDeltaUB2_mem_Icc γ₂ r₂Bar) hδ (sinc_sq_eepaDeltaUB2 h0 h1)

/-- Angular equivalence `δ ≤ δ_ub^EEPA ↔ max eepaThreshold1RHS eepaThreshold2RHS ≤ sinc(δ)^2`
(`\eqref{eqn:delubeepa}`). -/
theorem delta_le_eepaDeltaUB_iff {γ₁ γ₂ r₁Bar r₂Bar δ : ℝ} (hδ : δ ∈ Set.Icc 0 π)
    (h10 : 0 ≤ eepaThreshold1RHS γ₁ γ₂ r₁Bar) (h11 : eepaThreshold1RHS γ₁ γ₂ r₁Bar ≤ 1)
    (h20 : 0 ≤ eepaThreshold2RHS γ₂ r₂Bar) (h21 : eepaThreshold2RHS γ₂ r₂Bar ≤ 1) :
    δ ≤ eepaDeltaUB γ₁ γ₂ r₁Bar r₂Bar ↔
      max (eepaThreshold1RHS γ₁ γ₂ r₁Bar) (eepaThreshold2RHS γ₂ r₂Bar) ≤ Real.sinc δ ^ 2 := by
  rw [eepaDeltaUB_def, le_min_iff, max_le_iff,
    delta_le_eepaDeltaUB1_iff hδ h10 h11, delta_le_eepaDeltaUB2_iff hδ h20 h21]

/-- Sufficient EEPA feasibility theorem (`\eqref{eqn:delubeepa}`): when `δ ≤ eepaDeltaUB`, the
full-power pair `(1, 1)` is feasible. -/
theorem isFeasiblePowerAlloc_one_one_of_le_eepaDeltaUB {γ₁ γ₂ δ r₁Bar r₂Bar : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hs : 0 < Real.sinc δ ^ 2)
    (hr₁ : 0 < r₁Bar) (hr₂ : 0 ≤ r₂Bar) (hδ : δ ∈ Set.Icc 0 π)
    (hkap : mpaKappa γ₁ γ₂ r₁Bar < 1)
    (h10 : 0 < eepaThreshold1RHS γ₁ γ₂ r₁Bar) (h11 : eepaThreshold1RHS γ₁ γ₂ r₁Bar ≤ 1)
    (h20 : 0 < eepaThreshold2RHS γ₂ r₂Bar) (h21 : eepaThreshold2RHS γ₂ r₂Bar ≤ 1)
    (hle : δ ≤ eepaDeltaUB γ₁ γ₂ r₁Bar r₂Bar) :
    IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar 1 1 := by
  have hmax := (delta_le_eepaDeltaUB_iff hδ h10.le h11 h20.le h21).mp hle
  have ht1 : eepaThreshold1RHS γ₁ γ₂ r₁Bar ≤ Real.sinc δ ^ 2 := (le_max_left _ _).trans hmax
  have ht2 : eepaThreshold2RHS γ₂ r₂Bar ≤ Real.sinc δ ^ 2 := (le_max_right _ _).trans hmax
  have hwc : 1 * mpaKappa γ₁ γ₂ r₁Bar + mpaEta γ₁ δ r₁Bar ≤ 1 := by
    rw [one_mul, ← alpha1WorstCaseLB_def]
    exact (alpha1WorstCaseLB_le_one_iff hγ₁ hs hr₁ hkap).mpr ht1
  have hlb : alpha2LB γ₂ δ r₂Bar ≤ 1 := (alpha2LB_le_one_iff hγ₂ hs).mpr ht2
  exact (isFeasiblePowerAlloc_iff_bounds hγ₁ hγ₂ hs hr₁ hr₂).mpr ⟨le_rfl, le_rfl, hlb, hwc⟩

/-! ### 2. Strict Pseudoconcavity and Strict Quasiconcavity of `eeNOMA` -/

/-- Directional derivative of `eeNOMA γ₁ γ₂ δ` at `(α₁, α₂)` along `(v₁, v₂)` at `t = 0`. -/
def eeNOMADirDeriv (γ₁ γ₂ δ α₁ α₂ v₁ v₂ : ℝ) : ℝ :=
  let s := Real.sinc δ ^ 2
  let a0 := 1 + (α₁ * γ₁ + α₂ * γ₂) * s
  let a1 := (v₁ * γ₁ + v₂ * γ₂) * s
  let s0 := α₁ + α₂
  let s1 := v₁ + v₂
  ((a1 / (a0 * Real.log 2)) * s0 - Real.logb 2 a0 * s1) / s0 ^ 2

/-- Definitional equality for `eeNOMADirDeriv`. -/
theorem eeNOMADirDeriv_def (γ₁ γ₂ δ α₁ α₂ v₁ v₂ : ℝ) :
    eeNOMADirDeriv γ₁ γ₂ δ α₁ α₂ v₁ v₂ =
      (((v₁ * γ₁ + v₂ * γ₂) * Real.sinc δ ^ 2 /
          ((1 + (α₁ * γ₁ + α₂ * γ₂) * Real.sinc δ ^ 2) * Real.log 2)) * (α₁ + α₂) -
        Real.logb 2 (1 + (α₁ * γ₁ + α₂ * γ₂) * Real.sinc δ ^ 2) * (v₁ + v₂)) /
        (α₁ + α₂) ^ 2 := by
  rfl

/-- Derivative at `t = 0` of `t ↦ eeNOMA γ₁ γ₂ δ (α₁ + t * v₁) (α₂ + t * v₂)`. -/
theorem hasDerivAt_eeNOMA_line {γ₁ γ₂ δ α₁ α₂ v₁ v₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα : 0 < α₁ + α₂) :
    HasDerivAt
      (fun t : ℝ ↦
        Real.logb 2 (1 + ((α₁ + t * v₁) * γ₁ + (α₂ + t * v₂) * γ₂) * Real.sinc δ ^ 2) /
          ((α₁ + t * v₁) + (α₂ + t * v₂)))
      (eeNOMADirDeriv γ₁ γ₂ δ α₁ α₂ v₁ v₂) 0 := by
  set s := Real.sinc δ ^ 2
  set a0 := 1 + (α₁ * γ₁ + α₂ * γ₂) * s
  set a1 := (v₁ * γ₁ + v₂ * γ₂) * s
  set s0 := α₁ + α₂
  set s1 := v₁ + v₂
  have hs_nn : 0 ≤ s := sq_nonneg _
  have ha0 : 0 < a0 := by positivity
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have haffA : HasDerivAt (fun t : ℝ ↦ a0 + t * a1) a1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a1).const_add a0
  have hlogA : HasDerivAt (fun t : ℝ ↦ Real.log (a0 + t * a1)) (a1 / a0) 0 := by
    have hcomp := (Real.hasDerivAt_log (by simpa using ha0.ne')).comp (0 : ℝ) haffA
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hcomp
  have hlogbA : HasDerivAt (fun t : ℝ ↦ Real.logb 2 (a0 + t * a1)) (a1 / (a0 * Real.log 2)) 0 := by
    have hdiv := hlogA.div_const (Real.log 2)
    have hrew : (fun t : ℝ ↦ Real.log (a0 + t * a1) / Real.log 2) =
        fun t : ℝ ↦ Real.logb 2 (a0 + t * a1) := by
      ext t
      rw [Real.logb]
    rw [hrew, div_div] at hdiv
    exact hdiv
  have haffS : HasDerivAt (fun t : ℝ ↦ s0 + t * s1) s1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s1).const_add s0
  have hquot :
      HasDerivAt (fun t : ℝ ↦ Real.logb 2 (a0 + t * a1) / (s0 + t * s1))
        ((a1 / (a0 * Real.log 2) * (s0 + 0 * s1) - Real.logb 2 (a0 + 0 * a1) * s1) /
          (s0 + 0 * s1) ^ 2) 0 :=
    hlogbA.div haffS (by simpa using hα.ne')
  have hfun : (fun t : ℝ ↦ Real.logb 2 (a0 + t * a1) / (s0 + t * s1)) =
      fun t : ℝ ↦
        Real.logb 2 (1 + ((α₁ + t * v₁) * γ₁ + (α₂ + t * v₂) * γ₂) * Real.sinc δ ^ 2) /
          ((α₁ + t * v₁) + (α₂ + t * v₂)) := by
    ext t
    congr 1
    · congr 1
      dsimp only [a0, a1, s]
      ring
    · dsimp only [s0, s1]
      ring
  rw [hfun] at hquot
  simpa [eeNOMADirDeriv_def, a0, a1, s0, s1, s] using hquot

/-- Directional strict pseudoconcavity of `eeNOMA` (`\cite{prop6}`): for distinct points
`(α₁, α₂) ≠ (β₁, β₂)` in the nonnegative quadrant minus the origin with distinct user CSIs
`γ₁ ≠ γ₂` and `0 < sinc(δ)^2`, if the directional derivative along `(β₁ - α₁, β₂ - α₂)` is
nonpositive, then `eeNOMA γ₁ γ₂ δ β₁ β₂ < eeNOMA γ₁ γ₂ δ α₁ α₂`. -/
theorem eeNOMA_strictPseudoconcave {γ₁ γ₂ δ α₁ α₂ β₁ β₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hγ : γ₁ ≠ γ₂) (hs : 0 < Real.sinc δ ^ 2) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα : 0 < α₁ + α₂)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ : 0 < β₁ + β₂) (hne : (α₁, α₂) ≠ (β₁, β₂))
    (hdir : eeNOMADirDeriv γ₁ γ₂ δ α₁ α₂ (β₁ - α₁) (β₂ - α₂) ≤ 0) :
    eeNOMA γ₁ γ₂ δ β₁ β₂ < eeNOMA γ₁ γ₂ δ α₁ α₂ := by
  set s := Real.sinc δ ^ 2
  set a0 := 1 + (α₁ * γ₁ + α₂ * γ₂) * s
  set a1 := ((β₁ - α₁) * γ₁ + (β₂ - α₂) * γ₂) * s
  set b0 := 1 + (β₁ * γ₁ + β₂ * γ₂) * s
  set s0 := α₁ + α₂
  set s1 := (β₁ - α₁) + (β₂ - α₂)
  set t0 := β₁ + β₂
  have hb0_eq : b0 = a0 + a1 := by
    dsimp only [b0, a0, a1]
    ring
  have ht0_eq : t0 = s0 + s1 := by
    dsimp only [t0, s0, s1]
    ring
  have ha0_gt1 : 1 < a0 := by
    have hsig : 0 < α₁ * γ₁ + α₂ * γ₂ := by
      rcases eq_or_lt_of_le hα₁ with rfl | h1
      · have h2 : 0 < α₂ := by linarith
        positivity
      · positivity
    have hprod : 0 < (α₁ * γ₁ + α₂ * γ₂) * s := mul_pos hsig hs
    dsimp only [a0]
    linarith
  have ha0 : 0 < a0 := zero_lt_one.trans ha0_gt1
  have hb0 : 0 < b0 := by positivity
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hN0_pos : 0 < Real.logb 2 a0 := Real.logb_pos one_lt_two ha0_gt1
  have hs0_sq : 0 < s0 ^ 2 := sq_pos_of_pos hα
  rw [eeNOMADirDeriv_def] at hdir
  have hnum_le : (a1 / (a0 * Real.log 2)) * s0 - Real.logb 2 a0 * s1 ≤ 0 := by
    have h2 : (((a1 / (a0 * Real.log 2)) * s0 - Real.logb 2 a0 * s1) / s0 ^ 2) * s0 ^ 2 ≤
        0 * s0 ^ 2 := mul_le_mul_of_nonneg_right hdir hs0_sq.le
    rwa [div_mul_cancel₀ _ hs0_sq.ne', zero_mul] at h2
  have hkey : Real.logb 2 b0 * s0 < Real.logb 2 a0 * t0 := by
    rcases eq_or_ne a1 0 with ha1 | ha1
    · have hb0_a0 : b0 = a0 := by rw [hb0_eq, ha1, add_zero]
      have hs1_nn : 0 ≤ s1 := by
        have h1 : 0 ≤ Real.logb 2 a0 * s1 := by
          rw [ha1, zero_div, zero_mul, zero_sub, neg_nonpos] at hnum_le
          exact hnum_le
        exact nonneg_of_mul_nonneg_right h1 hN0_pos
      have hs1_ne : s1 ≠ 0 := by
        intro hs1_zero
        have hdiff : β₁ - α₁ = -(β₂ - α₂) := by
          dsimp only [s1] at hs1_zero
          linarith
        have hmul0 : (β₂ - α₂) * (γ₂ - γ₁) * s = 0 := by
          calc
            (β₂ - α₂) * (γ₂ - γ₁) * s = a1 := by
              dsimp only [a1]
              rw [hdiff]
              ring
            _ = 0 := ha1
        have h2 : β₂ - α₂ = 0 := by
          have h12 : (β₂ - α₂) * (γ₂ - γ₁) = 0 :=
            (mul_eq_zero.mp hmul0).resolve_right hs.ne'
          exact (mul_eq_zero.mp h12).resolve_right (sub_ne_zero.mpr hγ.symm)
        have h1 : β₁ - α₁ = 0 := by rw [hdiff, h2, neg_zero]
        exact hne (Prod.ext (by linarith) (by linarith))
      have hs1_pos : 0 < s1 := lt_of_le_of_ne hs1_nn hs1_ne.symm
      rw [hb0_a0, ht0_eq, mul_add]
      nlinarith
    · have hratio_pos : 0 < b0 / a0 := div_pos hb0 ha0
      have hratio_ne : b0 / a0 ≠ 1 := by
        rw [ne_eq, div_eq_one_iff_eq ha0.ne', hb0_eq]
        intro heq
        apply ha1
        linarith
      have hlog_lt : Real.log (b0 / a0) < b0 / a0 - 1 :=
        Real.log_lt_sub_one_of_pos hratio_pos hratio_ne
      have hratio_sub : b0 / a0 - 1 = a1 / a0 := by
        rw [hb0_eq]
        field_simp [ha0.ne']
        ring
      rw [Real.log_div hb0.ne' ha0.ne', hratio_sub] at hlog_lt
      have hlogb_lt : Real.logb 2 b0 < Real.logb 2 a0 + a1 / (a0 * Real.log 2) := by
        rw [Real.logb, Real.logb, ← div_div, ← add_div]
        exact div_lt_div_of_pos_right (by linarith) hlog2
      have hmul_lt : Real.logb 2 b0 * s0 < (Real.logb 2 a0 + a1 / (a0 * Real.log 2)) * s0 :=
        mul_lt_mul_of_pos_right hlogb_lt hα
      rw [ht0_eq]
      linarith
  rw [eeNOMA_def, eeNOMA_def, asrNOMA_eq_logb hγ₁.le hγ₂.le hβ₁ hβ₂,
    asrNOMA_eq_logb hγ₁.le hγ₂.le hα₁ hα₂, div_lt_div_iff₀ hβ hα]
  exact hkey

/-- Strict quasiconcavity of `eeNOMA` on `{p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1 + p.2}` when
`0 < γ₁`, `0 < γ₂`, `γ₁ ≠ γ₂`, and `0 < sinc(δ)^2`. -/
theorem strictQuasiconcaveOn_eeNOMA {γ₁ γ₂ δ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hγ : γ₁ ≠ γ₂) (hs : 0 < Real.sinc δ ^ 2) :
    Convex.StrictQuasiconcaveOn ℝ
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1 + p.2}
      (fun p ↦ eeNOMA γ₁ γ₂ δ p.1 p.2) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  · refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    have hsum : a * x.1 + b * y.1 + (a * x.2 + b * y.2) =
        a * (x.1 + x.2) + b * (y.1 + y.2) := by ring
    rw [hsum]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      nlinarith [hy.2.2]
    · have hax : 0 < a * (x.1 + x.2) := mul_pos ha_pos hx.2.2
      have hby : 0 ≤ b * (y.1 + y.2) := mul_nonneg hb hy.2.2.le
      linarith
  · set z : ℝ × ℝ := a • x + b • y
    have hz1 : 0 ≤ z.1 := add_nonneg (mul_nonneg ha.le hx.1) (mul_nonneg hb.le hy.1)
    have hz2 : 0 ≤ z.2 := add_nonneg (mul_nonneg ha.le hx.2.1) (mul_nonneg hb.le hy.2.1)
    have hz_sum : 0 < z.1 + z.2 := by
      simp only [z, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      have hsum : a * x.1 + b * y.1 + (a * x.2 + b * y.2) =
          a * (x.1 + x.2) + b * (y.1 + y.2) := by ring
      rw [hsum]
      nlinarith [hx.2.2, hy.2.2]
    have hzx : z ≠ x := by
      intro heq
      have h1 : b * (y.1 - x.1) = 0 := by
        have hfst := congrArg Prod.fst heq
        simp only [z, Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hfst
        linear_combination hfst - x.1 * hab
      have h2 : b * (y.2 - x.2) = 0 := by
        have hsnd := congrArg Prod.snd heq
        simp only [z, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hsnd
        linear_combination hsnd - x.2 * hab
      have hy1 : y.1 = x.1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hb.ne')
      have hy2 : y.2 = x.2 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hb.ne')
      exact hxy (Prod.ext hy1.symm hy2.symm)
    have hzy : z ≠ y := by
      intro heq
      have h1 : a * (x.1 - y.1) = 0 := by
        have hfst := congrArg Prod.fst heq
        simp only [z, Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hfst
        linear_combination hfst - y.1 * hab
      have h2 : a * (x.2 - y.2) = 0 := by
        have hsnd := congrArg Prod.snd heq
        simp only [z, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hsnd
        linear_combination hsnd - y.2 * hab
      have hx1 : x.1 = y.1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ha.ne')
      have hx2 : x.2 = y.2 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ha.ne')
      exact hxy (Prod.ext hx1 hx2)
    set d := eeNOMADirDeriv γ₁ γ₂ δ z.1 z.2 (y.1 - z.1) (y.2 - z.2)
    rcases le_or_gt d 0 with hd | hd
    · exact Or.inr (eeNOMA_strictPseudoconcave hγ₁ hγ₂ hγ hs hz1 hz2 hz_sum
        hy.1 hy.2.1 hy.2.2 hzy hd)
    · have hv1 : x.1 - z.1 = -(b / a) * (y.1 - z.1) := by
        have hz_fst : z.1 = a * x.1 + b * y.1 := rfl
        rw [hz_fst]
        field_simp [ha.ne']
        nlinarith
      have hv2 : x.2 - z.2 = -(b / a) * (y.2 - z.2) := by
        have hz_snd : z.2 = a * x.2 + b * y.2 := rfl
        rw [hz_snd]
        field_simp [ha.ne']
        nlinarith
      have hdir_x : eeNOMADirDeriv γ₁ γ₂ δ z.1 z.2 (x.1 - z.1) (x.2 - z.2) = -(b / a) * d := by
        change eeNOMADirDeriv γ₁ γ₂ δ z.1 z.2 (x.1 - z.1) (x.2 - z.2) =
          -(b / a) * eeNOMADirDeriv γ₁ γ₂ δ z.1 z.2 (y.1 - z.1) (y.2 - z.2)
        rw [eeNOMADirDeriv_def, eeNOMADirDeriv_def, hv1, hv2]
        ring
      have hba : 0 < b / a := div_pos hb ha
      have hdir_x_le : eeNOMADirDeriv γ₁ γ₂ δ z.1 z.2 (x.1 - z.1) (x.2 - z.2) ≤ 0 := by
        rw [hdir_x]
        nlinarith
      exact Or.inl (eeNOMA_strictPseudoconcave hγ₁ hγ₂ hγ hs hz1 hz2 hz_sum
        hx.1 hx.2.1 hx.2.2 hzx hdir_x_le)

/-! ### 3. Feasible Set Geometry, Existence & Uniqueness, Boundary, and Dinkelbach -/

/-- Set of feasible power allocation pairs `(α₁, α₂)` for `\eqref{prob:eepa}`. -/
def feasibleSet (γ₁ γ₂ δ r₁Bar r₂Bar : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar p.1 p.2}

/-- Definitional equality for `feasibleSet`. -/
theorem feasibleSet_def (γ₁ γ₂ δ r₁Bar r₂Bar : ℝ) :
    feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar =
      {p : ℝ × ℝ | IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar p.1 p.2} := by
  rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp]
theorem mem_feasibleSet (γ₁ γ₂ δ r₁Bar r₂Bar : ℝ) (p : ℝ × ℝ) :
    p ∈ feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar ↔
      IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar p.1 p.2 :=
  Iff.rfl

/-- Compactness of `feasibleSet` when `0 ≤ γ₁` and `0 ≤ γ₂`. -/
theorem isCompact_feasibleSet {γ₁ γ₂ δ r₁Bar r₂Bar : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    IsCompact (feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar) := by
  let box : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hcont1 : ContinuousOn (fun p : ℝ × ℝ ↦ rateNOMA1 γ₁ γ₂ δ p.1 p.2) box := by
    simp only [rateNOMA1_def, sinrNOMA1_def, Real.logb]
    have hs : 0 ≤ Real.sinc δ ^ 2 := sq_nonneg _
    have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * γ₁ * Real.sinc δ ^ 2) box := by
      fun_prop
    have hden : ContinuousOn (fun p : ℝ × ℝ ↦ 1 + p.2 * γ₂ * Real.sinc δ ^ 2) box := by
      fun_prop
    have hden_ne : ∀ p ∈ box, 1 + p.2 * γ₂ * Real.sinc δ ^ 2 ≠ 0 := by
      intro p hp
      have hp2 : 0 ≤ p.2 := hp.2.1
      positivity
    have hdiv : ContinuousOn
        (fun p : ℝ × ℝ ↦ 1 + (p.1 * γ₁ * Real.sinc δ ^ 2) / (1 + p.2 * γ₂ * Real.sinc δ ^ 2))
        box :=
      ContinuousOn.add continuousOn_const (hnum.div hden hden_ne)
    have hdiv_ne : ∀ p ∈ box,
        1 + (p.1 * γ₁ * Real.sinc δ ^ 2) / (1 + p.2 * γ₂ * Real.sinc δ ^ 2) ≠ 0 := by
      intro p hp
      have hp1 : 0 ≤ p.1 := hp.1.1
      have hp2 : 0 ≤ p.2 := hp.2.1
      have hden_pos : 0 < 1 + p.2 * γ₂ * Real.sinc δ ^ 2 := by positivity
      have hnum_nn : 0 ≤ p.1 * γ₁ * Real.sinc δ ^ 2 :=
        mul_nonneg (mul_nonneg hp1 hγ₁) hs
      have hdiv_nn : 0 ≤ (p.1 * γ₁ * Real.sinc δ ^ 2) / (1 + p.2 * γ₂ * Real.sinc δ ^ 2) :=
        div_nonneg hnum_nn hden_pos.le
      linarith
    exact (hdiv.log hdiv_ne).div_const (Real.log 2)
  have hcont2 : ContinuousOn (fun p : ℝ × ℝ ↦ rateNOMA2 γ₂ δ p.2) box := by
    simp only [rateNOMA2_def, sinrNOMA2_def, Real.logb]
    have hs : 0 ≤ Real.sinc δ ^ 2 := sq_nonneg _
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ 1 + p.2 * γ₂ * Real.sinc δ ^ 2) box := by
      fun_prop
    have h1_ne : ∀ p ∈ box, 1 + p.2 * γ₂ * Real.sinc δ ^ 2 ≠ 0 := by
      intro p hp
      have hp2 : 0 ≤ p.2 := hp.2.1
      positivity
    exact (h1.log h1_ne).div_const (Real.log 2)
  have hcl1 : IsClosed (box ∩ {p : ℝ × ℝ | r₁Bar ≤ rateNOMA1 γ₁ γ₂ δ p.1 p.2}) :=
    hcont1.preimage_isClosed_of_isClosed hbox.isClosed isClosed_Ici
  have hcl2 : IsClosed (box ∩ {p : ℝ × ℝ | r₂Bar ≤ rateNOMA2 γ₂ δ p.2}) :=
    hcont2.preimage_isClosed_of_isClosed hbox.isClosed isClosed_Ici
  have heq : feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar =
      (box ∩ {p : ℝ × ℝ | r₁Bar ≤ rateNOMA1 γ₁ γ₂ δ p.1 p.2}) ∩
        (box ∩ {p : ℝ × ℝ | r₂Bar ≤ rateNOMA2 γ₂ δ p.2}) := by
    ext p
    simp only [mem_feasibleSet, isFeasiblePowerAlloc_iff, Set.mem_inter_iff, box,
      Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact hbox.of_isClosed_subset (hcl1.inter hcl2)
    (fun p hp ↦ hp.1.1)

/-- Convexity of `feasibleSet` under positive user CSIs and positive strong-user target rate. -/
theorem convex_feasibleSet {γ₁ γ₂ δ r₁Bar r₂Bar : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) (hr₂ : 0 ≤ r₂Bar) :
    Convex ℝ (feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar) := by
  intro x hx y hy a b ha hb hab
  rw [mem_feasibleSet, isFeasiblePowerAlloc_iff_bounds hγ₁ hγ₂ hs hr₁ hr₂] at hx hy ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have hkap : 0 ≤ mpaKappa γ₁ γ₂ r₁Bar := by
    have hpow₁ : 0 ≤ (2 : ℝ) ^ r₁Bar - 1 := sub_nonneg.mpr (one_le_rpow one_le_two hr₁.le)
    rw [mpaKappa_def]
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [hx.1, hy.1]
  · nlinarith [hx.2.1, hy.2.1]
  · nlinarith [hx.2.2.1, hy.2.2.1]
  · have hlin1 : a * (x.2 * mpaKappa γ₁ γ₂ r₁Bar + mpaEta γ₁ δ r₁Bar) ≤ a * x.1 :=
      mul_le_mul_of_nonneg_left hx.2.2.2 ha
    have hlin2 : b * (y.2 * mpaKappa γ₁ γ₂ r₁Bar + mpaEta γ₁ δ r₁Bar) ≤ b * y.1 :=
      mul_le_mul_of_nonneg_left hy.2.2.2 hb
    have hcomb : (a + b) * mpaEta γ₁ δ r₁Bar = mpaEta γ₁ δ r₁Bar := by rw [hab, one_mul]
    nlinarith

/-- Strict quasiconcavity of `eeNOMA` restricted to `feasibleSet`. -/
theorem strictQuasiconcaveOn_eeNOMA_feasible {γ₁ γ₂ δ r₁Bar r₂Bar : ℝ} (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) (hγ : γ₁ ≠ γ₂) (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) (hr₂ : 0 ≤ r₂Bar) :
    Convex.StrictQuasiconcaveOn ℝ (feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar)
      (fun p ↦ eeNOMA γ₁ γ₂ δ p.1 p.2) := by
  refine (strictQuasiconcaveOn_eeNOMA hγ₁ hγ₂ hγ hs).mono ?_
    (convex_feasibleSet hγ₁ hγ₂ hs hr₁ hr₂)
  intro p hp
  rcases (isFeasiblePowerAlloc_iff_bounds hγ₁ hγ₂ hs hr₁ hr₂).mp hp with
    ⟨_, _, hlb, hlin⟩
  have hpow₁ : 0 < (2 : ℝ) ^ r₁Bar - 1 := sub_pos.mpr (one_lt_rpow one_lt_two hr₁)
  have hpow₂ : 0 ≤ (2 : ℝ) ^ r₂Bar - 1 := sub_nonneg.mpr (one_le_rpow one_le_two hr₂)
  have heta : 0 < mpaEta γ₁ δ r₁Bar := by rw [mpaEta_def]; positivity
  have hkap : 0 ≤ mpaKappa γ₁ γ₂ r₁Bar := by rw [mpaKappa_def]; positivity
  have hlb_nn : 0 ≤ alpha2LB γ₂ δ r₂Bar := by rw [alpha2LB_def]; positivity
  have hp2 : 0 ≤ p.2 := hlb_nn.trans hlb
  have hp1 : 0 < p.1 := by nlinarith
  exact ⟨hp1.le, hp2, by linarith⟩

/-- Continuity of `eeNOMA` on `feasibleSet` under positive strong-user target rate. -/
theorem continuousOn_eeNOMA_feasible {γ₁ γ₂ δ r₁Bar r₂Bar : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) (hr₂ : 0 ≤ r₂Bar) :
    ContinuousOn (fun p : ℝ × ℝ ↦ eeNOMA γ₁ γ₂ δ p.1 p.2) (feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar) := by
  have hsub : feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar ⊆
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1 + p.2} := by
    intro p hp
    rcases (isFeasiblePowerAlloc_iff_bounds hγ₁ hγ₂ hs hr₁ hr₂).mp hp with ⟨_, _, hlb, hlin⟩
    have hpow₁ : 0 < (2 : ℝ) ^ r₁Bar - 1 := sub_pos.mpr (one_lt_rpow one_lt_two hr₁)
    have hpow₂ : 0 ≤ (2 : ℝ) ^ r₂Bar - 1 := sub_nonneg.mpr (one_le_rpow one_le_two hr₂)
    have heta : 0 < mpaEta γ₁ δ r₁Bar := by rw [mpaEta_def]; positivity
    have hkap : 0 ≤ mpaKappa γ₁ γ₂ r₁Bar := by rw [mpaKappa_def]; positivity
    have hlb_nn : 0 ≤ alpha2LB γ₂ δ r₂Bar := by rw [alpha2LB_def]; positivity
    have hp2 : 0 ≤ p.2 := hlb_nn.trans hlb
    have hp1 : 0 < p.1 := by nlinarith
    exact ⟨hp1.le, hp2, by linarith⟩
  have hcongr : Set.EqOn (fun p : ℝ × ℝ ↦ eeNOMA γ₁ γ₂ δ p.1 p.2)
      (fun p : ℝ × ℝ ↦
        Real.log (1 + (p.1 * γ₁ + p.2 * γ₂) * Real.sinc δ ^ 2) / Real.log 2 / (p.1 + p.2))
      (feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar) := by
    intro p hp
    have hp' := hsub hp
    dsimp only
    rw [eeNOMA_def, asrNOMA_eq_logb hγ₁.le hγ₂.le hp'.1 hp'.2.1, Real.logb]
  refine ContinuousOn.congr ?_ hcongr
  have harg_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ 1 + (p.1 * γ₁ + p.2 * γ₂) * Real.sinc δ ^ 2)
      (feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar) := by
    fun_prop
  have harg_ne : ∀ p ∈ feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar,
      1 + (p.1 * γ₁ + p.2 * γ₂) * Real.sinc δ ^ 2 ≠ 0 := by
    intro p hp
    have hp' := hsub hp
    have hp1 : 0 ≤ p.1 := hp'.1
    have hp2 : 0 ≤ p.2 := hp'.2.1
    have hs_nn : 0 ≤ Real.sinc δ ^ 2 := sq_nonneg _
    positivity
  have hnum : ContinuousOn (fun p : ℝ × ℝ ↦
      Real.log (1 + (p.1 * γ₁ + p.2 * γ₂) * Real.sinc δ ^ 2) / Real.log 2)
      (feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar) :=
    (harg_cont.log harg_ne).div_const (Real.log 2)
  exact hnum.div (continuous_fst.add continuous_snd).continuousOn
    (fun p hp ↦ (hsub hp).2.2.ne')

/-- Existence and uniqueness of the EEPA optimal power allocation (`\eqref{prob:eepa}`): whenever
`0 < γ₁`, `0 < γ₂`, `γ₁ ≠ γ₂`, `0 < sinc(δ)^2`, `0 < r₁Bar`, `0 ≤ r₂Bar`, `α₂^lb ≤ α₂^ub`,
and `α₂^lb ≤ 1`, there exists a unique feasible power allocation `(α₁*, α₂*)` maximizing `eeNOMA`
on `feasibleSet`. -/
theorem existsUnique_isMaxOn_eeNOMA {γ₁ γ₂ δ r₁Bar r₂Bar : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hγ : γ₁ ≠ γ₂) (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) (hr₂ : 0 ≤ r₂Bar)
    (hlb_ub : alpha2LB γ₂ δ r₂Bar ≤ alpha2UB γ₁ γ₂ δ r₁Bar)
    (hlb_one : alpha2LB γ₂ δ r₂Bar ≤ 1) :
    ∃! p ∈ feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar,
      IsMaxOn (fun p : ℝ × ℝ ↦ eeNOMA γ₁ γ₂ δ p.1 p.2) (feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar) p := by
  have hne : (feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar).Nonempty :=
    ⟨(alpha1MPA, alpha2MPA γ₁ γ₂ δ r₁Bar),
      isFeasiblePowerAlloc_mpa hγ₁ hγ₂ hs hr₁ hr₂ hlb_ub hlb_one⟩
  obtain ⟨p₀, hp₀, hmax₀⟩ := (isCompact_feasibleSet hγ₁.le hγ₂.le).exists_isMaxOn hne
    (continuousOn_eeNOMA_feasible hγ₁ hγ₂ hs hr₁ hr₂)
  exact (strictQuasiconcaveOn_eeNOMA_feasible hγ₁ hγ₂ hγ hs hr₁ hr₂).existsUnique_isMaxOn_of_isMaxOn
    hp₀ hmax₀

/-- Optimal EEPA power allocation pair `(α₁^EEPA, α₂^EEPA)` solving `\eqref{prob:eepa}` (falling
back to the MPA pair outside the feasible regime). -/
def eepaPair (γ₁ γ₂ δ r₁Bar r₂Bar : ℝ) : ℝ × ℝ := by
  classical
  exact if h : ∃! p ∈ feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar,
      IsMaxOn (fun p : ℝ × ℝ ↦ eeNOMA γ₁ γ₂ δ p.1 p.2)
        (feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar) p then
    h.choose
  else
    (alpha1MPA, alpha2MPA γ₁ γ₂ δ r₁Bar)

/-- Strong-user EEPA power allocation factor `α₁^EEPA`. -/
def alpha1EEPA (γ₁ γ₂ δ r₁Bar r₂Bar : ℝ) : ℝ :=
  (eepaPair γ₁ γ₂ δ r₁Bar r₂Bar).1

/-- Weak-user EEPA power allocation factor `α₂^EEPA`. -/
def alpha2EEPA (γ₁ γ₂ δ r₁Bar r₂Bar : ℝ) : ℝ :=
  (eepaPair γ₁ γ₂ δ r₁Bar r₂Bar).2

/-- Definitional equality for `alpha1EEPA`. -/
theorem alpha1EEPA_def (γ₁ γ₂ δ r₁Bar r₂Bar : ℝ) :
    alpha1EEPA γ₁ γ₂ δ r₁Bar r₂Bar = (eepaPair γ₁ γ₂ δ r₁Bar r₂Bar).1 := by
  rfl

/-- Definitional equality for `alpha2EEPA`. -/
theorem alpha2EEPA_def (γ₁ γ₂ δ r₁Bar r₂Bar : ℝ) :
    alpha2EEPA γ₁ γ₂ δ r₁Bar r₂Bar = (eepaPair γ₁ γ₂ δ r₁Bar r₂Bar).2 := by
  rfl

private theorem eepaPair_spec {γ₁ γ₂ δ r₁Bar r₂Bar : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hγ : γ₁ ≠ γ₂) (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) (hr₂ : 0 ≤ r₂Bar)
    (hlb_ub : alpha2LB γ₂ δ r₂Bar ≤ alpha2UB γ₁ γ₂ δ r₁Bar)
    (hlb_one : alpha2LB γ₂ δ r₂Bar ≤ 1) :
    eepaPair γ₁ γ₂ δ r₁Bar r₂Bar ∈ feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar ∧
      IsMaxOn (fun p : ℝ × ℝ ↦ eeNOMA γ₁ γ₂ δ p.1 p.2)
        (feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar) (eepaPair γ₁ γ₂ δ r₁Bar r₂Bar) := by
  have hex := existsUnique_isMaxOn_eeNOMA hγ₁ hγ₂ hγ hs hr₁ hr₂ hlb_ub hlb_one
  rw [eepaPair, dite_eq_left]
  exact hex.choose_spec.1

/-- Feasibility of `(alpha1EEPA, alpha2EEPA)` in the feasible pairing regime. -/
theorem isFeasiblePowerAlloc_eepa {γ₁ γ₂ δ r₁Bar r₂Bar : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hγ : γ₁ ≠ γ₂) (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) (hr₂ : 0 ≤ r₂Bar)
    (hlb_ub : alpha2LB γ₂ δ r₂Bar ≤ alpha2UB γ₁ γ₂ δ r₁Bar)
    (hlb_one : alpha2LB γ₂ δ r₂Bar ≤ 1) :
    IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar
      (alpha1EEPA γ₁ γ₂ δ r₁Bar r₂Bar) (alpha2EEPA γ₁ γ₂ δ r₁Bar r₂Bar) :=
  (eepaPair_spec hγ₁ hγ₂ hγ hs hr₁ hr₂ hlb_ub hlb_one).1

/-- Global optimality (`IsMaxOn`) of `(alpha1EEPA, alpha2EEPA)` on `feasibleSet`. -/
theorem isMaxOn_eeNOMA_eepa {γ₁ γ₂ δ r₁Bar r₂Bar : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hγ : γ₁ ≠ γ₂) (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) (hr₂ : 0 ≤ r₂Bar)
    (hlb_ub : alpha2LB γ₂ δ r₂Bar ≤ alpha2UB γ₁ γ₂ δ r₁Bar)
    (hlb_one : alpha2LB γ₂ δ r₂Bar ≤ 1) :
    IsMaxOn (fun p : ℝ × ℝ ↦ eeNOMA γ₁ γ₂ δ p.1 p.2)
      (feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar)
      (alpha1EEPA γ₁ γ₂ δ r₁Bar r₂Bar, alpha2EEPA γ₁ γ₂ δ r₁Bar r₂Bar) :=
  (eepaPair_spec hγ₁ hγ₂ hγ hs hr₁ hr₂ hlb_ub hlb_one).2

/-- Strict uniqueness of `(alpha1EEPA, alpha2EEPA)`: every other feasible power allocation
attains strictly smaller energy efficiency. -/
theorem eepa_strict_unique {γ₁ γ₂ δ r₁Bar r₂Bar α₁ α₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hγ : γ₁ ≠ γ₂) (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) (hr₂ : 0 ≤ r₂Bar)
    (hlb_ub : alpha2LB γ₂ δ r₂Bar ≤ alpha2UB γ₁ γ₂ δ r₁Bar)
    (hlb_one : alpha2LB γ₂ δ r₂Bar ≤ 1)
    (hfeas : IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar α₁ α₂)
    (hne : (α₁, α₂) ≠ (alpha1EEPA γ₁ γ₂ δ r₁Bar r₂Bar, alpha2EEPA γ₁ γ₂ δ r₁Bar r₂Bar)) :
    eeNOMA γ₁ γ₂ δ α₁ α₂ <
      eeNOMA γ₁ γ₂ δ (alpha1EEPA γ₁ γ₂ δ r₁Bar r₂Bar) (alpha2EEPA γ₁ γ₂ δ r₁Bar r₂Bar) := by
  have hsqc := strictQuasiconcaveOn_eeNOMA_feasible hγ₁ hγ₂ hγ hs hr₁ hr₂
  have hfeas_opt : (alpha1EEPA γ₁ γ₂ δ r₁Bar r₂Bar, alpha2EEPA γ₁ γ₂ δ r₁Bar r₂Bar) ∈
      feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar :=
    isFeasiblePowerAlloc_eepa hγ₁ hγ₂ hγ hs hr₁ hr₂ hlb_ub hlb_one
  have hmax := isMaxOn_eeNOMA_eepa hγ₁ hγ₂ hγ hs hr₁ hr₂ hlb_ub hlb_one
  exact hsqc.lt_of_isMaxOn hfeas_opt hmax hfeas hne

/-- Upper-right boundary characterization of EEPA: when `γ₂ < γ₁`, at the optimal power
allocation `(α₁^EEPA, α₂^EEPA)` either the weak user transmits at its lower bound
`α₂^EEPA = α₂^lb` or the strong user transmits at full power `α₁^EEPA = 1`. -/
theorem eepa_on_upper_right_boundary {γ₁ γ₂ δ r₁Bar r₂Bar : ℝ} (hγ₂ : 0 < γ₂)
    (hγ : γ₂ < γ₁) (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) (hr₂ : 0 ≤ r₂Bar)
    (hlb_ub : alpha2LB γ₂ δ r₂Bar ≤ alpha2UB γ₁ γ₂ δ r₁Bar)
    (hlb_one : alpha2LB γ₂ δ r₂Bar ≤ 1) :
    alpha2EEPA γ₁ γ₂ δ r₁Bar r₂Bar = alpha2LB γ₂ δ r₂Bar ∨
      alpha1EEPA γ₁ γ₂ δ r₁Bar r₂Bar = 1 := by
  have hγ₁ : 0 < γ₁ := hγ₂.trans hγ
  have hγ_ne : γ₁ ≠ γ₂ := hγ.ne'
  set α₁ := alpha1EEPA γ₁ γ₂ δ r₁Bar r₂Bar
  set α₂ := alpha2EEPA γ₁ γ₂ δ r₁Bar r₂Bar
  have hfeas := isFeasiblePowerAlloc_eepa hγ₁ hγ₂ hγ_ne hs hr₁ hr₂ hlb_ub hlb_one
  rcases (isFeasiblePowerAlloc_iff_bounds hγ₁ hγ₂ hs hr₁ hr₂).mp hfeas with
    ⟨hα₁_le, hα₂_le, hlb_le, hlin⟩
  by_contra hnot
  push Not at hnot
  have hlb_lt : alpha2LB γ₂ δ r₂Bar < α₂ := lt_of_le_of_ne hlb_le hnot.1.symm
  have hα₁_lt : α₁ < 1 := lt_of_le_of_ne hα₁_le hnot.2
  set ε : ℝ := min ((α₂ - alpha2LB γ₂ δ r₂Bar) / 2) ((1 - α₁) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos (sub_pos.mpr hlb_lt)) (half_pos (sub_pos.mpr hα₁_lt))
  have hε_le1 : ε ≤ (α₂ - alpha2LB γ₂ δ r₂Bar) / 2 := min_le_left _ _
  have hε_le2 : ε ≤ (1 - α₁) / 2 := min_le_right _ _
  have hpow₁ : 0 < (2 : ℝ) ^ r₁Bar - 1 := sub_pos.mpr (one_lt_rpow one_lt_two hr₁)
  have hpow₂ : 0 ≤ (2 : ℝ) ^ r₂Bar - 1 := sub_nonneg.mpr (one_le_rpow one_le_two hr₂)
  have hkap_pos : 0 < mpaKappa γ₁ γ₂ r₁Bar := by rw [mpaKappa_def]; positivity
  have heta_pos : 0 < mpaEta γ₁ δ r₁Bar := by rw [mpaEta_def]; positivity
  have hlb_nn : 0 ≤ alpha2LB γ₂ δ r₂Bar := by rw [alpha2LB_def]; positivity
  have hfeas' : (α₁ + ε, α₂ - ε) ∈ feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar := by
    rw [mem_feasibleSet, isFeasiblePowerAlloc_iff_bounds hγ₁ hγ₂ hs hr₁ hr₂]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    nlinarith
  have hmax := isMaxOn_eeNOMA_eepa hγ₁ hγ₂ hγ_ne hs hr₁ hr₂ hlb_ub hlb_one
  have hle_opt : eeNOMA γ₁ γ₂ δ (α₁ + ε) (α₂ - ε) ≤ eeNOMA γ₁ γ₂ δ α₁ α₂ :=
    hmax hfeas'
  have hα₂_pos : 0 < α₂ := hlb_nn.trans_lt hlb_lt
  have hα₁_pos : 0 < α₁ := by nlinarith
  have hsum_pos : 0 < α₁ + α₂ := by linarith
  have hsum_eq : (α₁ + ε) + (α₂ - ε) = α₁ + α₂ := by ring
  have harg1 : 0 < 1 + (α₁ * γ₁ + α₂ * γ₂) * Real.sinc δ ^ 2 := by positivity
  have harg2 : 0 < 1 + ((α₁ + ε) * γ₁ + (α₂ - ε) * γ₂) * Real.sinc δ ^ 2 := by
    have hsig_lt : α₁ * γ₁ + α₂ * γ₂ < (α₁ + ε) * γ₁ + (α₂ - ε) * γ₂ := by nlinarith
    have hmul_lt : (α₁ * γ₁ + α₂ * γ₂) * Real.sinc δ ^ 2 <
        ((α₁ + ε) * γ₁ + (α₂ - ε) * γ₂) * Real.sinc δ ^ 2 :=
      mul_lt_mul_of_pos_right hsig_lt hs
    linarith
  have hlt_opt : eeNOMA γ₁ γ₂ δ α₁ α₂ < eeNOMA γ₁ γ₂ δ (α₁ + ε) (α₂ - ε) := by
    rw [eeNOMA_def, eeNOMA_def, hsum_eq,
      asrNOMA_eq_logb hγ₁.le hγ₂.le hα₁_pos.le hα₂_pos.le,
      asrNOMA_eq_logb hγ₁.le hγ₂.le (by linarith) (by linarith),
      div_lt_div_iff_of_pos_right hsum_pos]
    refine Real.logb_lt_logb one_lt_two harg1 ?_
    have hsig_lt : α₁ * γ₁ + α₂ * γ₂ < (α₁ + ε) * γ₁ + (α₂ - ε) * γ₂ := by nlinarith
    exact add_lt_add_right (mul_lt_mul_of_pos_right hsig_lt hs) 1
  exact not_lt_of_ge hle_opt hlt_opt

/-! ### 4. Dinkelbach Parametric Equivalence -/

/-- Parametric Dinkelbach objective `F(q) = ASR(α₁, α₂) - q * (α₁ + α₂)` (`\cite{eepa}`). -/
def dinkelbachObj (γ₁ γ₂ δ q α₁ α₂ : ℝ) : ℝ :=
  asrNOMA γ₁ γ₂ δ α₁ α₂ - q * (α₁ + α₂)

/-- Definitional equality for `dinkelbachObj`. -/
theorem dinkelbachObj_def (γ₁ γ₂ δ q α₁ α₂ : ℝ) :
    dinkelbachObj γ₁ γ₂ δ q α₁ α₂ = asrNOMA γ₁ γ₂ δ α₁ α₂ - q * (α₁ + α₂) := by
  rfl

/-- Equivalence `eeNOMA ≤ q ↔ dinkelbachObj q ≤ 0` for positive total power `0 < α₁ + α₂`. -/
theorem eeNOMA_le_iff_dinkelbachObj {γ₁ γ₂ δ q α₁ α₂ : ℝ} (hS : 0 < α₁ + α₂) :
    eeNOMA γ₁ γ₂ δ α₁ α₂ ≤ q ↔ dinkelbachObj γ₁ γ₂ δ q α₁ α₂ ≤ 0 := by
  rw [eeNOMA_def, dinkelbachObj_def, div_le_iff₀ hS, sub_nonpos]

/-- Strict equivalence `eeNOMA < q ↔ dinkelbachObj q < 0` for positive total power `0 < α₁ + α₂`. -/
theorem eeNOMA_lt_iff_dinkelbachObj {γ₁ γ₂ δ q α₁ α₂ : ℝ} (hS : 0 < α₁ + α₂) :
    eeNOMA γ₁ γ₂ δ α₁ α₂ < q ↔ dinkelbachObj γ₁ γ₂ δ q α₁ α₂ < 0 := by
  rw [eeNOMA_def, dinkelbachObj_def, div_lt_iff₀ hS, sub_lt_zero]

/-- Equality equivalence `eeNOMA = q ↔ dinkelbachObj q = 0` for positive total power
`0 < α₁ + α₂`. -/
theorem eeNOMA_eq_iff_dinkelbachObj {γ₁ γ₂ δ q α₁ α₂ : ℝ} (hS : 0 < α₁ + α₂) :
    eeNOMA γ₁ γ₂ δ α₁ α₂ = q ↔ dinkelbachObj γ₁ γ₂ δ q α₁ α₂ = 0 := by
  rw [eeNOMA_def, dinkelbachObj_def, div_eq_iff hS.ne', sub_eq_zero]

/-- Dinkelbach optimality theorem (`\cite{eepa}`): over any domain `F` with positive total power
`p.1 + p.2 > 0`, a feasible point `p* ∈ F` maximizes `eeNOMA` on `F` if and only if `p*` maximizes
`dinkelbachObj ... (eeNOMA ... p*.1 p*.2)` on `F` with optimal value `0`. -/
theorem dinkelbach_optimal_iff {γ₁ γ₂ δ : ℝ} {F : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ F, 0 < p.1 + p.2) {pStar : ℝ × ℝ} (hpStar : pStar ∈ F) :
    IsMaxOn (fun p : ℝ × ℝ ↦ eeNOMA γ₁ γ₂ δ p.1 p.2) F pStar ↔
      IsMaxOn (fun p : ℝ × ℝ ↦
          dinkelbachObj γ₁ γ₂ δ (eeNOMA γ₁ γ₂ δ pStar.1 pStar.2) p.1 p.2) F pStar ∧
        dinkelbachObj γ₁ γ₂ δ (eeNOMA γ₁ γ₂ δ pStar.1 pStar.2) pStar.1 pStar.2 = 0 := by
  have h0 : dinkelbachObj γ₁ γ₂ δ (eeNOMA γ₁ γ₂ δ pStar.1 pStar.2) pStar.1 pStar.2 = 0 :=
    (eeNOMA_eq_iff_dinkelbachObj (hS pStar hpStar)).mp rfl
  constructor
  · intro hmax
    refine ⟨fun p hp ↦ ?_, h0⟩
    change dinkelbachObj γ₁ γ₂ δ (eeNOMA γ₁ γ₂ δ pStar.1 pStar.2) p.1 p.2 ≤
      dinkelbachObj γ₁ γ₂ δ (eeNOMA γ₁ γ₂ δ pStar.1 pStar.2) pStar.1 pStar.2
    rw [h0]
    exact (eeNOMA_le_iff_dinkelbachObj (hS p hp)).mp (hmax hp)
  · rintro ⟨hmax, _⟩ p hp
    have hle : dinkelbachObj γ₁ γ₂ δ (eeNOMA γ₁ γ₂ δ pStar.1 pStar.2) p.1 p.2 ≤ 0 := by
      rw [← h0]
      exact hmax hp
    exact (eeNOMA_le_iff_dinkelbachObj (hS p hp)).mpr hle

/-- Monotonicity of a Dinkelbach iteration step: if `0 ≤ dinkelbachObj q α₁' α₂'` at
`q = eeNOMA γ₁ γ₂ δ α₁ α₂`, then `eeNOMA γ₁ γ₂ δ α₁ α₂ ≤ eeNOMA γ₁ γ₂ δ α₁' α₂'`. -/
theorem dinkelbach_step_monotone {γ₁ γ₂ δ α₁ α₂ α₁' α₂' : ℝ} (hS' : 0 < α₁' + α₂')
    (hstep : 0 ≤ dinkelbachObj γ₁ γ₂ δ (eeNOMA γ₁ γ₂ δ α₁ α₂) α₁' α₂') :
    eeNOMA γ₁ γ₂ δ α₁ α₂ ≤ eeNOMA γ₁ γ₂ δ α₁' α₂' := by
  rw [dinkelbachObj_def, sub_nonneg] at hstep
  have hdiv : eeNOMA γ₁ γ₂ δ α₁ α₂ ≤ asrNOMA γ₁ γ₂ δ α₁' α₂' / (α₁' + α₂') :=
    (le_div_iff₀ hS').mpr hstep
  calc
    eeNOMA γ₁ γ₂ δ α₁ α₂ ≤ asrNOMA γ₁ γ₂ δ α₁' α₂' / (α₁' + α₂') := hdiv
    _ = eeNOMA γ₁ γ₂ δ α₁' α₂' := (eeNOMA_def γ₁ γ₂ δ α₁' α₂').symm

end Papers.arxiv_2201_02129

end
