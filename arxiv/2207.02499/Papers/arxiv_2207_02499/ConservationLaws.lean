module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Caso-Huerta, Antonio Degasperis,
   Priscila Leal da Silva, Sara Lombardo, Matteo Sommacal, "Periodic and solitary wave solutions
   of the long wave-short wave Yajima-Oikawa-Newell model", arXiv:2207.02499 (v1),
   https://arxiv.org/abs/2207.02499v1, DOI: https://doi.org/10.3390/fluids7070227. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2207_02499.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conservation Laws for the Yajima-Oikawa-Newell (YON) Model

Local and global conservation laws, explicit multiplier identities, and a non-constant plane wave
solution witness for the Yajima-Oikawa-Newell (YON) model from `arXiv:2207.02499v1`.

## Main declarations

- `dxxx`: third spatial partial derivative along coordinate lines.
- `IsConservationLawAt`, `IsConservationLawOn`, `IsConservationLaw`: spacetime conservation law
  predicates `ρ_t + f_x = 0` with differentiability guards.
- `yonDensity0`–`yonDensity4`, `yonFlux0`–`yonFlux4`: the five conserved densities and fluxes.
- `yon1_multiplier_identity`, `yon1_multiplier_identity_complex`: off-shell multiplier identity
  for `(ρ₁, f₁)`.
- `isConservationLawAt_yon0`–`isConservationLawAt_yon4`, `isConservationLawOn_yon0`–
  `isConservationLawOn_yon4`, `isConservationLaw_yon0`–`isConservationLaw_yon4`: verified
  conservation laws on classical YON solutions (with Schwarz symmetry for `k = 2, 3, 4`).
- `planeWaveS`, `planeWaveL`, `isYONSolve_planeWave`, `nonvacuity_conservationLaws_planeWave`:
  explicit non-constant analytic plane-wave solution witnessing all five conservation laws.

## Source correspondence

- `YON_fluids_arXiv.tex` (`arXiv:2207.02499v1`):
  - `\eqref{eq:cons_law}` (`YON_fluids_arXiv.tex:1007`): `IsConservationLaw*`.
  - `\eqref{eq:cons_law_1}` (`YON_fluids_arXiv.tex:1014-1015`): `yonDensity0`, `yonFlux0`,
    `isConservationLawAt_yon0`.
  - `\eqref{eq:cons_v_1}` (`YON_fluids_arXiv.tex:1055-1071`): `yonDensity1`, `yonFlux1`,
    `yon1_multiplier_identity`, `yon1_multiplier_identity_complex`, `isConservationLawAt_yon1`.
  - `\eqref{eq:cons_v_2}` (`YON_fluids_arXiv.tex:1079-1080`): `yonDensity2`, `yonFlux2`,
    `isConservationLawAt_yon2`.
  - Appendix A (`YON_fluids_arXiv.tex:1242-1245`, `1260-1272`): `yonDensity3`, `yonFlux3`,
    `yonDensity4`, `yonFlux4`, `isConservationLawAt_yon3`, `isConservationLawAt_yon4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_02499

open Filter Topology

/-! ### Third spatial partial derivative and conservation law predicates -/

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Third spatial partial derivative `∂_x³ f(x, t)` along the first coordinate. -/
noncomputable def dxxx (f : ℝ → ℝ → E) (x t : ℝ) : E := deriv (fun ξ ↦ dxx f ξ t) x

/-- Unfolding identity for `dxxx`. -/
theorem dxxx_def (f : ℝ → ℝ → E) :
    dxxx f = fun x t ↦ deriv (fun ξ ↦ dxx f ξ t) x := by rfl

/-- Pointwise evaluation of `dxxx`. -/
@[simp, grind =]
theorem dxxx_apply (f : ℝ → ℝ → E) (x t : ℝ) :
    dxxx f x t = deriv (fun ξ ↦ dxx f ξ t) x := by rfl

/-- Pointwise conservation law `ρ_t + f_x = 0` at `(x, t)` with differentiability guards. -/
def IsConservationLawAt (ρ f : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun τ ↦ ρ x τ) t ∧
    DifferentiableAt ℝ (fun ξ ↦ f ξ t) x ∧ dt ρ x t + dx f x t = 0

/-- Unfolding identity for `IsConservationLawAt`. -/
theorem isConservationLawAt_def (ρ f : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsConservationLawAt ρ f x t =
      (DifferentiableAt ℝ (fun τ ↦ ρ x τ) t ∧
        DifferentiableAt ℝ (fun ξ ↦ f ξ t) x ∧ dt ρ x t + dx f x t = 0) := by rfl

/-- Logical characterization of `IsConservationLawAt`. -/
@[simp, grind =]
theorem isConservationLawAt_iff {ρ f : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsConservationLawAt ρ f x t ↔ DifferentiableAt ℝ (fun τ ↦ ρ x τ) t ∧
      DifferentiableAt ℝ (fun ξ ↦ f ξ t) x ∧ dt ρ x t + dx f x t = 0 := by
  rw [isConservationLawAt_def]

/-- Conservation law on a spacetime subset `Ω ⊆ ℝ × ℝ`. -/
def IsConservationLawOn (ρ f : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, IsConservationLawAt ρ f p.1 p.2

/-- Unfolding identity for `IsConservationLawOn`. -/
theorem isConservationLawOn_def (ρ f : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsConservationLawOn ρ f Ω = (∀ p ∈ Ω, IsConservationLawAt ρ f p.1 p.2) := by rfl

/-- Logical characterization of `IsConservationLawOn`. -/
@[simp, grind =]
theorem isConservationLawOn_iff {ρ f : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsConservationLawOn ρ f Ω ↔ ∀ p ∈ Ω, IsConservationLawAt ρ f p.1 p.2 := by
  rw [isConservationLawOn_def]

/-- Restrict a conservation law from `Ω₂` to `Ω₁ ⊆ Ω₂`. -/
theorem IsConservationLawOn.mono {ρ f : ℝ → ℝ → ℝ} {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    (h : IsConservationLawOn ρ f Ω₂) (hsub : Ω₁ ⊆ Ω₂) : IsConservationLawOn ρ f Ω₁ :=
  fun p hp ↦ h p (hsub hp)

/-- Global conservation law on all of `ℝ × ℝ`. -/
def IsConservationLaw (ρ f : ℝ → ℝ → ℝ) : Prop := ∀ x t : ℝ, IsConservationLawAt ρ f x t

/-- Unfolding identity for `IsConservationLaw`. -/
theorem isConservationLaw_def (ρ f : ℝ → ℝ → ℝ) :
    IsConservationLaw ρ f = (∀ x t : ℝ, IsConservationLawAt ρ f x t) := by rfl

/-- Logical characterization of `IsConservationLaw`. -/
@[simp, grind =]
theorem isConservationLaw_iff {ρ f : ℝ → ℝ → ℝ} :
    IsConservationLaw ρ f ↔ ∀ x t : ℝ, IsConservationLawAt ρ f x t := by rw [isConservationLaw_def]

/-- Restrict a global conservation law to any spacetime subset `Ω`. -/
theorem IsConservationLaw.isConservationLawOn {ρ f : ℝ → ℝ → ℝ}
    (h : IsConservationLaw ρ f) (Ω : Set (ℝ × ℝ)) : IsConservationLawOn ρ f Ω :=
  fun p _ ↦ h p.1 p.2

/-- Construct `IsConservationLawAt` from explicit `HasDerivAt` witnesses. -/
theorem isConservationLawAt_of_hasDerivAt {ρ f : ℝ → ℝ → ℝ} {x t ρt fx : ℝ}
    (hρ : HasDerivAt (fun τ ↦ ρ x τ) ρt t) (hf : HasDerivAt (fun ξ ↦ f ξ t) fx x)
    (hsum : ρt + fx = 0) : IsConservationLawAt ρ f x t := by
  refine ⟨hρ.differentiableAt, hf.differentiableAt, ?_⟩
  rw [dt_eq_of_hasDerivAt hρ, dx_eq_of_hasDerivAt hf]; exact hsum

end Predicates

/-! ### Conserved densities and fluxes -/

/-- Zeroth conserved density `ρ₀ = L`. -/
def yonDensity0 (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := L x t

/-- Unfolding identity for `yonDensity0`. -/
theorem yonDensity0_def (L : ℝ → ℝ → ℝ) : yonDensity0 L = fun x t ↦ L x t := by rfl

/-- Pointwise evaluation of `yonDensity0`. -/
@[simp, grind =]
theorem yonDensity0_apply (L : ℝ → ℝ → ℝ) (x t : ℝ) : yonDensity0 L x t = L x t := by rfl

/-- Zeroth conserved flux `f₀ = -2 |S|²`. -/
noncomputable def yonFlux0 (S : ℝ → ℝ → ℂ) (x t : ℝ) : ℝ := -2 * ‖S x t‖ ^ 2

/-- Unfolding identity for `yonFlux0`. -/
theorem yonFlux0_def (S : ℝ → ℝ → ℂ) : yonFlux0 S = fun x t ↦ -2 * ‖S x t‖ ^ 2 := by rfl

/-- Pointwise evaluation of `yonFlux0`. -/
@[simp, grind =]
theorem yonFlux0_apply (S : ℝ → ℝ → ℂ) (x t : ℝ) : yonFlux0 S x t = -2 * ‖S x t‖ ^ 2 := by rfl

/-- First conserved density `ρ₁ = (α / 2) L² - |S|²`. -/
noncomputable def yonDensity1 (α : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (α / 2) * L x t ^ 2 - ‖S x t‖ ^ 2

/-- Unfolding identity for `yonDensity1`. -/
theorem yonDensity1_def (α : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) :
    yonDensity1 α S L = fun x t ↦ (α / 2) * L x t ^ 2 - ‖S x t‖ ^ 2 := by rfl

/-- Pointwise evaluation of `yonDensity1`. -/
@[simp, grind =]
theorem yonDensity1_apply (α : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonDensity1 α S L x t = (α / 2) * L x t ^ 2 - ‖S x t‖ ^ 2 := by rfl

/-- First conserved flux `f₁ = -2 α L |S|² - 2 Im(S^* S_x)`. -/
noncomputable def yonFlux1 (α : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -2 * α * L x t * ‖S x t‖ ^ 2 - 2 * (starRingEnd ℂ (S x t) * dx S x t).im

/-- Unfolding identity for `yonFlux1`. -/
theorem yonFlux1_def (α : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) :
    yonFlux1 α S L =
      fun x t ↦ -2 * α * L x t * ‖S x t‖ ^ 2 - 2 * (starRingEnd ℂ (S x t) * dx S x t).im := by rfl

/-- Pointwise evaluation of `yonFlux1`. -/
@[simp, grind =]
theorem yonFlux1_apply (α : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonFlux1 α S L x t =
      -2 * α * L x t * ‖S x t‖ ^ 2 - 2 * (starRingEnd ℂ (S x t) * dx S x t).im := by rfl

/-- Second conserved density `ρ₂ = 2 α² L |S|² - β |S|² + 2 α Im(S^* S_x)`. -/
noncomputable def yonDensity2 (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  2 * α ^ 2 * L x t * ‖S x t‖ ^ 2 - β * ‖S x t‖ ^ 2 +
    2 * α * (starRingEnd ℂ (S x t) * dx S x t).im

/-- Unfolding identity for `yonDensity2`. -/
theorem yonDensity2_def (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) :
    yonDensity2 α β S L = fun x t ↦ 2 * α ^ 2 * L x t * ‖S x t‖ ^ 2 - β * ‖S x t‖ ^ 2 +
      2 * α * (starRingEnd ℂ (S x t) * dx S x t).im := by rfl

/-- Pointwise evaluation of `yonDensity2`. -/
@[simp, grind =]
theorem yonDensity2_apply (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonDensity2 α β S L x t = 2 * α ^ 2 * L x t * ‖S x t‖ ^ 2 - β * ‖S x t‖ ^ 2 +
      2 * α * (starRingEnd ℂ (S x t) * dx S x t).im := by rfl

/-- Second conserved flux
`f₂ = 2 α |S_x|² - 2 α Re(S^* S_{xx}) + 4 α² L Im(S^* S_x) - 2 β Im(S^* S_x)`. -/
noncomputable def yonFlux2 (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  2 * α * ‖dx S x t‖ ^ 2 - 2 * α * (starRingEnd ℂ (S x t) * dxx S x t).re +
    4 * α ^ 2 * L x t * (starRingEnd ℂ (S x t) * dx S x t).im -
    2 * β * (starRingEnd ℂ (S x t) * dx S x t).im

/-- Unfolding identity for `yonFlux2`. -/
theorem yonFlux2_def (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) :
    yonFlux2 α β S L = fun x t ↦
      2 * α * ‖dx S x t‖ ^ 2 - 2 * α * (starRingEnd ℂ (S x t) * dxx S x t).re +
      4 * α ^ 2 * L x t * (starRingEnd ℂ (S x t) * dx S x t).im -
      2 * β * (starRingEnd ℂ (S x t) * dx S x t).im := by rfl

/-- Pointwise evaluation of `yonFlux2`. -/
@[simp, grind =]
theorem yonFlux2_apply (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonFlux2 α β S L x t =
      2 * α * ‖dx S x t‖ ^ 2 - 2 * α * (starRingEnd ℂ (S x t) * dxx S x t).re +
      4 * α ^ 2 * L x t * (starRingEnd ℂ (S x t) * dx S x t).im -
      2 * β * (starRingEnd ℂ (S x t) * dx S x t).im := by rfl

/-- Third conserved density `ρ₃` (explicitly dependent on `x` and `t`). -/
noncomputable def yonDensity3 (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  2 * α ^ 2 * t * L x t * ‖S x t‖ ^ 2 + (α ^ 2 / 2) * x * L x t ^ 2 - (β / 2) * x * L x t -
    β * t * ‖S x t‖ ^ 2 - α * x * ‖S x t‖ ^ 2 + 2 * α * t * (starRingEnd ℂ (S x t) * dx S x t).im

/-- Unfolding identity for `yonDensity3`. -/
theorem yonDensity3_def (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) :
    yonDensity3 α β S L = fun x t ↦ 2 * α ^ 2 * t * L x t * ‖S x t‖ ^ 2 +
      (α ^ 2 / 2) * x * L x t ^ 2 - (β / 2) * x * L x t - β * t * ‖S x t‖ ^ 2 -
      α * x * ‖S x t‖ ^ 2 + 2 * α * t * (starRingEnd ℂ (S x t) * dx S x t).im := by rfl

/-- Pointwise evaluation of `yonDensity3`. -/
@[simp, grind =]
theorem yonDensity3_apply (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonDensity3 α β S L x t = 2 * α ^ 2 * t * L x t * ‖S x t‖ ^ 2 +
      (α ^ 2 / 2) * x * L x t ^ 2 - (β / 2) * x * L x t - β * t * ‖S x t‖ ^ 2 -
      α * x * ‖S x t‖ ^ 2 + 2 * α * t * (starRingEnd ℂ (S x t) * dx S x t).im := by rfl

/-- Third conserved flux `f₃` (explicitly dependent on `x` and `t`). -/
noncomputable def yonFlux3 (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -2 * α ^ 2 * x * L x t * ‖S x t‖ ^ 2 + β * x * ‖S x t‖ ^ 2 +
    4 * α ^ 2 * t * L x t * (starRingEnd ℂ (S x t) * dx S x t).im + 2 * α * t * ‖dx S x t‖ ^ 2 -
    2 * α * x * (starRingEnd ℂ (S x t) * dx S x t).im -
    2 * β * t * (starRingEnd ℂ (S x t) * dx S x t).im -
    2 * α * t * (starRingEnd ℂ (S x t) * dxx S x t).re

/-- Unfolding identity for `yonFlux3`. -/
theorem yonFlux3_def (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) :
    yonFlux3 α β S L = fun x t ↦ -2 * α ^ 2 * x * L x t * ‖S x t‖ ^ 2 + β * x * ‖S x t‖ ^ 2 +
      4 * α ^ 2 * t * L x t * (starRingEnd ℂ (S x t) * dx S x t).im + 2 * α * t * ‖dx S x t‖ ^ 2 -
      2 * α * x * (starRingEnd ℂ (S x t) * dx S x t).im -
      2 * β * t * (starRingEnd ℂ (S x t) * dx S x t).im -
      2 * α * t * (starRingEnd ℂ (S x t) * dxx S x t).re := by rfl

/-- Pointwise evaluation of `yonFlux3`. -/
@[simp, grind =]
theorem yonFlux3_apply (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonFlux3 α β S L x t = -2 * α ^ 2 * x * L x t * ‖S x t‖ ^ 2 + β * x * ‖S x t‖ ^ 2 +
      4 * α ^ 2 * t * L x t * (starRingEnd ℂ (S x t) * dx S x t).im + 2 * α * t * ‖dx S x t‖ ^ 2 -
      2 * α * x * (starRingEnd ℂ (S x t) * dx S x t).im -
      2 * β * t * (starRingEnd ℂ (S x t) * dx S x t).im -
      2 * α * t * (starRingEnd ℂ (S x t) * dxx S x t).re := by rfl

/-- Fourth conserved density `ρ₄` of the YON model. -/
noncomputable def yonDensity4 (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * α ^ 5 * L x t ^ 4 - 2 * α ^ 4 * L x t ^ 2 * ‖S x t‖ ^ 2 - α ^ 3 * β * L x t ^ 3 +
    2 * α ^ 3 * ‖S x t‖ ^ 4 + 4 * α ^ 3 * L x t * (starRingEnd ℂ (S x t) * dx S x t).im -
    (1 / 2 : ℝ) * α ^ 3 * dx L x t ^ 2 + 2 * β ^ 2 * ‖S x t‖ ^ 2 -
    4 * α * β * (starRingEnd ℂ (S x t) * dx S x t).im + 4 * α ^ 2 * ‖dx S x t‖ ^ 2

/-- Unfolding identity for `yonDensity4`. -/
theorem yonDensity4_def (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) :
    yonDensity4 α β S L = fun x t ↦ (1 / 2 : ℝ) * α ^ 5 * L x t ^ 4 -
      2 * α ^ 4 * L x t ^ 2 * ‖S x t‖ ^ 2 - α ^ 3 * β * L x t ^ 3 + 2 * α ^ 3 * ‖S x t‖ ^ 4 +
      4 * α ^ 3 * L x t * (starRingEnd ℂ (S x t) * dx S x t).im -
      (1 / 2 : ℝ) * α ^ 3 * dx L x t ^ 2 + 2 * β ^ 2 * ‖S x t‖ ^ 2 -
      4 * α * β * (starRingEnd ℂ (S x t) * dx S x t).im + 4 * α ^ 2 * ‖dx S x t‖ ^ 2 := by rfl

/-- Pointwise evaluation of `yonDensity4`. -/
@[simp, grind =]
theorem yonDensity4_apply (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonDensity4 α β S L x t = (1 / 2 : ℝ) * α ^ 5 * L x t ^ 4 -
      2 * α ^ 4 * L x t ^ 2 * ‖S x t‖ ^ 2 - α ^ 3 * β * L x t ^ 3 + 2 * α ^ 3 * ‖S x t‖ ^ 4 +
      4 * α ^ 3 * L x t * (starRingEnd ℂ (S x t) * dx S x t).im -
      (1 / 2 : ℝ) * α ^ 3 * dx L x t ^ 2 + 2 * β ^ 2 * ‖S x t‖ ^ 2 -
      4 * α * β * (starRingEnd ℂ (S x t) * dx S x t).im + 4 * α ^ 2 * ‖dx S x t‖ ^ 2 := by rfl

/-- Fourth conserved flux `f₄` of the YON model. -/
noncomputable def yonFlux4 (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  6 * α ^ 3 * β * L x t ^ 2 * ‖S x t‖ ^ 2 + 8 * α ^ 4 * L x t * ‖S x t‖ ^ 4 -
    4 * α ^ 2 * β * ‖S x t‖ ^ 4 - 4 * α * β * ‖dx S x t‖ ^ 2 + 4 * α ^ 3 * L x t * ‖dx S x t‖ ^ 2 -
    4 * α ^ 5 * L x t ^ 3 * ‖S x t‖ ^ 2 +
    8 * α ^ 3 * ‖S x t‖ ^ 2 * (starRingEnd ℂ (S x t) * dx S x t).im +
    4 * β ^ 2 * (starRingEnd ℂ (S x t) * dx S x t).im -
    4 * α ^ 4 * L x t ^ 2 * (starRingEnd ℂ (S x t) * dx S x t).im +
    8 * α ^ 3 * dx L x t * (starRingEnd ℂ (S x t) * dx S x t).re +
    4 * α * β * (starRingEnd ℂ (S x t) * dxx S x t).re -
    4 * α ^ 3 * L x t * (starRingEnd ℂ (S x t) * dxx S x t).re +
    8 * α ^ 2 * (starRingEnd ℂ (dx S x t) * dxx S x t).im

/-- Unfolding identity for `yonFlux4`. -/
theorem yonFlux4_def (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) :
    yonFlux4 α β S L = fun x t ↦ 6 * α ^ 3 * β * L x t ^ 2 * ‖S x t‖ ^ 2 +
      8 * α ^ 4 * L x t * ‖S x t‖ ^ 4 - 4 * α ^ 2 * β * ‖S x t‖ ^ 4 - 4 * α * β * ‖dx S x t‖ ^ 2 +
      4 * α ^ 3 * L x t * ‖dx S x t‖ ^ 2 - 4 * α ^ 5 * L x t ^ 3 * ‖S x t‖ ^ 2 +
      8 * α ^ 3 * ‖S x t‖ ^ 2 * (starRingEnd ℂ (S x t) * dx S x t).im +
      4 * β ^ 2 * (starRingEnd ℂ (S x t) * dx S x t).im -
      4 * α ^ 4 * L x t ^ 2 * (starRingEnd ℂ (S x t) * dx S x t).im +
      8 * α ^ 3 * dx L x t * (starRingEnd ℂ (S x t) * dx S x t).re +
      4 * α * β * (starRingEnd ℂ (S x t) * dxx S x t).re -
      4 * α ^ 3 * L x t * (starRingEnd ℂ (S x t) * dxx S x t).re +
      8 * α ^ 2 * (starRingEnd ℂ (dx S x t) * dxx S x t).im := by rfl

/-- Pointwise evaluation of `yonFlux4`. -/
@[simp, grind =]
theorem yonFlux4_apply (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonFlux4 α β S L x t = 6 * α ^ 3 * β * L x t ^ 2 * ‖S x t‖ ^ 2 +
      8 * α ^ 4 * L x t * ‖S x t‖ ^ 4 - 4 * α ^ 2 * β * ‖S x t‖ ^ 4 - 4 * α * β * ‖dx S x t‖ ^ 2 +
      4 * α ^ 3 * L x t * ‖dx S x t‖ ^ 2 - 4 * α ^ 5 * L x t ^ 3 * ‖S x t‖ ^ 2 +
      8 * α ^ 3 * ‖S x t‖ ^ 2 * (starRingEnd ℂ (S x t) * dx S x t).im +
      4 * β ^ 2 * (starRingEnd ℂ (S x t) * dx S x t).im -
      4 * α ^ 4 * L x t ^ 2 * (starRingEnd ℂ (S x t) * dx S x t).im +
      8 * α ^ 3 * dx L x t * (starRingEnd ℂ (S x t) * dx S x t).re +
      4 * α * β * (starRingEnd ℂ (S x t) * dxx S x t).re -
      4 * α ^ 3 * L x t * (starRingEnd ℂ (S x t) * dxx S x t).re +
      8 * α ^ 2 * (starRingEnd ℂ (dx S x t) * dxx S x t).im := by rfl

/-! ### Private calculus helpers for complex pairings and mixed partials -/

private theorem hasDerivAt_conj_mul_im {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s ↦ (starRingEnd ℂ (f s) * g s).im)
      ((starRingEnd ℂ f' * g x + starRingEnd ℂ (f x) * g').im) x := by
  have hsub := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf).mul
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hg)).sub
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf).mul
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hg))
  refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.sub_apply, Pi.mul_apply]; simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  · simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private theorem hasDerivAt_conj_mul_re {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s ↦ (starRingEnd ℂ (f s) * g s).re)
      ((starRingEnd ℂ f' * g x + starRingEnd ℂ (f x) * g').re) x := by
  have hadd := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf).mul
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hg)).add
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf).mul
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hg))
  refine (hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.add_apply, Pi.mul_apply]; simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  · simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private theorem hasDerivAt_ofReal_comp {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s ↦ (g s : ℂ)) (g' : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hg

private theorem dxx_eq_dx_dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → E) : dxx f = dx (dx f) := by funext x t; rw [dxx_apply, dx_apply]

private theorem dx_eq_fderiv_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ℝ → E} {x t : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, t)) :
    dx f x t = fderiv ℝ (Function.uncurry f) (x, t) (1, 0) := by
  rw [dx_apply]
  exact (hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv

private theorem dt_eq_fderiv_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ℝ → E} {x t : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, t)) :
    dt f x t = fderiv ℝ (Function.uncurry f) (x, t) (0, 1) := by
  rw [dt_apply]
  exact (hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv

private theorem contDiffAt_uncurry_dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {x t : ℝ} {m : ℕ}
    (hf : ContDiffAt ℝ ((m + 1 : ℕ)) (Function.uncurry f) (x, t)) :
    ContDiffAt ℝ m (Function.uncurry (dx f)) (x, t) := by
  have hev : ∀ᶠ p in 𝓝 (x, t), ContDiffAt ℝ ((m + 1 : ℕ)) (Function.uncurry f) p :=
    hf.eventually (by simp)
  have hcongr : (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) =ᶠ[𝓝 (x, t)]
      Function.uncurry (dx f) := by
    filter_upwards [hev] with p hp
    exact (dx_eq_fderiv_of_differentiableAt (hp.differentiableAt (by simp))).symm
  have happ : ContDiffAt ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) (x, t) :=
    (ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)).contDiff.contDiffAt.comp (x, t)
      (hf.fderiv_right (by norm_cast))
  exact happ.congr_of_eventuallyEq hcongr.symm

private theorem hasDerivAt_x_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {x t : ℝ} (hf : ContDiffAt ℝ 1 (Function.uncurry f) (x, t)) :
    HasDerivAt (fun ξ ↦ f ξ t) (dx f x t) x := by
  have hd : DifferentiableAt ℝ (Function.uncurry f) (x, t) := hf.differentiableAt one_ne_zero
  have hder : HasDerivAt (Function.uncurry f ∘ fun ξ : ℝ ↦ (ξ, t))
      (fderiv ℝ (Function.uncurry f) (x, t) (1, 0)) x :=
    hd.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  rwa [← dx_eq_fderiv_of_differentiableAt hd] at hder

private theorem hasDerivAt_dx_x_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ℝ → E} {x t : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, t)) :
    HasDerivAt (fun ξ ↦ dx f ξ t) (dxx f x t) x := by
  rw [dxx_eq_dx_dx]; exact hasDerivAt_x_of_contDiffAt (contDiffAt_uncurry_dx (m := 1) hf)

private theorem hasDerivAt_dxx_x_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ℝ → E} {x t : ℝ}
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) (x, t)) :
    HasDerivAt (fun ξ ↦ dxx f ξ t) (dxxx f x t) x := by
  have hdxx1 : ContDiffAt ℝ 1 (Function.uncurry (dxx f)) (x, t) := by
    rw [dxx_eq_dx_dx]; exact contDiffAt_uncurry_dx (m := 1) (contDiffAt_uncurry_dx (m := 2) hf)
  simpa [dxxx_apply] using hasDerivAt_x_of_contDiffAt hdxx1

private theorem hasDerivAt_dx_t_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ℝ → E} {x t : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, t)) :
    HasDerivAt (fun τ ↦ dx f x τ) (dx (dt f) x t) t := by
  have hev : ∀ᶠ p in 𝓝 (x, t), ContDiffAt ℝ 2 (Function.uncurry f) p := hf.eventually (by simp)
  have hev_t : ∀ᶠ τ in 𝓝 t, dx f x τ = fderiv ℝ (Function.uncurry f) (x, τ) (1, 0) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hev] with τ hτ
    exact dx_eq_fderiv_of_differentiableAt (hτ.differentiableAt (by simp))
  have hev_x : ∀ᶠ ξ in 𝓝 x, dt f ξ t = fderiv ℝ (Function.uncurry f) (ξ, t) (0, 1) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hev] with ξ hξ
    exact dt_eq_fderiv_of_differentiableAt (hξ.differentiableAt (by simp))
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (x, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdt_x : HasDerivAt (fun ξ ↦ dt f ξ t)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (1, 0) (0, 1)) x :=
    ((ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt x
      (hf'_diff.hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x t)))).congr_of_eventuallyEq hev_x
  have hdx_t : HasDerivAt (fun τ ↦ dx f x τ)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (0, 1) (1, 0)) t :=
    ((ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
      (hf'_diff.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)))).congr_of_eventuallyEq hev_t
  have hsymm : fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (1, 0) (0, 1) :=
    (hf.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  rw [hsymm, ← hdt_x.deriv, ← dx_apply] at hdx_t; exact hdx_t

private theorem dx_dt_S_formula {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ}
    (hS : ContDiffAt ℝ 3 (Function.uncurry S) (x, t))
    (hL : ContDiffAt ℝ 2 (Function.uncurry L) (x, t))
    (hsol : ∀ᶠ p in 𝓝 (x, t), IsYONSolveAt α β S L p.1 p.2) :
    dx (dt S) x t = Complex.I * (dxxx S x t +
      (Complex.I * (α : ℂ) * ((dxx L x t : ℝ) : ℂ) + ((2 * α ^ 2 * L x t * dx L x t -
        β * dx L x t - 4 * α * (starRingEnd ℂ (S x t) * dx S x t).re : ℝ) : ℂ)) * S x t +
      (Complex.I * (α : ℂ) * ((dx L x t : ℝ) : ℂ) +
        ((α ^ 2 * L x t ^ 2 - β * L x t - 2 * α * ‖S x t‖ ^ 2 : ℝ) : ℂ)) * dx S x t) := by
  have hS_x := hasDerivAt_x_of_contDiffAt (hS.of_le (by norm_num))
  have hL_x := hasDerivAt_x_of_contDiffAt (hL.of_le (by norm_num))
  have hpoly_real : HasDerivAt (fun ξ ↦ α ^ 2 * L ξ t ^ 2 - β * L ξ t - 2 * α * ‖S ξ t‖ ^ 2)
      (2 * α ^ 2 * L x t * dx L x t - β * dx L x t -
        4 * α * (starRingEnd ℂ (S x t) * dx S x t).re) x :=
    (((((hL_x.pow 2).const_mul (α ^ 2)).sub (hL_x.const_mul β)).sub
      ((hasDerivAt_norm_sq hS_x).const_mul (2 * α))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by
        dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply])).congr_deriv (by ring)
  have hcoeff : HasDerivAt (fun ξ ↦ Complex.I * (α : ℂ) * ((dx L ξ t : ℝ) : ℂ) +
        ((α ^ 2 * L ξ t ^ 2 - β * L ξ t - 2 * α * ‖S ξ t‖ ^ 2 : ℝ) : ℂ))
      (Complex.I * (α : ℂ) * ((dxx L x t : ℝ) : ℂ) + ((2 * α ^ 2 * L x t * dx L x t -
        β * dx L x t - 4 * α * (starRingEnd ℂ (S x t) * dx S x t).re : ℝ) : ℂ)) x :=
    (((hasDerivAt_ofReal_comp (hasDerivAt_dx_x_of_contDiffAt hL)).const_mul
      (Complex.I * (α : ℂ))).add (hasDerivAt_ofReal_comp hpoly_real)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by dsimp only [Pi.add_apply])
  have heq : (fun ξ ↦ dt S ξ t) =ᶠ[𝓝 x] (fun ξ ↦ Complex.I * (dxx S ξ t +
      (Complex.I * (α : ℂ) * ((dx L ξ t : ℝ) : ℂ) +
        ((α ^ 2 * L ξ t ^ 2 - β * L ξ t - 2 * α * ‖S ξ t‖ ^ 2 : ℝ) : ℂ)) * S ξ t)) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hsol] with ξ hξ
    simpa [dt_apply] using hξ.hasDerivAt_S_t.deriv
  have hrhs := ((((hasDerivAt_dxx_x_of_contDiffAt hS).add (hcoeff.mul hS_x)).const_mul
    Complex.I).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ ↦ by
      dsimp only [Pi.add_apply, Pi.mul_apply])).congr_of_eventuallyEq heq
  rw [dx_apply, hrhs.deriv]; ring

private theorem dx_dt_L_formula {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ}
    (hS : ContDiffAt ℝ 2 (Function.uncurry S) (x, t))
    (hsol : ∀ᶠ p in 𝓝 (x, t), IsYONSolveAt α β S L p.1 p.2) :
    dx (dt L) x t = 4 * (‖dx S x t‖ ^ 2 + (starRingEnd ℂ (S x t) * dxx S x t).re) := by
  have hconj := hasDerivAt_conj_mul_re (hasDerivAt_x_of_contDiffAt (hS.of_le (by norm_num)))
    (hasDerivAt_dx_x_of_contDiffAt hS)
  have hrhs : HasDerivAt (fun ξ ↦ 4 * (starRingEnd ℂ (S ξ t) * dx S ξ t).re)
      (4 * (‖dx S x t‖ ^ 2 + (starRingEnd ℂ (S x t) * dxx S x t).re)) x :=
    (hconj.const_mul 4).congr_deriv (by
      simp [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sq_norm, Complex.normSq_apply])
  have heq : (fun ξ ↦ dt L ξ t) =ᶠ[𝓝 x] fun ξ ↦ 4 * (starRingEnd ℂ (S ξ t) * dx S ξ t).re := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hsol] with ξ hξ
    simpa [dt_apply] using hξ.hasDerivAt_L_t.deriv
  rw [dx_apply]; exact (hrhs.congr_of_eventuallyEq heq).deriv

/-! ### Off-shell multiplier identity and conservation laws for `k = 0, 1` -/

/-- Exact off-shell multiplier identity for `(ρ₁, f₁)` in real form. -/
theorem yon1_multiplier_identity {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ}
    (hSt : DifferentiableAt ℝ (fun τ ↦ S x τ) t) (hSx : DifferentiableAt ℝ (fun ξ ↦ S ξ t) x)
    (hdxS : DifferentiableAt ℝ (fun ξ ↦ dx S ξ t) x)
    (hLx : DifferentiableAt ℝ (fun ξ ↦ L ξ t) x) (hLt : DifferentiableAt ℝ (fun τ ↦ L x τ) t) :
    dt (yonDensity1 α S L) x t + dx (yonFlux1 α S L) x t =
      -2 * (starRingEnd ℂ (S x t) * yonEq1 α β S L x t).im + α * L x t * yonEq2 S L x t := by
  have hL_t : HasDerivAt (fun τ ↦ L x τ) (dt L x t) t := by rw [dt_apply]; exact hLt.hasDerivAt
  have hS_t : HasDerivAt (fun τ ↦ S x τ) (dt S x t) t := by rw [dt_apply]; exact hSt.hasDerivAt
  have hS_x : HasDerivAt (fun ξ ↦ S ξ t) (dx S x t) x := by rw [dx_apply]; exact hSx.hasDerivAt
  have hdxS_x : HasDerivAt (fun ξ ↦ dx S ξ t) (dxx S x t) x := by
    rw [dxx_apply]; exact hdxS.hasDerivAt
  have hL_x : HasDerivAt (fun ξ ↦ L ξ t) (dx L x t) x := by rw [dx_apply]; exact hLx.hasDerivAt
  have hρ_t := ((hL_t.pow 2).const_mul (α / 2)).sub (hasDerivAt_norm_sq hS_t)
  have hf_x := ((hL_x.const_mul (-2 * α)).mul (hasDerivAt_norm_sq hS_x)).sub
    ((hasDerivAt_conj_mul_im hS_x hdxS_x).const_mul 2)
  rw [dt_eq_of_hasDerivAt hρ_t, dx_eq_of_hasDerivAt hf_x, yonEq1_apply, yonEq2_apply,
    two_mul_deriv_norm_sq hSx]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]; ring

/-- Exact off-shell multiplier identity for `(ρ₁, f₁)` in complex multiplier form:
`ρ₁_t + f₁_x = i S^* F₁ - i S F₁^* + α L F₃`. -/
theorem yon1_multiplier_identity_complex {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ}
    (hSt : DifferentiableAt ℝ (fun τ ↦ S x τ) t) (hSx : DifferentiableAt ℝ (fun ξ ↦ S ξ t) x)
    (hdxS : DifferentiableAt ℝ (fun ξ ↦ dx S ξ t) x)
    (hLx : DifferentiableAt ℝ (fun ξ ↦ L ξ t) x) (hLt : DifferentiableAt ℝ (fun τ ↦ L x τ) t) :
    ((dt (yonDensity1 α S L) x t + dx (yonFlux1 α S L) x t : ℝ) : ℂ) =
      Complex.I * starRingEnd ℂ (S x t) * yonEq1 α β S L x t -
        Complex.I * S x t * starRingEnd ℂ (yonEq1 α β S L x t) +
        ((α * L x t : ℝ) : ℂ) * ((yonEq2 S L x t : ℝ) : ℂ) := by
  have hreal := yon1_multiplier_identity (α := α) (β := β) hSt hSx hdxS hLx hLt
  apply Complex.ext
  · rw [Complex.ofReal_re, hreal]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
  · rw [Complex.ofReal_im]
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring

/-- Zeroth conservation law `(ρ₀, f₀)` at `(x, t)` for any pointwise YON solution. -/
theorem isConservationLawAt_yon0 {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : IsYONSolveAt α β S L x t) : IsConservationLawAt (yonDensity0 L) (yonFlux0 S) x t := by
  have hSx : DifferentiableAt ℝ (fun ξ ↦ S ξ t) x := (isYONSolveAt_iff.mp h).2.1
  have hf : HasDerivAt (fun ξ ↦ yonFlux0 S ξ t) (-4 * (starRingEnd ℂ (S x t) * dx S x t).re) x :=
    (((hasDerivAt_norm_sq hSx.hasDerivAt).const_mul (-2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by
        dsimp only [Pi.mul_apply]; simp only [yonFlux0_apply])).congr_deriv
      (by simp [dx_apply]; ring)
  exact isConservationLawAt_of_hasDerivAt h.hasDerivAt_L_t hf (by ring)

/-- Zeroth conservation law on any spacetime set `Ω`. -/
theorem isConservationLawOn_yon0 {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (h : IsYONSolveOn α β S L Ω) :
    IsConservationLawOn (yonDensity0 L) (yonFlux0 S) Ω :=
  fun p hp ↦ isConservationLawAt_yon0 (isYONSolveOn_iff.mp h p hp)

/-- Global zeroth conservation law on `ℝ × ℝ`. -/
theorem isConservationLaw_yon0 {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    (h : IsYONSolve α β S L) : IsConservationLaw (yonDensity0 L) (yonFlux0 S) :=
  fun x t ↦ isConservationLawAt_yon0 (isYONSolve_iff.mp h x t)

/-- First conservation law `(ρ₁, f₁)` at `(x, t)` for any pointwise YON solution. -/
theorem isConservationLawAt_yon1 {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : IsYONSolveAt α β S L x t) :
    IsConservationLawAt (yonDensity1 α S L) (yonFlux1 α S L) x t := by
  rcases isYONSolveAt_iff.mp h with ⟨hSt, hSx, hdxS, hLx, hLt, h1, h2⟩
  have hρ_diff : DifferentiableAt ℝ (fun τ ↦ yonDensity1 α S L x τ) t :=
    (((hLt.pow 2).const_mul (α / 2)).sub
      (hasDerivAt_norm_sq hSt.hasDerivAt).differentiableAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by
        dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; simp only [yonDensity1_apply])
  have hf_diff : DifferentiableAt ℝ (fun ξ ↦ yonFlux1 α S L ξ t) x :=
    (((hLx.const_mul (-2 * α)).mul (hasDerivAt_norm_sq hSx.hasDerivAt).differentiableAt).sub
      ((hasDerivAt_conj_mul_im hSx.hasDerivAt hdxS.hasDerivAt).differentiableAt.const_mul 2)
      ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by
        dsimp only [Pi.sub_apply, Pi.mul_apply]; simp only [yonFlux1_apply])
  refine ⟨hρ_diff, hf_diff, ?_⟩
  rw [yon1_multiplier_identity (β := β) hSt hSx hdxS hLx hLt, h1, h2]; simp

/-- First conservation law on any spacetime set `Ω`. -/
theorem isConservationLawOn_yon1 {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (h : IsYONSolveOn α β S L Ω) :
    IsConservationLawOn (yonDensity1 α S L) (yonFlux1 α S L) Ω :=
  fun p hp ↦ isConservationLawAt_yon1 (isYONSolveOn_iff.mp h p hp)

/-- Global first conservation law on `ℝ × ℝ`. -/
theorem isConservationLaw_yon1 {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    (h : IsYONSolve α β S L) : IsConservationLaw (yonDensity1 α S L) (yonFlux1 α S L) :=
  fun x t ↦ isConservationLawAt_yon1 (isYONSolve_iff.mp h x t)

/-! ### Higher-order conservation laws `k = 2, 3, 4` via Schwarz symmetry -/

/-- Second conservation law `(ρ₂, f₂)` at `(x, t)` for `C³`/`C²` local YON solutions. -/
theorem isConservationLawAt_yon2 {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ}
    (hS : ContDiffAt ℝ 3 (Function.uncurry S) (x, t))
    (hL : ContDiffAt ℝ 2 (Function.uncurry L) (x, t))
    (hsol : ∀ᶠ p in 𝓝 (x, t), IsYONSolveAt α β S L p.1 p.2) :
    IsConservationLawAt (yonDensity2 α β S L) (yonFlux2 α β S L) x t := by
  have hpt := hsol.self_of_nhds
  have hS_c2 : ContDiffAt ℝ 2 (Function.uncurry S) (x, t) := hS.of_le (by norm_num)
  have hS_t := hpt.hasDerivAt_S_t
  have hS_x := hasDerivAt_x_of_contDiffAt (hS.of_le (by norm_num))
  have hSx_x := hasDerivAt_dx_x_of_contDiffAt hS_c2
  have hnorm_t := hasDerivAt_norm_sq hS_t
  have him_t := hasDerivAt_conj_mul_im hS_t (hasDerivAt_dx_t_of_contDiffAt hS_c2)
  have him_x := hasDerivAt_conj_mul_im hS_x hSx_x
  have hρ_t := (((hpt.hasDerivAt_L_t.const_mul (2 * α ^ 2)).mul hnorm_t).sub
    (hnorm_t.const_mul β)).add (him_t.const_mul (2 * α))
  have hf_x := ((((hasDerivAt_norm_sq hSx_x).const_mul (2 * α)).sub
    ((hasDerivAt_conj_mul_re hS_x (hasDerivAt_dxx_x_of_contDiffAt hS)).const_mul (2 * α))).add
    (((hasDerivAt_x_of_contDiffAt (hL.of_le (by norm_num))).const_mul (4 * α ^ 2)).mul
      him_x)).sub (him_x.const_mul (2 * β))
  refine isConservationLawAt_of_hasDerivAt hρ_t hf_x ?_
  rw [dx_dt_S_formula hS hL hsol]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]; ring

/-- Second conservation law on an open spacetime set `Ω`. -/
theorem isConservationLawOn_yon2 {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 3 (Function.uncurry S) Ω)
    (hL : ContDiffOn ℝ 2 (Function.uncurry L) Ω) (hsol : IsYONSolveOn α β S L Ω) :
    IsConservationLawOn (yonDensity2 α β S L) (yonFlux2 α β S L) Ω :=
  fun _ hp ↦ isConservationLawAt_yon2 (hS.contDiffAt (hΩ.mem_nhds hp))
    (hL.contDiffAt (hΩ.mem_nhds hp))
    (Filter.Eventually.mono (hΩ.mem_nhds hp) fun q hq ↦ isYONSolveOn_iff.mp hsol q hq)

/-- Global second conservation law on `ℝ × ℝ`. -/
theorem isConservationLaw_yon2 {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    (hS : ContDiff ℝ 3 (Function.uncurry S)) (hL : ContDiff ℝ 2 (Function.uncurry L))
    (hsol : IsYONSolve α β S L) : IsConservationLaw (yonDensity2 α β S L) (yonFlux2 α β S L) :=
  fun x t ↦ isConservationLawAt_yon2 (x := x) (t := t) hS.contDiffAt hL.contDiffAt
    (Filter.Eventually.of_forall fun p ↦ isYONSolve_iff.mp hsol p.1 p.2)

/-- Third conservation law `(ρ₃, f₃)` at `(x, t)` for `C³`/`C²` local YON solutions. -/
theorem isConservationLawAt_yon3 {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ}
    (hS : ContDiffAt ℝ 3 (Function.uncurry S) (x, t))
    (hL : ContDiffAt ℝ 2 (Function.uncurry L) (x, t))
    (hsol : ∀ᶠ p in 𝓝 (x, t), IsYONSolveAt α β S L p.1 p.2) :
    IsConservationLawAt (yonDensity3 α β S L) (yonFlux3 α β S L) x t := by
  have hpt := hsol.self_of_nhds
  have hS_c2 : ContDiffAt ℝ 2 (Function.uncurry S) (x, t) := hS.of_le (by norm_num)
  have hS_t := hpt.hasDerivAt_S_t; have hL_t := hpt.hasDerivAt_L_t
  have hS_x := hasDerivAt_x_of_contDiffAt (hS.of_le (by norm_num))
  have hSx_x := hasDerivAt_dx_x_of_contDiffAt hS_c2
  have hL_x := hasDerivAt_x_of_contDiffAt (hL.of_le (by norm_num))
  have hnorm_t := hasDerivAt_norm_sq hS_t; have hnorm_x := hasDerivAt_norm_sq hS_x
  have him_t := hasDerivAt_conj_mul_im hS_t (hasDerivAt_dx_t_of_contDiffAt hS_c2)
  have him_x := hasDerivAt_conj_mul_im hS_x hSx_x
  have hid_t : HasDerivAt (fun τ : ℝ ↦ τ) 1 t := hasDerivAt_id t
  have hid_x : HasDerivAt (fun ξ : ℝ ↦ ξ) 1 x := hasDerivAt_id x
  have hρ_t := (((((((hid_t.const_mul (2 * α ^ 2)).mul hL_t).mul hnorm_t).add
    ((hL_t.pow 2).const_mul ((α ^ 2 / 2) * x))).sub (hL_t.const_mul ((β / 2) * x))).sub
    ((hid_t.const_mul β).mul hnorm_t)).sub (hnorm_t.const_mul (α * x))).add
    ((hid_t.const_mul (2 * α)).mul him_t)
  have hf_x := (((((((((hid_x.const_mul (-2 * α ^ 2)).mul hL_x).mul hnorm_x).add
    ((hid_x.const_mul β).mul hnorm_x)).add ((hL_x.const_mul (4 * α ^ 2 * t)).mul him_x)).add
    ((hasDerivAt_norm_sq hSx_x).const_mul (2 * α * t))).sub
    ((hid_x.const_mul (2 * α)).mul him_x)).sub (him_x.const_mul (2 * β * t))).sub
    ((hasDerivAt_conj_mul_re hS_x (hasDerivAt_dxx_x_of_contDiffAt hS)).const_mul (2 * α * t)))
  refine isConservationLawAt_of_hasDerivAt hρ_t hf_x ?_
  rw [dx_dt_S_formula hS hL hsol]
  simp only [Pi.mul_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]; ring

/-- Third conservation law on an open spacetime set `Ω`. -/
theorem isConservationLawOn_yon3 {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 3 (Function.uncurry S) Ω)
    (hL : ContDiffOn ℝ 2 (Function.uncurry L) Ω) (hsol : IsYONSolveOn α β S L Ω) :
    IsConservationLawOn (yonDensity3 α β S L) (yonFlux3 α β S L) Ω :=
  fun _ hp ↦ isConservationLawAt_yon3 (hS.contDiffAt (hΩ.mem_nhds hp))
    (hL.contDiffAt (hΩ.mem_nhds hp))
    (Filter.Eventually.mono (hΩ.mem_nhds hp) fun q hq ↦ isYONSolveOn_iff.mp hsol q hq)

/-- Global third conservation law on `ℝ × ℝ`. -/
theorem isConservationLaw_yon3 {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    (hS : ContDiff ℝ 3 (Function.uncurry S)) (hL : ContDiff ℝ 2 (Function.uncurry L))
    (hsol : IsYONSolve α β S L) : IsConservationLaw (yonDensity3 α β S L) (yonFlux3 α β S L) :=
  fun x t ↦ isConservationLawAt_yon3 (x := x) (t := t) hS.contDiffAt hL.contDiffAt
    (Filter.Eventually.of_forall fun p ↦ isYONSolve_iff.mp hsol p.1 p.2)

/-- Fourth conservation law `(ρ₄, f₄)` at `(x, t)` for `C³`/`C²` local YON solutions. -/
theorem isConservationLawAt_yon4 {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ}
    (hS : ContDiffAt ℝ 3 (Function.uncurry S) (x, t))
    (hL : ContDiffAt ℝ 2 (Function.uncurry L) (x, t))
    (hsol : ∀ᶠ p in 𝓝 (x, t), IsYONSolveAt α β S L p.1 p.2) :
    IsConservationLawAt (yonDensity4 α β S L) (yonFlux4 α β S L) x t := by
  have hpt := hsol.self_of_nhds
  have hS_c2 : ContDiffAt ℝ 2 (Function.uncurry S) (x, t) := hS.of_le (by norm_num)
  have hS_t := hpt.hasDerivAt_S_t; have hL_t := hpt.hasDerivAt_L_t
  have hSx_t := hasDerivAt_dx_t_of_contDiffAt hS_c2
  have hS_x := hasDerivAt_x_of_contDiffAt (hS.of_le (by norm_num))
  have hSx_x := hasDerivAt_dx_x_of_contDiffAt hS_c2
  have hSxx_x := hasDerivAt_dxx_x_of_contDiffAt hS
  have hL_x := hasDerivAt_x_of_contDiffAt (hL.of_le (by norm_num))
  have hnorm_t := hasDerivAt_norm_sq hS_t; have him_t := hasDerivAt_conj_mul_im hS_t hSx_t
  have hnorm_x := hasDerivAt_norm_sq hS_x; have hnormSx_x := hasDerivAt_norm_sq hSx_x
  have him_x := hasDerivAt_conj_mul_im hS_x hSx_x
  have hre_xx := hasDerivAt_conj_mul_re hS_x hSxx_x
  have hρ_t1 := ((((hL_t.pow 4).const_mul ((1 / 2 : ℝ) * α ^ 5)).sub
    (((hL_t.pow 2).const_mul (2 * α ^ 4)).mul hnorm_t)).sub
    ((hL_t.pow 3).const_mul (α ^ 3 * β))).add ((hnorm_t.pow 2).const_mul (2 * α ^ 3))
  have hρ_t := ((((hρ_t1.add ((hL_t.const_mul (4 * α ^ 3)).mul him_t)).sub
    (((hasDerivAt_dx_t_of_contDiffAt hL).pow 2).const_mul ((1 / 2 : ℝ) * α ^ 3))).add
    (hnorm_t.const_mul (2 * β ^ 2))).sub (him_t.const_mul (4 * α * β))).add
    ((hasDerivAt_norm_sq hSx_t).const_mul (4 * α ^ 2))
  have hf_x1 := ((((hL_x.pow 2).const_mul (6 * α ^ 3 * β)).mul hnorm_x).add
    ((hL_x.const_mul (8 * α ^ 4)).mul (hnorm_x.pow 2))).sub
    ((hnorm_x.pow 2).const_mul (4 * α ^ 2 * β))
  have hf_x2 := ((((hf_x1.sub (hnormSx_x.const_mul (4 * α * β))).add
    ((hL_x.const_mul (4 * α ^ 3)).mul hnormSx_x)).sub
    (((hL_x.pow 3).const_mul (4 * α ^ 5)).mul hnorm_x)).add
    ((hnorm_x.const_mul (8 * α ^ 3)).mul him_x)).add (him_x.const_mul (4 * β ^ 2))
  have hf_x := ((((hf_x2.sub (((hL_x.pow 2).const_mul (4 * α ^ 4)).mul him_x)).add
    (((hasDerivAt_dx_x_of_contDiffAt hL).const_mul (8 * α ^ 3)).mul
      (hasDerivAt_conj_mul_re hS_x hSx_x))).add (hre_xx.const_mul (4 * α * β))).sub
    ((hL_x.const_mul (4 * α ^ 3)).mul hre_xx)).add
    ((hasDerivAt_conj_mul_im hSx_x hSxx_x).const_mul (8 * α ^ 2))
  refine isConservationLawAt_of_hasDerivAt
    (hρ_t.congr_of_eventuallyEq (f₁ := fun τ ↦ yonDensity4 α β S L x τ)
      (Filter.Eventually.of_forall fun τ ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
        simp only [yonDensity4_apply]; ring))
    (hf_x.congr_of_eventuallyEq (f₁ := fun ξ ↦ yonFlux4 α β S L ξ t)
      (Filter.Eventually.of_forall fun ξ ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
        simp only [yonFlux4_apply]; ring)) ?_
  rw [dx_dt_S_formula hS hL hsol, dx_dt_L_formula hS_c2 hsol]
  simp only [Pi.pow_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]; ring

/-- Fourth conservation law on an open spacetime set `Ω`. -/
theorem isConservationLawOn_yon4 {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 3 (Function.uncurry S) Ω)
    (hL : ContDiffOn ℝ 2 (Function.uncurry L) Ω) (hsol : IsYONSolveOn α β S L Ω) :
    IsConservationLawOn (yonDensity4 α β S L) (yonFlux4 α β S L) Ω :=
  fun _ hp ↦ isConservationLawAt_yon4 (hS.contDiffAt (hΩ.mem_nhds hp))
    (hL.contDiffAt (hΩ.mem_nhds hp))
    (Filter.Eventually.mono (hΩ.mem_nhds hp) fun q hq ↦ isYONSolveOn_iff.mp hsol q hq)

/-- Global fourth conservation law on `ℝ × ℝ`. -/
theorem isConservationLaw_yon4 {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    (hS : ContDiff ℝ 3 (Function.uncurry S)) (hL : ContDiff ℝ 2 (Function.uncurry L))
    (hsol : IsYONSolve α β S L) : IsConservationLaw (yonDensity4 α β S L) (yonFlux4 α β S L) :=
  fun x t ↦ isConservationLawAt_yon4 (x := x) (t := t) hS.contDiffAt hL.contDiffAt
    (Filter.Eventually.of_forall fun p ↦ isYONSolve_iff.mp hsol p.1 p.2)

/-! ### Plane-wave family and simultaneous non-vacuity witness -/

/-- Plane-wave short-wave field `S(x, t) = A * exp(i (k x - ω t))`. -/
noncomputable def planeWaveS (A k ω x t : ℝ) : ℂ :=
  (A : ℂ) * Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ))

/-- Unfolding identity for `planeWaveS`. -/
theorem planeWaveS_def (A k ω : ℝ) :
    planeWaveS A k ω =
      fun x t ↦ (A : ℂ) * Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `planeWaveS`. -/
@[simp, grind =]
theorem planeWaveS_apply (A k ω x t : ℝ) :
    planeWaveS A k ω x t =
      (A : ℂ) * Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ)) := by rfl

/-- Constant long-wave background `L(x, t) = L₀`. -/
def planeWaveL (L₀ _ _ : ℝ) : ℝ := L₀

/-- Unfolding identity for `planeWaveL`. -/
theorem planeWaveL_def (L₀ : ℝ) : planeWaveL L₀ = fun _ _ ↦ L₀ := by rfl

/-- Pointwise evaluation of `planeWaveL`. -/
@[simp, grind =]
theorem planeWaveL_apply (L₀ x t : ℝ) : planeWaveL L₀ x t = L₀ := by rfl

/-- Analytic (`C^ω`) spacetime regularity of `planeWaveS`. -/
theorem contDiff_planeWaveS (A k ω : ℝ) : ContDiff ℝ ⊤ (Function.uncurry (planeWaveS A k ω)) := by
  have hphase : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Complex.I * ((k * p.1 - ω * p.2 : ℝ) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub (contDiff_const.mul contDiff_snd)))
  rw [show Function.uncurry (planeWaveS A k ω) = fun p : ℝ × ℝ ↦
      (A : ℂ) * Complex.exp (Complex.I * ((k * p.1 - ω * p.2 : ℝ) : ℂ)) by funext p; rfl]
  exact contDiff_const.mul hphase.cexp

/-- Analytic (`C^ω`) spacetime regularity of `planeWaveL`. -/
theorem contDiff_planeWaveL (L₀ : ℝ) : ContDiff ℝ ⊤ (Function.uncurry (planeWaveL L₀)) := by
  rw [show Function.uncurry (planeWaveL L₀) = fun _ : ℝ × ℝ ↦ L₀ by funext p; rfl]
  exact contDiff_const

/-- The plane wave `(planeWaveS A k ω, planeWaveL L₀)` solves the YON system globally whenever the
dispersion relation `ω - k² + α² L₀² - β L₀ - 2 α A² = 0` holds. -/
theorem isYONSolve_planeWave {α β A k ω L₀ : ℝ}
    (hdisp : ω - k ^ 2 + α ^ 2 * L₀ ^ 2 - β * L₀ - 2 * α * A ^ 2 = 0) :
    IsYONSolve α β (planeWaveS A k ω) (planeWaveL L₀) := by
  rw [isYONSolve_iff]; intro x t
  have hSt : HasDerivAt (fun τ ↦ planeWaveS A k ω x τ)
      (-(Complex.I * (ω : ℂ)) * planeWaveS A k ω x t) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ k * x - ω * τ) (-ω) t :=
      (((hasDerivAt_const t (k * x)).sub ((hasDerivAt_id t).const_mul ω)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact (((hasDerivAt_ofReal_comp h1).const_mul Complex.I).cexp.const_mul (A : ℂ)).congr_deriv
      (by simp [planeWaveS_apply]; ring)
  have hSx_fn : ∀ ξ, HasDerivAt (fun u ↦ planeWaveS A k ω u t)
      (Complex.I * (k : ℂ) * planeWaveS A k ω ξ t) ξ := fun ξ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ k * u - ω * t) k ξ :=
      ((((hasDerivAt_id ξ).const_mul k).sub (hasDerivAt_const ξ (ω * t))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact (((hasDerivAt_ofReal_comp h1).const_mul Complex.I).cexp.const_mul (A : ℂ)).congr_deriv
      (by simp [planeWaveS_apply]; ring)
  have hSxx : HasDerivAt (fun ξ ↦ Complex.I * (k : ℂ) * planeWaveS A k ω ξ t)
      (-((k ^ 2 : ℝ) : ℂ) * planeWaveS A k ω x t) x :=
    ((hSx_fn x).const_mul (Complex.I * (k : ℂ))).congr_deriv (by
      push_cast; rw [show Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * planeWaveS A k ω x t) =
        (Complex.I * Complex.I) * (k : ℂ) ^ 2 * planeWaveS A k ω x t by ring,
        Complex.I_mul_I]; ring)
  have hnorm : ‖planeWaveS A k ω x t‖ ^ 2 = A ^ 2 := by
    rw [planeWaveS_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖Complex.exp (Complex.I * ((k * x - ω * t : ℝ) : ℂ))‖ = 1 by
        simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (k * x - ω * t), mul_one, sq_abs]
  refine isYONSolveAt_of_hasDerivAt hSt (Filter.Eventually.of_forall hSx_fn) rfl hSxx
    (hasDerivAt_const x L₀) (hasDerivAt_const t L₀) ?_ ?_
  · rw [planeWaveL_apply, hnorm, show α ^ 2 * L₀ ^ 2 - β * L₀ - 2 * α * A ^ 2 = k ^ 2 - ω by
        linarith]
    simp only [Complex.ofReal_zero, mul_zero, zero_add]; push_cast
    rw [show Complex.I * (-(Complex.I * (ω : ℂ)) * planeWaveS A k ω x t) =
      -(Complex.I * Complex.I) * (ω : ℂ) * planeWaveS A k ω x t by ring, Complex.I_mul_I]; ring
  · have hconj : starRingEnd ℂ (planeWaveS A k ω x t) * planeWaveS A k ω x t =
        ((A ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul', ← Complex.ofReal_pow, hnorm]
    rw [show starRingEnd ℂ (planeWaveS A k ω x t) * (Complex.I * (k : ℂ) * planeWaveS A k ω x t) =
        Complex.I * (k : ℂ) * (starRingEnd ℂ (planeWaveS A k ω x t) * planeWaveS A k ω x t) by
          ring, hconj]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- Simultaneous non-vacuity witness: the non-constant analytic plane wave
`S(x, t) = exp(i (x - 3 t))`, `L(x, t) = 1` solves the YON system (`α = 1`, `β = 1`) and satisfies
all five global conservation laws `k = 0, 1, 2, 3, 4`. -/
theorem nonvacuity_conservationLaws_planeWave :
    planeWaveS 1 1 3 0 0 ≠ planeWaveS 1 1 3 Real.pi 0 ∧
      ContDiff ℝ ⊤ (Function.uncurry (planeWaveS 1 1 3)) ∧
      ContDiff ℝ ⊤ (Function.uncurry (planeWaveL 1)) ∧
      IsYONSolve 1 1 (planeWaveS 1 1 3) (planeWaveL 1) ∧
      IsConservationLaw (yonDensity0 (planeWaveL 1)) (yonFlux0 (planeWaveS 1 1 3)) ∧
      IsConservationLaw (yonDensity1 1 (planeWaveS 1 1 3) (planeWaveL 1))
        (yonFlux1 1 (planeWaveS 1 1 3) (planeWaveL 1)) ∧
      IsConservationLaw (yonDensity2 1 1 (planeWaveS 1 1 3) (planeWaveL 1))
        (yonFlux2 1 1 (planeWaveS 1 1 3) (planeWaveL 1)) ∧
      IsConservationLaw (yonDensity3 1 1 (planeWaveS 1 1 3) (planeWaveL 1))
        (yonFlux3 1 1 (planeWaveS 1 1 3) (planeWaveL 1)) ∧
      IsConservationLaw (yonDensity4 1 1 (planeWaveS 1 1 3) (planeWaveL 1))
        (yonFlux4 1 1 (planeWaveS 1 1 3) (planeWaveL 1)) := by
  have hS_top := contDiff_planeWaveS 1 1 3; have hL_top := contDiff_planeWaveL 1
  have hsol : IsYONSolve 1 1 (planeWaveS 1 1 3) (planeWaveL 1) := isYONSolve_planeWave (by norm_num)
  have hne : planeWaveS 1 1 3 0 0 ≠ planeWaveS 1 1 3 Real.pi 0 := by
    simp only [planeWaveS_apply, mul_zero, sub_zero, one_mul, Complex.ofReal_zero,
      Complex.exp_zero, Complex.ofReal_one]
    rw [show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]
    norm_num
  refine ⟨hne, hS_top, hL_top, hsol, isConservationLaw_yon0 hsol, isConservationLaw_yon1 hsol,
    isConservationLaw_yon2 (hS_top.of_le le_top) (hL_top.of_le le_top) hsol,
    isConservationLaw_yon3 (hS_top.of_le le_top) (hL_top.of_le le_top) hsol,
    isConservationLaw_yon4 (hS_top.of_le le_top) (hL_top.of_le le_top) hsol⟩

end Papers.arxiv_2207_02499
