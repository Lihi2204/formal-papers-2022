module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "PDM Klein-Gordon particles
   in Som-Raychaudhuri cosmic string spacetime with space-like dislocation and a non-uniform
   magnetic field: spacetime associated degeneracies, vorticity-energy, and charge-energy
   correlations", arXiv:2211.00932 (v2), https://arxiv.org/abs/2211.00932, DOI:
   https://doi.org/10.1142/S0219887823502213. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2211_00932.SpacetimeMetric

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Klein-Gordon Covariant Operators on Som-Raychaudhuri Dislocation Spacetime

Formalization of the covariant 4D Klein-Gordon operators (`e5`, `e6`, `e7`, `e8`) and Section 2
parameter definitions from Section 2 of Omar Mustafa (`arXiv:2211.00932v2`):

1. Coordinate partial derivatives `coordPartial`, `coordPartialReal` on `EuclideanSpace ℝ (Fin 4)`.
2. Section 2 gauge, PDM, and spectral parameter definitions (`e10`–`e13`): `kgMassShiftDeriv`,
   `kgVectorPotential`, `kgMagGaugePhi`, `kgEffMagB`, `kgIrrationalL`, `kgEffFreqSq`,
   `kgEffPotentialM`, `kgSpectralLambda`.
3. Gauge- and PDM-covariant derivatives `kgCovDeriv` (`e7`), symmetric radial inner factor
   `kgRadialAdjointDeriv`, divergence-form Klein-Gordon operator `kgOperatorE5` (`e5`), expanded
   covariant operator `kgOperatorE6` (`e6`), literal typeset `kgOperatorE8Literal` (`e8`), and
   repaired `kgOperatorE8Repaired`.
4. Proof of `(e5) = (e6)` (`kgOperatorE5_eq_kgOperatorE6`) for `C²` wavefunctions `Ψ`.

## Main declarations

* `Papers.arxiv_2211_00932.coordPartial`, `Papers.arxiv_2211_00932.coordPartialReal`.
* `Papers.arxiv_2211_00932.kgMassShiftDeriv`, `Papers.arxiv_2211_00932.kgVectorPotential`,
  `Papers.arxiv_2211_00932.kgMagGaugePhi`, `Papers.arxiv_2211_00932.kgEffMagB`,
  `Papers.arxiv_2211_00932.kgIrrationalL`, `Papers.arxiv_2211_00932.kgEffFreqSq`,
  `Papers.arxiv_2211_00932.kgEffPotentialM`, `Papers.arxiv_2211_00932.kgSpectralLambda`.
* `Papers.arxiv_2211_00932.kgCovDeriv`, `Papers.arxiv_2211_00932.kgRadialAdjointDeriv`,
  `Papers.arxiv_2211_00932.kgOperatorE5`, `Papers.arxiv_2211_00932.kgOperatorE6`,
  `Papers.arxiv_2211_00932.kgOperatorE8Literal`,
  `Papers.arxiv_2211_00932.kgOperatorE8Repaired`.
* `Papers.arxiv_2211_00932.kgOperatorE5_eq_kgOperatorE6`.

## Source correspondence

* `GodelPDM1.tex` Section 2 (`arXiv:2211.00932v2`):
  - `e5` (`L118-121`): `kgCovDeriv`, `kgOperatorE5`.
  - `e6` (`L124-133`): `kgOperatorE6`, `kgOperatorE5_eq_kgOperatorE6`.
  - `e7` (`L137-141`): `kgCovDeriv`, `kgMassShiftDeriv`.
  - `e8` (`L143-154`): `kgOperatorE8Literal`, `kgOperatorE8Repaired`, `kgRadialAdjointDeriv`.
  - `e10` (`L162-167`): `kgVectorPotential`, `kgMagGaugePhi`, `kgEffMagB`.
  - `e12`, `e13` (`L175-185`): `kgEffPotentialM`, `kgEffFreqSq`, `kgSpectralLambda`,
    `kgIrrationalL`.

## Source notes

See `Papers/arxiv_2211_00932/DalembertianBridge.lean` and `Papers/arxiv_2211_00932/README.md` for
Section 2 operator ordering and typographical counterexamples distinguishing `(e6)`, literal `(e8)`,
and the repaired operator.
-/

public section

noncomputable section

open Filter Manifold Matrix Set Topology TopologicalSpace
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2211_00932

/-! ### 1. Coordinate Partial Derivatives and Section 2 Parameters -/

/-- Coordinate partial derivative `∂_μ f(x)` along the `μ`-th standard axis of
`EuclideanSpace ℝ (Fin 4)` (`0 = t, 1 = r, 2 = φ, 3 = z`). -/
def coordPartial (μ : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) 0

theorem coordPartial_def (μ : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → ℂ) :
    coordPartial μ f =
      fun x ↦ deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) 0 := by rfl

@[simp, grind =]
theorem coordPartial_apply (μ : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    coordPartial μ f x =
      deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) 0 := by rfl

/-- Real-valued coordinate partial derivative `∂_μ f(x)` along the `μ`-th standard axis of
`EuclideanSpace ℝ (Fin 4)`. -/
def coordPartialReal (μ : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) 0

theorem coordPartialReal_def (μ : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → ℝ) :
    coordPartialReal μ f =
      fun x ↦ deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) 0 := by rfl

@[simp, grind =]
theorem coordPartialReal_apply (μ : Fin 4) (f : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    coordPartialReal μ f x =
      deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) 0 := by rfl

/-- Logarithmic mass-multiplier derivative `ℱ_r(r) = g'(r) / (4 g(r))` (`L135-136`). -/
def kgMassShiftDeriv (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv g r / (4 * g r)

theorem kgMassShiftDeriv_def (g : ℝ → ℝ) :
    kgMassShiftDeriv g = fun r ↦ deriv g r / (4 * g r) := by rfl

@[simp, grind =]
theorem kgMassShiftDeriv_apply (g : ℝ → ℝ) (r : ℝ) :
    kgMassShiftDeriv g r = deriv g r / (4 * g r) := by rfl

/-- Vector potential component `A_φ(r) = -(α B₀ / 2) r² + φ_B / (2π)` (`e10`). -/
def kgVectorPotential (α B₀ φB r : ℝ) : ℝ :=
  -(α * B₀ / 2) * r ^ 2 + φB / (2 * Real.pi)

theorem kgVectorPotential_def (α B₀ φB : ℝ) :
    kgVectorPotential α B₀ φB = fun r ↦ -(α * B₀ / 2) * r ^ 2 + φB / (2 * Real.pi) := by rfl

@[simp, grind =]
theorem kgVectorPotential_apply (α B₀ φB r : ℝ) :
    kgVectorPotential α B₀ φB r = -(α * B₀ / 2) * r ^ 2 + φB / (2 * Real.pi) := by rfl

/-- Aharonov-Bohm flux parameter `φ̃ = e φ_B / (2π)` (`e10`). -/
def kgMagGaugePhi (e φB : ℝ) : ℝ :=
  e * φB / (2 * Real.pi)

theorem kgMagGaugePhi_def (e φB : ℝ) : kgMagGaugePhi e φB = e * φB / (2 * Real.pi) := by rfl

/-- Effective magnetic parameter `B̃₀ = α e B₀` (`e10`). -/
def kgEffMagB (α e B₀ : ℝ) : ℝ :=
  α * e * B₀

theorem kgEffMagB_def (α e B₀ : ℝ) : kgEffMagB α e B₀ = α * e * B₀ := by rfl

theorem e_mul_kgVectorPotential (α e B₀ φB r : ℝ) :
    e * kgVectorPotential α B₀ φB r =
      -(kgEffMagB α e B₀ / 2) * r ^ 2 + kgMagGaugePhi e φB := by
  simp only [kgVectorPotential_apply, kgEffMagB, kgMagGaugePhi]
  ring

/-- Irrational magnetic quantum number `ℒ = ℓ̃ - δ̃ k = (ℓ - φ̃)/α - (δ/α) k` (`e13`). -/
def kgIrrationalL (α δ e φB k : ℝ) (ℓ : ℤ) : ℝ :=
  ((ℓ : ℝ) - kgMagGaugePhi e φB) / α - (δ / α) * k

theorem kgIrrationalL_def (α δ e φB k : ℝ) (ℓ : ℤ) :
    kgIrrationalL α δ e φB k ℓ = ((ℓ : ℝ) - kgMagGaugePhi e φB) / α - (δ / α) * k := by rfl

/-- Squared oscillator frequency `Ω̃² = (Ω E + e B₀ / 2)²` (`e12`). -/
def kgEffFreqSq (Ω E e B₀ : ℝ) : ℝ :=
  (Ω * E + e * B₀ / 2) ^ 2

theorem kgEffFreqSq_def (Ω E e B₀ : ℝ) :
    kgEffFreqSq Ω E e B₀ = (Ω * E + e * B₀ / 2) ^ 2 := by rfl

/-- PDM effective radial potential `M(r)` (`e12`). -/
def kgEffPotentialM (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(3 / 16) * (deriv g r / g r) ^ 2 + (1 / 4) * (deriv (deriv g) r / g r) +
    deriv g r / (4 * r * g r)

theorem kgEffPotentialM_def (g : ℝ → ℝ) :
    kgEffPotentialM g = fun r ↦ -(3 / 16) * (deriv g r / g r) ^ 2 +
      (1 / 4) * (deriv (deriv g) r / g r) + deriv g r / (4 * r * g r) := by rfl

@[simp, grind =]
theorem kgEffPotentialM_apply (g : ℝ → ℝ) (r : ℝ) :
    kgEffPotentialM g r = -(3 / 16) * (deriv g r / g r) ^ 2 +
      (1 / 4) * (deriv (deriv g) r / g r) + deriv g r / (4 * r * g r) := by rfl

/-- Spectral parameter `λ = E² - 2 (Ω E + e B₀ / 2) ℒ - (k² + m₀²)` (`e13`). -/
def kgSpectralLambda (E Ω e B₀ k m₀ ℒ : ℝ) : ℝ :=
  E ^ 2 - 2 * (Ω * E + e * B₀ / 2) * ℒ - (k ^ 2 + m₀ ^ 2)

theorem kgSpectralLambda_def (E Ω e B₀ k m₀ ℒ : ℝ) :
    kgSpectralLambda E Ω e B₀ k m₀ ℒ =
      E ^ 2 - 2 * (Ω * E + e * B₀ / 2) * ℒ - (k ^ 2 + m₀ ^ 2) := by rfl

/-! ### 2. Covariant Derivative and 4D Klein-Gordon Operators (`e5`–`e8`) -/

/-- Gauge- and PDM-covariant derivative `D̃_μ` (`e7`):
`D̃_t = ∂_t`, `D̃_r = ∂_r + ℱ_r`, `D̃_φ = ∂_φ - i e A_φ`, `D̃_z = ∂_z`. -/
def kgCovDeriv (Aφ g : ℝ → ℝ) (e : ℝ) (μ : Fin 4)
    (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  match μ with
  | 0 => coordPartial 0 Ψ x
  | 1 => coordPartial 1 Ψ x + (kgMassShiftDeriv g (x 1) : ℂ) * Ψ x
  | 2 => coordPartial 2 Ψ x - Complex.I * (e * Aφ (x 1) : ℝ) * Ψ x
  | 3 => coordPartial 3 Ψ x

@[simp, grind =]
theorem kgCovDeriv_zero (Aφ g : ℝ → ℝ) (e : ℝ) (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    kgCovDeriv Aφ g e 0 Ψ x = coordPartial 0 Ψ x := by rfl

@[simp, grind =]
theorem kgCovDeriv_one (Aφ g : ℝ → ℝ) (e : ℝ) (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    kgCovDeriv Aφ g e 1 Ψ x =
      coordPartial 1 Ψ x + (kgMassShiftDeriv g (x 1) : ℂ) * Ψ x := by rfl

@[simp, grind =]
theorem kgCovDeriv_two (Aφ g : ℝ → ℝ) (e : ℝ) (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    kgCovDeriv Aφ g e 2 Ψ x =
      coordPartial 2 Ψ x - Complex.I * (e * Aφ (x 1) : ℝ) * Ψ x := by rfl

@[simp, grind =]
theorem kgCovDeriv_three (Aφ g : ℝ → ℝ) (e : ℝ) (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    kgCovDeriv Aφ g e 3 Ψ x = coordPartial 3 Ψ x := by rfl

/-- Symmetric inner radial factor `∂_r - ℱ_r` appearing in `(e8)`. -/
def kgRadialAdjointDeriv (g : ℝ → ℝ) (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  coordPartial 1 Ψ x - (kgMassShiftDeriv g (x 1) : ℂ) * Ψ x

@[simp, grind =]
theorem kgRadialAdjointDeriv_apply (g : ℝ → ℝ) (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    kgRadialAdjointDeriv g Ψ x =
      coordPartial 1 Ψ x - (kgMassShiftDeriv g (x 1) : ℂ) * Ψ x := by rfl

/-- Divergence form Klein-Gordon operator (`e5`) using `√(-g) = |α| r` and `D̃_μ`. -/
def kgOperatorE5 (α Ω δ m₀ e : ℝ) (Aφ g S : ℝ → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  (((|α| * x 1 : ℝ) : ℂ)⁻¹) *
    ∑ μ : Fin 4, kgCovDeriv Aφ g e μ
      (fun y ↦ ((|α| * y 1 : ℝ) : ℂ) *
        ∑ ν : Fin 4, (srDislocationContraMatrix α Ω δ (y 1) μ ν : ℂ) *
          kgCovDeriv Aφ g e ν Ψ y) x -
    (((m₀ + S (x 1)) ^ 2 : ℝ) : ℂ) * Ψ x

/-- Expanded covariant-derivative Klein-Gordon operator (`e6`) with `D̃_r` on both
radial factors. -/
def kgOperatorE6 (α Ω δ m₀ e : ℝ) (Aφ g S : ℝ → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ((Ω ^ 2 * x 1 ^ 2 - 1 : ℝ) : ℂ) * kgCovDeriv Aφ g e 0 (kgCovDeriv Aφ g e 0 Ψ) x -
    ((2 * Ω / α : ℝ) : ℂ) * kgCovDeriv Aφ g e 0 (kgCovDeriv Aφ g e 2 Ψ) x +
    ((2 * Ω * δ / α : ℝ) : ℂ) * kgCovDeriv Aφ g e 0 (kgCovDeriv Aφ g e 3 Ψ) x +
    ((x 1 : ℝ) : ℂ)⁻¹ * kgCovDeriv Aφ g e 1 (fun y ↦ (y 1 : ℂ) * kgCovDeriv Aφ g e 1 Ψ y) x +
    ((1 / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) * kgCovDeriv Aφ g e 2 (kgCovDeriv Aφ g e 2 Ψ) x -
    ((2 * δ / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) * kgCovDeriv Aφ g e 2 (kgCovDeriv Aφ g e 3 Ψ) x +
    ((1 + δ ^ 2 / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) * kgCovDeriv Aφ g e 3 (kgCovDeriv Aφ g e 3 Ψ) x -
    (((m₀ + S (x 1)) ^ 2 : ℝ) : ℂ) * Ψ x

/-- Literal typeset `(e8)` operator (omits `∂_t` in the second term; uses `(∂_r+ℱ_r) r (∂_r-ℱ_r)`).
-/
def kgOperatorE8Literal (α Ω δ m₀ e : ℝ) (Aφ g S : ℝ → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ((Ω ^ 2 * x 1 ^ 2 - 1 : ℝ) : ℂ) * coordPartial 0 (coordPartial 0 Ψ) x -
    ((2 * Ω / α : ℝ) : ℂ) * kgCovDeriv Aφ g e 2 Ψ x +
    ((2 * Ω * δ / α : ℝ) : ℂ) * coordPartial 0 (coordPartial 3 Ψ) x +
    ((x 1 : ℝ) : ℂ)⁻¹ *
      kgCovDeriv Aφ g e 1 (fun y ↦ (y 1 : ℂ) * kgRadialAdjointDeriv g Ψ y) x +
    ((1 / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) * kgCovDeriv Aφ g e 2 (kgCovDeriv Aφ g e 2 Ψ) x -
    ((2 * δ / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) * kgCovDeriv Aφ g e 2 (coordPartial 3 Ψ) x +
    ((1 + δ ^ 2 / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) * coordPartial 3 (coordPartial 3 Ψ) x -
    (((m₀ + S (x 1)) ^ 2 : ℝ) : ℂ) * Ψ x

/-- Repaired `(e8)` Klein-Gordon operator restoring `∂_t` in the cross term
`-(2Ω/α) ∂_t (∂_φ - i e A_φ)` alongside the symmetric PDM radial operator
`(1/r)(∂_r + ℱ_r) r (∂_r - ℱ_r)`. -/
def kgOperatorE8Repaired (α Ω δ m₀ e : ℝ) (Aφ g S : ℝ → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ((Ω ^ 2 * x 1 ^ 2 - 1 : ℝ) : ℂ) * coordPartial 0 (coordPartial 0 Ψ) x -
    ((2 * Ω / α : ℝ) : ℂ) * coordPartial 0 (kgCovDeriv Aφ g e 2 Ψ) x +
    ((2 * Ω * δ / α : ℝ) : ℂ) * coordPartial 0 (coordPartial 3 Ψ) x +
    ((x 1 : ℝ) : ℂ)⁻¹ *
      kgCovDeriv Aφ g e 1 (fun y ↦ (y 1 : ℂ) * kgRadialAdjointDeriv g Ψ y) x +
    ((1 / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) * kgCovDeriv Aφ g e 2 (kgCovDeriv Aφ g e 2 Ψ) x -
    ((2 * δ / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) * kgCovDeriv Aφ g e 2 (coordPartial 3 Ψ) x +
    ((1 + δ ^ 2 / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) * coordPartial 3 (coordPartial 3 Ψ) x -
    (((m₀ + S (x 1)) ^ 2 : ℝ) : ℂ) * Ψ x

theorem kgOperatorE5_apply (α Ω δ m₀ e : ℝ) (Aφ g S : ℝ → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    kgOperatorE5 α Ω δ m₀ e Aφ g S Ψ x =
      (((|α| * x 1 : ℝ) : ℂ)⁻¹) *
        ∑ μ : Fin 4, kgCovDeriv Aφ g e μ
          (fun y ↦ ((|α| * y 1 : ℝ) : ℂ) *
            ∑ ν : Fin 4, (srDislocationContraMatrix α Ω δ (y 1) μ ν : ℂ) *
              kgCovDeriv Aφ g e ν Ψ y) x -
        (((m₀ + S (x 1)) ^ 2 : ℝ) : ℂ) * Ψ x := by rfl

theorem kgOperatorE6_apply (α Ω δ m₀ e : ℝ) (Aφ g S : ℝ → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    kgOperatorE6 α Ω δ m₀ e Aφ g S Ψ x =
      ((Ω ^ 2 * x 1 ^ 2 - 1 : ℝ) : ℂ) * kgCovDeriv Aφ g e 0 (kgCovDeriv Aφ g e 0 Ψ) x -
        ((2 * Ω / α : ℝ) : ℂ) * kgCovDeriv Aφ g e 0 (kgCovDeriv Aφ g e 2 Ψ) x +
        ((2 * Ω * δ / α : ℝ) : ℂ) * kgCovDeriv Aφ g e 0 (kgCovDeriv Aφ g e 3 Ψ) x +
        ((x 1 : ℝ) : ℂ)⁻¹ *
          kgCovDeriv Aφ g e 1 (fun y ↦ (y 1 : ℂ) * kgCovDeriv Aφ g e 1 Ψ y) x +
        ((1 / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) * kgCovDeriv Aφ g e 2 (kgCovDeriv Aφ g e 2 Ψ) x -
        ((2 * δ / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) *
          kgCovDeriv Aφ g e 2 (kgCovDeriv Aφ g e 3 Ψ) x +
        ((1 + δ ^ 2 / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) *
          kgCovDeriv Aφ g e 3 (kgCovDeriv Aφ g e 3 Ψ) x -
        (((m₀ + S (x 1)) ^ 2 : ℝ) : ℂ) * Ψ x := by rfl

theorem kgOperatorE8Literal_apply (α Ω δ m₀ e : ℝ) (Aφ g S : ℝ → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    kgOperatorE8Literal α Ω δ m₀ e Aφ g S Ψ x =
      ((Ω ^ 2 * x 1 ^ 2 - 1 : ℝ) : ℂ) * coordPartial 0 (coordPartial 0 Ψ) x -
        ((2 * Ω / α : ℝ) : ℂ) * kgCovDeriv Aφ g e 2 Ψ x +
        ((2 * Ω * δ / α : ℝ) : ℂ) * coordPartial 0 (coordPartial 3 Ψ) x +
        ((x 1 : ℝ) : ℂ)⁻¹ *
          kgCovDeriv Aφ g e 1 (fun y ↦ (y 1 : ℂ) * kgRadialAdjointDeriv g Ψ y) x +
        ((1 / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) * kgCovDeriv Aφ g e 2 (kgCovDeriv Aφ g e 2 Ψ) x -
        ((2 * δ / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) * kgCovDeriv Aφ g e 2 (coordPartial 3 Ψ) x +
        ((1 + δ ^ 2 / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) * coordPartial 3 (coordPartial 3 Ψ) x -
        (((m₀ + S (x 1)) ^ 2 : ℝ) : ℂ) * Ψ x := by rfl

theorem kgOperatorE8Repaired_apply (α Ω δ m₀ e : ℝ) (Aφ g S : ℝ → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    kgOperatorE8Repaired α Ω δ m₀ e Aφ g S Ψ x =
      ((Ω ^ 2 * x 1 ^ 2 - 1 : ℝ) : ℂ) * coordPartial 0 (coordPartial 0 Ψ) x -
        ((2 * Ω / α : ℝ) : ℂ) * coordPartial 0 (kgCovDeriv Aφ g e 2 Ψ) x +
        ((2 * Ω * δ / α : ℝ) : ℂ) * coordPartial 0 (coordPartial 3 Ψ) x +
        ((x 1 : ℝ) : ℂ)⁻¹ *
          kgCovDeriv Aφ g e 1 (fun y ↦ (y 1 : ℂ) * kgRadialAdjointDeriv g Ψ y) x +
        ((1 / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) * kgCovDeriv Aφ g e 2 (kgCovDeriv Aφ g e 2 Ψ) x -
        ((2 * δ / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) * kgCovDeriv Aφ g e 2 (coordPartial 3 Ψ) x +
        ((1 + δ ^ 2 / (α ^ 2 * x 1 ^ 2) : ℝ) : ℂ) * coordPartial 3 (coordPartial 3 Ψ) x -
        (((m₀ + S (x 1)) ^ 2 : ℝ) : ℂ) * Ψ x := by rfl

/-! ### 3. Partial Derivative Calculus Helpers and `(e5)` = `(e6)` Equivalence -/

private lemma add_smul_basis_coord (x : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) (t : ℝ) :
    (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ) ν =
      x ν + if ν = μ then t else 0 := by
  simp [EuclideanSpace.basisFun_apply]

private lemma add_smul_basis_eq_of_ne (x : EuclideanSpace ℝ (Fin 4)) {μ ν : Fin 4} (h : ν ≠ μ)
    (t : ℝ) :
    (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ) ν = x ν := by
  rw [add_smul_basis_coord]
  simp [h]

private lemma coordPartial_eq_fderiv {μ : Fin 4} {f : EuclideanSpace ℝ (Fin 4) → ℂ}
    {x : EuclideanSpace ℝ (Fin 4)} (hf : DifferentiableAt ℝ f x) :
    coordPartial μ f x = fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ μ) := by
  rw [coordPartial_apply]
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)
      (EuclideanSpace.basisFun (Fin 4) ℝ μ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.basisFun (Fin 4) ℝ μ)).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x)
      (x + (0 : ℝ) • EuclideanSpace.basisFun (Fin 4) ℝ μ) := by
    simpa using hf.hasFDerivAt
  change deriv (f ∘ fun t : ℝ ↦ x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ) 0 = _
  exact (hf0.comp_hasDerivAt (0 : ℝ) hline).deriv

private lemma fderiv_apply_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E → E →L[ℝ] F) (v u : E) {x : E}
    (hL : DifferentiableAt ℝ L x) :
    fderiv ℝ (fun y ↦ L y v) x u = fderiv ℝ L x u v := by
  have hd := hL.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  rw [hd.fderiv]
  simp

private lemma kgCovDeriv_zero_fun (Aφ g : ℝ → ℝ) (e : ℝ) (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ) :
    kgCovDeriv Aφ g e 0 Ψ = coordPartial 0 Ψ := by
  funext y; simp

private lemma kgCovDeriv_two_fun (Aφ g : ℝ → ℝ) (e : ℝ) (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ) :
    kgCovDeriv Aφ g e 2 Ψ =
      fun y ↦ coordPartial 2 Ψ y - Complex.I * (e * Aφ (y 1) : ℝ) * Ψ y := by
  funext y; simp

private lemma kgCovDeriv_three_fun (Aφ g : ℝ → ℝ) (e : ℝ) (Ψ : EuclideanSpace ℝ (Fin 4) → ℂ) :
    kgCovDeriv Aφ g e 3 Ψ = coordPartial 3 Ψ := by
  funext y; simp

private lemma coordPartial_add {μ : Fin 4} {f h : EuclideanSpace ℝ (Fin 4) → ℂ}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hf : DifferentiableAt ℝ (fun t : ℝ ↦ f (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) 0)
    (hh : DifferentiableAt ℝ (fun t : ℝ ↦ h (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) 0) :
    coordPartial μ (fun y ↦ f y + h y) x = coordPartial μ f x + coordPartial μ h x := by
  rw [coordPartial_apply, coordPartial_apply, coordPartial_apply]
  exact (hf.hasDerivAt.add hh.hasDerivAt).deriv

private lemma coordPartial_sub {μ : Fin 4} {f h : EuclideanSpace ℝ (Fin 4) → ℂ}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hf : DifferentiableAt ℝ (fun t : ℝ ↦ f (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) 0)
    (hh : DifferentiableAt ℝ (fun t : ℝ ↦ h (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) 0) :
    coordPartial μ (fun y ↦ f y - h y) x = coordPartial μ f x - coordPartial μ h x := by
  rw [coordPartial_apply, coordPartial_apply, coordPartial_apply]
  exact (hf.hasDerivAt.sub hh.hasDerivAt).deriv

private lemma coordPartial_radial_factor {μ : Fin 4} (hμ : μ ≠ 1) (φ : ℝ → ℂ)
    (f : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    coordPartial μ (fun y ↦ φ (y 1) * f y) x = φ (x 1) * coordPartial μ f x := by
  have heq : (fun t : ℝ ↦ φ ((x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ) 1) *
        f (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) =
      fun t : ℝ ↦ φ (x 1) * f (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ) := by
    funext t
    rw [add_smul_basis_eq_of_ne x hμ.symm t]
  rw [coordPartial_apply, heq, deriv_const_mul_field (φ (x 1)), coordPartial_apply]

private lemma differentiable_coordPartial_of_contDiff {Ψ : EuclideanSpace ℝ (Fin 4) → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (μ : Fin 4) : Differentiable ℝ (coordPartial μ Ψ) := by
  have hΨd : Differentiable ℝ Ψ := hΨ.differentiable (by norm_num)
  have hΨ2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) Ψ := by
    simpa [one_add_one_eq_two] using hΨ
  have hfderiv_d : Differentiable ℝ (fderiv ℝ Ψ) :=
    ((contDiff_succ_iff_fderiv.mp hΨ2).2.2).differentiable one_ne_zero
  have hEq : coordPartial μ Ψ =
      fun y ↦ fderiv ℝ Ψ y (EuclideanSpace.basisFun (Fin 4) ℝ μ) :=
    funext fun y ↦ coordPartial_eq_fderiv (hΨd y)
  rw [hEq]
  exact hfderiv_d.clm_apply (differentiable_const _)

private lemma coordPartial_comm {Ψ : EuclideanSpace ℝ (Fin 4) → ℂ} (hΨ : ContDiff ℝ 2 Ψ)
    (μ ν : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    coordPartial μ (coordPartial ν Ψ) x = coordPartial ν (coordPartial μ Ψ) x := by
  let eμ := EuclideanSpace.basisFun (Fin 4) ℝ μ
  let eν := EuclideanSpace.basisFun (Fin 4) ℝ ν
  have hΨd : Differentiable ℝ Ψ := hΨ.differentiable (by norm_num)
  have hΨ2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) Ψ := by
    simpa [one_add_one_eq_two] using hΨ
  have hfderiv_d : Differentiable ℝ (fderiv ℝ Ψ) :=
    ((contDiff_succ_iff_fderiv.mp hΨ2).2.2).differentiable one_ne_zero
  have hpart (β : Fin 4) : coordPartial β Ψ = fun y ↦ fderiv ℝ Ψ y
      (EuclideanSpace.basisFun (Fin 4) ℝ β) :=
    funext fun y ↦ coordPartial_eq_fderiv (hΨd y)
  have hμν : coordPartial μ (coordPartial ν Ψ) x = fderiv ℝ (fun y ↦ fderiv ℝ Ψ y eν) x eμ := by
    rw [hpart ν]
    exact coordPartial_eq_fderiv (hfderiv_d.clm_apply (differentiable_const eν) x)
  have hνμ : coordPartial ν (coordPartial μ Ψ) x = fderiv ℝ (fun y ↦ fderiv ℝ Ψ y eμ) x eν := by
    rw [hpart μ]
    exact coordPartial_eq_fderiv (hfderiv_d.clm_apply (differentiable_const eμ) x)
  rw [hμν, hνμ, fderiv_apply_const (fderiv ℝ Ψ) eν eμ (hfderiv_d x),
    fderiv_apply_const (fderiv ℝ Ψ) eμ eν (hfderiv_d x)]
  exact (hΨ.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq eμ eν

private lemma kgCovDeriv_comm_two_ne_one (Aφ g : ℝ → ℝ) (e : ℝ)
    {Ψ : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hΨ : ContDiff ℝ 2 Ψ) {μ : Fin 4} (hμ1 : μ ≠ 1)
    (hc_eq : kgCovDeriv Aφ g e μ Ψ = coordPartial μ Ψ)
    (hc_apply : ∀ f, kgCovDeriv Aφ g e μ f x = coordPartial μ f x) :
    kgCovDeriv Aφ g e 2 (kgCovDeriv Aφ g e μ Ψ) x =
      kgCovDeriv Aφ g e μ (kgCovDeriv Aφ g e 2 Ψ) x := by
  let eμ := EuclideanSpace.basisFun (Fin 4) ℝ μ
  have hΨd : Differentiable ℝ Ψ := hΨ.differentiable (by norm_num)
  have hline : Differentiable ℝ (fun t : ℝ ↦ x + t • eμ) :=
    (differentiable_const x).add
      ((differentiable_id : Differentiable ℝ (fun t : ℝ ↦ t)).smul_const eμ)
  have hd_2 : DifferentiableAt ℝ (fun t : ℝ ↦ coordPartial 2 Ψ (x + t • eμ)) 0 :=
    ((differentiable_coordPartial_of_contDiff hΨ 2).comp hline) 0
  have hd_mul : DifferentiableAt ℝ
      (fun t : ℝ ↦ Complex.I * (e * Aφ ((x + t • eμ) 1) : ℝ) * Ψ (x + t • eμ)) 0 := by
    have heq : (fun t : ℝ ↦ Complex.I * (e * Aφ ((x + t • eμ) 1) : ℝ) * Ψ (x + t • eμ)) =
        fun t : ℝ ↦ (Complex.I * (e * Aφ (x 1) : ℝ)) * Ψ (x + t • eμ) := by
      funext t
      rw [add_smul_basis_eq_of_ne x hμ1.symm t]
    rw [heq]
    exact ((hΨd.comp hline) 0).const_mul _
  rw [kgCovDeriv_two, hc_eq, hc_apply, kgCovDeriv_two_fun, coordPartial_sub hd_2 hd_mul,
    coordPartial_radial_factor hμ1 (fun r ↦ Complex.I * (e * Aφ r : ℝ)) Ψ x,
    coordPartial_comm hΨ 2 μ x]

private lemma kgCovDeriv_comm_two_zero (Aφ g : ℝ → ℝ) (e : ℝ)
    {Ψ : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hΨ : ContDiff ℝ 2 Ψ) :
    kgCovDeriv Aφ g e 2 (kgCovDeriv Aφ g e 0 Ψ) x =
      kgCovDeriv Aφ g e 0 (kgCovDeriv Aφ g e 2 Ψ) x :=
  kgCovDeriv_comm_two_ne_one Aφ g e hΨ (by decide : (0 : Fin 4) ≠ 1)
    (kgCovDeriv_zero_fun Aφ g e Ψ) (fun f ↦ kgCovDeriv_zero Aφ g e f x)

private lemma kgCovDeriv_comm_three_zero (Aφ g : ℝ → ℝ) (e : ℝ)
    {Ψ : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hΨ : ContDiff ℝ 2 Ψ) :
    kgCovDeriv Aφ g e 3 (kgCovDeriv Aφ g e 0 Ψ) x =
      kgCovDeriv Aφ g e 0 (kgCovDeriv Aφ g e 3 Ψ) x := by
  rw [kgCovDeriv_three, kgCovDeriv_zero_fun, kgCovDeriv_zero, kgCovDeriv_three_fun,
    coordPartial_comm hΨ 3 0 x]

private lemma kgCovDeriv_comm_three_two (Aφ g : ℝ → ℝ) (e : ℝ)
    {Ψ : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hΨ : ContDiff ℝ 2 Ψ) :
    kgCovDeriv Aφ g e 3 (kgCovDeriv Aφ g e 2 Ψ) x =
      kgCovDeriv Aφ g e 2 (kgCovDeriv Aφ g e 3 Ψ) x :=
  (kgCovDeriv_comm_two_ne_one Aφ g e hΨ (by decide : (3 : Fin 4) ≠ 1)
    (kgCovDeriv_three_fun Aφ g e Ψ) (fun f ↦ kgCovDeriv_three Aφ g e f x)).symm

private lemma eq_zero_two_or_three_of_ne_one (μ : Fin 4) (hμ : μ ≠ 1) :
    μ = 0 ∨ μ = 2 ∨ μ = 3 := by
  fin_cases μ <;> simp_all

/-- Equivalence between the divergence form (`e5`) and the expanded form (`e6`) for `C²` fields
`Ψ` (`α ≠ 0`, `r ≠ 0`). -/
theorem kgOperatorE5_eq_kgOperatorE6 {α Ω δ m₀ e : ℝ} (hα : α ≠ 0)
    {Aφ g S : ℝ → ℝ} {Ψ : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hr : x 1 ≠ 0) (hΨ : ContDiff ℝ 2 Ψ) :
    kgOperatorE5 α Ω δ m₀ e Aφ g S Ψ x = kgOperatorE6 α Ω δ m₀ e Aφ g S Ψ x := by
  have hΨd : Differentiable ℝ Ψ := hΨ.differentiable (by norm_num)
  have hpartial : ∀ β : Fin 4, Differentiable ℝ (coordPartial β Ψ) :=
    differentiable_coordPartial_of_contDiff hΨ
  have hpart_diff (μ ν : Fin 4) (hμ : μ ≠ 1) (hν : ν ≠ 1) :
      DifferentiableAt ℝ (fun t : ℝ ↦
        kgCovDeriv Aφ g e ν Ψ (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) 0 := by
    let heμ := EuclideanSpace.basisFun (Fin 4) ℝ μ
    have hline : DifferentiableAt ℝ (fun t : ℝ ↦ x + t • heμ) 0 :=
      (differentiableAt_const x).add
        ((differentiableAt_id : DifferentiableAt ℝ (fun t : ℝ ↦ t) 0).smul_const heμ)
    rcases eq_zero_two_or_three_of_ne_one ν hν with rfl | rfl | rfl
    · rw [kgCovDeriv_zero_fun]
      exact ((hpartial 0) (x + (0 : ℝ) • heμ)).comp (0 : ℝ) hline
    · rw [kgCovDeriv_two_fun]
      have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ coordPartial 2 Ψ (x + t • heμ)) 0 :=
        show DifferentiableAt ℝ ((coordPartial 2 Ψ) ∘ (fun t : ℝ ↦ x + t • heμ)) 0 from
          ((hpartial 2) (x + (0 : ℝ) • heμ)).comp (0 : ℝ) hline
      have h2 : DifferentiableAt ℝ
          (fun t : ℝ ↦ Complex.I * (e * Aφ ((x + t • heμ) 1) : ℝ) * Ψ (x + t • heμ)) 0 := by
        have heq : (fun t : ℝ ↦ Complex.I * (e * Aφ ((x + t • heμ) 1) : ℝ) * Ψ (x + t • heμ)) =
            fun t : ℝ ↦ (Complex.I * (e * Aφ (x 1) : ℝ)) * Ψ (x + t • heμ) := by
          funext t
          rw [add_smul_basis_eq_of_ne x hμ.symm t]
        rw [heq]
        have hΨt : DifferentiableAt ℝ (fun t : ℝ ↦ Ψ (x + t • heμ)) 0 :=
          show DifferentiableAt ℝ (Ψ ∘ (fun t : ℝ ↦ x + t • heμ)) 0 from
            (hΨd (x + (0 : ℝ) • heμ)).comp (0 : ℝ) hline
        exact hΨt.const_mul _
      dsimp only
      exact h1.fun_sub h2
    · rw [kgCovDeriv_three_fun]
      exact ((hpartial 3) (x + (0 : ℝ) • heμ)).comp (0 : ℝ) hline
  have hradial (μ : Fin 4) (hμ : μ ≠ 1) (φ : ℝ → ℂ) (h : EuclideanSpace ℝ (Fin 4) → ℂ) :
      kgCovDeriv Aφ g e μ (fun y ↦ φ (y 1) * h y) x =
        φ (x 1) * kgCovDeriv Aφ g e μ h x := by
    rcases eq_zero_two_or_three_of_ne_one μ hμ with rfl | rfl | rfl
    · exact coordPartial_radial_factor (by decide : (0 : Fin 4) ≠ 1) φ h x
    · rw [kgCovDeriv_two, kgCovDeriv_two,
        coordPartial_radial_factor (by decide : (2 : Fin 4) ≠ 1) φ h x]
      ring
    · exact coordPartial_radial_factor (by decide : (3 : Fin 4) ≠ 1) φ h x
  have hsum_add (μ : Fin 4) (hμ : μ ≠ 1) (f1 f2 f3 : EuclideanSpace ℝ (Fin 4) → ℂ) :
      DifferentiableAt ℝ
        (fun t : ℝ ↦ f1 (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) 0 →
      DifferentiableAt ℝ
        (fun t : ℝ ↦ f2 (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) 0 →
      DifferentiableAt ℝ
        (fun t : ℝ ↦ f3 (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) 0 →
      kgCovDeriv Aφ g e μ (fun y ↦ f1 y + f2 y + f3 y) x =
        kgCovDeriv Aφ g e μ f1 x + kgCovDeriv Aφ g e μ f2 x + kgCovDeriv Aφ g e μ f3 x := by
    rcases eq_zero_two_or_three_of_ne_one μ hμ with rfl | rfl | rfl
    · intro h1 h2 h3
      rw [kgCovDeriv_zero, kgCovDeriv_zero, kgCovDeriv_zero, kgCovDeriv_zero,
        coordPartial_add (h1.add h2) h3, coordPartial_add h1 h2]
    · intro h1 h2 h3
      rw [kgCovDeriv_two, kgCovDeriv_two, kgCovDeriv_two, kgCovDeriv_two,
        coordPartial_add (h1.add h2) h3, coordPartial_add h1 h2]
      ring
    · intro h1 h2 h3
      rw [kgCovDeriv_three, kgCovDeriv_three, kgCovDeriv_three, kgCovDeriv_three,
        coordPartial_add (h1.add h2) h3, coordPartial_add h1 h2]
  have har : (|α| * x 1 : ℝ) ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hα) hr
  have h0_split :
      (fun y ↦ ((|α| * y 1 : ℝ) : ℂ) *
        ∑ ν : Fin 4, (srDislocationContraMatrix α Ω δ (y 1) 0 ν : ℂ) *
          kgCovDeriv Aφ g e ν Ψ y) =
      fun y ↦ (((|α| * y 1 : ℝ) * (Ω ^ 2 * y 1 ^ 2 - 1) : ℝ) : ℂ) *
          kgCovDeriv Aφ g e 0 Ψ y +
        (((|α| * y 1 : ℝ) * (-Ω / α) : ℝ) : ℂ) * kgCovDeriv Aφ g e 2 Ψ y +
        (((|α| * y 1 : ℝ) * (Ω * δ / α) : ℝ) : ℂ) * kgCovDeriv Aφ g e 3 Ψ y := by
    funext y
    have c0 : srDislocationContraMatrix α Ω δ (y 1) 0 0 = Ω ^ 2 * y 1 ^ 2 - 1 := by
      simp [srDislocationContraMatrix_apply]
    have c1 : srDislocationContraMatrix α Ω δ (y 1) 0 1 = 0 := by
      simp [srDislocationContraMatrix_apply]
    have c2 : srDislocationContraMatrix α Ω δ (y 1) 0 2 = -Ω / α := by
      simp [srDislocationContraMatrix_apply]
    have c3 : srDislocationContraMatrix α Ω δ (y 1) 0 3 = Ω * δ / α := by
      simp [srDislocationContraMatrix_apply]
    rw [Fin.sum_univ_four, c0, c1, c2, c3]
    push_cast
    ring
  have h1_eq :
      (fun y ↦ ((|α| * y 1 : ℝ) : ℂ) *
        ∑ ν : Fin 4, (srDislocationContraMatrix α Ω δ (y 1) 1 ν : ℂ) *
          kgCovDeriv Aφ g e ν Ψ y) =
      fun y ↦ ((|α| : ℝ) : ℂ) * ((y 1 : ℂ) * kgCovDeriv Aφ g e 1 Ψ y) := by
    funext y
    have c0 : srDislocationContraMatrix α Ω δ (y 1) 1 0 = 0 := by
      simp [srDislocationContraMatrix_apply]
    have c1 : srDislocationContraMatrix α Ω δ (y 1) 1 1 = 1 := by
      simp [srDislocationContraMatrix_apply]
    have c2 : srDislocationContraMatrix α Ω δ (y 1) 1 2 = 0 := by
      simp [srDislocationContraMatrix_apply]
    have c3 : srDislocationContraMatrix α Ω δ (y 1) 1 3 = 0 := by
      simp [srDislocationContraMatrix_apply]
    rw [Fin.sum_univ_four, c0, c1, c2, c3]
    push_cast
    ring
  have h2_split :
      (fun y ↦ ((|α| * y 1 : ℝ) : ℂ) *
        ∑ ν : Fin 4, (srDislocationContraMatrix α Ω δ (y 1) 2 ν : ℂ) *
          kgCovDeriv Aφ g e ν Ψ y) =
      fun y ↦ (((|α| * y 1 : ℝ) * (-Ω / α) : ℝ) : ℂ) * kgCovDeriv Aφ g e 0 Ψ y +
        (((|α| * y 1 : ℝ) * (1 / (α ^ 2 * y 1 ^ 2)) : ℝ) : ℂ) *
          kgCovDeriv Aφ g e 2 Ψ y +
        (((|α| * y 1 : ℝ) * (-δ / (α ^ 2 * y 1 ^ 2)) : ℝ) : ℂ) *
          kgCovDeriv Aφ g e 3 Ψ y := by
    funext y
    have c0 : srDislocationContraMatrix α Ω δ (y 1) 2 0 = -Ω / α := by
      simp [srDislocationContraMatrix_apply]
    have c1 : srDislocationContraMatrix α Ω δ (y 1) 2 1 = 0 := by
      simp [srDislocationContraMatrix_apply]
    have c2 : srDislocationContraMatrix α Ω δ (y 1) 2 2 = 1 / (α ^ 2 * y 1 ^ 2) := by
      simp [srDislocationContraMatrix_apply]
    have c3 : srDislocationContraMatrix α Ω δ (y 1) 2 3 = -δ / (α ^ 2 * y 1 ^ 2) := by
      simp [srDislocationContraMatrix_apply]
    rw [Fin.sum_univ_four, c0, c1, c2, c3]
    push_cast
    ring
  have h3_split :
      (fun y ↦ ((|α| * y 1 : ℝ) : ℂ) *
        ∑ ν : Fin 4, (srDislocationContraMatrix α Ω δ (y 1) 3 ν : ℂ) *
          kgCovDeriv Aφ g e ν Ψ y) =
      fun y ↦ (((|α| * y 1 : ℝ) * (Ω * δ / α) : ℝ) : ℂ) * kgCovDeriv Aφ g e 0 Ψ y +
        (((|α| * y 1 : ℝ) * (-δ / (α ^ 2 * y 1 ^ 2)) : ℝ) : ℂ) *
          kgCovDeriv Aφ g e 2 Ψ y +
        (((|α| * y 1 : ℝ) * (1 + δ ^ 2 / (α ^ 2 * y 1 ^ 2)) : ℝ) : ℂ) *
          kgCovDeriv Aφ g e 3 Ψ y := by
    funext y
    have c0 : srDislocationContraMatrix α Ω δ (y 1) 3 0 = Ω * δ / α := by
      simp [srDislocationContraMatrix_apply]
    have c1 : srDislocationContraMatrix α Ω δ (y 1) 3 1 = 0 := by
      simp [srDislocationContraMatrix_apply]
    have c2 : srDislocationContraMatrix α Ω δ (y 1) 3 2 = -δ / (α ^ 2 * y 1 ^ 2) := by
      simp [srDislocationContraMatrix_apply]
    have c3 : srDislocationContraMatrix α Ω δ (y 1) 3 3 = 1 + δ ^ 2 / (α ^ 2 * y 1 ^ 2) := by
      simp [srDislocationContraMatrix_apply]
    rw [Fin.sum_univ_four, c0, c1, c2, c3]
    push_cast
    ring
  have h1_const :
      kgCovDeriv Aφ g e 1 (fun y ↦ ((|α| : ℝ) : ℂ) * ((y 1 : ℂ) * kgCovDeriv Aφ g e 1 Ψ y)) x =
        ((|α| : ℝ) : ℂ) *
          kgCovDeriv Aφ g e 1 (fun y ↦ (y 1 : ℂ) * kgCovDeriv Aφ g e 1 Ψ y) x := by
    conv_lhs => rw [kgCovDeriv_one, coordPartial_apply]
    conv_rhs => rw [kgCovDeriv_one, coordPartial_apply]
    have hmul : deriv (fun t : ℝ ↦ ((|α| : ℝ) : ℂ) *
        (((x + t • EuclideanSpace.basisFun (Fin 4) ℝ 1) 1 : ℂ) *
          kgCovDeriv Aφ g e 1 Ψ (x + t • EuclideanSpace.basisFun (Fin 4) ℝ 1))) 0 =
        ((|α| : ℝ) : ℂ) * deriv (fun t : ℝ ↦
        (((x + t • EuclideanSpace.basisFun (Fin 4) ℝ 1) 1 : ℂ) *
          kgCovDeriv Aφ g e 1 Ψ (x + t • EuclideanSpace.basisFun (Fin 4) ℝ 1))) 0 :=
      deriv_const_mul_field _
    rw [hmul]
    ring
  have hfr (μ : Fin 4) (hμ : μ ≠ 1) (φ : ℝ → ℂ) (ν : Fin 4) (hν : ν ≠ 1) :
      DifferentiableAt ℝ (fun t : ℝ ↦
        φ ((x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ) 1) *
          kgCovDeriv Aφ g e ν Ψ (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) 0 := by
    have heq : (fun t : ℝ ↦
        φ ((x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ) 1) *
          kgCovDeriv Aφ g e ν Ψ (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ)) =
        fun t : ℝ ↦ φ (x 1) *
          kgCovDeriv Aφ g e ν Ψ (x + t • EuclideanSpace.basisFun (Fin 4) ℝ μ) := by
      funext t
      rw [add_smul_basis_eq_of_ne x hμ.symm t]
    rw [heq]
    exact (hpart_diff μ ν hμ hν).const_mul _
  have hsum4 (F : Fin 4 → ℂ) : (∑ μ : Fin 4, F μ) = F 0 + F 1 + F 2 + F 3 := Fin.sum_univ_four F
  simp only [kgOperatorE5, kgOperatorE6]
  rw [hsum4, h0_split, h1_eq, h2_split, h3_split, h1_const]
  rw [hsum_add 0 (by decide) _ _ _
      (hfr 0 (by decide) (fun r ↦ (((|α| * r : ℝ) * (Ω ^ 2 * r ^ 2 - 1) : ℝ) : ℂ)) 0 (by decide))
      (hfr 0 (by decide) (fun r ↦ (((|α| * r : ℝ) * (-Ω / α) : ℝ) : ℂ)) 2 (by decide))
      (hfr 0 (by decide) (fun r ↦ (((|α| * r : ℝ) * (Ω * δ / α) : ℝ) : ℂ)) 3 (by decide)),
    hsum_add 2 (by decide) _ _ _
      (hfr 2 (by decide) (fun r ↦ (((|α| * r : ℝ) * (-Ω / α) : ℝ) : ℂ)) 0 (by decide))
      (hfr 2 (by decide) (fun r ↦ (((|α| * r : ℝ) * (1 / (α ^ 2 * r ^ 2)) : ℝ) : ℂ)) 2
        (by decide))
      (hfr 2 (by decide) (fun r ↦ (((|α| * r : ℝ) * (-δ / (α ^ 2 * r ^ 2)) : ℝ) : ℂ)) 3
        (by decide)),
    hsum_add 3 (by decide) _ _ _
      (hfr 3 (by decide) (fun r ↦ (((|α| * r : ℝ) * (Ω * δ / α) : ℝ) : ℂ)) 0 (by decide))
      (hfr 3 (by decide) (fun r ↦ (((|α| * r : ℝ) * (-δ / (α ^ 2 * r ^ 2)) : ℝ) : ℂ)) 2
        (by decide))
      (hfr 3 (by decide) (fun r ↦ (((|α| * r : ℝ) * (1 + δ ^ 2 / (α ^ 2 * r ^ 2)) : ℝ) : ℂ)) 3
        (by decide))]
  rw [hradial 0 (by decide) (fun r ↦ ((|α| * r * (Ω ^ 2 * r ^ 2 - 1) : ℝ) : ℂ)),
    hradial 0 (by decide) (fun r ↦ ((|α| * r * (-Ω / α) : ℝ) : ℂ)),
    hradial 0 (by decide) (fun r ↦ ((|α| * r * (Ω * δ / α) : ℝ) : ℂ)),
    hradial 2 (by decide) (fun r ↦ ((|α| * r * (-Ω / α) : ℝ) : ℂ)),
    hradial 2 (by decide) (fun r ↦ ((|α| * r * (1 / (α ^ 2 * r ^ 2)) : ℝ) : ℂ)),
    hradial 2 (by decide) (fun r ↦ ((|α| * r * (-δ / (α ^ 2 * r ^ 2)) : ℝ) : ℂ)),
    hradial 3 (by decide) (fun r ↦ ((|α| * r * (Ω * δ / α) : ℝ) : ℂ)),
    hradial 3 (by decide) (fun r ↦ ((|α| * r * (-δ / (α ^ 2 * r ^ 2)) : ℝ) : ℂ)),
    hradial 3 (by decide) (fun r ↦ ((|α| * r * (1 + δ ^ 2 / (α ^ 2 * r ^ 2)) : ℝ) : ℂ)),
    kgCovDeriv_comm_two_zero Aφ g e hΨ, kgCovDeriv_comm_three_zero Aφ g e hΨ,
    kgCovDeriv_comm_three_two Aφ g e hΨ]
  have habs_c : ((|α| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hα)
  have hr_c : (x 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hα_c : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have har_c : ((|α| * x 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr har
  push_cast
  field_simp [habs_c, hr_c, hα_c, har_c]
  ring

end Papers.arxiv_2211_00932
