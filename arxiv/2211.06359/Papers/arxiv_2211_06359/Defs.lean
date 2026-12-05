module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Flores, Gustavo Garrigós,
   Teresa Signes, Beatriz Viviani, "Pointwise convergence of fractional powers of Hermite type
   operators", arXiv:2211.06359 (v1), https://arxiv.org/abs/2211.06359. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Core Definitions and Local Smoothness Classes for Fractional Heat Semigroups

Core definitions, defining identities, and local Dini smoothness APIs for fractional powers `L^σ`
of heat semigroups `e^{-t L} f(x) = ∫ h_t(x, y) f(y) dy` on `ℝ^d` (`EuclideanSpace ℝ (Fin d)`).

## Main declarations

* `Papers.«arxiv-2211.06359».weightedL1`, `Papers.«arxiv-2211.06359».evenPart`,
  `Papers.«arxiv-2211.06359».oddPart`,
  `Papers.«arxiv-2211.06359».firstSymmDiff`, `Papers.«arxiv-2211.06359».secondSymmDiff`: weighted
  integrability,
  even/odd parts, and symmetric differences.
* `Papers.«arxiv-2211.06359».IsAlphaSmoothAt`, `Papers.«arxiv-2211.06359».IsStrictlyAlphaSmoothAt`,
  `Papers.«arxiv-2211.06359».IsAlphaSmoothAt.locallyIntegrable`,
  `Papers.«arxiv-2211.06359».IsStrictlyAlphaSmoothAt.isAlphaSmoothAt`: local Dini smoothness
  classes.
* `Papers.«arxiv-2211.06359».stingaTorreaConst`, `Papers.«arxiv-2211.06359».poissonDerivConst`,
  `Papers.«arxiv-2211.06359».neg_stingaTorreaConst_mul_two_mul_poissonDerivConst`: Stinga–Torrea
  constants and their Gamma identity.
* `Papers.«arxiv-2211.06359».heatSemigroup`, `Papers.«arxiv-2211.06359».poissonKernel`,
  `Papers.«arxiv-2211.06359».poissonSemigroup`, `Papers.«arxiv-2211.06359».IsFractionalAdmissible`,
  `Papers.«arxiv-2211.06359».fractionalPower`, `Papers.«arxiv-2211.06359».localHeatDiffIntegral`,
  `Papers.«arxiv-2211.06359».IsLocallyFractionalAdmissible`,
  `Papers.«arxiv-2211.06359».IsRegularPositiveEigenfunction`: semigroup, fractional power,
  admissibility,
  and eigenfunction definitions.
* `Papers.«arxiv-2211.06359».integrableOn_translate_closedBall`,
  `Papers.«arxiv-2211.06359».integrableOn_secondSymmDiff_closedBall`,
  `Papers.«arxiv-2211.06359».integrableOn_firstSymmDiff_closedBall`,
  `Papers.«arxiv-2211.06359».isAlphaSmoothAt_iff_forall_pos`,
  `Papers.«arxiv-2211.06359».isStrictlyAlphaSmoothAt_iff_forall_pos`,
  `Papers.«arxiv-2211.06359».isAlphaSmoothAt_iff_ball`,
  `Papers.«arxiv-2211.06359».isStrictlyAlphaSmoothAt_iff_ball`,
  `Papers.«arxiv-2211.06359».IsAlphaSmoothAt.integrableOn_secondSymmDiff_ball`,
  `Papers.«arxiv-2211.06359».IsStrictlyAlphaSmoothAt.integrableOn_firstSymmDiff_ball_max`:
  closed-ball integrability, radius-independence, and ball-integrability APIs.

## Source correspondence

* `main.tex` (`arXiv:2211.06359v1`):
  `\eqref{fphi}` (`weightedL1`), Section 1 (`IsAlphaSmoothAt`, `IsStrictlyAlphaSmoothAt`),
  `\eqref{htf}`/`\eqref{Pnuf}`/`\eqref{pt0}` (`heatSemigroup`, `poissonSemigroup`,
  `poissonKernel`), `\label{def_Af}` (`IsFractionalAdmissible`, `fractionalPower`),
  `\label{def_Aloc}` (`localHeatDiffIntegral`, `IsLocallyFractionalAdmissible`),
  `\label{def_eig}` (`IsRegularPositiveEigenfunction`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_06359

open MeasureTheory Real Set

/-! ### Core definitions and elementary APIs -/

section CoreDefs

/-- Weighted `L¹` integrability of `y ↦ f y * Φ y` with respect to a weight `Φ`
(for nonnegative `Φ`, equivalent to `∫ |f(y)| Φ(y) dy < ∞`). -/
def weightedL1 {d : ℕ} (Φ f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Integrable (fun y ↦ f y * Φ y)

/-- Defining equivalence for `weightedL1`. -/
@[simp, grind =]
theorem weightedL1_def {d : ℕ} (Φ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedL1 Φ f ↔ Integrable (fun y ↦ f y * Φ y) := Iff.rfl

/-- Even part `f_even(x) = (f(x) + f(-x)) / 2`. -/
def evenPart {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (f x + f (-x)) / 2

/-- Defining formula for `evenPart`. -/
theorem evenPart_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evenPart f x = (f x + f (-x)) / 2 := by rfl

@[simp, grind =]
theorem evenPart_neg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evenPart f (-x) = evenPart f x := by simp only [evenPart_def, neg_neg, add_comm]

/-- Odd part `f_odd(x) = (f(x) - f(-x)) / 2`. -/
def oddPart {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (f x - f (-x)) / 2

/-- Defining formula for `oddPart`. -/
theorem oddPart_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    oddPart f x = (f x - f (-x)) / 2 := by rfl

@[simp, grind =]
theorem oddPart_neg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    oddPart f (-x) = -oddPart f x := by simp only [oddPart_def, neg_neg]; ring

@[simp, grind =]
theorem evenPart_add_oddPart {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : evenPart f x + oddPart f x = f x := by
  simp only [evenPart_def, oddPart_def]; ring

/-- First symmetric difference `Δ^1_z f(x) = f(x + z) - f(x - z)`. -/
def firstSymmDiff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : ℝ := f (x + z) - f (x - z)

/-- Defining formula for `firstSymmDiff`. -/
theorem firstSymmDiff_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : firstSymmDiff f x z = f (x + z) - f (x - z) := by rfl

@[simp, grind =]
theorem firstSymmDiff_neg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : firstSymmDiff f x (-z) = -firstSymmDiff f x z := by
  simp only [firstSymmDiff_def, sub_neg_eq_add, ← sub_eq_add_neg]; ring

/-- Second symmetric difference `Δ^2_z f(x) = f(x + z) + f(x - z) - 2 f(x)`. -/
def secondSymmDiff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : ℝ := f (x + z) + f (x - z) - 2 * f x

/-- Defining formula for `secondSymmDiff`. -/
theorem secondSymmDiff_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    secondSymmDiff f x z = f (x + z) + f (x - z) - 2 * f x := by rfl

@[simp, grind =]
theorem secondSymmDiff_neg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : secondSymmDiff f x (-z) = secondSymmDiff f x z := by
  simp only [secondSymmDiff_def, sub_neg_eq_add, ← sub_eq_add_neg]; ring

/-- Local `α`-smoothness class `𝒟^α(x₀)`: `f` is locally integrable and
`h ↦ Δ^2_h f(x₀) / ‖h‖^{d + α}` is integrable on some closed ball `closedBall 0 δ` (`δ > 0`). -/
def IsAlphaSmoothAt {d : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  LocallyIntegrable f volume ∧ ∃ δ > 0, IntegrableOn
    (fun h : EuclideanSpace ℝ (Fin d) ↦ secondSymmDiff f x₀ h / ‖h‖ ^ ((d : ℝ) + α))
    (Metric.closedBall 0 δ) volume

/-- Defining equivalence for `IsAlphaSmoothAt`. -/
theorem isAlphaSmoothAt_def {d : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsAlphaSmoothAt α f x₀ ↔ LocallyIntegrable f volume ∧ ∃ δ > 0, IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦ secondSymmDiff f x₀ h / ‖h‖ ^ ((d : ℝ) + α))
      (Metric.closedBall 0 δ) volume := Iff.rfl

/-- Every function in the local `α`-smoothness class at `x₀` is locally integrable. -/
theorem IsAlphaSmoothAt.locallyIntegrable {d : ℕ} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf : IsAlphaSmoothAt α f x₀) : LocallyIntegrable f volume := hf.1

/-- Strict local `α`-smoothness class `𝒟_st^α(x₀)`: `f` is locally `α`-smooth at `x₀` and
`h ↦ Δ^1_h f(x₀) / ‖h‖^{d + α - 3}` is integrable on some closed ball `closedBall 0 δ` (`δ > 0`). -/
def IsStrictlyAlphaSmoothAt {d : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsAlphaSmoothAt α f x₀ ∧ ∃ δ > 0, IntegrableOn
    (fun h : EuclideanSpace ℝ (Fin d) ↦ firstSymmDiff f x₀ h / ‖h‖ ^ ((d : ℝ) + α - 3))
    (Metric.closedBall 0 δ) volume

/-- Defining equivalence for `IsStrictlyAlphaSmoothAt`. -/
theorem isStrictlyAlphaSmoothAt_def {d : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsStrictlyAlphaSmoothAt α f x₀ ↔ IsAlphaSmoothAt α f x₀ ∧ ∃ δ > 0, IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦ firstSymmDiff f x₀ h / ‖h‖ ^ ((d : ℝ) + α - 3))
      (Metric.closedBall 0 δ) volume := Iff.rfl

/-- Every function in the strict local `α`-smoothness class at `x₀` is locally `α`-smooth
at `x₀`. -/
theorem IsStrictlyAlphaSmoothAt.isAlphaSmoothAt {d : ℕ} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf : IsStrictlyAlphaSmoothAt α f x₀) : IsAlphaSmoothAt α f x₀ := hf.1

/-- Constant `c_σ = 2^{2 σ - 1} Γ(σ) / Γ(1 - σ)` in the Stinga–Torrea boundary limit. -/
def stingaTorreaConst (σ : ℝ) : ℝ :=
  2 ^ (2 * σ - 1) * Real.Gamma σ / Real.Gamma (1 - σ)

/-- Defining formula for `stingaTorreaConst`. -/
theorem stingaTorreaConst_def (σ : ℝ) :
    stingaTorreaConst σ = 2 ^ (2 * σ - 1) * Real.Gamma σ / Real.Gamma (1 - σ) := by rfl

/-- Constant `a_σ = (4^σ Γ(σ))⁻¹` in the time derivative of the subordinated Poisson kernel. -/
def poissonDerivConst (σ : ℝ) : ℝ := (4 ^ σ * Real.Gamma σ)⁻¹

/-- Defining formula for `poissonDerivConst`. -/
theorem poissonDerivConst_def (σ : ℝ) :
    poissonDerivConst σ = (4 ^ σ * Real.Gamma σ)⁻¹ := by rfl

/-- Constant-matching identity `-c_σ * (2 σ a_σ) = (Γ(-σ))⁻¹` for `σ ∈ (0, 1)`. -/
theorem neg_stingaTorreaConst_mul_two_mul_poissonDerivConst {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    -stingaTorreaConst σ * (2 * σ * poissonDerivConst σ) = (Real.Gamma (-σ))⁻¹ := by
  rw [stingaTorreaConst_def, poissonDerivConst_def]
  have hΓneg : Real.Gamma (-σ) = Real.Gamma (1 - σ) / (-σ) := by
    have hrec := Real.Gamma_add_one (s := -σ) (by linarith)
    rw [show -σ + 1 = 1 - σ by ring] at hrec
    field_simp [(by linarith : -σ ≠ 0)]; linarith
  have hpow : (2 : ℝ) ^ (2 * σ - 1) * 2 = (4 : ℝ) ^ σ := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc (2 : ℝ) ^ (2 * σ - 1) * 2 = (2 : ℝ) ^ (2 * σ - 1) * (2 : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (2 * σ - 1 + 1) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = (2 : ℝ) ^ (2 * σ) := by congr 1; ring
  rw [hΓneg]
  calc -(2 ^ (2 * σ - 1) * Real.Gamma σ / Real.Gamma (1 - σ)) * (2 * σ * (4 ^ σ * Real.Gamma σ)⁻¹)
      = -((2 ^ (2 * σ - 1) * 2) * σ * Real.Gamma σ) /
          (Real.Gamma (1 - σ) * (4 ^ σ * Real.Gamma σ)) := by ring
    _ = -(4 ^ σ * σ * Real.Gamma σ) / (Real.Gamma (1 - σ) * (4 ^ σ * Real.Gamma σ)) := by rw [hpow]
    _ = (Real.Gamma (1 - σ) / -σ)⁻¹ := by
          field_simp [(Real.Gamma_pos_of_pos hσ0).ne',
            (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - σ)).ne',
            (by positivity : (4 : ℝ) ^ σ ≠ 0), hσ0.ne']

/-- General heat semigroup `e^{-t L} f(x) = ∫ h_t(x, y) f(y) dy`. -/
def heatSemigroup {d : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, h t x y * f y

/-- Defining formula for `heatSemigroup`. -/
theorem heatSemigroup_def {d : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    heatSemigroup h t f x = ∫ y, h t x y * f y := by rfl

/-- Subordinated Poisson-like kernel `p^σ_t(x, y)`. -/
def poissonKernel {d : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (t / 2) ^ (2 * σ) / Real.Gamma σ *
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ)

/-- Defining formula for `poissonKernel`. -/
theorem poissonKernel_def {d : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    poissonKernel h σ t x y = (t / 2) ^ (2 * σ) / Real.Gamma σ *
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2 / (4 * s))) * h s x y / s ^ (1 + σ) := by rfl

/-- Subordinated Poisson-like semigroup `P^σ_t f(x) = ∫ p^σ_t(x, y) f(y) dy`. -/
def poissonSemigroup {d : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, poissonKernel h σ t x y * f y

/-- Defining formula for `poissonSemigroup`. -/
theorem poissonSemigroup_def {d : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    poissonSemigroup h σ t f x = ∫ y, poissonKernel h σ t x y * f y := by rfl

/-- Global `L^σ`-admissibility of `f` at `x₀`: integrability of
`s ↦ (heatSemigroup h s f x₀ - f x₀) / s ^ (1 + σ)` on `(0, ∞)`. -/
def IsFractionalAdmissible {d : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  IntegrableOn (fun s : ℝ ↦ (heatSemigroup h s f x₀ - f x₀) / s ^ (1 + σ)) (Set.Ioi 0) volume

/-- Defining equivalence for `IsFractionalAdmissible`. -/
@[simp, grind =]
theorem isFractionalAdmissible_def {d : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsFractionalAdmissible h σ f x₀ ↔
      IntegrableOn (fun s : ℝ ↦ (heatSemigroup h s f x₀ - f x₀) / s ^ (1 + σ))
        (Set.Ioi 0) volume := Iff.rfl

/-- Pointwise fractional power
`L^σ f(x₀) = (Γ(-σ))⁻¹ ∫_{0}^{∞} (e^{-s L} f(x₀) - f(x₀)) / s^{1 + σ} ds`. -/
def fractionalPower {d : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.Gamma (-σ))⁻¹ *
    ∫ s in Set.Ioi (0 : ℝ), (heatSemigroup h s f x₀ - f x₀) / s ^ (1 + σ)

/-- Defining formula for `fractionalPower`. -/
theorem fractionalPower_def {d : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    fractionalPower h σ f x₀ = (Real.Gamma (-σ))⁻¹ *
      ∫ s in Set.Ioi (0 : ℝ), (heatSemigroup h s f x₀ - f x₀) / s ^ (1 + σ) := by rfl

/-- Local heat difference integral `∫_{B(x₀, δ)} h_s(x₀, y) (f(y) - f(x₀)) dy`. -/
def localHeatDiffIntegral {d : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  ∫ y in Metric.ball x₀ δ, h s x₀ y * (f y - f x₀)

/-- Defining formula for `localHeatDiffIntegral`. -/
theorem localHeatDiffIntegral_def {d : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    localHeatDiffIntegral h δ f x₀ s =
      ∫ y in Metric.ball x₀ δ, h s x₀ y * (f y - f x₀) := by rfl

/-- Local `L^σ`-admissibility of `f` at `x₀`: existence of `δ, A > 0` such that
`s ↦ localHeatDiffIntegral h δ f x₀ s / s ^ (1 + σ)` is integrable on `(0, A)`. -/
def IsLocallyFractionalAdmissible {d : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ δ > 0, ∃ A > 0,
    IntegrableOn (fun s : ℝ ↦ localHeatDiffIntegral h δ f x₀ s / s ^ (1 + σ))
      (Set.Ioo 0 A) volume

/-- Defining equivalence for `IsLocallyFractionalAdmissible`. -/
theorem isLocallyFractionalAdmissible_def {d : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsLocallyFractionalAdmissible h σ f x₀ ↔ ∃ δ > 0, ∃ A > 0,
      IntegrableOn (fun s : ℝ ↦ localHeatDiffIntegral h δ f x₀ s / s ^ (1 + σ))
        (Set.Ioo 0 A) volume := Iff.rfl

/-- Regular positive eigenfunction of the semigroup `e^{-t L}`: smooth, everywhere positive,
with nonnegative eigenvalue `lam` satisfying `e^{-t L} ψ = e^{-t lam} ψ` for `t > 0`. -/
def IsRegularPositiveEigenfunction {d : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ x, 0 < ψ x) ∧ 0 ≤ lam ∧
    ∀ t > 0, ∀ x, heatSemigroup h t ψ x = Real.exp (-t * lam) * ψ x

/-- Defining equivalence for `IsRegularPositiveEigenfunction`. -/
theorem isRegularPositiveEigenfunction_def {d : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) :
    IsRegularPositiveEigenfunction h ψ lam ↔ ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ x, 0 < ψ x) ∧
      0 ≤ lam ∧ ∀ t > 0, ∀ x, heatSemigroup h t ψ x = Real.exp (-t * lam) * ψ x := Iff.rfl

end CoreDefs

/-! ### Smoothness classes, radius independence, and ball integrability -/

section SmoothnessClasses

/-- For locally integrable `f`, both translated functions `h ↦ f (x₀ + h)` and `h ↦ f (x₀ - h)`
are integrable on `Metric.closedBall 0 δ`. -/
theorem integrableOn_translate_closedBall {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LocallyIntegrable f volume)
    (x₀ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ f (x₀ + h)) (Metric.closedBall 0 δ) volume ∧
      IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ f (x₀ - h))
        (Metric.closedBall 0 δ) volume := by
  have hpre : (fun h : EuclideanSpace ℝ (Fin d) ↦ x₀ + h) ⁻¹' Metric.closedBall x₀ δ =
      Metric.closedBall 0 δ := by ext h; simp [Metric.mem_closedBall, dist_eq_norm]
  have h1 : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ f (x₀ + h))
      (Metric.closedBall 0 δ) volume := by
    rw [← hpre]
    exact ((measurePreserving_add_left volume x₀).integrableOn_comp_preimage
      (MeasurableEquiv.addLeft x₀).measurableEmbedding).mpr
      (hf.integrableOn_isCompact (isCompact_closedBall x₀ δ))
  have hpre_neg : (fun h : EuclideanSpace ℝ (Fin d) ↦ -h) ⁻¹' Metric.closedBall 0 δ =
      Metric.closedBall 0 δ := by ext h; simp [Metric.mem_closedBall]
  have h2 := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding).mpr h1
  rw [hpre_neg] at h2
  exact ⟨h1, IntegrableOn.congr_fun h2 (fun h _ ↦ by simp [sub_eq_add_neg])
    measurableSet_closedBall⟩

/-- For locally integrable `f`, the second symmetric difference `h ↦ secondSymmDiff f x₀ h`
is integrable on `Metric.closedBall 0 δ`. -/
theorem integrableOn_secondSymmDiff_closedBall {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LocallyIntegrable f volume)
    (x₀ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ secondSymmDiff f x₀ h)
      (Metric.closedBall 0 δ) volume := by
  obtain ⟨h1, h2⟩ := integrableOn_translate_closedBall hf x₀ δ
  have h3 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ 2 * f x₀)
      (Metric.closedBall 0 δ) volume :=
    integrableOn_const (by simp [measure_closedBall_lt_top.ne])
  exact IntegrableOn.congr_fun ((h1.add h2).sub h3)
    (fun h _ ↦ (secondSymmDiff_def f x₀ h).symm) measurableSet_closedBall

/-- For locally integrable `f`, the first symmetric difference `h ↦ firstSymmDiff f x₀ h`
is integrable on `Metric.closedBall 0 δ`. -/
theorem integrableOn_firstSymmDiff_closedBall {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LocallyIntegrable f volume)
    (x₀ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ firstSymmDiff f x₀ h)
      (Metric.closedBall 0 δ) volume := by
  obtain ⟨h1, h2⟩ := integrableOn_translate_closedBall hf x₀ δ
  exact IntegrableOn.congr_fun (h1.sub h2)
    (fun h _ ↦ (firstSymmDiff_def f x₀ h).symm) measurableSet_closedBall

private lemma integrableOn_div_norm_rpow_change_radius {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ∀ r > 0, IntegrableOn g (Metric.closedBall 0 r) volume)
    {p δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (h1 : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ g h / ‖h‖ ^ p)
      (Metric.closedBall 0 δ₁) volume) :
    IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ g h / ‖h‖ ^ p)
      (Metric.closedBall 0 δ₂) volume := by
  rcases le_or_gt δ₂ δ₁ with hle | hlt
  · exact h1.mono_set (Metric.closedBall_subset_closedBall hle)
  · have hg_ann := (hg δ₂ hδ₂).mono_set (Set.sdiff_subset (t := Metric.ball 0 δ₁))
    set C : ℝ := max (δ₁ ^ (-p)) ((max δ₁ δ₂) ^ (-p))
    have hmul : IntegrableOn (fun h ↦ (‖h‖ ^ p)⁻¹ * g h)
        (Metric.closedBall 0 δ₂ \ Metric.ball 0 δ₁) volume := by
      refine (hg_ann.norm.const_mul C).mono'
        (((continuous_norm.measurable.pow_const p).inv).aestronglyMeasurable.mul
          hg_ann.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_closedBall.diff measurableSet_ball)] with h hh
      have hr₁ : δ₁ ≤ ‖h‖ := le_of_not_gt (by simpa [Metric.mem_ball, dist_zero_right] using hh.2)
      have hh_le : ‖h‖ ≤ max δ₁ δ₂ :=
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hh.1 : ‖h‖ ≤ δ₂).trans
          (le_max_right _ _)
      have hpos : 0 < ‖h‖ := lt_of_lt_of_le hδ₁ hr₁
      rw [norm_mul, Real.norm_of_nonneg (by positivity), ← Real.rpow_neg hpos.le]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rcases le_or_gt 0 (-p) with hp | hp
      · exact (Real.rpow_le_rpow hpos.le hh_le hp).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hδ₁ hr₁ hp.le).trans (le_max_left _ _)
    have hann := IntegrableOn.congr_fun hmul (fun h _ ↦ (div_eq_inv_mul _ _).symm)
      (measurableSet_closedBall.diff measurableSet_ball)
    have hunion : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ₂ =
        Metric.ball 0 δ₁ ∪ (Metric.closedBall 0 δ₂ \ Metric.ball 0 δ₁) := by
      ext h
      simp only [Set.mem_union, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
        dist_zero_right]
      constructor
      · intro hh; by_cases hlt' : ‖h‖ < δ₁ <;> [exact Or.inl hlt'; exact Or.inr ⟨hh, hlt'⟩]
      · rintro (hlt' | ⟨hh, _⟩); exacts [by linarith, hh]
    rw [hunion]
    exact (h1.mono_set Metric.ball_subset_closedBall).union hann

/-- Radius independence of `IsAlphaSmoothAt`. -/
theorem isAlphaSmoothAt_iff_forall_pos {d : ℕ} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} :
    IsAlphaSmoothAt α f x₀ ↔ LocallyIntegrable f volume ∧ ∀ δ > 0, IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦ secondSymmDiff f x₀ h / ‖h‖ ^ ((d : ℝ) + α))
      (Metric.closedBall 0 δ) volume :=
  ⟨fun ⟨hf, _, hδ₁, h1⟩ ↦ ⟨hf, fun _ hδ₂ ↦ integrableOn_div_norm_rpow_change_radius
      (fun r _ ↦ integrableOn_secondSymmDiff_closedBall hf x₀ r) hδ₁ hδ₂ h1⟩,
   fun ⟨hf, hall⟩ ↦ ⟨hf, 1, zero_lt_one, hall 1 zero_lt_one⟩⟩

/-- Radius independence of `IsStrictlyAlphaSmoothAt`. -/
theorem isStrictlyAlphaSmoothAt_iff_forall_pos {d : ℕ} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} :
    IsStrictlyAlphaSmoothAt α f x₀ ↔ IsAlphaSmoothAt α f x₀ ∧ ∀ δ > 0, IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦ firstSymmDiff f x₀ h / ‖h‖ ^ ((d : ℝ) + α - 3))
      (Metric.closedBall 0 δ) volume :=
  ⟨fun ⟨hα, _, hδ₁, h1⟩ ↦ ⟨hα, fun _ hδ₂ ↦ integrableOn_div_norm_rpow_change_radius
      (fun r _ ↦ integrableOn_firstSymmDiff_closedBall hα.1 x₀ r) hδ₁ hδ₂ h1⟩,
   fun ⟨hα, hall⟩ ↦ ⟨hα, 1, zero_lt_one, hall 1 zero_lt_one⟩⟩

/-- Open-ball equivalence for `IsAlphaSmoothAt`. -/
theorem isAlphaSmoothAt_iff_ball {d : ℕ} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} :
    IsAlphaSmoothAt α f x₀ ↔ LocallyIntegrable f volume ∧ ∃ δ > 0, IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦ secondSymmDiff f x₀ h / ‖h‖ ^ ((d : ℝ) + α))
      (Metric.ball 0 δ) volume :=
  ⟨fun ⟨hf, δ, hδ, h1⟩ ↦ ⟨hf, δ, hδ, h1.mono_set Metric.ball_subset_closedBall⟩,
   fun ⟨hf, δ, hδ, h1⟩ ↦ ⟨hf, δ / 2, half_pos hδ,
     h1.mono_set (Metric.closedBall_subset_ball (half_lt_self hδ))⟩⟩

/-- Open-ball equivalence for `IsStrictlyAlphaSmoothAt`. -/
theorem isStrictlyAlphaSmoothAt_iff_ball {d : ℕ} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} :
    IsStrictlyAlphaSmoothAt α f x₀ ↔ IsAlphaSmoothAt α f x₀ ∧ ∃ δ > 0, IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦ firstSymmDiff f x₀ h / ‖h‖ ^ ((d : ℝ) + α - 3))
      (Metric.ball 0 δ) volume :=
  ⟨fun ⟨hα, δ, hδ, h1⟩ ↦ ⟨hα, δ, hδ, h1.mono_set Metric.ball_subset_closedBall⟩,
   fun ⟨hα, δ, hδ, h1⟩ ↦ ⟨hα, δ / 2, half_pos hδ,
     h1.mono_set (Metric.closedBall_subset_ball (half_lt_self hδ))⟩⟩

/-- From `IsAlphaSmoothAt α f x₀`, `|Δ^2_h f(x₀)| / ‖h‖^{d + α}` is integrable on
`Metric.ball 0 δ` for every `δ > 0`. -/
theorem IsAlphaSmoothAt.integrableOn_secondSymmDiff_ball {d : ℕ} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf : IsAlphaSmoothAt α f x₀) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦ |secondSymmDiff f x₀ h| / ‖h‖ ^ ((d : ℝ) + α))
      (Metric.ball 0 δ) volume :=
  IntegrableOn.congr_fun
    (((isAlphaSmoothAt_iff_forall_pos.mp hf).2 δ hδ).mono_set Metric.ball_subset_closedBall).norm
    (fun h _ ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)])
    measurableSet_ball

/-- From `IsStrictlyAlphaSmoothAt α f x₀`, `|Δ^1_h f(x₀)| / ‖h‖^{(d + α - 3)_+}` is integrable
on `Metric.ball 0 δ` for every `δ > 0`. -/
theorem IsStrictlyAlphaSmoothAt.integrableOn_firstSymmDiff_ball_max {d : ℕ} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf : IsStrictlyAlphaSmoothAt α f x₀) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        |firstSymmDiff f x₀ h| / ‖h‖ ^ max ((d : ℝ) + α - 3) 0) (Metric.ball 0 δ) volume := by
  rcases le_or_gt ((d : ℝ) + α - 3) 0 with hle | hgt
  · rw [max_eq_right hle]
    exact IntegrableOn.congr_fun
      ((integrableOn_firstSymmDiff_closedBall hf.1.1 x₀ δ).mono_set
        Metric.ball_subset_closedBall).norm
      (fun h _ ↦ by simp [Real.rpow_zero]) measurableSet_ball
  · rw [max_eq_left hgt.le]
    exact IntegrableOn.congr_fun
      (((isStrictlyAlphaSmoothAt_iff_forall_pos.mp hf).2 δ hδ).mono_set
        Metric.ball_subset_closedBall).norm
      (fun h _ ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)])
      measurableSet_ball

end SmoothnessClasses

end Papers.arxiv_2211_06359

end
