/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Wang, "A potential system with
   infinitely many critical periods", arXiv:2210.10245v2, https://arxiv.org/abs/2210.10245v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarHamiltonian.ChiconePeriod
public import PaperLib.Analysis.PlanarHamiltonian.Quadrature
public import Mathlib.Topology.Order.LocalExtr

/-!
# Core Definitions for `x' = -y, y' = x + λ sin x`

Definitions, predicates, and `rfl`-level API lemmas for the planar potential system
$$x'(t) = -y(t), \qquad y'(t) = g_\lambda(x(t)) = x(t) + \lambda \sin(x(t))$$
with even potential energy $G_\lambda(x) = \frac{x^2}{2} + \lambda(1 - \cos x)$.

## Main declarations

* **System, vector fields & potential definitions**:
  `Papers.arxiv_2210_10245.potentialSystemForce`,
  `Papers.arxiv_2210_10245.potentialSystemEnergy`,
  `Papers.arxiv_2210_10245.IsPlanarPotentialSol`,
  `Papers.arxiv_2210_10245.potentialPlanarVec`,
  `Papers.arxiv_2210_10245.perturbedHarmonicVec`.
* **Global even centers, turning points & period function**:
  `Papers.arxiv_2210_10245.IsGlobalEvenCenter`, `Papers.arxiv_2210_10245.turningPoint`,
  `Papers.arxiv_2210_10245.evenCenterPeriod`.
* **Critical periods & global-center parameter locus**:
  `Papers.arxiv_2210_10245.IsCriticalPeriod`,
  `Papers.arxiv_2210_10245.IsStrictLocalMinPeriod`,
  `Papers.arxiv_2210_10245.IsStrictLocalMaxPeriod`,
  `Papers.arxiv_2210_10245.IsGlobalPotentialParam`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2210.10245v2`):
  - `\eqref{SN}` (lines 54–63): `IsPlanarPotentialSol`, `potentialPlanarVec`.
  - Section 1 period function & critical periods (lines 65–83): `IsGlobalEvenCenter`,
    `turningPoint`, `evenCenterPeriod`, `IsCriticalPeriod`, `IsStrictLocalMinPeriod`,
    `IsStrictLocalMaxPeriod`.
  - `\eqref{SP}` (lines 114–129): `potentialSystemForce`, `potentialSystemEnergy`,
    `IsGlobalPotentialParam`.
  - Section 2 variation lemma (`\label{VLEMA}`, lines 219–237): `perturbedHarmonicVec`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2210_10245

/-- Restoring force `g_λ(x) = x + λ * sin x` of the perturbed harmonic oscillator `\eqref{SP}`. -/
noncomputable def potentialSystemForce (lam x : ℝ) : ℝ :=
  x + lam * Real.sin x

theorem potentialSystemForce_def (lam : ℝ) :
    potentialSystemForce lam = fun x ↦ x + lam * Real.sin x := rfl

@[simp, grind =]
theorem potentialSystemForce_apply (lam x : ℝ) :
    potentialSystemForce lam x = x + lam * Real.sin x := rfl

/-- Potential energy `G_λ(x) = x ^ 2 / 2 + λ * (1 - cos x)` of `\eqref{SP}` with `G_λ(0) = 0`
and `G_λ'(x) = g_λ(x)`. -/
noncomputable def potentialSystemEnergy (lam x : ℝ) : ℝ :=
  x ^ 2 / 2 + lam * (1 - Real.cos x)

theorem potentialSystemEnergy_def (lam : ℝ) :
    potentialSystemEnergy lam = fun x ↦ x ^ 2 / 2 + lam * (1 - Real.cos x) := rfl

@[simp, grind =]
theorem potentialSystemEnergy_apply (lam x : ℝ) :
    potentialSystemEnergy lam x = x ^ 2 / 2 + lam * (1 - Real.cos x) := rfl

/-- Solution predicate for the planar conservative potential system
`x'(t) = -y(t)`, `y'(t) = g(x(t))` (`\eqref{SN}`). -/
def IsPlanarPotentialSol (g x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (-y t) t ∧ HasDerivAt y (g (x t)) t

theorem isPlanarPotentialSol_def (g x y : ℝ → ℝ) :
    IsPlanarPotentialSol g x y = (∀ t : ℝ, HasDerivAt x (-y t) t ∧ HasDerivAt y (g (x t)) t) := rfl

@[simp, grind =]
theorem isPlanarPotentialSol_iff (g x y : ℝ → ℝ) :
    IsPlanarPotentialSol g x y ↔ ∀ t : ℝ, HasDerivAt x (-y t) t ∧ HasDerivAt y (g (x t)) t :=
  Iff.rfl

/-- Planar vector field `(x, y) ↦ (-y, g(x))` of the potential system `\eqref{SN}`. -/
def potentialPlanarVec (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (-p.2, g p.1)

theorem potentialPlanarVec_def (g : ℝ → ℝ) :
    potentialPlanarVec g = fun p ↦ (-p.2, g p.1) := rfl

@[simp, grind =]
theorem potentialPlanarVec_apply (g : ℝ → ℝ) (p : ℝ × ℝ) :
    potentialPlanarVec g p = (-p.2, g p.1) := rfl

/-- Perturbed harmonic oscillator vector field `(x, y) ↦ (-y + λ f(x, y), x + λ g(x, y))`
(`main.tex`, Lemma `\label{VLEMA}`). -/
def perturbedHarmonicVec (f g : ℝ × ℝ → ℝ) (lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2 + lam * f p, p.1 + lam * g p)

theorem perturbedHarmonicVec_def (f g : ℝ × ℝ → ℝ) (lam : ℝ) :
    perturbedHarmonicVec f g lam = fun p ↦ (-p.2 + lam * f p, p.1 + lam * g p) := rfl

@[simp, grind =]
theorem perturbedHarmonicVec_apply (f g : ℝ × ℝ → ℝ) (lam : ℝ) (p : ℝ × ℝ) :
    perturbedHarmonicVec f g lam p = (-p.2 + lam * f p, p.1 + lam * g p) := rfl

/-- Hypothesis bundle for an even potential `G` (`G' = g`) generating a global center at the
origin: `G` is even, `G(0) = 0`, `G'(x) = g(x)` everywhere, `g(x) > 0` for all `x > 0`, and
`G(x) → +∞` as `x → +∞`. -/
structure IsGlobalEvenCenter (g G : ℝ → ℝ) : Prop where
  even_energy : ∀ x : ℝ, G (-x) = G x
  energy_zero : G 0 = 0
  hasDerivAt_energy : ∀ x : ℝ, HasDerivAt G (g x) x
  force_pos : ∀ x : ℝ, 0 < x → 0 < g x
  tendsto_energy_atTop : Tendsto G atTop atTop

theorem isGlobalEvenCenter_iff (g G : ℝ → ℝ) :
    IsGlobalEvenCenter g G ↔
      (∀ x : ℝ, G (-x) = G x) ∧ G 0 = 0 ∧ (∀ x : ℝ, HasDerivAt G (g x) x) ∧
        (∀ x : ℝ, 0 < x → 0 < g x) ∧ Tendsto G atTop atTop :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Positive right turning point `x_h > 0` satisfying `G(x_h) = h` for `h > 0`. -/
noncomputable def turningPoint (G : ℝ → ℝ) (h : ℝ) : ℝ := by
  classical
  exact if ex : ∃ x : ℝ, 0 < x ∧ G x = h then Classical.choose ex else 0

theorem turningPoint_def (G : ℝ → ℝ) (h : ℝ) [Decidable (∃ x : ℝ, 0 < x ∧ G x = h)] :
    turningPoint G h = if ex : ∃ x : ℝ, 0 < x ∧ G x = h then Classical.choose ex else 0 := by
  dsimp only [turningPoint]; convert rfl

/-- Minimal period `T(h)` of the periodic oval `y ^ 2 / 2 + G(x) = h` (`h > 0`) for an even
global-center potential `G`, defined via `ODE.hamiltonianPeriod`. -/
noncomputable def evenCenterPeriod (G : ℝ → ℝ) (h : ℝ) : ℝ :=
  ODE.hamiltonianPeriod G h (-turningPoint G h) (turningPoint G h)

theorem evenCenterPeriod_def (G : ℝ → ℝ) :
    evenCenterPeriod G =
      fun h ↦ ODE.hamiltonianPeriod G h (-turningPoint G h) (turningPoint G h) := rfl

@[simp, grind =]
theorem evenCenterPeriod_apply (G : ℝ → ℝ) (h : ℝ) :
    evenCenterPeriod G h = ODE.hamiltonianPeriod G h (-turningPoint G h) (turningPoint G h) := rfl

/-- Critical period of `T : ℝ → ℝ`: an energy level `h > 0` where `T` is differentiable with
`T'(h) = 0` and `h` is an isolated zero of `T'` (`main.tex`, lines 81–83). -/
def IsCriticalPeriod (T : ℝ → ℝ) (h : ℝ) : Prop :=
  0 < h ∧ HasDerivAt T 0 h ∧ ∀ᶠ E in 𝓝[≠] h, deriv T E ≠ 0

theorem isCriticalPeriod_def (T : ℝ → ℝ) (h : ℝ) :
    IsCriticalPeriod T h = (0 < h ∧ HasDerivAt T 0 h ∧ ∀ᶠ E in 𝓝[≠] h, deriv T E ≠ 0) := rfl

@[simp, grind =]
theorem isCriticalPeriod_iff (T : ℝ → ℝ) (h : ℝ) :
    IsCriticalPeriod T h ↔ 0 < h ∧ HasDerivAt T 0 h ∧ ∀ᶠ E in 𝓝[≠] h, deriv T E ≠ 0 :=
  Iff.rfl

/-- A point where `T` is not differentiable cannot be a critical period of `T`. -/
theorem not_isCriticalPeriod_of_not_differentiableAt {T : ℝ → ℝ} {h : ℝ}
    (hnd : ¬ DifferentiableAt ℝ T h) : ¬ IsCriticalPeriod T h :=
  fun hc ↦ hnd hc.2.1.differentiableAt

/-- Strict local minimum of the period function `T` at energy `h > 0`. -/
def IsStrictLocalMinPeriod (T : ℝ → ℝ) (h : ℝ) : Prop :=
  0 < h ∧ ∀ᶠ E in 𝓝[≠] h, T h < T E

theorem isStrictLocalMinPeriod_def (T : ℝ → ℝ) (h : ℝ) :
    IsStrictLocalMinPeriod T h = (0 < h ∧ ∀ᶠ E in 𝓝[≠] h, T h < T E) := rfl

@[simp, grind =]
theorem isStrictLocalMinPeriod_iff (T : ℝ → ℝ) (h : ℝ) :
    IsStrictLocalMinPeriod T h ↔ 0 < h ∧ ∀ᶠ E in 𝓝[≠] h, T h < T E :=
  Iff.rfl

/-- Strict local maximum of the period function `T` at energy `h > 0`. -/
def IsStrictLocalMaxPeriod (T : ℝ → ℝ) (h : ℝ) : Prop :=
  0 < h ∧ ∀ᶠ E in 𝓝[≠] h, T E < T h

theorem isStrictLocalMaxPeriod_def (T : ℝ → ℝ) (h : ℝ) :
    IsStrictLocalMaxPeriod T h = (0 < h ∧ ∀ᶠ E in 𝓝[≠] h, T E < T h) := rfl

@[simp, grind =]
theorem isStrictLocalMaxPeriod_iff (T : ℝ → ℝ) (h : ℝ) :
    IsStrictLocalMaxPeriod T h ↔ 0 < h ∧ ∀ᶠ E in 𝓝[≠] h, T E < T h :=
  Iff.rfl

/-- Exact global-center parameter condition for `\eqref{SP}`: `x + λ sin x > 0` for all `x > 0`.
This holds for every `λ ∈ [-1, 1]` (and up to the first root of `tan x = x` in `(π, 3π / 2)`),
and automatically implies `λ ≥ -1`. -/
def IsGlobalPotentialParam (lam : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → 0 < potentialSystemForce lam x

theorem isGlobalPotentialParam_def (lam : ℝ) :
    IsGlobalPotentialParam lam = (∀ x : ℝ, 0 < x → 0 < potentialSystemForce lam x) := rfl

@[simp, grind =]
theorem isGlobalPotentialParam_iff (lam : ℝ) :
    IsGlobalPotentialParam lam ↔ ∀ x : ℝ, 0 < x → 0 < potentialSystemForce lam x :=
  Iff.rfl

end Papers.arxiv_2210_10245
