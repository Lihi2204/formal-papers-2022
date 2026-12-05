module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando V. Ravelo, Pedro S. Peixoto,
   Martin Schreiber, "An explicit exponential time integrator based on Faber polynomials and its
   application to seismic wave modelling", arXiv:2211.00084, https://arxiv.org/abs/2211.00084.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2211_00084.PMLDamping

/-!
# Continuous Wave Equations with PML and Interior Reductions (Section 3.1 & Appendix A.1)

Formalization of the continuous acoustic and elastic wave equation systems with Perfectly Matching
Layer (PML) absorbing boundary conditions and their physical-interior reductions from Section 3.1
and Appendix A.1 of Ravelo, Peixoto, and Schreiber (`arXiv:2211.00084`), verified under standard
Lean axioms.

## Main declarations

* **Continuous PML wave PDE predicates**:
  `Papers.arxiv_2211_00084.IsAcousticWave1D2SDPML` (with `_def`, `_iff`),
  `Papers.arxiv_2211_00084.IsAcousticWave1D1SDPML` (with `_def`),
  `Papers.arxiv_2211_00084.IsAcousticWave2D2SDPML` (with `_def`),
  `Papers.arxiv_2211_00084.IsAcousticWave2D1SDPML` (with `_def`),
  `Papers.arxiv_2211_00084.IsElasticWave2DPML` (with `_def`).
* **Interior reduction theorems**:
  `Papers.arxiv_2211_00084.isAcousticWave1D2SDPML_interior_wave_eq`,
  `Papers.arxiv_2211_00084.isAcousticWave1D2SDPML_interior_pmlDamping`,
  `Papers.arxiv_2211_00084.isAcousticWave1D1SDPML_interior_system`,
  `Papers.arxiv_2211_00084.isAcousticWave2D2SDPML_interior_wave_eq`,
  `Papers.arxiv_2211_00084.isAcousticWave2D1SDPML_interior_system`,
  `Papers.arxiv_2211_00084.isElasticWave2DPML_interior_elastodynamics`.

## Source correspondence

* `manuscript_Faber_polynomials.tex`:
  - Section 3.1 (`\label{eq_2SD_1D}`, 2D 2SD and 1SD systems):
    `IsAcousticWave1D2SDPML`, `IsAcousticWave1D1SDPML`, `IsAcousticWave2D2SDPML`,
    `IsAcousticWave2D1SDPML`, and interior reduction theorems.
  - Appendix A.1:
    `IsAcousticWave1D2SDPML` (inhomogeneous forcing `+ f(x, t)`), `IsElasticWave2DPML`, and
    `isElasticWave2DPML_interior_elastodynamics`.

## Formalization Notes

* In Section 3.1 (`\label{eq_2SD_1D}`, line 344), the `+` sign between the matrix-vector product
  and the forcing vector `(0, f, 0)^T` is omitted; Appendix A.1 (line 1075) restores `+ f(x, t)`.
  `IsAcousticWave1D2SDPML` formalizes the complete Appendix A.1 system with `+ f(x, t)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_00084

/-! ### Continuous wave PDE predicates (Section 3.1 and Appendix A.1) -/

section WavePredicates

/-- Classical continuous solution predicate for the inhomogeneous 1D acoustic wave equation in
second-order spatial derivative (2SD) form with PML damping profile `βx` and source term `f` on
spatial domain `Ω` and time `(t₀, ∞)`. -/
def IsAcousticWave1D2SDPML (Ω : Set ℝ) (t₀ : ℝ) (c βx : ℝ → ℝ)
    (f u v w : ℝ × ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t > t₀,
    DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ v (x, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ w (x, s)) t ∧
    DifferentiableAt ℝ (fun x' ↦ u (x', t)) x ∧
    DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ u (x'', t)) x') x ∧
    DifferentiableAt ℝ (fun x' ↦ w (x', t)) x ∧
    deriv (fun s ↦ u (x, s)) t = v (x, t) ∧
    deriv (fun s ↦ v (x, s)) t =
      -βx x * v (x, t) +
        (c x) ^ 2 *
          (deriv (fun x' ↦ deriv (fun x'' ↦ u (x'', t)) x') x +
            deriv (fun x' ↦ w (x', t)) x) +
        f (x, t) ∧
    deriv (fun s ↦ w (x, s)) t =
      -βx x * (w (x, t) + deriv (fun x' ↦ u (x', t)) x)

/-- Definitional unfolding of `IsAcousticWave1D2SDPML`. -/
theorem isAcousticWave1D2SDPML_def (Ω : Set ℝ) (t₀ : ℝ) (c βx : ℝ → ℝ)
    (f u v w : ℝ × ℝ → ℝ) :
    IsAcousticWave1D2SDPML Ω t₀ c βx f u v w ↔
      ∀ x ∈ Ω, ∀ t > t₀,
        DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ v (x, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ w (x, s)) t ∧
        DifferentiableAt ℝ (fun x' ↦ u (x', t)) x ∧
        DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ u (x'', t)) x') x ∧
        DifferentiableAt ℝ (fun x' ↦ w (x', t)) x ∧
        deriv (fun s ↦ u (x, s)) t = v (x, t) ∧
        deriv (fun s ↦ v (x, s)) t =
          -βx x * v (x, t) +
            (c x) ^ 2 *
              (deriv (fun x' ↦ deriv (fun x'' ↦ u (x'', t)) x') x +
                deriv (fun x' ↦ w (x', t)) x) +
            f (x, t) ∧
        deriv (fun s ↦ w (x, s)) t =
          -βx x * (w (x, t) + deriv (fun x' ↦ u (x', t)) x) := Iff.rfl

/-- Characterization of `IsAcousticWave1D2SDPML`. -/
@[simp, grind =]
theorem isAcousticWave1D2SDPML_iff (Ω : Set ℝ) (t₀ : ℝ) (c βx : ℝ → ℝ)
    (f u v w : ℝ × ℝ → ℝ) :
    IsAcousticWave1D2SDPML Ω t₀ c βx f u v w ↔
      ∀ x ∈ Ω, ∀ t > t₀,
        DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ v (x, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ w (x, s)) t ∧
        DifferentiableAt ℝ (fun x' ↦ u (x', t)) x ∧
        DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ u (x'', t)) x') x ∧
        DifferentiableAt ℝ (fun x' ↦ w (x', t)) x ∧
        deriv (fun s ↦ u (x, s)) t = v (x, t) ∧
        deriv (fun s ↦ v (x, s)) t =
          -βx x * v (x, t) +
            (c x) ^ 2 *
              (deriv (fun x' ↦ deriv (fun x'' ↦ u (x'', t)) x') x +
                deriv (fun x' ↦ w (x', t)) x) +
            f (x, t) ∧
        deriv (fun s ↦ w (x, s)) t =
          -βx x * (w (x, t) + deriv (fun x' ↦ u (x', t)) x) := Iff.rfl

/-- Classical continuous solution predicate for the 1D acoustic wave equation in first-order
spatial derivative (1SD) form with PML on spatial domain `Ω` and time `(t₀, ∞)`. -/
def IsAcousticWave1D1SDPML (Ω : Set ℝ) (t₀ : ℝ) (c βx : ℝ → ℝ)
    (f u v w : ℝ × ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t > t₀,
    DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ v (x, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ w (x, s)) t ∧
    DifferentiableAt ℝ (fun x' ↦ u (x', t)) x ∧
    DifferentiableAt ℝ (fun x' ↦ v (x', t)) x ∧
    IntervalIntegrable (fun s ↦ f (x, s)) MeasureTheory.volume t₀ t ∧
    deriv (fun s ↦ u (x, s)) t =
      (c x) ^ 2 * (deriv (fun x' ↦ v (x', t)) x - w (x, t)) + ∫ s in t₀..t, f (x, s) ∧
    deriv (fun s ↦ v (x, s)) t = -βx x * v (x, t) + deriv (fun x' ↦ u (x', t)) x ∧
    deriv (fun s ↦ w (x, s)) t = βx x * (-w (x, t) + deriv (fun x' ↦ v (x', t)) x)

/-- Definitional unfolding of `IsAcousticWave1D1SDPML`. -/
@[simp, grind =]
theorem isAcousticWave1D1SDPML_def (Ω : Set ℝ) (t₀ : ℝ) (c βx : ℝ → ℝ)
    (f u v w : ℝ × ℝ → ℝ) :
    IsAcousticWave1D1SDPML Ω t₀ c βx f u v w ↔
      ∀ x ∈ Ω, ∀ t > t₀,
        DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ v (x, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ w (x, s)) t ∧
        DifferentiableAt ℝ (fun x' ↦ u (x', t)) x ∧
        DifferentiableAt ℝ (fun x' ↦ v (x', t)) x ∧
        IntervalIntegrable (fun s ↦ f (x, s)) MeasureTheory.volume t₀ t ∧
        deriv (fun s ↦ u (x, s)) t =
          (c x) ^ 2 * (deriv (fun x' ↦ v (x', t)) x - w (x, t)) + ∫ s in t₀..t, f (x, s) ∧
        deriv (fun s ↦ v (x, s)) t = -βx x * v (x, t) + deriv (fun x' ↦ u (x', t)) x ∧
        deriv (fun s ↦ w (x, s)) t = βx x * (-w (x, t) + deriv (fun x' ↦ v (x', t)) x) :=
  Iff.rfl

/-- Classical continuous solution predicate for the 2D acoustic wave equation in second-order
spatial derivative (2SD) form with PML on spatial domain `Ω` and time `(t₀, ∞)`. -/
def IsAcousticWave2D2SDPML (Ω : Set (ℝ × ℝ)) (t₀ : ℝ) (c : ℝ × ℝ → ℝ) (βx βy : ℝ → ℝ)
    (f u v wx wy : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ Ω, ∀ t > t₀,
    let x := p.1
    let y := p.2
    DifferentiableAt ℝ (fun s ↦ u (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ v (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ wx (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ wy (x, y, s)) t ∧
    DifferentiableAt ℝ (fun x' ↦ u (x', y, t)) x ∧
    DifferentiableAt ℝ (fun y' ↦ u (x, y', t)) y ∧
    DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ u (x'', y, t)) x') x ∧
    DifferentiableAt ℝ (fun y' ↦ deriv (fun y'' ↦ u (x, y'', t)) y') y ∧
    DifferentiableAt ℝ (fun x' ↦ wx (x', y, t)) x ∧
    DifferentiableAt ℝ (fun y' ↦ wy (x, y', t)) y ∧
    deriv (fun s ↦ u (x, y, s)) t = v (x, y, t) ∧
    deriv (fun s ↦ v (x, y, s)) t =
      -(βx x + βy y) * v (x, y, t) - βx x * βy y * u (x, y, t) +
        (c (x, y)) ^ 2 *
          (deriv (fun x' ↦ deriv (fun x'' ↦ u (x'', y, t)) x') x +
            deriv (fun y' ↦ deriv (fun y'' ↦ u (x, y'', t)) y') y +
            deriv (fun x' ↦ wx (x', y, t)) x +
            deriv (fun y' ↦ wy (x, y', t)) y) +
        f (x, y, t) ∧
    deriv (fun s ↦ wx (x, y, s)) t =
      -βx x * wx (x, y, t) + (βy y - βx x) * deriv (fun x' ↦ u (x', y, t)) x ∧
    deriv (fun s ↦ wy (x, y, s)) t =
      -βy y * wy (x, y, t) + (βx x - βy y) * deriv (fun y' ↦ u (x, y', t)) y

/-- Definitional unfolding of `IsAcousticWave2D2SDPML`. -/
@[simp, grind =]
theorem isAcousticWave2D2SDPML_def (Ω : Set (ℝ × ℝ)) (t₀ : ℝ) (c : ℝ × ℝ → ℝ)
    (βx βy : ℝ → ℝ) (f u v wx wy : ℝ × ℝ × ℝ → ℝ) :
    IsAcousticWave2D2SDPML Ω t₀ c βx βy f u v wx wy ↔
      ∀ p ∈ Ω, ∀ t > t₀,
        let x := p.1
        let y := p.2
        DifferentiableAt ℝ (fun s ↦ u (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ v (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ wx (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ wy (x, y, s)) t ∧
        DifferentiableAt ℝ (fun x' ↦ u (x', y, t)) x ∧
        DifferentiableAt ℝ (fun y' ↦ u (x, y', t)) y ∧
        DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ u (x'', y, t)) x') x ∧
        DifferentiableAt ℝ (fun y' ↦ deriv (fun y'' ↦ u (x, y'', t)) y') y ∧
        DifferentiableAt ℝ (fun x' ↦ wx (x', y, t)) x ∧
        DifferentiableAt ℝ (fun y' ↦ wy (x, y', t)) y ∧
        deriv (fun s ↦ u (x, y, s)) t = v (x, y, t) ∧
        deriv (fun s ↦ v (x, y, s)) t =
          -(βx x + βy y) * v (x, y, t) - βx x * βy y * u (x, y, t) +
            (c (x, y)) ^ 2 *
              (deriv (fun x' ↦ deriv (fun x'' ↦ u (x'', y, t)) x') x +
                deriv (fun y' ↦ deriv (fun y'' ↦ u (x, y'', t)) y') y +
                deriv (fun x' ↦ wx (x', y, t)) x +
                deriv (fun y' ↦ wy (x, y', t)) y) +
            f (x, y, t) ∧
        deriv (fun s ↦ wx (x, y, s)) t =
          -βx x * wx (x, y, t) + (βy y - βx x) * deriv (fun x' ↦ u (x', y, t)) x ∧
        deriv (fun s ↦ wy (x, y, s)) t =
          -βy y * wy (x, y, t) + (βx x - βy y) * deriv (fun y' ↦ u (x, y', t)) y :=
  Iff.rfl

/-- Classical continuous solution predicate for the 2D acoustic wave equation in first-order
spatial derivative (1SD) form with PML on spatial domain `Ω` and time `(t₀, ∞)`. -/
def IsAcousticWave2D1SDPML (Ω : Set (ℝ × ℝ)) (t₀ : ℝ) (c : ℝ × ℝ → ℝ) (βx βy : ℝ → ℝ)
    (f u vx vy wx wy : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ Ω, ∀ t > t₀,
    let x := p.1
    let y := p.2
    DifferentiableAt ℝ (fun s ↦ u (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ vx (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ vy (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ wx (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ wy (x, y, s)) t ∧
    DifferentiableAt ℝ (fun x' ↦ u (x', y, t)) x ∧
    DifferentiableAt ℝ (fun y' ↦ u (x, y', t)) y ∧
    DifferentiableAt ℝ (fun x' ↦ vx (x', y, t)) x ∧
    DifferentiableAt ℝ (fun y' ↦ vy (x, y', t)) y ∧
    IntervalIntegrable (fun s ↦ f (x, y, s)) MeasureTheory.volume t₀ t ∧
    deriv (fun s ↦ u (x, y, s)) t =
      (c (x, y)) ^ 2 *
        (deriv (fun x' ↦ vx (x', y, t)) x + deriv (fun y' ↦ vy (x, y', t)) y -
          wx (x, y, t) - wy (x, y, t)) +
        ∫ s in t₀..t, f (x, y, s) ∧
    deriv (fun s ↦ vx (x, y, s)) t = -βx x * vx (x, y, t) + deriv (fun x' ↦ u (x', y, t)) x ∧
    deriv (fun s ↦ vy (x, y, s)) t = -βy y * vy (x, y, t) + deriv (fun y' ↦ u (x, y', t)) y ∧
    deriv (fun s ↦ wx (x, y, s)) t =
      βx x * (-wx (x, y, t) + deriv (fun x' ↦ vx (x', y, t)) x) ∧
    deriv (fun s ↦ wy (x, y, s)) t =
      βy y * (-wy (x, y, t) + deriv (fun y' ↦ vy (x, y', t)) y)

/-- Definitional unfolding of `IsAcousticWave2D1SDPML`. -/
@[simp, grind =]
theorem isAcousticWave2D1SDPML_def (Ω : Set (ℝ × ℝ)) (t₀ : ℝ) (c : ℝ × ℝ → ℝ)
    (βx βy : ℝ → ℝ) (f u vx vy wx wy : ℝ × ℝ × ℝ → ℝ) :
    IsAcousticWave2D1SDPML Ω t₀ c βx βy f u vx vy wx wy ↔
      ∀ p ∈ Ω, ∀ t > t₀,
        let x := p.1
        let y := p.2
        DifferentiableAt ℝ (fun s ↦ u (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ vx (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ vy (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ wx (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ wy (x, y, s)) t ∧
        DifferentiableAt ℝ (fun x' ↦ u (x', y, t)) x ∧
        DifferentiableAt ℝ (fun y' ↦ u (x, y', t)) y ∧
        DifferentiableAt ℝ (fun x' ↦ vx (x', y, t)) x ∧
        DifferentiableAt ℝ (fun y' ↦ vy (x, y', t)) y ∧
        IntervalIntegrable (fun s ↦ f (x, y, s)) MeasureTheory.volume t₀ t ∧
        deriv (fun s ↦ u (x, y, s)) t =
          (c (x, y)) ^ 2 *
            (deriv (fun x' ↦ vx (x', y, t)) x + deriv (fun y' ↦ vy (x, y', t)) y -
              wx (x, y, t) - wy (x, y, t)) +
            ∫ s in t₀..t, f (x, y, s) ∧
        deriv (fun s ↦ vx (x, y, s)) t =
          -βx x * vx (x, y, t) + deriv (fun x' ↦ u (x', y, t)) x ∧
        deriv (fun s ↦ vy (x, y, s)) t =
          -βy y * vy (x, y, t) + deriv (fun y' ↦ u (x, y', t)) y ∧
        deriv (fun s ↦ wx (x, y, s)) t =
          βx x * (-wx (x, y, t) + deriv (fun x' ↦ vx (x', y, t)) x) ∧
        deriv (fun s ↦ wy (x, y, s)) t =
          βy y * (-wy (x, y, t) + deriv (fun y' ↦ vy (x, y', t)) y) := Iff.rfl

/-- Classical continuous solution predicate for the 11-equation 2D elastic wave system with PML
damping profiles `βx`, `βy` on spatial domain `Ω` and time `(t₀, ∞)` with nonvanishing density
`ρ (x, y) ≠ 0`. -/
def IsElasticWave2DPML (Ω : Set (ℝ × ℝ)) (t₀ : ℝ) (ρ μ lam : ℝ × ℝ → ℝ) (βx βy : ℝ → ℝ)
    (fx fy ux uy vx vy Txx Txy Tyy wxx wxy wyx wyy : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ Ω, ∀ t > t₀,
    let x := p.1
    let y := p.2
    ρ (x, y) ≠ 0 ∧
    DifferentiableAt ℝ (fun s ↦ ux (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ uy (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ vx (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ vy (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ Txx (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ Txy (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ Tyy (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ wxx (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ wxy (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ wyx (x, y, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ wyy (x, y, s)) t ∧
    DifferentiableAt ℝ (fun x' ↦ Txx (x', y, t)) x ∧
    DifferentiableAt ℝ (fun y' ↦ Txy (x, y', t)) y ∧
    DifferentiableAt ℝ (fun x' ↦ Txy (x', y, t)) x ∧
    DifferentiableAt ℝ (fun y' ↦ Tyy (x, y', t)) y ∧
    DifferentiableAt ℝ (fun x' ↦ wxx (x', y, t)) x ∧
    DifferentiableAt ℝ (fun y' ↦ wxy (x, y', t)) y ∧
    DifferentiableAt ℝ (fun x' ↦ wyx (x', y, t)) x ∧
    DifferentiableAt ℝ (fun y' ↦ wyy (x, y', t)) y ∧
    DifferentiableAt ℝ (fun x' ↦ vx (x', y, t)) x ∧
    DifferentiableAt ℝ (fun y' ↦ vx (x, y', t)) y ∧
    DifferentiableAt ℝ (fun x' ↦ vy (x', y, t)) x ∧
    DifferentiableAt ℝ (fun y' ↦ vy (x, y', t)) y ∧
    DifferentiableAt ℝ (fun x' ↦ ux (x', y, t)) x ∧
    DifferentiableAt ℝ (fun y' ↦ ux (x, y', t)) y ∧
    DifferentiableAt ℝ (fun x' ↦ uy (x', y, t)) x ∧
    DifferentiableAt ℝ (fun y' ↦ uy (x, y', t)) y ∧
    deriv (fun s ↦ ux (x, y, s)) t = vx (x, y, t) ∧
    deriv (fun s ↦ uy (x, y, s)) t = vy (x, y, t) ∧
    deriv (fun s ↦ vx (x, y, s)) t =
      -(βx x + βy y) * vx (x, y, t) - βx x * βy y * ux (x, y, t) +
        (ρ (x, y))⁻¹ *
          (deriv (fun x' ↦ Txx (x', y, t) + wxx (x', y, t)) x +
            deriv (fun y' ↦ Txy (x, y', t) + wxy (x, y', t)) y) +
        fx (x, y, t) ∧
    deriv (fun s ↦ vy (x, y, s)) t =
      -(βx x + βy y) * vy (x, y, t) - βx x * βy y * uy (x, y, t) +
        (ρ (x, y))⁻¹ *
          (deriv (fun x' ↦ Txy (x', y, t) + wyx (x', y, t)) x +
            deriv (fun y' ↦ Tyy (x, y', t) + wyy (x, y', t)) y) +
        fy (x, y, t) ∧
    deriv (fun s ↦ Txx (x, y, s)) t =
      (2 * μ (x, y) + lam (x, y)) * deriv (fun x' ↦ vx (x', y, t)) x +
        lam (x, y) * deriv (fun y' ↦ vy (x, y', t)) y ∧
    deriv (fun s ↦ Txy (x, y, s)) t =
      μ (x, y) *
        (deriv (fun y' ↦ vx (x, y', t)) y + deriv (fun x' ↦ vy (x', y, t)) x) ∧
    deriv (fun s ↦ Tyy (x, y, s)) t =
      lam (x, y) * deriv (fun x' ↦ vx (x', y, t)) x +
        (2 * μ (x, y) + lam (x, y)) * deriv (fun y' ↦ vy (x, y', t)) y ∧
    deriv (fun s ↦ wxx (x, y, s)) t =
      -βx x * wxx (x, y, t) +
        (βy y - βx x) * (2 * μ (x, y) + lam (x, y)) * deriv (fun x' ↦ ux (x', y, t)) x ∧
    deriv (fun s ↦ wxy (x, y, s)) t =
      -βy y * wxy (x, y, t) +
        (βx x - βy y) * μ (x, y) * deriv (fun y' ↦ ux (x, y', t)) y ∧
    deriv (fun s ↦ wyx (x, y, s)) t =
      -βx x * wyx (x, y, t) +
        (βy y - βx x) * μ (x, y) * deriv (fun x' ↦ uy (x', y, t)) x ∧
    deriv (fun s ↦ wyy (x, y, s)) t =
      -βy y * wyy (x, y, t) +
        (βx x - βy y) * (2 * μ (x, y) + lam (x, y)) * deriv (fun y' ↦ uy (x, y', t)) y

/-- Definitional unfolding of `IsElasticWave2DPML`. -/
@[simp, grind =]
theorem isElasticWave2DPML_def (Ω : Set (ℝ × ℝ)) (t₀ : ℝ) (ρ μ lam : ℝ × ℝ → ℝ)
    (βx βy : ℝ → ℝ)
    (fx fy ux uy vx vy Txx Txy Tyy wxx wxy wyx wyy : ℝ × ℝ × ℝ → ℝ) :
    IsElasticWave2DPML Ω t₀ ρ μ lam βx βy fx fy ux uy vx vy Txx Txy Tyy wxx wxy wyx wyy ↔
      ∀ p ∈ Ω, ∀ t > t₀,
        let x := p.1
        let y := p.2
        ρ (x, y) ≠ 0 ∧
        DifferentiableAt ℝ (fun s ↦ ux (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ uy (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ vx (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ vy (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ Txx (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ Txy (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ Tyy (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ wxx (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ wxy (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ wyx (x, y, s)) t ∧
        DifferentiableAt ℝ (fun s ↦ wyy (x, y, s)) t ∧
        DifferentiableAt ℝ (fun x' ↦ Txx (x', y, t)) x ∧
        DifferentiableAt ℝ (fun y' ↦ Txy (x, y', t)) y ∧
        DifferentiableAt ℝ (fun x' ↦ Txy (x', y, t)) x ∧
        DifferentiableAt ℝ (fun y' ↦ Tyy (x, y', t)) y ∧
        DifferentiableAt ℝ (fun x' ↦ wxx (x', y, t)) x ∧
        DifferentiableAt ℝ (fun y' ↦ wxy (x, y', t)) y ∧
        DifferentiableAt ℝ (fun x' ↦ wyx (x', y, t)) x ∧
        DifferentiableAt ℝ (fun y' ↦ wyy (x, y', t)) y ∧
        DifferentiableAt ℝ (fun x' ↦ vx (x', y, t)) x ∧
        DifferentiableAt ℝ (fun y' ↦ vx (x, y', t)) y ∧
        DifferentiableAt ℝ (fun x' ↦ vy (x', y, t)) x ∧
        DifferentiableAt ℝ (fun y' ↦ vy (x, y', t)) y ∧
        DifferentiableAt ℝ (fun x' ↦ ux (x', y, t)) x ∧
        DifferentiableAt ℝ (fun y' ↦ ux (x, y', t)) y ∧
        DifferentiableAt ℝ (fun x' ↦ uy (x', y, t)) x ∧
        DifferentiableAt ℝ (fun y' ↦ uy (x, y', t)) y ∧
        deriv (fun s ↦ ux (x, y, s)) t = vx (x, y, t) ∧
        deriv (fun s ↦ uy (x, y, s)) t = vy (x, y, t) ∧
        deriv (fun s ↦ vx (x, y, s)) t =
          -(βx x + βy y) * vx (x, y, t) - βx x * βy y * ux (x, y, t) +
            (ρ (x, y))⁻¹ *
              (deriv (fun x' ↦ Txx (x', y, t) + wxx (x', y, t)) x +
                deriv (fun y' ↦ Txy (x, y', t) + wxy (x, y', t)) y) +
            fx (x, y, t) ∧
        deriv (fun s ↦ vy (x, y, s)) t =
          -(βx x + βy y) * vy (x, y, t) - βx x * βy y * uy (x, y, t) +
            (ρ (x, y))⁻¹ *
              (deriv (fun x' ↦ Txy (x', y, t) + wyx (x', y, t)) x +
                deriv (fun y' ↦ Tyy (x, y', t) + wyy (x, y', t)) y) +
            fy (x, y, t) ∧
        deriv (fun s ↦ Txx (x, y, s)) t =
          (2 * μ (x, y) + lam (x, y)) * deriv (fun x' ↦ vx (x', y, t)) x +
            lam (x, y) * deriv (fun y' ↦ vy (x, y', t)) y ∧
        deriv (fun s ↦ Txy (x, y, s)) t =
          μ (x, y) *
            (deriv (fun y' ↦ vx (x, y', t)) y + deriv (fun x' ↦ vy (x', y, t)) x) ∧
        deriv (fun s ↦ Tyy (x, y, s)) t =
          lam (x, y) * deriv (fun x' ↦ vx (x', y, t)) x +
            (2 * μ (x, y) + lam (x, y)) * deriv (fun y' ↦ vy (x, y', t)) y ∧
        deriv (fun s ↦ wxx (x, y, s)) t =
          -βx x * wxx (x, y, t) +
            (βy y - βx x) * (2 * μ (x, y) + lam (x, y)) * deriv (fun x' ↦ ux (x', y, t)) x ∧
        deriv (fun s ↦ wxy (x, y, s)) t =
          -βy y * wxy (x, y, t) +
            (βx x - βy y) * μ (x, y) * deriv (fun y' ↦ ux (x, y', t)) y ∧
        deriv (fun s ↦ wyx (x, y, s)) t =
          -βx x * wyx (x, y, t) +
            (βy y - βx x) * μ (x, y) * deriv (fun x' ↦ uy (x', y, t)) x ∧
        deriv (fun s ↦ wyy (x, y, s)) t =
          -βy y * wyy (x, y, t) +
            (βx x - βy y) * (2 * μ (x, y) + lam (x, y)) * deriv (fun y' ↦ uy (x, y', t)) y :=
  Iff.rfl

end WavePredicates

/-! ### Interior reductions to classical wave and elastodynamic equations -/

section InteriorReduction

private theorem deriv_eq_zero_of_eventually_zero {f : ℝ → ℝ} {x : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ y ∈ U, f y = 0) :
    deriv f x = 0 := by
  have hev : f =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) hf
  simpa using hev.deriv_eq

/-- In the physical interior where `βx = 0` and `w = 0`, any solution of `IsAcousticWave1D2SDPML`
reduces to the classical 1D second-order wave equation
`∂ₜ² u = c² ∂ₓ² u + f`. -/
theorem isAcousticWave1D2SDPML_interior_wave_eq {Ω U : Set ℝ} {t₀ : ℝ}
    {c βx : ℝ → ℝ} {f u v w : ℝ × ℝ → ℝ}
    (hsol : IsAcousticWave1D2SDPML Ω t₀ c βx f u v w)
    (hU_open : IsOpen U) (hU_sub : U ⊆ Ω)
    (hβ : ∀ x ∈ U, βx x = 0) (hw : ∀ x ∈ U, ∀ t > t₀, w (x, t) = 0) :
    ∀ x ∈ U, ∀ t > t₀,
      deriv (fun s ↦ deriv (fun r ↦ u (x, r)) s) t =
        (c x) ^ 2 * deriv (fun x' ↦ deriv (fun x'' ↦ u (x'', t)) x') x + f (x, t) := by
  intro x hx t ht
  have hxΩ : x ∈ Ω := hU_sub hx
  have hev_t : (fun s ↦ deriv (fun r ↦ u (x, r)) s) =ᶠ[nhds t] (fun s ↦ v (x, s)) := by
    refine Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ ?_
    exact (hsol x hxΩ s hs).2.2.2.2.2.2.1
  have hdt : deriv (fun s ↦ deriv (fun r ↦ u (x, r)) s) t = deriv (fun s ↦ v (x, s)) t :=
    hev_t.deriv_eq
  have hdw : deriv (fun x' ↦ w (x', t)) x = 0 :=
    deriv_eq_zero_of_eventually_zero hU_open hx fun x' hx' ↦ hw x' hx' t ht
  have hv := (hsol x hxΩ t ht).2.2.2.2.2.2.2.1
  rw [hdt, hv, hβ x hx, hdw]
  ring

/-- Specialization of `isAcousticWave1D2SDPML_interior_wave_eq` to the open physical interior
`Set.Ioo (a + δ) (b - δ)` under the quadratic PML profile `pmlDamping1D a b δ β₀`. -/
theorem isAcousticWave1D2SDPML_interior_pmlDamping {a b δ β₀ t₀ : ℝ}
    {c : ℝ → ℝ} {f u v w : ℝ × ℝ → ℝ}
    (hδ : 0 < δ)
    (hsol : IsAcousticWave1D2SDPML (Set.Icc a b) t₀ c (pmlDamping1D a b δ β₀) f u v w)
    (hw : ∀ x ∈ Set.Ioo (a + δ) (b - δ), ∀ t > t₀, w (x, t) = 0) :
    ∀ x ∈ Set.Ioo (a + δ) (b - δ), ∀ t > t₀,
      deriv (fun s ↦ deriv (fun r ↦ u (x, r)) s) t =
        (c x) ^ 2 * deriv (fun x' ↦ deriv (fun x'' ↦ u (x'', t)) x') x + f (x, t) := by
  refine isAcousticWave1D2SDPML_interior_wave_eq hsol isOpen_Ioo ?_ ?_ hw
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    exact pmlDamping1D_of_mem_interior hδ hx.1.le hx.2.le

/-- In the physical domain where `βx = 0` and `w = 0`, any solution of `IsAcousticWave1D1SDPML`
reduces to the undamped first-order acoustic wave system
`∂ₜ u = c² ∂ₓ v + ∫_{t₀}^t f` and `∂ₜ v = ∂ₓ u`. -/
theorem isAcousticWave1D1SDPML_interior_system {Ω U : Set ℝ} {t₀ : ℝ}
    {c βx : ℝ → ℝ} {f u v w : ℝ × ℝ → ℝ}
    (hsol : IsAcousticWave1D1SDPML Ω t₀ c βx f u v w) (hU_sub : U ⊆ Ω)
    (hβ : ∀ x ∈ U, βx x = 0) (hw : ∀ x ∈ U, ∀ t > t₀, w (x, t) = 0) :
    ∀ x ∈ U, ∀ t > t₀,
      deriv (fun s ↦ u (x, s)) t =
        (c x) ^ 2 * deriv (fun x' ↦ v (x', t)) x + ∫ s in t₀..t, f (x, s) ∧
      deriv (fun s ↦ v (x, s)) t = deriv (fun x' ↦ u (x', t)) x := by
  intro x hx t ht
  have h := hsol x (hU_sub hx) t ht
  refine ⟨?_, ?_⟩
  · simpa [hw x hx t ht] using h.2.2.2.2.2.2.1
  · simpa [hβ x hx] using h.2.2.2.2.2.2.2.1

/-- In the physical interior where `βx = 0`, `βy = 0`, `wx = 0`, and `wy = 0`, any solution of
`IsAcousticWave2D2SDPML` reduces to the classical 2D second-order wave equation
`∂ₜ² u = c² (∂ₓ² u + ∂_y² u) + f`. -/
theorem isAcousticWave2D2SDPML_interior_wave_eq {Ω U : Set (ℝ × ℝ)} {t₀ : ℝ}
    {c : ℝ × ℝ → ℝ} {βx βy : ℝ → ℝ} {f u v wx wy : ℝ × ℝ × ℝ → ℝ}
    (hsol : IsAcousticWave2D2SDPML Ω t₀ c βx βy f u v wx wy)
    (hU_open : IsOpen U) (hU_sub : U ⊆ Ω)
    (hβx : ∀ p ∈ U, βx p.1 = 0) (hβy : ∀ p ∈ U, βy p.2 = 0)
    (hwx : ∀ p ∈ U, ∀ t > t₀, wx (p.1, p.2, t) = 0)
    (hwy : ∀ p ∈ U, ∀ t > t₀, wy (p.1, p.2, t) = 0) :
    ∀ p ∈ U, ∀ t > t₀,
      deriv (fun s ↦ deriv (fun r ↦ u (p.1, p.2, r)) s) t =
        (c (p.1, p.2)) ^ 2 *
          (deriv (fun x' ↦ deriv (fun x'' ↦ u (x'', p.2, t)) x') p.1 +
            deriv (fun y' ↦ deriv (fun y'' ↦ u (p.1, y'', t)) y') p.2) +
          f (p.1, p.2, t) := by
  intro p hp t ht
  have hpΩ : p ∈ Ω := hU_sub hp
  have hev_t :
      (fun s ↦ deriv (fun r ↦ u (p.1, p.2, r)) s) =ᶠ[nhds t] (fun s ↦ v (p.1, p.2, s)) := by
    refine Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ ?_
    exact (hsol p hpΩ s hs).2.2.2.2.2.2.2.2.2.2.1
  have hdt : deriv (fun s ↦ deriv (fun r ↦ u (p.1, p.2, r)) s) t =
      deriv (fun s ↦ v (p.1, p.2, s)) t := hev_t.deriv_eq
  have hUx : IsOpen {x' : ℝ | (x', p.2) ∈ U} :=
    hU_open.preimage (continuous_id.prodMk continuous_const)
  have hUy : IsOpen {y' : ℝ | (p.1, y') ∈ U} :=
    hU_open.preimage (continuous_const.prodMk continuous_id)
  have hdwx : deriv (fun x' ↦ wx (x', p.2, t)) p.1 = 0 :=
    deriv_eq_zero_of_eventually_zero hUx hp fun x' hx' ↦ hwx (x', p.2) hx' t ht
  have hdwy : deriv (fun y' ↦ wy (p.1, y', t)) p.2 = 0 :=
    deriv_eq_zero_of_eventually_zero hUy hp fun y' hy' ↦ hwy (p.1, y') hy' t ht
  have hv := (hsol p hpΩ t ht).2.2.2.2.2.2.2.2.2.2.2.1
  rw [hdt, hv, hβx p hp, hβy p hp, hdwx, hdwy]
  ring

/-- In the physical domain where `βx = 0`, `βy = 0`, `wx = 0`, and `wy = 0`, any solution of
`IsAcousticWave2D1SDPML` reduces to the undamped 2D first-order acoustic system. -/
theorem isAcousticWave2D1SDPML_interior_system {Ω U : Set (ℝ × ℝ)} {t₀ : ℝ}
    {c : ℝ × ℝ → ℝ} {βx βy : ℝ → ℝ} {f u vx vy wx wy : ℝ × ℝ × ℝ → ℝ}
    (hsol : IsAcousticWave2D1SDPML Ω t₀ c βx βy f u vx vy wx wy) (hU_sub : U ⊆ Ω)
    (hβx : ∀ p ∈ U, βx p.1 = 0) (hβy : ∀ p ∈ U, βy p.2 = 0)
    (hwx : ∀ p ∈ U, ∀ t > t₀, wx (p.1, p.2, t) = 0)
    (hwy : ∀ p ∈ U, ∀ t > t₀, wy (p.1, p.2, t) = 0) :
    ∀ p ∈ U, ∀ t > t₀,
      deriv (fun s ↦ u (p.1, p.2, s)) t =
        (c (p.1, p.2)) ^ 2 *
          (deriv (fun x' ↦ vx (x', p.2, t)) p.1 + deriv (fun y' ↦ vy (p.1, y', t)) p.2) +
          ∫ s in t₀..t, f (p.1, p.2, s) ∧
      deriv (fun s ↦ vx (p.1, p.2, s)) t = deriv (fun x' ↦ u (x', p.2, t)) p.1 ∧
      deriv (fun s ↦ vy (p.1, p.2, s)) t = deriv (fun y' ↦ u (p.1, y', t)) p.2 := by
  intro p hp t ht
  have h := hsol p (hU_sub hp) t ht
  refine ⟨?_, ?_, ?_⟩
  · simpa [hwx p hp t ht, hwy p hp t ht] using h.2.2.2.2.2.2.2.2.2.2.1
  · simpa [hβx p hp] using h.2.2.2.2.2.2.2.2.2.2.2.1
  · simpa [hβy p hp] using h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- In the physical interior where `βx = 0`, `βy = 0`, and all four PML stress memories vanish,
any solution of `IsElasticWave2DPML` reduces to the undamped 2D Navier elastodynamic system. -/
theorem isElasticWave2DPML_interior_elastodynamics {Ω U : Set (ℝ × ℝ)} {t₀ : ℝ}
    {ρ μ lam : ℝ × ℝ → ℝ} {βx βy : ℝ → ℝ}
    {fx fy ux uy vx vy Txx Txy Tyy wxx wxy wyx wyy : ℝ × ℝ × ℝ → ℝ}
    (hsol : IsElasticWave2DPML Ω t₀ ρ μ lam βx βy fx fy ux uy vx vy Txx Txy Tyy wxx wxy wyx wyy)
    (hU_open : IsOpen U) (hU_sub : U ⊆ Ω)
    (hβx : ∀ p ∈ U, βx p.1 = 0) (hβy : ∀ p ∈ U, βy p.2 = 0)
    (hwxx : ∀ p ∈ U, ∀ t > t₀, wxx (p.1, p.2, t) = 0)
    (hwxy : ∀ p ∈ U, ∀ t > t₀, wxy (p.1, p.2, t) = 0)
    (hwyx : ∀ p ∈ U, ∀ t > t₀, wyx (p.1, p.2, t) = 0)
    (hwyy : ∀ p ∈ U, ∀ t > t₀, wyy (p.1, p.2, t) = 0) :
    ∀ p ∈ U, ∀ t > t₀,
      deriv (fun s ↦ deriv (fun r ↦ ux (p.1, p.2, r)) s) t =
        (ρ (p.1, p.2))⁻¹ *
          (deriv (fun x' ↦ Txx (x', p.2, t)) p.1 + deriv (fun y' ↦ Txy (p.1, y', t)) p.2) +
          fx (p.1, p.2, t) ∧
      deriv (fun s ↦ deriv (fun r ↦ uy (p.1, p.2, r)) s) t =
        (ρ (p.1, p.2))⁻¹ *
          (deriv (fun x' ↦ Txy (x', p.2, t)) p.1 + deriv (fun y' ↦ Tyy (p.1, y', t)) p.2) +
          fy (p.1, p.2, t) ∧
      deriv (fun s ↦ Txx (p.1, p.2, s)) t =
        (2 * μ (p.1, p.2) + lam (p.1, p.2)) * deriv (fun x' ↦ vx (x', p.2, t)) p.1 +
          lam (p.1, p.2) * deriv (fun y' ↦ vy (p.1, y', t)) p.2 ∧
      deriv (fun s ↦ Txy (p.1, p.2, s)) t =
        μ (p.1, p.2) *
          (deriv (fun y' ↦ vx (p.1, y', t)) p.2 + deriv (fun x' ↦ vy (x', p.2, t)) p.1) ∧
      deriv (fun s ↦ Tyy (p.1, p.2, s)) t =
        lam (p.1, p.2) * deriv (fun x' ↦ vx (x', p.2, t)) p.1 +
          (2 * μ (p.1, p.2) + lam (p.1, p.2)) * deriv (fun y' ↦ vy (p.1, y', t)) p.2 := by
  intro p hp t ht
  have hpΩ : p ∈ Ω := hU_sub hp
  have h := hsol p hpΩ t ht
  have hev_ux :
      (fun s ↦ deriv (fun r ↦ ux (p.1, p.2, r)) s) =ᶠ[nhds t] (fun s ↦ vx (p.1, p.2, s)) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦
      (hsol p hpΩ s hs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hev_uy :
      (fun s ↦ deriv (fun r ↦ uy (p.1, p.2, r)) s) =ᶠ[nhds t] (fun s ↦ vy (p.1, p.2, s)) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦
      (hsol p hpΩ s hs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hUx : IsOpen {x' : ℝ | (x', p.2) ∈ U} :=
    hU_open.preimage (continuous_id.prodMk continuous_const)
  have hUy : IsOpen {y' : ℝ | (p.1, y') ∈ U} :=
    hU_open.preimage (continuous_const.prodMk continuous_id)
  have hev_Txx :
      (fun x' ↦ Txx (x', p.2, t) + wxx (x', p.2, t)) =ᶠ[nhds p.1] (fun x' ↦ Txx (x', p.2, t)) :=
    Filter.eventually_of_mem (hUx.mem_nhds hp) fun x' hx' ↦ by
      simp [hwxx (x', p.2) hx' t ht]
  have hev_Txy_y :
      (fun y' ↦ Txy (p.1, y', t) + wxy (p.1, y', t)) =ᶠ[nhds p.2] (fun y' ↦ Txy (p.1, y', t)) :=
    Filter.eventually_of_mem (hUy.mem_nhds hp) fun y' hy' ↦ by
      simp [hwxy (p.1, y') hy' t ht]
  have hev_Txy_x :
      (fun x' ↦ Txy (x', p.2, t) + wyx (x', p.2, t)) =ᶠ[nhds p.1] (fun x' ↦ Txy (x', p.2, t)) :=
    Filter.eventually_of_mem (hUx.mem_nhds hp) fun x' hx' ↦ by
      simp [hwyx (x', p.2) hx' t ht]
  have hev_Tyy :
      (fun y' ↦ Tyy (p.1, y', t) + wyy (p.1, y', t)) =ᶠ[nhds p.2] (fun y' ↦ Tyy (p.1, y', t)) :=
    Filter.eventually_of_mem (hUy.mem_nhds hp) fun y' hy' ↦ by
      simp [hwyy (p.1, y') hy' t ht]
  have hrest := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1⟩
  · rw [hev_ux.deriv_eq, hrest.1, hev_Txx.deriv_eq, hev_Txy_y.deriv_eq, hβx p hp, hβy p hp]
    ring
  · rw [hev_uy.deriv_eq, hrest.2.1, hev_Txy_x.deriv_eq, hev_Tyy.deriv_eq, hβx p hp, hβy p hp]
    ring

end InteriorReduction

end Papers.arxiv_2211_00084
