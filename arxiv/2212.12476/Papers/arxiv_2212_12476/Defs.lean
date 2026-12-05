module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Landysh N. Bakirova, Marina A. Shurygina,
   Vadim V. Shurygin,, "Symmetries of the Black-Scholes-Merton equation for European options",
   arXiv:2212.12476, https://arxiv.org/abs/2212.12476. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.JetBundle.PdeSymmetry
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Black-Scholes-Merton PDE and Lie Point Symmetry Generators

Core definitions for L.N. Bakirova, M.A. Shurygina, and V.V. Shurygin, jr.,
*Symmetries of the Black-Scholes-Merton equation for European options* (`arXiv:2212.12476v1`):

- Independent coordinates `(z 0, z 1, z 2) = (x, y, t)` on `Fin 3 → ℝ`, domains
  `bsmGeneralDomain`, `bsmReciprocalDomain`, and `bsmPositiveTimeDomain`;
- The stochastic-volatility Black-Scholes-Merton PDE `bsmPde` and its reciprocal-volatility
  specialization `bsmReciprocalPde`, together with their exact algebraic equivalence
  `bsmPde_eq_bsmReciprocalPde`;
- All ten Lie point symmetry vector fields `bsmX1`, `bsmX2`, `bsmX3`, `bsmXb`, `bsmConstX4`,
  `bsmConstX5`, `bsmConstX6`, `bsmRecipNonzeroX4`, `bsmRecipNonzeroX5`, `bsmRecipZeroX4`,
  `bsmRecipZeroX5` as elements of `Manifold.ScalarPdeVectorField 3`, with smoothness proofs.

## Main declarations

- `bsmGeneralDomain`, `bsmReciprocalDomain`, `bsmPositiveTimeDomain`.
- `bsmPde`, `bsmReciprocalPde`, `bsmReciprocalSlope`, `bsmPde_eq_bsmReciprocalPde`.
- `bsmX1`, `bsmX2`, `bsmX3`, `bsmXb`, `bsmConstX4`, `bsmConstX5`, `bsmConstX6`,
  `bsmRecipNonzeroX4`, `bsmRecipNonzeroX5`, `bsmRecipZeroX4`, `bsmRecipZeroX5`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`):
- Equation  (`main.tex:83-87`);
- Parameter `g` and reduced PDE forms (`main.tex:99-105`, `140-145`, `157-162`);
- Symmetry generators `X₁, X₂, X₃, X_b, X₄, X₅, X₆` in the Main Theorem (`main.tex:114-176`).

## Formalization Notes

None in this module.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2212_12476

open Manifold

/-! ### 1. Domains and Black-Scholes-Merton PDE operators -/

/-- Domain `{(x, y, t, u) | 0 < x ∧ f y ≠ 0}` for the general stochastic-volatility
Black-Scholes-Merton PDE. -/
@[expose] def bsmGeneralDomain (f : ℝ → ℝ) : Set ((Fin 3 → ℝ) × ℝ) :=
  {p | 0 < p.1 0 ∧ f (p.1 1) ≠ 0}

lemma bsmGeneralDomain_def (f : ℝ → ℝ) :
    bsmGeneralDomain f = {p | 0 < p.1 0 ∧ f (p.1 1) ≠ 0} := rfl

@[simp] lemma mem_bsmGeneralDomain_iff {f : ℝ → ℝ} {p : (Fin 3 → ℝ) × ℝ} :
    p ∈ bsmGeneralDomain f ↔ 0 < p.1 0 ∧ f (p.1 1) ≠ 0 := Iff.rfl

/-- Domain `{(x, y, t, u) | 0 < x ∧ y ≠ m}` for the reciprocal volatility profile
`f(y) = k / (y - m)`. -/
@[expose] def bsmReciprocalDomain (m : ℝ) : Set ((Fin 3 → ℝ) × ℝ) :=
  {p | 0 < p.1 0 ∧ p.1 1 ≠ m}

lemma bsmReciprocalDomain_def (m : ℝ) :
    bsmReciprocalDomain m = {p | 0 < p.1 0 ∧ p.1 1 ≠ m} := rfl

@[simp] lemma mem_bsmReciprocalDomain_iff {m : ℝ} {p : (Fin 3 → ℝ) × ℝ} :
    p ∈ bsmReciprocalDomain m ↔ 0 < p.1 0 ∧ p.1 1 ≠ m := Iff.rfl

/-- Domain `{(x, y, t, u) | 0 < x ∧ y ≠ m ∧ 0 < t}` for positive-time invariant solutions. -/
@[expose] def bsmPositiveTimeDomain (m : ℝ) : Set ((Fin 3 → ℝ) × ℝ) :=
  {p | 0 < p.1 0 ∧ p.1 1 ≠ m ∧ 0 < p.1 2}

lemma bsmPositiveTimeDomain_def (m : ℝ) :
    bsmPositiveTimeDomain m = {p | 0 < p.1 0 ∧ p.1 1 ≠ m ∧ 0 < p.1 2} := rfl

@[simp] lemma mem_bsmPositiveTimeDomain_iff {m : ℝ} {p : (Fin 3 → ℝ) × ℝ} :
    p ∈ bsmPositiveTimeDomain m ↔ 0 < p.1 0 ∧ p.1 1 ≠ m ∧ 0 < p.1 2 := Iff.rfl

/-- Combined drift-slope parameter `g = 2 (α + ρ β (μ - r) / k)` when `f(y) = k / (y - m)`. -/
@[expose] noncomputable def bsmReciprocalSlope (r ρ mu alpha beta k : ℝ) : ℝ :=
  2 * (alpha + ρ * beta * (mu - r) / k)

lemma bsmReciprocalSlope_def (r ρ mu alpha beta k : ℝ) :
    bsmReciprocalSlope r ρ mu alpha beta k = 2 * (alpha + ρ * beta * (mu - r) / k) := rfl

/-- Left-hand side of the stochastic-volatility Black-Scholes-Merton PDE on `ScalarJet3 3`,
with `z 0 = x`, `z 1 = y`, and `z 2 = t`:
`(1/2) f(y)² x² u_{xx} + ρ β x f(y) u_{xy} + (1/2) β² u_{yy} + r x u_x`
`+ (α(m - y) - β ρ (μ - r) / f(y)) u_y - r u + u_t = 0`. -/
@[expose] noncomputable def bsmPde (r ρ m mu alpha beta : ℝ) (f : ℝ → ℝ) (q : ScalarJet3 3) : ℝ :=
  let x := q.1 0
  let y := q.1 1
  let u := q.2.1
  let u₁ := q.2.2.1
  let u₂ := q.2.2.2.1
  (1 / 2 : ℝ) * (f y) ^ 2 * x ^ 2 * u₂ 0 0 +
    ρ * beta * x * f y * u₂ 0 1 +
    (1 / 2 : ℝ) * beta ^ 2 * u₂ 1 1 +
    r * x * u₁ 0 +
    (alpha * (m - y) - beta * ρ * (mu - r) / f y) * u₁ 1 -
    r * u +
    u₁ 2

lemma bsmPde_def (r ρ m mu alpha beta : ℝ) (f : ℝ → ℝ) (q : ScalarJet3 3) :
    bsmPde r ρ m mu alpha beta f q =
      (1 / 2 : ℝ) * (f (q.1 1)) ^ 2 * (q.1 0) ^ 2 * q.2.2.2.1 0 0 +
        ρ * beta * q.1 0 * f (q.1 1) * q.2.2.2.1 0 1 +
        (1 / 2 : ℝ) * beta ^ 2 * q.2.2.2.1 1 1 +
        r * q.1 0 * q.2.2.1 0 +
        (alpha * (m - q.1 1) - beta * ρ * (mu - r) / f (q.1 1)) * q.2.2.1 1 -
        r * q.2.1 +
        q.2.2.1 2 := rfl

/-- Specialized Black-Scholes-Merton PDE for `f(y) = k / (y - m)` parameterized by `g`:
`(1/2) (k / (y - m))² x² u_{xx} + ρ β x (k / (y - m)) u_{xy} + (1/2) β² u_{yy}`
`+ r x u_x + (1/2) g (m - y) u_y - r u + u_t = 0`. -/
@[expose] noncomputable def bsmReciprocalPde (r ρ m beta k g : ℝ) (q : ScalarJet3 3) : ℝ :=
  let x := q.1 0
  let y := q.1 1
  let fy := k / (y - m)
  let u := q.2.1
  let u₁ := q.2.2.1
  let u₂ := q.2.2.2.1
  (1 / 2 : ℝ) * fy ^ 2 * x ^ 2 * u₂ 0 0 +
    ρ * beta * x * fy * u₂ 0 1 +
    (1 / 2 : ℝ) * beta ^ 2 * u₂ 1 1 +
    r * x * u₁ 0 +
    (1 / 2 : ℝ) * g * (m - y) * u₁ 1 -
    r * u +
    u₁ 2

lemma bsmReciprocalPde_def (r ρ m beta k g : ℝ) (q : ScalarJet3 3) :
    bsmReciprocalPde r ρ m beta k g q =
      (1 / 2 : ℝ) * (k / (q.1 1 - m)) ^ 2 * (q.1 0) ^ 2 * q.2.2.2.1 0 0 +
        ρ * beta * q.1 0 * (k / (q.1 1 - m)) * q.2.2.2.1 0 1 +
        (1 / 2 : ℝ) * beta ^ 2 * q.2.2.2.1 1 1 +
        r * q.1 0 * q.2.2.1 0 +
        (1 / 2 : ℝ) * g * (m - q.1 1) * q.2.2.1 1 -
        r * q.2.1 +
        q.2.2.1 2 := rfl

/-- For `f(y) = k / (y - m)` with `y ≠ m` and `k ≠ 0`, `bsmPde` coincides with
`bsmReciprocalPde` for `g = 2 (α + ρ β (μ - r) / k)`. -/
theorem bsmPde_eq_bsmReciprocalPde (r ρ m mu alpha beta k : ℝ) (hk : k ≠ 0)
    (q : ScalarJet3 3) (hy : q.1 1 ≠ m) :
    bsmPde r ρ m mu alpha beta (fun y ↦ k / (y - m)) q =
      bsmReciprocalPde r ρ m beta k (bsmReciprocalSlope r ρ mu alpha beta k) q := by
  have hym : q.1 1 - m ≠ 0 := sub_ne_zero.mpr hy
  simp only [bsmPde_def, bsmReciprocalPde_def, bsmReciprocalSlope_def]
  congr 1; congr 1; congr 1
  field_simp [hk, hym]
  ring

/-! ### 2. Lie symmetry vector fields -/

/-- Time translation generator `X₁ = ∂_t`. -/
@[expose] def bsmX1 : ScalarPdeVectorField 3 :=
  ⟨fun _ _ ↦ ![0, 0, 1], fun _ _ ↦ 0⟩

lemma bsmX1_def : bsmX1 = ⟨fun _ _ ↦ ![0, 0, 1], fun _ _ ↦ 0⟩ := rfl
@[simp] lemma bsmX1_xi (z : Fin 3 → ℝ) (u : ℝ) : bsmX1.xi z u = ![0, 0, 1] := rfl
@[simp] lemma bsmX1_eta (z : Fin 3 → ℝ) (u : ℝ) : bsmX1.eta z u = 0 := rfl

/-- Spatial scaling generator `X₂ = x ∂_x`. -/
@[expose] def bsmX2 : ScalarPdeVectorField 3 :=
  ⟨fun z _ ↦ ![z 0, 0, 0], fun _ _ ↦ 0⟩

lemma bsmX2_def : bsmX2 = ⟨fun z _ ↦ ![z 0, 0, 0], fun _ _ ↦ 0⟩ := rfl
@[simp] lemma bsmX2_xi (z : Fin 3 → ℝ) (u : ℝ) : bsmX2.xi z u = ![z 0, 0, 0] := rfl
@[simp] lemma bsmX2_eta (z : Fin 3 → ℝ) (u : ℝ) : bsmX2.eta z u = 0 := rfl

/-- Option-value scaling generator `X₃ = u ∂_u`. -/
@[expose] def bsmX3 : ScalarPdeVectorField 3 :=
  ⟨fun _ _ ↦ 0, fun _ u ↦ u⟩

lemma bsmX3_def : bsmX3 = ⟨fun _ _ ↦ 0, fun _ u ↦ u⟩ := rfl
@[simp] lemma bsmX3_xi (z : Fin 3 → ℝ) (u : ℝ) : bsmX3.xi z u = 0 := rfl
@[simp] lemma bsmX3_eta (z : Fin 3 → ℝ) (u : ℝ) : bsmX3.eta z u = u := rfl

/-- Superposition generator `X_b = b(x, y, t) ∂_u` for a solution `b` of the linear BSM PDE. -/
@[expose] def bsmXb (b : (Fin 3 → ℝ) → ℝ) : ScalarPdeVectorField 3 :=
  ⟨fun _ _ ↦ 0, fun z _ ↦ b z⟩

lemma bsmXb_def (b : (Fin 3 → ℝ) → ℝ) : bsmXb b = ⟨fun _ _ ↦ 0, fun z _ ↦ b z⟩ := rfl
@[simp] lemma bsmXb_xi (b : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    (bsmXb b).xi z u = 0 := rfl
@[simp] lemma bsmXb_eta (b : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    (bsmXb b).eta z u = b z := rfl

/-- Additional symmetry `X₄ = e^{-α t} ∂_y` for constant volatility `f(y) = f₀`. -/
@[expose] noncomputable def bsmConstX4 (alpha : ℝ) : ScalarPdeVectorField 3 :=
  ⟨fun z _ ↦ ![0, Real.exp (-alpha * z 2), 0], fun _ _ ↦ 0⟩

lemma bsmConstX4_def (alpha : ℝ) :
    bsmConstX4 alpha = ⟨fun z _ ↦ ![0, Real.exp (-alpha * z 2), 0], fun _ _ ↦ 0⟩ := rfl
@[simp] lemma bsmConstX4_xi (alpha : ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    (bsmConstX4 alpha).xi z u = ![0, Real.exp (-alpha * z 2), 0] := rfl
@[simp] lemma bsmConstX4_eta (alpha : ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    (bsmConstX4 alpha).eta z u = 0 := rfl

/-- Additional symmetry `X₅` for constant volatility `f(y) = f₀`:
`f₀²(ρ² + α t) x ∂_x + f₀ ρ β ∂_y + (1/2) α (t (f₀² - 2r) + 2 ln x) u ∂_u`. -/
@[expose] noncomputable def bsmConstX5 (r ρ alpha beta f₀ : ℝ) : ScalarPdeVectorField 3 :=
  ⟨fun z _ ↦ ![f₀ ^ 2 * (ρ ^ 2 + alpha * z 2) * z 0, f₀ * ρ * beta, 0],
   fun z u ↦ (1 / 2 : ℝ) * alpha * (z 2 * (f₀ ^ 2 - 2 * r) + 2 * Real.log (z 0)) * u⟩

lemma bsmConstX5_def (r ρ alpha beta f₀ : ℝ) :
    bsmConstX5 r ρ alpha beta f₀ =
      ⟨fun z _ ↦ ![f₀ ^ 2 * (ρ ^ 2 + alpha * z 2) * z 0, f₀ * ρ * beta, 0],
       fun z u ↦ (1 / 2 : ℝ) * alpha * (z 2 * (f₀ ^ 2 - 2 * r) + 2 * Real.log (z 0)) * u⟩ := rfl
@[simp] lemma bsmConstX5_xi (r ρ alpha beta f₀ : ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    (bsmConstX5 r ρ alpha beta f₀).xi z u =
      ![f₀ ^ 2 * (ρ ^ 2 + alpha * z 2) * z 0, f₀ * ρ * beta, 0] := rfl
@[simp] lemma bsmConstX5_eta (r ρ alpha beta f₀ : ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    (bsmConstX5 r ρ alpha beta f₀).eta z u =
      (1 / 2 : ℝ) * alpha * (z 2 * (f₀ ^ 2 - 2 * r) + 2 * Real.log (z 0)) * u := rfl

/-- Additional symmetry `X₆` for constant volatility `f(y) = f₀`:
`2 β f₀² ρ e^{α t} x ∂_x + β² f₀ e^{α t} ∂_y - 2 e^{α t}(α f₀(m - y) + β ρ (r - μ)) u ∂_u`. -/
@[expose] noncomputable def bsmConstX6 (r ρ m mu alpha beta f₀ : ℝ) : ScalarPdeVectorField 3 :=
  ⟨fun z _ ↦ ![2 * beta * f₀ ^ 2 * ρ * Real.exp (alpha * z 2) * z 0,
              beta ^ 2 * f₀ * Real.exp (alpha * z 2), 0],
   fun z u ↦ -2 * Real.exp (alpha * z 2) *
     (alpha * f₀ * (m - z 1) + beta * ρ * (r - mu)) * u⟩

lemma bsmConstX6_def (r ρ m mu alpha beta f₀ : ℝ) :
    bsmConstX6 r ρ m mu alpha beta f₀ =
      ⟨fun z _ ↦ ![2 * beta * f₀ ^ 2 * ρ * Real.exp (alpha * z 2) * z 0,
                  beta ^ 2 * f₀ * Real.exp (alpha * z 2), 0],
       fun z u ↦ -2 * Real.exp (alpha * z 2) *
         (alpha * f₀ * (m - z 1) + beta * ρ * (r - mu)) * u⟩ := rfl
@[simp] lemma bsmConstX6_xi (r ρ m mu alpha beta f₀ : ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    (bsmConstX6 r ρ m mu alpha beta f₀).xi z u =
      ![2 * beta * f₀ ^ 2 * ρ * Real.exp (alpha * z 2) * z 0,
        beta ^ 2 * f₀ * Real.exp (alpha * z 2), 0] := rfl
@[simp] lemma bsmConstX6_eta (r ρ m mu alpha beta f₀ : ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    (bsmConstX6 r ρ m mu alpha beta f₀).eta z u =
      -2 * Real.exp (alpha * z 2) *
        (alpha * f₀ * (m - z 1) + beta * ρ * (r - mu)) * u := rfl

/-- Additional symmetry `X₄` for `f(y) = k / (y - m)` and `g ≠ 0`:
`e^{-g t} (r x ∂_x - (1/2) g (y - m) ∂_y + ∂_t + u r ∂_u)`. -/
@[expose] noncomputable def bsmRecipNonzeroX4 (r m g : ℝ) : ScalarPdeVectorField 3 :=
  ⟨fun z _ ↦ ![Real.exp (-g * z 2) * r * z 0,
              -(1 / 2 : ℝ) * g * Real.exp (-g * z 2) * (z 1 - m),
              Real.exp (-g * z 2)],
   fun z u ↦ Real.exp (-g * z 2) * u * r⟩

lemma bsmRecipNonzeroX4_def (r m g : ℝ) :
    bsmRecipNonzeroX4 r m g =
      ⟨fun z _ ↦ ![Real.exp (-g * z 2) * r * z 0,
                  -(1 / 2 : ℝ) * g * Real.exp (-g * z 2) * (z 1 - m),
                  Real.exp (-g * z 2)],
       fun z u ↦ Real.exp (-g * z 2) * u * r⟩ := rfl
@[simp] lemma bsmRecipNonzeroX4_xi (r m g : ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    (bsmRecipNonzeroX4 r m g).xi z u =
      ![Real.exp (-g * z 2) * r * z 0,
        -(1 / 2 : ℝ) * g * Real.exp (-g * z 2) * (z 1 - m),
        Real.exp (-g * z 2)] := rfl
@[simp] lemma bsmRecipNonzeroX4_eta (r m g : ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    (bsmRecipNonzeroX4 r m g).eta z u = Real.exp (-g * z 2) * u * r := rfl

/-- Additional symmetry `X₅` for `f(y) = k / (y - m)` and `g ≠ 0`:
`e^{g t} ((x / β)(ρ g k + β r) ∂_x + (1/2) g (y - m) ∂_y + ∂_t`
`+ (u / (2 β²))(g² (y - m)² + β² (2r - g)) ∂_u)`. -/
@[expose] noncomputable def bsmRecipNonzeroX5 (r ρ m beta k g : ℝ) : ScalarPdeVectorField 3 :=
  ⟨fun z _ ↦ ![Real.exp (g * z 2) * (z 0 / beta) * (ρ * g * k + beta * r),
              (1 / 2 : ℝ) * g * Real.exp (g * z 2) * (z 1 - m),
              Real.exp (g * z 2)],
   fun z u ↦ Real.exp (g * z 2) * (u / (2 * beta ^ 2)) *
     (g ^ 2 * (z 1 - m) ^ 2 + beta ^ 2 * (2 * r - g))⟩

lemma bsmRecipNonzeroX5_def (r ρ m beta k g : ℝ) :
    bsmRecipNonzeroX5 r ρ m beta k g =
      ⟨fun z _ ↦ ![Real.exp (g * z 2) * (z 0 / beta) * (ρ * g * k + beta * r),
                  (1 / 2 : ℝ) * g * Real.exp (g * z 2) * (z 1 - m),
                  Real.exp (g * z 2)],
       fun z u ↦ Real.exp (g * z 2) * (u / (2 * beta ^ 2)) *
         (g ^ 2 * (z 1 - m) ^ 2 + beta ^ 2 * (2 * r - g))⟩ := rfl
@[simp] lemma bsmRecipNonzeroX5_xi (r ρ m beta k g : ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    (bsmRecipNonzeroX5 r ρ m beta k g).xi z u =
      ![Real.exp (g * z 2) * (z 0 / beta) * (ρ * g * k + beta * r),
        (1 / 2 : ℝ) * g * Real.exp (g * z 2) * (z 1 - m),
        Real.exp (g * z 2)] := rfl
@[simp] lemma bsmRecipNonzeroX5_eta (r ρ m beta k g : ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    (bsmRecipNonzeroX5 r ρ m beta k g).eta z u =
      Real.exp (g * z 2) * (u / (2 * beta ^ 2)) *
        (g ^ 2 * (z 1 - m) ^ 2 + beta ^ 2 * (2 * r - g)) := rfl

/-- Additional symmetry `X₄` for `f(y) = k / (y - m)` and `g = 0`:
`(1 / (2 β)) (ρ k + 2 β r t) x ∂_x + ((y - m) / 2) ∂_y + t ∂_t + r t u ∂_u`. -/
@[expose] noncomputable def bsmRecipZeroX4 (r ρ m beta k : ℝ) : ScalarPdeVectorField 3 :=
  ⟨fun z _ ↦ ![(1 / (2 * beta)) * (ρ * k + 2 * beta * r * z 2) * z 0,
              (z 1 - m) / 2,
              z 2],
   fun z u ↦ r * z 2 * u⟩

lemma bsmRecipZeroX4_def (r ρ m beta k : ℝ) :
    bsmRecipZeroX4 r ρ m beta k =
      ⟨fun z _ ↦ ![(1 / (2 * beta)) * (ρ * k + 2 * beta * r * z 2) * z 0,
                  (z 1 - m) / 2,
                  z 2],
       fun z u ↦ r * z 2 * u⟩ := rfl
@[simp] lemma bsmRecipZeroX4_xi (r ρ m beta k : ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    (bsmRecipZeroX4 r ρ m beta k).xi z u =
      ![(1 / (2 * beta)) * (ρ * k + 2 * beta * r * z 2) * z 0,
        (z 1 - m) / 2,
        z 2] := rfl
@[simp] lemma bsmRecipZeroX4_eta (r ρ m beta k : ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    (bsmRecipZeroX4 r ρ m beta k).eta z u = r * z 2 * u := rfl

/-- Additional symmetry `X₅` for `f(y) = k / (y - m)` and `g = 0`:
`(x t / β)(ρ k + β r t) ∂_x + t (y - m) ∂_y + t² ∂_t`
`+ (u / (2 β²))((y - m)² + β² (2 r t² - t)) ∂_u`. -/
@[expose] noncomputable def bsmRecipZeroX5 (r ρ m beta k : ℝ) : ScalarPdeVectorField 3 :=
  ⟨fun z _ ↦ ![(z 0 * z 2 / beta) * (ρ * k + beta * r * z 2),
              z 2 * (z 1 - m),
              (z 2) ^ 2],
   fun z u ↦ (u / (2 * beta ^ 2)) *
     ((z 1 - m) ^ 2 + beta ^ 2 * (2 * r * (z 2) ^ 2 - z 2))⟩

lemma bsmRecipZeroX5_def (r ρ m beta k : ℝ) :
    bsmRecipZeroX5 r ρ m beta k =
      ⟨fun z _ ↦ ![(z 0 * z 2 / beta) * (ρ * k + beta * r * z 2),
                  z 2 * (z 1 - m),
                  (z 2) ^ 2],
       fun z u ↦ (u / (2 * beta ^ 2)) *
         ((z 1 - m) ^ 2 + beta ^ 2 * (2 * r * (z 2) ^ 2 - z 2))⟩ := rfl
@[simp] lemma bsmRecipZeroX5_xi (r ρ m beta k : ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    (bsmRecipZeroX5 r ρ m beta k).xi z u =
      ![(z 0 * z 2 / beta) * (ρ * k + beta * r * z 2),
        z 2 * (z 1 - m),
        (z 2) ^ 2] := rfl
@[simp] lemma bsmRecipZeroX5_eta (r ρ m beta k : ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    (bsmRecipZeroX5 r ρ m beta k).eta z u =
      (u / (2 * beta ^ 2)) *
        ((z 1 - m) ^ 2 + beta ^ 2 * (2 * r * (z 2) ^ 2 - z 2)) := rfl

/-! ### 3. Smoothness of the symmetry generators -/

private lemma contDiff_baseCoord (i : Fin 3) :
    ContDiff ℝ ∞ (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp contDiff_fst

private lemma contDiff_fin3_of_coords {f₀ f₁ f₂ : ((Fin 3 → ℝ) × ℝ) → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun q : (Fin 3 → ℝ) × ℝ ↦ (![f₀ q, f₁ q, f₂ q] : Fin 3 → ℝ)) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- `bsmX1` is smooth (`C^∞`). -/
theorem isSmooth_bsmX1 : bsmX1.IsSmooth := by
  rw [ScalarPdeVectorField.isSmooth_iff]
  exact ⟨contDiff_const, contDiff_const⟩

/-- `bsmX2` is smooth (`C^∞`). -/
theorem isSmooth_bsmX2 : bsmX2.IsSmooth := by
  rw [ScalarPdeVectorField.isSmooth_iff]
  exact ⟨contDiff_fin3_of_coords (contDiff_baseCoord 0) contDiff_const contDiff_const,
    contDiff_const⟩

/-- `bsmX3` is smooth (`C^∞`). -/
theorem isSmooth_bsmX3 : bsmX3.IsSmooth := by
  rw [ScalarPdeVectorField.isSmooth_iff]
  exact ⟨contDiff_const, contDiff_snd⟩

/-- `bsmXb b` is smooth whenever `b` is smooth. -/
theorem isSmooth_bsmXb {b : (Fin 3 → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b) :
    (bsmXb b).IsSmooth := by
  rw [ScalarPdeVectorField.isSmooth_iff]
  exact ⟨contDiff_const, hb.comp contDiff_fst⟩

/-- `bsmConstX4 alpha` is smooth (`C^∞`). -/
theorem isSmooth_bsmConstX4 (alpha : ℝ) : (bsmConstX4 alpha).IsSmooth := by
  rw [ScalarPdeVectorField.isSmooth_iff]
  exact ⟨contDiff_fin3_of_coords contDiff_const
    ((contDiff_const.mul (contDiff_baseCoord 2)).exp) contDiff_const, contDiff_const⟩

/-- `bsmConstX6 r ρ m mu alpha beta f₀` is smooth (`C^∞`). -/
theorem isSmooth_bsmConstX6 (r ρ m mu alpha beta f₀ : ℝ) :
    (bsmConstX6 r ρ m mu alpha beta f₀).IsSmooth := by
  rw [ScalarPdeVectorField.isSmooth_iff]
  have hexp : ContDiff ℝ ∞ (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (alpha * q.1 2)) :=
    (contDiff_const.mul (contDiff_baseCoord 2)).exp
  refine ⟨contDiff_fin3_of_coords
    ((contDiff_const.mul hexp).mul (contDiff_baseCoord 0))
    (contDiff_const.mul hexp) contDiff_const, ?_⟩
  exact ((contDiff_const.mul hexp).mul
    ((contDiff_const.mul (contDiff_const.sub (contDiff_baseCoord 1))).add contDiff_const)).mul
      contDiff_snd

/-- `bsmRecipNonzeroX4 r m g` is smooth (`C^∞`). -/
theorem isSmooth_bsmRecipNonzeroX4 (r m g : ℝ) :
    (bsmRecipNonzeroX4 r m g).IsSmooth := by
  rw [ScalarPdeVectorField.isSmooth_iff]
  have hexp : ContDiff ℝ ∞ (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2)) :=
    (contDiff_const.mul (contDiff_baseCoord 2)).exp
  refine ⟨contDiff_fin3_of_coords
    ((hexp.mul contDiff_const).mul (contDiff_baseCoord 0))
    ((contDiff_const.mul hexp).mul ((contDiff_baseCoord 1).sub contDiff_const))
    hexp, ?_⟩
  exact (hexp.mul contDiff_snd).mul contDiff_const

/-- `bsmRecipNonzeroX5 r ρ m beta k g` is smooth (`C^∞`). -/
theorem isSmooth_bsmRecipNonzeroX5 (r ρ m beta k g : ℝ) :
    (bsmRecipNonzeroX5 r ρ m beta k g).IsSmooth := by
  rw [ScalarPdeVectorField.isSmooth_iff]
  have hexp : ContDiff ℝ ∞ (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (g * q.1 2)) :=
    (contDiff_const.mul (contDiff_baseCoord 2)).exp
  refine ⟨contDiff_fin3_of_coords
    ((hexp.mul ((contDiff_baseCoord 0).div_const beta)).mul contDiff_const)
    ((contDiff_const.mul hexp).mul ((contDiff_baseCoord 1).sub contDiff_const))
    hexp, ?_⟩
  exact (hexp.mul (contDiff_snd.div_const (2 * beta ^ 2))).mul
    ((contDiff_const.mul (((contDiff_baseCoord 1).sub contDiff_const).pow 2)).add contDiff_const)

/-- `bsmRecipZeroX4 r ρ m beta k` is smooth (`C^∞`). -/
theorem isSmooth_bsmRecipZeroX4 (r ρ m beta k : ℝ) :
    (bsmRecipZeroX4 r ρ m beta k).IsSmooth := by
  rw [ScalarPdeVectorField.isSmooth_iff]
  exact ⟨contDiff_fin3_of_coords
    ((contDiff_const.mul (contDiff_const.add (contDiff_const.mul (contDiff_baseCoord 2)))).mul
      (contDiff_baseCoord 0))
    (((contDiff_baseCoord 1).sub contDiff_const).div_const 2)
    (contDiff_baseCoord 2),
   (contDiff_const.mul (contDiff_baseCoord 2)).mul contDiff_snd⟩

/-- `bsmRecipZeroX5 r ρ m beta k` is smooth (`C^∞`). -/
theorem isSmooth_bsmRecipZeroX5 (r ρ m beta k : ℝ) :
    (bsmRecipZeroX5 r ρ m beta k).IsSmooth := by
  rw [ScalarPdeVectorField.isSmooth_iff]
  exact ⟨contDiff_fin3_of_coords
    ((((contDiff_baseCoord 0).mul (contDiff_baseCoord 2)).div_const beta).mul
      (contDiff_const.add (contDiff_const.mul (contDiff_baseCoord 2))))
    ((contDiff_baseCoord 2).mul ((contDiff_baseCoord 1).sub contDiff_const))
    ((contDiff_baseCoord 2).pow 2),
   (contDiff_snd.div_const (2 * beta ^ 2)).mul
     ((((contDiff_baseCoord 1).sub contDiff_const).pow 2).add
       (contDiff_const.mul ((contDiff_const.mul ((contDiff_baseCoord 2).pow 2)).sub
         (contDiff_baseCoord 2))))⟩

end Papers.arxiv_2212_12476
