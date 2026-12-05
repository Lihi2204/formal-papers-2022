module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Discrete and Continuous
   Welch Bounds for Banach Spaces with Applications", Journal of Classical Analysis, Vol. 22,
   No. 2 (2023), 81-111, arXiv:2201.00980 (https://arxiv.org/abs/2201.00980),
   DOI: https://doi.org/10.7153/jca-2023-22-07. Original paper copyright (c) 2022 the author(s),
   licensed under CC-BY-4.0 (http://creativecommons.org/licenses/by/4.0/), provided without
   warranties (https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2201_00980.DiscreteApplications

/-!
# Shared Definitions for the Theorem 3.8 Banach Grassmannian Counterexample

Shared trigonometric gauge function `ceG`, supporting-functional and unit-vector curves `cePsi`
and `ceU`, Gram pairing `ceA`, frame-operator determinant `ceDetS`, Weierstrass half-circle
parameterization `ceHalfPhi`, and dyadic witness/box parameters for refuting Theorem 3.8 of
`arXiv:2201.00980` at `(d, n) = (2, 3)` over `ℝ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_00980

/-- Five-harmonic `π`-periodic radial gauge function defining the smooth strictly convex 2D real
Banach space norm `‖(r cos φ, r sin φ)‖ = r * ceG φ`. -/
def ceG (φ : ℝ) : ℝ :=
  1 + (55 / 500 : ℝ) * Real.cos (2 * φ)
    + (1 / 500 : ℝ) * Real.cos (4 * φ) + (11 / 500 : ℝ) * Real.sin (4 * φ)
    - (4 / 500 : ℝ) * Real.cos (6 * φ) - (4 / 500 : ℝ) * Real.sin (6 * φ)
    - (2 / 500 : ℝ) * Real.cos (8 * φ) - (1 / 500 : ℝ) * Real.sin (8 * φ)
    - (1 / 500 : ℝ) * Real.cos (10 * φ) + (1 / 500 : ℝ) * Real.sin (10 * φ)

/-- First derivative of `ceG`. -/
def ceG' (φ : ℝ) : ℝ :=
  -(110 / 500 : ℝ) * Real.sin (2 * φ)
    - (4 / 500 : ℝ) * Real.sin (4 * φ) + (44 / 500 : ℝ) * Real.cos (4 * φ)
    + (24 / 500 : ℝ) * Real.sin (6 * φ) - (24 / 500 : ℝ) * Real.cos (6 * φ)
    + (16 / 500 : ℝ) * Real.sin (8 * φ) - (8 / 500 : ℝ) * Real.cos (8 * φ)
    + (10 / 500 : ℝ) * Real.sin (10 * φ) + (10 / 500 : ℝ) * Real.cos (10 * φ)

/-- Second derivative of `ceG`. -/
def ceG'' (φ : ℝ) : ℝ :=
  -(220 / 500 : ℝ) * Real.cos (2 * φ)
    - (16 / 500 : ℝ) * Real.cos (4 * φ) - (176 / 500 : ℝ) * Real.sin (4 * φ)
    + (144 / 500 : ℝ) * Real.cos (6 * φ) + (144 / 500 : ℝ) * Real.sin (6 * φ)
    + (128 / 500 : ℝ) * Real.cos (8 * φ) + (64 / 500 : ℝ) * Real.sin (8 * φ)
    + (100 / 500 : ℝ) * Real.cos (10 * φ) - (100 / 500 : ℝ) * Real.sin (10 * φ)

/-- Unit-sphere curve `u(φ) = (cos φ, sin φ) / ceG φ` in `ℝ × ℝ`. -/
def ceU (φ : ℝ) : ℝ × ℝ :=
  (Real.cos φ / ceG φ, Real.sin φ / ceG φ)

/-- Unique supporting dual functional curve
`ψ(φ) = ceG φ • (cos φ, sin φ) + ceG' φ • (-sin φ, cos φ)` in `ℝ × ℝ`. -/
def cePsi (φ : ℝ) : ℝ × ℝ :=
  (ceG φ * Real.cos φ - ceG' φ * Real.sin φ,
   ceG φ * Real.sin φ + ceG' φ * Real.cos φ)

/-- Normalized off-diagonal Gram pairing `A(φ, θ) = ψ(φ) · u(θ)`. -/
def ceA (φ θ : ℝ) : ℝ :=
  (cePsi φ).1 * (ceU θ).1 + (cePsi φ).2 * (ceU θ).2

/-- Frame-operator determinant `det S(φ₀, φ₁, φ₂) = 3 - (A₀₁ A₁₀ + A₀₂ A₂₀ + A₁₂ A₂₁)`. -/
def ceDetS (φ : Fin 3 → ℝ) : ℝ :=
  3 - (ceA (φ 0) (φ 1) * ceA (φ 1) (φ 0) +
       ceA (φ 0) (φ 2) * ceA (φ 2) (φ 0) +
       ceA (φ 1) (φ 2) * ceA (φ 2) (φ 1))

/-- Monotone Weierstrass angle map on `[0, 1]`:
`false` (Half 0) maps `[0, 1]` onto `[0, π / 2]` via `2 * arctan u`;
`true` (Half 1) maps `[0, 1]` onto `[π / 2, π]` via `π - 2 * arctan (1 - u)`. -/
def ceHalfPhi (h : Bool) (u : ℝ) : ℝ :=
  if h then Real.pi - 2 * Real.arctan (1 - u) else 2 * Real.arctan u

/-- Dyadic center of the local descent box in halves `(false, true, true)`. -/
def ceUCenter : Fin 3 → ℝ :=
  ![(619 : ℝ) / 1024, (389 : ℝ) / 1024, (3989 : ℝ) / 4096]

/-- Inner closed dyadic box excluded by the branch-and-bound certificate and handled by local
constant-vector descent (`radius = 3 / 4096`). -/
def ceInUBnb (h : Fin 3 → Bool) (u : Fin 3 → ℝ) : Prop :=
  h = ![false, true, true] ∧ ∀ i : Fin 3, |u i - ceUCenter i| ≤ (3 : ℝ) / 4096

/-- Slightly larger open box on which the constant-vector descent inequalities hold
(`radius = 4 / 4096`). -/
def ceInULoc (h : Fin 3 → Bool) (u : Fin 3 → ℝ) : Prop :=
  h = ![false, true, true] ∧ ∀ i : Fin 3, |u i - ceUCenter i| < (4 : ℝ) / 4096

/-- Explicit dyadic witness in halves `(false, true, true)` certifying both `W(X, 3).Nonempty`
and `M(u_wit) < ceMCap`. -/
def ceUWit : Fin 3 → ℝ :=
  ![(9905 : ℝ) / 16384, (12449 : ℝ) / 32768, (31913 : ℝ) / 32768]

/-- Certified rational correlation threshold `m_cap = 53534 / 100000` separating the witness
(`M(u_wit) < m_cap`) from the entire complement of `ceInUBnb` (`M > m_cap`). -/
def ceMCap : ℝ := (53534 : ℝ) / 100000

theorem ceG_def (φ : ℝ) :
    ceG φ = 1 + (55 / 500 : ℝ) * Real.cos (2 * φ)
      + (1 / 500 : ℝ) * Real.cos (4 * φ) + (11 / 500 : ℝ) * Real.sin (4 * φ)
      - (4 / 500 : ℝ) * Real.cos (6 * φ) - (4 / 500 : ℝ) * Real.sin (6 * φ)
      - (2 / 500 : ℝ) * Real.cos (8 * φ) - (1 / 500 : ℝ) * Real.sin (8 * φ)
      - (1 / 500 : ℝ) * Real.cos (10 * φ) + (1 / 500 : ℝ) * Real.sin (10 * φ) := by rfl

theorem ceG'_def (φ : ℝ) :
    ceG' φ = -(110 / 500 : ℝ) * Real.sin (2 * φ)
      - (4 / 500 : ℝ) * Real.sin (4 * φ) + (44 / 500 : ℝ) * Real.cos (4 * φ)
      + (24 / 500 : ℝ) * Real.sin (6 * φ) - (24 / 500 : ℝ) * Real.cos (6 * φ)
      + (16 / 500 : ℝ) * Real.sin (8 * φ) - (8 / 500 : ℝ) * Real.cos (8 * φ)
      + (10 / 500 : ℝ) * Real.sin (10 * φ) + (10 / 500 : ℝ) * Real.cos (10 * φ) := by rfl

theorem ceG''_def (φ : ℝ) :
    ceG'' φ = -(220 / 500 : ℝ) * Real.cos (2 * φ)
      - (16 / 500 : ℝ) * Real.cos (4 * φ) - (176 / 500 : ℝ) * Real.sin (4 * φ)
      + (144 / 500 : ℝ) * Real.cos (6 * φ) + (144 / 500 : ℝ) * Real.sin (6 * φ)
      + (128 / 500 : ℝ) * Real.cos (8 * φ) + (64 / 500 : ℝ) * Real.sin (8 * φ)
      + (100 / 500 : ℝ) * Real.cos (10 * φ) - (100 / 500 : ℝ) * Real.sin (10 * φ) := by rfl

@[simp] theorem ceU_fst (φ : ℝ) : (ceU φ).1 = Real.cos φ / ceG φ := by rfl
@[simp] theorem ceU_snd (φ : ℝ) : (ceU φ).2 = Real.sin φ / ceG φ := by rfl
@[simp] theorem cePsi_fst (φ : ℝ) :
    (cePsi φ).1 = ceG φ * Real.cos φ - ceG' φ * Real.sin φ := by rfl
@[simp] theorem cePsi_snd (φ : ℝ) :
    (cePsi φ).2 = ceG φ * Real.sin φ + ceG' φ * Real.cos φ := by rfl

theorem ceA_def (φ θ : ℝ) :
    ceA φ θ = (cePsi φ).1 * (ceU θ).1 + (cePsi φ).2 * (ceU θ).2 := by rfl

theorem ceDetS_def (φ : Fin 3 → ℝ) :
    ceDetS φ = 3 - (ceA (φ 0) (φ 1) * ceA (φ 1) (φ 0) +
      ceA (φ 0) (φ 2) * ceA (φ 2) (φ 0) + ceA (φ 1) (φ 2) * ceA (φ 2) (φ 1)) := by rfl

@[simp] theorem ceHalfPhi_false (u : ℝ) : ceHalfPhi false u = 2 * Real.arctan u := by rfl
@[simp] theorem ceHalfPhi_true (u : ℝ) :
    ceHalfPhi true u = Real.pi - 2 * Real.arctan (1 - u) := by rfl

theorem ceUCenter_def :
    ceUCenter = ![(619 : ℝ) / 1024, (389 : ℝ) / 1024, (3989 : ℝ) / 4096] := by rfl

theorem ceInUBnb_iff {h : Fin 3 → Bool} {u : Fin 3 → ℝ} :
    ceInUBnb h u ↔ h = ![false, true, true] ∧ ∀ i : Fin 3, |u i - ceUCenter i| ≤ (3 : ℝ) / 4096 :=
  by rfl

theorem ceInULoc_iff {h : Fin 3 → Bool} {u : Fin 3 → ℝ} :
    ceInULoc h u ↔ h = ![false, true, true] ∧ ∀ i : Fin 3, |u i - ceUCenter i| < (4 : ℝ) / 4096 :=
  by rfl

theorem ceUWit_def :
    ceUWit = ![(9905 : ℝ) / 16384, (12449 : ℝ) / 32768, (31913 : ℝ) / 32768] := by rfl

@[simp] theorem ceMCap_eq : ceMCap = (53534 : ℝ) / 100000 := by rfl

end Papers.arxiv_2201_00980
