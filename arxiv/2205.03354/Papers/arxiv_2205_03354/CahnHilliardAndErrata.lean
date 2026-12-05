module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Mishra, David Salac, Matthew G.
   Knepley, "On the order of accuracy for finite difference approximations of partial
   differential equations using stencil composition", arXiv:2205.03354,
   https://arxiv.org/abs/2205.03354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2205_03354.WorkedStencils

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cahn–Hilliard Phase-Field Model, Spectral/Sparsity Analysis, and Source Discrepancies

This module formalizes the Cahn–Hilliard free-energy model and discrete periodic dissipation,
the spectral radius, condition number, and `5 : 13` sparsity properties of the 2D periodic
Laplacian and bi-Laplacian operators (Tables 2 and 3), the Section 5 boundary-mixing caveat,
and the counterexamples documented in `README.md#formalization-notes` for Mishra, Salac, and Knepley
(`arXiv:2205.03354`, Sections 4–5).

## Main declarations

* **Cahn–Hilliard free energy & dissipation (`sec:domain`, eqs. (741)–(766))**:
  `Papers.«arxiv-2205.03354».cahnHilliardChemEnergy`,
  `Papers.«arxiv-2205.03354».cahnHilliardChemPotential`,
  `Papers.«arxiv-2205.03354».cahnHilliardChemEnergy_nonneg`,
  `Papers.«arxiv-2205.03354».cahnHilliardChemEnergy_eq_zero_iff`,
  `Papers.«arxiv-2205.03354».cahnHilliardChemEnergy_symm`,
  `Papers.«arxiv-2205.03354».hasDerivAt_cahnHilliardChemEnergy`,
  `Papers.«arxiv-2205.03354».cahnHilliardChemPotential_roots`,
  `Papers.«arxiv-2205.03354».discreteCahnHilliardFreeEnergy`,
  `Papers.«arxiv-2205.03354».discreteCahnHilliardFreeEnergy_eq_grad`,
  `Papers.«arxiv-2205.03354».discreteCahnHilliard_mass_conserved`,
  `Papers.«arxiv-2205.03354».discreteCahnHilliard_energy_dissipation`,
  `Papers.«arxiv-2205.03354».cahnHilliardInit2D`,
  `Papers.«arxiv-2205.03354».cahnHilliardInit3D`.
* **Bi-Laplacian spectrum & condition number (`tab:bilap_prop`, Table 2)**:
  `Papers.«arxiv-2205.03354».discreteBiLaplacian2D`,
  `Papers.«arxiv-2205.03354».discreteBiLaplacian2DEig`,
  `Papers.«arxiv-2205.03354».cahnHilliardStepMatrix`,
  `Papers.«arxiv-2205.03354».posSemidef_discreteBiLaplacian2D`,
  `Papers.«arxiv-2205.03354».posDef_cahnHilliardStepMatrix`,
  `Papers.«arxiv-2205.03354».discreteBiLaplacian2DEig_bounds`,
  `Papers.«arxiv-2205.03354».discreteBiLaplacian2DEig_even_max`,
  `Papers.«arxiv-2205.03354».table2_even_resolutions`,
  `Papers.«arxiv-2205.03354».table2_h8_odd_resolution`.
* **Laplacian & bi-Laplacian sparsity (`tab:sparsity`, Table 3)**:
  `Papers.«arxiv-2205.03354».laplacian2D_row_nnz`,
  `Papers.«arxiv-2205.03354».table3_sparsity_metrics`.
* **Section 5 boundary-mixing caveat & verified errata (`README.md#formalization-notes`)**:
  `Papers.«arxiv-2205.03354».lemmaAccuracy_cancellation_counterexample`,
  `Papers.«arxiv-2205.03354».comp1DVarying`,
  `Papers.«arxiv-2205.03354».comp1DVarying_const`,
  `Papers.«arxiv-2205.03354».boundary_mixing_inconsistent_forward1`,
  `Papers.«arxiv-2205.03354».boundary_mixing_section5_literal`,
  `Papers.«arxiv-2205.03354».boundary_mixing_order_degradation`.

## Source correspondence

`main.tex` (`arXiv:2205.03354`):
* Section 4.1 (`\label{sec:domain}`, eqs. (741)–(766)): `cahnHilliardChemEnergy`,
  `cahnHilliardChemPotential`, `discreteCahnHilliardFreeEnergy`,
  `discreteCahnHilliard_mass_conserved`, `discreteCahnHilliard_energy_dissipation`,
  `cahnHilliardInit2D`, `cahnHilliardInit3D`.
* Section 4.5 (`\label{tab:bilap_prop}`, Table 2, lines 887–918): `discreteBiLaplacian2D`,
  `discreteBiLaplacian2DEig`, `cahnHilliardStepMatrix`, `table2_even_resolutions`,
  `table2_h8_odd_resolution`.
* Section 4.6 (`\label{tab:sparsity}`, Table 3, lines 919–987): `laplacian2D_row_nnz`,
  `table3_sparsity_metrics`.
* Section 5 (`\label{sec:conc}`, line 993): `comp1DVarying`,
  `boundary_mixing_inconsistent_forward1`, `boundary_mixing_section5_literal`,
  `boundary_mixing_order_degradation`.

## Formalization notes

* Lemma 2.4 & Proposition 2.5 (lines 397–443):
  `lemmaAccuracy_cancellation_counterexample` proves that `comp1D backwardDiff1 forwardDiff1`
  equals `centeredDiff2_2` of exact accuracy order `2 > 1 = min(1, 1)` when leading error
  terms cancel (`1/2 + (-1/2) = 0`).
* Section 5 (line 993): `boundary_mixing_section5_literal` records the exact
  Taylor coefficients `{3/2, -1/2, 5/8, ...}` for the boundary-mixed stencil written in prose.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2205_03354

/-! ### 1. Cahn–Hilliard Double-Well Free Energy & Discrete Dissipation (`sec:domain`) -/

/-- Double-well chemical free energy density `f_{chem}(c) = ρ (c - c_α)² (c - c_β)²`
(Section 4.1, eq. (745)). -/
def cahnHilliardChemEnergy (ρ c_α c_β c : ℝ) : ℝ :=
  ρ * (c - c_α) ^ 2 * (c - c_β) ^ 2

/-- Chemical potential derivative `∂f_{chem}/∂c = 2 ρ (c - c_α) (c - c_β) (2c - c_α - c_β)`
(Section 4.1, eq. (751)). -/
def cahnHilliardChemPotential (ρ c_α c_β c : ℝ) : ℝ :=
  2 * ρ * (c - c_α) * (c - c_β) * (2 * c - c_α - c_β)

/-- Nonnegativity of `cahnHilliardChemEnergy` when `ρ ≥ 0`. -/
theorem cahnHilliardChemEnergy_nonneg {ρ c_α c_β c : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ cahnHilliardChemEnergy ρ c_α c_β c := by
  unfold cahnHilliardChemEnergy
  positivity

/-- Vanishing of `cahnHilliardChemEnergy` at the two wells `c = c_α` and `c = c_β` when `ρ > 0`. -/
theorem cahnHilliardChemEnergy_eq_zero_iff {ρ c_α c_β c : ℝ} (hρ : 0 < ρ) :
    cahnHilliardChemEnergy ρ c_α c_β c = 0 ↔ c = c_α ∨ c = c_β := by
  unfold cahnHilliardChemEnergy
  constructor
  · intro h0
    have hmul : (c - c_α) ^ 2 * (c - c_β) ^ 2 = 0 := by
      have : ρ * ((c - c_α) ^ 2 * (c - c_β) ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hρ.ne'
    rcases mul_eq_zero.mp hmul with h1 | h2
    · left; exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
    · right; exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · rintro (rfl | rfl) <;> ring

/-- Reflection symmetry of the double-well energy `f_{chem}(c_α + c_β - c) = f_{chem}(c)`. -/
theorem cahnHilliardChemEnergy_symm (ρ c_α c_β c : ℝ) :
    cahnHilliardChemEnergy ρ c_α c_β (c_α + c_β - c) = cahnHilliardChemEnergy ρ c_α c_β c := by
  unfold cahnHilliardChemEnergy
  ring

/-- Derivative of `cahnHilliardChemEnergy` equals `cahnHilliardChemPotential`. -/
theorem hasDerivAt_cahnHilliardChemEnergy (ρ c_α c_β c : ℝ) :
    HasDerivAt (cahnHilliardChemEnergy ρ c_α c_β) (cahnHilliardChemPotential ρ c_α c_β c) c := by
  have h1 : HasDerivAt (fun x ↦ ρ * (x - c_α) ^ 2) (2 * ρ * (c - c_α)) c := by
    have h := (((hasDerivAt_id c).sub_const c_α).pow 2).const_mul ρ
    refine h.congr_deriv ?_
    simp [id]
    ring
  have h2 : HasDerivAt (fun x ↦ (x - c_β) ^ 2) (2 * (c - c_β)) c := by
    have h := ((hasDerivAt_id c).sub_const c_β).pow 2
    refine h.congr_deriv ?_
    simp [id]
  have hmul := h1.mul h2
  refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ rfl)).congr_deriv ?_
  unfold cahnHilliardChemPotential
  ring

/-- The three stationary points of `f_{chem}` are `c_α`, `c_β`, and the spinodal midpoint
`(c_α + c_β) / 2`. -/
theorem cahnHilliardChemPotential_roots (ρ c_α c_β : ℝ) :
    cahnHilliardChemPotential ρ c_α c_β c_α = 0 ∧
      cahnHilliardChemPotential ρ c_α c_β c_β = 0 ∧
      cahnHilliardChemPotential ρ c_α c_β ((c_α + c_β) / 2) = 0 := by
  unfold cahnHilliardChemPotential
  refine ⟨by ring, by ring, by ring⟩

/-- Discrete periodic Cahn–Hilliard total free energy on `ZMod N × ZMod N` with lattice spacing `h`
(Section 4.1, eq. (741)). -/
noncomputable def discreteCahnHilliardFreeEnergy (N : ℕ) [NeZero N] (ρ c_α c_β κ h : ℝ)
    (c : ZMod N × ZMod N → ℝ) : ℝ :=
  h ^ 2 * ∑ p : ZMod N × ZMod N, cahnHilliardChemEnergy ρ c_α c_β (c p) +
    (κ / 2) * dotProduct c (Matrix.periodicLaplacian2D N *ᵥ c)

/-- Gradient-norm form of `discreteCahnHilliardFreeEnergy` via the discrete Dirichlet energy
identity `Matrix.dotProduct_periodicLaplacian2D_mulVec`. -/
theorem discreteCahnHilliardFreeEnergy_eq_grad (N : ℕ) [NeZero N] (ρ c_α c_β κ h : ℝ)
    (c : ZMod N × ZMod N → ℝ) :
    discreteCahnHilliardFreeEnergy N ρ c_α c_β κ h c =
      ∑ p : ZMod N × ZMod N,
        (h ^ 2 * cahnHilliardChemEnergy ρ c_α c_β (c p) +
          (κ / 2) * ((Matrix.periodicDiffX N *ᵥ c) p ^ 2 +
            (Matrix.periodicDiffY N *ᵥ c) p ^ 2)) := by
  unfold discreteCahnHilliardFreeEnergy
  rw [Matrix.dotProduct_periodicLaplacian2D_mulVec, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]

/-- Discrete chemical potential `μ_p = f'_{chem}(c_p) + (κ / h²) (L_{2D} c)_p` on the periodic
lattice `ZMod N × ZMod N`. -/
noncomputable def discreteCahnHilliardChemPot (N : ℕ) [NeZero N] (ρ c_α c_β κ h : ℝ)
    (c : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) : ℝ :=
  cahnHilliardChemPotential ρ c_α c_β (c p) +
    (κ / h ^ 2) * (Matrix.periodicLaplacian2D N *ᵥ c) p

/-- Conservation of total solute mass `∑_p c_p(t)` along the semi-discrete periodic Cahn–Hilliard
flow `∂_t c = -(M / h²) L_{2D} μ(c)`. -/
theorem discreteCahnHilliard_mass_conserved {N : ℕ} [NeZero N] {ρ c_α c_β κ M h t : ℝ}
    {c : ℝ → ZMod N × ZMod N → ℝ}
    (hc : ∀ s p, HasDerivAt (fun τ ↦ c τ p)
      (-(M / h ^ 2) * (Matrix.periodicLaplacian2D N *ᵥ
        discreteCahnHilliardChemPot N ρ c_α c_β κ h (c s)) p) s) :
    HasDerivAt (fun τ ↦ ∑ p : ZMod N × ZMod N, c τ p) 0 t := by
  have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) ↦ hc t p
  have hzero : (∑ p : ZMod N × ZMod N,
      -(M / h ^ 2) * (Matrix.periodicLaplacian2D N *ᵥ
        discreteCahnHilliardChemPot N ρ c_α c_β κ h (c t)) p) = 0 := by
    rw [← Finset.mul_sum, Matrix.sum_periodicLaplacian2D_mulVec, mul_zero]
  exact hsum.congr_deriv hzero

/-- Lyapunov free-energy dissipation law `d/dt F_h(c(t)) = -M ‖∇_h μ(c(t))‖₂² ≤ 0` along the
semi-discrete periodic Cahn–Hilliard evolution (Section 4.2, Fig. 5). -/
theorem discreteCahnHilliard_energy_dissipation {N : ℕ} [NeZero N] {ρ c_α c_β κ M h t : ℝ}
    (hh : h ≠ 0) {c : ℝ → ZMod N × ZMod N → ℝ}
    (hc : ∀ s p, HasDerivAt (fun τ ↦ c τ p)
      (-(M / h ^ 2) * (Matrix.periodicLaplacian2D N *ᵥ
        discreteCahnHilliardChemPot N ρ c_α c_β κ h (c s)) p) s) :
    HasDerivAt (fun τ ↦ discreteCahnHilliardFreeEnergy N ρ c_α c_β κ h (c τ))
      (-M * ∑ p : ZMod N × ZMod N,
        ((Matrix.periodicDiffX N *ᵥ
            discreteCahnHilliardChemPot N ρ c_α c_β κ h (c t)) p ^ 2 +
          (Matrix.periodicDiffY N *ᵥ
            discreteCahnHilliardChemPot N ρ c_α c_β κ h (c t)) p ^ 2)) t := by
  set μ := discreteCahnHilliardChemPot N ρ c_α c_β κ h (c t)
  set cdot : ZMod N × ZMod N → ℝ := fun p ↦ -(M / h ^ 2) * (Matrix.periodicLaplacian2D N *ᵥ μ) p
  have hchem_pt : ∀ p : ZMod N × ZMod N,
      HasDerivAt (fun τ ↦ cahnHilliardChemEnergy ρ c_α c_β (c τ p))
        (cahnHilliardChemPotential ρ c_α c_β (c t p) * cdot p) t := fun p ↦
    HasDerivAt.comp (h₂ := cahnHilliardChemEnergy ρ c_α c_β) (h := fun τ ↦ c τ p) t
      (hasDerivAt_cahnHilliardChemEnergy ρ c_α c_β (c t p)) (hc t p)
  have hchem : HasDerivAt (fun τ ↦ ∑ p : ZMod N × ZMod N, cahnHilliardChemEnergy ρ c_α c_β (c τ p))
      (∑ p : ZMod N × ZMod N, cahnHilliardChemPotential ρ c_α c_β (c t p) * cdot p) t :=
    HasDerivAt.fun_sum fun p _ ↦ hchem_pt p
  have hquad_term : ∀ p : ZMod N × ZMod N,
      HasDerivAt (fun τ ↦ c τ p * (Matrix.periodicLaplacian2D N *ᵥ c τ) p)
        (cdot p * (Matrix.periodicLaplacian2D N *ᵥ c t) p +
          c t p * (Matrix.periodicLaplacian2D N *ᵥ cdot) p) t := fun p ↦ by
    have hL : HasDerivAt (fun τ ↦ (Matrix.periodicLaplacian2D N *ᵥ c τ) p)
        ((Matrix.periodicLaplacian2D N *ᵥ cdot) p) t := by
      simp only [Matrix.mulVec, dotProduct]
      exact HasDerivAt.fun_sum fun q _ ↦ (hc t q).const_mul (Matrix.periodicLaplacian2D N p q)
    exact (hc t p).mul hL
  have hquad : HasDerivAt (fun τ ↦ dotProduct (c τ) (Matrix.periodicLaplacian2D N *ᵥ c τ))
      (∑ p : ZMod N × ZMod N,
        (cdot p * (Matrix.periodicLaplacian2D N *ᵥ c t) p +
          c t p * (Matrix.periodicLaplacian2D N *ᵥ cdot) p)) t :=
    HasDerivAt.fun_sum fun p _ ↦ hquad_term p
  have htot := (hchem.const_mul (h ^ 2)).add (hquad.const_mul (κ / 2))
  have hsymm : (∑ p : ZMod N × ZMod N, c t p * (Matrix.periodicLaplacian2D N *ᵥ cdot) p) =
      ∑ p : ZMod N × ZMod N, cdot p * (Matrix.periodicLaplacian2D N *ᵥ c t) p := by
    change dotProduct (c t) (Matrix.periodicLaplacian2D N *ᵥ cdot) =
      dotProduct cdot (Matrix.periodicLaplacian2D N *ᵥ c t)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (Matrix.isSymm_periodicLaplacian2D N).eq, dotProduct_comm]
  have hrate :
      h ^ 2 * (∑ p : ZMod N × ZMod N, cahnHilliardChemPotential ρ c_α c_β (c t p) * cdot p) +
        (κ / 2) * (∑ p : ZMod N × ZMod N,
          (cdot p * (Matrix.periodicLaplacian2D N *ᵥ c t) p +
            c t p * (Matrix.periodicLaplacian2D N *ᵥ cdot) p)) =
      -M * ∑ p : ZMod N × ZMod N,
        ((Matrix.periodicDiffX N *ᵥ μ) p ^ 2 + (Matrix.periodicDiffY N *ᵥ μ) p ^ 2) := by
    rw [Finset.sum_add_distrib, hsymm, ← two_mul, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Matrix.dotProduct_periodicLaplacian2D_mulVec]
    have hsum_eq :
        (∑ p : ZMod N × ZMod N,
          (h ^ 2 * (cahnHilliardChemPotential ρ c_α c_β (c t p) * cdot p) +
            κ * (cdot p * (Matrix.periodicLaplacian2D N *ᵥ c t) p))) =
        -M * dotProduct μ (Matrix.periodicLaplacian2D N *ᵥ μ) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [cdot, μ, discreteCahnHilliardChemPot]
      field_simp [hh]
      ring
    exact hsum_eq
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv hrate
  unfold discreteCahnHilliardFreeEnergy
  rfl

/-- Two-dimensional spinodal decomposition initial condition `c(x, y)` on `[0, 200]²`
(Section 4.1, eq. (757)). -/
noncomputable def cahnHilliardInit2D (c₀ eps x y : ℝ) : ℝ :=
  c₀ + eps * (Real.cos (0.105 * x) * Real.cos (0.11 * y) +
    (Real.cos (0.13 * x) * Real.cos (0.087 * y)) ^ 2 +
    Real.cos (0.025 * x - 0.15 * y) * Real.cos (0.07 * x - 0.02 * y))

/-- Three-dimensional spinodal decomposition initial condition `c(x, y, z)` on `[0, 64]³`
(Section 4.1, eq. (762)). -/
noncomputable def cahnHilliardInit3D (c₀ eps x y z : ℝ) : ℝ :=
  c₀ + eps * (Real.cos (0.105 * x) * Real.cos (0.11 * y) * Real.cos (0.11 * z) +
    (Real.cos (0.13 * x) * Real.cos (0.087 * y) * Real.cos (0.1 * z)) ^ 2 +
    Real.cos (0.025 * x - 0.15 * y - 0.1 * z) * Real.cos (0.07 * x - 0.02 * y + 0.01 * z))

/-! ### 2. Bi-Laplacian Spectral Radius and Condition Number (`tab:bilap_prop`, Table 2) -/

/-- Discrete 2D periodic bi-Laplacian matrix `B_h = (1 / h⁴) L_{2D}²` on `ZMod N × ZMod N`
(Section 4.5). -/
noncomputable def discreteBiLaplacian2D (N : ℕ) [NeZero N] (h : ℝ) :
    Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ :=
  (1 / h ^ 4) • (Matrix.periodicLaplacian2D N * Matrix.periodicLaplacian2D N)

/-- `(k₁, k₂)` Fourier eigenvalue `(1 / h⁴) (λ_{k}(L_{2D}))²` of `discreteBiLaplacian2D N h`
(Section 4.5). -/
noncomputable def discreteBiLaplacian2DEig (N : ℕ) (h : ℝ) (k : ZMod N × ZMod N) : ℝ :=
  (1 / h ^ 4) * (Matrix.periodicLaplacian2DEig N k) ^ 2

/-- Implicit time-stepping matrix `I + Δt B_h` for the Cahn–Hilliard linear solve
(Section 4.5, Table 2). -/
noncomputable def cahnHilliardStepMatrix (N : ℕ) [NeZero N] (h dt : ℝ) :
    Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ :=
  1 + dt • discreteBiLaplacian2D N h

/-- `discreteBiLaplacian2D N h` is symmetric. -/
theorem isSymm_discreteBiLaplacian2D (N : ℕ) [NeZero N] (h : ℝ) :
    (discreteBiLaplacian2D N h).IsSymm := by
  rw [discreteBiLaplacian2D, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    (Matrix.isSymm_periodicLaplacian2D N).eq]

/-- `discreteBiLaplacian2D N h` is positive semidefinite. -/
theorem posSemidef_discreteBiLaplacian2D (N : ℕ) [NeZero N] (h : ℝ) :
    (discreteBiLaplacian2D N h).PosSemidef := by
  have hsq : (Matrix.periodicLaplacian2D N * Matrix.periodicLaplacian2D N).PosSemidef := by
    have hsymm := (Matrix.isSymm_periodicLaplacian2D N).eq
    rw [show Matrix.periodicLaplacian2D N * Matrix.periodicLaplacian2D N =
        (Matrix.periodicLaplacian2D N)ᴴ * Matrix.periodicLaplacian2D N by
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, hsymm]]
    exact Matrix.posSemidef_conjTranspose_mul_self (Matrix.periodicLaplacian2D N)
  exact hsq.smul (by positivity)

/-- For every `Δt ≥ 0`, the implicit Cahn–Hilliard time-stepping operator
`cahnHilliardStepMatrix N h dt = I + Δt B_h` is symmetric positive definite (Section 4.5). -/
theorem posDef_cahnHilliardStepMatrix (N : ℕ) [NeZero N] (h : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) :
    (cahnHilliardStepMatrix N h dt).PosDef :=
  Matrix.PosDef.one.add_posSemidef ((posSemidef_discreteBiLaplacian2D N h).smul hdt)

/-- Spectral enclosure `0 ≤ μ_k(B_h) ≤ 64 / h⁴` for every Fourier mode `k : ZMod N × ZMod N`. -/
theorem discreteBiLaplacian2DEig_bounds (N : ℕ) (h : ℝ) (k : ZMod N × ZMod N) :
    0 ≤ discreteBiLaplacian2DEig N h k ∧ discreteBiLaplacian2DEig N h k ≤ 64 / h ^ 4 := by
  unfold discreteBiLaplacian2DEig
  have hlo : 0 ≤ Matrix.periodicLaplacian2DEig N k := Matrix.periodicLaplacian2DEig_nonneg N k
  have hhi : Matrix.periodicLaplacian2DEig N k ≤ 8 := Matrix.periodicLaplacian2DEig_le_eight N k
  have hsq : Matrix.periodicLaplacian2DEig N k ^ 2 ≤ 64 := by nlinarith
  have hh4 : 0 ≤ (1 / h ^ 4 : ℝ) := by positivity
  refine ⟨mul_nonneg hh4 (sq_nonneg _), ?_⟩
  calc (1 / h ^ 4) * Matrix.periodicLaplacian2DEig N k ^ 2
      ≤ (1 / h ^ 4) * 64 := mul_le_mul_of_nonneg_left hsq hh4
    _ = 64 / h ^ 4 := by ring

/-- Exact attainment of the maximum eigenvalue `64 / h⁴` at the Nyquist mode `(N/2, N/2)` when `N`
is even (`[NeZero N]`). -/
theorem discreteBiLaplacian2DEig_even_max {N : ℕ} [NeZero N] (hEven : Even N) (h : ℝ) :
    let kmax : ZMod N × ZMod N := (((N / 2 : ℕ) : ZMod N), ((N / 2 : ℕ) : ZMod N))
    discreteBiLaplacian2DEig N h kmax = 64 / h ^ 4 := by
  dsimp only
  have hlt : N / 2 < N := Nat.div_lt_self (NeZero.pos N) (by omega)
  have hval : (((N / 2 : ℕ) : ZMod N)).val = N / 2 := ZMod.val_cast_of_lt hlt
  obtain ⟨m, hm⟩ := hEven
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have harg : Real.pi * (((N / 2 : ℕ) : ZMod N).val : ℝ) / (N : ℝ) = Real.pi / 2 := by
    rw [hval]
    have hm' : N / 2 = m := by omega
    have hN' : (N : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (show N = 2 * m by omega)
    rw [hm', hN']
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hN'
      exact hN hN'
    field_simp [hm0]
  have heig1 : Matrix.periodicLaplacianEig N ((N / 2 : ℕ) : ZMod N) = 4 := by
    rw [Matrix.periodicLaplacianEig_def, harg, Real.sin_pi_div_two]
    norm_num
  unfold discreteBiLaplacian2DEig
  rw [Matrix.periodicLaplacian2DEig_def, heig1]
  ring

/-- Exact Table 2 (`\label{tab:bilap_prop}`) spectral radius `ρ(B) = 64 / h⁴` and condition number
`cond(I + Δt B) = 1 + Δt ρ(B)` for all four even-grid resolutions on `[0, 200]²`:
`h = 4 (N = 50, Δt = 1)`, `h = 2 (N = 100, Δt = 0.5)`, `h = 1 (N = 200, Δt = 0.25)`, and
`h = 0.5 (N = 400, Δt = 0.125)`. -/
theorem table2_even_resolutions :
    discreteBiLaplacian2DEig 50 4 ((25 : ZMod 50), (25 : ZMod 50)) = 0.25 ∧
      1 + 1 * discreteBiLaplacian2DEig 50 4 ((25 : ZMod 50), (25 : ZMod 50)) = 1.25 ∧
    discreteBiLaplacian2DEig 100 2 ((50 : ZMod 100), (50 : ZMod 100)) = 4 ∧
      1 + 0.5 * discreteBiLaplacian2DEig 100 2 ((50 : ZMod 100), (50 : ZMod 100)) = 3 ∧
    discreteBiLaplacian2DEig 200 1 ((100 : ZMod 200), (100 : ZMod 200)) = 64 ∧
      1 + 0.25 * discreteBiLaplacian2DEig 200 1 ((100 : ZMod 200), (100 : ZMod 200)) = 17 ∧
    discreteBiLaplacian2DEig 400 0.5 ((200 : ZMod 400), (200 : ZMod 400)) = 1024 ∧
      1 + 0.125 * discreteBiLaplacian2DEig 400 0.5 ((200 : ZMod 400), (200 : ZMod 400)) = 129 := by
  have h50 : discreteBiLaplacian2DEig 50 4 ((25 : ZMod 50), (25 : ZMod 50)) = 64 / 4 ^ 4 :=
    discreteBiLaplacian2DEig_even_max (N := 50) ⟨25, rfl⟩ 4
  have h100 : discreteBiLaplacian2DEig 100 2 ((50 : ZMod 100), (50 : ZMod 100)) = 64 / 2 ^ 4 :=
    discreteBiLaplacian2DEig_even_max (N := 100) ⟨50, rfl⟩ 2
  have h200 : discreteBiLaplacian2DEig 200 1 ((100 : ZMod 200), (100 : ZMod 200)) = 64 / 1 ^ 4 :=
    discreteBiLaplacian2DEig_even_max (N := 200) ⟨100, rfl⟩ 1
  have h400 :
      discreteBiLaplacian2DEig 400 0.5 ((200 : ZMod 400), (200 : ZMod 400)) = 64 / 0.5 ^ 4 :=
    discreteBiLaplacian2DEig_even_max (N := 400) ⟨200, rfl⟩ 0.5
  rw [h50, h100, h200, h400]
  norm_num

/-- Table 2 (`\label{tab:bilap_prop}`) odd-grid resolution `h = 8 (N = 25, Δt = 2)`: the peak
eigenvalue at mode `(12, 12)` equals `(64 / 8⁴) sin⁴(12π / 25)` and lies in `(0.0154, 0.0157)`,
with `1 + 2 ρ(B) ∈ (1.0308, 1.0314)` (reported as `0.0155` and `1.031`). -/
theorem table2_h8_odd_resolution :
    let eig := discreteBiLaplacian2DEig 25 8 ((12 : ZMod 25), (12 : ZMod 25))
    eig = (1 / 64 : ℝ) * Real.sin (12 * Real.pi / 25) ^ 4 ∧
      0.0154 < eig ∧ eig < 0.0157 ∧
      1.0308 < 1 + 2 * eig ∧ 1 + 2 * eig < 1.0314 := by
  dsimp only
  have hval : ((12 : ZMod 25)).val = 12 := ZMod.val_cast_of_lt (by decide)
  have heig : discreteBiLaplacian2DEig 25 8 ((12 : ZMod 25), (12 : ZMod 25)) =
      (1 / 64 : ℝ) * Real.sin (12 * Real.pi / 25) ^ 4 := by
    unfold discreteBiLaplacian2DEig
    rw [Matrix.periodicLaplacian2DEig_def, Matrix.periodicLaplacianEig_def, hval]
    have harg : Real.pi * ((12 : ℕ) : ℝ) / ((25 : ℕ) : ℝ) = 12 * Real.pi / 25 := by norm_num; ring
    norm_num at harg ⊢
    rw [harg]
    ring
  have hcos : Real.sin (12 * Real.pi / 25) = Real.cos (Real.pi / 50) := by
    rw [← Real.cos_pi_div_two_sub]
    congr 1
    ring
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hx_nonneg : 0 ≤ Real.pi / 50 := by linarith
  have hx_ub : Real.pi / 50 < 0.063 := by linarith
  have hcos_le : Real.cos (Real.pi / 50) ≤ 1 := Real.cos_le_one _
  have hcos_ge : 1 - (Real.pi / 50) ^ 2 / 2 ≤ Real.cos (Real.pi / 50) :=
    Real.one_sub_sq_div_two_le_cos
  have hcos_lo : (0.998 : ℝ) < Real.cos (Real.pi / 50) := by nlinarith
  have hsq_lo : (0.996 : ℝ) < Real.cos (Real.pi / 50) ^ 2 := by nlinarith
  have hpow_lo : (0.992 : ℝ) < Real.cos (Real.pi / 50) ^ 4 := by nlinarith
  have hpow_hi : Real.cos (Real.pi / 50) ^ 4 ≤ 1 := pow_le_one₀ (by linarith) hcos_le
  refine ⟨heig, ?_, ?_, ?_, ?_⟩
  · rw [heig, hcos]; linarith
  · rw [heig, hcos]; linarith
  · rw [heig, hcos]; linarith
  · rw [heig, hcos]; linarith

/-! ### 3. Sparsity of Laplacian and Bi-Laplacian Matrices (`tab:sparsity`, Table 3) -/

/-- For every `N ≥ 5`, every row `p` of the 2D periodic Laplacian `Matrix.periodicLaplacian2D N`
has exactly `5` nonzero entries (Section 4.6, eq. (942)). -/
theorem laplacian2D_row_nnz (N : ℕ) [NeZero N] (hN : 5 ≤ N) (p : ZMod N × ZMod N) :
    ({q : ZMod N × ZMod N | Matrix.periodicLaplacian2D N p q ≠ 0}).toFinset.card = 5 := by
  have h10 : (1 : ZMod N) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    have h1 : ((1 : ZMod N)).val = 1 := ZMod.val_one'' (by omega)
    rw [h1, ZMod.val_zero] at hv
    omega
  have h20 : (2 : ZMod N) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    have h2 : (((2 : ℕ) : ZMod N)).val = 2 := ZMod.val_cast_of_lt (by omega)
    simp only [Nat.cast_ofNat, ZMod.val_zero] at h2 hv
    omega
  let S : Finset (ZMod N × ZMod N) :=
    {(p.1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1), (p.1 + 1, p.2), (p.1 - 1, p.2)}
  have hne1_p : p.2 + 1 ≠ p.2 := fun h ↦ h10 (by linear_combination h)
  have hne1_m : p.2 - 1 ≠ p.2 := fun h ↦ h10 (by linear_combination -h)
  have hne2_pm : p.2 + 1 ≠ p.2 - 1 := fun h ↦ h20 (by linear_combination h)
  have hne3_p : p.1 + 1 ≠ p.1 := fun h ↦ h10 (by linear_combination h)
  have hne3_m : p.1 - 1 ≠ p.1 := fun h ↦ h10 (by linear_combination -h)
  have hne4_pm : p.1 + 1 ≠ p.1 - 1 := fun h ↦ h20 (by linear_combination h)
  have hset : ({q : ZMod N × ZMod N | Matrix.periodicLaplacian2D N p q ≠ 0}).toFinset = S := by
    ext q
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, S, Finset.mem_insert, Finset.mem_singleton,
      Matrix.periodicLaplacian2D_apply]
    constructor
    · intro hne
      by_cases h1 : p.1 = q.1
      · by_cases h2 : q.2 = p.2
        · left; exact Prod.ext h1.symm h2
        · by_cases h2p : q.2 = p.2 + 1
          · right; left; exact Prod.ext h1.symm h2p
          · by_cases h2m : q.2 = p.2 - 1
            · right; right; left; exact Prod.ext h1.symm h2m
            · by_cases hp2 : p.2 = q.2
              · exact absurd hp2.symm h2
              · simp [h1, h2, h2p, h2m, hp2] at hne
      · by_cases h2 : p.2 = q.2
        · by_cases h1p : q.1 = p.1 + 1
          · right; right; right; left; exact Prod.ext h1p h2.symm
          · by_cases h1m : q.1 = p.1 - 1
            · right; right; right; right; exact Prod.ext h1m h2.symm
            · by_cases hp1 : q.1 = p.1
              · exact absurd hp1.symm h1
              · simp [h1, h2, h1p, h1m, hp1] at hne
        · simp [h1, h2] at hne
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · simp [hne1_p.symm, hne1_m.symm, hne3_p.symm, hne3_m.symm]
      · simp [hne1_p, hne1_p.symm, hne2_pm]
      · simp [hne1_m, hne1_m.symm, hne2_pm.symm]
      · simp [hne3_p, hne3_p.symm, hne4_pm]
      · simp [hne3_m, hne3_m.symm, hne4_pm.symm]
  rw [hset]
  dsimp only [S]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton, Prod.mk.injEq]
    rintro ⟨h, _⟩; exact hne4_pm h
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact hne1_m h
    · exact hne1_m h
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact hne2_pm h
    · exact hne3_p.symm h
    · exact hne3_m.symm h
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact hne1_p.symm h
    · exact hne1_m.symm h
    · exact hne3_p.symm h
    · exact hne3_m.symm h

/-- Table 3 (`\label{tab:sparsity}`) sparsity entries, percentages, `5 : 13` non-zero ratio, and
`75%` density reduction upon halving `h` for all five grid sizes `N ∈ {25, 50, 100, 200, 400}`. -/
theorem table3_sparsity_metrics :
    (25 ^ 2 = 625 ∧ 5 * 25 ^ 2 = 3125 ∧ 13 * 25 ^ 2 = 8125 ∧
      (3125 : ℝ) / 625 ^ 2 * 100 = 0.8 ∧ (8125 : ℝ) / 625 ^ 2 * 100 = 2.08) ∧
    (50 ^ 2 = 2500 ∧ 5 * 50 ^ 2 = 12500 ∧ 13 * 50 ^ 2 = 32500 ∧
      (12500 : ℝ) / 2500 ^ 2 * 100 = 0.2 ∧ (32500 : ℝ) / 2500 ^ 2 * 100 = 0.52) ∧
    (100 ^ 2 = 10000 ∧ 5 * 100 ^ 2 = 50000 ∧ 13 * 100 ^ 2 = 130000 ∧
      (50000 : ℝ) / 10000 ^ 2 * 100 = 0.05 ∧ (130000 : ℝ) / 10000 ^ 2 * 100 = 0.13) ∧
    (200 ^ 2 = 40000 ∧ 5 * 200 ^ 2 = 200000 ∧ 13 * 200 ^ 2 = 520000 ∧
      (200000 : ℝ) / 40000 ^ 2 * 100 = 0.0125 ∧ (520000 : ℝ) / 40000 ^ 2 * 100 = 0.0325) ∧
    (400 ^ 2 = 160000 ∧ 5 * 400 ^ 2 = 800000 ∧ 13 * 400 ^ 2 = 2080000 ∧
      (800000 : ℝ) / 160000 ^ 2 * 100 = 0.003125 ∧
      (2080000 : ℝ) / 160000 ^ 2 * 100 = 0.008125) ∧
    (∀ N : ℕ, N ≠ 0 → ((5 * N ^ 2 : ℝ) / (13 * N ^ 2 : ℝ)) = 5 / 13) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun N hN ↦ ?_⟩
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  field_simp [hN']

/-! ### 4. Section 5 Boundary-Mixing Caveat & Verified Errata Counterexamples -/

private theorem support_forwardDiff1 :
    forwardDiff1.weights.support ⊆ ({1, 0} : Finset ℤ) := by
  intro u hu
  rw [forwardDiff1_weights_def] at hu
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : (1 : ℤ) = u
  · left; exact h1.symm
  · by_cases h0 : (0 : ℤ) = u
    · right; exact h0.symm
    · simp [h1, h0] at hu

private theorem support_backwardDiff1 :
    backwardDiff1.weights.support ⊆ ({0, -1} : Finset ℤ) := by
  intro u hu
  rw [backwardDiff1_weights_def] at hu
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h0 : (0 : ℤ) = u
  · left; exact h0.symm
  · by_cases hm1 : (-1 : ℤ) = u
    · right; exact hm1.symm
    · simp [h0, hm1] at hu

private theorem coeff_rawTaylor1D_eq_sum_loc {S : Stencil1D} {s : Finset ℤ}
    (hs : S.weights.support ⊆ s) (n : ℕ) :
    PowerSeries.coeff n (rawTaylor1D S) =
      ∑ u ∈ s, S.weights u * ((u : ℝ) ^ n / (n.factorial : ℝ)) := by
  rw [coeff_rawTaylor1D]
  refine Finset.sum_subset hs fun u _ hu ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hu, zero_mul]

/-- Counterexample to `\label{Lemma:Accuracy}` and `\label{Prop:CoeffAccuracy}` when leading-order
error coefficients cancel (`README.md#formalization-notes`): `forwardDiff1` (`q_a = 1`, `t_1 = 1/2`)
and
`backwardDiff1` (`q_b = 1`, `t_1 = -1/2`) both have accuracy order `1`, yet their composition
`comp1D backwardDiff1 forwardDiff1` equals `centeredDiff2_2` and has exact accuracy order
`2 > 1 = min(1, 1)`. -/
theorem lemmaAccuracy_cancellation_counterexample :
    IsConsistent1D forwardDiff1 ∧
      IsConsistent1D backwardDiff1 ∧
      HasAccuracyOrder1D (taylorSeries1D forwardDiff1) 1 ∧
      leadingErrorCoeff1D (taylorSeries1D forwardDiff1) 1 = 1 / 2 ∧
      HasAccuracyOrder1D (taylorSeries1D backwardDiff1) 1 ∧
      leadingErrorCoeff1D (taylorSeries1D backwardDiff1) 1 = -1 / 2 ∧
      comp1D backwardDiff1 forwardDiff1 = centeredDiff2_2 ∧
      HasAccuracyOrder1D (taylorSeries1D (comp1D backwardDiff1 forwardDiff1)) 2 := by
  have hconsF : IsConsistent1D forwardDiff1 := by
    rw [isConsistent1D_iff]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · simp only [forwardDiff1_derivOrder] at hk
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      rw [coeff_rawTaylor1D_eq_sum_loc support_forwardDiff1, forwardDiff1_weights_def]
      simp [Finsupp.single_apply]
    · rw [coeff_rawTaylor1D_eq_sum_loc support_forwardDiff1, forwardDiff1_weights_def]
      simp only [forwardDiff1_derivOrder]
      simp [Finsupp.single_apply]
  have hconsB : IsConsistent1D backwardDiff1 := by
    rw [isConsistent1D_iff]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · simp only [backwardDiff1_derivOrder] at hk
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      rw [coeff_rawTaylor1D_eq_sum_loc support_backwardDiff1, backwardDiff1_weights_def]
      simp [Finsupp.single_apply]
    · rw [coeff_rawTaylor1D_eq_sum_loc support_backwardDiff1, backwardDiff1_weights_def]
      simp only [backwardDiff1_derivOrder]
      simp [Finsupp.single_apply]
  have haccF : HasAccuracyOrder1D (taylorSeries1D forwardDiff1) 1 ∧
      leadingErrorCoeff1D (taylorSeries1D forwardDiff1) 1 = 1 / 2 := by
    have h0 : PowerSeries.coeff 0 (taylorSeries1D forwardDiff1) = 1 := by
      rw [coeff_taylorSeries1D]
      exact (isConsistent1D_iff _).mp hconsF |>.2
    have h1 : PowerSeries.coeff 1 (taylorSeries1D forwardDiff1) = 1 / 2 := by
      rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum_loc support_forwardDiff1,
        forwardDiff1_weights_def]
      simp only [forwardDiff1_derivOrder]
      simp [Finsupp.single_apply, Nat.factorial]
    refine ⟨?_, ?_⟩
    · rw [hasAccuracyOrder1D_iff]
      exact ⟨le_rfl, h0, fun k hk1 hk2 ↦ by omega, by rw [h1]; norm_num⟩
    · simp [h1]
  have haccB : HasAccuracyOrder1D (taylorSeries1D backwardDiff1) 1 ∧
      leadingErrorCoeff1D (taylorSeries1D backwardDiff1) 1 = -1 / 2 := by
    have h0 : PowerSeries.coeff 0 (taylorSeries1D backwardDiff1) = 1 := by
      rw [coeff_taylorSeries1D]
      exact (isConsistent1D_iff _).mp hconsB |>.2
    have h1 : PowerSeries.coeff 1 (taylorSeries1D backwardDiff1) = -1 / 2 := by
      rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum_loc support_backwardDiff1,
        backwardDiff1_weights_def]
      simp only [backwardDiff1_derivOrder]
      simp [Finsupp.single_apply, Nat.factorial]
      norm_num
    refine ⟨?_, ?_⟩
    · rw [hasAccuracyOrder1D_iff]
      exact ⟨le_rfl, h0, fun k hk1 hk2 ↦ by omega, by rw [h1]; norm_num⟩
    · simp [h1]
  have hcomp : comp1D backwardDiff1 forwardDiff1 = centeredDiff2_2 := by
    ext u
    · rw [comp1D_weights_def, backwardDiff1_weights_def, forwardDiff1_weights_def,
        centeredDiff2_2_weights_def]
      simp only [AddMonoidAlgebra.ofCoeff_add, AddMonoidAlgebra.ofCoeff_single, add_mul, mul_add,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_single]
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      by_cases h1 : u = 1
      · subst h1; norm_num
      · by_cases h0 : u = 0
        · subst h0; norm_num
        · by_cases hm1 : u = -1
          · subst hm1; norm_num
          · simp [Ne.symm h1, Ne.symm h0, Ne.symm hm1]
    · simp [comp1D_derivOrder]
  refine ⟨hconsF, hconsB, haccF.1, haccF.2, haccB.1, haccB.2, hcomp, ?_⟩
  rw [hcomp]
  exact centeredDiff2_2_accuracy.1

/-- Spatially varying stencil composition (Section 5 caveat, line 993), where outer lattice offset
`u` applies inner stencil `A u` shifted to `u`. -/
noncomputable def comp1DVarying (B : Stencil1D) (A : ℤ → Stencil1D) (pInner : ℕ) : Stencil1D where
  weights := B.weights.sum fun u b ↦ b • (A u).weights.mapDomain (· + u)
  derivOrder := B.derivOrder + pInner

/-- When the inner stencil `A u = A₀` does not vary from location to location, `comp1DVarying`
coincides with `comp1D B A₀` (Section 5, line 993). -/
theorem comp1DVarying_const (B A₀ : Stencil1D) :
    comp1DVarying B (fun _ ↦ A₀) A₀.derivOrder = comp1D B A₀ := by
  ext w
  · simp only [comp1DVarying, comp1D_weights_def]
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hinj : Function.Injective (fun x : ℤ ↦ x + u) := add_left_injective u
    have hmap : (A₀.weights.mapDomain (· + u)) w =
        A₀.weights.sum fun v a ↦ Finsupp.single (u + v) a w := by
      have h' := Finsupp.mapDomain_apply_of_injective (f := (· + u)) hinj A₀.weights (w - u)
      simp only [sub_add_cancel] at h'
      rw [h']
      simp only [Finsupp.sum, Finsupp.single_apply]
      rw [Finset.sum_eq_single (w - u)]
      · simp
      · intro v _ hne
        rw [ite_eq_right_iff]
        intro heq
        exact absurd (by omega : v = w - u) hne
      · intro hnot
        simp [Finsupp.notMem_support_iff.mp hnot]
    dsimp only
    rw [hmap]
    simp only [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Finsupp.single_apply]
    split_ifs <;> ring
  · simp [comp1DVarying]

private theorem eval_comp1DVarying_centeredDiff1_2 (A : ℤ → Stencil1D) (w : ℤ) :
    (comp1DVarying centeredDiff1_2 A 1).weights w =
      (1 / 2 : ℝ) * (A 1).weights (w - 1) + (-1 / 2 : ℝ) * (A (-1)).weights (w + 1) := by
  classical
  simp only [comp1DVarying]
  rw [centeredDiff1_2_weights_def]
  have hzero : ∀ u : ℤ, (0 : ℝ) • (A u).weights.mapDomain (· + u) = 0 := fun u ↦ zero_smul ℝ _
  have hadd : ∀ (u : ℤ) (b₁ b₂ : ℝ),
      (b₁ + b₂) • (A u).weights.mapDomain (· + u) =
        b₁ • (A u).weights.mapDomain (· + u) + b₂ • (A u).weights.mapDomain (· + u) :=
    fun u b₁ b₂ ↦ add_smul b₁ b₂ _
  rw [Finsupp.sum_add_index' hzero hadd, Finsupp.sum_single_index (hzero _),
    Finsupp.sum_single_index (hzero _)]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have hmap_apply : ∀ (u : ℤ) (S : Stencil1D),
      (S.weights.mapDomain (· + u)) w = S.weights (w - u) := fun u S ↦ by
    have hinj : Function.Injective (fun x : ℤ ↦ x + u) := add_left_injective u
    have h' := Finsupp.mapDomain_apply_of_injective (f := (· + u)) hinj S.weights (w - u)
    simpa [sub_add_cancel] using h'
  rw [hmap_apply 1 (A 1), hmap_apply (-1) (A (-1)), show w - (-1 : ℤ) = w + 1 from by ring]

/-- Section 5 boundary-mixing caveat (line 993): using centered `centeredDiff1_2` at `x₁` (`u = 1`)
and first-order forward `forwardDiff1` at `x_{-1}` (`u = -1`) fails consistency with `f''`
(`t_0 = 3 / 4 ≠ 1`). -/
theorem boundary_mixing_inconsistent_forward1 :
    let A : ℤ → Stencil1D := fun u ↦ if u = 1 then centeredDiff1_2 else forwardDiff1
    let C := comp1DVarying centeredDiff1_2 A 1
    PowerSeries.coeff 2 (rawTaylor1D C) = 3 / 4 := by
  dsimp only
  have hw : (comp1DVarying centeredDiff1_2
      (fun u ↦ if u = 1 then centeredDiff1_2 else forwardDiff1) 1).weights =
      Finsupp.single 2 (1 / 4) + Finsupp.single 0 (-3 / 4) + Finsupp.single (-1) (1 / 2) := by
    ext w
    rw [eval_comp1DVarying_centeredDiff1_2]
    simp only [ite_true, show (-1 : ℤ) ≠ 1 by decide, ite_false,
      centeredDiff1_2_weights_def, forwardDiff1_weights_def, Finsupp.add_apply,
      Finsupp.single_apply]
    by_cases h2 : w = 2
    · subst h2; norm_num
    · by_cases h0 : w = 0
      · subst h0; norm_num
      · by_cases hm1 : w = -1
        · subst hm1; norm_num
        · simp [Ne.symm h2, Ne.symm h0, Ne.symm hm1,
            show ¬(1 = w - 1) by omega, show ¬(-1 = w - 1) by omega,
            show ¬(1 = w + 1) by omega, show ¬(0 = w + 1) by omega]
  have hsupp : (comp1DVarying centeredDiff1_2
      (fun u ↦ if u = 1 then centeredDiff1_2 else forwardDiff1) 1).weights.support ⊆
      ({2, 0, -1} : Finset ℤ) := by
    rw [hw]
    intro u hu
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h2 : (2 : ℤ) = u
    · left; exact h2.symm
    · by_cases h0 : (0 : ℤ) = u
      · right; left; exact h0.symm
      · by_cases hm1 : (-1 : ℤ) = u
        · right; right; exact hm1.symm
        · simp [h2, h0, hm1] at hu
  rw [coeff_rawTaylor1D_eq_sum_loc hsupp, hw]
  simp [Finsupp.single_apply, Nat.factorial]
  norm_num

/-- Section 5 literal boundary-mixing display (line 993): using `centeredDiff1_2` at `u = 1` and
`v_{-1} = {1, 0, -1}`, `b_{-1} = {-1/(2h), 2/h, -3/(2h)}` at `u = -1` yields
`{3/2, -1/2, 5/8, ...}` for `β = 2` (inconsistent with `f''`). -/
theorem boundary_mixing_section5_literal :
    let B_neg : Stencil1D :=
      { weights := Finsupp.single 1 (-1 / 2) + Finsupp.single 0 2 + Finsupp.single (-1) (-3 / 2),
        derivOrder := 1 }
    let C := comp1DVarying centeredDiff1_2 (fun u ↦ if u = 1 then centeredDiff1_2 else B_neg) 1
    PowerSeries.coeff 2 (rawTaylor1D C) = 3 / 2 ∧
      PowerSeries.coeff 3 (rawTaylor1D C) = -1 / 2 ∧
      PowerSeries.coeff 4 (rawTaylor1D C) = 5 / 8 := by
  dsimp only
  have hw : (comp1DVarying centeredDiff1_2
      (fun u ↦ if u = 1 then centeredDiff1_2 else
        { weights := Finsupp.single 1 (-1 / 2) + Finsupp.single 0 2 + Finsupp.single (-1) (-3 / 2),
          derivOrder := 1 }) 1).weights =
      Finsupp.single 2 (1 / 4) + Finsupp.single (-1) (-1) + Finsupp.single (-2) (3 / 4) := by
    ext w
    rw [eval_comp1DVarying_centeredDiff1_2]
    simp only [ite_true, show (-1 : ℤ) ≠ 1 by decide, ite_false,
      centeredDiff1_2_weights_def, Finsupp.add_apply, Finsupp.single_apply]
    by_cases h2 : w = 2
    · subst h2; norm_num
    · by_cases hm1 : w = -1
      · subst hm1; norm_num
      · by_cases hm2 : w = -2
        · subst hm2; norm_num
        · by_cases h0 : w = 0
          · subst h0; norm_num
          · simp [Ne.symm h2, Ne.symm hm1, Ne.symm hm2,
              show ¬(1 = w - 1) by omega, show ¬(-1 = w - 1) by omega,
              show ¬(1 = w + 1) by omega, show ¬(0 = w + 1) by omega,
              show ¬(-1 = w + 1) by omega]
  have hsupp : (comp1DVarying centeredDiff1_2
      (fun u ↦ if u = 1 then centeredDiff1_2 else
        { weights := Finsupp.single 1 (-1 / 2) + Finsupp.single 0 2 + Finsupp.single (-1) (-3 / 2),
          derivOrder := 1 }) 1).weights.support ⊆ ({2, -1, -2} : Finset ℤ) := by
    rw [hw]
    intro u hu
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h2 : (2 : ℤ) = u
    · left; exact h2.symm
    · by_cases hm1 : (-1 : ℤ) = u
      · right; left; exact hm1.symm
      · by_cases hm2 : (-2 : ℤ) = u
        · right; right; exact hm2.symm
        · simp [h2, hm1, hm2] at hu
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_rawTaylor1D_eq_sum_loc hsupp, hw]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  · rw [coeff_rawTaylor1D_eq_sum_loc hsupp, hw]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  · rw [coeff_rawTaylor1D_eq_sum_loc hsupp, hw]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num

/-- Mixing second-order centered `centeredDiff1_2` at `u = 1` with second-order one-sided forward
`(-3 f_0 + 4 f_1 - f_2) / (2h)` at `u = -1` remains consistent with `f''` (`t_0 = 1`), but
degrades the order of accuracy from `O(h²)` to `O(h)` (`t_1 = 1 / 4 ≠ 0`). -/
theorem boundary_mixing_order_degradation :
    let forwardDiff1_2 : Stencil1D :=
      { weights := Finsupp.single 0 (-3 / 2) + Finsupp.single 1 2 + Finsupp.single 2 (-1 / 2),
        derivOrder := 1 }
    let C := comp1DVarying centeredDiff1_2
      (fun u ↦ if u = 1 then centeredDiff1_2 else forwardDiff1_2) 1
    IsConsistent1D C ∧
      HasAccuracyOrder1D (taylorSeries1D C) 1 ∧
      leadingErrorCoeff1D (taylorSeries1D C) 1 = 1 / 4 := by
  dsimp only
  let B_fwd : Stencil1D :=
    { weights := Finsupp.single 0 (-3 / 2) + Finsupp.single 1 2 + Finsupp.single 2 (-1 / 2),
      derivOrder := 1 }
  let C := comp1DVarying centeredDiff1_2 (fun u ↦ if u = 1 then centeredDiff1_2 else B_fwd) 1
  have hw : C.weights =
      Finsupp.single 2 (1 / 4) + Finsupp.single 1 (1 / 4) +
        Finsupp.single 0 (-5 / 4) + Finsupp.single (-1) (3 / 4) := by
    ext w
    rw [eval_comp1DVarying_centeredDiff1_2]
    simp only [ite_true, show (-1 : ℤ) ≠ 1 by decide, ite_false,
      centeredDiff1_2_weights_def, B_fwd, Finsupp.add_apply, Finsupp.single_apply]
    by_cases h2 : w = 2
    · subst h2; norm_num
    · by_cases h1 : w = 1
      · subst h1; norm_num
      · by_cases h0 : w = 0
        · subst h0; norm_num
        · by_cases hm1 : w = -1
          · subst hm1; norm_num
          · simp [Ne.symm h2, Ne.symm h1, Ne.symm h0, Ne.symm hm1,
              show ¬(1 = w - 1) by omega, show ¬(-1 = w - 1) by omega,
              show ¬(0 = w + 1) by omega, show ¬(1 = w + 1) by omega,
              show ¬(2 = w + 1) by omega]
  have hsupp : C.weights.support ⊆ ({2, 1, 0, -1} : Finset ℤ) := by
    rw [hw]
    intro u hu
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h2 : (2 : ℤ) = u
    · left; exact h2.symm
    · by_cases h1 : (1 : ℤ) = u
      · right; left; exact h1.symm
      · by_cases h0 : (0 : ℤ) = u
        · right; right; left; exact h0.symm
        · by_cases hm1 : (-1 : ℤ) = u
          · right; right; right; exact hm1.symm
          · simp [h2, h1, h0, hm1] at hu
  have hc0 : PowerSeries.coeff 0 (rawTaylor1D C) = 0 := by
    rw [coeff_rawTaylor1D_eq_sum_loc hsupp, hw]
    simp [Finsupp.single_apply]
    norm_num
  have hc1 : PowerSeries.coeff 1 (rawTaylor1D C) = 0 := by
    rw [coeff_rawTaylor1D_eq_sum_loc hsupp, hw]
    simp [Finsupp.single_apply]
    norm_num
  have ht0 : PowerSeries.coeff 0 (taylorSeries1D C) = 1 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum_loc hsupp, hw]
    simp [C, comp1DVarying, centeredDiff1_2_derivOrder, Finsupp.single_apply]
    norm_num
  have ht1 : PowerSeries.coeff 1 (taylorSeries1D C) = 1 / 4 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum_loc hsupp, hw]
    simp [C, comp1DVarying, centeredDiff1_2_derivOrder, Finsupp.single_apply, Nat.factorial]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [isConsistent1D_iff]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · simp only [comp1DVarying, centeredDiff1_2_derivOrder] at hk
      interval_cases k <;> assumption
    · simpa [coeff_taylorSeries1D] using ht0
  · rw [hasAccuracyOrder1D_iff]
    exact ⟨le_rfl, ht0, fun k hk1 hk2 ↦ by omega, by rw [ht1]; norm_num⟩
  · rw [leadingErrorCoeff1D_apply]
    exact ht1

end Papers.arxiv_2205_03354
