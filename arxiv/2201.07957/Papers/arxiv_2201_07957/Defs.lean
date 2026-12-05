module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Sui, Weiqiang Wang, Huimin Yu, "Vacuum
   and singularity formation for compressible Euler equations with time-dependent damping",
   arXiv:2201.07957 (v1), https://arxiv.org/abs/2201.07957, DOI:
   https://doi.org/10.3934/dcds.2022184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Core Definitions for Compressible Euler Equations with Time-Dependent Damping

Defines the 1D isentropic compressible Euler system with time-dependent damping in Lagrangian
coordinates, polytropic pressure law, Lagrangian sound speed, Riemann invariants, auxiliary
control primitives, initial-data conditions, and algebraic/derivative identities.

## Main declarations
- `Papers.arxiv_2201_07957.strip`, `px`, `pt`: Space-time strip `ℝ × [0, T)` and spatial/temporal
  partial derivatives.
- `Papers.arxiv_2201_07957.pressure`, `damping`, `soundSpeed`, `phiFun`, `kTau`, `kP`, `kC`,
  `kD`, `riemannW`, `riemannZ`, `eulerH`, `eulerH3`: Physical functions, constants, and Riemann
  invariants.
- `Papers.arxiv_2201_07957.IsEulerSolution`: Classical `C¹` solution predicate for the damped
  compressible Euler system (1.1)–(1.3).
- `Papers.arxiv_2201_07957.InitBound17`, `InitBound110`, `InitOneSided`: Initial-data hypotheses.

## Source correspondence
- `main.tex` (`arXiv:2201.07957v1`): Section 1 eqs. `\eqref{1.1}`,
  `\eqref{1.2}`, `\eqref{1.3}`; Section 2 eqs. `\eqref{1.4}`, `\eqref{1.4-1}`, `\eqref{1.5-1}`,
  `\eqref{1.7}`, `\eqref{1.10}`, Lemma 2.11 (`\ref{L6.1}`); Section 3 eqs. `\eqref{b.02}`,
  `\eqref{61}`, `\eqref{61-1}`.

## Formalization Notes
- The unnumbered display at `main.tex:185` prints `K_p := K K^{-γ}` where the identity
  `p = K_p φ^{2γ/(γ-1)}` requires `K_p := K K_τ^{-γ}` (`kP` uses the mathematically sound formula;
  see `ErrataCounterexamples.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2201_07957

open Set

/-! ### Space-time strip and partial derivatives -/

/-- Space-time strip `ℝ × [0, T)` on which a classical `C¹` solution is defined. -/
def strip (T : ℝ) : Set (ℝ × ℝ) :=
  univ ×ˢ Ico 0 T

theorem strip_def (T : ℝ) : strip T = univ ×ˢ Ico 0 T := by rfl

@[simp]
theorem mem_strip_iff {T : ℝ} {p : ℝ × ℝ} : p ∈ strip T ↔ 0 ≤ p.2 ∧ p.2 < T := by
  simp [strip]

/-- Spatial partial derivative `∂_x f(x, t)` for `f : ℝ × ℝ → ℝ`. -/
noncomputable def px (f : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun ξ ↦ f (ξ, t)) x

theorem px_def (f : ℝ × ℝ → ℝ) (x t : ℝ) : px f x t = deriv (fun ξ ↦ f (ξ, t)) x := by rfl

/-- Temporal partial derivative `∂_t f(x, t)` on `[0, ∞)` (right derivative at `t = 0`,
two-sided derivative for `t > 0`). -/
noncomputable def pt (f : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun s ↦ f (x, s)) (Ici 0) t

theorem pt_def (f : ℝ × ℝ → ℝ) (x t : ℝ) :
    pt f x t = derivWithin (fun s ↦ f (x, s)) (Ici 0) t := by rfl

theorem pt_eq_deriv (f : ℝ × ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    pt f x t = deriv (fun s ↦ f (x, s)) t :=
  derivWithin_of_mem_nhds (Ici_mem_nhds ht)

theorem uniqueDiffOn_strip (T : ℝ) : UniqueDiffOn ℝ (strip T) := by
  rw [strip_def]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 T)

/-! ### Physical quantities, constants, and Riemann invariants -/

/-- Polytropic gas pressure `p(τ) = K τ^(-γ)` from eq. (1.3). -/
noncomputable def pressure (K γ τ : ℝ) : ℝ :=
  K * τ ^ (-γ)

theorem pressure_def (K γ : ℝ) : pressure K γ = fun τ ↦ K * τ ^ (-γ) := by rfl

@[simp]
theorem pressure_apply (K γ τ : ℝ) : pressure K γ τ = K * τ ^ (-γ) := by rfl

/-- Time-dependent damping coefficient `α / (1 + t)^λ` from eq. (1.1). -/
noncomputable def damping (α lam t : ℝ) : ℝ :=
  α / (1 + t) ^ lam

theorem damping_def (α lam : ℝ) : damping α lam = fun t ↦ α / (1 + t) ^ lam := by rfl

@[simp]
theorem damping_apply (α lam t : ℝ) : damping α lam t = α / (1 + t) ^ lam := by rfl

/-- Nonlinear Lagrangian sound speed `c(τ) = √(Kγ) τ^(-(γ+1)/2)` from eq. (1.4-1). -/
noncomputable def soundSpeed (K γ τ : ℝ) : ℝ :=
  Real.sqrt (K * γ) * τ ^ (-(γ + 1) / 2)

theorem soundSpeed_def (K γ : ℝ) :
    soundSpeed K γ = fun τ ↦ Real.sqrt (K * γ) * τ ^ (-(γ + 1) / 2) := by rfl

@[simp]
theorem soundSpeed_apply (K γ τ : ℝ) :
    soundSpeed K γ τ = Real.sqrt (K * γ) * τ ^ (-(γ + 1) / 2) := by rfl

/-- Sound-speed integral `φ(τ) = (2√(Kγ)/(γ-1)) τ^(-(γ-1)/2)` from eq. (1.4). -/
noncomputable def phiFun (K γ τ : ℝ) : ℝ :=
  (2 * Real.sqrt (K * γ) / (γ - 1)) * τ ^ (-(γ - 1) / 2)

theorem phiFun_def (K γ : ℝ) :
    phiFun K γ = fun τ ↦ (2 * Real.sqrt (K * γ) / (γ - 1)) * τ ^ (-(γ - 1) / 2) := by rfl

@[simp]
theorem phiFun_apply (K γ τ : ℝ) :
    phiFun K γ τ = (2 * Real.sqrt (K * γ) / (γ - 1)) * τ ^ (-(γ - 1) / 2) := by rfl

/-- Conversion constant `K_τ = (2√(Kγ)/(γ-1))^(2/(γ-1))` so that `τ = K_τ φ^(-2/(γ-1))`. -/
noncomputable def kTau (K γ : ℝ) : ℝ :=
  (2 * Real.sqrt (K * γ) / (γ - 1)) ^ (2 / (γ - 1))

theorem kTau_def (K γ : ℝ) :
    kTau K γ = (2 * Real.sqrt (K * γ) / (γ - 1)) ^ (2 / (γ - 1)) := by rfl

/-- Conversion constant `K_p = K K_τ^(-γ)` so that `p = K_p φ^(2γ/(γ-1))`. -/
noncomputable def kP (K γ : ℝ) : ℝ :=
  K * (kTau K γ) ^ (-γ)

theorem kP_def (K γ : ℝ) : kP K γ = K * (kTau K γ) ^ (-γ) := by rfl

/-- Conversion constant `K_c = √(Kγ) K_τ^(-(γ+1)/2)` so that `c = K_c φ^((γ+1)/(γ-1))`. -/
noncomputable def kC (K γ : ℝ) : ℝ :=
  Real.sqrt (K * γ) * (kTau K γ) ^ (-(γ + 1) / 2)

theorem kC_def (K γ : ℝ) : kC K γ = Real.sqrt (K * γ) * (kTau K γ) ^ (-(γ + 1) / 2) := by rfl

/-- Quadratic coefficient `K_d(φ) = K_c ((γ+1)/(2(γ-1))) φ^(2/(γ-1))` in the characteristic
gradient equations. -/
noncomputable def kD (K γ φ : ℝ) : ℝ :=
  kC K γ * ((γ + 1) / (2 * (γ - 1))) * φ ^ (2 / (γ - 1))

theorem kD_def (K γ : ℝ) :
    kD K γ = fun φ ↦ kC K γ * ((γ + 1) / (2 * (γ - 1))) * φ ^ (2 / (γ - 1)) := by rfl

@[simp]
theorem kD_apply (K γ φ : ℝ) :
    kD K γ φ = kC K γ * ((γ + 1) / (2 * (γ - 1))) * φ ^ (2 / (γ - 1)) := by rfl

/-- First Riemann invariant `w = u + φ(τ)` from eq. (1.5-1). -/
noncomputable def riemannW (K γ : ℝ) (τ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u p + phiFun K γ (τ p)

theorem riemannW_def (K γ : ℝ) (τ u : ℝ × ℝ → ℝ) :
    riemannW K γ τ u = fun p ↦ u p + phiFun K γ (τ p) := by rfl

@[simp]
theorem riemannW_apply (K γ : ℝ) (τ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    riemannW K γ τ u p = u p + phiFun K γ (τ p) := by rfl

/-- Second Riemann invariant `z = u - φ(τ)` from eq. (1.5-1). -/
noncomputable def riemannZ (K γ : ℝ) (τ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u p - phiFun K γ (τ p)

theorem riemannZ_def (K γ : ℝ) (τ u : ℝ × ℝ → ℝ) :
    riemannZ K γ τ u = fun p ↦ u p - phiFun K γ (τ p) := by rfl

@[simp]
theorem riemannZ_apply (K γ : ℝ) (τ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    riemannZ K γ τ u p = u p - phiFun K γ (τ p) := by rfl

/-- Primitive `h(τ) = ∫_0^τ c(s)^(1/2) ds = (4 (Kγ)^(1/4)/(3-γ)) τ^((3-γ)/4)` for `1 < γ < 3`,
from eq. (b.02). -/
noncomputable def eulerH (K γ τ : ℝ) : ℝ :=
  (4 * (K * γ) ^ ((1 : ℝ) / 4) / (3 - γ)) * τ ^ ((3 - γ) / 4)

theorem eulerH_def (K γ : ℝ) :
    eulerH K γ = fun τ ↦ (4 * (K * γ) ^ ((1 : ℝ) / 4) / (3 - γ)) * τ ^ ((3 - γ) / 4) := by rfl

@[simp]
theorem eulerH_apply (K γ τ : ℝ) :
    eulerH K γ τ = (4 * (K * γ) ^ ((1 : ℝ) / 4) / (3 - γ)) * τ ^ ((3 - γ) / 4) := by rfl

/-- Primitive `h₁(τ) = ∫_{C̃₀⁻¹}^τ c(s)^(1/2) ds = (3K)^(1/4) ln(C̃₀ τ)` for `γ = 3`. -/
noncomputable def eulerH3 (K Ctilde τ : ℝ) : ℝ :=
  (3 * K) ^ ((1 : ℝ) / 4) * Real.log (Ctilde * τ)

theorem eulerH3_def (K Ctilde : ℝ) :
    eulerH3 K Ctilde = fun τ ↦ (3 * K) ^ ((1 : ℝ) / 4) * Real.log (Ctilde * τ) := by rfl

@[simp]
theorem eulerH3_apply (K Ctilde τ : ℝ) :
    eulerH3 K Ctilde τ = (3 * K) ^ ((1 : ℝ) / 4) * Real.log (Ctilde * τ) := by rfl

/-! ### Classical `C¹` solution predicate and initial-data bounds -/

/-- Classical `C¹` solution `(τ, u)` on `ℝ × [0, T)` of the 1D compressible Euler equations with
time-dependent damping (1.1)–(1.3). The condition `inf_pos_τ` encodes that the fluid density
`ρ = τ⁻¹` remains locally bounded in `L∞` on each compact time subinterval `[0, t₁]`. -/
structure IsEulerSolution (K γ α lam T : ℝ) (τ₀ u₀ : ℝ → ℝ) (τ u : ℝ × ℝ → ℝ) : Prop where
  /-- Positive existence time `T > 0`. -/
  pos_T : 0 < T
  /-- Continuous differentiability of specific volume `τ` on `ℝ × [0, T)`. -/
  contDiff_τ : ContDiffOn ℝ 1 τ (strip T)
  /-- Continuous differentiability of velocity `u` on `ℝ × [0, T)`. -/
  contDiff_u : ContDiffOn ℝ 1 u (strip T)
  /-- Strict positivity of specific volume `τ > 0` on `ℝ × [0, T)`. -/
  pos_τ : ∀ x, ∀ t ∈ Ico 0 T, 0 < τ (x, t)
  /-- Uniform positive lower bound on `τ` (bounded density) on each compact time slice `[0, t₁]`. -/
  inf_pos_τ : ∀ t₁ ∈ Ico 0 T, ∃ δ > 0, ∀ x, ∀ t ∈ Icc 0 t₁, δ ≤ τ (x, t)
  /-- Mass conservation equation `τ_t - u_x = 0`. -/
  eq_mass : ∀ x, ∀ t ∈ Ico 0 T, pt τ x t - px u x t = 0
  /-- Momentum equation `u_t + p_x = -α (1+t)^(-λ) u`. -/
  eq_mom : ∀ x, ∀ t ∈ Ico 0 T,
    pt u x t + px (fun q ↦ pressure K γ (τ q)) x t = -(damping α lam t) * u (x, t)
  /-- Initial specific volume `τ(x, 0) = τ₀(x)`. -/
  init_τ : ∀ x, τ (x, 0) = τ₀ x
  /-- Initial velocity `u(x, 0) = u₀(x)`. -/
  init_u : ∀ x, u (x, 0) = u₀ x

/-- Initial-data condition (1.7): `|u₀(x)| ≤ C₀` and `C₀⁻¹ < τ₀(x)` with `C₀ > 0`. -/
structure InitBound17 (C₀ : ℝ) (τ₀ u₀ : ℝ → ℝ) : Prop where
  /-- Positivity of the bound `C₀`. -/
  pos_C₀ : 0 < C₀
  /-- Uniform bound `|u₀(x)| ≤ C₀`. -/
  abs_u₀_le : ∀ x, |u₀ x| ≤ C₀
  /-- Positive lower bound `C₀⁻¹ < τ₀(x)`. -/
  inv_lt_τ₀ : ∀ x, C₀⁻¹ < τ₀ x

/-- Initial-data condition (1.10): `‖u₀‖_{C¹} ≤ C₀`, `‖τ₀‖_{C¹} ≤ C₀`, and `C₀⁻¹ < τ₀(x)` with
`C₀ > 0`. -/
structure InitBound110 (C₀ : ℝ) (τ₀ u₀ : ℝ → ℝ) : Prop where
  /-- Positivity of the bound `C₀`. -/
  pos_C₀ : 0 < C₀
  /-- Uniform bound `|u₀(x)| ≤ C₀`. -/
  abs_u₀_le : ∀ x, |u₀ x| ≤ C₀
  /-- Uniform derivative bound `|u₀'(x)| ≤ C₀`. -/
  abs_deriv_u₀_le : ∀ x, |deriv u₀ x| ≤ C₀
  /-- Uniform bound `|τ₀(x)| ≤ C₀`. -/
  abs_τ₀_le : ∀ x, |τ₀ x| ≤ C₀
  /-- Uniform derivative bound `|τ₀'(x)| ≤ C₀`. -/
  abs_deriv_τ₀_le : ∀ x, |deriv τ₀ x| ≤ C₀
  /-- Positive lower bound `C₀⁻¹ < τ₀(x)`. -/
  inv_lt_τ₀ : ∀ x, C₀⁻¹ < τ₀ x

/-- Generalized one-sided rarefaction initial-data bound: `|u₀| ≤ C₀`, `C₀⁻¹ < τ₀ ≤ C₀`, and
upper bounds `w_x(x, 0) ≤ C₁`, `z_x(x, 0) ≤ C₁`. -/
structure InitOneSided (K γ C₀ C₁ : ℝ) (τ₀ u₀ : ℝ → ℝ) : Prop where
  /-- Positivity of `C₀`. -/
  pos_C₀ : 0 < C₀
  /-- Uniform bound `|u₀(x)| ≤ C₀`. -/
  abs_u₀_le : ∀ x, |u₀ x| ≤ C₀
  /-- Positive lower bound `C₀⁻¹ < τ₀(x)`. -/
  inv_lt_τ₀ : ∀ x, C₀⁻¹ < τ₀ x
  /-- Uniform upper bound `τ₀(x) ≤ C₀`. -/
  τ₀_le : ∀ x, τ₀ x ≤ C₀
  /-- Upper bound on initial forward Riemann invariant slope `u₀'(x) + (φ∘τ₀)'(x) ≤ C₁`. -/
  w_deriv_le : ∀ x, deriv u₀ x + deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x ≤ C₁
  /-- Upper bound on initial backward Riemann invariant slope `u₀'(x) - (φ∘τ₀)'(x) ≤ C₁`. -/
  z_deriv_le : ∀ x, deriv u₀ x - deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x ≤ C₁

/-- Any initial data satisfying (1.10) satisfies (1.7). -/
theorem InitBound110.toInitBound17 {C₀ : ℝ} {τ₀ u₀ : ℝ → ℝ} (h : InitBound110 C₀ τ₀ u₀) :
    InitBound17 C₀ τ₀ u₀ where
  pos_C₀ := h.pos_C₀
  abs_u₀_le := h.abs_u₀_le
  inv_lt_τ₀ := h.inv_lt_τ₀

/-- Restricting a `C¹` Euler solution on `[0, T)` to a shorter interval `[0, T')`. -/
theorem IsEulerSolution.restrict {K γ α lam T T' : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) (hT' : 0 < T') (hle : T' ≤ T) :
    IsEulerSolution K γ α lam T' τ₀ u₀ τ u := by
  have hsub : strip T' ⊆ strip T := by
    intro p hp
    simp only [mem_strip_iff] at hp ⊢
    exact ⟨hp.1, lt_of_lt_of_le hp.2 hle⟩
  exact
    { pos_T := hT'
      contDiff_τ := h.contDiff_τ.mono hsub
      contDiff_u := h.contDiff_u.mono hsub
      pos_τ := fun x t ht ↦ h.pos_τ x t ⟨ht.1, lt_of_lt_of_le ht.2 hle⟩
      inf_pos_τ := fun t₁ ht₁ ↦ h.inf_pos_τ t₁ ⟨ht₁.1, lt_of_lt_of_le ht₁.2 hle⟩
      eq_mass := fun x t ht ↦ h.eq_mass x t ⟨ht.1, lt_of_lt_of_le ht.2 hle⟩
      eq_mom := fun x t ht ↦ h.eq_mom x t ⟨ht.1, lt_of_lt_of_le ht.2 hle⟩
      init_τ := h.init_τ
      init_u := h.init_u }

/-! ### Positivity and algebraic identities -/

theorem damping_nonneg {α lam t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) :
    0 ≤ damping α lam t :=
  div_nonneg hα (Real.rpow_nonneg (by linarith) _)

theorem soundSpeed_pos {K γ τ : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hτ : 0 < τ) :
    0 < soundSpeed K γ τ := by
  rw [soundSpeed_apply]
  exact mul_pos (Real.sqrt_pos.mpr (mul_pos hK (by linarith))) (Real.rpow_pos_of_pos hτ _)

theorem phiFun_pos {K γ τ : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hτ : 0 < τ) :
    0 < phiFun K γ τ := by
  rw [phiFun_apply]
  have h1 : 0 < 2 * Real.sqrt (K * γ) / (γ - 1) :=
    div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hK (by linarith)))) (by linarith)
  exact mul_pos h1 (Real.rpow_pos_of_pos hτ _)

theorem kTau_pos {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ) : 0 < kTau K γ := by
  rw [kTau_def]
  exact Real.rpow_pos_of_pos
    (div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hK (by linarith)))) (by linarith)) _

theorem kP_pos {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ) : 0 < kP K γ := by
  rw [kP_def]
  exact mul_pos hK (Real.rpow_pos_of_pos (kTau_pos hK hγ) _)

theorem kC_pos {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ) : 0 < kC K γ := by
  rw [kC_def]
  exact mul_pos (Real.sqrt_pos.mpr (mul_pos hK (by linarith)))
    (Real.rpow_pos_of_pos (kTau_pos hK hγ) _)

theorem kD_pos {K γ φ : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hφ : 0 < φ) : 0 < kD K γ φ := by
  rw [kD_apply]
  exact mul_pos
    (mul_pos (kC_pos hK hγ) (div_pos (by linarith) (by linarith)))
    (Real.rpow_pos_of_pos hφ _)

theorem eulerH_pos {K γ τ : ℝ} (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hτ : 0 < τ) :
    0 < eulerH K γ τ := by
  rw [eulerH_apply]
  have h1 : 0 < 4 * (K * γ) ^ ((1 : ℝ) / 4) / (3 - γ) :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos hK (by linarith)) _))
      (by linarith)
  exact mul_pos h1 (Real.rpow_pos_of_pos hτ _)

theorem eulerH3_nonneg {K Ctilde τ : ℝ} (hK : 0 < K) (hC : 0 < Ctilde) (hτ : Ctilde⁻¹ ≤ τ) :
    0 ≤ eulerH3 K Ctilde τ := by
  rw [eulerH3_apply]
  have h1 : 1 ≤ Ctilde * τ := by
    calc (1 : ℝ) = Ctilde * Ctilde⁻¹ := (mul_inv_cancel₀ hC.ne').symm
    _ ≤ Ctilde * τ := mul_le_mul_of_nonneg_left hτ hC.le
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg h1)

/-- Algebraic inversion `τ = K_τ φ^(-2/(γ-1))` from Section 2. -/
theorem tau_eq_kTau_mul_phi_rpow {K γ τ : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hτ : 0 < τ) :
    τ = kTau K γ * (phiFun K γ τ) ^ (-(2 / (γ - 1))) := by
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have ha : 0 < 2 * Real.sqrt (K * γ) / (γ - 1) :=
    div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hK (by linarith)))) (by linarith)
  rw [kTau_def, phiFun_apply, Real.mul_rpow ha.le (Real.rpow_nonneg hτ.le _),
    ← Real.rpow_mul hτ.le]
  have hexp : -(γ - 1) / 2 * -(2 / (γ - 1)) = 1 := by field_simp [hγ1]
  rw [hexp, Real.rpow_one, ← mul_assoc, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero,
    one_mul]

/-- Algebraic identity `p(τ) = K_p φ^(2γ/(γ-1))` from Section 2. -/
theorem pressure_eq_kP_mul_phi_rpow {K γ τ : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hτ : 0 < τ) :
    pressure K γ τ = kP K γ * (phiFun K γ τ) ^ (2 * γ / (γ - 1)) := by
  have hφ := phiFun_pos hK hγ hτ
  have hkt := kTau_pos hK hγ
  conv_lhs => rw [pressure_apply, tau_eq_kTau_mul_phi_rpow hK hγ hτ]
  rw [Real.mul_rpow hkt.le (Real.rpow_nonneg hφ.le _), ← Real.rpow_mul hφ.le, kP_def, mul_assoc]
  congr 2
  ring

/-- Algebraic identity `c(τ) = K_c φ^((γ+1)/(γ-1))` from Section 2. -/
theorem soundSpeed_eq_kC_mul_phi_rpow {K γ τ : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hτ : 0 < τ) :
    soundSpeed K γ τ = kC K γ * (phiFun K γ τ) ^ ((γ + 1) / (γ - 1)) := by
  have hφ := phiFun_pos hK hγ hτ
  have hkt := kTau_pos hK hγ
  conv_lhs => rw [soundSpeed_apply, tau_eq_kTau_mul_phi_rpow hK hγ hτ]
  rw [Real.mul_rpow hkt.le (Real.rpow_nonneg hφ.le _), ← Real.rpow_mul hφ.le, kC_def, mul_assoc]
  congr 2
  ring

/-- Constant identity `K_τ K_c = (γ - 1) / 2`. -/
theorem kTau_mul_kC {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ) :
    kTau K γ * kC K γ = (γ - 1) / 2 := by
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have ha : 0 < 2 * Real.sqrt (K * γ) / (γ - 1) :=
    div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hK (by linarith)))) (by linarith)
  have hkt := kTau_pos hK hγ
  rw [kC_def, mul_left_comm,
    ← Real.rpow_one_add' hkt.le (by linarith : (1 : ℝ) + -(γ + 1) / 2 ≠ 0)]
  have hexp : (1 : ℝ) + -(γ + 1) / 2 = -(γ - 1) / 2 := by ring
  rw [hexp, kTau_def, ← Real.rpow_mul ha.le]
  have hexp2 : 2 / (γ - 1) * (-(γ - 1) / 2) = -1 := by field_simp [hγ1]
  rw [hexp2, Real.rpow_neg_one]
  have hsq : Real.sqrt (K * γ) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hK (by linarith))).ne'
  field_simp [hγ1, hsq]

/-- Specialization of `φ` for `γ = 3`: `φ(τ) = √(3K) τ⁻¹` (eq. (61)). -/
theorem phiFun_gamma_three {K τ : ℝ} :
    phiFun K 3 τ = Real.sqrt (3 * K) * τ⁻¹ := by
  rw [phiFun_apply]
  have h1 : (2 * Real.sqrt (K * 3) / ((3 : ℝ) - 1)) = Real.sqrt (3 * K) := by
    rw [mul_comm K 3]; ring
  have h2 : -((3 : ℝ) - 1) / 2 = -1 := by norm_num
  rw [h1, h2, Real.rpow_neg_one]

/-- Specialization of `K_τ` for `γ = 3`: `K_τ = √(3K)`. -/
theorem kTau_gamma_three {K : ℝ} : kTau K 3 = Real.sqrt (3 * K) := by
  rw [kTau_def]
  have h1 : (2 : ℝ) / (3 - 1) = 1 := by norm_num
  have h2 : 2 * Real.sqrt (K * 3) / ((3 : ℝ) - 1) = Real.sqrt (3 * K) := by
    rw [mul_comm K 3]; ring
  rw [h1, h2, Real.rpow_one]

/-- Specialization of `K_c` for `γ = 3`: `K_c = (√(3K))⁻¹`. -/
theorem kC_gamma_three {K : ℝ} (hK : 0 < K) : kC K 3 = (Real.sqrt (3 * K))⁻¹ := by
  rw [kC_def, kTau_gamma_three]
  have h1 : -((3 : ℝ) + 1) / 2 = (-2 : ℤ) := by norm_num
  have hsq : 0 < Real.sqrt (3 * K) := Real.sqrt_pos.mpr (by linarith)
  rw [h1, Real.rpow_intCast, zpow_neg, zpow_two, mul_comm K 3]
  field_simp [hsq.ne']

/-- Specialization of `c` for `γ = 3`: `c(τ) = K_c φ(τ)²` (eq. (61-1)). -/
theorem soundSpeed_gamma_three {K τ : ℝ} (hK : 0 < K) (hτ : 0 < τ) :
    soundSpeed K 3 τ = kC K 3 * (phiFun K 3 τ) ^ 2 := by
  rw [soundSpeed_eq_kC_mul_phi_rpow hK (by norm_num) hτ]
  have h1 : ((3 : ℝ) + 1) / (3 - 1) = (2 : ℕ) := by norm_num
  rw [h1, Real.rpow_natCast]

/-- Specialization of `K_d` for `γ = 3`: `K_d(φ) = K_c φ`. -/
theorem kD_gamma_three {K φ : ℝ} : kD K 3 φ = kC K 3 * φ := by
  rw [kD_apply]
  have h1 : ((3 : ℝ) + 1) / (2 * (3 - 1)) = 1 := by norm_num
  have h2 : (2 : ℝ) / (3 - 1) = 1 := by norm_num
  rw [h1, h2, mul_one, Real.rpow_one]

/-! ### Derivatives of physical functions with respect to `τ` -/

/-- Derivative of pressure: `p'(τ) = -c(τ)²`. -/
theorem hasDerivAt_pressure {K γ τ : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hτ : 0 < τ) :
    HasDerivAt (pressure K γ) (-(soundSpeed K γ τ) ^ 2) τ := by
  have hd : HasDerivAt (fun s ↦ K * s ^ (-γ)) (K * (-γ * τ ^ (-γ - 1))) τ :=
    (Real.hasDerivAt_rpow_const (Or.inl hτ.ne')).const_mul K
  refine hd.congr_deriv ?_
  rw [soundSpeed_apply, mul_pow, Real.sq_sqrt (mul_pos hK (by linarith)).le,
    ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
  have h1 : -(γ + 1) / 2 * (2 : ℕ) = -γ - 1 := by push_cast; ring
  rw [h1]
  ring

/-- Derivative of `φ`: `φ'(τ) = -c(τ)`. -/
theorem hasDerivAt_phiFun {K γ τ : ℝ} (hγ : 1 < γ) (hτ : 0 < τ) :
    HasDerivAt (phiFun K γ) (-soundSpeed K γ τ) τ := by
  have hd : HasDerivAt (fun s ↦ (2 * Real.sqrt (K * γ) / (γ - 1)) * s ^ (-(γ - 1) / 2))
      ((2 * Real.sqrt (K * γ) / (γ - 1)) * ((-(γ - 1) / 2) * τ ^ (-(γ - 1) / 2 - 1))) τ :=
    (Real.hasDerivAt_rpow_const (Or.inl hτ.ne')).const_mul _
  refine hd.congr_deriv ?_
  rw [soundSpeed_apply]
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hexp : -(γ - 1) / 2 - 1 = -(γ + 1) / 2 := by ring
  rw [hexp]
  field_simp [hγ1]

/-- Derivative of `c`: `c'(τ) = -2 c(τ) K_d(φ(τ))`. -/
theorem hasDerivAt_soundSpeed {K γ τ : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hτ : 0 < τ) :
    HasDerivAt (soundSpeed K γ)
      (-2 * soundSpeed K γ τ * kD K γ (phiFun K γ τ)) τ := by
  have hφ := phiFun_pos hK hγ hτ
  have hd1 : HasDerivAt (fun s ↦ kC K γ * (phiFun K γ s) ^ ((γ + 1) / (γ - 1)))
      (kC K γ * (((γ + 1) / (γ - 1)) * (phiFun K γ τ) ^ ((γ + 1) / (γ - 1) - 1) *
        (-soundSpeed K γ τ))) τ := by
    have hpow := (Real.hasDerivAt_rpow_const (p := (γ + 1) / (γ - 1)) (Or.inl hφ.ne')).comp τ
      (hasDerivAt_phiFun hγ hτ)
    simpa [mul_assoc] using hpow.const_mul (kC K γ)
  have heq : (fun s ↦ kC K γ * (phiFun K γ s) ^ ((γ + 1) / (γ - 1))) =ᶠ[nhds τ]
      soundSpeed K γ := by
    filter_upwards [eventually_gt_nhds hτ] with s hs
    exact (soundSpeed_eq_kC_mul_phi_rpow hK hγ hs).symm
  refine (hd1.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hexp : (γ + 1) / (γ - 1) - 1 = 2 / (γ - 1) := by field_simp [hγ1]; ring
  rw [hexp, kD_apply]
  field_simp [hγ1]

/-- Derivative of `h` for `1 < γ < 3`: `h'(τ) = √(c(τ))`. -/
theorem hasDerivAt_eulerH {K γ τ : ℝ} (hK : 0 < K) (hγ1 : 1 < γ) (hγ3 : γ < 3) (hτ : 0 < τ) :
    HasDerivAt (eulerH K γ) (Real.sqrt (soundSpeed K γ τ)) τ := by
  have hd : HasDerivAt (eulerH K γ)
      ((4 * (K * γ) ^ ((1 : ℝ) / 4) / (3 - γ)) * (((3 - γ) / 4) * τ ^ ((3 - γ) / 4 - 1))) τ :=
    (Real.hasDerivAt_rpow_const (Or.inl hτ.ne')).const_mul _
  refine hd.congr_deriv ?_
  have h3γ : 3 - γ ≠ 0 := by linarith
  have hKγ : 0 < K * γ := mul_pos hK (by linarith)
  rw [soundSpeed_apply, Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hKγ.le, ← Real.rpow_mul hτ.le]
  have h1 : (1 : ℝ) / 2 * (1 / 2) = 1 / 4 := by norm_num
  have h2 : -(γ + 1) / 2 * (1 / 2) = (3 - γ) / 4 - 1 := by ring
  rw [h1, h2]
  field_simp [h3γ]

/-- Derivative of `h₁` for `γ = 3`: `h₁'(τ) = √(c(τ))`. -/
theorem hasDerivAt_eulerH3 {K Ctilde τ : ℝ} (hK : 0 < K) (hC : 0 < Ctilde) (hτ : 0 < τ) :
    HasDerivAt (eulerH3 K Ctilde) (Real.sqrt (soundSpeed K 3 τ)) τ := by
  have hd : HasDerivAt (eulerH3 K Ctilde)
      ((3 * K) ^ ((1 : ℝ) / 4) * (Ctilde / (Ctilde * τ))) τ := by
    have hlog : HasDerivAt (fun s ↦ Real.log (Ctilde * s)) (Ctilde / (Ctilde * τ)) τ := by
      have hm : HasDerivAt (fun s ↦ Ctilde * s) Ctilde τ := by
        simpa using (hasDerivAt_id τ).const_mul Ctilde
      simpa [div_eq_mul_inv, mul_comm] using hm.log (mul_pos hC hτ).ne'
    exact hlog.const_mul _
  refine hd.congr_deriv ?_
  rw [soundSpeed_apply, Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : 0 ≤ K * 3),
    ← Real.rpow_mul hτ.le]
  have h1 : (1 : ℝ) / 2 * (1 / 2) = 1 / 4 := by norm_num
  have h2 : -((3 : ℝ) + 1) / 2 * (1 / 2) = -1 := by norm_num
  rw [h1, h2, mul_comm K 3, Real.rpow_neg_one]
  field_simp [hC.ne', hτ.ne']

/-- Any initial data satisfying (1.10) satisfies `InitOneSided` with an explicit bound `C₁`. -/
theorem InitBound110.toInitOneSided {K γ C₀ : ℝ} {τ₀ u₀ : ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hτ₀ : ContDiff ℝ 1 τ₀) (h : InitBound110 C₀ τ₀ u₀) :
    InitOneSided K γ C₀ (C₀ + Real.sqrt (K * γ) * C₀ ^ ((γ + 1) / 2) * C₀) τ₀ u₀ := by
  have hbound : ∀ x, |deriv (fun ξ ↦ phiFun K γ (τ₀ ξ)) x| ≤
      Real.sqrt (K * γ) * C₀ ^ ((γ + 1) / 2) * C₀ := by
    intro x
    have hτpos : 0 < τ₀ x := lt_trans (inv_pos.mpr h.pos_C₀) (h.inv_lt_τ₀ x)
    have hcomp : HasDerivAt (fun ξ ↦ phiFun K γ (τ₀ ξ))
        (-soundSpeed K γ (τ₀ x) * deriv τ₀ x) x :=
      (hasDerivAt_phiFun hγ hτpos).comp x (hτ₀.differentiable one_ne_zero x).hasDerivAt
    rw [hcomp.deriv, abs_mul, abs_neg, abs_of_pos (soundSpeed_pos hK hγ hτpos)]
    have hc : soundSpeed K γ (τ₀ x) ≤ Real.sqrt (K * γ) * C₀ ^ ((γ + 1) / 2) := by
      rw [soundSpeed_apply]
      gcongr
      have hle : (τ₀ x)⁻¹ ≤ C₀ := by
        rw [inv_le_comm₀ hτpos h.pos_C₀]
        exact (h.inv_lt_τ₀ x).le
      calc (τ₀ x) ^ (-(γ + 1) / 2) = ((τ₀ x)⁻¹) ^ ((γ + 1) / 2) := by
            rw [Real.inv_rpow hτpos.le, ← Real.rpow_neg hτpos.le]; congr 1; ring
        _ ≤ C₀ ^ ((γ + 1) / 2) := Real.rpow_le_rpow (inv_nonneg.mpr hτpos.le) hle (by linarith)
    exact mul_le_mul hc (h.abs_deriv_τ₀_le x) (abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h.pos_C₀.le _))
  exact
    { pos_C₀ := h.pos_C₀
      abs_u₀_le := h.abs_u₀_le
      inv_lt_τ₀ := h.inv_lt_τ₀
      τ₀_le := fun x ↦ (le_abs_self _).trans (h.abs_τ₀_le x)
      w_deriv_le := fun x ↦ by
        have h1 := (le_abs_self _).trans (h.abs_deriv_u₀_le x)
        have h2 := (le_abs_self _).trans (hbound x)
        linarith
      z_deriv_le := fun x ↦ by
        have h1 := (le_abs_self _).trans (h.abs_deriv_u₀_le x)
        have h2 := (neg_le_abs _).trans (hbound x)
        linarith }

end Papers.arxiv_2201_07957

end
