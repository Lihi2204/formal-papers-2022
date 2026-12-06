module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Michael Hopka, Devesh
   Upadhyay, Michiel Van Nieuwstadt, Gabor Orosz, "Virtual Rings on Highways: Traffic Control by
   Connected Automated Vehicles", arXiv:2204.11177 (v1), https://arxiv.org/abs/2204.11177, DOI:
   https://doi.org/10.1007/978-3-031-06780-8_16. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11177.TransferFunctions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Plant, String, and Ring Stability Analysis for Connected Automated Traffic

This module formalizes Section 4 (`\section{Stability of Traffic Flow}`) of Tamás G. Molnár,
Michael Hopka, Devesh Upadhyay, Michiel Van Nieuwstadt, and Gábor Orosz, *Virtual Rings on
Highways: Traffic Control by Connected Automated Vehicles* (`arXiv:2204.11177v1`).

## Main declarations

* `IsPlantStable`, `IsZeroPlantBoundary`, `IsHopfPlantBoundary`: left-half-plane root
  condition and real/Hopf stability boundaries.
* `IsStringStable`, `IsChainStringStable`, `IsStringBoundary`: frequency-domain `H_∞` string
  stability, combined plant-and-string stability, and wave-number boundary condition.
* `IsRingStable`, `IsRingHopfBoundary`: closed-ring characteristic root condition and Hopf
  boundary.
* `hvCharDenom`, `hvCharNumer`, `accCharDenom`, `accCharNumer`, `atcLinkDenom`, `atcFwdNumer`,
  `atcBwdNumer`, `atcClosedDenom`: cleared rational-exponential characteristic numerators and
  denominators for the OVM, ACC, and ATC models.
* `norm_eq_one_iff_exists_exp_neg_I_mul`, `isStringBoundary_iff_exists_waveNumber`: exact
  wave-number parameterization `K ∈ [0, 2π)` of the string stability boundary.
* `acc_plant_stability_decomp`, `acc_string_stability_iff`,
  `acc_headToTail_norm_tendsto_zero`, `acc_string_stable_eventually_of_uniform`,
  `acc_string_stable_eventually_of_local_quadratic`, `acc_string_unstable_limitation`,
  `homogeneous_ring_charEq_iff`, `homogeneous_ring_waveNumber_dense`: ACC and HV chain/ring
  stability relations, large-`N` asymptotic regimes, roots-of-unity quantization, and density.
* `atcClosedDenom_eq_mul_one_sub`, `atc_plant_stable_of_decomp`,
  `atc_plant_stable_necessity_false`, `atc_string_boundary_betaB_zero`: virtual-ring
  factorization for ATC closed-loop plant stability, proof of sufficiency, explicit
  counterexample proving necessity fails, and `β_B = 0` string-boundary reduction.

## Source correspondence

Formalizes `2021_IVSAMA_Molnar.tex`, Section 4 (lines 902–1108).

## Formalization Notes

1. **Ring Stability Zero-Mode Exclusion (Section 4.1.3)**: In `arXiv:2204.11177v1`, the
   displayed ring stability condition writes `G(s_ℓ) = 1 ⇒ Re(s_ℓ) < 0` while immediately noting
   that `G(0) = 1` holds automatically on a closed ring (the rigid-body zero mode) and treating
   `s = 0` as a boundary only when it becomes a double root. Accordingly, `IsRingStable G` excludes
   `s = 0` (`∀ s : ℂ, s ≠ 0 → G s = 1 → s.re < 0`) so that physical closed-ring head-to-tail
   transfer functions can satisfy `IsRingStable` non-vacuously (`accHeadToTailTF_ring_nonvacuous`),
   while coinciding with the unguarded condition whenever `G 0 ≠ 1` such as on virtual rings
   (`isRingStable_iff_forall_of_zero_ne_one`).
2. **Necessity in ATC Virtual-Ring Decomposition (Section 4.2)**: In `arXiv:2204.11177v1`, the
   paper writes the denominator factorization `D(G(s)) = D(T_B(s) Γ(s)) (1 - T_B(s) Γ(s))` and
   states that closed-loop ATC plant stability requires both open-loop plant stability
   (`D(T_B(s) Γ(s)) = 0 ⇒ Re(s) < 0`) and virtual-ring stability (`T_B(s) Γ(s) = 1 ⇒ Re(s) < 0`).
   While sufficiency (`atc_plant_stable_of_decomp`) holds, necessity fails because pole-zero
   cancellation between `D(T_B(s) Γ(s))` and `1 - T_B(s) Γ(s)` can leave `D_closed(s) ≠ 0` at an
   unstable root of `D_ATC(s) = 0`; an explicit positive-parameter counterexample (`atcCexSigma`,
   `atcCexKappa`, `atcCexBetaB`, `atcCexRoot`) is proved in `atc_plant_stable_necessity_false`.

All definitions and theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_11177

/-! ## Plant, string, and ring stability definitions -/

/-- Plant stability of a characteristic denominator `D`: all roots `D s = 0` lie strictly in the
open left half-plane `s.re < 0`. -/
def IsPlantStable (D : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, D s = 0 → s.re < 0

theorem isPlantStable_def :
    IsPlantStable = fun D ↦ ∀ s : ℂ, D s = 0 → s.re < 0 := by
  rfl

@[simp]
theorem isPlantStable_iff (D : ℂ → ℂ) :
    IsPlantStable D ↔ ∀ s : ℂ, D s = 0 → s.re < 0 := by
  rfl

/-- Zero-root (`s = 0`) plant stability boundary condition `D 0 = 0`. -/
def IsZeroPlantBoundary (D : ℂ → ℂ) : Prop :=
  D 0 = 0

theorem isZeroPlantBoundary_def :
    IsZeroPlantBoundary = fun D ↦ D 0 = 0 := by
  rfl

@[simp]
theorem isZeroPlantBoundary_iff (D : ℂ → ℂ) :
    IsZeroPlantBoundary D ↔ D 0 = 0 := by
  rfl

/-- Oscillatory (Hopf) plant stability boundary condition `0 < Ω` and `D (I * Ω) = 0`. -/
def IsHopfPlantBoundary (D : ℂ → ℂ) (Ω : ℝ) : Prop :=
  0 < Ω ∧ D (Complex.I * Ω) = 0

theorem isHopfPlantBoundary_def :
    IsHopfPlantBoundary = fun D Ω ↦ 0 < Ω ∧ D (Complex.I * Ω) = 0 := by
  rfl

@[simp]
theorem isHopfPlantBoundary_iff (D : ℂ → ℂ) (Ω : ℝ) :
    IsHopfPlantBoundary D Ω ↔ 0 < Ω ∧ D (Complex.I * Ω) = 0 := by
  rfl

/-- Frequency-domain `H_∞` string stability of a transfer function `G`: `‖G (I * ω)‖ < 1` for
all positive perturbation frequencies `ω > 0`. -/
def IsStringStable (G : ℂ → ℂ) : Prop :=
  ∀ ω : ℝ, 0 < ω → ‖G (Complex.I * ω)‖ < 1

theorem isStringStable_def :
    IsStringStable = fun G ↦ ∀ ω : ℝ, 0 < ω → ‖G (Complex.I * ω)‖ < 1 := by
  rfl

@[simp]
theorem isStringStable_iff (G : ℂ → ℂ) :
    IsStringStable G ↔ ∀ ω : ℝ, 0 < ω → ‖G (Complex.I * ω)‖ < 1 := by
  rfl

/-- Complete chain string stability requiring both plant stability of the characteristic
denominator `D` and the frequency-domain attenuation bound `IsStringStable G`. -/
def IsChainStringStable (D G : ℂ → ℂ) : Prop :=
  IsPlantStable D ∧ IsStringStable G

theorem isChainStringStable_def :
    IsChainStringStable = fun D G ↦ IsPlantStable D ∧ IsStringStable G := by
  rfl

@[simp]
theorem isChainStringStable_iff (D G : ℂ → ℂ) :
    IsChainStringStable D G ↔ IsPlantStable D ∧ IsStringStable G := by
  rfl

/-- String stability boundary at positive frequency `ω > 0`: `‖G (I * ω)‖ = 1`. -/
def IsStringBoundary (G : ℂ → ℂ) (ω : ℝ) : Prop :=
  0 < ω ∧ ‖G (Complex.I * ω)‖ = 1

theorem isStringBoundary_def :
    IsStringBoundary = fun G ω ↦ 0 < ω ∧ ‖G (Complex.I * ω)‖ = 1 := by
  rfl

@[simp]
theorem isStringBoundary_iff (G : ℂ → ℂ) (ω : ℝ) :
    IsStringBoundary G ω ↔ 0 < ω ∧ ‖G (Complex.I * ω)‖ = 1 := by
  rfl

/-- Ring stability of a head-to-tail transfer function `G`: all nonzero roots `s ≠ 0` of `G s = 1`
lie strictly in the open left half-plane `s.re < 0` (excluding the rigid-body zero mode `s = 0`,
where `G 0 = 1` holds automatically on physical closed rings). -/
def IsRingStable (G : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, s ≠ 0 → G s = 1 → s.re < 0

theorem isRingStable_def :
    IsRingStable = fun G ↦ ∀ s : ℂ, s ≠ 0 → G s = 1 → s.re < 0 := by
  rfl

@[simp]
theorem isRingStable_iff (G : ℂ → ℂ) :
    IsRingStable G ↔ ∀ s : ℂ, s ≠ 0 → G s = 1 → s.re < 0 := by
  rfl

/-- Oscillatory ring stability boundary at positive frequency `ω > 0`: `G (I * ω) = 1`. -/
def IsRingHopfBoundary (G : ℂ → ℂ) (ω : ℝ) : Prop :=
  0 < ω ∧ G (Complex.I * ω) = 1

theorem isRingHopfBoundary_def :
    IsRingHopfBoundary = fun G ω ↦ 0 < ω ∧ G (Complex.I * ω) = 1 := by
  rfl

@[simp]
theorem isRingHopfBoundary_iff (G : ℂ → ℂ) (ω : ℝ) :
    IsRingHopfBoundary G ω ↔ 0 < ω ∧ G (Complex.I * ω) = 1 := by
  rfl

/-- Plant stability rules out a zero characteristic root `s = 0`. -/
theorem isPlantStable_not_zeroPlantBoundary {D : ℂ → ℂ} (hD : IsPlantStable D) :
    ¬ IsZeroPlantBoundary D := by
  intro hZero
  have hRe : (0 : ℂ).re < 0 :=
    (isPlantStable_iff D).mp hD 0 ((isZeroPlantBoundary_iff D).mp hZero)
  simp at hRe

/-- Plant stability rules out any purely imaginary characteristic root `s = I * Ω` (`Ω > 0`). -/
theorem isPlantStable_not_hopfPlantBoundary {D : ℂ → ℂ} (hD : IsPlantStable D) (Ω : ℝ) :
    ¬ IsHopfPlantBoundary D Ω := by
  intro hHopf
  obtain ⟨_, hRoot⟩ := (isHopfPlantBoundary_iff D Ω).mp hHopf
  have hRe : (Complex.I * (Ω : ℂ)).re < 0 := (isPlantStable_iff D).mp hD _ hRoot
  simp at hRe

/-- Ring stability rules out any purely imaginary root `G (I * ω) = 1` with `ω > 0`. -/
theorem isRingStable_not_ringHopfBoundary {G : ℂ → ℂ} (hG : IsRingStable G) (ω : ℝ) :
    ¬ IsRingHopfBoundary G ω := by
  intro hRing
  obtain ⟨hω, hOne⟩ := (isRingHopfBoundary_iff G ω).mp hRing
  have hNe : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne')
  have hRe : (Complex.I * (ω : ℂ)).re < 0 := (isRingStable_iff G).mp hG _ hNe hOne
  simp at hRe

/-- When `G 0 ≠ 1` (as for the virtual-ring loop transfer function `T_B(s) Γ(s)` where
`T_B(0) = 0`), `IsRingStable G` is equivalent to the unguarded condition
`∀ s : ℂ, G s = 1 → s.re < 0`. -/
theorem isRingStable_iff_forall_of_zero_ne_one {G : ℂ → ℂ} (h0 : G 0 ≠ 1) :
    IsRingStable G ↔ ∀ s : ℂ, G s = 1 → s.re < 0 := by
  constructor
  · intro h s hs
    by_cases hs0 : s = 0
    · subst hs0; exact absurd hs h0
    · exact h s hs0 hs
  · intro h s _ hs
    exact h s hs

/-- Any physical closed-ring transfer function satisfying `G 0 = 1` violates the unguarded
condition `∀ s : ℂ, G s = 1 → s.re < 0` at the rigid-body zero mode `s = 0`. -/
theorem not_forall_ring_eq_one_re_lt_zero_of_zero {G : ℂ → ℂ} (h0 : G 0 = 1) :
    ¬ (∀ s : ℂ, G s = 1 → s.re < 0) := by
  intro h
  have hRe : (0 : ℂ).re < 0 := h 0 h0
  simp at hRe

/-- For conjugate-symmetric characteristic denominators `D (star s) = star (D s)`, a Hopf
boundary root `s = I * Ω` is accompanied by its conjugate root `s = -(I * Ω)`. -/
theorem isHopfPlantBoundary_neg_I_mul {D : ℂ → ℂ}
    (hConj : ∀ s : ℂ, D (star s) = star (D s)) {Ω : ℝ} (hHopf : IsHopfPlantBoundary D Ω) :
    D (-(Complex.I * Ω)) = 0 := by
  obtain ⟨_, hRoot⟩ := (isHopfPlantBoundary_iff D Ω).mp hHopf
  have hStar : star (Complex.I * (Ω : ℂ)) = -(Complex.I * (Ω : ℂ)) := by
    simp [mul_comm]
  calc
    D (-(Complex.I * (Ω : ℂ))) = D (star (Complex.I * (Ω : ℂ))) := by rw [hStar]
    _ = star (D (Complex.I * (Ω : ℂ))) := hConj _
    _ = 0 := by rw [hRoot, star_zero]

/-! ## Explicit cleared characteristic numerators and denominators -/

/-- Cleared OVM human-driver characteristic denominator
`D_H(s) = s^2 e^{s τ} + (α_H + β_H) s + α_H κ_H`. -/
noncomputable def hvCharDenom (αH βH κH τ : ℝ) (s : ℂ) : ℂ :=
  s ^ 2 * Complex.exp (s * τ) + (αH + βH) * s + αH * κH

theorem hvCharDenom_def :
    hvCharDenom = fun (αH βH κH τ : ℝ) (s : ℂ) ↦
      s ^ 2 * Complex.exp (s * τ) + (αH + βH) * s + αH * κH := by
  rfl

@[simp]
theorem hvCharDenom_apply (αH βH κH τ : ℝ) (s : ℂ) :
    hvCharDenom αH βH κH τ s =
      s ^ 2 * Complex.exp (s * τ) + (αH + βH) * s + αH * κH := by
  rfl

/-- OVM human-driver link transfer numerator `N_H(s) = β_H s + α_H κ_H`. -/
def hvCharNumer (βH αH κH : ℝ) (s : ℂ) : ℂ :=
  βH * s + αH * κH

theorem hvCharNumer_def :
    hvCharNumer = fun (βH αH κH : ℝ) (s : ℂ) ↦ (βH : ℂ) * s + (αH : ℂ) * κH := by
  rfl

@[simp]
theorem hvCharNumer_apply (βH αH κH : ℝ) (s : ℂ) :
    hvCharNumer βH αH κH s = βH * s + αH * κH := by
  rfl

/-- Cleared ACC characteristic denominator `D(s) = s^2 e^{s σ} + (α + β) s + α κ`. -/
noncomputable def accCharDenom (α β κ σ : ℝ) (s : ℂ) : ℂ :=
  s ^ 2 * Complex.exp (s * σ) + (α + β) * s + α * κ

theorem accCharDenom_def :
    accCharDenom = fun (α β κ σ : ℝ) (s : ℂ) ↦
      s ^ 2 * Complex.exp (s * σ) + (α + β) * s + α * κ := by
  rfl

@[simp]
theorem accCharDenom_apply (α β κ σ : ℝ) (s : ℂ) :
    accCharDenom α β κ σ s =
      s ^ 2 * Complex.exp (s * σ) + (α + β) * s + α * κ := by
  rfl

/-- ACC link transfer numerator `N(s) = β s + α κ`. -/
def accCharNumer (β α κ : ℝ) (s : ℂ) : ℂ :=
  β * s + α * κ

theorem accCharNumer_def :
    accCharNumer = fun (β α κ : ℝ) (s : ℂ) ↦ (β : ℂ) * s + (α : ℂ) * κ := by
  rfl

@[simp]
theorem accCharNumer_apply (β α κ : ℝ) (s : ℂ) :
    accCharNumer β α κ s = β * s + α * κ := by
  rfl

/-- Cleared ATC open-loop link denominator `D_ATC(s) = s^2 e^{s σ} + (α + β + β_B) s + α κ`. -/
noncomputable def atcLinkDenom (α β βB κ σ : ℝ) (s : ℂ) : ℂ :=
  s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ

theorem atcLinkDenom_def :
    atcLinkDenom = fun (α β βB κ σ : ℝ) (s : ℂ) ↦
      s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ := by
  rfl

@[simp]
theorem atcLinkDenom_apply (α β βB κ σ : ℝ) (s : ℂ) :
    atcLinkDenom α β βB κ σ s =
      s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ := by
  rfl

/-- Forward ATC link transfer numerator `N_F(s) = β s + α κ`. -/
def atcFwdNumer (β α κ : ℝ) (s : ℂ) : ℂ :=
  β * s + α * κ

theorem atcFwdNumer_def :
    atcFwdNumer = fun (β α κ : ℝ) (s : ℂ) ↦ (β : ℂ) * s + (α : ℂ) * κ := by
  rfl

@[simp]
theorem atcFwdNumer_apply (β α κ : ℝ) (s : ℂ) :
    atcFwdNumer β α κ s = β * s + α * κ := by
  rfl

/-- Backward ATC link transfer numerator `N_B(s) = β_B s`. -/
def atcBwdNumer (βB : ℝ) (s : ℂ) : ℂ :=
  βB * s

theorem atcBwdNumer_def :
    atcBwdNumer = fun (βB : ℝ) (s : ℂ) ↦ (βB : ℂ) * s := by
  rfl

@[simp]
theorem atcBwdNumer_apply (βB : ℝ) (s : ℂ) :
    atcBwdNumer βB s = βB * s := by
  rfl

/-- Cleared closed-loop ATC head-to-tail characteristic denominator
`D_ATC(s) D_H(s)^N - N_B(s) N_H(s)^N`. -/
noncomputable def atcClosedDenom (α β βB κ σ αH βH κH τ : ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  atcLinkDenom α β βB κ σ s * hvCharDenom αH βH κH τ s ^ N -
    atcBwdNumer βB s * hvCharNumer βH αH κH s ^ N

theorem atcClosedDenom_def :
    atcClosedDenom = fun α β βB κ σ αH βH κH τ N s ↦
      atcLinkDenom α β βB κ σ s * hvCharDenom αH βH κH τ s ^ N -
        atcBwdNumer βB s * hvCharNumer βH αH κH s ^ N := by
  rfl

@[simp]
theorem atcClosedDenom_apply (α β βB κ σ αH βH κH τ : ℝ) (N : ℕ) (s : ℂ) :
    atcClosedDenom α β βB κ σ αH βH κH τ N s =
      atcLinkDenom α β βB κ σ s * hvCharDenom αH βH κH τ s ^ N -
        atcBwdNumer βB s * hvCharNumer βH αH κH s ^ N := by
  rfl

/-- Conjugation symmetry of `hvCharDenom` for real parameters. -/
theorem hvCharDenom_conj (αH βH κH τ : ℝ) (s : ℂ) :
    hvCharDenom αH βH κH τ (star s) = star (hvCharDenom αH βH κH τ s) := by
  rw [hvCharDenom_apply, hvCharDenom_apply]
  change (starRingEnd ℂ s) ^ 2 * Complex.exp ((starRingEnd ℂ s) * τ) +
      (αH + βH) * (starRingEnd ℂ s) + αH * κH =
    starRingEnd ℂ (s ^ 2 * Complex.exp (s * τ) + (αH + βH) * s + αH * κH)
  simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]

/-- Conjugation symmetry of `accCharDenom` for real parameters. -/
theorem accCharDenom_conj (α β κ σ : ℝ) (s : ℂ) :
    accCharDenom α β κ σ (star s) = star (accCharDenom α β κ σ s) := by
  rw [accCharDenom_apply, accCharDenom_apply]
  change (starRingEnd ℂ s) ^ 2 * Complex.exp ((starRingEnd ℂ s) * σ) +
      (α + β) * (starRingEnd ℂ s) + α * κ =
    starRingEnd ℂ (s ^ 2 * Complex.exp (s * σ) + (α + β) * s + α * κ)
  simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]

/-- Conjugation symmetry of `atcLinkDenom` for real parameters. -/
theorem atcLinkDenom_conj (α β βB κ σ : ℝ) (s : ℂ) :
    atcLinkDenom α β βB κ σ (star s) = star (atcLinkDenom α β βB κ σ s) := by
  rw [atcLinkDenom_apply, atcLinkDenom_apply]
  change (starRingEnd ℂ s) ^ 2 * Complex.exp ((starRingEnd ℂ s) * σ) +
      (α + β + βB) * (starRingEnd ℂ s) + α * κ =
    starRingEnd ℂ (s ^ 2 * Complex.exp (s * σ) + (α + β + βB) * s + α * κ)
  simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]

/-- Conjugation symmetry of `atcClosedDenom` for real parameters. -/
theorem atcClosedDenom_conj (α β βB κ σ αH βH κH τ : ℝ) (N : ℕ) (s : ℂ) :
    atcClosedDenom α β βB κ σ αH βH κH τ N (star s) =
      star (atcClosedDenom α β βB κ σ αH βH κH τ N s) := by
  rw [atcClosedDenom_apply, atcClosedDenom_apply, atcLinkDenom_conj, hvCharDenom_conj]
  change (starRingEnd ℂ (atcLinkDenom α β βB κ σ s)) *
        (starRingEnd ℂ (hvCharDenom αH βH κH τ s)) ^ N -
      (βB * starRingEnd ℂ s) * (βH * starRingEnd ℂ s + αH * κH) ^ N =
    starRingEnd ℂ
      (atcLinkDenom α β βB κ σ s * hvCharDenom αH βH κH τ s ^ N -
        (βB * s) * (βH * s + αH * κH) ^ N)
  simp only [map_sub, map_add, map_mul, map_pow, Complex.conj_ofReal]

/-- `hvLinkTF` as the ratio `hvCharNumer / hvCharDenom`. -/
theorem hvLinkTF_eq_div (αH βH κH τ : ℝ) (s : ℂ) :
    hvLinkTF αH βH κH τ s = hvCharNumer βH αH κH s / hvCharDenom αH βH κH τ s := by
  rw [hvLinkTF_apply, hvCharNumer_apply, hvCharDenom_apply]

/-- `accLinkTF` as the ratio `accCharNumer / accCharDenom`. -/
theorem accLinkTF_eq_div (α β κ σ : ℝ) (s : ℂ) :
    accLinkTF α β κ σ s = accCharNumer β α κ s / accCharDenom α β κ σ s := by
  rw [accLinkTF_apply, accCharNumer_apply, accCharDenom_apply]

/-- `atcFwdLinkTF` as the ratio `atcFwdNumer / atcLinkDenom`. -/
theorem atcFwdLinkTF_eq_div (α β βB κ σ : ℝ) (s : ℂ) :
    atcFwdLinkTF α β βB κ σ s = atcFwdNumer β α κ s / atcLinkDenom α β βB κ σ s := by
  rw [atcFwdLinkTF_apply, atcFwdNumer_apply, atcLinkDenom_apply]

/-- `atcBwdLinkTF` as the ratio `atcBwdNumer / atcLinkDenom`. -/
theorem atcBwdLinkTF_eq_div (α β βB κ σ : ℝ) (s : ℂ) :
    atcBwdLinkTF α β βB κ σ s = atcBwdNumer βB s / atcLinkDenom α β βB κ σ s := by
  rw [atcBwdLinkTF_apply, atcBwdNumer_apply, atcLinkDenom_apply]

/-- Exact cleared numerator-over-denominator representation of the ACC-plus-HV head-to-tail
transfer function. -/
theorem accHeadToTailTF_hv_eq_div (α β κ σ αH βH κH τ : ℝ) (N : ℕ) (s : ℂ) :
    accHeadToTailTF (accLinkTF α β κ σ) (hvChainTF (hvLinkTF αH βH κH τ) N) s =
      (accCharNumer β α κ s * hvCharNumer βH αH κH s ^ N) /
        (accCharDenom α β κ σ s * hvCharDenom αH βH κH τ s ^ N) := by
  rw [accHeadToTailTF_apply, hvChainTF_apply, accLinkTF_eq_div, hvLinkTF_eq_div, div_pow,
    div_mul_div_comm]

/-- Exact cleared numerator-over-denominator representation of the ATC-plus-HV head-to-tail
transfer function off the zeros of `atcLinkDenom * hvCharDenom ^ N`. -/
theorem atcHeadToTailTF_hv_eq_div (α β βB κ σ αH βH κH τ : ℝ) (N : ℕ) (s : ℂ)
    (hDen : atcLinkDenom α β βB κ σ s * hvCharDenom αH βH κH τ s ^ N ≠ 0) :
    atcHeadToTailTF (atcFwdLinkTF α β βB κ σ) (atcBwdLinkTF α β βB κ σ)
        (hvChainTF (hvLinkTF αH βH κH τ) N) s =
      (atcFwdNumer β α κ s * hvCharNumer βH αH κH s ^ N) /
        atcClosedDenom α β βB κ σ αH βH κH τ N s := by
  rw [atcHeadToTailTF_apply, hvChainTF_apply, atcFwdLinkTF_eq_div, atcBwdLinkTF_eq_div,
    hvLinkTF_eq_div, div_pow, div_mul_div_comm, div_mul_div_comm, one_sub_div hDen,
    atcClosedDenom_apply, div_div_div_cancel_right₀ hDen]

/-- Additive relation between `atcLinkDenom` and `accCharDenom`. -/
theorem atcLinkDenom_eq_accCharDenom_add (α β βB κ σ : ℝ) (s : ℂ) :
    atcLinkDenom α β βB κ σ s = accCharDenom α β κ σ s + βB * s := by
  simp only [atcLinkDenom_apply, accCharDenom_apply]
  ring

/-- When `β_B = 0`, `atcLinkDenom` reduces to `accCharDenom`. -/
theorem atcLinkDenom_betaB_zero (α β κ σ : ℝ) (s : ℂ) :
    atcLinkDenom α β 0 κ σ s = accCharDenom α β κ σ s := by
  simp

/-- When `β_B = 0`, `atcClosedDenom` reduces to `accCharDenom * hvCharDenom ^ N`. -/
theorem atcClosedDenom_betaB_zero (α β κ σ αH βH κH τ : ℝ) (N : ℕ) (s : ℂ) :
    atcClosedDenom α β 0 κ σ αH βH κH τ N s =
      accCharDenom α β κ σ s * hvCharDenom αH βH κH τ s ^ N := by
  simp [atcClosedDenom_apply]

/-- At `s = 0`, `hvLinkTF` automatically equals `1` whenever `α_H * κ_H ≠ 0`. -/
theorem hvLinkTF_zero {αH κH : ℝ} (hNe : αH * κH ≠ 0) (βH τ : ℝ) :
    hvLinkTF αH βH κH τ 0 = 1 := by
  rw [hvLinkTF_apply]
  have hC : (αH : ℂ) * (κH : ℂ) ≠ 0 := by exact_mod_cast hNe
  simp [div_self hC]

/-- At `s = 0`, `accLinkTF` automatically equals `1` whenever `α * κ ≠ 0`. -/
theorem accLinkTF_zero {α κ : ℝ} (hNe : α * κ ≠ 0) (β σ : ℝ) :
    accLinkTF α β κ σ 0 = 1 := by
  rw [accLinkTF_apply]
  have hC : (α : ℂ) * (κ : ℂ) ≠ 0 := by exact_mod_cast hNe
  simp [div_self hC]

/-- At `s = 0`, `atcFwdLinkTF` automatically equals `1` whenever `α * κ ≠ 0`. -/
theorem atcFwdLinkTF_zero {α κ : ℝ} (hNe : α * κ ≠ 0) (β βB σ : ℝ) :
    atcFwdLinkTF α β βB κ σ 0 = 1 := by
  rw [atcFwdLinkTF_apply]
  have hC : (α : ℂ) * (κ : ℂ) ≠ 0 := by exact_mod_cast hNe
  simp [div_self hC]

/-- At `s = 0`, `atcBwdLinkTF` automatically vanishes. -/
theorem atcBwdLinkTF_zero (α β βB κ σ : ℝ) :
    atcBwdLinkTF α β βB κ σ 0 = 0 := by
  simp [atcBwdLinkTF_apply]

/-- If `T 0 = 1` and `Γ 0 = 1`, then `accHeadToTailTF T Γ 0 = 1` (so `s = 0` is always a root
of the ring characteristic equation `G s = 1`). -/
theorem accHeadToTailTF_zero_of {T Γ : ℂ → ℂ} (hT : T 0 = 1) (hΓ : Γ 0 = 1) :
    accHeadToTailTF T Γ 0 = 1 := by
  simp [accHeadToTailTF_apply, hT, hΓ]

/-- If `T_F 0 = 1`, `T_B 0 = 0`, and `Γ 0 = 1`, then `atcHeadToTailTF T_F T_B Γ 0 = 1`. -/
theorem atcHeadToTailTF_zero_of {TF TB Γ : ℂ → ℂ}
    (hTF : TF 0 = 1) (hTB : TB 0 = 0) (hΓ : Γ 0 = 1) :
    atcHeadToTailTF TF TB Γ 0 = 1 := by
  simp [atcHeadToTailTF_apply, hTF, hTB, hΓ]

/-- Non-vacuity witness for `IsRingStable` on a physical closed ring (`N = 1`, `α = β = κ = 1`,
`σ = 0`, `α_H = β_H = κ_H = 1`, `τ = 0`): `G 0 = 1` holds at the rigid-body zero mode while every
nonzero root of `G s = 1` lies strictly in the open left half-plane (`s = -2`). -/
theorem accHeadToTailTF_ring_nonvacuous :
    let G := accHeadToTailTF (accLinkTF 1 1 1 0) (hvChainTF (hvLinkTF 1 1 1 0) 1)
    G 0 = 1 ∧ IsRingStable G := by
  dsimp only
  refine ⟨?_, ?_⟩
  · refine accHeadToTailTF_zero_of (accLinkTF_zero (by norm_num) 1 0) ?_
    simp [hvChainTF_apply]
  · intro s hs0 hs
    have hDen :
        s ^ 2 * Complex.exp (s * ((0 : ℝ) : ℂ)) + (((1 : ℝ) : ℂ) + (1 : ℝ)) * s +
            ((1 : ℝ) : ℂ) * (1 : ℝ) =
          (s + 1) ^ 2 := by
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_one]
      ring
    have hNum : ((1 : ℝ) : ℂ) * s + ((1 : ℝ) : ℂ) * (1 : ℝ) = s + 1 := by
      simp only [Complex.ofReal_one, one_mul]
    have hs' : ((s + 1) / (s + 1) ^ 2) * ((s + 1) / (s + 1) ^ 2) = 1 := by
      simpa only [accHeadToTailTF_apply, hvChainTF_apply, pow_one, accLinkTF_apply,
        hvLinkTF_apply, hDen, hNum] using hs
    have hs1 : s + 1 ≠ 0 := by
      intro h0
      simp [h0] at hs'
    have hSimp : (s + 1) / (s + 1) ^ 2 = (s + 1)⁻¹ := by
      rw [sq, div_mul_cancel_left₀ hs1]
    have hInv : ((s + 1) ^ 2)⁻¹ = 1 := by
      rw [sq, mul_inv, ← hSimp]
      exact hs'
    have hEq : (s + 1) ^ 2 = 1 := inv_eq_one.mp hInv
    have hFact : s * (s + 2) = 0 := by
      calc
        s * (s + 2) = (s + 1) ^ 2 - 1 := by ring
        _ = 1 - 1 := by rw [hEq]
        _ = 0 := sub_self 1
    rcases mul_eq_zero.mp hFact with rfl | hs2
    · exact absurd rfl hs0
    · have hsVal : s = -2 := eq_neg_of_add_eq_zero_left hs2
      rw [hsVal]
      norm_num

/-! ## Wave-number characterization of the string stability boundary -/

/-- A complex number has unit modulus if and only if it equals `exp (-I * K)` for some wave
number `K ∈ [0, 2π)`. -/
theorem norm_eq_one_iff_exists_exp_neg_I_mul (z : ℂ) :
    ‖z‖ = 1 ↔ ∃ K ∈ Set.Ico (0 : ℝ) (2 * Real.pi), z = Complex.exp (-Complex.I * K) := by
  constructor
  · intro hz
    have hPolar : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      simpa [hz] using h
    by_cases hArg : Complex.arg z ≤ 0
    · refine ⟨-Complex.arg z, ⟨neg_nonneg.mpr hArg, ?_⟩, ?_⟩
      · have hLow : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
        linarith [Real.pi_pos]
      · nth_rw 1 [← hPolar]
        congr 1
        push_cast
        ring
    · have hPos : 0 < Complex.arg z := lt_of_not_ge hArg
      have hLe : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
      refine ⟨2 * Real.pi - Complex.arg z, ⟨by linarith, by linarith⟩, ?_⟩
      have hPer :
          Complex.exp (-Complex.I * ((2 * Real.pi - Complex.arg z : ℝ) : ℂ)) =
            Complex.exp ((Complex.arg z : ℂ) * Complex.I - 2 * Real.pi * Complex.I) := by
        congr 1
        push_cast
        ring
      rw [hPer, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, hPolar]
  · rintro ⟨K, _, rfl⟩
    have hRe : (-Complex.I * (K : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hRe, Real.exp_zero]

/-- String stability boundary equivalence in terms of wave numbers `K ∈ [0, 2π)`:
`IsStringBoundary G ω ↔ 0 < ω ∧ ∃ K ∈ [0, 2π), G (I * ω) = exp (-I * K)`. -/
theorem isStringBoundary_iff_exists_waveNumber (G : ℂ → ℂ) (ω : ℝ) :
    IsStringBoundary G ω ↔
      0 < ω ∧
        ∃ K ∈ Set.Ico (0 : ℝ) (2 * Real.pi), G (Complex.I * ω) = Complex.exp (-Complex.I * K) :=
  and_congr_right fun _ ↦ norm_eq_one_iff_exists_exp_neg_I_mul (G (Complex.I * ω))

/-! ## ACC and HV plant, string, and ring stability relationships -/

/-- Plant stability decomposition for ACC with a following vehicle chain: the factored
characteristic denominator `D_T(s) D_Γ(s)` is plant stable if and only if both `D_T` and `D_Γ`
are individually plant stable. -/
theorem acc_plant_stability_decomp (DT DΓ : ℂ → ℂ) :
    IsPlantStable (fun s ↦ DT s * DΓ s) ↔ IsPlantStable DT ∧ IsPlantStable DΓ := by
  simp only [isPlantStable_iff, mul_eq_zero]
  constructor
  · intro h
    refine ⟨fun s hs ↦ h s (Or.inl hs), fun s hs ↦ h s (Or.inr hs)⟩
  · rintro ⟨hT, hΓ⟩ s (hs | hs)
    · exact hT s hs
    · exact hΓ s hs

/-- Plant stability of a positive power `D(s)^N` (`1 ≤ N`) is equivalent to plant stability
of `D`. -/
theorem isPlantStable_pow_iff (D : ℂ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    IsPlantStable (fun s ↦ D s ^ N) ↔ IsPlantStable D := by
  have hNe : N ≠ 0 := Nat.pos_iff_ne_zero.mp hN
  simp only [isPlantStable_iff, pow_eq_zero_iff hNe]

/-- Explicit OVM/ACC plant stability decomposition for `N ≥ 1` human drivers. -/
theorem acc_hv_plant_stability_decomp (α β κ σ αH βH κH τ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    IsPlantStable (fun s ↦ accCharDenom α β κ σ s * hvCharDenom αH βH κH τ s ^ N) ↔
      IsPlantStable (accCharDenom α β κ σ) ∧ IsPlantStable (hvCharDenom αH βH κH τ) := by
  rw [acc_plant_stability_decomp, isPlantStable_pow_iff _ hN]

/-- ACC head-to-tail string stability condition in product-magnitude form:
`‖T(iω)‖ * ‖Γ(iω)‖ < 1` for all `ω > 0`. -/
theorem acc_string_stability_iff (T Γ : ℂ → ℂ) :
    IsStringStable (accHeadToTailTF T Γ) ↔
      ∀ ω : ℝ, 0 < ω → ‖T (Complex.I * ω)‖ * ‖Γ (Complex.I * ω)‖ < 1 := by
  simp only [isStringStable_iff, accHeadToTailTF_apply, norm_mul]

/-- Homogeneous HV-chain specialization of `acc_string_stability_iff`. -/
theorem acc_string_stability_hvChain_iff (T TH : ℂ → ℂ) (N : ℕ) :
    IsStringStable (accHeadToTailTF T (hvChainTF TH N)) ↔
      ∀ ω : ℝ, 0 < ω → ‖T (Complex.I * ω)‖ * ‖TH (Complex.I * ω)‖ ^ N < 1 := by
  simp only [isStringStable_iff, accHeadToTailTF_apply, hvChainTF_apply, norm_mul, norm_pow]

/-- When `N = 0` (no human-driven traffic behind the ACC vehicle), the string stability boundary
reduces directly to that of the single ACC link transfer function `T`. -/
theorem acc_string_zero_vehicles_boundary (T TH : ℂ → ℂ) (ω K : ℝ) :
    accHeadToTailTF T (hvChainTF TH 0) (Complex.I * ω) = Complex.exp (-Complex.I * K) ↔
      T (Complex.I * ω) = Complex.exp (-Complex.I * K) := by
  rw [accHeadToTailTF_zero_vehicles]

/-- When `N = 0`, `IsStringBoundary (accHeadToTailTF T (hvChainTF TH 0)) ω` reduces to
`IsStringBoundary T ω`. -/
theorem acc_isStringBoundary_zero_vehicles (T TH : ℂ → ℂ) (ω : ℝ) :
    IsStringBoundary (accHeadToTailTF T (hvChainTF TH 0)) ω ↔ IsStringBoundary T ω := by
  simp only [isStringBoundary_iff, accHeadToTailTF_zero_vehicles]

/-- Pointwise asymptotic `N → ∞` limit for string-stable human drivers (`‖T_H(iω)‖ < 1`): the
head-to-tail magnitude `‖G_ACC(iω)‖` tends to `0` as `N → ∞`. -/
theorem acc_headToTail_norm_tendsto_zero (T TH : ℂ → ℂ) (ω : ℝ)
    (hStable : ‖TH (Complex.I * ω)‖ < 1) :
    Filter.Tendsto (fun N ↦ ‖accHeadToTailTF T (hvChainTF TH N) (Complex.I * ω)‖)
      Filter.atTop (nhds 0) := by
  have hPow :
      Filter.Tendsto (fun N ↦ ‖TH (Complex.I * ω)‖ ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hStable
  simpa [accHeadToTailTF_apply, hvChainTF_apply, norm_mul, norm_pow] using
    hPow.const_mul ‖T (Complex.I * ω)‖

/-- Pointwise consequence of `acc_headToTail_norm_tendsto_zero`: at any frequency `ω` with
`‖T_H(iω)‖ < 1`, the head-to-tail response satisfies `‖G_ACC(iω)‖ < 1` for all sufficiently
large chain lengths `N`. -/
theorem acc_headToTail_eventually_norm_lt_one (T TH : ℂ → ℂ) (ω : ℝ)
    (hStable : ‖TH (Complex.I * ω)‖ < 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ‖accHeadToTailTF T (hvChainTF TH N) (Complex.I * ω)‖ < 1 := by
  have hLim := acc_headToTail_norm_tendsto_zero T TH ω hStable
  exact Filter.eventually_atTop.mp (hLim.eventually (Iio_mem_nhds one_pos))

/-- Uniform `N → ∞` string stabilization when `T(iω)` is uniformly bounded on `(0, ∞)` and
`‖T_H(iω)‖ ≤ r < 1` uniformly on `(0, ∞)`. -/
theorem acc_string_stable_eventually_of_uniform (T TH : ℂ → ℂ)
    (hTBound : ∃ M : ℝ, ∀ ω : ℝ, 0 < ω → ‖T (Complex.I * ω)‖ ≤ M)
    (hTHBound : ∃ r : ℝ, r < 1 ∧ ∀ ω : ℝ, 0 < ω → ‖TH (Complex.I * ω)‖ ≤ r) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, IsStringStable (accHeadToTailTF T (hvChainTF TH N)) := by
  obtain ⟨M, hM⟩ := hTBound
  obtain ⟨r, hrLt, hrBound⟩ := hTHBound
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 one_pos)
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) (hrBound 1 one_pos)
  have hTend : Filter.Tendsto (fun N : ℕ ↦ M * r ^ N) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hrLt).const_mul M
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hTend.eventually (Iio_mem_nhds one_pos))
  refine ⟨N₀, fun N hN ↦ (acc_string_stability_hvChain_iff T TH N).mpr fun ω hω ↦ ?_⟩
  have hProd :
      ‖T (Complex.I * ω)‖ * ‖TH (Complex.I * ω)‖ ^ N ≤ M * r ^ N :=
    mul_le_mul (hM ω hω) (pow_le_pow_left₀ (norm_nonneg _) (hrBound ω hω) N)
      (pow_nonneg (norm_nonneg _) N) hM0
  exact lt_of_le_of_lt hProd (hN₀ N hN)

/-- Realistic `N → ∞` string stabilization accounting for the DC limit `‖T_H(0)‖ = 1`: if `T_H`
has a quadratic attenuation margin `‖T_H(iω)‖ ≤ 1 - c ω^2` near `ω = 0` and uniform margin
`‖T_H(iω)‖ ≤ r < 1` on `[δ, ∞)`, while `‖T(iω)‖ ≤ 1 + C ω^2` near `0` and `‖T(iω)‖ ≤ M` on
`[δ, ∞)`, then the ACC-plus-HV chain is string stable for all sufficiently large `N`. -/
theorem acc_string_stable_eventually_of_local_quadratic (T TH : ℂ → ℂ)
    {δ c C r M : ℝ} (_hδ : 0 < δ) (hc : 0 < c) (hC : 0 ≤ C) (hr : r < 1) (hM : 0 ≤ M)
    (hTLocal : ∀ ω : ℝ, 0 < ω → ω < δ → ‖T (Complex.I * ω)‖ ≤ 1 + C * ω ^ 2)
    (hTHLocal : ∀ ω : ℝ, 0 < ω → ω < δ → ‖TH (Complex.I * ω)‖ ≤ 1 - c * ω ^ 2)
    (hTTail : ∀ ω : ℝ, δ ≤ ω → ‖T (Complex.I * ω)‖ ≤ M)
    (hTHTail : ∀ ω : ℝ, δ ≤ ω → ‖TH (Complex.I * ω)‖ ≤ r) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, IsStringStable (accHeadToTailTF T (hvChainTF TH N)) := by
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) (hTHTail δ le_rfl)
  have hTend : Filter.Tendsto (fun N : ℕ ↦ M * r ^ N) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul M
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hTend.eventually (Iio_mem_nhds one_pos))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (C / c)
  refine ⟨max N₁ N₂, fun N hN ↦ (acc_string_stability_hvChain_iff T TH N).mpr fun ω hω ↦ ?_⟩
  by_cases hSmall : ω < δ
  · have hBaseNonneg : 0 ≤ 1 - c * ω ^ 2 :=
      le_trans (norm_nonneg _) (hTHLocal ω hω hSmall)
    have hxNonneg : 0 ≤ c * ω ^ 2 := mul_nonneg hc.le (sq_nonneg ω)
    have hOneAddPos : 0 < 1 + c * ω ^ 2 := by linarith
    have hInvLe : 1 - c * ω ^ 2 ≤ (1 + c * ω ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ hOneAddPos]
      nlinarith [sq_nonneg (c * ω ^ 2)]
    have hBern : 1 + (N : ℝ) * (c * ω ^ 2) ≤ (1 + c * ω ^ 2) ^ N := by
      simpa [add_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ c * ω ^ 2) N
    have hDenPos : 0 < 1 + (N : ℝ) * (c * ω ^ 2) := by
      linarith [mul_nonneg (Nat.cast_nonneg N) hxNonneg]
    have hPowLe : ‖TH (Complex.I * ω)‖ ^ N ≤ (1 + (N : ℝ) * (c * ω ^ 2))⁻¹ := by
      calc
        ‖TH (Complex.I * ω)‖ ^ N ≤ (1 - c * ω ^ 2) ^ N :=
          pow_le_pow_left₀ (norm_nonneg _) (hTHLocal ω hω hSmall) N
        _ ≤ ((1 + c * ω ^ 2)⁻¹) ^ N := pow_le_pow_left₀ hBaseNonneg hInvLe N
        _ = ((1 + c * ω ^ 2) ^ N)⁻¹ := by rw [inv_pow]
        _ ≤ (1 + (N : ℝ) * (c * ω ^ 2))⁻¹ := by gcongr
    have hC_lt : C < (N : ℝ) * c := by
      have hN₂_lt : C / c < (N : ℝ) :=
        lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hN))
      exact (div_lt_iff₀ hc).mp hN₂_lt
    have hFracLt : (1 + C * ω ^ 2) / (1 + (N : ℝ) * (c * ω ^ 2)) < 1 := by
      rw [div_lt_one hDenPos]
      nlinarith [sq_pos_of_pos hω]
    have hProdLe :
        ‖T (Complex.I * ω)‖ * ‖TH (Complex.I * ω)‖ ^ N ≤
          (1 + C * ω ^ 2) / (1 + (N : ℝ) * (c * ω ^ 2)) := by
      rw [div_eq_mul_inv]
      refine mul_le_mul (hTLocal ω hω hSmall) hPowLe (pow_nonneg (norm_nonneg _) N) ?_
      linarith [mul_nonneg hC (sq_nonneg ω)]
    exact lt_of_le_of_lt hProdLe hFracLt
  · have hBig : δ ≤ ω := le_of_not_gt hSmall
    have hProdLe :
        ‖T (Complex.I * ω)‖ * ‖TH (Complex.I * ω)‖ ^ N ≤ M * r ^ N :=
      mul_le_mul (hTTail ω hBig) (pow_le_pow_left₀ (norm_nonneg _) (hTHTail ω hBig) N)
        (pow_nonneg (norm_nonneg _) N) hM
    exact lt_of_le_of_lt hProdLe (hN₁ N (le_trans (le_max_left _ _) hN))

/-- Fundamental limitation for string-unstable human drivers: if there exists a frequency `ω > 0`
at which `‖T_H(iω)‖ > 1` and `T(iω) ≠ 0`, then no single AV controller `T` can render the chain
string stable for arbitrarily large `N`. -/
theorem acc_string_unstable_limitation (T TH : ℂ → ℂ)
    (hUnstable : ∃ ω : ℝ, 0 < ω ∧ 1 < ‖TH (Complex.I * ω)‖ ∧ T (Complex.I * ω) ≠ 0) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ¬ IsStringStable (accHeadToTailTF T (hvChainTF TH N)) := by
  obtain ⟨ω, hω, hTHGt, hTNe⟩ := hUnstable
  have hTPos : 0 < ‖T (Complex.I * ω)‖ := norm_pos_iff.mpr hTNe
  have hAtTop :
      Filter.Tendsto (fun N : ℕ ↦ ‖T (Complex.I * ω)‖ * ‖TH (Complex.I * ω)‖ ^ N)
        Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hTHGt).const_mul_atTop hTPos
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (hAtTop.eventually (Filter.eventually_ge_atTop 1))
  refine ⟨N₀, fun N hN hStable ↦ ?_⟩
  have hLt := (acc_string_stability_hvChain_iff T TH N).mp hStable ω hω
  exact (not_lt_of_ge (hN₀ N hN)) hLt

/-- Closed-ring Hopf boundary condition `T(iω) Γ(iω) = 1` coincides with the `K = 0` wave-number
specialization of the open-chain string stability boundary. -/
theorem acc_ring_boundary_eq_zero_waveNumber (T Γ : ℂ → ℂ) (ω : ℝ) :
    accHeadToTailTF T Γ (Complex.I * ω) = 1 ↔
      accHeadToTailTF T Γ (Complex.I * ω) = Complex.exp (-Complex.I * (0 : ℝ)) := by
  simp

/-- Ring Hopf boundary predicate `IsRingHopfBoundary (accHeadToTailTF T Γ) ω` expressed at wave
number `K = 0`. -/
theorem isRingHopfBoundary_acc_iff_zero_waveNumber (T Γ : ℂ → ℂ) (ω : ℝ) :
    IsRingHopfBoundary (accHeadToTailTF T Γ) ω ↔
      0 < ω ∧ accHeadToTailTF T Γ (Complex.I * ω) = Complex.exp (-Complex.I * (0 : ℝ)) := by
  simp [isRingHopfBoundary_iff]

/-- On a homogeneous ring with `T = T_H` and `N` following HVs, the head-to-tail transfer
function equals `T_H(s)^(N + 1)`. -/
theorem accHeadToTailTF_self_hvChainTF (TH : ℂ → ℂ) (N : ℕ) (s : ℂ) :
    accHeadToTailTF TH (hvChainTF TH N) s = TH s ^ (N + 1) := by
  rw [accHeadToTailTF_apply, hvChainTF_apply, pow_succ']

/-- Homogeneous ring characteristic equation at `s = iω`: `T_H(iω)^(N + 1) = 1` if and only if
`T_H(iω)` equals one of the `(N + 1)`-st roots of unity `exp (-i 2kπ / (N + 1))` for
`k ∈ {0, ..., N}`. -/
theorem homogeneous_ring_charEq_iff (TH : ℂ → ℂ) (N : ℕ) (ω : ℝ) :
    TH (Complex.I * ω) ^ (N + 1) = 1 ↔
      ∃ k ∈ Finset.range (N + 1),
        TH (Complex.I * ω) =
          Complex.exp (-Complex.I * (2 * (k : ℝ) * Real.pi / (N + 1 : ℝ))) := by
  constructor
  · intro hPow
    have hNormPow : ‖TH (Complex.I * ω)‖ ^ (N + 1) = 1 := by
      rw [← norm_pow, hPow, norm_one]
    have hNorm : ‖TH (Complex.I * ω)‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero N)).mp hNormPow
    obtain ⟨K, hKMem, hK⟩ := (norm_eq_one_iff_exists_exp_neg_I_mul _).mp hNorm
    have hExpOne : Complex.exp (-Complex.I * (((N + 1 : ℝ) * K : ℝ) : ℂ)) = 1 := by
      calc
        Complex.exp (-Complex.I * (((N + 1 : ℝ) * K : ℝ) : ℂ))
          = Complex.exp ((N + 1 : ℕ) * (-Complex.I * (K : ℂ))) := by
            congr 1
            push_cast
            ring
        _ = Complex.exp (-Complex.I * (K : ℂ)) ^ (N + 1) := Complex.exp_nat_mul _ _
        _ = TH (Complex.I * ω) ^ (N + 1) := by rw [← hK]
        _ = 1 := hPow
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hExpOne
    have hIm : -((N + 1 : ℝ) * K) = (m : ℝ) * (2 * Real.pi) := by
      have hmIm := congrArg Complex.im hm
      simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using hmIm
    have hmNonpos : m ≤ 0 := by
      have hProdNonneg : 0 ≤ (N + 1 : ℝ) * K := mul_nonneg (by positivity) hKMem.1
      have hNeg : 0 ≤ -(m : ℝ) * (2 * Real.pi) := by linarith
      have hCastNonpos : (m : ℝ) ≤ 0 := by nlinarith [Real.pi_pos]
      exact Int.cast_nonpos.mp hCastNonpos
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg.mpr hmNonpos)
    have hEqK : (N + 1 : ℝ) * K = 2 * (k : ℝ) * Real.pi := by
      have hCast : (-(m : ℝ)) = (k : ℝ) := by exact_mod_cast hk
      calc
        (N + 1 : ℝ) * K = -(m : ℝ) * (2 * Real.pi) := by linarith
        _ = (k : ℝ) * (2 * Real.pi) := by rw [hCast]
        _ = 2 * (k : ℝ) * Real.pi := by ring
    have hN1Pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    have hkLt : k < N + 1 := by
      have hMulLt : (k : ℝ) * (2 * Real.pi) < (N + 1 : ℝ) * (2 * Real.pi) := by
        nlinarith [hKMem.2]
      have hRealLt : (k : ℝ) < (N + 1 : ℝ) := lt_of_mul_lt_mul_right hMulLt (by positivity)
      exact_mod_cast hRealLt
    refine ⟨k, Finset.mem_range.mpr hkLt, ?_⟩
    rw [hK]
    congr 2
    have hKDiv : K = 2 * (k : ℝ) * Real.pi / (N + 1 : ℝ) :=
      (eq_div_iff hN1Pos.ne').mpr (by linarith [hEqK])
    exact_mod_cast hKDiv
  · rintro ⟨k, _, hEq⟩
    rw [hEq, ← Complex.exp_nat_mul]
    have hN1Ne : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    convert Complex.exp_int_mul_two_pi_mul_I (-k) using 2
    push_cast
    field_simp [hN1Ne]

/-- Density of homogeneous ring wave numbers `{2 k π / (N + 1) | k ≤ N}` in `[0, 2π)` as
`N → ∞`, justifying recovery of the open-chain string stability boundary. -/
theorem homogeneous_ring_waveNumber_dense :
    ∀ K ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ k ∈ Finset.range (N + 1), |2 * (k : ℝ) * Real.pi / (N + 1 : ℝ) - K| < ε := by
  intro K hK ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Real.pi / ε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have h2PiPos : 0 < 2 * Real.pi := by positivity
  have hN1Pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hStepLt : 2 * Real.pi / (N + 1 : ℝ) < ε := by
    have hGt : 2 * Real.pi / ε < (N + 1 : ℝ) := by
      have hCast : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      linarith
    exact (div_lt_comm₀ hε hN1Pos).mp hGt
  let x : ℝ := (N + 1 : ℝ) * K / (2 * Real.pi)
  have hxNonneg : 0 ≤ x := by positivity [hK.1]
  have hxLt : x < (N + 1 : ℝ) := by
    dsimp [x]
    rw [div_lt_iff₀ h2PiPos]
    exact mul_lt_mul_of_pos_left hK.2 hN1Pos
  let k : ℕ := Nat.floor x
  have hkLt : k < N + 1 := (Nat.floor_lt hxNonneg).mpr (by exact_mod_cast hxLt)
  have hkLe : (k : ℝ) ≤ x := Nat.floor_le hxNonneg
  have hxLtSucc : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hLower : 2 * (k : ℝ) * Real.pi / (N + 1 : ℝ) ≤ K := by
    rw [div_le_iff₀ hN1Pos]
    have h1 := (le_div_iff₀ h2PiPos).mp hkLe
    linarith
  have hUpper : K < 2 * (k : ℝ) * Real.pi / (N + 1 : ℝ) + 2 * Real.pi / (N + 1 : ℝ) := by
    rw [← add_div, lt_div_iff₀ hN1Pos]
    have h1 := (div_lt_iff₀ h2PiPos).mp hxLtSucc
    linarith
  refine ⟨k, Finset.mem_range.mpr hkLt, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hLower)]
  linarith

/-! ## ATC virtual-ring plant stability decomposition, sufficiency, and counterexample -/

/-- Cleared-denominator factorization linking `atcClosedDenom` to the open-loop ATC denominator
and the virtual-ring characteristic factor `1 - T_B(s) Γ(s)` off the zero locus of
`D_ATC(s) D_H(s)^N`. -/
theorem atcClosedDenom_eq_mul_one_sub (α β βB κ σ αH βH κH τ : ℝ) (N : ℕ) (s : ℂ)
    (hDen : atcLinkDenom α β βB κ σ s * hvCharDenom αH βH κH τ s ^ N ≠ 0) :
    atcClosedDenom α β βB κ σ αH βH κH τ N s =
      (atcLinkDenom α β βB κ σ s * hvCharDenom αH βH κH τ s ^ N) *
        (1 - atcBwdLinkTF α β βB κ σ s * hvChainTF (hvLinkTF αH βH κH τ) N s) := by
  rw [hvChainTF_apply, atcBwdLinkTF_eq_div, hvLinkTF_eq_div, div_pow, div_mul_div_comm,
    one_sub_div hDen, mul_div_cancel₀ _ hDen, atcClosedDenom_apply]

/-- Off the zero locus of `D_ATC(s) D_H(s)^N`, `atcClosedDenom = 0` holds if and only if the
virtual-ring characteristic equation `T_B(s) Γ(s) = 1` holds. -/
theorem atcClosedDenom_eq_zero_iff_virtual_ring (α β βB κ σ αH βH κH τ : ℝ) (N : ℕ) (s : ℂ)
    (hDen : atcLinkDenom α β βB κ σ s * hvCharDenom αH βH κH τ s ^ N ≠ 0) :
    atcClosedDenom α β βB κ σ αH βH κH τ N s = 0 ↔
      atcBwdLinkTF α β βB κ σ s * hvChainTF (hvLinkTF αH βH κH τ) N s = 1 := by
  rw [atcClosedDenom_eq_mul_one_sub _ _ _ _ _ _ _ _ _ N s hDen, mul_eq_zero,
    or_iff_right hDen, sub_eq_zero, eq_comm]

/-- Proved sufficiency direction of the ATC virtual-ring plant stability decomposition: if the
open-loop vehicle-chain denominator `D_ATC(s) D_H(s)^N` is plant stable and the virtual-ring
characteristic equation `T_B(s) Γ(s) = 1` has only left-half-plane roots, then the closed-loop
ATC denominator `atcClosedDenom` is plant stable. -/
theorem atc_plant_stable_of_decomp (α β βB κ σ αH βH κH τ : ℝ) (N : ℕ)
    (hOpen : IsPlantStable (fun s ↦ atcLinkDenom α β βB κ σ s * hvCharDenom αH βH κH τ s ^ N))
    (hRing : ∀ s : ℂ,
      atcBwdLinkTF α β βB κ σ s * hvChainTF (hvLinkTF αH βH κH τ) N s = 1 → s.re < 0) :
    IsPlantStable (atcClosedDenom α β βB κ σ αH βH κH τ N) := by
  intro s hs
  by_contra hRe
  have hNonneg : 0 ≤ s.re := not_lt.mp hRe
  have hDen : atcLinkDenom α β βB κ σ s * hvCharDenom αH βH κH τ s ^ N ≠ 0 := by
    intro hZero
    exact (not_le.mpr (hOpen s hZero)) hNonneg
  have hRingOne : atcBwdLinkTF α β βB κ σ s * hvChainTF (hvLinkTF αH βH κH τ) N s = 1 :=
    (atcClosedDenom_eq_zero_iff_virtual_ring _ _ _ _ _ _ _ _ _ N s hDen).mp hs
  exact (not_le.mpr (hRing s hRingOne)) hNonneg

/-- Variant of `atc_plant_stable_of_decomp` phrased directly in terms of `IsRingStable` on the
virtual-ring loop transfer function `T_B(s) Γ(s)`. -/
theorem atc_plant_stable_of_decomp_isRingStable (α β βB κ σ αH βH κH τ : ℝ) (N : ℕ)
    (hOpen : IsPlantStable (fun s ↦ atcLinkDenom α β βB κ σ s * hvCharDenom αH βH κH τ s ^ N))
    (hRing :
      IsRingStable (fun s ↦ atcBwdLinkTF α β βB κ σ s * hvChainTF (hvLinkTF αH βH κH τ) N s)) :
    IsPlantStable (atcClosedDenom α β βB κ σ αH βH κH τ N) := by
  refine atc_plant_stable_of_decomp α β βB κ σ αH βH κH τ N hOpen ?_
  refine (isRingStable_iff_forall_of_zero_ne_one ?_).mp hRing
  simp

/-- Counterexample delay `σ = π / 200` showing necessity fails in the ATC virtual-ring plant
stability decomposition. -/
noncomputable def atcCexSigma : ℝ :=
  Real.pi / 200

theorem atcCexSigma_def : atcCexSigma = Real.pi / 200 := by
  rfl

/-- Counterexample AV headway gradient
`κ = ((1 / 50) * ((1 / 50)^2 + 100^2) / 100) * exp (σ / 50)`. -/
noncomputable def atcCexKappa : ℝ :=
  ((1 / 50 : ℝ) * ((1 / 50 : ℝ) ^ 2 + 100 ^ 2) / 100) * Real.exp (atcCexSigma * (1 / 50))

theorem atcCexKappa_def :
    atcCexKappa =
      ((1 / 50 : ℝ) * ((1 / 50 : ℝ) ^ 2 + 100 ^ 2) / 100) *
        Real.exp (atcCexSigma * (1 / 50)) := by
  rfl

/-- Counterexample ATC backward feedback gain
`β_B = ((100^2 - (1 / 50)^2) / 100) * exp (σ / 50) - 3`. -/
noncomputable def atcCexBetaB : ℝ :=
  ((100 ^ 2 - (1 / 50 : ℝ) ^ 2) / 100) * Real.exp (atcCexSigma * (1 / 50)) - 3

theorem atcCexBetaB_def :
    atcCexBetaB =
      ((100 ^ 2 - (1 / 50 : ℝ) ^ 2) / 100) * Real.exp (atcCexSigma * (1 / 50)) - 3 := by
  rfl

/-- Explicit unstable open-loop root `s_0 = 1 / 50 + 100 i` of `atcLinkDenom` with
`s_0.re > 0`. -/
noncomputable def atcCexRoot : ℂ :=
  (1 / 50 : ℂ) + 100 * Complex.I

theorem atcCexRoot_def : atcCexRoot = (1 / 50 : ℂ) + 100 * Complex.I := by
  rfl

private theorem atcCex_exp_bounds :
    1 < Real.exp (atcCexSigma * (1 / 50)) ∧
      Real.exp (atcCexSigma * (1 / 50)) < 2000 / 1999 := by
  have htPos : 0 < atcCexSigma * (1 / 50) := by
    rw [atcCexSigma_def]
    positivity [Real.pi_pos]
  have htLt : atcCexSigma * (1 / 50) < 1 / 2000 := by
    rw [atcCexSigma_def]
    linarith [Real.pi_lt_d2]
  refine ⟨Real.one_lt_exp_iff.mpr htPos, ?_⟩
  have hRecip : 1 - atcCexSigma * (1 / 50) ≤ (Real.exp (atcCexSigma * (1 / 50)))⁻¹ := by
    simpa [Real.exp_neg, sub_eq_add_neg, add_comm] using
      Real.add_one_le_exp (-(atcCexSigma * (1 / 50)))
  have h1 : 1 - (1 / 2000 : ℝ) < (Real.exp (atcCexSigma * (1 / 50)))⁻¹ := by linarith
  have hPos : 0 < (1 - (1 / 2000 : ℝ)) := by norm_num
  have hInv := inv_strictAnti₀ hPos h1
  rw [inv_inv] at hInv
  have hNum : (1 - (1 / 2000 : ℝ))⁻¹ = 2000 / 1999 := by norm_num
  linarith

/-- Positivity of the counterexample parameters `atcCexSigma`, `atcCexKappa`, and `atcCexBetaB`. -/
theorem atcCex_params_pos :
    0 < atcCexSigma ∧ 0 < atcCexKappa ∧ 0 < atcCexBetaB := by
  obtain ⟨hExpGt, _⟩ := atcCex_exp_bounds
  refine ⟨by rw [atcCexSigma_def]; positivity [Real.pi_pos], ?_, ?_⟩
  · rw [atcCexKappa_def]
    positivity
  · rw [atcCexBetaB_def]
    nlinarith

private theorem atcCex_kappa_bounds : 2 < atcCexKappa ∧ atcCexKappa < 5 / 2 := by
  obtain ⟨hExpGt, hExpLt⟩ := atcCex_exp_bounds
  rw [atcCexKappa_def]
  constructor <;> nlinarith

private theorem atcCex_betaB_bounds : 96 < atcCexBetaB ∧ atcCexBetaB < 98 := by
  obtain ⟨hExpGt, hExpLt⟩ := atcCex_exp_bounds
  rw [atcCexBetaB_def]
  constructor <;> nlinarith

/-- The right-half-plane point `atcCexRoot = 1 / 50 + 100 i` is a zero of `atcLinkDenom` for
the counterexample parameters. -/
theorem atcCex_linkDenom_root :
    atcLinkDenom 1 2 atcCexBetaB atcCexKappa atcCexSigma atcCexRoot = 0 := by
  rw [atcLinkDenom_apply, atcCexRoot_def]
  have hExpProd :
      (((1 / 50 : ℂ) + 100 * Complex.I) * (atcCexSigma : ℂ)) =
        ((atcCexSigma * (1 / 50) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [atcCexSigma_def]
    push_cast
    ring
  have hExp :
      Complex.exp (((1 / 50 : ℂ) + 100 * Complex.I) * (atcCexSigma : ℂ)) =
        (Real.exp (atcCexSigma * (1 / 50)) : ℂ) * Complex.I := by
    rw [hExpProd, Complex.exp_add, ← Complex.ofReal_exp]
    simp [Complex.exp_pi_div_two_mul_I]
  have hSumBeta :
      (1 : ℝ) + 2 + atcCexBetaB =
        ((100 ^ 2 - (1 / 50 : ℝ) ^ 2) / 100) * Real.exp (atcCexSigma * (1 / 50)) := by
    rw [atcCexBetaB_def]
    ring
  have hCastSum :
      (((1 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) + (atcCexBetaB : ℂ)) =
        ((((100 ^ 2 - (1 / 50 : ℝ) ^ 2) / 100) *
          Real.exp (atcCexSigma * (1 / 50)) : ℝ) : ℂ) := by
    exact_mod_cast hSumBeta
  rw [hExp, hCastSum, atcCexKappa_def]
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- Open-loop plant stability fails at the counterexample parameters (both for `atcLinkDenom` and
for the product `atcLinkDenom * hvCharDenom^1`). -/
theorem atcCex_not_open_plantStable :
    ¬ IsPlantStable (atcLinkDenom 1 2 atcCexBetaB atcCexKappa atcCexSigma) ∧
      ¬ IsPlantStable (fun s ↦
        atcLinkDenom 1 2 atcCexBetaB atcCexKappa atcCexSigma s *
          hvCharDenom 1 2000 2000 (1 / 100000) s ^ 1) := by
  have hRePos : ¬ atcCexRoot.re < 0 := by
    rw [atcCexRoot_def]
    norm_num
  refine ⟨fun hStab ↦ hRePos (hStab atcCexRoot atcCex_linkDenom_root), fun hProd ↦ hRePos ?_⟩
  refine hProd atcCexRoot ?_
  dsimp only
  rw [atcCex_linkDenom_root, zero_mul]

private theorem norm_acc_poly_ge {κ : ℝ} (hκ1 : 2 ≤ κ) (hκ2 : κ ≤ 5 / 2)
    {s : ℂ} (hs : 0 ≤ s.re) :
    ‖s‖ ^ 2 + 2 ≤ ‖s ^ 2 + 3 * s + (κ : ℂ)‖ := by
  have hPos : 0 ≤ ‖s‖ ^ 2 + 2 := by positivity
  rw [← sq_le_sq₀ hPos (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  have hRe :
      (s ^ 2 + 3 * s + (κ : ℂ)).re = s.re ^ 2 - s.im ^ 2 + 3 * s.re + κ := by
    simp [sq, Complex.mul_re]
  have hIm :
      (s ^ 2 + 3 * s + (κ : ℂ)).im = s.im * (2 * s.re + 3) := by
    simp [sq, Complex.mul_im]
    ring
  rw [hRe, hIm]
  have hDiff :
      ((s.re ^ 2 - s.im ^ 2 + 3 * s.re + κ) * (s.re ^ 2 - s.im ^ 2 + 3 * s.re + κ) +
          (s.im * (2 * s.re + 3)) * (s.im * (2 * s.re + 3))) -
        (s.re * s.re + s.im * s.im + 2) * (s.re * s.re + s.im * s.im + 2) =
      6 * s.re ^ 3 + (5 + 2 * κ) * s.re ^ 2 + 6 * κ * s.re + (κ ^ 2 - 4) +
        6 * s.re * s.im ^ 2 + (5 - 2 * κ) * s.im ^ 2 := by
    ring
  nlinarith [sq_nonneg s.re, sq_nonneg s.im, hDiff]

private theorem accDenom_lower_small {s : ℂ} (hs : 0 ≤ s.re) (hr : ‖s‖ ≤ 10) :
    (17 / 25 : ℝ) * ‖s‖ ^ 2 + 2 ≤ ‖accCharDenom 1 2 atcCexKappa atcCexSigma s‖ := by
  obtain ⟨hκ1, hκ2⟩ := atcCex_kappa_bounds
  have hPoly := norm_acc_poly_ge hκ1.le hκ2.le hs
  have hSigmaBound : atcCexSigma ≤ 8 / 500 := by
    rw [atcCexSigma_def]
    linarith [Real.pi_lt_d2]
  have hArgNorm : ‖s * (atcCexSigma : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos atcCex_params_pos.1]
    nlinarith [norm_nonneg s]
  have hExpDiff : ‖Complex.exp (s * (atcCexSigma : ℂ)) - 1‖ ≤ 8 / 25 := by
    have h1 := Complex.norm_exp_sub_one_le hArgNorm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos atcCex_params_pos.1] at h1
    nlinarith [norm_nonneg s]
  have hDecomp :
      accCharDenom 1 2 atcCexKappa atcCexSigma s =
        (s ^ 2 + 3 * s + (atcCexKappa : ℂ)) -
          (-(s ^ 2 * (Complex.exp (s * (atcCexSigma : ℂ)) - 1))) := by
    simp only [accCharDenom_apply]
    push_cast
    ring
  have hSub := norm_sub_norm_le (s ^ 2 + 3 * s + (atcCexKappa : ℂ))
    (-(s ^ 2 * (Complex.exp (s * (atcCexSigma : ℂ)) - 1)))
  rw [← hDecomp, norm_neg, norm_mul, norm_pow] at hSub
  have hTail : ‖s‖ ^ 2 * ‖Complex.exp (s * (atcCexSigma : ℂ)) - 1‖ ≤ (8 / 25 : ℝ) * ‖s‖ ^ 2 := by
    nlinarith [sq_nonneg ‖s‖]
  linarith

private theorem accDenom_lower_large {s : ℂ} (hs : 0 ≤ s.re) (hr : 10 ≤ ‖s‖) :
    (67 / 100 : ℝ) * ‖s‖ ^ 2 ≤ ‖accCharDenom 1 2 atcCexKappa atcCexSigma s‖ := by
  obtain ⟨_, hκ2⟩ := atcCex_kappa_bounds
  have hExpGe : 1 ≤ Real.exp (s.re * atcCexSigma) :=
    Real.one_le_exp (mul_nonneg hs atcCex_params_pos.1.le)
  have hLead : ‖s‖ ^ 2 ≤ ‖s ^ 2 * Complex.exp (s * (atcCexSigma : ℂ))‖ := by
    rw [norm_mul, norm_pow, Complex.norm_exp]
    have hRe : (s * (atcCexSigma : ℂ)).re = s.re * atcCexSigma := by simp
    rw [hRe]
    nlinarith [sq_nonneg ‖s‖]
  have hRem :
      ‖((1 : ℝ) + 2 : ℂ) * s + ((1 : ℝ) : ℂ) * (atcCexKappa : ℂ)‖ ≤ 3 * ‖s‖ + 5 / 2 := by
    have h1 := norm_add_le (((1 : ℝ) + 2 : ℂ) * s) (((1 : ℝ) : ℂ) * (atcCexKappa : ℂ))
    have h2 : ‖((1 : ℝ) + 2 : ℂ) * s‖ = 3 * ‖s‖ := by
      have : ((1 : ℝ) + 2 : ℂ) * s = ((3 : ℝ) : ℂ) * s := by norm_num
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have h3 : ‖((1 : ℝ) : ℂ) * (atcCexKappa : ℂ)‖ ≤ 5 / 2 := by
      rw [Complex.ofReal_one, one_mul, Complex.norm_real,
        Real.norm_of_nonneg atcCex_params_pos.2.1.le]
      exact hκ2.le
    linarith
  have hDecomp :
      accCharDenom 1 2 atcCexKappa atcCexSigma s =
        s ^ 2 * Complex.exp (s * (atcCexSigma : ℂ)) -
          (-(((1 : ℝ) + 2 : ℂ) * s + ((1 : ℝ) : ℂ) * (atcCexKappa : ℂ))) := by
    simp only [accCharDenom_apply]
    push_cast
    ring
  have hSub := norm_sub_norm_le (s ^ 2 * Complex.exp (s * (atcCexSigma : ℂ)))
    (-(((1 : ℝ) + 2 : ℂ) * s + ((1 : ℝ) : ℂ) * (atcCexKappa : ℂ)))
  rw [← hDecomp, norm_neg] at hSub
  nlinarith

private theorem exp_tau_le_of_re_le {s : ℂ} {B : ℝ} (hB : B < 100000) (hs : s.re ≤ B) :
    Real.exp (s.re * (1 / 100000)) ≤ (1 - B / 100000)⁻¹ := by
  have h1 : 1 - B / 100000 ≤ 1 - s.re * (1 / 100000) := by linarith
  have h2 : 1 - s.re * (1 / 100000) ≤ (Real.exp (s.re * (1 / 100000)))⁻¹ := by
    simpa [Real.exp_neg, sub_eq_add_neg, add_comm] using
      Real.add_one_le_exp (-(s.re * (1 / 100000)))
  have hPos : 0 < 1 - B / 100000 := by linarith
  have hInv := inv_anti₀ hPos (le_trans h1 h2)
  simpa using hInv

private theorem hvDenom_lower_small {s : ℂ} (hs : 0 ≤ s.re) (hr : ‖s‖ ≤ 10) :
    (1899 : ℝ) ≤ ‖hvCharDenom 1 2000 2000 (1 / 100000) s‖ := by
  have hReLe : s.re ≤ 10 := le_trans (Complex.re_le_norm s) hr
  have hExpLe : Real.exp (s.re * (1 / 100000)) ≤ 101 / 100 := by
    have h1 := exp_tau_le_of_re_le (B := 10) (by norm_num) hReLe
    nlinarith [show ((1 - (10 : ℝ) / 100000)⁻¹ : ℝ) ≤ 101 / 100 by norm_num]
  have hLead : ‖s ^ 2 * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ))‖ ≤ 101 := by
    rw [norm_mul, norm_pow, Complex.norm_exp]
    have hRe : (s * ((1 / 100000 : ℝ) : ℂ)).re = s.re * (1 / 100000) := by
      simp [Complex.mul_re]
    rw [hRe]
    have hSq : ‖s‖ ^ 2 ≤ 100 := by nlinarith [norm_nonneg s]
    nlinarith [Real.exp_pos (s.re * (1 / 100000))]
  have hLin : (2000 : ℝ) ≤ ‖(2001 : ℂ) * s + 2000‖ := by
    have hRe : ((2001 : ℂ) * s + 2000).re = 2001 * s.re + 2000 := by simp
    calc
      (2000 : ℝ) ≤ 2001 * s.re + 2000 := by linarith
      _ = _ := hRe.symm
      _ ≤ _ := Complex.re_le_norm _
  have hDecomp :
      hvCharDenom 1 2000 2000 (1 / 100000) s =
        ((2001 : ℂ) * s + 2000) -
          (-(s ^ 2 * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ)))) := by
    simp only [hvCharDenom_apply]
    push_cast
    ring
  have hSub := norm_sub_norm_le ((2001 : ℂ) * s + 2000)
    (-(s ^ 2 * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ))))
  rw [← hDecomp, norm_neg] at hSub
  linarith

private theorem hvDenom_lower_mid {s : ℂ} (hs : 0 ≤ s.re) (hrPos : 0 < ‖s‖) (hr : ‖s‖ ≤ 2500) :
    1936 * ‖s‖ ≤ ‖hvCharDenom 1 2000 2000 (1 / 100000) s‖ := by
  have hReLe : s.re ≤ 2500 := le_trans (Complex.re_le_norm s) hr
  have hImAbs : |s.im| ≤ 2500 := le_trans (Complex.abs_im_le_norm s) hr
  have hExpLe : Real.exp (s.re * (1 / 100000)) ≤ 40 / 39 := by
    have h1 := exp_tau_le_of_re_le (B := 2500) (by norm_num) hReLe
    nlinarith [show ((1 - (2500 : ℝ) / 100000)⁻¹ : ℝ) = 40 / 39 by norm_num]
  have hCosNonneg : 0 ≤ Real.cos (s.im * (1 / 100000)) := by
    apply Real.cos_nonneg_of_mem_Icc
    have hPi : 3 < Real.pi := Real.pi_gt_three
    obtain ⟨hLo, hHi⟩ := abs_le.mp hImAbs
    constructor <;> linarith
  have hSinBound : -(‖s‖ ^ 2 * (1 / 100000)) ≤ -(s.im * Real.sin (s.im * (1 / 100000))) := by
    have hAbsSin : |Real.sin (s.im * (1 / 100000))| ≤ |s.im * (1 / 100000)| :=
      Real.abs_sin_le_abs
    have hAbsProd : |s.im * Real.sin (s.im * (1 / 100000))| ≤ s.im ^ 2 * (1 / 100000) := by
      rw [abs_mul]
      calc
        |s.im| * |Real.sin (s.im * (1 / 100000))| ≤ |s.im| * |s.im * (1 / 100000)| :=
          mul_le_mul_of_nonneg_left hAbsSin (abs_nonneg _)
        _ = s.im ^ 2 * (1 / 100000) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100000)]
          ring_nf
          rw [sq_abs]
    have hImSq : s.im ^ 2 ≤ ‖s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg s.re]
    linarith [(abs_le.mp hAbsProd).2]
  have hExpRe :
      -(40 / 39 : ℝ) * (125 / 2) ≤ (s * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ))).re := by
    have hFormula :
        (s * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ))).re =
          Real.exp (s.re * (1 / 100000)) *
            (s.re * Real.cos (s.im * (1 / 100000)) - s.im * Real.sin (s.im * (1 / 100000))) := by
      rw [Complex.mul_re, Complex.exp_re, Complex.exp_im]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, zero_add]
      ring
    rw [hFormula]
    have hInner : -(‖s‖ ^ 2 * (1 / 100000)) ≤
        s.re * Real.cos (s.im * (1 / 100000)) - s.im * Real.sin (s.im * (1 / 100000)) := by
      have h1 : 0 ≤ s.re * Real.cos (s.im * (1 / 100000)) := mul_nonneg hs hCosNonneg
      linarith
    have hSq : ‖s‖ ^ 2 * (1 / 100000) ≤ 125 / 2 := by nlinarith [norm_nonneg s]
    have hNegLe : -(125 / 2 : ℝ) ≤
        s.re * Real.cos (s.im * (1 / 100000)) - s.im * Real.sin (s.im * (1 / 100000)) := by
      linarith
    nlinarith [Real.exp_pos (s.re * (1 / 100000))]
  have hProdRe :
      1936 * ‖s‖ ^ 2 ≤ (hvCharDenom 1 2000 2000 (1 / 100000) s * star s).re := by
    have hStar : s * star s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
      change s * starRingEnd ℂ s = ((‖s‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.mul_conj', Complex.ofReal_pow]
    have hId :
        hvCharDenom 1 2000 2000 (1 / 100000) s * star s =
          ((‖s‖ ^ 2 : ℝ) : ℂ) * (s * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ))) +
            (2001 : ℂ) * ((‖s‖ ^ 2 : ℝ) : ℂ) + (2000 : ℂ) * star s := by
      calc
        hvCharDenom 1 2000 2000 (1 / 100000) s * star s
          = (s * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ)) + 2001) * (s * star s) +
              2000 * star s := by
            simp only [hvCharDenom_apply]
            push_cast
            ring
        _ = _ := by
          rw [hStar]
          ring
    rw [hId]
    have hReVal :
        (((‖s‖ ^ 2 : ℝ) : ℂ) * (s * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ))) +
            (2001 : ℂ) * ((‖s‖ ^ 2 : ℝ) : ℂ) + (2000 : ℂ) * star s).re =
          ‖s‖ ^ 2 * (s * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ))).re +
            2001 * ‖s‖ ^ 2 + 2000 * s.re := by
      simp [-Complex.ofReal_pow]
    rw [hReVal]
    nlinarith [sq_nonneg ‖s‖]
  have hLeNorm :
      1936 * ‖s‖ ^ 2 ≤ ‖hvCharDenom 1 2000 2000 (1 / 100000) s‖ * ‖s‖ := by
    calc
      1936 * ‖s‖ ^ 2 ≤ (hvCharDenom 1 2000 2000 (1 / 100000) s * star s).re := hProdRe
      _ ≤ ‖hvCharDenom 1 2000 2000 (1 / 100000) s * star s‖ := Complex.re_le_norm _
      _ = ‖hvCharDenom 1 2000 2000 (1 / 100000) s‖ * ‖s‖ := by rw [norm_mul, norm_star]
  exact le_of_mul_le_mul_right (by linarith) hrPos

private theorem hvDenom_lower_large {s : ℂ} (hs : 0 ≤ s.re) (hr : 2500 ≤ ‖s‖) :
    (9 / 50 : ℝ) * ‖s‖ ^ 2 * Real.exp (s.re * (1 / 100000)) ≤
      ‖hvCharDenom 1 2000 2000 (1 / 100000) s‖ := by
  have hExpGe : 1 ≤ Real.exp (s.re * (1 / 100000)) :=
    Real.one_le_exp (mul_nonneg hs (by norm_num))
  have hLead :
      ‖s ^ 2 * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ))‖ =
        ‖s‖ ^ 2 * Real.exp (s.re * (1 / 100000)) := by
    rw [norm_mul, norm_pow, Complex.norm_exp]
    simp [Complex.mul_re]
  have hRem : ‖(((1 : ℝ) + 2000 : ℂ) * s + (1 : ℝ) * (2000 : ℝ))‖ ≤ 2001 * ‖s‖ + 2000 := by
    have h1 := norm_add_le (((1 : ℝ) + 2000 : ℂ) * s) ((1 : ℝ) * (2000 : ℝ))
    have h2 : ‖((1 : ℝ) + 2000 : ℂ) * s‖ = 2001 * ‖s‖ := by
      have : ((1 : ℝ) + 2000 : ℂ) * s = ((2001 : ℝ) : ℂ) * s := by norm_num
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have h3 : ‖((1 : ℝ) * (2000 : ℝ) : ℂ)‖ = 2000 := by norm_num
    linarith
  have hDecomp :
      hvCharDenom 1 2000 2000 (1 / 100000) s =
        s ^ 2 * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ)) -
          (-(((1 : ℝ) + 2000 : ℂ) * s + (1 : ℝ) * (2000 : ℝ))) := by
    simp only [hvCharDenom_apply]
    push_cast
    ring
  have hSub := norm_sub_norm_le (s ^ 2 * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ)))
    (-(((1 : ℝ) + 2000 : ℂ) * s + (1 : ℝ) * (2000 : ℝ)))
  rw [← hDecomp, norm_neg, hLead] at hSub
  have hLinBound : 2001 * ‖s‖ + 2000 ≤ (41 / 50 : ℝ) * ‖s‖ ^ 2 := by nlinarith
  have hWithExp :
      (41 / 50 : ℝ) * ‖s‖ ^ 2 ≤ (41 / 50 : ℝ) * ‖s‖ ^ 2 * Real.exp (s.re * (1 / 100000)) := by
    nlinarith [sq_nonneg ‖s‖]
  linarith

/-- The closed-loop ATC characteristic denominator `atcClosedDenom` is genuinely plant stable at
the counterexample parameters (`N = 1`). -/
theorem atcCex_closed_plantStable :
    IsPlantStable
      (atcClosedDenom 1 2 atcCexBetaB atcCexKappa atcCexSigma 1 2000 2000 (1 / 100000) 1) := by
  intro s hs
  by_contra hRe
  have hNonneg : 0 ≤ s.re := not_lt.mp hRe
  have hSplit :
      atcClosedDenom 1 2 atcCexBetaB atcCexKappa atcCexSigma 1 2000 2000 (1 / 100000) 1 s =
        accCharDenom 1 2 atcCexKappa atcCexSigma s * hvCharDenom 1 2000 2000 (1 / 100000) s -
          (-((atcCexBetaB : ℂ) * s ^ 2 * (s * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ)) + 1))) := by
    simp only [atcClosedDenom_apply, atcLinkDenom_apply, accCharDenom_apply, hvCharDenom_apply,
      atcBwdNumer_apply, hvCharNumer_apply, pow_one]
    push_cast
    ring
  have hRhsBound :
      ‖(atcCexBetaB : ℂ) * s ^ 2 * (s * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ)) + 1)‖ ≤
        98 * ‖s‖ ^ 2 * (‖s‖ * Real.exp (s.re * (1 / 100000)) + 1) := by
    obtain ⟨_, hβLt⟩ := atcCex_betaB_bounds
    have hNorm :
        ‖(atcCexBetaB : ℂ) * s ^ 2 * (s * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ)) + 1)‖ =
          atcCexBetaB * ‖s‖ ^ 2 * ‖s * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ)) + 1‖ := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg atcCex_params_pos.2.2.le]
    have hTri :
        ‖s * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ)) + 1‖ ≤
          ‖s‖ * Real.exp (s.re * (1 / 100000)) + 1 := by
      calc
        ‖s * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ)) + 1‖
          ≤ ‖s * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖s‖ * Real.exp (s.re * (1 / 100000)) + 1 := by
          rw [norm_mul, Complex.norm_exp, norm_one]
          simp [Complex.mul_re]
    rw [hNorm]
    refine mul_le_mul ?_ hTri (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right hβLt.le (sq_nonneg _)
  have hStrict :
      ‖(atcCexBetaB : ℂ) * s ^ 2 * (s * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ)) + 1)‖ <
        ‖accCharDenom 1 2 atcCexKappa atcCexSigma s‖ *
          ‖hvCharDenom 1 2000 2000 (1 / 100000) s‖ := by
    by_cases hSmall : ‖s‖ ≤ 10
    · have hAcc := accDenom_lower_small hNonneg hSmall
      have hHv := hvDenom_lower_small hNonneg hSmall
      have hExpLe : Real.exp (s.re * (1 / 100000)) ≤ 101 / 100 := by
        have h1 := exp_tau_le_of_re_le (B := 10) (by norm_num)
          (le_trans (Complex.re_le_norm s) hSmall)
        nlinarith [show ((1 - (10 : ℝ) / 100000)⁻¹ : ℝ) ≤ 101 / 100 by norm_num]
      have hLhs :
          ((17 / 25 : ℝ) * ‖s‖ ^ 2 + 2) * 1899 ≤
            ‖accCharDenom 1 2 atcCexKappa atcCexSigma s‖ *
              ‖hvCharDenom 1 2000 2000 (1 / 100000) s‖ :=
        mul_le_mul hAcc hHv (by norm_num) (by positivity)
      have hRhs :
          98 * ‖s‖ ^ 2 * (‖s‖ * Real.exp (s.re * (1 / 100000)) + 1) ≤
            98 * ‖s‖ ^ 2 * (10 * (101 / 100) + 1) := by
        gcongr
      nlinarith [sq_nonneg ‖s‖]
    · have hGe10 : 10 ≤ ‖s‖ := le_of_not_ge hSmall
      have hAcc := accDenom_lower_large hNonneg hGe10
      by_cases hMid : ‖s‖ ≤ 2500
      · have hHv := hvDenom_lower_mid hNonneg (by linarith) hMid
        have hExpLe : Real.exp (s.re * (1 / 100000)) ≤ 40 / 39 := by
          have h1 := exp_tau_le_of_re_le (B := 2500) (by norm_num)
            (le_trans (Complex.re_le_norm s) hMid)
          nlinarith [show ((1 - (2500 : ℝ) / 100000)⁻¹ : ℝ) = 40 / 39 by norm_num]
        have hLhs :
            (67 / 100 : ℝ) * ‖s‖ ^ 2 * (1936 * ‖s‖) ≤
              ‖accCharDenom 1 2 atcCexKappa atcCexSigma s‖ *
                ‖hvCharDenom 1 2000 2000 (1 / 100000) s‖ :=
          mul_le_mul hAcc hHv (by positivity) (by positivity)
        have hRhs :
            98 * ‖s‖ ^ 2 * (‖s‖ * Real.exp (s.re * (1 / 100000)) + 1) ≤
              98 * ‖s‖ ^ 2 * ((40 / 39 + 1 / 10) * ‖s‖) := by
          gcongr
          nlinarith [norm_nonneg s, Real.exp_pos (s.re * (1 / 100000))]
        nlinarith [sq_nonneg ‖s‖]
      · have hGe2500 : 2500 ≤ ‖s‖ := le_of_not_ge hMid
        have hHv := hvDenom_lower_large hNonneg hGe2500
        have hExpGe : 1 ≤ Real.exp (s.re * (1 / 100000)) :=
          Real.one_le_exp (mul_nonneg hNonneg (by norm_num))
        have hExpPos := Real.exp_pos (s.re * (1 / 100000))
        have hLhs :
            (67 / 100 : ℝ) * ‖s‖ ^ 2 *
                ((9 / 50 : ℝ) * ‖s‖ ^ 2 * Real.exp (s.re * (1 / 100000))) ≤
              ‖accCharDenom 1 2 atcCexKappa atcCexSigma s‖ *
                ‖hvCharDenom 1 2000 2000 (1 / 100000) s‖ :=
          mul_le_mul hAcc hHv (by positivity) (by positivity)
        have hPow4 : 2500 * ‖s‖ ^ 3 ≤ ‖s‖ ^ 4 := by
          calc
            2500 * ‖s‖ ^ 3 ≤ ‖s‖ * ‖s‖ ^ 3 :=
              mul_le_mul_of_nonneg_right hGe2500 (pow_nonneg (norm_nonneg s) 3)
            _ = ‖s‖ ^ 4 := by ring
        have hLhsCube :
            ((67 / 100 : ℝ) * (9 / 50 : ℝ) * 2500) * (‖s‖ ^ 3 * Real.exp (s.re * (1 / 100000))) ≤
              (67 / 100 : ℝ) * ‖s‖ ^ 2 *
                ((9 / 50 : ℝ) * ‖s‖ ^ 2 * Real.exp (s.re * (1 / 100000))) := by
          have hStep :
              ((67 / 100 : ℝ) * (9 / 50 : ℝ) * 2500) *
                  (‖s‖ ^ 3 * Real.exp (s.re * (1 / 100000))) ≤
                ((67 / 100 : ℝ) * (9 / 50 : ℝ)) *
                  (‖s‖ ^ 4 * Real.exp (s.re * (1 / 100000))) := by
            nlinarith
          have hEq :
              ((67 / 100 : ℝ) * (9 / 50 : ℝ)) * (‖s‖ ^ 4 * Real.exp (s.re * (1 / 100000))) =
                (67 / 100 : ℝ) * ‖s‖ ^ 2 *
                  ((9 / 50 : ℝ) * ‖s‖ ^ 2 * Real.exp (s.re * (1 / 100000))) := by
            ring
          linarith
        have hRhs :
            98 * ‖s‖ ^ 2 * (‖s‖ * Real.exp (s.re * (1 / 100000)) + 1) ≤
              98 * (2501 / 2500 : ℝ) * (‖s‖ ^ 3 * Real.exp (s.re * (1 / 100000))) := by
          have hOneLe : 1 ≤ (1 / 2500 : ℝ) * ‖s‖ * Real.exp (s.re * (1 / 100000)) := by nlinarith
          nlinarith [sq_nonneg ‖s‖]
        have hCubePos : 0 < ‖s‖ ^ 3 * Real.exp (s.re * (1 / 100000)) := by positivity
        nlinarith
  have hTri := norm_sub_norm_le
    (accCharDenom 1 2 atcCexKappa atcCexSigma s * hvCharDenom 1 2000 2000 (1 / 100000) s)
    (-((atcCexBetaB : ℂ) * s ^ 2 * (s * Complex.exp (s * ((1 / 100000 : ℝ) : ℂ)) + 1)))
  rw [← hSplit, hs, norm_zero, norm_neg, norm_mul] at hTri
  linarith

/-- Existence of strictly positive parameters (`N ≥ 1`) for which the closed-loop ATC denominator
is plant stable while the open-loop ATC denominator factor `D_ATC(s) D_H(s)^N` is not plant
stable, refuting necessity in the ATC virtual-ring plant stability decomposition. -/
theorem atc_plant_stable_necessity_false :
    ∃ (α β βB κ σ αH βH κH τ : ℝ) (N : ℕ),
      0 < α ∧ 0 < β ∧ 0 < βB ∧ 0 < κ ∧ 0 < σ ∧
        0 < αH ∧ 0 < βH ∧ 0 < κH ∧ 0 < τ ∧ 1 ≤ N ∧
        IsPlantStable (atcClosedDenom α β βB κ σ αH βH κH τ N) ∧
        ¬ IsPlantStable (fun s ↦ atcLinkDenom α β βB κ σ s * hvCharDenom αH βH κH τ s ^ N) := by
  obtain ⟨hσ, hκ, hβB⟩ := atcCex_params_pos
  exact ⟨1, 2, atcCexBetaB, atcCexKappa, atcCexSigma, 1, 2000, 2000, 1 / 100000, 1,
    by norm_num, by norm_num, hβB, hκ, hσ, by norm_num, by norm_num, by norm_num, by norm_num,
    le_rfl, atcCex_closed_plantStable, atcCex_not_open_plantStable.2⟩

/-- When `β_B = 0`, the ATC string stability boundary at wave number `K` reduces directly to the
ACC string stability boundary. -/
theorem atc_string_boundary_betaB_zero (α β κ σ : ℝ) (Γ : ℂ → ℂ) (ω K : ℝ) :
    atcHeadToTailTF (atcFwdLinkTF α β 0 κ σ) (atcBwdLinkTF α β 0 κ σ) Γ (Complex.I * ω) =
        Complex.exp (-Complex.I * K) ↔
      accHeadToTailTF (accLinkTF α β κ σ) Γ (Complex.I * ω) = Complex.exp (-Complex.I * K) := by
  rw [(atcHeadToTailTF_betaB_zero α β κ σ Γ (Complex.I * ω)).2.2]

/-- When `β_B = 0`, the ATC `IsStringBoundary` predicate reduces to the ACC `IsStringBoundary`
predicate. -/
theorem atc_isStringBoundary_betaB_zero (α β κ σ : ℝ) (Γ : ℂ → ℂ) (ω : ℝ) :
    IsStringBoundary (atcHeadToTailTF (atcFwdLinkTF α β 0 κ σ) (atcBwdLinkTF α β 0 κ σ) Γ) ω ↔
      IsStringBoundary (accHeadToTailTF (accLinkTF α β κ σ) Γ) ω := by
  simp only [isStringBoundary_iff, (atcHeadToTailTF_betaB_zero α β κ σ Γ (Complex.I * ω)).2.2]

/-- When `β_B = 0`, `IsStringStable` for ATC reduces directly to `IsStringStable` for ACC. -/
theorem atc_isStringStable_betaB_zero (α β κ σ : ℝ) (Γ : ℂ → ℂ) :
    IsStringStable (atcHeadToTailTF (atcFwdLinkTF α β 0 κ σ) (atcBwdLinkTF α β 0 κ σ) Γ) ↔
      IsStringStable (accHeadToTailTF (accLinkTF α β κ σ) Γ) := by
  simp only [isStringStable_iff]
  refine forall₂_congr fun ω _ ↦ ?_
  rw [(atcHeadToTailTF_betaB_zero α β κ σ Γ (Complex.I * ω)).2.2]

end Papers.arxiv_2204_11177
end
