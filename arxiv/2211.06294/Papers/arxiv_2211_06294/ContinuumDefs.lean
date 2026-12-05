module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Nassar, Andrew N. Norris, Guoliang
   Huang, "Waves over a periodic progressive modulation: A python tutorial", arXiv:2211.06294,
   https://arxiv.org/abs/2211.06294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuum Material Profiles, Fictitious Medium, and Dispersion Shearing Definitions

This module provides the shared canonical continuum definitions from Section 4 (lines 562--701) of
Nassar, Norris, and Huang (`arXiv:2211.06294v1`), proved under standard Lean axioms:

1. **Local material profiles and unit-cell averages**:
   local speed of sound `localSoundSpeed k ρ x = √(k x / ρ x)`, local acoustic impedance
   `localImpedance k ρ x = ρ x * localSoundSpeed k ρ x`, and unit-cell average
   `cellAvg L f = L⁻¹ * ∫ x in 0..L, f x`.
2. **Fictitious non-modulated medium**:
   transformed tension/stiffness `fictitiousStiff k ρ c x = k x * (s(x)^2 - c^2) / s(x)^2` and
   transformed mass density `fictitiousDensity k ρ c x = ρ x * s(x)^2 / (s(x)^2 - c^2)`, together
   with product invariance `k̄ * ρ̄ = k * ρ` and impedance-factor identities.
3. **Dispersion shearing transformation**:
   modulated frequency `shearedFreq k ρ L c Ω Q` and modulated wavenumber
   `shearedWavenumber k ρ L c Ω Q` over complex `(Q, Ω)` and real `(Q, Ω)` specializations.

## Main declarations

* `Papers.arxiv_2211_06294.localSoundSpeed`, `Papers.arxiv_2211_06294.localImpedance`,
  `Papers.arxiv_2211_06294.cellAvg`.
* `Papers.arxiv_2211_06294.fictitiousStiff`, `Papers.arxiv_2211_06294.fictitiousDensity`,
  `Papers.arxiv_2211_06294.fictitiousStiff_mul_fictitiousDensity`.
* `Papers.arxiv_2211_06294.shearedFreq`, `Papers.arxiv_2211_06294.shearedWavenumber`,
  `Papers.arxiv_2211_06294.realShearedFreq`, `Papers.arxiv_2211_06294.realShearedWavenumber`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.06294v1`), Section 4.3
(, , lines 608--653).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2211_06294

noncomputable section

/-- Local speed of sound `s(x) = √(k(x) / ρ(x))` of a 1D continuum with tension/modulus `k` and
mass density `ρ`. -/
def localSoundSpeed (k ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (k x / ρ x)

theorem localSoundSpeed_def (k ρ : ℝ → ℝ) :
    localSoundSpeed k ρ = fun x ↦ Real.sqrt (k x / ρ x) := by rfl

@[simp, grind =] theorem localSoundSpeed_apply (k ρ : ℝ → ℝ) (x : ℝ) :
    localSoundSpeed k ρ x = Real.sqrt (k x / ρ x) := by rfl

/-- When `0 < k x` and `0 < ρ x`, `localSoundSpeed k ρ x` is strictly positive. -/
theorem localSoundSpeed_pos {k ρ : ℝ → ℝ} {x : ℝ} (hk : 0 < k x) (hρ : 0 < ρ x) :
    0 < localSoundSpeed k ρ x :=
  Real.sqrt_pos.2 (div_pos hk hρ)

/-- When `0 ≤ k x` and `0 < ρ x`, `(localSoundSpeed k ρ x) ^ 2 = k x / ρ x`. -/
theorem sq_localSoundSpeed {k ρ : ℝ → ℝ} {x : ℝ} (hk : 0 ≤ k x) (hρ : 0 < ρ x) :
    localSoundSpeed k ρ x ^ 2 = k x / ρ x :=
  Real.sq_sqrt (div_nonneg hk hρ.le)

/-- Local acoustic impedance `z(x) = ρ(x) * s(x)`. -/
def localImpedance (k ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ρ x * localSoundSpeed k ρ x

theorem localImpedance_def (k ρ : ℝ → ℝ) :
    localImpedance k ρ = fun x ↦ ρ x * localSoundSpeed k ρ x := by rfl

@[simp, grind =] theorem localImpedance_apply (k ρ : ℝ → ℝ) (x : ℝ) :
    localImpedance k ρ x = ρ x * localSoundSpeed k ρ x := by rfl

/-- When `0 < k x` and `0 < ρ x`, `localImpedance k ρ x = √(k x * ρ x)` is strictly positive. -/
theorem localImpedance_pos {k ρ : ℝ → ℝ} {x : ℝ} (hk : 0 < k x) (hρ : 0 < ρ x) :
    0 < localImpedance k ρ x :=
  mul_pos hρ (localSoundSpeed_pos hk hρ)

/-- Spatial unit-cell average `⟨f⟩ = L⁻¹ * ∫ x in 0..L, f x` over `[0, L]`. -/
def cellAvg (L : ℝ) (f : ℝ → ℝ) : ℝ :=
  L⁻¹ * ∫ x in (0 : ℝ)..L, f x

theorem cellAvg_def (L : ℝ) (f : ℝ → ℝ) :
    cellAvg L f = L⁻¹ * ∫ x in (0 : ℝ)..L, f x := by rfl

@[simp, grind =] theorem cellAvg_apply (L : ℝ) (f : ℝ → ℝ) :
    cellAvg L f = L⁻¹ * ∫ x in (0 : ℝ)..L, f x := by rfl

/-- Unit-cell average of a constant function `x ↦ a` equals `a` when `L ≠ 0`. -/
theorem cellAvg_const {L : ℝ} (hL : L ≠ 0) (a : ℝ) :
    cellAvg L (fun _ ↦ a) = a := by
  simp [cellAvg_apply, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ hL]

/-- Transformed modulus `k̄(x) = k(x) * (s(x)^2 - c^2) / s(x)^2` of the fictitious non-modulated
medium. -/
def fictitiousStiff (k ρ : ℝ → ℝ) (c x : ℝ) : ℝ :=
  k x * (localSoundSpeed k ρ x ^ 2 - c ^ 2) / localSoundSpeed k ρ x ^ 2

theorem fictitiousStiff_def (k ρ : ℝ → ℝ) (c : ℝ) :
    fictitiousStiff k ρ c =
      fun x ↦ k x * (localSoundSpeed k ρ x ^ 2 - c ^ 2) / localSoundSpeed k ρ x ^ 2 := by rfl

@[simp, grind =] theorem fictitiousStiff_apply (k ρ : ℝ → ℝ) (c x : ℝ) :
    fictitiousStiff k ρ c x =
      k x * (localSoundSpeed k ρ x ^ 2 - c ^ 2) / localSoundSpeed k ρ x ^ 2 := by rfl

/-- Transformed density `ρ̄(x) = ρ(x) * s(x)^2 / (s(x)^2 - c^2)` of the fictitious non-modulated
medium. -/
def fictitiousDensity (k ρ : ℝ → ℝ) (c x : ℝ) : ℝ :=
  ρ x * localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)

theorem fictitiousDensity_def (k ρ : ℝ → ℝ) (c : ℝ) :
    fictitiousDensity k ρ c =
      fun x ↦ ρ x * localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2) := by rfl

@[simp, grind =] theorem fictitiousDensity_apply (k ρ : ℝ → ℝ) (c x : ℝ) :
    fictitiousDensity k ρ c x =
      ρ x * localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2) := by rfl

/-- Product invariance `k̄(x) * ρ̄(x) = k(x) * ρ(x)` whenever `0 < k(x)`, `0 < ρ(x)`, and
`s(x)^2 ≠ c^2`. -/
theorem fictitiousStiff_mul_fictitiousDensity {k ρ : ℝ → ℝ} {c x : ℝ}
    (hk : 0 < k x) (hρ : 0 < ρ x) (hne : localSoundSpeed k ρ x ^ 2 ≠ c ^ 2) :
    fictitiousStiff k ρ c x * fictitiousDensity k ρ c x = k x * ρ x := by
  have hs : localSoundSpeed k ρ x ≠ 0 := (localSoundSpeed_pos hk hρ).ne'
  have hdiff : localSoundSpeed k ρ x ^ 2 - c ^ 2 ≠ 0 := sub_ne_zero.2 hne
  rw [fictitiousStiff_apply, fictitiousDensity_apply]
  field_simp [hs, hdiff]

/-- Complex dispersion shearing map for frequency:
`ω = Ω + Ω * ⟨c^2 / (s^2 - c^2)⟩ + c * Q`. -/
def shearedFreq (k ρ : ℝ → ℝ) (L c : ℝ) (Ω Q : ℂ) : ℂ :=
  Ω + Ω * (cellAvg L (fun x ↦ c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) : ℂ) + (c : ℂ) * Q

theorem shearedFreq_def (k ρ : ℝ → ℝ) (L c : ℝ) :
    shearedFreq k ρ L c = fun Ω Q ↦
      Ω + Ω * (cellAvg L (fun x ↦ c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) : ℂ) +
        (c : ℂ) * Q := by rfl

@[simp, grind =] theorem shearedFreq_apply (k ρ : ℝ → ℝ) (L c : ℝ) (Ω Q : ℂ) :
    shearedFreq k ρ L c Ω Q =
      Ω + Ω * (cellAvg L (fun x ↦ c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) : ℂ) +
        (c : ℂ) * Q := by rfl

/-- Complex dispersion shearing map for wavenumber:
`q = Q + Ω * ⟨c / (s^2 - c^2)⟩`. -/
def shearedWavenumber (k ρ : ℝ → ℝ) (L c : ℝ) (Ω Q : ℂ) : ℂ :=
  Q + Ω * (cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) : ℂ)

theorem shearedWavenumber_def (k ρ : ℝ → ℝ) (L c : ℝ) :
    shearedWavenumber k ρ L c = fun Ω Q ↦
      Q + Ω * (cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) : ℂ) := by rfl

@[simp, grind =] theorem shearedWavenumber_apply (k ρ : ℝ → ℝ) (L c : ℝ) (Ω Q : ℂ) :
    shearedWavenumber k ρ L c Ω Q =
      Q + Ω * (cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) : ℂ) := by rfl

/-- Real dispersion shearing map for frequency:
`ω = Ω + Ω * ⟨c^2 / (s^2 - c^2)⟩ + c * Q`. -/
def realShearedFreq (k ρ : ℝ → ℝ) (L c Ω Q : ℝ) : ℝ :=
  Ω + Ω * cellAvg L (fun x ↦ c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) + c * Q

theorem realShearedFreq_def (k ρ : ℝ → ℝ) (L c : ℝ) :
    realShearedFreq k ρ L c = fun Ω Q ↦
      Ω + Ω * cellAvg L (fun x ↦ c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) + c * Q := by rfl

@[simp, grind =] theorem realShearedFreq_apply (k ρ : ℝ → ℝ) (L c Ω Q : ℝ) :
    realShearedFreq k ρ L c Ω Q =
      Ω + Ω * cellAvg L (fun x ↦ c ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) + c * Q := by rfl

/-- Real dispersion shearing map for wavenumber:
`q = Q + Ω * ⟨c / (s^2 - c^2)⟩`. -/
def realShearedWavenumber (k ρ : ℝ → ℝ) (L c Ω Q : ℝ) : ℝ :=
  Q + Ω * cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))

theorem realShearedWavenumber_def (k ρ : ℝ → ℝ) (L c : ℝ) :
    realShearedWavenumber k ρ L c = fun Ω Q ↦
      Q + Ω * cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) := by rfl

@[simp, grind =] theorem realShearedWavenumber_apply (k ρ : ℝ → ℝ) (L c Ω Q : ℝ) :
    realShearedWavenumber k ρ L c Ω Q =
      Q + Ω * cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) := by rfl

/-- Compatibility between `realShearedFreq` and `shearedFreq` on real `(Ω, Q)`. -/
theorem ofReal_realShearedFreq (k ρ : ℝ → ℝ) (L c Ω Q : ℝ) :
    (realShearedFreq k ρ L c Ω Q : ℂ) = shearedFreq k ρ L c Ω Q := by
  simp [realShearedFreq_apply, shearedFreq_apply]

/-- Compatibility between `realShearedWavenumber` and `shearedWavenumber` on real `(Ω, Q)`. -/
theorem ofReal_realShearedWavenumber (k ρ : ℝ → ℝ) (L c Ω Q : ℝ) :
    (realShearedWavenumber k ρ L c Ω Q : ℂ) = shearedWavenumber k ρ L c Ω Q := by
  simp [realShearedWavenumber_apply, shearedWavenumber_apply]

end

end Papers.arxiv_2211_06294
