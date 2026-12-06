module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zulkarnain, H. Susanto, C. G. Antonopoulos,
   "Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices",
   arXiv:2212.05644, https://arxiv.org/abs/2212.05644v1, DOI:
   https://doi.org/10.1016/j.chaos.2022.112850. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two Normal-Mode Multiple-Scale Expansions for Disordered FPUT Lattices

This module formalizes the two normal-mode differential equations, slow-time envelope ODE, and
multiple-scale solvability derivation (secular cancellations and initial-value correspondence) from
Section 4.1 of Zulkarnain, H. Susanto, and C. G. Antonopoulos, *Energy-recurrence Breakdown and
Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices* (`arXiv:2212.05644v1`).

## Main declarations

* `Papers.arxiv_2212_05644.TwoModeCoeffs`, `Papers.arxiv_2212_05644.IsTwoModeSol`,
  `Papers.arxiv_2212_05644.isTwoModeSol_def`, `Papers.arxiv_2212_05644.isTwoModeSol_iff`,
  `Papers.arxiv_2212_05644.isTwoModeSol_iff_second_order`: two normal-mode ODE and first/second-
  order equivalence.
* `Papers.arxiv_2212_05644.EnvelopeCoeffs`, `Papers.arxiv_2212_05644.envelopeCoeffsOfTwoMode`,
  `Papers.arxiv_2212_05644.envelopeRHS`, `Papers.arxiv_2212_05644.IsEnvelopeSolOn`,
  `Papers.arxiv_2212_05644.IsEnvelopeSol`, `Papers.arxiv_2212_05644.isEnvelopeSol_iff_mul_I`,
  `Papers.arxiv_2212_05644.IsEnvelopeSol.on`, `Papers.arxiv_2212_05644.IsEnvelopeSolOn.mono`,
  `Papers.arxiv_2212_05644.IsEnvelopeSol.differentiable_deriv`: envelope ODE and regularity
  bootstrap.
* `Papers.arxiv_2212_05644.msMode1Leading`, `Papers.arxiv_2212_05644.msMode2Leading`,
  `Papers.arxiv_2212_05644.msMode1Leading_eq_detuned_sum`,
  `Papers.arxiv_2212_05644.msMode2Leading_eq_detuned_sum`,
  `Papers.arxiv_2212_05644.msMode1Leading_second_deriv_add`,
  `Papers.arxiv_2212_05644.msMode2Leading_second_deriv_add`,
  `Papers.arxiv_2212_05644.msMode1Leading_residual_of_isEnvelopeSol`,
  `Papers.arxiv_2212_05644.msMode2Leading_residual_of_isEnvelopeSol`,
  `Papers.arxiv_2212_05644.msMode1Leading_zero`,
  `Papers.arxiv_2212_05644.msMode2Leading_zero`,
  `Papers.arxiv_2212_05644.deriv_msMode1Leading_zero_of_isEnvelopeSol`,
  `Papers.arxiv_2212_05644.deriv_msMode2Leading_zero_of_isEnvelopeSol`: multiple-scale identities
  and initial data.

## Source correspondence

Covers `fput_csf_arXiv.tex`, Section 4.1 (`lines 319–361`):
- Eqs. (13a)–(13b) (`lines 322–329`): `TwoModeCoeffs`, `IsTwoModeSol`,
  `isTwoModeSol_iff_second_order`.
- Eqs. (14)–(16) (`lines 334–357`): `EnvelopeCoeffs`,
  `envelopeCoeffsOfTwoMode`, `envelopeRHS`, `IsEnvelopeSol`, `isEnvelopeSol_iff_mul_I`,
  `msMode1Leading`, `msMode2Leading`, `msMode1Leading_residual_of_isEnvelopeSol`,
  `msMode2Leading_residual_of_isEnvelopeSol`.
- Eqs. (17)–(18) (`lines 357–361`): `msMode1Leading_zero`,
  `msMode2Leading_zero`, `deriv_msMode1Leading_zero_of_isEnvelopeSol`,
  `deriv_msMode2Leading_zero_of_isEnvelopeSol`.

## Formalization Notes

* Lines 344–356 (Eqs. (15)–(16)): `msMode1Leading` and `msMode2Leading` use the rotating-frame
  phase shift `q_j(ε t) * exp(i (ω_j + ε) t)` (`(q_j(T) * exp(i T)) * exp(i ω_j t)`) so that
  solvability cancellations match the autonomous form `i q_j' = q_j + ...` in Eqs. (16a)–(16b).
-/

public section

namespace Papers.arxiv_2212_05644

open Filter Set
open scoped Topology

/-! ### 1. Two normal-mode ODE -/

/-- Coefficients of the two normal-mode quadratic oscillator equations: linear frequencies
`ω₁`, `ω₂` and quadratic couplings `A₁, A₂, A₃` (first mode) and `B₁, B₂, B₃` (second mode). -/
@[ext]
structure TwoModeCoeffs where
  /-- Linear frequency of the first normal mode. -/
  ω₁ : ℝ
  /-- Linear frequency of the second normal mode. -/
  ω₂ : ℝ
  /-- Coefficient of `Q₁ ^ 2` in the first-mode equation. -/
  A₁ : ℝ
  /-- Coefficient of `Q₂ ^ 2` in the first-mode equation. -/
  A₂ : ℝ
  /-- Coefficient of `Q₁ * Q₂` in the first-mode equation. -/
  A₃ : ℝ
  /-- Coefficient of `Q₁ ^ 2` in the second-mode equation. -/
  B₁ : ℝ
  /-- Coefficient of `Q₂ ^ 2` in the second-mode equation. -/
  B₂ : ℝ
  /-- Coefficient of `Q₁ * Q₂` in the second-mode equation. -/
  B₃ : ℝ

/-- First-order solution predicate for the two normal-mode quadratic oscillator ODE with
perturbation parameter `ε`. -/
def IsTwoModeSol (c : TwoModeCoeffs) (ε : ℝ) (Q₁ Q₂ P₁ P₂ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt Q₁ (P₁ t) t ∧ HasDerivAt Q₂ (P₂ t) t ∧
    HasDerivAt P₁ (-(c.ω₁ ^ 2) * Q₁ t +
      ε * (c.A₁ * (Q₁ t) ^ 2 + c.A₂ * (Q₂ t) ^ 2 + c.A₃ * Q₁ t * Q₂ t)) t ∧
    HasDerivAt P₂ (-(c.ω₂ ^ 2) * Q₂ t +
      ε * (c.B₁ * (Q₁ t) ^ 2 + c.B₂ * (Q₂ t) ^ 2 + c.B₃ * Q₁ t * Q₂ t)) t

/-- Definitional expansion of `IsTwoModeSol`. -/
theorem isTwoModeSol_def (c : TwoModeCoeffs) (ε : ℝ) (Q₁ Q₂ P₁ P₂ : ℝ → ℝ) :
    IsTwoModeSol c ε Q₁ Q₂ P₁ P₂ = (∀ t : ℝ, HasDerivAt Q₁ (P₁ t) t ∧ HasDerivAt Q₂ (P₂ t) t ∧
      HasDerivAt P₁ (-(c.ω₁ ^ 2) * Q₁ t +
        ε * (c.A₁ * (Q₁ t) ^ 2 + c.A₂ * (Q₂ t) ^ 2 + c.A₃ * Q₁ t * Q₂ t)) t ∧
      HasDerivAt P₂ (-(c.ω₂ ^ 2) * Q₂ t +
        ε * (c.B₁ * (Q₁ t) ^ 2 + c.B₂ * (Q₂ t) ^ 2 + c.B₃ * Q₁ t * Q₂ t)) t) := by rfl

/-- Characterization of `IsTwoModeSol`. -/
@[simp, grind =] theorem isTwoModeSol_iff (c : TwoModeCoeffs) (ε : ℝ) (Q₁ Q₂ P₁ P₂ : ℝ → ℝ) :
    IsTwoModeSol c ε Q₁ Q₂ P₁ P₂ ↔ (∀ t : ℝ, HasDerivAt Q₁ (P₁ t) t ∧ HasDerivAt Q₂ (P₂ t) t ∧
      HasDerivAt P₁ (-(c.ω₁ ^ 2) * Q₁ t +
        ε * (c.A₁ * (Q₁ t) ^ 2 + c.A₂ * (Q₂ t) ^ 2 + c.A₃ * Q₁ t * Q₂ t)) t ∧
      HasDerivAt P₂ (-(c.ω₂ ^ 2) * Q₂ t +
        ε * (c.B₁ * (Q₁ t) ^ 2 + c.B₂ * (Q₂ t) ^ 2 + c.B₃ * Q₁ t * Q₂ t)) t) := Iff.rfl

/-- Equivalence between `IsTwoModeSol` and the second-order ODE with `Pᵢ = deriv Qᵢ`. -/
theorem isTwoModeSol_iff_second_order (c : TwoModeCoeffs) (ε : ℝ) (Q₁ Q₂ P₁ P₂ : ℝ → ℝ) :
    IsTwoModeSol c ε Q₁ Q₂ P₁ P₂ ↔
      P₁ = deriv Q₁ ∧ P₂ = deriv Q₂ ∧ ∀ t : ℝ, DifferentiableAt ℝ Q₁ t ∧ DifferentiableAt ℝ Q₂ t ∧
        HasDerivAt (deriv Q₁) (-(c.ω₁ ^ 2) * Q₁ t +
          ε * (c.A₁ * (Q₁ t) ^ 2 + c.A₂ * (Q₂ t) ^ 2 + c.A₃ * Q₁ t * Q₂ t)) t ∧
        HasDerivAt (deriv Q₂) (-(c.ω₂ ^ 2) * Q₂ t +
          ε * (c.B₁ * (Q₁ t) ^ 2 + c.B₂ * (Q₂ t) ^ 2 + c.B₃ * Q₁ t * Q₂ t)) t := by
  constructor
  · intro h; refine ⟨funext fun t ↦ ((h t).1.deriv).symm, funext fun t ↦ ((h t).2.1.deriv).symm,
      fun t ↦ ⟨(h t).1.differentiableAt, (h t).2.1.differentiableAt, ?_, ?_⟩⟩
    · rw [show deriv Q₁ = P₁ from funext fun s ↦ (h s).1.deriv]; exact (h t).2.2.1
    · rw [show deriv Q₂ = P₂ from funext fun s ↦ (h s).2.1.deriv]; exact (h t).2.2.2
  · rintro ⟨rfl, rfl, h⟩ t
    exact ⟨(h t).1.hasDerivAt, (h t).2.1.hasDerivAt, (h t).2.2.1, (h t).2.2.2⟩

/-! ### 2. Envelope ODE and Multiple-Scale Solvability -/

/-- Nonlinear coupling coefficients `(Atilde, Btilde)` of the slow-time envelope ODE. -/
@[ext]
structure EnvelopeCoeffs where
  /-- Effective coupling in the first envelope equation. -/
  Atilde : ℝ
  /-- Effective coupling in the second envelope equation. -/
  Btilde : ℝ

/-- Envelope coefficients induced by two normal-mode coefficients: `Atilde = A₃ / (2 * ω₁)`
and `Btilde = B₁ / (2 * ω₂)`. -/
noncomputable def envelopeCoeffsOfTwoMode (c : TwoModeCoeffs) : EnvelopeCoeffs :=
  ⟨c.A₃ / (2 * c.ω₁), c.B₁ / (2 * c.ω₂)⟩

/-- Definitional formula for `envelopeCoeffsOfTwoMode`. -/
theorem envelopeCoeffsOfTwoMode_def : envelopeCoeffsOfTwoMode = fun c : TwoModeCoeffs ↦
    (⟨c.A₃ / (2 * c.ω₁), c.B₁ / (2 * c.ω₂)⟩ : EnvelopeCoeffs) := by rfl

/-- Evaluation of `envelopeCoeffsOfTwoMode`. -/
@[simp, grind =] theorem envelopeCoeffsOfTwoMode_apply (c : TwoModeCoeffs) :
    envelopeCoeffsOfTwoMode c = ⟨c.A₃ / (2 * c.ω₁), c.B₁ / (2 * c.ω₂)⟩ := by rfl

/-- Right-hand side vector field of the slow-time envelope ODE in explicit derivative form
`q₁' = -i * (q₁ + Atilde * conj q₁ * q₂)`, `q₂' = -i * (q₂ + Btilde * q₁^2)`. -/
def envelopeRHS (e : EnvelopeCoeffs) (q₁ q₂ : ℂ) : ℂ × ℂ :=
  (-Complex.I * (q₁ + e.Atilde * star q₁ * q₂), -Complex.I * (q₂ + e.Btilde * q₁ ^ 2))

/-- Definitional formula for `envelopeRHS`. -/
theorem envelopeRHS_def (e : EnvelopeCoeffs) : envelopeRHS e = fun q₁ q₂ ↦
    (-Complex.I * (q₁ + e.Atilde * star q₁ * q₂), -Complex.I * (q₂ + e.Btilde * q₁ ^ 2)) := by rfl

/-- Pointwise evaluation formula for `envelopeRHS`. -/
@[simp, grind =] theorem envelopeRHS_apply (e : EnvelopeCoeffs) (q₁ q₂ : ℂ) :
    envelopeRHS e q₁ q₂ =
      (-Complex.I * (q₁ + e.Atilde * star q₁ * q₂), -Complex.I * (q₂ + e.Btilde * q₁ ^ 2)) := by rfl

/-- Local solution predicate for the envelope ODE on the half-open interval `[0, T)`. -/
def IsEnvelopeSolOn (e : EnvelopeCoeffs) (q₁ q₂ : ℝ → ℂ) (T : ℝ) : Prop :=
  ContinuousOn q₁ (Ico 0 T) ∧ ContinuousOn q₂ (Ico 0 T) ∧ ∀ t ∈ Ioo 0 T,
    HasDerivAt q₁ (envelopeRHS e (q₁ t) (q₂ t)).1 t ∧
      HasDerivAt q₂ (envelopeRHS e (q₁ t) (q₂ t)).2 t

/-- Definitional expansion of `IsEnvelopeSolOn`. -/
theorem isEnvelopeSolOn_def (e : EnvelopeCoeffs) (q₁ q₂ : ℝ → ℂ) (T : ℝ) :
    IsEnvelopeSolOn e q₁ q₂ T = (ContinuousOn q₁ (Ico 0 T) ∧ ContinuousOn q₂ (Ico 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt q₁ (envelopeRHS e (q₁ t) (q₂ t)).1 t ∧
        HasDerivAt q₂ (envelopeRHS e (q₁ t) (q₂ t)).2 t) := by rfl

/-- Characterization of `IsEnvelopeSolOn`. -/
@[simp, grind =] theorem isEnvelopeSolOn_iff (e : EnvelopeCoeffs) (q₁ q₂ : ℝ → ℂ) (T : ℝ) :
    IsEnvelopeSolOn e q₁ q₂ T ↔ (ContinuousOn q₁ (Ico 0 T) ∧ ContinuousOn q₂ (Ico 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt q₁ (envelopeRHS e (q₁ t) (q₂ t)).1 t ∧
        HasDerivAt q₂ (envelopeRHS e (q₁ t) (q₂ t)).2 t) := Iff.rfl

/-- Restricts a local envelope solution from `[0, T₂)` to `[0, T₁)` when `T₁ ≤ T₂`. -/
theorem IsEnvelopeSolOn.mono {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ} {T₁ T₂ : ℝ}
    (hsol : IsEnvelopeSolOn e q₁ q₂ T₂) (hT : T₁ ≤ T₂) : IsEnvelopeSolOn e q₁ q₂ T₁ :=
  ⟨hsol.1.mono (Ico_subset_Ico_right hT), hsol.2.1.mono (Ico_subset_Ico_right hT),
    fun t ht ↦ hsol.2.2 t ⟨ht.1, ht.2.trans_le hT⟩⟩

/-- Global solution predicate for the envelope ODE on all of `ℝ`. -/
def IsEnvelopeSol (e : EnvelopeCoeffs) (q₁ q₂ : ℝ → ℂ) : Prop :=
  ∀ T : ℝ, HasDerivAt q₁ (envelopeRHS e (q₁ T) (q₂ T)).1 T ∧
    HasDerivAt q₂ (envelopeRHS e (q₁ T) (q₂ T)).2 T

/-- Definitional expansion of `IsEnvelopeSol`. -/
theorem isEnvelopeSol_def (e : EnvelopeCoeffs) (q₁ q₂ : ℝ → ℂ) :
    IsEnvelopeSol e q₁ q₂ = (∀ T : ℝ, HasDerivAt q₁ (envelopeRHS e (q₁ T) (q₂ T)).1 T ∧
      HasDerivAt q₂ (envelopeRHS e (q₁ T) (q₂ T)).2 T) := by rfl

/-- Characterization of `IsEnvelopeSol`. -/
@[simp, grind =] theorem isEnvelopeSol_iff (e : EnvelopeCoeffs) (q₁ q₂ : ℝ → ℂ) :
    IsEnvelopeSol e q₁ q₂ ↔ (∀ T : ℝ, HasDerivAt q₁ (envelopeRHS e (q₁ T) (q₂ T)).1 T ∧
      HasDerivAt q₂ (envelopeRHS e (q₁ T) (q₂ T)).2 T) := Iff.rfl

/-- Any global envelope solution restricts to a local envelope solution on `[0, T)`. -/
theorem IsEnvelopeSol.on {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ}
    (hsol : IsEnvelopeSol e q₁ q₂) (T : ℝ) : IsEnvelopeSolOn e q₁ q₂ T :=
  ⟨fun t _ ↦ (hsol t).1.continuousAt.continuousWithinAt,
    fun t _ ↦ (hsol t).2.continuousAt.continuousWithinAt, fun t _ ↦ hsol t⟩

private lemma mul_I_eq_iff_eq_neg_I_mul (z w : ℂ) : Complex.I * z = w ↔ z = -Complex.I * w := by
  constructor <;> intro h
  · calc z = (-Complex.I * Complex.I) * z := by simp
      _ = -Complex.I * (Complex.I * z) := by ring
      _ = -Complex.I * w := by rw [h]
  · calc Complex.I * z = Complex.I * (-Complex.I * w) := by rw [h]
      _ = (-(Complex.I * Complex.I)) * w := by ring
      _ = w := by simp

/-- Equivalence between `IsEnvelopeSol` and the `i * dq_k/dT = ...` form of the envelope ODE. -/
theorem isEnvelopeSol_iff_mul_I (e : EnvelopeCoeffs) (q₁ q₂ : ℝ → ℂ) :
    IsEnvelopeSol e q₁ q₂ ↔
      ∀ T : ℝ, DifferentiableAt ℝ q₁ T ∧ DifferentiableAt ℝ q₂ T ∧
        Complex.I * deriv q₁ T = q₁ T + e.Atilde * star (q₁ T) * q₂ T ∧
        Complex.I * deriv q₂ T = q₂ T + e.Btilde * (q₁ T) ^ 2 := by
  constructor
  · intro h T; refine ⟨(h T).1.differentiableAt, (h T).2.differentiableAt, ?_, ?_⟩
    · rw [mul_I_eq_iff_eq_neg_I_mul, (h T).1.deriv]; simp
    · rw [mul_I_eq_iff_eq_neg_I_mul, (h T).2.deriv]; simp
  · intro h T; refine ⟨?_, ?_⟩
    · simpa [envelopeRHS_apply, (mul_I_eq_iff_eq_neg_I_mul _ _).mp (h T).2.2.1] using
        (h T).1.hasDerivAt
    · simpa [envelopeRHS_apply, (mul_I_eq_iff_eq_neg_I_mul _ _).mp (h T).2.2.2] using
        (h T).2.1.hasDerivAt

/-- Second-order differentiability bootstrap: any global solution `(q₁, q₂)` of `IsEnvelopeSol`
has differentiable first derivatives `deriv q₁` and `deriv q₂` everywhere. -/
theorem IsEnvelopeSol.differentiable_deriv {e : EnvelopeCoeffs} {q₁ q₂ : ℝ → ℂ}
    (hsol : IsEnvelopeSol e q₁ q₂) : Differentiable ℝ (deriv q₁) ∧ Differentiable ℝ (deriv q₂) := by
  have hd₁ : deriv q₁ = fun T ↦ -Complex.I * (q₁ T + e.Atilde * star (q₁ T) * q₂ T) :=
    funext fun T ↦ by simpa [envelopeRHS_apply] using (hsol T).1.deriv
  have hd₂ : deriv q₂ = fun T ↦ -Complex.I * (q₂ T + e.Btilde * (q₁ T) ^ 2) :=
    funext fun T ↦ by simpa [envelopeRHS_apply] using (hsol T).2.deriv
  constructor
  · rw [hd₁]; intro T; exact (((hsol T).1.add (((hsol T).1.star.const_mul (e.Atilde : ℂ)).mul
      (hsol T).2)).const_mul (-Complex.I)).differentiableAt
  · rw [hd₂]; intro T; exact (((hsol T).2.add (((hsol T).1.pow 2).const_mul
      (e.Btilde : ℂ))).const_mul (-Complex.I)).differentiableAt

/-- Leading-order multiple-scale ansatz for the first normal mode under the rotating-frame
gauge `(q₁(T) * e^{i T}) * e^{i ω₁ t} = q₁(ε t) * e^{i (ω₁ + ε) t}`. -/
noncomputable def msMode1Leading (ω₁ : ℝ) (q₁ : ℝ → ℂ) (ε t : ℝ) : ℝ :=
  2 * (q₁ (ε * t) * Complex.exp (Complex.I * (ω₁ + ε) * t)).re

/-- Definitional formula for `msMode1Leading`. -/
theorem msMode1Leading_def (ω₁ : ℝ) (q₁ : ℝ → ℂ) (ε : ℝ) : msMode1Leading ω₁ q₁ ε = fun t ↦
    2 * (q₁ (ε * t) * Complex.exp (Complex.I * (ω₁ + ε) * t)).re := by rfl

/-- Pointwise evaluation formula for `msMode1Leading`. -/
@[simp, grind =] theorem msMode1Leading_apply (ω₁ : ℝ) (q₁ : ℝ → ℂ) (ε t : ℝ) :
    msMode1Leading ω₁ q₁ ε t = 2 * (q₁ (ε * t) * Complex.exp (Complex.I * (ω₁ + ε) * t)).re :=
  by rfl

/-- Leading-order multiple-scale ansatz for the second normal mode under the rotating-frame
gauge `(q₂(T) * e^{i T}) * e^{i ω₂ t} = q₂(ε t) * e^{i (ω₂ + ε) t}`. -/
noncomputable def msMode2Leading (ω₂ : ℝ) (q₂ : ℝ → ℂ) (ε t : ℝ) : ℝ :=
  2 * (q₂ (ε * t) * Complex.exp (Complex.I * (ω₂ + ε) * t)).re

/-- Definitional formula for `msMode2Leading`. -/
theorem msMode2Leading_def (ω₂ : ℝ) (q₂ : ℝ → ℂ) (ε : ℝ) : msMode2Leading ω₂ q₂ ε = fun t ↦
    2 * (q₂ (ε * t) * Complex.exp (Complex.I * (ω₂ + ε) * t)).re := by rfl

/-- Pointwise evaluation formula for `msMode2Leading`. -/
@[simp, grind =] theorem msMode2Leading_apply (ω₂ : ℝ) (q₂ : ℝ → ℂ) (ε t : ℝ) :
    msMode2Leading ω₂ q₂ ε t = 2 * (q₂ (ε * t) * Complex.exp (Complex.I * (ω₂ + ε) * t)).re :=
  by rfl

private lemma ofReal_two_mul_re (z : ℂ) : ((2 * z.re : ℝ) : ℂ) = z + star z := by
  apply Complex.ext <;> [simp only [Complex.ofReal_re, Complex.add_re, Complex.star_def,
    Complex.conj_re]; simp]
  ring

private lemma conj_exp_I_mul_real (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp

private lemma detuned_mode_eq (ω : ℝ) (q : ℝ → ℂ) (ε t : ℝ) :
    2 * (q (ε * t) * Complex.exp (Complex.I * (ω + ε) * t)).re =
      (q (ε * t) * Complex.exp (Complex.I * (ε * t)) * Complex.exp (Complex.I * ω * t) +
        star (q (ε * t) * Complex.exp (Complex.I * (ε * t))) *
          Complex.exp (-Complex.I * ω * t)).re := by
  have hE : Complex.exp (Complex.I * (ε * t)) * Complex.exp (Complex.I * ω * t) =
      Complex.exp (Complex.I * (ω + ε) * t) := by rw [← Complex.exp_add]; congr 1; ring
  have h1 : star (Complex.exp (Complex.I * (ε * t))) = Complex.exp (-Complex.I * (ε * t)) := by
    simpa [Complex.ofReal_mul] using conj_exp_I_mul_real (ε * t)
  have h2 : star (Complex.exp (Complex.I * (ω + ε) * t)) =
      Complex.exp (-Complex.I * (ω + ε) * t) := by
    have hc := conj_exp_I_mul_real ((ω + ε) * t)
    rwa [Complex.ofReal_mul, Complex.ofReal_add, ← mul_assoc, ← mul_assoc] at hc
  have hstar :
      star (q (ε * t) * Complex.exp (Complex.I * (ε * t))) * Complex.exp (-Complex.I * ω * t) =
        star (q (ε * t) * Complex.exp (Complex.I * (ω + ε) * t)) := by
    calc star (q (ε * t) * Complex.exp (Complex.I * (ε * t))) * Complex.exp (-Complex.I * ω * t)
        = Complex.exp (-Complex.I * (ε * t)) * star (q (ε * t)) *
            Complex.exp (-Complex.I * ω * t) := by rw [star_mul, h1]
      _ = Complex.exp (-Complex.I * (ω + ε) * t) * star (q (ε * t)) := by
            rw [mul_assoc, mul_comm (star (q (ε * t))), ← mul_assoc, ← Complex.exp_add]
            congr 2; ring
      _ = star (q (ε * t) * Complex.exp (Complex.I * (ω + ε) * t)) := by rw [star_mul, h2]
  calc 2 * (q (ε * t) * Complex.exp (Complex.I * (ω + ε) * t)).re
      = (q (ε * t) * Complex.exp (Complex.I * (ω + ε) * t) +
          star (q (ε * t) * Complex.exp (Complex.I * (ω + ε) * t))).re := by
          simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    _ = (q (ε * t) * Complex.exp (Complex.I * (ε * t)) * Complex.exp (Complex.I * ω * t) +
          star (q (ε * t) * Complex.exp (Complex.I * (ε * t))) *
            Complex.exp (-Complex.I * ω * t)).re := by rw [mul_assoc (q (ε * t)), hE, hstar]

/-- Rewrites `msMode1Leading` explicitly as the conjugate-symmetric sum
`q₁(T) e^{i T} e^{i ω₁ t} + conj (q₁(T) e^{i T}) e^{-i ω₁ t}` with `T = ε * t`. -/
theorem msMode1Leading_eq_detuned_sum (ω₁ : ℝ) (q₁ : ℝ → ℂ) (ε t : ℝ) :
    msMode1Leading ω₁ q₁ ε t =
      (q₁ (ε * t) * Complex.exp (Complex.I * (ε * t)) * Complex.exp (Complex.I * ω₁ * t) +
        star (q₁ (ε * t) * Complex.exp (Complex.I * (ε * t))) *
          Complex.exp (-Complex.I * ω₁ * t)).re := detuned_mode_eq ω₁ q₁ ε t

/-- Rewrites `msMode2Leading` explicitly as the conjugate-symmetric sum
`q₂(T) e^{i T} e^{i ω₂ t} + conj (q₂(T) e^{i T}) e^{-i ω₂ t}` with `T = ε * t`. -/
theorem msMode2Leading_eq_detuned_sum (ω₂ : ℝ) (q₂ : ℝ → ℂ) (ε t : ℝ) :
    msMode2Leading ω₂ q₂ ε t =
      (q₂ (ε * t) * Complex.exp (Complex.I * (ε * t)) * Complex.exp (Complex.I * ω₂ * t) +
        star (q₂ (ε * t) * Complex.exp (Complex.I * (ε * t))) *
          Complex.exp (-Complex.I * ω₂ * t)).re := detuned_mode_eq ω₂ q₂ ε t

private lemma hasDerivAt_complex_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).re) f'.re t := by
  simpa using! (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf)

private lemma hasDerivAt_scale {f : ℝ → ℂ} {f' : ℂ} {ε t : ℝ} (hf : HasDerivAt f f' (ε * t)) :
    HasDerivAt (fun s ↦ f (ε * s)) (ε * f') t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ε * s) ε t := by simpa using (hasDerivAt_id t).const_mul ε
  simpa [Function.comp_def, Complex.real_smul, mul_comm] using! hf.scomp t hlin

private lemma hasDerivAt_exp_I_mul {Ω t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * Ω * s))
      (Complex.I * Ω * Complex.exp (Complex.I * Ω * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * Ω * (s : ℂ)) (Complex.I * Ω) t := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (Ω : ℂ))
  simpa [mul_comm (Complex.exp _)] using hlin.cexp

private lemma hasDerivAt_modeLeading {ω : ℝ} {q q' : ℝ → ℂ} {ε t : ℝ}
    (hq : HasDerivAt q (q' (ε * t)) (ε * t)) :
    HasDerivAt (fun s ↦ 2 * (q (ε * s) * Complex.exp (Complex.I * (ω + ε) * s)).re)
      (2 * ((ε * q' (ε * t) + Complex.I * (ω + ε) * q (ε * t)) *
        Complex.exp (Complex.I * (ω + ε) * t)).re) t := by
  have hE : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (ω + ε) * s))
      (Complex.I * (ω + ε) * Complex.exp (Complex.I * (ω + ε) * t)) t := by
    simpa [Complex.ofReal_add] using (hasDerivAt_exp_I_mul (Ω := ω + ε) (t := t))
  have hprod : HasDerivAt (fun s ↦ q (ε * s) * Complex.exp (Complex.I * (ω + ε) * s))
      ((ε * q' (ε * t) + Complex.I * (ω + ε) * q (ε * t)) *
        Complex.exp (Complex.I * (ω + ε) * t)) t := by
    convert (hasDerivAt_scale hq).mul hE using 1; ring
  simpa using (hasDerivAt_complex_re hprod).const_mul 2

private lemma hasDerivAt_deriv_modeLeading {ω : ℝ} {q q' q'' : ℝ → ℂ} {ε : ℝ}
    (hq : ∀ T : ℝ, HasDerivAt q (q' T) T) (hq' : ∀ T : ℝ, HasDerivAt q' (q'' T) T) (t : ℝ) :
    HasDerivAt (deriv (fun s ↦ 2 * (q (ε * s) * Complex.exp (Complex.I * (ω + ε) * s)).re))
      (2 * ((ε ^ 2 * q'' (ε * t) + 2 * Complex.I * (ω + ε) * ε * q' (ε * t) -
        (ω + ε) ^ 2 * q (ε * t)) * Complex.exp (Complex.I * (ω + ε) * t)).re) t := by
  let g' : ℝ → ℝ := fun s ↦ 2 * ((ε * q' (ε * s) + Complex.I * (ω + ε) * q (ε * s)) *
    Complex.exp (Complex.I * (ω + ε) * s)).re
  rw [show (deriv fun s ↦ 2 * (q (ε * s) * Complex.exp (Complex.I * (ω + ε) * s)).re) = g' from
    funext fun s ↦ (hasDerivAt_modeLeading (hq (ε * s))).deriv]
  have hA : HasDerivAt (fun s ↦ ε * q' (ε * s) + Complex.I * (ω + ε) * q (ε * s))
      (ε * (ε * q'' (ε * t)) + Complex.I * (ω + ε) * (ε * q' (ε * t))) t :=
    ((hasDerivAt_scale (hq' (ε * t))).const_mul (ε : ℂ)).add
      ((hasDerivAt_scale (hq (ε * t))).const_mul (Complex.I * ((ω : ℂ) + ε)))
  have hE : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (ω + ε) * s))
      (Complex.I * (ω + ε) * Complex.exp (Complex.I * (ω + ε) * t)) t := by
    simpa [Complex.ofReal_add] using (hasDerivAt_exp_I_mul (Ω := ω + ε) (t := t))
  have hprod : HasDerivAt (fun s ↦ (ε * q' (ε * s) + Complex.I * (ω + ε) * q (ε * s)) *
        Complex.exp (Complex.I * (ω + ε) * s))
      ((ε ^ 2 * q'' (ε * t) + 2 * Complex.I * (ω + ε) * ε * q' (ε * t) -
        (ω + ε) ^ 2 * q (ε * t)) * Complex.exp (Complex.I * (ω + ε) * t)) t := by
    convert hA.mul hE using 1
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -q (ε * t) * (ω + ε) ^ 2 * Complex.exp (Complex.I * (ω + ε) * t) * hI2
  simpa [g'] using (hasDerivAt_complex_re hprod).const_mul 2

private lemma modeLeading_second_deriv_add {ω : ℝ} {q q' q'' : ℝ → ℂ} {ε : ℝ}
    (hq : ∀ T : ℝ, HasDerivAt q (q' T) T) (hq' : ∀ T : ℝ, HasDerivAt q' (q'' T) T) (t : ℝ) :
    deriv (deriv (fun s ↦ 2 * (q (ε * s) * Complex.exp (Complex.I * (ω + ε) * s)).re)) t +
        ω ^ 2 * (2 * (q (ε * t) * Complex.exp (Complex.I * (ω + ε) * t)).re) =
      ε * (4 * ω * ((Complex.I * q' (ε * t) - q (ε * t)) *
        Complex.exp (Complex.I * (ω + ε) * t)).re) +
      ε ^ 2 * (2 * ((q'' (ε * t) + 2 * Complex.I * q' (ε * t) - q (ε * t)) *
        Complex.exp (Complex.I * (ω + ε) * t)).re) := by
  rw [(hasDerivAt_deriv_modeLeading (ω := ω) hq hq' t).deriv]
  have hAlg :
      ((ε ^ 2 * q'' (ε * t) + 2 * Complex.I * (ω + ε) * ε * q' (ε * t) -
        (ω + ε) ^ 2 * q (ε * t)) + ((ω ^ 2 : ℝ) : ℂ) * q (ε * t)) *
          Complex.exp (Complex.I * (ω + ε) * t) =
        ((2 * ε * ω : ℝ) : ℂ) * ((Complex.I * q' (ε * t) - q (ε * t)) *
          Complex.exp (Complex.I * (ω + ε) * t)) +
        ((ε ^ 2 : ℝ) : ℂ) * ((q'' (ε * t) + 2 * Complex.I * q' (ε * t) - q (ε * t)) *
          Complex.exp (Complex.I * (ω + ε) * t)) := by push_cast; ring
  have hre := congrArg Complex.re hAlg
  rw [add_mul, Complex.add_re, Complex.add_re, mul_assoc ((ω ^ 2 : ℝ) : ℂ),
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hre
  linarith

/-- Exact second-derivative multiple-scale identity for `msMode1Leading`. -/
theorem msMode1Leading_second_deriv_add {ω₁ ε : ℝ} {q₁ q₁' q₁'' : ℝ → ℂ}
    (hq₁ : ∀ T : ℝ, HasDerivAt q₁ (q₁' T) T) (hq₁' : ∀ T : ℝ, HasDerivAt q₁' (q₁'' T) T)
    (t : ℝ) :
    deriv (deriv (msMode1Leading ω₁ q₁ ε)) t + ω₁ ^ 2 * msMode1Leading ω₁ q₁ ε t =
      ε * (4 * ω₁ * ((Complex.I * q₁' (ε * t) - q₁ (ε * t)) *
        Complex.exp (Complex.I * (ω₁ + ε) * t)).re) +
      ε ^ 2 * (2 * ((q₁'' (ε * t) + 2 * Complex.I * q₁' (ε * t) - q₁ (ε * t)) *
        Complex.exp (Complex.I * (ω₁ + ε) * t)).re) := modeLeading_second_deriv_add hq₁ hq₁' t

/-- Exact second-derivative multiple-scale identity for `msMode2Leading`. -/
theorem msMode2Leading_second_deriv_add {ω₂ ε : ℝ} {q₂ q₂' q₂'' : ℝ → ℂ}
    (hq₂ : ∀ T : ℝ, HasDerivAt q₂ (q₂' T) T) (hq₂' : ∀ T : ℝ, HasDerivAt q₂' (q₂'' T) T)
    (t : ℝ) :
    deriv (deriv (msMode2Leading ω₂ q₂ ε)) t + ω₂ ^ 2 * msMode2Leading ω₂ q₂ ε t =
      ε * (4 * ω₂ * ((Complex.I * q₂' (ε * t) - q₂ (ε * t)) *
        Complex.exp (Complex.I * (ω₂ + ε) * t)).re) +
      ε ^ 2 * (2 * ((q₂'' (ε * t) + 2 * Complex.I * q₂' (ε * t) - q₂ (ε * t)) *
        Complex.exp (Complex.I * (ω₂ + ε) * t)).re) := modeLeading_second_deriv_add hq₂ hq₂' t

private lemma exp_I_mul_conj_mul (ω ε t : ℝ) :
    Complex.exp (Complex.I * (ω + ε) * t) * star (Complex.exp (Complex.I * (ω + ε) * t)) = 1 := by
  have hconj : star (Complex.exp (Complex.I * (ω + ε) * t)) =
      Complex.exp (-Complex.I * (ω + ε) * t) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_add]
  rw [hconj, ← Complex.exp_add,
    show Complex.I * (ω + ε) * t + -Complex.I * (ω + ε) * t = 0 by ring, Complex.exp_zero]

private lemma leading_sq_eq {ω : ℝ} {q : ℝ → ℂ} {ε t : ℝ} :
    (2 * (q (ε * t) * Complex.exp (Complex.I * (ω + ε) * t)).re) ^ 2 =
      2 * ‖q (ε * t)‖ ^ 2 +
        2 * ((q (ε * t)) ^ 2 * Complex.exp (Complex.I * (2 * (ω + ε)) * t)).re := by
  let E := Complex.exp (Complex.I * (ω + ε) * t)
  let Z := q (ε * t) * E
  have hE_sq : E ^ 2 = Complex.exp (Complex.I * (2 * (ω + ε)) * t) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hZ : ((2 * Z.re : ℝ) : ℂ) ^ 2 = ((2 * ‖q (ε * t)‖ ^ 2 : ℝ) : ℂ) +
      ((q (ε * t)) ^ 2 * E ^ 2 + star ((q (ε * t)) ^ 2 * E ^ 2)) := by
    rw [ofReal_two_mul_re Z, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show ((‖q (ε * t)‖ ^ 2 : ℝ) : ℂ) = q (ε * t) * star (q (ε * t)) by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]]
    have h1 : (Z + star Z) ^ 2 =
        Z ^ 2 + star (Z ^ 2) + 2 * (q (ε * t) * star (q (ε * t))) * (E * star E) := by
      simp only [Z, star_pow, star_mul]; ring
    rw [h1, exp_I_mul_conj_mul ω ε t, mul_one]
    simp only [Z, mul_pow]; ring
  have hre := congrArg Complex.re hZ
  have hlhs : (((2 * Z.re : ℝ) : ℂ) ^ 2).re = (2 * Z.re) ^ 2 := by norm_cast
  have hrhs : (((2 * ‖q (ε * t)‖ ^ 2 : ℝ) : ℂ) +
      ((q (ε * t)) ^ 2 * E ^ 2 + star ((q (ε * t)) ^ 2 * E ^ 2))).re =
      2 * ‖q (ε * t)‖ ^ 2 + 2 * ((q (ε * t)) ^ 2 * E ^ 2).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re]; ring
  rw [hlhs, hrhs, hE_sq] at hre; exact hre

private lemma leading_mul_eq {ω₁ ω₂ ε : ℝ} (hres : ω₂ = 2 * ω₁ + ε) {q₁ q₂ : ℝ → ℂ} {t : ℝ} :
    (2 * (q₁ (ε * t) * Complex.exp (Complex.I * (ω₁ + ε) * t)).re) *
        (2 * (q₂ (ε * t) * Complex.exp (Complex.I * (ω₂ + ε) * t)).re) =
      2 * (star (q₁ (ε * t)) * q₂ (ε * t) * Complex.exp (Complex.I * (ω₁ + ε) * t)).re +
        2 * (q₁ (ε * t) * q₂ (ε * t) * Complex.exp (Complex.I * (3 * (ω₁ + ε)) * t)).re := by
  let E₁ := Complex.exp (Complex.I * (ω₁ + ε) * t)
  let E₂ := Complex.exp (Complex.I * (ω₂ + ε) * t)
  have hE₂ : E₂ = E₁ ^ 2 := by
    simp only [E₂, E₁, sq, ← Complex.exp_add]; congr 1; rw [hres]; push_cast; ring
  have hE₃ : E₁ * E₂ = Complex.exp (Complex.I * (3 * (ω₁ + ε)) * t) := by
    rw [hE₂, ← pow_succ', ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  let Z₁ := q₁ (ε * t) * E₁; let Z₂ := q₂ (ε * t) * E₂
  have hZ : ((2 * Z₁.re : ℝ) : ℂ) * ((2 * Z₂.re : ℝ) : ℂ) =
      (star (q₁ (ε * t)) * q₂ (ε * t) * E₁ + star (star (q₁ (ε * t)) * q₂ (ε * t) * E₁)) +
        (q₁ (ε * t) * q₂ (ε * t) * (E₁ * E₂) + star (q₁ (ε * t)) * star (q₂ (ε * t)) *
          star (E₁ * E₂)) := by
    rw [ofReal_two_mul_re Z₁, ofReal_two_mul_re Z₂]
    have h2 : Z₂ * star Z₁ = q₂ (ε * t) * star (q₁ (ε * t)) * (E₁ * star E₁) * E₁ := by
      simp only [Z₁, Z₂, hE₂, star_mul]; ring
    rw [show (Z₁ + star Z₁) * (Z₂ + star Z₂) =
        (Z₁ * Z₂ + star (Z₁ * Z₂)) + (Z₂ * star Z₁ + star (Z₂ * star Z₁)) by
      simp [star_mul]; ring, h2, exp_I_mul_conj_mul ω₁ ε t, mul_one]
    simp only [Z₁, Z₂, star_mul, star_star]; ring
  have hre := congrArg Complex.re hZ
  have hlhs : (((2 * Z₁.re : ℝ) : ℂ) * ((2 * Z₂.re : ℝ) : ℂ)).re = (2 * Z₁.re) * (2 * Z₂.re) := by
    norm_cast
  have hrhs : ((star (q₁ (ε * t)) * q₂ (ε * t) * E₁ + star (star (q₁ (ε * t)) * q₂ (ε * t) * E₁)) +
        (q₁ (ε * t) * q₂ (ε * t) * (E₁ * E₂) +
          star (q₁ (ε * t)) * star (q₂ (ε * t)) * star (E₁ * E₂))).re =
      2 * (star (q₁ (ε * t)) * q₂ (ε * t) * E₁).re +
        2 * (q₁ (ε * t) * q₂ (ε * t) * (E₁ * E₂)).re := by
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, ← map_mul]; ring
  rw [hlhs, hrhs, hE₃] at hre; exact hre

/-- Exact secular cancellation for the first normal-mode residual: when `ω₂ = 2 * ω₁ + ε`,
`ω₁ ≠ 0`, and `(q₁, q₂)` solves the envelope ODE for `envelopeCoeffsOfTwoMode c`, all
`O(ε)` resonant `±(ω₁ + ε)` harmonics vanish identically. -/
theorem msMode1Leading_residual_of_isEnvelopeSol {c : TwoModeCoeffs} {ε : ℝ}
    {q₁ q₂ : ℝ → ℂ} (hres : c.ω₂ = 2 * c.ω₁ + ε) (hω₁ : c.ω₁ ≠ 0)
    (hsol : IsEnvelopeSol (envelopeCoeffsOfTwoMode c) q₁ q₂) (t : ℝ) :
    deriv (deriv (msMode1Leading c.ω₁ q₁ ε)) t + c.ω₁ ^ 2 * msMode1Leading c.ω₁ q₁ ε t -
        ε * (c.A₁ * (msMode1Leading c.ω₁ q₁ ε t) ^ 2 +
          c.A₂ * (msMode2Leading c.ω₂ q₂ ε t) ^ 2 +
          c.A₃ * msMode1Leading c.ω₁ q₁ ε t * msMode2Leading c.ω₂ q₂ ε t) =
      -ε * (2 * c.A₁ * ‖q₁ (ε * t)‖ ^ 2 + 2 * c.A₂ * ‖q₂ (ε * t)‖ ^ 2 +
          2 * (c.A₁ * (q₁ (ε * t)) ^ 2 * Complex.exp (Complex.I * (2 * (c.ω₁ + ε)) * t)).re +
          2 * (c.A₂ * (q₂ (ε * t)) ^ 2 * Complex.exp (Complex.I * (2 * (c.ω₂ + ε)) * t)).re +
          2 * (c.A₃ * q₁ (ε * t) * q₂ (ε * t) *
            Complex.exp (Complex.I * (3 * (c.ω₁ + ε)) * t)).re) +
        ε ^ 2 * (2 * ((deriv (deriv q₁) (ε * t) + 2 * Complex.I * deriv q₁ (ε * t) -
          q₁ (ε * t)) * Complex.exp (Complex.I * (c.ω₁ + ε) * t)).re) := by
  have hlin := msMode1Leading_second_deriv_add (ω₁ := c.ω₁) (ε := ε)
    (fun T ↦ (hsol T).1.differentiableAt.hasDerivAt)
    (fun T ↦ (hsol.differentiable_deriv.1 T).hasDerivAt) t
  have hmulI := ((isEnvelopeSol_iff_mul_I (envelopeCoeffsOfTwoMode c) q₁ q₂).mp hsol) (ε * t)
  have hcancel : 4 * c.ω₁ * ((Complex.I * deriv q₁ (ε * t) - q₁ (ε * t)) *
        Complex.exp (Complex.I * (c.ω₁ + ε) * t)).re =
      2 * c.A₃ * (star (q₁ (ε * t)) * q₂ (ε * t) *
        Complex.exp (Complex.I * (c.ω₁ + ε) * t)).re := by
    have heq : Complex.I * deriv q₁ (ε * t) - q₁ (ε * t) =
        ((c.A₃ / (2 * c.ω₁) : ℝ) : ℂ) * star (q₁ (ε * t)) * q₂ (ε * t) := by
      have h1 := hmulI.2.2.1; simp only [envelopeCoeffsOfTwoMode_apply] at h1; linear_combination h1
    rw [heq, mul_assoc (((c.A₃ / (2 * c.ω₁) : ℝ) : ℂ)),
      mul_assoc (((c.A₃ / (2 * c.ω₁) : ℝ) : ℂ)), Complex.re_ofReal_mul]
    field_simp [hω₁]; ring
  rw [hlin, hcancel, msMode1Leading_apply, msMode2Leading_apply,
    leading_sq_eq (ω := c.ω₁), leading_sq_eq (ω := c.ω₂),
    show c.A₃ * (2 * (q₁ (ε * t) * Complex.exp (Complex.I * (c.ω₁ + ε) * t)).re) *
        (2 * (q₂ (ε * t) * Complex.exp (Complex.I * (c.ω₂ + ε) * t)).re) =
      c.A₃ * ((2 * (q₁ (ε * t) * Complex.exp (Complex.I * (c.ω₁ + ε) * t)).re) *
        (2 * (q₂ (ε * t) * Complex.exp (Complex.I * (c.ω₂ + ε) * t)).re)) by ring,
    leading_mul_eq hres]
  simp only [mul_assoc, Complex.re_ofReal_mul]; ring

/-- Exact secular cancellation for the second normal-mode residual: when `ω₂ = 2 * ω₁ + ε`,
`ω₂ ≠ 0`, and `(q₁, q₂)` solves the envelope ODE for `envelopeCoeffsOfTwoMode c`, all
`O(ε)` resonant `±(ω₂ + ε)` harmonics vanish identically. -/
theorem msMode2Leading_residual_of_isEnvelopeSol {c : TwoModeCoeffs} {ε : ℝ}
    {q₁ q₂ : ℝ → ℂ} (hres : c.ω₂ = 2 * c.ω₁ + ε) (hω₂ : c.ω₂ ≠ 0)
    (hsol : IsEnvelopeSol (envelopeCoeffsOfTwoMode c) q₁ q₂) (t : ℝ) :
    deriv (deriv (msMode2Leading c.ω₂ q₂ ε)) t + c.ω₂ ^ 2 * msMode2Leading c.ω₂ q₂ ε t -
        ε * (c.B₁ * (msMode1Leading c.ω₁ q₁ ε t) ^ 2 +
          c.B₂ * (msMode2Leading c.ω₂ q₂ ε t) ^ 2 +
          c.B₃ * msMode1Leading c.ω₁ q₁ ε t * msMode2Leading c.ω₂ q₂ ε t) =
      -ε * (2 * c.B₁ * ‖q₁ (ε * t)‖ ^ 2 + 2 * c.B₂ * ‖q₂ (ε * t)‖ ^ 2 +
          2 * (c.B₃ * star (q₁ (ε * t)) * q₂ (ε * t) *
            Complex.exp (Complex.I * (c.ω₁ + ε) * t)).re +
          2 * (c.B₂ * (q₂ (ε * t)) ^ 2 * Complex.exp (Complex.I * (2 * (c.ω₂ + ε)) * t)).re +
          2 * (c.B₃ * q₁ (ε * t) * q₂ (ε * t) *
            Complex.exp (Complex.I * (3 * (c.ω₁ + ε)) * t)).re) +
        ε ^ 2 * (2 * ((deriv (deriv q₂) (ε * t) + 2 * Complex.I * deriv q₂ (ε * t) -
          q₂ (ε * t)) * Complex.exp (Complex.I * (c.ω₂ + ε) * t)).re) := by
  have hlin := msMode2Leading_second_deriv_add (ω₂ := c.ω₂) (ε := ε)
    (fun T ↦ (hsol T).2.differentiableAt.hasDerivAt)
    (fun T ↦ (hsol.differentiable_deriv.2 T).hasDerivAt) t
  have hmulI := ((isEnvelopeSol_iff_mul_I (envelopeCoeffsOfTwoMode c) q₁ q₂).mp hsol) (ε * t)
  have hfreq : (2 : ℂ) * (c.ω₁ + ε) = c.ω₂ + ε := by
    exact_mod_cast (by linarith : 2 * (c.ω₁ + ε) = c.ω₂ + ε)
  have hcancel : 4 * c.ω₂ * ((Complex.I * deriv q₂ (ε * t) - q₂ (ε * t)) *
        Complex.exp (Complex.I * (c.ω₂ + ε) * t)).re =
      2 * c.B₁ * ((q₁ (ε * t)) ^ 2 * Complex.exp (Complex.I * (2 * (c.ω₁ + ε)) * t)).re := by
    have heq : Complex.I * deriv q₂ (ε * t) - q₂ (ε * t) =
        ((c.B₁ / (2 * c.ω₂) : ℝ) : ℂ) * (q₁ (ε * t)) ^ 2 := by
      have h2 := hmulI.2.2.2; simp only [envelopeCoeffsOfTwoMode_apply] at h2; linear_combination h2
    rw [heq, hfreq, mul_assoc (((c.B₁ / (2 * c.ω₂) : ℝ) : ℂ)), Complex.re_ofReal_mul]
    field_simp [hω₂]; ring
  rw [hlin, hcancel, msMode1Leading_apply, msMode2Leading_apply,
    leading_sq_eq (ω := c.ω₁), leading_sq_eq (ω := c.ω₂),
    show c.B₃ * (2 * (q₁ (ε * t) * Complex.exp (Complex.I * (c.ω₁ + ε) * t)).re) *
        (2 * (q₂ (ε * t) * Complex.exp (Complex.I * (c.ω₂ + ε) * t)).re) =
      c.B₃ * ((2 * (q₁ (ε * t) * Complex.exp (Complex.I * (c.ω₁ + ε) * t)).re) *
        (2 * (q₂ (ε * t) * Complex.exp (Complex.I * (c.ω₂ + ε) * t)).re)) by ring,
    leading_mul_eq hres]
  simp only [mul_assoc, Complex.re_ofReal_mul]; ring

/-- Initial-value correspondence at `t = 0` for the first normal mode: `q₁ 0 = Q₁₀ / 2` yields
`msMode1Leading ω₁ q₁ ε 0 = Q₁₀`. -/
theorem msMode1Leading_zero {ω₁ ε Q₁₀ : ℝ} {q₁ : ℝ → ℂ} (hq₁ : q₁ 0 = (Q₁₀ / 2 : ℝ)) :
    msMode1Leading ω₁ q₁ ε 0 = Q₁₀ := by
  simp only [msMode1Leading_apply, hq₁, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_re]; ring

/-- Initial-value correspondence at `t = 0` for the second normal mode: `q₂ 0 = 0` yields
`msMode2Leading ω₂ q₂ ε 0 = 0`. -/
theorem msMode2Leading_zero {ω₂ ε : ℝ} {q₂ : ℝ → ℂ} (hq₂ : q₂ 0 = 0) :
    msMode2Leading ω₂ q₂ ε 0 = 0 := by simp [msMode2Leading_apply, hq₂]

/-- Initial-velocity correspondence at `t = 0` for the first normal mode: when `(q₁, q₂)` solves
`IsEnvelopeSol` with `q₁ 0 = Q₁₀ / 2` and `q₂ 0 = 0`, `deriv (msMode1Leading ω₁ q₁ ε) 0 = 0`. -/
theorem deriv_msMode1Leading_zero_of_isEnvelopeSol {e : EnvelopeCoeffs} {ω₁ ε Q₁₀ : ℝ}
    {q₁ q₂ : ℝ → ℂ} (hsol : IsEnvelopeSol e q₁ q₂) (hq₁ : q₁ 0 = (Q₁₀ / 2 : ℝ))
    (hq₂ : q₂ 0 = 0) : deriv (msMode1Leading ω₁ q₁ ε) 0 = 0 := by
  have h0 : HasDerivAt q₁ (deriv q₁ (ε * 0)) (ε * 0) := by
    simpa only [mul_zero] using (hsol 0).1.differentiableAt.hasDerivAt
  have hd := (hasDerivAt_modeLeading (ω := ω₁) (ε := ε) (t := 0) h0).deriv
  have hq₁' : deriv q₁ 0 = -Complex.I * (Q₁₀ / 2 : ℝ) := by
    simpa [envelopeRHS_apply, hq₁, hq₂] using (hsol 0).1.deriv
  rw [msMode1Leading_def, hd]; simp [hq₁, hq₁']

/-- Initial-velocity correspondence at `t = 0` for the second normal mode: when `(q₁, q₂)`
solves `IsEnvelopeSol` with `q₁ 0 = Q₁₀ / 2` and `q₂ 0 = 0`,
`deriv (msMode2Leading ω₂ q₂ ε) 0 = 0`. -/
theorem deriv_msMode2Leading_zero_of_isEnvelopeSol {e : EnvelopeCoeffs} {ω₂ ε Q₁₀ : ℝ}
    {q₁ q₂ : ℝ → ℂ} (hsol : IsEnvelopeSol e q₁ q₂) (hq₁ : q₁ 0 = (Q₁₀ / 2 : ℝ))
    (hq₂ : q₂ 0 = 0) : deriv (msMode2Leading ω₂ q₂ ε) 0 = 0 := by
  have h0 : HasDerivAt q₂ (deriv q₂ (ε * 0)) (ε * 0) := by
    simpa only [mul_zero] using (hsol 0).2.differentiableAt.hasDerivAt
  have hd := (hasDerivAt_modeLeading (ω := ω₂) (ε := ε) (t := 0) h0).deriv
  have hq₂' : deriv q₂ 0 = -Complex.I * (e.Btilde * (Q₁₀ / 2) ^ 2 : ℝ) := by
    simpa [envelopeRHS_apply, hq₁, hq₂] using (hsol 0).2.deriv
  rw [msMode2Leading_def, hd, mul_zero, hq₂, hq₂']
  simp only [mul_zero, Complex.ofReal_zero, add_zero, Complex.exp_zero, mul_one]
  rw [show (ε : ℂ) * (-Complex.I * ((e.Btilde * (Q₁₀ / 2) ^ 2 : ℝ) : ℂ)) =
    -Complex.I * ((ε * (e.Btilde * (Q₁₀ / 2) ^ 2) : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

end Papers.arxiv_2212_05644
