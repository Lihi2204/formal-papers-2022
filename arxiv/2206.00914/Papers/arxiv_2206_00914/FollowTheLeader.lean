module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felisia Angela Chiarello, Andrea Tosin,
   "Macroscopic limits of non-local kinetic descriptions of vehicular traffic", arXiv:2206.00914
   (v1), https://arxiv.org/abs/2206.00914, DOI: https://doi.org/10.3934/krm.2022038. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00914.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Follow-the-Leader Particle Dynamics, Operators, and Spatial Taylor Expansion

This module formalizes the microscopic and kinetic parts of Section 3 (`sect:FTL`) of Chiarello
and Tosin:
1. Physical consistency (`0 ≤ λ ≤ 1`) of the discrete-time Follow-the-Leader (FTL) particle
   update (`eq:FTL_particle.1`).
2. Strong (`eq:Q`) and weak non-local FTL collisional operators, strong-to-weak change of
   variables with Jacobian `J = 1 - λ`, mass conservation (`φ ≡ 1`), and first-moment formula.
3. Strong (`eq:Q.approx`) and weak (`eq:Q.approx-weak`) local Boltzmann FTL operators `Q_B(f, g)`,
   right-linearity `Q_B(f, c • g) = c * Q_B(f, g)` (`eq:kinetic.strong.eps-2nd.ord`), and
   strong-to-weak equivalence for `λ ∈ [0, 1)`.
4. Quantitative `O(η²)` first-order spatial Taylor expansion in `η = |supp(B)| ≪ 1`
   (`eq:f.approx`, `eq:Q.approx`), together with a `C²` Lagrange-remainder realization.

## Main declarations

- `ftlParticleStep_mem_Icc`, `ftlParticleStep_mem_Icc_iff`: Physical consistency of
  `ftlParticleStep` (`V_{t+Δt} ∈ [0, 1]` iff `λ ∈ [0, 1]`, `eq:FTL_particle.1`).
- `ftlKineticOperator`, `ftlWeakKineticOperator`, `integral_mul_ftlKineticOperator_eq_weak`:
  Strong (`eq:Q`) and weak non-local FTL collisional operators and their change-of-variables
  equivalence.
- `ftlWeakKineticOperator_one_eq_zero`, `ftlWeakKineticOperator_id`: Mass conservation (`φ ≡ 1`)
  and first-moment formula for the non-local FTL operator.
- `boltzmannFTLOperator`, `boltzmannFTLWeakOperator`, `boltzmannFTLOperator_smul_right`,
  `boltzmannFTLWeakOperator_smul_right`, `integral_mul_boltzmannFTLOperator_eq_weak`: Local
  Boltzmann FTL operators (`eq:Q.approx`, `eq:Q.approx-weak`), right-linearity, and equivalence.
- `ftlTaylorApproximation_bound`, `ftlTaylorApproximation_bound_of_contDiff`: Quantitative `O(η²)`
  approximation error between the non-local FTL operator and `ℬ₀ Q_B(f, f) + ℬ₁ Q_B(f, ∂_x f)`.

## Source correspondence

- `CfTa-kinetic_nonlocal.tex` (`arXiv:2206.00914v1`), Section 3:
  `eq:FTL_particle.1`, `eq:FTL_particle.2`, `eq:int.FTL`, `eq:eta.small`, `eq:f.approx`,
  `eq:Q.approx`, `eq:B0.B1`, `eq:Q.approx-weak`, `eq:kinetic.strong.eps-2nd.ord`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_00914

open MeasureTheory Set

/-! ### Physical Consistency of FTL Particle Dynamics (`eq:FTL_particle.1`) -/

/-- For `λ ∈ [0, 1]`, `v ∈ [0, 1]`, and `v_* ∈ [0, 1]`, the post-interaction FTL speed
`ftlParticleStep` stays in `[0, 1]` (`eq:FTL_particle.1`). -/
theorem ftlParticleStep_mem_Icc (dt lam vStar : ℝ) (theta : Bool) (x v : ℝ)
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hvStar : vStar ∈ Icc (0 : ℝ) 1) :
    (ftlParticleStep dt lam vStar theta (x, v)).2 ∈ Icc (0 : ℝ) 1 := by
  simp only [ftlParticleStep_apply]
  cases theta
  · simpa using hv
  · simp only [↓reduceIte, mul_one]
    have hrew : v + lam * (vStar - v) = (1 - lam) * v + lam * vStar := by ring
    rw [hrew]
    constructor <;> nlinarith [hlam.1, hlam.2, hv.1, hv.2, hvStar.1, hvStar.2]

/-- Physical consistency characterization (`eq:FTL_particle.1`): `0 ≤ λ ≤ 1` is necessary and
sufficient for `ftlParticleStep` to preserve `[0, 1]` for all `v, v_* ∈ [0, 1]`. -/
theorem ftlParticleStep_mem_Icc_iff (lam : ℝ) :
    (∀ (dt x v vStar : ℝ) (theta : Bool),
      v ∈ Icc (0 : ℝ) 1 → vStar ∈ Icc (0 : ℝ) 1 →
      (ftlParticleStep dt lam vStar theta (x, v)).2 ∈ Icc (0 : ℝ) 1) ↔
      lam ∈ Icc (0 : ℝ) 1 := by
  constructor
  · intro h
    have h01 := h 0 0 0 1 true (by norm_num) (by norm_num)
    simp only [ftlParticleStep_apply, ↓reduceIte, mul_one, zero_add, sub_zero] at h01
    exact h01
  · intro hlam dt x v vStar theta hv hvStar
    exact ftlParticleStep_mem_Icc dt lam vStar theta x v hlam hv hvStar

/-! ### Shared Gain–Loss Velocity Integral Identity (`eq:int.FTL`) -/

private lemma integral_mul_linearGainLoss_eq {lam : ℝ} {φ f_x : ℝ → ℝ}
    {vStar coeff : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hvStar : vStar ∈ Icc (0 : ℝ) 1)
    (hgain : IntervalIntegrable
      (fun v ↦ φ v * ((1 / (1 - lam)) *
        (Icc (0 : ℝ) 1).indicator f_x (ftlInverseVel lam vStar v)))
      volume 0 1)
    (hloss : IntervalIntegrable (fun v ↦ φ v * f_x v) volume 0 1)
    (hpost : IntervalIntegrable (fun v ↦ φ (ftlDirectVel lam vStar v) * f_x v) volume 0 1) :
    (∫ v in (0 : ℝ)..1,
      φ v * (coeff * ((1 / (1 - lam)) *
        (Icc (0 : ℝ) 1).indicator f_x (ftlInverseVel lam vStar v) - f_x v))) =
    ∫ v in (0 : ℝ)..1, coeff * ((φ (ftlDirectVel lam vStar v) - φ v) * f_x v) := by
  have hlhs :
      (∫ v in (0 : ℝ)..1,
        φ v * (coeff * ((1 / (1 - lam)) *
          (Icc (0 : ℝ) 1).indicator f_x (ftlInverseVel lam vStar v) - f_x v))) =
      coeff * ((∫ v in (0 : ℝ)..1,
          φ v * ((1 / (1 - lam)) *
            (Icc (0 : ℝ) 1).indicator f_x (ftlInverseVel lam vStar v))) -
        ∫ v in (0 : ℝ)..1, φ v * f_x v) := by
    have hfact :
        (fun v ↦ φ v * (coeff * ((1 / (1 - lam)) *
          (Icc (0 : ℝ) 1).indicator f_x (ftlInverseVel lam vStar v) - f_x v))) =
        (fun v ↦ coeff * (φ v * ((1 / (1 - lam)) *
          (Icc (0 : ℝ) 1).indicator f_x (ftlInverseVel lam vStar v)) - φ v * f_x v)) := by
      ext v; ring
    rw [hfact, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hgain hloss]
  have hcov :
      (∫ v in (0 : ℝ)..1,
        φ v * ((1 / (1 - lam)) *
          (Icc (0 : ℝ) 1).indicator f_x (ftlInverseVel lam vStar v))) =
      ∫ w in (0 : ℝ)..1, φ (ftlDirectVel lam vStar w) * f_x w := by
    simp only [ftlInverseVel_apply]
    rw [linearGainIntegral_change_of_vars hlam0 hlam1 hvStar φ f_x]
    simp only [ftlDirectVel_apply]
  have hrhs :
      (∫ v in (0 : ℝ)..1, coeff * ((φ (ftlDirectVel lam vStar v) - φ v) * f_x v)) =
      coeff * ((∫ v in (0 : ℝ)..1, φ (ftlDirectVel lam vStar v) * f_x v) -
        ∫ v in (0 : ℝ)..1, φ v * f_x v) := by
    have hfact :
        (fun v ↦ coeff * ((φ (ftlDirectVel lam vStar v) - φ v) * f_x v)) =
        (fun v ↦ coeff * (φ (ftlDirectVel lam vStar v) * f_x v - φ v * f_x v)) := by
      ext v; ring
    rw [hfact, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hpost hloss]
  rw [hlhs, hcov, hrhs]

/-! ### Non-Local FTL Collisional Operators (`eq:Q`, `eq:Q.weak`, `eq:int.FTL`) -/

/-- Strong non-local Povzner-type FTL collisional operator (`eq:Q`), with Jacobian `J = 1 - λ` and
phase-space indicator restricting the pre-interaction speed `'v` (`ftlInverseVel`) to `[0, 1]`. -/
noncomputable def ftlKineticOperator (B : ℝ → ℝ) (lam : ℝ) (f : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ xStar : ℝ, ∫ vStar in (0 : ℝ)..1,
    B (xStar - x) *
      ((1 / (1 - lam)) * (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
          f xStar vStar -
        f x v * f xStar vStar)

lemma ftlKineticOperator_def (B : ℝ → ℝ) (lam : ℝ) (f : ℝ → ℝ → ℝ) (x v : ℝ) :
    ftlKineticOperator B lam f x v =
      (1 / 2 : ℝ) * ∫ xStar : ℝ, ∫ vStar in (0 : ℝ)..1,
        B (xStar - x) *
          ((1 / (1 - lam)) * (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
              f xStar vStar -
            f x v * f xStar vStar) := by
  unfold ftlKineticOperator; rfl

/-- Non-local FTL weak collisional operator tested against observable `φ : ℝ → ℝ`. -/
noncomputable def ftlWeakKineticOperator (B : ℝ → ℝ) (lam : ℝ) (f : ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ xStar : ℝ, ∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
    B (xStar - x) * (φ (ftlDirectVel lam vStar v) - φ v) * f x v * f xStar vStar

lemma ftlWeakKineticOperator_def (B : ℝ → ℝ) (lam : ℝ) (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    ftlWeakKineticOperator B lam f φ x =
      (1 / 2 : ℝ) * ∫ xStar : ℝ, ∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        B (xStar - x) * (φ (ftlDirectVel lam vStar v) - φ v) * f x v * f xStar vStar := by
  unfold ftlWeakKineticOperator; rfl

/-- Change-of-variables equivalence between the strong non-local FTL operator (`eq:Q`) and its weak
form (`eq:Q.weak`) for `λ ∈ [0, 1)`. -/
theorem integral_mul_ftlKineticOperator_eq_weak {B : ℝ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ}
    {φ : ℝ → ℝ} {x : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hgain : ∀ vStar : ℝ,
      IntervalIntegrable
        (fun v ↦ φ v * ((1 / (1 - lam)) *
          (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v)))
        volume 0 1)
    (hloss : IntervalIntegrable (fun v ↦ φ v * f x v) volume 0 1)
    (hpost : ∀ vStar : ℝ,
      IntervalIntegrable (fun v ↦ φ (ftlDirectVel lam vStar v) * f x v) volume 0 1)
    (hswap1 : Integrable
      (Function.uncurry fun v xStar : ℝ ↦
        φ v * ∫ vStar in (0 : ℝ)..1,
          B (xStar - x) * ((1 / (1 - lam)) *
            (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
            f xStar vStar - f x v * f xStar vStar))
      ((volume.restrict (uIoc 0 1)).prod volume))
    (hswap2 : ∀ xStar : ℝ, Integrable
      (fun p : ℝ × ℝ ↦
        φ p.1 * (B (xStar - x) * ((1 / (1 - lam)) *
          (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam p.2 p.1) *
          f xStar p.2 - f x p.1 * f xStar p.2)))
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1)))) :
    (∫ v in (0 : ℝ)..1, φ v * ftlKineticOperator B lam f x v) =
      ftlWeakKineticOperator B lam f φ x := by
  have hrew_lhs :
      (∫ v in (0 : ℝ)..1, φ v * ftlKineticOperator B lam f x v) =
      (1 / 2 : ℝ) * ∫ v in (0 : ℝ)..1, ∫ xStar : ℝ,
        φ v * ∫ vStar in (0 : ℝ)..1,
          B (xStar - x) * ((1 / (1 - lam)) *
            (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
            f xStar vStar - f x v * f xStar vStar) := by
    simp only [ftlKineticOperator_def]
    have hpull :
        (fun v ↦ φ v * ((1 / 2 : ℝ) * ∫ xStar : ℝ, ∫ vStar in (0 : ℝ)..1,
          B (xStar - x) * ((1 / (1 - lam)) *
            (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
            f xStar vStar - f x v * f xStar vStar))) =
        (fun v ↦ (1 / 2 : ℝ) * ∫ xStar : ℝ,
          φ v * ∫ vStar in (0 : ℝ)..1,
            B (xStar - x) * ((1 / (1 - lam)) *
              (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
              f xStar vStar - f x v * f xStar vStar)) := by
      ext v
      rw [← mul_assoc, mul_comm (φ v) (1 / 2 : ℝ), mul_assoc, ← integral_const_mul]
    rw [hpull, intervalIntegral.integral_const_mul]
  rw [hrew_lhs, ftlWeakKineticOperator_def, intervalIntegral_integral_swap hswap1]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun xStar ↦ ?_)
  dsimp only
  have hpush :
      (∫ v in (0 : ℝ)..1, φ v * ∫ vStar in (0 : ℝ)..1,
        B (xStar - x) * ((1 / (1 - lam)) *
          (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
          f xStar vStar - f x v * f xStar vStar)) =
      ∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        φ v * (B (xStar - x) * ((1 / (1 - lam)) *
          (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
          f xStar vStar - f x v * f xStar vStar)) := by
    have h1 :
        (∫ v in (0 : ℝ)..1, φ v * ∫ vStar in (0 : ℝ)..1,
          B (xStar - x) * ((1 / (1 - lam)) *
            (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
            f xStar vStar - f x v * f xStar vStar)) =
        ∫ v in (0 : ℝ)..1, ∫ vStar in (0 : ℝ)..1,
          φ v * (B (xStar - x) * ((1 / (1 - lam)) *
            (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
            f xStar vStar - f x v * f xStar vStar)) :=
      intervalIntegral.integral_congr fun v _ ↦ by rw [← intervalIntegral.integral_const_mul]
    rw [h1, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_integral_swap (hswap2 xStar)
  rw [hpush]
  refine intervalIntegral.integral_congr fun vStar hvStar ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hvStar
  have hinner := integral_mul_linearGainLoss_eq (coeff := B (xStar - x) * f xStar vStar)
    hlam0 hlam1 hvStar (hgain vStar) hloss (hpost vStar)
  have hL :
      (fun v ↦ φ v * (B (xStar - x) * ((1 / (1 - lam)) *
        (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
        f xStar vStar - f x v * f xStar vStar))) =
      (fun v ↦ φ v * ((B (xStar - x) * f xStar vStar) * ((1 / (1 - lam)) *
        (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) - f x v))) := by
    ext v; ring
  have hR :
      (fun v ↦ (B (xStar - x) * f xStar vStar) * ((φ (ftlDirectVel lam vStar v) - φ v) * f x v)) =
      (fun v ↦ B (xStar - x) * (φ (ftlDirectVel lam vStar v) - φ v) * f x v * f xStar vStar) := by
    ext v; ring
  simpa only [hL, hR] using hinner

/-- Mass conservation (`φ ≡ 1`) for the non-local FTL collisional operator (Section 3.2). -/
theorem ftlWeakKineticOperator_one_eq_zero (B : ℝ → ℝ) (lam : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) :
    ftlWeakKineticOperator B lam f (fun _ ↦ 1) x = 0 := by
  simp [ftlWeakKineticOperator_def]

/-- First-moment formula (`φ(v) = v`) for the non-local FTL operator (Section 3.2):
`(λ / 2) * ρ(x) * ∫ x_*, B(x_* - x) ρ(x_*) (u(x_*) - u(x))`. -/
theorem ftlWeakKineticOperator_id (B : ℝ → ℝ) (lam : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ)
    (hρx : velDensity f x ≠ 0)
    (hρStar : ∀ xStar : ℝ, velDensity f xStar ≠ 0)
    (hf0 : ∀ y : ℝ, IntervalIntegrable (f y) volume 0 1)
    (hf1 : ∀ y : ℝ, IntervalIntegrable (fun v ↦ v * f y v) volume 0 1) :
    ftlWeakKineticOperator B lam f id x =
      (lam / 2 : ℝ) * velDensity f x *
        ∫ xStar : ℝ, B (xStar - x) * velDensity f xStar *
          (velMeanSpeed f xStar - velMeanSpeed f x) := by
  rw [ftlWeakKineticOperator_def]
  have hinner : ∀ xStar : ℝ,
      (∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        B (xStar - x) * (id (ftlDirectVel lam vStar v) - id v) * f x v * f xStar vStar) =
      lam * B (xStar - x) *
        (velMomentum f xStar * velDensity f x - velDensity f xStar * velMomentum f x) := by
    intro xStar
    have hv_eval : ∀ vStar : ℝ,
        (∫ v in (0 : ℝ)..1,
          B (xStar - x) * (id (ftlDirectVel lam vStar v) - id v) * f x v * f xStar vStar) =
        lam * B (xStar - x) * f xStar vStar * (vStar * velDensity f x - velMomentum f x) := by
      intro vStar
      have hrew :
          (fun v ↦ B (xStar - x) * (id (ftlDirectVel lam vStar v) - id v) * f x v * f xStar vStar) =
          (fun v ↦ (lam * B (xStar - x) * f xStar vStar) * (vStar * f x v - v * f x v)) := by
        ext v; simp only [id_eq, ftlDirectVel_apply]; ring
      rw [hrew, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub ((hf0 x).const_mul _) (hf1 x),
        intervalIntegral.integral_const_mul, ← velDensity_def, ← velMomentum_def]
    simp_rw [hv_eval]
    have hrew2 :
        (fun vStar ↦ lam * B (xStar - x) * f xStar vStar *
          (vStar * velDensity f x - velMomentum f x)) =
        (fun vStar ↦ (lam * B (xStar - x)) *
          (velDensity f x * (vStar * f xStar vStar) - velMomentum f x * f xStar vStar)) := by
      ext vStar; ring
    rw [hrew2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((hf1 xStar).const_mul _) ((hf0 xStar).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← velMomentum_def, ← velDensity_def]
    ring
  simp_rw [hinner]
  have hmean :
      (∫ xStar : ℝ, lam * B (xStar - x) *
        (velMomentum f xStar * velDensity f x - velDensity f xStar * velMomentum f x)) =
      (lam * velDensity f x) *
        ∫ xStar : ℝ, B (xStar - x) * velDensity f xStar *
          (velMeanSpeed f xStar - velMeanSpeed f x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun xStar ↦ ?_)
    dsimp only
    have hsub : velMomentum f xStar * velDensity f x - velDensity f xStar * velMomentum f x =
        velDensity f x * (velDensity f xStar * (velMeanSpeed f xStar - velMeanSpeed f x)) := by
      rw [← velDensity_mul_velMeanSpeed hρx, ← velDensity_mul_velMeanSpeed (hρStar xStar)]
      ring
    rw [hsub]; ring
  rw [hmean]; ring

/-! ### Local Boltzmann Collisional Operator `Q_B(f, g)` (`eq:Q.approx`, `eq:Q.approx-weak`) -/

/-- Strong local Boltzmann-type collisional operator `Q_B(f, g)(x, v)` (`eq:Q.approx`), with
Jacobian `J = 1 - λ` and pre-interaction speed `'v = v - (λ / (1 - λ))(v_* - v)` restricted to
`[0, 1]` via the indicator. -/
noncomputable def boltzmannFTLOperator (lam : ℝ) (f g : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ vStar in (0 : ℝ)..1,
    ((1 / (1 - lam)) * (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
        g x vStar -
      f x v * g x vStar)

lemma boltzmannFTLOperator_def (lam : ℝ) (f g : ℝ → ℝ → ℝ) (x v : ℝ) :
    boltzmannFTLOperator lam f g x v =
      (1 / 2 : ℝ) * ∫ vStar in (0 : ℝ)..1,
        ((1 / (1 - lam)) * (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
            g x vStar -
          f x v * g x vStar) := by
  unfold boltzmannFTLOperator; rfl

/-- Weak form of the local Boltzmann FTL operator `Q_B(f, g)` (`eq:Q.approx-weak`):
`∫₀¹ φ(v) Q_B(f, g)(x, v) dv = (1/2) ∫₀¹ ∫₀¹ (φ(v') - φ(v)) f(x, v) g(x, v_*) dv dv_*`. -/
noncomputable def boltzmannFTLWeakOperator (lam : ℝ) (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    ℝ :=
  (1 / 2 : ℝ) * ∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
    (φ (ftlDirectVel lam vStar v) - φ v) * f x v * g x vStar

lemma boltzmannFTLWeakOperator_def (lam : ℝ) (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    boltzmannFTLWeakOperator lam f g φ x =
      (1 / 2 : ℝ) * ∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        (φ (ftlDirectVel lam vStar v) - φ v) * f x v * g x vStar := by
  unfold boltzmannFTLWeakOperator; rfl

/-- Right-linearity of the strong Boltzmann operator: `Q_B(f, c • g) = c * Q_B(f, g)`
(`eq:kinetic.strong.eps-2nd.ord`). -/
theorem boltzmannFTLOperator_smul_right (lam c : ℝ) (f g : ℝ → ℝ → ℝ) (x v : ℝ) :
    boltzmannFTLOperator lam f (c • g) x v = c * boltzmannFTLOperator lam f g x v := by
  rw [boltzmannFTLOperator_def, boltzmannFTLOperator_def]
  have hrew :
      (fun vStar ↦
        (1 / (1 - lam)) * (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
            (c • g) x vStar -
          f x v * (c • g) x vStar) =
      (fun vStar ↦ c *
        ((1 / (1 - lam)) * (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
            g x vStar -
          f x v * g x vStar)) := by
    ext vStar; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hrew, intervalIntegral.integral_const_mul]; ring

/-- Right-linearity of the weak Boltzmann operator: `Q_B(f, c • g)[φ] = c * Q_B(f, g)[φ]`
(`eq:kinetic.strong.eps-2nd.ord`). -/
theorem boltzmannFTLWeakOperator_smul_right (lam c : ℝ) (f g : ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ) (x : ℝ) :
    boltzmannFTLWeakOperator lam f (c • g) φ x =
      c * boltzmannFTLWeakOperator lam f g φ x := by
  rw [boltzmannFTLWeakOperator_def, boltzmannFTLWeakOperator_def]
  have hinner : ∀ vStar : ℝ,
      (∫ v in (0 : ℝ)..1,
        (φ (ftlDirectVel lam vStar v) - φ v) * f x v * (c • g) x vStar) =
      c * ∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v * g x vStar := by
    intro vStar
    have hrew :
        (fun v ↦ (φ (ftlDirectVel lam vStar v) - φ v) * f x v * (c • g) x vStar) =
        (fun v ↦ c * ((φ (ftlDirectVel lam vStar v) - φ v) * f x v * g x vStar)) := by
      ext v; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hrew, intervalIntegral.integral_const_mul]
  simp_rw [hinner, intervalIntegral.integral_const_mul]; ring

/-- Change-of-variables equivalence between strong and weak local Boltzmann operators (`eq:Q.approx`
and `eq:Q.approx-weak`) for `λ ∈ [0, 1)`. -/
theorem integral_mul_boltzmannFTLOperator_eq_weak {lam : ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {x : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hgain : ∀ vStar : ℝ,
      IntervalIntegrable
        (fun v ↦ φ v * ((1 / (1 - lam)) *
          (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v)))
        volume 0 1)
    (hloss : IntervalIntegrable (fun v ↦ φ v * f x v) volume 0 1)
    (hpost : ∀ vStar : ℝ,
      IntervalIntegrable (fun v ↦ φ (ftlDirectVel lam vStar v) * f x v) volume 0 1)
    (hswap : Integrable
      (fun p : ℝ × ℝ ↦
        φ p.1 * ((1 / (1 - lam)) *
          (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam p.2 p.1) *
          g x p.2 - f x p.1 * g x p.2))
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1)))) :
    (∫ v in (0 : ℝ)..1, φ v * boltzmannFTLOperator lam f g x v) =
      boltzmannFTLWeakOperator lam f g φ x := by
  have hrew_lhs :
      (∫ v in (0 : ℝ)..1, φ v * boltzmannFTLOperator lam f g x v) =
      (1 / 2 : ℝ) * ∫ v in (0 : ℝ)..1, ∫ vStar in (0 : ℝ)..1,
        φ v * ((1 / (1 - lam)) *
          (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
          g x vStar - f x v * g x vStar) := by
    simp only [boltzmannFTLOperator_def]
    have hpull :
        (fun v ↦ φ v * ((1 / 2 : ℝ) * ∫ vStar in (0 : ℝ)..1,
          ((1 / (1 - lam)) * (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
              g x vStar - f x v * g x vStar))) =
        (fun v ↦ (1 / 2 : ℝ) * ∫ vStar in (0 : ℝ)..1,
          φ v * ((1 / (1 - lam)) * (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
              g x vStar - f x v * g x vStar)) := by
      ext v
      rw [← mul_assoc, mul_comm (φ v) (1 / 2 : ℝ), mul_assoc,
        ← intervalIntegral.integral_const_mul]
    rw [hpull, intervalIntegral.integral_const_mul]
  rw [hrew_lhs, boltzmannFTLWeakOperator_def]
  congr 1
  have hswap_int :
      (∫ v in (0 : ℝ)..1, ∫ vStar in (0 : ℝ)..1,
        φ v * ((1 / (1 - lam)) * (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
            g x vStar - f x v * g x vStar)) =
      ∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        φ v * ((1 / (1 - lam)) * (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
            g x vStar - f x v * g x vStar) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_integral_swap hswap
  rw [hswap_int]
  refine intervalIntegral.integral_congr fun vStar hvStar ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hvStar
  have hinner := integral_mul_linearGainLoss_eq (coeff := g x vStar)
    hlam0 hlam1 hvStar (hgain vStar) hloss (hpost vStar)
  have hL :
      (fun v ↦ φ v * ((1 / (1 - lam)) *
        (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) *
        g x vStar - f x v * g x vStar)) =
      (fun v ↦ φ v * (g x vStar * ((1 / (1 - lam)) *
        (Icc (0 : ℝ) 1).indicator (f x) (ftlInverseVel lam vStar v) - f x v))) := by
    ext v; ring
  have hR :
      (fun v ↦ g x vStar * ((φ (ftlDirectVel lam vStar v) - φ v) * f x v)) =
      (fun v ↦ (φ (ftlDirectVel lam vStar v) - φ v) * f x v * g x vStar) := by
    ext v; ring
  simpa only [hL, hR] using hinner

/-! ### First-Order Spatial Taylor Approximation (`eq:f.approx`, `eq:Q.approx`) -/

/-- First-order spatial Taylor approximation error (`eq:f.approx`, `eq:Q.approx`): for a
forward-looking kernel `B` supported in `[0, η]` (`0 < η`) and a function `f` satisfying the
first-order Taylor bound `|f x_* v_* - (f x v_* + ∂_x f(x, v_*) (x_* - x))| ≤ M₂ (x_* - x)²`
for `x_* ∈ [x, x + η]`, the weak non-local FTL operator differs from
`ℬ₀ Q_B(f, f) + ℬ₁ Q_B(f, ∂_x f)` by at most `(1 / 2) * M_φ * M₂ * ρ(x) * η² * ℬ₀`. -/
theorem ftlTaylorApproximation_bound {B : ℝ → ℝ} {η M_B lam : ℝ}
    {f dfx : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {x M_φ M₂ : ℝ}
    (hB : IsForwardLookingKernel B η M_B)
    (hM_φ : ∀ v vStar : ℝ, v ∈ Icc (0 : ℝ) 1 → vStar ∈ Icc (0 : ℝ) 1 →
      |φ (ftlDirectVel lam vStar v) - φ v| ≤ M_φ)
    (hM_φ0 : 0 ≤ M_φ) (hM₂0 : 0 ≤ M₂)
    (hf_nn : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ f x v)
    (htaylor : ∀ xStar ∈ Icc x (x + η), ∀ vStar ∈ Icc (0 : ℝ) 1,
      |f xStar vStar - (f x vStar + dfx x vStar * (xStar - x))| ≤ M₂ * (xStar - x) ^ 2)
    (hf0 : IntervalIntegrable (f x) volume 0 1)
    (hker_int : Integrable (fun y ↦ B y * y ^ 2) volume)
    (hf_star_int : ∀ xStar : ℝ, IntervalIntegrable
      (fun vStar ↦ (∫ v in (0 : ℝ)..1,
        (φ (ftlDirectVel lam vStar v) - φ v) * f x v) * f xStar vStar)
      volume 0 1)
    (hf_x_int : IntervalIntegrable
      (fun vStar ↦ (∫ v in (0 : ℝ)..1,
        (φ (ftlDirectVel lam vStar v) - φ v) * f x v) * f x vStar)
      volume 0 1)
    (hdf_x_int : IntervalIntegrable
      (fun vStar ↦ (∫ v in (0 : ℝ)..1,
        (φ (ftlDirectVel lam vStar v) - φ v) * f x v) * dfx x vStar)
      volume 0 1)
    (hInt_full : Integrable
      (fun xStar ↦ ∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        B (xStar - x) * (φ (ftlDirectVel lam vStar v) - φ v) * f x v * f xStar vStar)
      volume)
    (hInt_0 : Integrable
      (fun xStar ↦ B (xStar - x) *
        ∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          (φ (ftlDirectVel lam vStar v) - φ v) * f x v * f x vStar)
      volume)
    (hInt_1 : Integrable
      (fun xStar ↦ (xStar - x) * B (xStar - x) *
        ∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          (φ (ftlDirectVel lam vStar v) - φ v) * f x v * dfx x vStar)
      volume) :
    |ftlWeakKineticOperator B lam f φ x -
        (kernelMass B * boltzmannFTLWeakOperator lam f f φ x +
          kernelFirstMoment B * boltzmannFTLWeakOperator lam f dfx φ x)| ≤
      (1 / 2 : ℝ) * M_φ * M₂ * velDensity f x * η ^ 2 * kernelMass B := by
  have hshift0 : (∫ xStar : ℝ, B (xStar - x)) = kernelMass B := by
    rw [kernelMass_def, ← integral_add_right_eq_self B (-x) (μ := volume)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring_nf)
  have hshift1 : (∫ xStar : ℝ, (xStar - x) * B (xStar - x)) = kernelFirstMoment B := by
    rw [kernelFirstMoment_def, ← integral_add_right_eq_self (fun y ↦ y * B y) (-x) (μ := volume)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring_nf)
  have hshift2 : (∫ xStar : ℝ, B (xStar - x) * (xStar - x) ^ 2) = ∫ y : ℝ, B y * y ^ 2 := by
    rw [← integral_add_right_eq_self (fun y ↦ B y * y ^ 2) (-x) (μ := volume)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring_nf)
  have hI_pull : ∀ xStar : ℝ,
      (∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        B (xStar - x) * (φ (ftlDirectVel lam vStar v) - φ v) * f x v * f xStar vStar) =
      B (xStar - x) * ∫ vStar in (0 : ℝ)..1,
        (∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v) * f xStar vStar := by
    intro xStar
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun vStar _ ↦ ?_
    have hfact : (fun v ↦ B (xStar - x) * (φ (ftlDirectVel lam vStar v) - φ v) * f x v *
        f xStar vStar) = (fun v ↦ (B (xStar - x) * f xStar vStar) *
          ((φ (ftlDirectVel lam vStar v) - φ v) * f x v)) := by ext v; ring
    rw [hfact, intervalIntegral.integral_const_mul]; ring
  have hrew_diff :
      ftlWeakKineticOperator B lam f φ x -
        (kernelMass B * boltzmannFTLWeakOperator lam f f φ x +
          kernelFirstMoment B * boltzmannFTLWeakOperator lam f dfx φ x) =
      (1 / 2 : ℝ) * ∫ xStar : ℝ,
        B (xStar - x) * ∫ vStar in (0 : ℝ)..1,
          (∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v) *
            (f xStar vStar - (f x vStar + dfx x vStar * (xStar - x))) := by
    rw [ftlWeakKineticOperator_def, boltzmannFTLWeakOperator_def, boltzmannFTLWeakOperator_def]
    set I0 := ∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (φ (ftlDirectVel lam vStar v) - φ v) * f x v * f x vStar
    set I1 := ∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (φ (ftlDirectVel lam vStar v) - φ v) * f x v * dfx x vStar
    have hK0 : kernelMass B * ((1 / 2 : ℝ) * I0) =
        (1 / 2 : ℝ) * ∫ xStar : ℝ, B (xStar - x) * I0 := by
      rw [integral_mul_const, hshift0]; ring
    have hK1 : kernelFirstMoment B * ((1 / 2 : ℝ) * I1) =
        (1 / 2 : ℝ) * ∫ xStar : ℝ, (xStar - x) * B (xStar - x) * I1 := by
      rw [integral_mul_const, hshift1]; ring
    have hI_pull_x : ∀ g : ℝ → ℝ,
        (∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          (φ (ftlDirectVel lam vStar v) - φ v) * f x v * g vStar) =
        ∫ vStar in (0 : ℝ)..1,
          (∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v) * g vStar := by
      intro g; refine intervalIntegral.integral_congr fun vStar _ ↦ ?_
      have hfact : (fun v ↦ (φ (ftlDirectVel lam vStar v) - φ v) * f x v * g vStar) =
          (fun v ↦ g vStar * ((φ (ftlDirectVel lam vStar v) - φ v) * f x v)) := by ext v; ring
      rw [hfact, intervalIntegral.integral_const_mul, mul_comm]
    have hInt_full' := hInt_full.congr (ae_of_all _ fun xStar ↦ hI_pull xStar)
    have hInt_01 : Integrable (fun xStar ↦ B (xStar - x) * I0 + (xStar - x) * B (xStar - x) * I1)
        volume := hInt_0.add hInt_1
    have hcomb_eq :
        (∫ xStar : ℝ, B (xStar - x) * ∫ vStar in (0 : ℝ)..1,
          (∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v) * f xStar vStar) -
        ((∫ xStar : ℝ, B (xStar - x) * I0) +
          (∫ xStar : ℝ, (xStar - x) * B (xStar - x) * I1)) =
        ∫ xStar : ℝ, B (xStar - x) * ∫ vStar in (0 : ℝ)..1,
          (∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v) *
            (f xStar vStar - (f x vStar + dfx x vStar * (xStar - x))) := by
      rw [← integral_add hInt_0 hInt_1]
      change (∫ xStar : ℝ, B (xStar - x) * ∫ vStar in (0 : ℝ)..1,
            (∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v) * f xStar vStar) -
          (∫ xStar : ℝ, B (xStar - x) * I0 + (xStar - x) * B (xStar - x) * I1) = _
      rw [← integral_sub hInt_full' hInt_01]
      refine integral_congr_ae (ae_of_all _ fun xStar ↦ ?_)
      have hlin :
          (∫ vStar in (0 : ℝ)..1,
            (∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v) * f xStar vStar) -
          (I0 + (xStar - x) * I1) =
          ∫ vStar in (0 : ℝ)..1,
            (∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v) *
              (f xStar vStar - (f x vStar + dfx x vStar * (xStar - x))) := by
        dsimp only [I0, I1]
        rw [hI_pull_x (f x), hI_pull_x (dfx x), ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add hf_x_int (hdf_x_int.const_mul _),
          ← intervalIntegral.integral_sub (hf_star_int xStar)
            (hf_x_int.add (hdf_x_int.const_mul _))]
        exact intervalIntegral.integral_congr fun vStar _ ↦ by ring
      dsimp only; rw [← hlin]; ring
    simp_rw [hI_pull]; rw [hK0, hK1, ← mul_add, ← mul_sub, hcomb_eq]
  rw [hrew_diff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hpoint : ∀ xStar : ℝ,
      ‖B (xStar - x) * ∫ vStar in (0 : ℝ)..1,
          (∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v) *
            (f xStar vStar - (f x vStar + dfx x vStar * (xStar - x)))‖ ≤
        (M_φ * M₂ * velDensity f x) * (B (xStar - x) * (xStar - x) ^ 2) := by
    intro xStar
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB.2.2.2.1 (xStar - x))]
    by_cases hmem : xStar - x ∈ Icc (0 : ℝ) η
    · have hxStar : xStar ∈ Icc x (x + η) := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hinner_bound :
          |∫ vStar in (0 : ℝ)..1,
            (∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v) *
              (f xStar vStar - (f x vStar + dfx x vStar * (xStar - x)))| ≤
          (M_φ * velDensity f x) * (M₂ * (xStar - x) ^ 2) := by
        have hle :
            ‖∫ vStar in (0 : ℝ)..1,
              (∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v) *
                (f xStar vStar - (f x vStar + dfx x vStar * (xStar - x)))‖ ≤
            (M_φ * velDensity f x) * (M₂ * (xStar - x) ^ 2) * |(1 : ℝ) - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun vStar hvStar ↦ ?_
          rw [Set.uIoc_of_le zero_le_one] at hvStar
          have hvStar_cc : vStar ∈ Icc (0 : ℝ) 1 := ⟨hvStar.1.le, hvStar.2⟩
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul ?_ (htaylor xStar hxStar vStar hvStar_cc) (abs_nonneg _)
            (mul_nonneg hM_φ0 (intervalIntegral.integral_nonneg zero_le_one fun v hv ↦
              hf_nn v (by simpa [Set.uIcc_of_le zero_le_one] using hv)))
          have hle_v :
              ‖∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v‖ ≤
              ∫ v in (0 : ℝ)..1, M_φ * f x v := by
            refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
              (hf0.const_mul M_φ)
            filter_upwards with v hv
            have hv_cc : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn v hv_cc)]
            exact mul_le_mul_of_nonneg_right (hM_φ v vStar hv_cc hvStar_cc) (hf_nn v hv_cc)
          simpa [Real.norm_eq_abs, intervalIntegral.integral_const_mul, ← velDensity_def] using
            hle_v
        simpa [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hle
      calc
        B (xStar - x) * |∫ vStar in (0 : ℝ)..1,
            (∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v) *
              (f xStar vStar - (f x vStar + dfx x vStar * (xStar - x)))|
          ≤ B (xStar - x) * ((M_φ * velDensity f x) * (M₂ * (xStar - x) ^ 2)) :=
            mul_le_mul_of_nonneg_left hinner_bound (hB.2.2.2.1 (xStar - x))
        _ = (M_φ * M₂ * velDensity f x) * (B (xStar - x) * (xStar - x) ^ 2) := by ring
    · simp [hB.2.2.2.2.1 (xStar - x) hmem]
  have hint_ker_x : Integrable (fun xStar ↦ (M_φ * M₂ * velDensity f x) *
      (B (xStar - x) * (xStar - x) ^ 2)) volume :=
    (hker_int.comp_sub_right x).const_mul _
  have hnorm_le :
      |∫ xStar : ℝ, B (xStar - x) * ∫ vStar in (0 : ℝ)..1,
          (∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v) *
            (f xStar vStar - (f x vStar + dfx x vStar * (xStar - x)))| ≤
        (M_φ * M₂ * velDensity f x) * (η ^ 2 * kernelMass B) := by
    have hnorm :
        ‖∫ xStar : ℝ, B (xStar - x) * ∫ vStar in (0 : ℝ)..1,
          (∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v) *
            (f xStar vStar - (f x vStar + dfx x vStar * (xStar - x)))‖ ≤
        ∫ xStar : ℝ, ‖B (xStar - x) * ∫ vStar in (0 : ℝ)..1,
          (∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v) *
            (f xStar vStar - (f x vStar + dfx x vStar * (xStar - x)))‖ :=
      norm_integral_le_integral_norm _
    rw [Real.norm_eq_abs] at hnorm
    have hle1 := hnorm.trans (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      hint_ker_x (ae_of_all _ fun xStar ↦ hpoint xStar))
    have hle2 :
        (∫ xStar : ℝ, (M_φ * M₂ * velDensity f x) * (B (xStar - x) * (xStar - x) ^ 2)) ≤
        (M_φ * M₂ * velDensity f x) * (η ^ 2 * kernelMass B) := by
      rw [integral_const_mul, hshift2]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (mul_nonneg hM_φ0 hM₂0) (intervalIntegral.integral_nonneg zero_le_one hf_nn))
      calc
        (∫ y : ℝ, B y * y ^ 2) ≤ ∫ y : ℝ, η ^ 2 * B y := by
          refine integral_mono hker_int (hB.integrable.const_mul _) fun y ↦ ?_
          by_cases hy : y ∈ Icc (0 : ℝ) η
          · have hsq : y ^ 2 ≤ η ^ 2 := by nlinarith [hy.1, hy.2, hB.1]
            nlinarith [hB.2.2.2.1 y, hsq]
          · simp [hB.2.2.2.2.1 y hy]
        _ = η ^ 2 * kernelMass B := by rw [integral_const_mul, kernelMass_def]
    exact hle1.trans hle2
  calc
    (1 / 2 : ℝ) * |∫ xStar : ℝ, B (xStar - x) * ∫ vStar in (0 : ℝ)..1,
        (∫ v in (0 : ℝ)..1, (φ (ftlDirectVel lam vStar v) - φ v) * f x v) *
          (f xStar vStar - (f x vStar + dfx x vStar * (xStar - x)))|
      ≤ (1 / 2 : ℝ) * ((M_φ * M₂ * velDensity f x) * (η ^ 2 * kernelMass B)) := by gcongr
    _ = (1 / 2 : ℝ) * M_φ * M₂ * velDensity f x * η ^ 2 * kernelMass B := by ring

private lemma taylor_first_order_bound {g : ℝ → ℝ} {x xStar η M₂ : ℝ}
    (hg : ContDiff ℝ 2 g) (hxStar : xStar ∈ Icc x (x + η))
    (hd2 : ∀ ξ ∈ Icc x (x + η), |iteratedDeriv 2 g ξ| ≤ 2 * M₂) :
    |g xStar - (g x + deriv g x * (xStar - x))| ≤ M₂ * (xStar - x) ^ 2 := by
  have hx_mem : x ∈ Icc x (x + η) := ⟨le_rfl, hxStar.1.trans hxStar.2⟩
  have hM2_nn : 0 ≤ M₂ := by linarith [abs_nonneg (iteratedDeriv 2 g x), hd2 x hx_mem]
  by_cases hsame : x = xStar
  · subst hsame
    simp
  · have hcont : ContDiffOn ℝ (1 + 1 : ℕ) g (uIcc x xStar) := hg.contDiffOn
    obtain ⟨ξ, hξ_mem, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hsame hcont
    rw [uIoo_of_le hxStar.1] at hξ_mem
    have hξ_Icc : ξ ∈ Icc x (x + η) := ⟨hξ_mem.1.le, hξ_mem.2.le.trans hxStar.2⟩
    have huniq : UniqueDiffOn ℝ (uIcc x xStar) := uniqueDiffOn_Icc (min_lt_max.mpr hsame)
    have htay : taylorWithinEval g 1 (uIcc x xStar) x xStar = g x + deriv g x * (xStar - x) := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval]
      have hd : DifferentiableAt ℝ g x := (hg.differentiable (by norm_num)).differentiableAt
      rw [iteratedDerivWithin_one, hd.derivWithin (huniq x left_mem_uIcc)]
      simp [mul_comm]
    rw [htay] at hrem
    have hfac2 : ((Nat.factorial (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
    have h2 : (1 + 1 : ℕ) = 2 := rfl
    rw [h2, hfac2] at hrem
    rw [hrem, abs_div, abs_mul, abs_pow, sq_abs, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hd2_le := mul_le_mul_of_nonneg_right (hd2 ξ hξ_Icc) (sq_nonneg (xStar - x))
    linarith

/-- `C²` realization of `ftlTaylorApproximation_bound` (`eq:f.approx`, `eq:Q.approx`): deriving the
first-order Taylor bound for `dfx x vStar := deriv (fun y ↦ f y vStar) x` from `ContDiff ℝ 2`
and `|∂_x² f| ≤ 2 M₂` via Lagrange's Taylor remainder formula. -/
theorem ftlTaylorApproximation_bound_of_contDiff {B : ℝ → ℝ} {η M_B lam : ℝ}
    {f : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {x M_φ M₂ : ℝ}
    (hB : IsForwardLookingKernel B η M_B)
    (hM_φ : ∀ v vStar : ℝ, v ∈ Icc (0 : ℝ) 1 → vStar ∈ Icc (0 : ℝ) 1 →
      |φ (ftlDirectVel lam vStar v) - φ v| ≤ M_φ)
    (hM_φ0 : 0 ≤ M_φ)
    (hf_nn : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ f x v)
    (hf_c2 : ∀ vStar ∈ Icc (0 : ℝ) 1, ContDiff ℝ 2 (fun y ↦ f y vStar))
    (hf_d2 : ∀ vStar ∈ Icc (0 : ℝ) 1, ∀ ξ ∈ Icc x (x + η),
      |iteratedDeriv 2 (fun y ↦ f y vStar) ξ| ≤ 2 * M₂)
    (hf0 : IntervalIntegrable (f x) volume 0 1)
    (hker_int : Integrable (fun y ↦ B y * y ^ 2) volume)
    (hf_star_int : ∀ xStar : ℝ, IntervalIntegrable
      (fun vStar ↦ (∫ v in (0 : ℝ)..1,
        (φ (ftlDirectVel lam vStar v) - φ v) * f x v) * f xStar vStar)
      volume 0 1)
    (hf_x_int : IntervalIntegrable
      (fun vStar ↦ (∫ v in (0 : ℝ)..1,
        (φ (ftlDirectVel lam vStar v) - φ v) * f x v) * f x vStar)
      volume 0 1)
    (hdf_x_int : IntervalIntegrable
      (fun vStar ↦ (∫ v in (0 : ℝ)..1,
        (φ (ftlDirectVel lam vStar v) - φ v) * f x v) * deriv (fun y ↦ f y vStar) x)
      volume 0 1)
    (hInt_full : Integrable
      (fun xStar ↦ ∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        B (xStar - x) * (φ (ftlDirectVel lam vStar v) - φ v) * f x v * f xStar vStar)
      volume)
    (hInt_0 : Integrable
      (fun xStar ↦ B (xStar - x) *
        ∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          (φ (ftlDirectVel lam vStar v) - φ v) * f x v * f x vStar)
      volume)
    (hInt_1 : Integrable
      (fun xStar ↦ (xStar - x) * B (xStar - x) *
        ∫ vStar in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          (φ (ftlDirectVel lam vStar v) - φ v) * f x v * deriv (fun y ↦ f y vStar) x)
      volume) :
    |ftlWeakKineticOperator B lam f φ x -
        (kernelMass B * boltzmannFTLWeakOperator lam f f φ x +
          kernelFirstMoment B *
            boltzmannFTLWeakOperator lam f (fun y vStar ↦ deriv (fun z ↦ f z vStar) y) φ x)| ≤
      (1 / 2 : ℝ) * M_φ * M₂ * velDensity f x * η ^ 2 * kernelMass B := by
  have hx_mem : x ∈ Icc x (x + η) := ⟨le_rfl, by linarith [hB.1]⟩
  have hM₂0 : 0 ≤ M₂ := by
    have h0 := hf_d2 0 (by norm_num) x hx_mem
    linarith [abs_nonneg (iteratedDeriv 2 (fun y ↦ f y 0) x)]
  refine ftlTaylorApproximation_bound (dfx := fun y vStar ↦ deriv (fun z ↦ f z vStar) y)
    hB hM_φ hM_φ0 hM₂0 hf_nn ?_ hf0 hker_int hf_star_int hf_x_int hdf_x_int hInt_full hInt_0 hInt_1
  intro xStar hxStar vStar hvStar
  exact taylor_first_order_bound (hf_c2 vStar hvStar) hxStar (hf_d2 vStar hvStar)

end Papers.arxiv_2206_00914
