module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Sauer, "Epidemics: towards
   understanding undulation and decay", arXiv:2206.03133 (v1), https://arxiv.org/abs/2206.03133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# SIR Constitutive Relations, Dimensionless Scaling, and Model Reduction

Formalization of Sections 2, 3, and 12 of Niko Sauer, *"Epidemics: towards understanding
undulation and decay"*, `arXiv:2206.03133v1`.

## Main declarations

* SIR conservation and constitutive driving forces:
  `deriv_infectious_of_conservation_nhds`, `deriv_infectious_of_conservation`,
  `deriv_infectious_of_conservation_on_Ioi`, `susceptibleForce`, `susceptibleForce_def`,
  `susceptibleForce_apply`, `recoveryForce`, `recoveryForce_def`, `recoveryForce_apply`,
  `logisticRecovery_rhs_eq`, `hasDerivAt_logisticRecovery_of_conservation`,
  `thetaSusceptibleForce`, `thetaSusceptibleForce_def`, `thetaSusceptibleForce_apply`,
  `thetaRecoveryForce`, `thetaRecoveryForce_def`, `thetaRecoveryForce_apply`,
  `thetaLogisticRecovery_rhs_eq`.
* Population normalization and nonzero asymptotic equilibrium:
  `normalizedInfectious`, `normalizedInfectious_def`, `normalizedInfectious_apply`,
  `hasDerivAt_normalizedInfectious_iff`, `hasDerivAt_normalizedInfectious`,
  `hasDerivAt_thetaNormalizedInfectious_iff`, `hasDerivAt_thetaNormalizedInfectious`,
  `tendsto_normalizedInfectious_eq`, `tendsto_normalizedInfectious_eq_of_deriv`.
* Dimensionless parameters:
  `scaledBeta`, `scaledBeta_def`, `scaledBeta_apply`,
  `thetaScaledBeta`, `thetaScaledBeta_def`, `thetaScaledBeta_apply`,
  `starBeta`, `starBeta_def`, `starBeta_apply`,
  `starGamma`, `starGamma_def`, `starGamma_apply`,
  `reproductionRecip`, `reproductionRecip_def`, `reproductionRecip_apply`,
  `linCoeffB`, `linCoeffB_def`, `linCoeffB_apply`,
  `linCoeffC`, `linCoeffC_def`, `linCoeffC_apply`,
  `charGain`, `charGain_def`, `charGain_apply`,
  `starBeta_add_starGamma`, `starBeta_add_starGamma_of_pos`, `starBeta_pos`, `starGamma_pos`,
  `linCoeffC_eq_reproductionRecip_mul`, `linCoeffB_add_linCoeffC`.
* Dimensionless rescaling and theta-model reduction:
  `rescaledInfectious`, `rescaledInfectious_def`, `rescaledInfectious_apply`,
  `rescaledHistory`, `rescaledHistory_def`, `rescaledHistory_apply`,
  `rescaledInfectious_ode_iff`, `rescaledInfectious_history_iff`, `rescaledInfectious_iff`,
  `tendsto_rescaledInfectious_eq`, `thetaRescaledInfectious`, `thetaRescaledInfectious_def`,
  `thetaRescaledInfectious_apply`, `thetaRescaledInfectious_ode_iff`,
  `hasDerivAt_thetaRescaledInfectious`.
* Alternative Van der Plank form:
  `vanDerPlank_rhs_eq`, `vanDerPlank_rhs_eq_linCoeffC`, `hasDerivAt_vanDerPlank_iff`.

## Source correspondence

* Section `\label{verhulst}`: conservation law `\eqref{conserv}`–`\eqref{R-prime}`, Verhulst
  and delayed recovery constitutive relations `\eqref{Verh_1}`–`\eqref{Post}`, logistic-recovery
  equation `\eqref{LR}`, and theta-logistic-recovery equation `\eqref{TLR}`.
* Section `\label{Norm}`: normalized equation `\eqref{Normal}`, initial history `\eqref{Init-cond}`,
  nonzero asymptotic equilibrium limit $F_\infty = \beta / (\beta + \gamma)$, dimensionless
  parameters and scaled equation `\eqref{expr1}` with initial condition `\eqref{init-cond}`,
  and power transformation of `\eqref{TLR}` to `\eqref{expr1}`.
* Section `\label{Unscientific}`: alternative Van der Plank perturbation form of `\eqref{expr1}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2206_03133

/-! ### Section 2: SIR Conservation and Constitutive Relations -/

/-- Conservation of total population `S + I + R = N` on a neighborhood of `t` implies
`I'(t) = -(S'(t) + R'(t))`. -/
theorem deriv_infectious_of_conservation_nhds {S I R : ℝ → ℝ} {N t : ℝ}
    (hcons : ∀ᶠ s in 𝓝 t, S s + I s + R s = N)
    (hS : DifferentiableAt ℝ S t) (hI : DifferentiableAt ℝ I t)
    (hR : DifferentiableAt ℝ R t) :
    deriv I t = -(deriv S t + deriv R t) := by
  have hsum : HasDerivAt (fun s ↦ S s + I s + R s)
      (deriv S t + deriv I t + deriv R t) t :=
    (hS.hasDerivAt.add hI.hasDerivAt).add hR.hasDerivAt
  have hconst : HasDerivAt (fun _ : ℝ ↦ N) (deriv S t + deriv I t + deriv R t) t :=
    hsum.congr_of_eventuallyEq (EventuallyEq.symm hcons)
  have hzero : deriv S t + deriv I t + deriv R t = 0 :=
    hconst.unique (hasDerivAt_const t N)
  linarith

/-- Global population conservation `S s + I s + R s = N` implies
`I'(t) = -(S'(t) + R'(t))` whenever `S`, `I`, and `R` are differentiable at `t`. -/
theorem deriv_infectious_of_conservation {S I R : ℝ → ℝ} {N t : ℝ}
    (hcons : ∀ s, S s + I s + R s = N)
    (hS : DifferentiableAt ℝ S t) (hI : DifferentiableAt ℝ I t)
    (hR : DifferentiableAt ℝ R t) :
    deriv I t = -(deriv S t + deriv R t) :=
  deriv_infectious_of_conservation_nhds (Filter.Eventually.of_forall hcons) hS hI hR

/-- Population conservation `S s + I s + R s = N` on `(0, ∞)` implies
`I'(t) = -(S'(t) + R'(t))` for every `t > 0` where `S`, `I`, and `R` are differentiable. -/
theorem deriv_infectious_of_conservation_on_Ioi {S I R : ℝ → ℝ} {N t : ℝ}
    (ht : 0 < t) (hcons : ∀ s ∈ Set.Ioi 0, S s + I s + R s = N)
    (hS : DifferentiableAt ℝ S t) (hI : DifferentiableAt ℝ I t)
    (hR : DifferentiableAt ℝ R t) :
    deriv I t = -(deriv S t + deriv R t) :=
  deriv_infectious_of_conservation_nhds
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) hcons) hS hI hR

/-- Logistic susceptible driving force `\mathfrak{F}_S = -\beta I(t) [1 - I(t) / N]`
from Verhulst's constitutive relation with infection probability `P(t) = I(t) / N`. -/
def susceptibleForce (β N : ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  -β * I t * (1 - I t / N)

/-- Definitional unfolding of `susceptibleForce`. -/
theorem susceptibleForce_def (β N : ℝ) (I : ℝ → ℝ) :
    susceptibleForce β N I = fun t ↦ -β * I t * (1 - I t / N) := rfl

/-- Pointwise evaluation of `susceptibleForce`. -/
@[simp, grind =]
theorem susceptibleForce_apply (β N : ℝ) (I : ℝ → ℝ) (t : ℝ) :
    susceptibleForce β N I t = -β * I t * (1 - I t / N) := rfl

/-- Delayed recovery driving force `\mathfrak{F}_R = \gamma I(t) [I(t - \tau) / N]`
with infectious period `\tau` and infection probability `P(t) = I(t) / N`. -/
def recoveryForce (γ N τ : ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  γ * I t * (I (t - τ) / N)

/-- Definitional unfolding of `recoveryForce`. -/
theorem recoveryForce_def (γ N τ : ℝ) (I : ℝ → ℝ) :
    recoveryForce γ N τ I = fun t ↦ γ * I t * (I (t - τ) / N) := rfl

/-- Pointwise evaluation of `recoveryForce`. -/
@[simp, grind =]
theorem recoveryForce_apply (γ N τ : ℝ) (I : ℝ → ℝ) (t : ℝ) :
    recoveryForce γ N τ I t = γ * I t * (I (t - τ) / N) := rfl

/-- Combining the logistic susceptible force and delayed recovery force yields the
right-hand side of the logistic-recovery delay differential equation. -/
theorem logisticRecovery_rhs_eq (β γ N τ : ℝ) (I : ℝ → ℝ) (t : ℝ) :
    -(susceptibleForce β N I t + recoveryForce γ N τ I t) =
      I t * (β * (1 - I t / N) - γ * (I (t - τ) / N)) := by
  simp only [susceptibleForce_apply, recoveryForce_apply]
  ring

/-- Under local population conservation `S + I + R = N` near `t` and the logistic-recovery
constitutive relations `S'(t) = susceptibleForce β N I t` and
`R'(t) = recoveryForce γ N τ I t`, `I` satisfies the logistic-recovery delay differential
equation at `t`. -/
theorem hasDerivAt_logisticRecovery_of_conservation {S I R : ℝ → ℝ}
    {β γ N τ t : ℝ} (hcons : ∀ᶠ s in 𝓝 t, S s + I s + R s = N)
    (hS : HasDerivAt S (susceptibleForce β N I t) t)
    (hI : DifferentiableAt ℝ I t)
    (hR : HasDerivAt R (recoveryForce γ N τ I t) t) :
    HasDerivAt I (I t * (β * (1 - I t / N) - γ * (I (t - τ) / N))) t := by
  have hderiv : deriv I t = -(susceptibleForce β N I t + recoveryForce γ N τ I t) := by
    rw [deriv_infectious_of_conservation_nhds hcons hS.differentiableAt hI hR.differentiableAt,
      hS.deriv, hR.deriv]
  rw [logisticRecovery_rhs_eq] at hderiv
  exact hderiv ▸ hI.hasDerivAt

/-- Theta-logistic susceptible driving force
`\mathfrak{F}_S = -\beta I(t) [1 - (I(t) / N)^\theta]`. -/
def thetaSusceptibleForce (θ β N : ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  -β * I t * (1 - (I t / N) ^ θ)

/-- Definitional unfolding of `thetaSusceptibleForce`. -/
theorem thetaSusceptibleForce_def (θ β N : ℝ) (I : ℝ → ℝ) :
    thetaSusceptibleForce θ β N I = fun t ↦ -β * I t * (1 - (I t / N) ^ θ) := rfl

/-- Pointwise evaluation of `thetaSusceptibleForce`. -/
@[simp, grind =]
theorem thetaSusceptibleForce_apply (θ β N : ℝ) (I : ℝ → ℝ) (t : ℝ) :
    thetaSusceptibleForce θ β N I t = -β * I t * (1 - (I t / N) ^ θ) := rfl

/-- Theta-logistic delayed recovery driving force
`\mathfrak{F}_R = \gamma I(t) [I(t - \tau) / N]^\theta`. -/
def thetaRecoveryForce (θ γ N τ : ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  γ * I t * (I (t - τ) / N) ^ θ

/-- Definitional unfolding of `thetaRecoveryForce`. -/
theorem thetaRecoveryForce_def (θ γ N τ : ℝ) (I : ℝ → ℝ) :
    thetaRecoveryForce θ γ N τ I = fun t ↦ γ * I t * (I (t - τ) / N) ^ θ := rfl

/-- Pointwise evaluation of `thetaRecoveryForce`. -/
@[simp, grind =]
theorem thetaRecoveryForce_apply (θ γ N τ : ℝ) (I : ℝ → ℝ) (t : ℝ) :
    thetaRecoveryForce θ γ N τ I t = γ * I t * (I (t - τ) / N) ^ θ := rfl

/-- Combining the theta-logistic susceptible force and delayed recovery force yields the
right-hand side of the theta-logistic-recovery delay differential equation. -/
theorem thetaLogisticRecovery_rhs_eq (θ β γ N τ : ℝ) (I : ℝ → ℝ) (t : ℝ) :
    -(thetaSusceptibleForce θ β N I t + thetaRecoveryForce θ γ N τ I t) =
      I t * (β * (1 - (I t / N) ^ θ) - γ * (I (t - τ) / N) ^ θ) := by
  simp only [thetaSusceptibleForce_apply, thetaRecoveryForce_apply]
  ring

/-! ### Section 3: Normalization, Asymptotic Equilibrium, and Scaling -/

/-- Normalized infectious level `F(t) = I(t) / N` relative to total population `N`. -/
def normalizedInfectious (I : ℝ → ℝ) (N : ℝ) (t : ℝ) : ℝ :=
  I t / N

/-- Definitional unfolding of `normalizedInfectious`. -/
theorem normalizedInfectious_def (I : ℝ → ℝ) (N : ℝ) :
    normalizedInfectious I N = fun t ↦ I t / N := rfl

/-- Pointwise evaluation of `normalizedInfectious`. -/
@[simp, grind =]
theorem normalizedInfectious_apply (I : ℝ → ℝ) (N t : ℝ) :
    normalizedInfectious I N t = I t / N := rfl

/-- When `N ≠ 0`, `I` solves the logistic-recovery equation at `t` if and only if
`F = normalizedInfectious I N` solves the normalized logistic-recovery equation at `t`. -/
theorem hasDerivAt_normalizedInfectious_iff {I : ℝ → ℝ} {β γ N τ t : ℝ} (hN : N ≠ 0) :
    HasDerivAt I (I t * (β * (1 - I t / N) - γ * (I (t - τ) / N))) t ↔
      HasDerivAt (normalizedInfectious I N)
        (normalizedInfectious I N t *
          (β * (1 - normalizedInfectious I N t) - γ * normalizedInfectious I N (t - τ))) t := by
  simp only [normalizedInfectious_def, normalizedInfectious_apply]
  constructor
  · intro hI
    have hdiv := hI.div_const N
    have hrhs : I t * (β * (1 - I t / N) - γ * (I (t - τ) / N)) / N =
        (I t / N) * (β * (1 - I t / N) - γ * (I (t - τ) / N)) := by
      ring
    rwa [hrhs] at hdiv
  · intro hF
    have hmul := hF.mul_const N
    have hfun : (fun s ↦ (I s / N) * N) = I := by
      ext s
      exact div_mul_cancel₀ (I s) hN
    have hrhs : (I t / N) * (β * (1 - I t / N) - γ * (I (t - τ) / N)) * N =
        I t * (β * (1 - I t / N) - γ * (I (t - τ) / N)) := by
      calc
        (I t / N) * (β * (1 - I t / N) - γ * (I (t - τ) / N)) * N
            = ((I t / N) * N) * (β * (1 - I t / N) - γ * (I (t - τ) / N)) := by ring
        _ = I t * (β * (1 - I t / N) - γ * (I (t - τ) / N)) := by
            rw [div_mul_cancel₀ (I t) hN]
    rw [hfun, hrhs] at hmul
    exact hmul

/-- If `N ≠ 0` and `I` satisfies the logistic-recovery equation at `t`, then
`F = normalizedInfectious I N` satisfies the normalized logistic-recovery equation at `t`. -/
theorem hasDerivAt_normalizedInfectious {I : ℝ → ℝ} {β γ N τ t : ℝ} (hN : N ≠ 0)
    (hI : HasDerivAt I (I t * (β * (1 - I t / N) - γ * (I (t - τ) / N))) t) :
    HasDerivAt (normalizedInfectious I N)
      (normalizedInfectious I N t *
        (β * (1 - normalizedInfectious I N t) - γ * normalizedInfectious I N (t - τ))) t :=
  (hasDerivAt_normalizedInfectious_iff hN).mp hI

/-- When `N ≠ 0`, `I` solves the theta-logistic-recovery equation at `t` if and only if
`F = normalizedInfectious I N` solves the normalized theta-logistic-recovery equation
at `t`. -/
theorem hasDerivAt_thetaNormalizedInfectious_iff {I : ℝ → ℝ} {θ β γ N τ t : ℝ}
    (hN : N ≠ 0) :
    HasDerivAt I (I t * (β * (1 - (I t / N) ^ θ) - γ * (I (t - τ) / N) ^ θ)) t ↔
      HasDerivAt (normalizedInfectious I N)
        (normalizedInfectious I N t *
          (β * (1 - normalizedInfectious I N t ^ θ) -
            γ * normalizedInfectious I N (t - τ) ^ θ)) t := by
  simp only [normalizedInfectious_def, normalizedInfectious_apply]
  constructor
  · intro hI
    have hdiv := hI.div_const N
    have hrhs : I t * (β * (1 - (I t / N) ^ θ) - γ * (I (t - τ) / N) ^ θ) / N =
        (I t / N) * (β * (1 - (I t / N) ^ θ) - γ * (I (t - τ) / N) ^ θ) := by
      ring
    rwa [hrhs] at hdiv
  · intro hF
    have hmul := hF.mul_const N
    have hfun : (fun s ↦ (I s / N) * N) = I := by
      ext s
      exact div_mul_cancel₀ (I s) hN
    have hrhs : (I t / N) * (β * (1 - (I t / N) ^ θ) - γ * (I (t - τ) / N) ^ θ) * N =
        I t * (β * (1 - (I t / N) ^ θ) - γ * (I (t - τ) / N) ^ θ) := by
      calc
        (I t / N) * (β * (1 - (I t / N) ^ θ) - γ * (I (t - τ) / N) ^ θ) * N
            = ((I t / N) * N) * (β * (1 - (I t / N) ^ θ) - γ * (I (t - τ) / N) ^ θ) := by ring
        _ = I t * (β * (1 - (I t / N) ^ θ) - γ * (I (t - τ) / N) ^ θ) := by
            rw [div_mul_cancel₀ (I t) hN]
    rw [hfun, hrhs] at hmul
    exact hmul

/-- If `N ≠ 0` and `I` satisfies the theta-logistic-recovery equation at `t`, then
`F = normalizedInfectious I N` satisfies the normalized theta-logistic-recovery equation
at `t`. -/
theorem hasDerivAt_thetaNormalizedInfectious {I : ℝ → ℝ} {θ β γ N τ t : ℝ} (hN : N ≠ 0)
    (hI : HasDerivAt I (I t * (β * (1 - (I t / N) ^ θ) - γ * (I (t - τ) / N) ^ θ)) t) :
    HasDerivAt (normalizedInfectious I N)
      (normalizedInfectious I N t *
        (β * (1 - normalizedInfectious I N t ^ θ) -
          γ * normalizedInfectious I N (t - τ) ^ θ)) t :=
  (hasDerivAt_thetaNormalizedInfectious_iff hN).mp hI

/-- Mean Value Theorem equilibrium relation: if `g` solves `g'(t) = Φ (g t) (g (t - δ))` for
all `t > 0` with `δ > 0`, `Φ` continuous on `ℝ × ℝ`, and `g t → L` as `t → ∞`, then
`Φ L L = 0`. -/
private lemma eq_zero_of_tendsto_of_hasDerivAt_delay {g : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {δ L : ℝ}
    (hδ : 0 < δ) (hΦ : Continuous fun p : ℝ × ℝ ↦ Φ p.1 p.2)
    (hode : ∀ t > 0, HasDerivAt g (Φ (g t) (g (t - δ))) t)
    (hlim : Tendsto g atTop (𝓝 L)) :
    Φ L L = 0 := by
  have hex : ∀ n : ℕ, ∃ ξ ∈ Set.Ioo (((n + 1 : ℕ) : ℝ) + δ) (((n + 2 : ℕ) : ℝ) + δ),
      Φ (g ξ) (g (ξ - δ)) = g ((n + 2 : ℕ) + δ) - g ((n + 1 : ℕ) + δ) := by
    intro n
    have hab : ((n + 1 : ℕ) : ℝ) + δ < ((n + 2 : ℕ) : ℝ) + δ := by
      have hlt : ((n + 1 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    have ha_pos : 0 < ((n + 1 : ℕ) : ℝ) + δ := add_pos (Nat.cast_pos.mpr (by omega)) hδ
    have hcont : ContinuousOn g (Set.Icc (((n + 1 : ℕ) : ℝ) + δ) (((n + 2 : ℕ) : ℝ) + δ)) := by
      intro x hx
      exact (hode x (lt_of_lt_of_le ha_pos hx.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo (((n + 1 : ℕ) : ℝ) + δ) (((n + 2 : ℕ) : ℝ) + δ),
        HasDerivAt g (Φ (g x) (g (x - δ))) x := by
      intro x hx
      exact hode x (lt_trans ha_pos hx.1)
    obtain ⟨ξ, hξmem, hξslope⟩ := exists_hasDerivAt_eq_slope g
      (fun x ↦ Φ (g x) (g (x - δ))) hab hcont hderiv
    refine ⟨ξ, hξmem, ?_⟩
    have hsub : (((n + 2 : ℕ) : ℝ) + δ) - (((n + 1 : ℕ) : ℝ) + δ) = 1 := by
      push_cast
      ring
    rw [hsub, div_one] at hξslope
    exact hξslope
  choose ξ hξmem hξeq using hex
  have hξtop : Tendsto ξ atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    linarith [(hξmem n).1]
  have hξdel : Tendsto (fun n ↦ ξ n - δ) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-δ) hξtop
  have hpair : Tendsto (fun n ↦ (g (ξ n), g (ξ n - δ))) atTop (𝓝 (L, L)) :=
    (hlim.comp hξtop).prodMk_nhds (hlim.comp hξdel)
  have hlhs : Tendsto (fun n ↦ Φ (g (ξ n)) (g (ξ n - δ))) atTop (𝓝 (Φ L L)) :=
    hΦ.continuousAt.tendsto.comp hpair
  have hrhs_lim :
      Tendsto (fun n : ℕ ↦ g ((n + 2 : ℕ) + δ) - g ((n + 1 : ℕ) + δ)) atTop (𝓝 (L - L)) := by
    have h2 : Tendsto (fun n : ℕ ↦ g ((n + 2 : ℕ) + δ)) atTop (𝓝 L) := by
      have harg : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) + δ) atTop atTop := by
        simpa [Nat.cast_add] using tendsto_atTop_add_const_right atTop δ
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      exact hlim.comp harg
    have h1 : Tendsto (fun n : ℕ ↦ g ((n + 1 : ℕ) + δ)) atTop (𝓝 L) := by
      have harg : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) + δ) atTop atTop := by
        simpa [Nat.cast_add] using tendsto_atTop_add_const_right atTop δ
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      exact hlim.comp harg
    exact h2.sub h1
  have hrhs : Tendsto (fun n : ℕ ↦ Φ (g (ξ n)) (g (ξ n - δ))) atTop (𝓝 0) := by
    simpa [hξeq, sub_self] using hrhs_lim
  exact tendsto_nhds_unique hlhs hrhs

/-- Any nonzero asymptotic limit `F_inf` of a solution `F` to the normalized logistic-recovery
equation on `(0, ∞)` equals `β / (β + γ)`. -/
theorem tendsto_normalizedInfectious_eq {F : ℝ → ℝ} {β γ τ F_inf : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ)
    (hode : ∀ t > 0, HasDerivAt F (F t * (β * (1 - F t) - γ * F (t - τ))) t)
    (hlim : Tendsto F atTop (𝓝 F_inf)) (hne : F_inf ≠ 0) :
    F_inf = β / (β + γ) := by
  have heq : F_inf * (β * (1 - F_inf) - γ * F_inf) = 0 :=
    eq_zero_of_tendsto_of_hasDerivAt_delay hτ
      (Φ := fun u v ↦ u * (β * (1 - u) - γ * v))
      (by fun_prop) hode hlim
  have hlin : β * (1 - F_inf) - γ * F_inf = 0 := (mul_eq_zero.mp heq).resolve_left hne
  have hden : β + γ ≠ 0 := (add_pos hβ hγ).ne'
  field_simp
  linarith

/-- Differentiable-on-`(0, ∞)` version of the nonzero asymptotic limit theorem: if `F` is
differentiable on `(0, ∞)`, satisfies `deriv F t = F t * (β * (1 - F t) - γ * F (t - τ))`
for `t > 0`, and tends to `F_inf ≠ 0` at `∞`, then `F_inf = β / (β + γ)`. -/
theorem tendsto_normalizedInfectious_eq_of_deriv {F : ℝ → ℝ} {β γ τ F_inf : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ)
    (hdiff : DifferentiableOn ℝ F (Set.Ioi 0))
    (hode : ∀ t > 0, deriv F t = F t * (β * (1 - F t) - γ * F (t - τ)))
    (hlim : Tendsto F atTop (𝓝 F_inf)) (hne : F_inf ≠ 0) :
    F_inf = β / (β + γ) := by
  refine tendsto_normalizedInfectious_eq hβ hγ hτ (fun t ht ↦ ?_) hlim hne
  have hd : DifferentiableAt ℝ F t := (hdiff t ht).differentiableAt (isOpen_Ioi.mem_nhds ht)
  exact (hode t ht) ▸ hd.hasDerivAt

/-- Dimensionless infection rate `\tilde{\beta} = \beta \tau`. -/
def scaledBeta (β τ : ℝ) : ℝ := β * τ

/-- Definitional unfolding of `scaledBeta`. -/
theorem scaledBeta_def (β τ : ℝ) : scaledBeta β τ = β * τ := rfl

/-- Pointwise evaluation of `scaledBeta`. -/
@[simp, grind =]
theorem scaledBeta_apply (β τ : ℝ) : scaledBeta β τ = β * τ := rfl

/-- Theta-rescaled dimensionless infection rate `\tilde{\beta}_\theta = \theta \beta \tau`. -/
def thetaScaledBeta (θ β τ : ℝ) : ℝ := θ * β * τ

/-- Definitional unfolding of `thetaScaledBeta`. -/
theorem thetaScaledBeta_def (θ β τ : ℝ) : thetaScaledBeta θ β τ = θ * β * τ := rfl

/-- Pointwise evaluation of `thetaScaledBeta`. -/
@[simp, grind =]
theorem thetaScaledBeta_apply (θ β τ : ℝ) : thetaScaledBeta θ β τ = θ * β * τ := rfl

/-- Dimensionless equilibrium infectious level `\beta^* = \beta / (\beta + \gamma)`. -/
def starBeta (β γ : ℝ) : ℝ := β / (β + γ)

/-- Definitional unfolding of `starBeta`. -/
theorem starBeta_def (β γ : ℝ) : starBeta β γ = β / (β + γ) := rfl

/-- Pointwise evaluation of `starBeta`. -/
@[simp, grind =]
theorem starBeta_apply (β γ : ℝ) : starBeta β γ = β / (β + γ) := rfl

/-- Dimensionless recovery ratio `\gamma^* = \gamma / (\beta + \gamma)`. -/
def starGamma (β γ : ℝ) : ℝ := γ / (β + γ)

/-- Definitional unfolding of `starGamma`. -/
theorem starGamma_def (β γ : ℝ) : starGamma β γ = γ / (β + γ) := rfl

/-- Pointwise evaluation of `starGamma`. -/
@[simp, grind =]
theorem starGamma_apply (β γ : ℝ) : starGamma β γ = γ / (β + γ) := rfl

/-- Reciprocal basic reproduction ratio `\rho = \gamma / \beta`. -/
def reproductionRecip (β γ : ℝ) : ℝ := γ / β

/-- Definitional unfolding of `reproductionRecip`. -/
theorem reproductionRecip_def (β γ : ℝ) : reproductionRecip β γ = γ / β := rfl

/-- Pointwise evaluation of `reproductionRecip`. -/
@[simp, grind =]
theorem reproductionRecip_apply (β γ : ℝ) : reproductionRecip β γ = γ / β := rfl

/-- Linearized instantaneous coefficient `b = \tilde{\beta} \beta^*`. -/
def linCoeffB (βtilde βstar : ℝ) : ℝ := βtilde * βstar

/-- Definitional unfolding of `linCoeffB`. -/
theorem linCoeffB_def (βtilde βstar : ℝ) : linCoeffB βtilde βstar = βtilde * βstar := rfl

/-- Pointwise evaluation of `linCoeffB`. -/
@[simp, grind =]
theorem linCoeffB_apply (βtilde βstar : ℝ) : linCoeffB βtilde βstar = βtilde * βstar := rfl

/-- Linearized delayed coefficient `c = \tilde{\beta} \gamma^*`. -/
def linCoeffC (βtilde γstar : ℝ) : ℝ := βtilde * γstar

/-- Definitional unfolding of `linCoeffC`. -/
theorem linCoeffC_def (βtilde γstar : ℝ) : linCoeffC βtilde γstar = βtilde * γstar := rfl

/-- Pointwise evaluation of `linCoeffC`. -/
@[simp, grind =]
theorem linCoeffC_apply (βtilde γstar : ℝ) : linCoeffC βtilde γstar = βtilde * γstar := rfl

/-- Characteristic gain parameter `B = c \exp(b)`. -/
def charGain (b c : ℝ) : ℝ := c * Real.exp b

/-- Definitional unfolding of `charGain`. -/
theorem charGain_def (b c : ℝ) : charGain b c = c * Real.exp b := rfl

/-- Pointwise evaluation of `charGain`. -/
@[simp, grind =]
theorem charGain_apply (b c : ℝ) : charGain b c = c * Real.exp b := rfl

/-- Whenever `\beta + \gamma \ne 0`, `\beta^* + \gamma^* = 1`. -/
theorem starBeta_add_starGamma {β γ : ℝ} (hβγ : β + γ ≠ 0) :
    starBeta β γ + starGamma β γ = 1 := by
  simp only [starBeta_apply, starGamma_apply]
  field_simp

/-- For positive rates `\beta > 0` and `\gamma > 0`, `\beta^* + \gamma^* = 1`. -/
theorem starBeta_add_starGamma_of_pos {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    starBeta β γ + starGamma β γ = 1 :=
  starBeta_add_starGamma (add_pos hβ hγ).ne'

/-- Positivity of `\beta^* = \beta / (\beta + \gamma)` when `\beta > 0` and `\gamma > 0`. -/
theorem starBeta_pos {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    0 < starBeta β γ := by
  rw [starBeta_apply]
  exact div_pos hβ (add_pos hβ hγ)

/-- Positivity of `\gamma^* = \gamma / (\beta + \gamma)` when `\beta > 0` and `\gamma > 0`. -/
theorem starGamma_pos {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    0 < starGamma β γ := by
  rw [starGamma_apply]
  exact div_pos hγ (add_pos hβ hγ)

/-- Expresses `linCoeffC βtilde (starGamma β γ)` in terms of `reproductionRecip β γ` and
`linCoeffB βtilde (starBeta β γ)` whenever `\beta \ne 0`. -/
theorem linCoeffC_eq_reproductionRecip_mul {β γ : ℝ} (βtilde : ℝ) (hβ : β ≠ 0) :
    linCoeffC βtilde (starGamma β γ) =
      reproductionRecip β γ * linCoeffB βtilde (starBeta β γ) := by
  simp only [linCoeffC_apply, starGamma_apply, reproductionRecip_apply, linCoeffB_apply,
    starBeta_apply]
  by_cases hβγ : β + γ = 0
  · simp [hβγ]
  · field_simp

/-- When `\beta^* + \gamma^* = 1`, the sum of linearized coefficients
`linCoeffB βtilde βstar + linCoeffC βtilde γstar` equals `\tilde{\beta}`. -/
theorem linCoeffB_add_linCoeffC {βtilde βstar γstar : ℝ} (hsum : βstar + γstar = 1) :
    linCoeffB βtilde βstar + linCoeffC βtilde γstar = βtilde := by
  simp only [linCoeffB_apply, linCoeffC_apply]
  calc
    βtilde * βstar + βtilde * γstar = βtilde * (βstar + γstar) := by ring
    _ = βtilde * 1 := by rw [hsum]
    _ = βtilde := mul_one βtilde

/-- Dimensionless rescaled infectious level `f(t_\tau) = F(\tau t_\tau) / \beta^*`. -/
def rescaledInfectious (β γ τ : ℝ) (F : ℝ → ℝ) (t_τ : ℝ) : ℝ :=
  F (τ * t_τ) / starBeta β γ

/-- Definitional unfolding of `rescaledInfectious`. -/
theorem rescaledInfectious_def (β γ τ : ℝ) (F : ℝ → ℝ) :
    rescaledInfectious β γ τ F = fun t_τ ↦ F (τ * t_τ) / starBeta β γ := rfl

/-- Pointwise evaluation of `rescaledInfectious`. -/
@[simp, grind =]
theorem rescaledInfectious_apply (β γ τ : ℝ) (F : ℝ → ℝ) (t_τ : ℝ) :
    rescaledInfectious β γ τ F t_τ = F (τ * t_τ) / starBeta β γ := rfl

/-- Dimensionless rescaled initial history `\phi(t_\tau) = \Phi(\tau t_\tau) / \beta^*`. -/
def rescaledHistory (β γ τ : ℝ) (Φ : ℝ → ℝ) (t_τ : ℝ) : ℝ :=
  Φ (τ * t_τ) / starBeta β γ

/-- Definitional unfolding of `rescaledHistory`. -/
theorem rescaledHistory_def (β γ τ : ℝ) (Φ : ℝ → ℝ) :
    rescaledHistory β γ τ Φ = fun t_τ ↦ Φ (τ * t_τ) / starBeta β γ := rfl

/-- Pointwise evaluation of `rescaledHistory`. -/
@[simp, grind =]
theorem rescaledHistory_apply (β γ τ : ℝ) (Φ : ℝ → ℝ) (t_τ : ℝ) :
    rescaledHistory β γ τ Φ t_τ = Φ (τ * t_τ) / starBeta β γ := rfl

/-- Pointwise equivalence between the normalized logistic-recovery ODE at `t = \tau t_\tau`
and the dimensionless rescaled ODE at `t_\tau`. -/
private lemma hasDerivAt_rescaledInfectious_at_iff {F : ℝ → ℝ} {β γ τ t_τ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ) :
    HasDerivAt F
        (F (τ * t_τ) * (β * (1 - F (τ * t_τ)) - γ * F (τ * t_τ - τ))) (τ * t_τ) ↔
      HasDerivAt (rescaledInfectious β γ τ F)
        (scaledBeta β τ * rescaledInfectious β γ τ F t_τ *
          ((1 - starBeta β γ * rescaledInfectious β γ τ F t_τ) -
            starGamma β γ * rescaledInfectious β γ τ F (t_τ - 1))) t_τ := by
  have hβγ : β + γ ≠ 0 := (add_pos hβ hγ).ne'
  have hstar : starBeta β γ ≠ 0 := (starBeta_pos hβ hγ).ne'
  have hτne : τ ≠ 0 := hτ.ne'
  simp only [rescaledInfectious_def, rescaledInfectious_apply, scaledBeta_apply,
    starBeta_apply, starGamma_apply]
  have hdel : τ * (t_τ - 1) = τ * t_τ - τ := by ring
  rw [hdel]
  constructor
  · intro hF
    have hcomp : HasDerivAt (fun s ↦ F (τ * s))
        (F (τ * t_τ) * (β * (1 - F (τ * t_τ)) - γ * F (τ * t_τ - τ)) * τ) t_τ := by
      have hlin : HasDerivAt (fun s : ℝ ↦ τ * s) τ t_τ := by
        simpa using (hasDerivAt_id t_τ).const_mul τ
      exact hF.comp t_τ hlin
    refine (hcomp.div_const (β / (β + γ))).congr_deriv ?_
    field_simp [hβ.ne', hβγ]
  · intro hf
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / τ) (1 / τ) (τ * t_τ) := by
      simpa using (hasDerivAt_id (τ * t_τ)).div_const τ
    have hf' : HasDerivAt (fun s ↦ F (τ * s) / (β / (β + γ)))
        (β * τ * (F (τ * t_τ) / (β / (β + γ))) *
          ((1 - (β / (β + γ)) * (F (τ * t_τ) / (β / (β + γ)))) -
            (γ / (β + γ)) * (F (τ * t_τ - τ) / (β / (β + γ))))) ((τ * t_τ) / τ) := by
      rwa [mul_div_cancel_left₀ t_τ hτne]
    have hcomp := (hf'.comp (τ * t_τ) hdiv).mul_const (β / (β + γ))
    have hfun : ∀ t, F t =
        ((fun s ↦ F (τ * s) / (β / (β + γ))) ∘ fun t ↦ t / τ) t * (β / (β + γ)) := by
      intro t
      dsimp only [Function.comp_apply]
      rw [mul_div_cancel₀ t hτne]
      exact (div_mul_cancel₀ (F t) (by simpa [starBeta_apply] using hstar)).symm
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall hfun)).congr_deriv ?_
    field_simp [hβ.ne', hβγ, hτne]

/-- Equivalence between solving the normalized logistic-recovery equation on `(0, ∞)` and
solving the dimensionless scaled equation on `(0, ∞)`. -/
theorem rescaledInfectious_ode_iff {F : ℝ → ℝ} {β γ τ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ) :
    (∀ t > 0, HasDerivAt F (F t * (β * (1 - F t) - γ * F (t - τ))) t) ↔
      (∀ t_τ > 0, HasDerivAt (rescaledInfectious β γ τ F)
        (scaledBeta β τ * rescaledInfectious β γ τ F t_τ *
          ((1 - starBeta β γ * rescaledInfectious β γ τ F t_τ) -
            starGamma β γ * rescaledInfectious β γ τ F (t_τ - 1))) t_τ) := by
  constructor
  · intro hF t_τ ht_τ
    exact (hasDerivAt_rescaledInfectious_at_iff hβ hγ hτ).mp (hF (τ * t_τ) (mul_pos hτ ht_τ))
  · intro hf t ht
    have hsub := (hasDerivAt_rescaledInfectious_at_iff (F := F) hβ hγ hτ).mpr
      (hf (t / τ) (div_pos ht hτ))
    have hmul : τ * (t / τ) = t := mul_div_cancel₀ t hτ.ne'
    rwa [hmul] at hsub

/-- Equivalence between matching the initial history `F = \Phi` on `[-\tau, 0]` and matching
the rescaled history `rescaledInfectious β γ τ F = rescaledHistory β γ τ Φ` on `[-1, 0]`. -/
theorem rescaledInfectious_history_iff {F Φ : ℝ → ℝ} {β γ τ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ) :
    (∀ t ∈ Set.Icc (-τ) 0, F t = Φ t) ↔
      (∀ t_τ ∈ Set.Icc (-1) 0,
        rescaledInfectious β γ τ F t_τ = rescaledHistory β γ τ Φ t_τ) := by
  have hstar : starBeta β γ ≠ 0 := (starBeta_pos hβ hγ).ne'
  simp only [rescaledInfectious_apply, rescaledHistory_apply, Set.mem_Icc]
  constructor
  · intro h t_τ ⟨ht1, ht2⟩
    have hmem : -τ ≤ τ * t_τ ∧ τ * t_τ ≤ 0 := by
      refine ⟨?_, ?_⟩
      · calc
          -τ = τ * (-1) := by ring
          _ ≤ τ * t_τ := mul_le_mul_of_nonneg_left ht1 hτ.le
      · calc
          τ * t_τ ≤ τ * 0 := mul_le_mul_of_nonneg_left ht2 hτ.le
          _ = 0 := mul_zero τ
    rw [h (τ * t_τ) hmem]
  · intro h t ⟨ht1, ht2⟩
    have hmem : -1 ≤ t / τ ∧ t / τ ≤ 0 := by
      refine ⟨?_, ?_⟩
      · calc
          (-1 : ℝ) = -τ / τ := by field_simp [hτ.ne']
          _ ≤ t / τ := div_le_div_of_nonneg_right ht1 hτ.le
      · calc
          t / τ ≤ 0 / τ := div_le_div_of_nonneg_right ht2 hτ.le
          _ = 0 := zero_div τ
    have hdiv := h (t / τ) hmem
    rw [mul_div_cancel₀ t hτ.ne'] at hdiv
    exact (div_left_inj₀ hstar).mp hdiv

/-- Complete 1-to-1 initial-value-problem equivalence under dimensionless rescaling:
for `\beta > 0`, `\gamma > 0`, `\tau > 0`, `F` solves the normalized logistic-recovery
equation for `t > 0` with `F t = \Phi t` on `[-\tau, 0]` if and only if
`f = rescaledInfectious β γ τ F` solves the scaled equation for `t_\tau > 0` with
`f t_\tau = rescaledHistory β γ τ Φ t_\tau` on `[-1, 0]`. -/
theorem rescaledInfectious_iff {F Φ : ℝ → ℝ} {β γ τ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ) :
    ((∀ t > 0, HasDerivAt F (F t * (β * (1 - F t) - γ * F (t - τ))) t) ∧
        (∀ t ∈ Set.Icc (-τ) 0, F t = Φ t)) ↔
      ((∀ t_τ > 0, HasDerivAt (rescaledInfectious β γ τ F)
          (scaledBeta β τ * rescaledInfectious β γ τ F t_τ *
            ((1 - starBeta β γ * rescaledInfectious β γ τ F t_τ) -
              starGamma β γ * rescaledInfectious β γ τ F (t_τ - 1))) t_τ) ∧
        (∀ t_τ ∈ Set.Icc (-1) 0,
          rescaledInfectious β γ τ F t_τ = rescaledHistory β γ τ Φ t_τ)) :=
  and_congr (rescaledInfectious_ode_iff hβ hγ hτ) (rescaledInfectious_history_iff hβ hγ hτ)

/-- Any nonzero asymptotic limit `f_inf` of a solution `f` to the scaled dimensionless
equation on `(0, ∞)` equals `1`. -/
theorem tendsto_rescaledInfectious_eq {f : ℝ → ℝ} {β γ τ f_inf : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ)
    (hode : ∀ t_τ > 0, HasDerivAt f
      (scaledBeta β τ * f t_τ * ((1 - starBeta β γ * f t_τ) - starGamma β γ * f (t_τ - 1))) t_τ)
    (hlim : Tendsto f atTop (𝓝 f_inf)) (hne : f_inf ≠ 0) :
    f_inf = 1 := by
  have heq : scaledBeta β τ * f_inf *
      ((1 - starBeta β γ * f_inf) - starGamma β γ * f_inf) = 0 :=
    eq_zero_of_tendsto_of_hasDerivAt_delay zero_lt_one
      (Φ := fun u v ↦ scaledBeta β τ * u * ((1 - starBeta β γ * u) - starGamma β γ * v))
      (by fun_prop) hode hlim
  have hscale : scaledBeta β τ ≠ 0 := by
    rw [scaledBeta_apply]
    exact (mul_pos hβ hτ).ne'
  have hprod : scaledBeta β τ * f_inf ≠ 0 := mul_ne_zero hscale hne
  have hlin : (1 - starBeta β γ * f_inf) - starGamma β γ * f_inf = 0 :=
    (mul_eq_zero.mp heq).resolve_left hprod
  have hsum : starBeta β γ + starGamma β γ = 1 := starBeta_add_starGamma_of_pos hβ hγ
  calc
    f_inf = (starBeta β γ + starGamma β γ) * f_inf := by rw [hsum, one_mul]
    _ = starBeta β γ * f_inf + starGamma β γ * f_inf := by ring
    _ = 1 := by linarith

/-- Theta-model power-transformed dimensionless infectious variable
`f_\theta(t_\tau) = (F(\tau t_\tau))^\theta / \beta^*`. -/
def thetaRescaledInfectious (θ β γ τ : ℝ) (F : ℝ → ℝ) (t_τ : ℝ) : ℝ :=
  (F (τ * t_τ)) ^ θ / starBeta β γ

/-- Definitional unfolding of `thetaRescaledInfectious`. -/
theorem thetaRescaledInfectious_def (θ β γ τ : ℝ) (F : ℝ → ℝ) :
    thetaRescaledInfectious θ β γ τ F = fun t_τ ↦ (F (τ * t_τ)) ^ θ / starBeta β γ := rfl

/-- Pointwise evaluation of `thetaRescaledInfectious`. -/
@[simp, grind =]
theorem thetaRescaledInfectious_apply (θ β γ τ : ℝ) (F : ℝ → ℝ) (t_τ : ℝ) :
    thetaRescaledInfectious θ β γ τ F t_τ = (F (τ * t_τ)) ^ θ / starBeta β γ := rfl

/-- Pointwise equivalence between the normalized theta-logistic-recovery equation at
`t = \tau t_\tau` and the standard dimensionless scaled equation with `\theta \beta \tau`
at `t_\tau`, when `t_\tau > 0`, `\theta \ne 0`, and `F` is positive on `[-\tau, \infty)`. -/
private lemma hasDerivAt_thetaRescaledInfectious_at_iff {F : ℝ → ℝ} {θ β γ τ t_τ : ℝ}
    (hθ : θ ≠ 0) (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ) (ht_τ : 0 < t_τ)
    (hpos : ∀ t ∈ Set.Ici (-τ), 0 < F t) :
    HasDerivAt F
        (F (τ * t_τ) * (β * (1 - F (τ * t_τ) ^ θ) - γ * F (τ * t_τ - τ) ^ θ)) (τ * t_τ) ↔
      HasDerivAt (thetaRescaledInfectious θ β γ τ F)
        (thetaScaledBeta θ β τ * thetaRescaledInfectious θ β γ τ F t_τ *
          ((1 - starBeta β γ * thetaRescaledInfectious θ β γ τ F t_τ) -
            starGamma β γ * thetaRescaledInfectious θ β γ τ F (t_τ - 1))) t_τ := by
  have hβγ : β + γ ≠ 0 := (add_pos hβ hγ).ne'
  have hτne : τ ≠ 0 := hτ.ne'
  have hmul_pos : 0 < τ * t_τ := mul_pos hτ ht_τ
  have hpos1 : 0 < F (τ * t_τ) := hpos (τ * t_τ) (by change -τ ≤ τ * t_τ; linarith)
  have hpos2 : 0 < F (τ * t_τ - τ) := hpos (τ * t_τ - τ) (by change -τ ≤ τ * t_τ - τ; linarith)
  simp only [thetaRescaledInfectious_def, thetaRescaledInfectious_apply, thetaScaledBeta_apply,
    starBeta_apply, starGamma_apply]
  have hdel : τ * (t_τ - 1) = τ * t_τ - τ := by ring
  rw [hdel]
  constructor
  · intro hF
    have hcomp : HasDerivAt (fun s ↦ F (τ * s))
        (F (τ * t_τ) * (β * (1 - F (τ * t_τ) ^ θ) - γ * F (τ * t_τ - τ) ^ θ) * τ) t_τ := by
      have hlin : HasDerivAt (fun s : ℝ ↦ τ * s) τ t_τ := by
        simpa using (hasDerivAt_id t_τ).const_mul τ
      exact hF.comp t_τ hlin
    refine ((hcomp.rpow_const (p := θ) (Or.inl hpos1.ne')).div_const (β / (β + γ))).congr_deriv ?_
    rw [Real.rpow_sub_one hpos1.ne' θ]
    field_simp [hpos1.ne', hβ.ne', hβγ]
  · intro hf
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / τ) (1 / τ) (τ * t_τ) := by
      simpa using (hasDerivAt_id (τ * t_τ)).div_const τ
    have hf' : HasDerivAt (fun s ↦ F (τ * s) ^ θ / (β / (β + γ)))
        (θ * β * τ * (F (τ * t_τ) ^ θ / (β / (β + γ))) *
          ((1 - (β / (β + γ)) * (F (τ * t_τ) ^ θ / (β / (β + γ)))) -
            (γ / (β + γ)) * (F (τ * t_τ - τ) ^ θ / (β / (β + γ))))) ((τ * t_τ) / τ) := by
      rwa [mul_div_cancel_left₀ t_τ hτne]
    have hprod : HasDerivAt
        (fun t : ℝ ↦ (β / (β + γ)) *
          (((fun s ↦ F (τ * s) ^ θ / (β / (β + γ))) ∘ fun t ↦ t / τ) t))
        ((β / (β + γ)) * (θ * β * τ * (F (τ * t_τ) ^ θ / (β / (β + γ))) *
          ((1 - (β / (β + γ)) * (F (τ * t_τ) ^ θ / (β / (β + γ)))) -
            (γ / (β + γ)) * (F (τ * t_τ - τ) ^ θ / (β / (β + γ)))) * (1 / τ))) (τ * t_τ) :=
      (hf'.comp (τ * t_τ) hdiv).const_mul (β / (β + γ))
    have hstar_pos : 0 < β / (β + γ) := div_pos hβ (add_pos hβ hγ)
    have hbase_eq : (β / (β + γ)) *
        (((fun s ↦ F (τ * s) ^ θ / (β / (β + γ))) ∘ fun t ↦ t / τ) (τ * t_τ)) =
        F (τ * t_τ) ^ θ := by
      dsimp only [Function.comp_apply]
      rw [mul_div_cancel_left₀ t_τ hτne, mul_div_cancel₀ _ hstar_pos.ne']
    have hbase_pos : 0 < (β / (β + γ)) *
        (((fun s ↦ F (τ * s) ^ θ / (β / (β + γ))) ∘ fun t ↦ t / τ) (τ * t_τ)) := by
      rw [hbase_eq]
      exact Real.rpow_pos_of_pos hpos1 θ
    have hback := hprod.rpow_const (p := 1 / θ) (Or.inl hbase_pos.ne')
    have hnhds : F =ᶠ[𝓝 (τ * t_τ)] fun t ↦
        ((β / (β + γ)) *
          (((fun s ↦ F (τ * s) ^ θ / (β / (β + γ))) ∘ fun t ↦ t / τ) t)) ^ (1 / θ) := by
      have hmem : Set.Ioi (-τ) ∈ 𝓝 (τ * t_τ) :=
        isOpen_Ioi.mem_nhds (by change -τ < τ * t_τ; linarith)
      filter_upwards [hmem] with t ht
      have ht_pos : 0 < F t := hpos t ht.le
      dsimp only [Function.comp_apply]
      rw [mul_div_cancel₀ t hτne, mul_div_cancel₀ _ hstar_pos.ne',
        ← Real.rpow_mul ht_pos.le, mul_one_div_cancel hθ, Real.rpow_one]
    refine (hback.congr_of_eventuallyEq hnhds).congr_deriv ?_
    rw [hbase_eq, Real.rpow_sub_one (Real.rpow_pos_of_pos hpos1 θ).ne' (1 / θ),
      ← Real.rpow_mul hpos1.le, mul_one_div_cancel hθ, Real.rpow_one]
    have hpθ : F (τ * t_τ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hpos1 θ).ne'
    field_simp [hθ, hβ.ne', hβγ, hτne, hpθ]

/-- Equivalence between solving the normalized theta-logistic-recovery equation on `(0, ∞)`
and solving the dimensionless scaled equation with `\tilde{\beta}_\theta = \theta \beta \tau`
for `f_\theta(t_\tau) = (F(\tau t_\tau))^\theta / \beta^*`, assuming `F > 0` on `[-\tau, \infty)`
and `\theta \ne 0`. -/
theorem thetaRescaledInfectious_ode_iff {F : ℝ → ℝ} {θ β γ τ : ℝ}
    (hθ : θ ≠ 0) (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ)
    (hpos : ∀ t ∈ Set.Ici (-τ), 0 < F t) :
    (∀ t > 0, HasDerivAt F (F t * (β * (1 - F t ^ θ) - γ * F (t - τ) ^ θ)) t) ↔
      (∀ t_τ > 0, HasDerivAt (thetaRescaledInfectious θ β γ τ F)
        (thetaScaledBeta θ β τ * thetaRescaledInfectious θ β γ τ F t_τ *
          ((1 - starBeta β γ * thetaRescaledInfectious θ β γ τ F t_τ) -
            starGamma β γ * thetaRescaledInfectious θ β γ τ F (t_τ - 1))) t_τ) := by
  constructor
  · intro hF t_τ ht_τ
    exact (hasDerivAt_thetaRescaledInfectious_at_iff hθ hβ hγ hτ ht_τ hpos).mp
      (hF (τ * t_τ) (mul_pos hτ ht_τ))
  · intro hf t ht
    have hdiv_pos : 0 < t / τ := div_pos ht hτ
    have hsub := (hasDerivAt_thetaRescaledInfectious_at_iff (F := F)
      hθ hβ hγ hτ hdiv_pos hpos).mpr (hf (t / τ) hdiv_pos)
    have hmul : τ * (t / τ) = t := mul_div_cancel₀ t hτ.ne'
    rwa [hmul] at hsub

/-- Power reduction of the theta-logistic-recovery equation: if `\theta \ne 0`, `\beta > 0`,
`\gamma > 0`, `\tau > 0`, and `F` is positive on `[-\tau, \infty)` and satisfies the normalized
theta-logistic-recovery equation for `t > 0`, then
`f_\theta(t_\tau) = (F(\tau t_\tau))^\theta / \beta^*` satisfies the standard dimensionless
scaled equation with `\tilde{\beta}_\theta = \theta \beta \tau` for `t_\tau > 0`. -/
theorem hasDerivAt_thetaRescaledInfectious {F : ℝ → ℝ} {θ β γ τ : ℝ}
    (hθ : θ ≠ 0) (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ)
    (hpos : ∀ t ∈ Set.Ici (-τ), 0 < F t)
    (hode : ∀ t > 0, HasDerivAt F (F t * (β * (1 - F t ^ θ) - γ * F (t - τ) ^ θ)) t) :
    ∀ t_τ > 0, HasDerivAt (thetaRescaledInfectious θ β γ τ F)
      (thetaScaledBeta θ β τ * thetaRescaledInfectious θ β γ τ F t_τ *
        ((1 - starBeta β γ * thetaRescaledInfectious θ β γ τ F t_τ) -
          starGamma β γ * thetaRescaledInfectious θ β γ τ F (t_τ - 1))) t_τ :=
  (thetaRescaledInfectious_ode_iff hθ hβ hγ hτ hpos).mp hode

/-! ### Section 12: Alternative Van der Plank Form -/

/-- Algebraic equivalence rewriting the scaled logistic-recovery right-hand side as a
logistic growth term perturbed by a Van der Plank delayed recovery term: when
`\beta^* + \gamma^* = 1`,
`\tilde{\beta} u ((1 - \beta^* u) - \gamma^* v) =`
`\tilde{\beta} u (1 - u) + (\tilde{\beta} \gamma^*) u (u - v)`. -/
theorem vanDerPlank_rhs_eq {βtilde βstar γstar : ℝ} (hsum : βstar + γstar = 1) (u v : ℝ) :
    βtilde * u * ((1 - βstar * u) - γstar * v) =
      βtilde * u * (1 - u) + (βtilde * γstar) * u * (u - v) := by
  have hbeta : βstar = 1 - γstar := by linarith
  rw [hbeta]
  ring

/-- Van der Plank algebraic equivalence expressed with `linCoeffC βtilde γstar`. -/
theorem vanDerPlank_rhs_eq_linCoeffC {βtilde βstar γstar : ℝ}
    (hsum : βstar + γstar = 1) (u v : ℝ) :
    βtilde * u * ((1 - βstar * u) - γstar * v) =
      βtilde * u * (1 - u) + linCoeffC βtilde γstar * u * (u - v) := by
  rw [linCoeffC_apply]
  exact vanDerPlank_rhs_eq hsum u v

/-- Equivalence between the scaled dimensionless equation and its Van der Plank perturbation
form when `\beta + \gamma \ne 0`. -/
theorem hasDerivAt_vanDerPlank_iff {f : ℝ → ℝ} {β γ τ t : ℝ} (hβγ : β + γ ≠ 0) :
    HasDerivAt f
        (scaledBeta β τ * f t *
          ((1 - starBeta β γ * f t) - starGamma β γ * f (t - 1))) t ↔
      HasDerivAt f
        (scaledBeta β τ * f t * (1 - f t) +
          linCoeffC (scaledBeta β τ) (starGamma β γ) * f t * (f t - f (t - 1))) t := by
  rw [vanDerPlank_rhs_eq_linCoeffC (starBeta_add_starGamma hβγ)]

end Papers.arxiv_2206_03133

end
