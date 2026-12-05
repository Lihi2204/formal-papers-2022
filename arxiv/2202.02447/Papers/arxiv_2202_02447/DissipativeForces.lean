module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Segovia, L. C. Vestal, Z. E.
   Musielak, "Nonstandard Null Lagrangians and Gauge Functions and Dissipative Forces in
   Dynamics", arXiv:2202.02447, https://arxiv.org/abs/2202.02447, DOI:
   https://doi.org/10.1016/j.physleta.2022.128457. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02447.GaugeAndNullLagrangians
public import Papers.arxiv_2202_02447.InertiaLagrangians

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Dissipative Forces from Nonstandard Null Lagrangians

Formalization of modified nonstandard Lagrangians obtained by subtracting the partial time
derivative of the generalized gauge function from the two nonstandard inertia Lagrangians,
together with the resulting generalized forcing function, modified equations of motion, velocity
injectivity, stationary-action trajectory witnesses, and statement discrepancy witnesses.

## Main declarations

* `Papers.arxiv_2202_02447.modifiedFirstLagrangian`,
  `Papers.arxiv_2202_02447.modifiedSecondLagrangian`: modified nonstandard Lagrangians
  $L_t = L_{ns} - \partial_t \Phi_{gn}$ (`*_def`, `*_apply`).
* `Papers.arxiv_2202_02447.generalizedForcing`,
  `Papers.arxiv_2202_02447.modifiedFirstForce`,
  `Papers.arxiv_2202_02447.modifiedSecondForce`: the generalized forcing
  $F(t, q) = -\partial_q (\partial_t \Phi_{gn})(t, q)$ and repaired acceleration-form forces
  $F_1, F_2$ (`*_def`, `*_apply`).
* `Papers.arxiv_2202_02447.writtenSecondELLHS`,
  `Papers.arxiv_2202_02447.writtenModifiedFirstForce`,
  `Papers.arxiv_2202_02447.writtenModifiedSecondForce`,
  `Papers.arxiv_2202_02447.writtenGeneralizedForcing`: verbatim printed formulas from
  Sections 4 and 5 (`*_def`, `*_apply`).
* `Papers.arxiv_2202_02447.sub_gaugeTimeDeriv_autonomousGauge`,
  `Papers.arxiv_2202_02447.eulerLagrange_sub_autonomousGauge`,
  `Papers.arxiv_2202_02447.eulerLagrange_sub_generalizedGaugeTimeDeriv`: invariance
  under subtracting $\partial_t \Phi_n$ and the Euler–Lagrange shift by `generalizedForcing`.
* `Papers.arxiv_2202_02447.generalizedForcing_eq_posDeriv_energy`,
  `Papers.arxiv_2202_02447.eulerLagrange_generalizedGaugeEnergy`,
  `Papers.arxiv_2202_02447.generalizedForcing_eq_neg_timeDeriv_posDeriv`,
  `Papers.arxiv_2202_02447.generalizedForcing_eq`,
  `Papers.arxiv_2202_02447.generalizedForcing_eq_zero_iff`,
  `Papers.arxiv_2202_02447.generalizedForcing_forall_eq_zero_iff`,
  `Papers.arxiv_2202_02447.generalizedForcing_const`: energy-derivative and
  mixed-partial representations, non-nullness of $E_{gn}$, explicit rational form, and
  zero-forcing characterizations.
* `Papers.arxiv_2202_02447.eulerLagrange_modifiedFirstLagrangian`,
  `Papers.arxiv_2202_02447.eulerLagrange_modifiedFirstLagrangian_eq_zero_iff_eq`,
  `Papers.arxiv_2202_02447.eulerLagrange_modifiedFirstLagrangian_eq_zero_iff_force`,
  `Papers.arxiv_2202_02447.eulerLagrange_modifiedSecondLagrangian`,
  `Papers.arxiv_2202_02447.eulerLagrange_modifiedSecondLagrangian_eq_zero_iff_eq`,
  `Papers.arxiv_2202_02447.eulerLagrange_modifiedSecondLagrangian_eq_zero_iff_force`,
  `Papers.arxiv_2202_02447.modifiedFirstForce_injective_vel`,
  `Papers.arxiv_2202_02447.modifiedSecondForce_injective_vel`: equations of motion and
  velocity injectivity of $F_1$ and $F_2$.
* `Papers.arxiv_2202_02447.exists_modifiedFirst_solution_witness`,
  `Papers.arxiv_2202_02447.exists_modifiedSecond_solution_witness`,
  `Papers.arxiv_2202_02447.exists_generalizedGaugeEnergy_not_null_witness`: non-vacuous
  stationary-action trajectory witnesses on $[1, 2]$ with nonzero forcing, and non-nullness of
  `generalizedGaugeEnergy`.
* `Papers.arxiv_2202_02447.writtenSecondEL_erratum`,
  `Papers.arxiv_2202_02447.writtenModifiedFirstForce_erratum`,
  `Papers.arxiv_2202_02447.writtenGeneralizedForcing_eq`,
  `Papers.arxiv_2202_02447.writtenGeneralizedForcing_sub_generalizedForcing`,
  `Papers.arxiv_2202_02447.writtenGeneralizedForcing_erratum`: identities and
  counterexamples documenting the statement discrepancies in Sections 4 and 5.

## Source correspondence

Formalizes Sections 4 and 5 of A. L. Segovia, L. C. Vestal, and Z. E. Musielak,
*Nonstandard Null Lagrangians and Gauge Functions and Dissipative Forces in Dynamics*,
Phys. Lett. A **453** (2022), 128457 (`arXiv:2202.02447v2`):
* Eqs. (9)–(11): modified Lagrangians `modifiedFirstLagrangian` and `modifiedSecondLagrangian`,
  and triviality of subtracting $\partial_t \Phi_n$.
* Eqs. (12)–(14): Euler–Lagrange equations and repaired forces `modifiedFirstForce` and
  `modifiedSecondForce`.
* Eq. (15) and Section 5 analysis: explicit formula for `generalizedForcing` and zero-forcing
  conditions.

## Formalization notes

* Eq. (13): prints $2\ddot{x}/(C_3 \dot{x}^2)$ instead of $2\ddot{x}/(C_3 \dot{x}^3)$
  (`writtenSecondELLHS`, `writtenSecondEL_erratum`).
* Section 4 prose for $F_1$ and $F_2$: printed $F_1$ omits the factor $1/2$
  (`writtenModifiedFirstForce`, `writtenModifiedFirstForce_erratum`), and printed $F_2$ inherits
  $\dot{x}^2$ instead of $\dot{x}^3$ from Eq. (13) (`writtenModifiedSecondForce`,
  `writtenSecondEL_erratum`).
* Eq. (15): includes a spurious velocity term proportional to $\dot{x}$ and reverses the sign of
  the $h_4$ bracket (`writtenGeneralizedForcing`, `writtenGeneralizedForcing_eq`,
  `writtenGeneralizedForcing_erratum`).
* Section 5 zero-forcing and constant-coefficient remarks: the exact condition for $F = 0$ across
  positions is vanishing of the Wronskians $h_1 \dot{h}_2 - \dot{h}_1 h_2$ and
  $h_1 \dot{h}_4 - \dot{h}_1 h_4$ (`generalizedForcing_forall_eq_zero_iff`), rather than
  $h_1(t) = 0$; in particular, constant $h_1, h_2, h_4$ yield $F = 0$ (`generalizedForcing_const`)
  rather than $-c_1 c_2 \dot{x}/(c_2 x + c_4)$.
* Implicit domain conditions: $C_1, C_3, f(t), f(t) v - a_0 q + C_2, v, h_2(t), h_2(t) q + h_4(t)$
  must be nonzero where they appear in denominators or logarithms.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2202_02447

/-! ### Modified Lagrangians, forcing, and verbatim printed forms -/

/-- The modified first nonstandard Lagrangian $L_{ns}^{(1)}(t, (q, v)) - \partial_t \Phi_{gn}(t,
q)$. -/
noncomputable def modifiedFirstLagrangian (C₁ C₂ a₀ v₀ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ) :
    ℝ → ℝ × ℝ → ℝ :=
  fun t pv ↦ firstNSL C₁ C₂ a₀ v₀ t pv - gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) t pv.1

/-- Definitional unfolding of `modifiedFirstLagrangian`. -/
theorem modifiedFirstLagrangian_def (C₁ C₂ a₀ v₀ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ) :
    modifiedFirstLagrangian C₁ C₂ a₀ v₀ h₁ h₂ h₄ =
      fun t pv ↦ firstNSL C₁ C₂ a₀ v₀ t pv - gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) t pv.1 :=
  rfl

/-- Evaluation lemma for `modifiedFirstLagrangian`. -/
@[simp, grind =]
theorem modifiedFirstLagrangian_apply (C₁ C₂ a₀ v₀ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ)
    (t : ℝ) (pv : ℝ × ℝ) :
    modifiedFirstLagrangian C₁ C₂ a₀ v₀ h₁ h₂ h₄ t pv =
      firstNSL C₁ C₂ a₀ v₀ t pv - gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) t pv.1 :=
  rfl

/-- The modified second nonstandard Lagrangian $L_{ns}^{(2)}(t, (q, v)) - \partial_t \Phi_{gn}(t,
q)$. -/
noncomputable def modifiedSecondLagrangian (C₃ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ) :
    ℝ → ℝ × ℝ → ℝ :=
  fun t pv ↦ secondNSL C₃ t pv - gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) t pv.1

/-- Definitional unfolding of `modifiedSecondLagrangian`. -/
theorem modifiedSecondLagrangian_def (C₃ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ) :
    modifiedSecondLagrangian C₃ h₁ h₂ h₄ =
      fun t pv ↦ secondNSL C₃ t pv - gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) t pv.1 :=
  rfl

/-- Evaluation lemma for `modifiedSecondLagrangian`. -/
@[simp, grind =]
theorem modifiedSecondLagrangian_apply (C₃ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ) (t : ℝ) (pv : ℝ × ℝ) :
    modifiedSecondLagrangian C₃ h₁ h₂ h₄ t pv =
      secondNSL C₃ t pv - gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) t pv.1 :=
  rfl

/-- The generalized forcing function $F(t, q) = -\partial_q (\partial_t \Phi_{gn})(t, q)$. -/
noncomputable def generalizedForcing (h₁ h₂ h₄ : ℝ → ℝ) (t q : ℝ) : ℝ :=
  -deriv (fun y ↦ gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) t y) q

/-- Definitional unfolding of `generalizedForcing`. -/
theorem generalizedForcing_def (h₁ h₂ h₄ : ℝ → ℝ) :
    generalizedForcing h₁ h₂ h₄ =
      fun t q ↦ -deriv (fun y ↦ gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) t y) q :=
  rfl

/-- Evaluation lemma for `generalizedForcing`. -/
@[simp, grind =]
theorem generalizedForcing_apply (h₁ h₂ h₄ : ℝ → ℝ) (t q : ℝ) :
    generalizedForcing h₁ h₂ h₄ t q =
      -deriv (fun y ↦ gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) t y) q :=
  rfl

/-- The repaired acceleration-form force
$F_1(t, q, v) = \frac{1}{2} F(t, q) C_1 ((a_0 t + v_0) v - a_0 q + C_2)^3$
associated with `modifiedFirstLagrangian`. -/
noncomputable def modifiedFirstForce (C₁ C₂ a₀ v₀ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ) (t q v : ℝ) : ℝ :=
  (1 / 2) * generalizedForcing h₁ h₂ h₄ t q * C₁ * (inertiaFactor a₀ v₀ t * v - a₀ * q + C₂) ^ 3

/-- Definitional unfolding of `modifiedFirstForce`. -/
theorem modifiedFirstForce_def (C₁ C₂ a₀ v₀ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ) :
    modifiedFirstForce C₁ C₂ a₀ v₀ h₁ h₂ h₄ = fun t q v ↦
      (1 / 2) * generalizedForcing h₁ h₂ h₄ t q * C₁ *
        (inertiaFactor a₀ v₀ t * v - a₀ * q + C₂) ^ 3 :=
  rfl

/-- Evaluation lemma for `modifiedFirstForce`. -/
@[simp, grind =]
theorem modifiedFirstForce_apply (C₁ C₂ a₀ v₀ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ) (t q v : ℝ) :
    modifiedFirstForce C₁ C₂ a₀ v₀ h₁ h₂ h₄ t q v =
      (1 / 2) * generalizedForcing h₁ h₂ h₄ t q * C₁ *
        (inertiaFactor a₀ v₀ t * v - a₀ * q + C₂) ^ 3 :=
  rfl

/-- The repaired acceleration-form force
$F_2(t, q, v) = \frac{1}{2} F(t, q) C_3 v^3$
associated with `modifiedSecondLagrangian`. -/
noncomputable def modifiedSecondForce (C₃ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ) (t q v : ℝ) : ℝ :=
  (1 / 2) * generalizedForcing h₁ h₂ h₄ t q * C₃ * v ^ 3

/-- Definitional unfolding of `modifiedSecondForce`. -/
theorem modifiedSecondForce_def (C₃ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ) :
    modifiedSecondForce C₃ h₁ h₂ h₄ =
      fun t q v ↦ (1 / 2) * generalizedForcing h₁ h₂ h₄ t q * C₃ * v ^ 3 :=
  rfl

/-- Evaluation lemma for `modifiedSecondForce`. -/
@[simp, grind =]
theorem modifiedSecondForce_apply (C₃ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ) (t q v : ℝ) :
    modifiedSecondForce C₃ h₁ h₂ h₄ t q v =
      (1 / 2) * generalizedForcing h₁ h₂ h₄ t q * C₃ * v ^ 3 :=
  rfl

/-- The verbatim printed left-hand side $2\ddot{x} / (C_3 \dot{x}^2)$ of the second modified
equation of motion in Section 4. -/
noncomputable def writtenSecondELLHS (C₃ : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * deriv (deriv x) t / (C₃ * deriv x t ^ 2)

/-- Definitional unfolding of `writtenSecondELLHS`. -/
theorem writtenSecondELLHS_def (C₃ : ℝ) :
    writtenSecondELLHS C₃ = fun x t ↦ 2 * deriv (deriv x) t / (C₃ * deriv x t ^ 2) :=
  rfl

/-- Evaluation lemma for `writtenSecondELLHS`. -/
@[simp, grind =]
theorem writtenSecondELLHS_apply (C₃ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    writtenSecondELLHS C₃ x t = 2 * deriv (deriv x) t / (C₃ * deriv x t ^ 2) :=
  rfl

/-- The verbatim printed force $F_1(t, q, v)$ in Section 4 (omitting the factor $1/2$). -/
noncomputable def writtenModifiedFirstForce (C₁ C₂ a₀ v₀ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ)
    (t q v : ℝ) : ℝ :=
  generalizedForcing h₁ h₂ h₄ t q * C₁ * (inertiaFactor a₀ v₀ t * v - a₀ * q + C₂) ^ 3

/-- Definitional unfolding of `writtenModifiedFirstForce`. -/
theorem writtenModifiedFirstForce_def (C₁ C₂ a₀ v₀ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ) :
    writtenModifiedFirstForce C₁ C₂ a₀ v₀ h₁ h₂ h₄ = fun t q v ↦
      generalizedForcing h₁ h₂ h₄ t q * C₁ * (inertiaFactor a₀ v₀ t * v - a₀ * q + C₂) ^ 3 :=
  rfl

/-- Evaluation lemma for `writtenModifiedFirstForce`. -/
@[simp, grind =]
theorem writtenModifiedFirstForce_apply (C₁ C₂ a₀ v₀ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ) (t q v : ℝ) :
    writtenModifiedFirstForce C₁ C₂ a₀ v₀ h₁ h₂ h₄ t q v =
      generalizedForcing h₁ h₂ h₄ t q * C₁ * (inertiaFactor a₀ v₀ t * v - a₀ * q + C₂) ^ 3 :=
  rfl

/-- The verbatim printed force $F_2(t, q, v) = F(t, q) C_3 v^2 / 2$ in Section 4 (with $v^2$
instead of $v^3$). -/
noncomputable def writtenModifiedSecondForce (C₃ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ) (t q v : ℝ) : ℝ :=
  generalizedForcing h₁ h₂ h₄ t q * C₃ * v ^ 2 / 2

/-- Definitional unfolding of `writtenModifiedSecondForce`. -/
theorem writtenModifiedSecondForce_def (C₃ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ) :
    writtenModifiedSecondForce C₃ h₁ h₂ h₄ =
      fun t q v ↦ generalizedForcing h₁ h₂ h₄ t q * C₃ * v ^ 2 / 2 :=
  rfl

/-- Evaluation lemma for `writtenModifiedSecondForce`. -/
@[simp, grind =]
theorem writtenModifiedSecondForce_apply (C₃ : ℝ) (h₁ h₂ h₄ : ℝ → ℝ) (t q v : ℝ) :
    writtenModifiedSecondForce C₃ h₁ h₂ h₄ t q v =
      generalizedForcing h₁ h₂ h₄ t q * C₃ * v ^ 2 / 2 :=
  rfl

/-- The verbatim printed forcing formula in Section 5. -/
noncomputable def writtenGeneralizedForcing (h₁ h₂ h₄ : ℝ → ℝ) (t q v : ℝ) : ℝ :=
  h₁ t * h₂ t / (h₂ t * q + h₄ t) ^ 2 * (v + (deriv h₂ t / h₂ t - deriv h₁ t / h₁ t) * q) -
    h₁ t * h₄ t / (h₂ t * q + h₄ t) ^ 2 * (deriv h₄ t / h₄ t - deriv h₁ t / h₁ t)

/-- Definitional unfolding of `writtenGeneralizedForcing`. -/
theorem writtenGeneralizedForcing_def (h₁ h₂ h₄ : ℝ → ℝ) :
    writtenGeneralizedForcing h₁ h₂ h₄ = fun t q v ↦
      h₁ t * h₂ t / (h₂ t * q + h₄ t) ^ 2 * (v + (deriv h₂ t / h₂ t - deriv h₁ t / h₁ t) * q) -
        h₁ t * h₄ t / (h₂ t * q + h₄ t) ^ 2 * (deriv h₄ t / h₄ t - deriv h₁ t / h₁ t) :=
  rfl

/-- Evaluation lemma for `writtenGeneralizedForcing`. -/
@[simp, grind =]
theorem writtenGeneralizedForcing_apply (h₁ h₂ h₄ : ℝ → ℝ) (t q v : ℝ) :
    writtenGeneralizedForcing h₁ h₂ h₄ t q v =
      h₁ t * h₂ t / (h₂ t * q + h₄ t) ^ 2 * (v + (deriv h₂ t / h₂ t - deriv h₁ t / h₁ t) * q) -
        h₁ t * h₄ t / (h₂ t * q + h₄ t) ^ 2 * (deriv h₄ t / h₄ t - deriv h₁ t / h₁ t) :=
  rfl

/-! ### Autonomous gauge invariance and general forcing subtraction -/

/-- On the domain `a₂ ≠ 0` and `a₂ * pv.1 + a₄ ≠ 0`, subtracting the partial time derivative of
`autonomousGauge` from any Lagrangian `L` returns `L t pv` unchanged. -/
theorem sub_gaugeTimeDeriv_autonomousGauge (L : ℝ → ℝ × ℝ → ℝ) {a₁ a₂ a₄ t : ℝ} {pv : ℝ × ℝ}
    (ha₂ : a₂ ≠ 0) (hdnz : a₂ * pv.1 + a₄ ≠ 0) :
    L t pv - gaugeTimeDeriv (autonomousGauge a₁ a₂ a₄) t pv.1 = L t pv := by
  rw [gaugeTimeDeriv_autonomousGauge ha₂ hdnz, sub_zero]

/-- Along a curve `x` continuous at `t` with `a₂ ≠ 0` and `a₂ * x t + a₄ ≠ 0`, subtracting the
partial time derivative of `autonomousGauge` from `L` leaves the Euler–Lagrange expression of `L`
at `t` unchanged. -/
theorem eulerLagrange_sub_autonomousGauge (L : ℝ → ℝ × ℝ → ℝ) {a₁ a₂ a₄ : ℝ}
    {x : ℝ → ℝ} {t : ℝ} (hx : ContinuousAt x t) (ha₂ : a₂ ≠ 0) (hdnz : a₂ * x t + a₄ ≠ 0) :
    eulerLagrange (fun s pv ↦ L s pv - gaugeTimeDeriv (autonomousGauge a₁ a₂ a₄) s pv.1) x t =
      eulerLagrange L x t := by
  have hnear : ∀ᶠ s in 𝓝 t, a₂ * x s + a₄ ≠ 0 :=
    ((continuousAt_const.mul hx).add continuousAt_const).eventually_ne hdnz
  have hmom : (fun s ↦ momentumDeriv
      (fun r pv ↦ L r pv - gaugeTimeDeriv (autonomousGauge a₁ a₂ a₄) r pv.1) s (x s)
      (deriv x s)) =ᶠ[𝓝 t] fun s ↦ momentumDeriv L s (x s) (deriv x s) := by
    filter_upwards [hnear] with s hs
    simp only [momentumDeriv_apply]
    have hslice : (fun u ↦ L s (x s, u) - gaugeTimeDeriv (autonomousGauge a₁ a₂ a₄) s (x s)) =
        fun u ↦ L s (x s, u) := funext fun u ↦
      sub_gaugeTimeDeriv_autonomousGauge L (pv := (x s, u)) ha₂ hs
    rw [hslice]
  have hpos_near : ∀ᶠ y in 𝓝 (x t), a₂ * y + a₄ ≠ 0 :=
    ((continuousAt_const.mul continuousAt_id).add continuousAt_const).eventually_ne hdnz
  have hpos : (fun y ↦ L t (y, deriv x t) -
      gaugeTimeDeriv (autonomousGauge a₁ a₂ a₄) t y) =ᶠ[𝓝 (x t)]
      fun y ↦ L t (y, deriv x t) := by
    filter_upwards [hpos_near] with y hy
    exact sub_gaugeTimeDeriv_autonomousGauge L (pv := (y, deriv x t)) ha₂ hy
  rw [eulerLagrange_apply, hmom.deriv_eq, posDeriv_apply, hpos.deriv_eq,
    ← posDeriv_apply, ← eulerLagrange_apply]

private lemma hasDerivAt_gaugeTimeDeriv_generalizedGauge {h₁ h₂ h₄ : ℝ → ℝ} {t q : ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    HasDerivAt (fun y ↦ gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) t y)
      (-(((h₁ t * deriv h₂ t - deriv h₁ t * h₂ t) * q +
        (h₁ t * deriv h₄ t - deriv h₁ t * h₄ t)) / (h₂ t * q + h₄ t) ^ 2)) q := by
  let g : ℝ → ℝ := fun y ↦
    (deriv h₁ t / h₂ t - h₁ t * deriv h₂ t / h₂ t ^ 2) * Real.log (h₂ t * y + h₄ t) +
      h₁ t * (deriv h₂ t * y + deriv h₄ t) / (h₂ t * (h₂ t * y + h₄ t))
  have hnear : ∀ᶠ y in 𝓝 q, h₂ t * y + h₄ t ≠ 0 :=
    ((continuousAt_const.mul continuousAt_id).add continuousAt_const).eventually_ne hdnz
  have heq : (fun y ↦ gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) t y) =ᶠ[𝓝 q] g := by
    filter_upwards [hnear] with y hy
    rw [gaugeTimeDeriv_generalizedGauge hh₁ hh₂ hh₄ h₂nz hy, generalizedGaugeEnergy_apply,
      Real.log_abs]
    dsimp [g]
    ring
  have hlin : HasDerivAt (fun y ↦ h₂ t * y + h₄ t) (h₂ t) q := by
    simpa only [mul_one] using ((hasDerivAt_id' q).const_mul (h₂ t)).add_const (h₄ t)
  have hlog : HasDerivAt (fun y ↦
      (deriv h₁ t / h₂ t - h₁ t * deriv h₂ t / h₂ t ^ 2) * Real.log (h₂ t * y + h₄ t))
      ((deriv h₁ t / h₂ t - h₁ t * deriv h₂ t / h₂ t ^ 2) * (h₂ t / (h₂ t * q + h₄ t))) q :=
    (hlin.log hdnz).const_mul _
  have hnum : HasDerivAt (fun y ↦ h₁ t * (deriv h₂ t * y + deriv h₄ t)) (h₁ t * deriv h₂ t) q := by
    have haff : HasDerivAt (fun y ↦ deriv h₂ t * y + deriv h₄ t) (deriv h₂ t) q := by
      simpa only [mul_one] using ((hasDerivAt_id' q).const_mul (deriv h₂ t)).add_const (deriv h₄ t)
    exact (haff.const_mul (h₁ t)).congr_deriv rfl
  have hden : HasDerivAt (fun y ↦ h₂ t * (h₂ t * y + h₄ t)) (h₂ t * h₂ t) q :=
    hlin.const_mul (h₂ t)
  have hquot := hnum.fun_div hden (mul_ne_zero h₂nz hdnz)
  have hg : HasDerivAt g
      (-(((h₁ t * deriv h₂ t - deriv h₁ t * h₂ t) * q +
        (h₁ t * deriv h₄ t - deriv h₁ t * h₄ t)) / (h₂ t * q + h₄ t) ^ 2)) q := by
    refine (hlog.fun_add hquot).congr_deriv ?_
    field_simp
    ring
  exact hg.congr_of_eventuallyEq heq

/-- Subtracting `gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄)` from any Lagrangian `L` subtracts
`generalizedForcing h₁ h₂ h₄ t (x t)` from `eulerLagrange L x t`. -/
theorem eulerLagrange_sub_generalizedGaugeTimeDeriv {L : ℝ → ℝ × ℝ → ℝ}
    {h₁ h₂ h₄ x : ℝ → ℝ} {t : ℝ}
    (hL : DifferentiableAt ℝ (fun y ↦ L t (y, deriv x t)) (x t))
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * x t + h₄ t ≠ 0) :
    eulerLagrange (fun s pv ↦ L s pv - gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) s pv.1) x t =
      eulerLagrange L x t - generalizedForcing h₁ h₂ h₄ t (x t) := by
  have hV := (hasDerivAt_gaugeTimeDeriv_generalizedGauge hh₁ hh₂ hh₄ h₂nz hdnz).differentiableAt
  rw [eulerLagrange_sub_posTimePotential hL hV, generalizedForcing_apply]
  ring

/-! ### Forcing identities and zero-forcing characterizations -/

/-- The generalized forcing equals the position derivative of `generalizedGaugeEnergy` for any
velocity parameter `v`. -/
theorem generalizedForcing_eq_posDeriv_energy {h₁ h₂ h₄ : ℝ → ℝ} {t q : ℝ} (v : ℝ)
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    generalizedForcing h₁ h₂ h₄ t q =
      deriv (fun y ↦ generalizedGaugeEnergy h₁ h₂ h₄ t y v) q := by
  have hnear : ∀ᶠ y in 𝓝 q, h₂ t * y + h₄ t ≠ 0 :=
    ((continuousAt_const.mul continuousAt_id).add continuousAt_const).eventually_ne hdnz
  have heq : (fun y ↦ generalizedGaugeEnergy h₁ h₂ h₄ t y v) =ᶠ[𝓝 q]
      fun y ↦ -gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) t y := by
    filter_upwards [hnear] with y hy
    rw [gaugeTimeDeriv_generalizedGauge hh₁ hh₂ hh₄ h₂nz hy, generalizedGaugeEnergy_apply,
      generalizedGaugeEnergy_apply, neg_neg]
  rw [heq.deriv_eq, deriv.fun_neg, generalizedForcing_apply]

/-- Along a curve `x` where `h₁, h₂, h₄` are differentiable at `t`, `h₂ t ≠ 0`, and
`h₂ t * x t + h₄ t ≠ 0`, the Euler–Lagrange expression of `generalizedGaugeEnergy h₁ h₂ h₄`
equals `-generalizedForcing h₁ h₂ h₄ t (x t)`. In particular, whenever `generalizedForcing` is
nonzero, `generalizedGaugeEnergy` is not a null Lagrangian. -/
theorem eulerLagrange_generalizedGaugeEnergy {h₁ h₂ h₄ x : ℝ → ℝ} {t : ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * x t + h₄ t ≠ 0) :
    eulerLagrange (fun s pv ↦ generalizedGaugeEnergy h₁ h₂ h₄ s pv.1 pv.2) x t =
      -generalizedForcing h₁ h₂ h₄ t (x t) := by
  have hmom : (fun s ↦ momentumDeriv
      (fun r pv ↦ generalizedGaugeEnergy h₁ h₂ h₄ r pv.1 pv.2) s (x s) (deriv x s)) =
      fun _ ↦ 0 := by
    funext s
    rw [momentumDeriv_apply]
    simp [generalizedGaugeEnergy_apply]
  rw [eulerLagrange_apply, hmom, deriv_const, posDeriv_apply,
    ← generalizedForcing_eq_posDeriv_energy (deriv x t) hh₁ hh₂ hh₄ h₂nz hdnz, zero_sub]

/-- For `C²` coefficient functions `h₁, h₂, h₄`, the generalized forcing equals the negated time
derivative of the position derivative of `generalizedGauge`. -/
theorem generalizedForcing_eq_neg_timeDeriv_posDeriv {h₁ h₂ h₄ : ℝ → ℝ} {t q : ℝ}
    (hh₁ : ContDiffAt ℝ 2 h₁ t) (hh₂ : ContDiffAt ℝ 2 h₂ t) (hh₄ : ContDiffAt ℝ 2 h₄ t)
    (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    generalizedForcing h₁ h₂ h₄ t q =
      -deriv (fun s ↦ gaugePosDeriv (generalizedGauge h₁ h₂ h₄) s q) t := by
  have hΦ : ContDiffAt ℝ (minSmoothness ℝ 2)
      (Function.uncurry (generalizedGauge h₁ h₂ h₄)) (t, q) := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      contDiffAt_generalizedGauge hh₁ hh₂ hh₄ h₂nz hdnz
  have hcomm := deriv_deriv_comm hΦ
  have hlhs : (fun s ↦ deriv (fun r ↦ Function.uncurry (generalizedGauge h₁ h₂ h₄) (s, r)) q) =
      fun s ↦ gaugePosDeriv (generalizedGauge h₁ h₂ h₄) s q :=
    funext fun s ↦ (gaugePosDeriv_apply _ s q).symm
  have hrhs : (fun r ↦ deriv (fun s ↦ Function.uncurry (generalizedGauge h₁ h₂ h₄) (s, r)) t) =
      fun r ↦ gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) t r :=
    funext fun r ↦ (gaugeTimeDeriv_apply _ t r).symm
  rw [hlhs, hrhs] at hcomm
  rw [generalizedForcing_apply, hcomm]

/-- Explicit rational formula for `generalizedForcing` in terms of `h₁, h₂, h₄` and their first
derivatives at `t`. -/
theorem generalizedForcing_eq {h₁ h₂ h₄ : ℝ → ℝ} {t q : ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    generalizedForcing h₁ h₂ h₄ t q =
      ((h₁ t * deriv h₂ t - deriv h₁ t * h₂ t) * q +
        (h₁ t * deriv h₄ t - deriv h₁ t * h₄ t)) / (h₂ t * q + h₄ t) ^ 2 := by
  rw [generalizedForcing_apply,
    (hasDerivAt_gaugeTimeDeriv_generalizedGauge hh₁ hh₂ hh₄ h₂nz hdnz).deriv, neg_neg]

/-- Under the differentiability and nonvanishing hypotheses of `generalizedForcing_eq`,
`generalizedForcing h₁ h₂ h₄ t q = 0` holds if and only if its numerator vanishes. -/
theorem generalizedForcing_eq_zero_iff {h₁ h₂ h₄ : ℝ → ℝ} {t q : ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    generalizedForcing h₁ h₂ h₄ t q = 0 ↔
      (h₁ t * deriv h₂ t - deriv h₁ t * h₂ t) * q +
        (h₁ t * deriv h₄ t - deriv h₁ t * h₄ t) = 0 := by
  rw [generalizedForcing_eq hh₁ hh₂ hh₄ h₂nz hdnz, div_eq_zero_iff]
  simp only [pow_ne_zero 2 hdnz, or_false]

/-- The generalized forcing vanishes at two distinct positions `q₁ ≠ q₂` at time `t` if and only
if both Wronskians `h₁ t * deriv h₂ t - deriv h₁ t * h₂ t` and
`h₁ t * deriv h₄ t - deriv h₁ t * h₄ t` vanish at `t`. -/
theorem generalizedForcing_forall_eq_zero_iff {h₁ h₂ h₄ : ℝ → ℝ} {t q₁ q₂ : ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0)
    (hq₁ : h₂ t * q₁ + h₄ t ≠ 0) (hq₂ : h₂ t * q₂ + h₄ t ≠ 0) (hne : q₁ ≠ q₂) :
    (generalizedForcing h₁ h₂ h₄ t q₁ = 0 ∧ generalizedForcing h₁ h₂ h₄ t q₂ = 0) ↔
      (h₁ t * deriv h₂ t = deriv h₁ t * h₂ t ∧ h₁ t * deriv h₄ t = deriv h₁ t * h₄ t) := by
  rw [generalizedForcing_eq_zero_iff hh₁ hh₂ hh₄ h₂nz hq₁,
    generalizedForcing_eq_zero_iff hh₁ hh₂ hh₄ h₂nz hq₂]
  constructor
  · rintro ⟨hA, hB⟩
    have hdiff : (h₁ t * deriv h₂ t - deriv h₁ t * h₂ t) * (q₁ - q₂) = 0 := by linarith
    have hW₁ : h₁ t * deriv h₂ t - deriv h₁ t * h₂ t = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hne)
    have hW₂ : h₁ t * deriv h₄ t - deriv h₁ t * h₄ t = 0 := by
      rw [hW₁, zero_mul, zero_add] at hA
      exact hA
    exact ⟨sub_eq_zero.mp hW₁, sub_eq_zero.mp hW₂⟩
  · rintro ⟨hW₁, hW₂⟩
    simp only [hW₁, hW₂, sub_self, zero_mul, zero_add, and_self]

/-- For constant coefficient functions `h₁, h₂, h₄` with `c₂ ≠ 0` and `c₂ * q + c₄ ≠ 0`, the
generalized forcing vanishes identically. -/
theorem generalizedForcing_const (c₁ c₂ c₄ t q : ℝ) (hc₂ : c₂ ≠ 0) (hdnz : c₂ * q + c₄ ≠ 0) :
    generalizedForcing (fun _ ↦ c₁) (fun _ ↦ c₂) (fun _ ↦ c₄) t q = 0 := by
  rw [generalizedForcing_eq (differentiableAt_const c₁) (differentiableAt_const c₂)
    (differentiableAt_const c₄) hc₂ hdnz]
  simp only [deriv_const, mul_zero, zero_mul, sub_zero, add_zero, zero_div]

/-! ### Modified equations of motion and velocity injectivity -/

private lemma differentiableAt_firstNSL_pos {C₁ C₂ a₀ v₀ t q v : ℝ}
    (hC₁ : C₁ ≠ 0) (hf : inertiaFactor a₀ v₀ t ≠ 0)
    (hlin : inertiaFactor a₀ v₀ t * v - a₀ * q + C₂ ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ firstNSL C₁ C₂ a₀ v₀ t (y, v)) q := by
  have hfun : (fun y ↦ firstNSL C₁ C₂ a₀ v₀ t (y, v)) =
      fun y ↦ 1 / (C₁ * inertiaFactor a₀ v₀ t ^ 2 * (inertiaFactor a₀ v₀ t * v - a₀ * y + C₂)) := by
    funext y
    rw [firstNSL_apply, firstNSLDenom_apply]
  rw [hfun]
  have hden : C₁ * inertiaFactor a₀ v₀ t ^ 2 * (inertiaFactor a₀ v₀ t * v - a₀ * q + C₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hC₁ (pow_ne_zero 2 hf)) hlin
  exact (differentiableAt_const 1).div (by fun_prop) hden

/-- Explicit Euler–Lagrange formula for `modifiedFirstLagrangian`. -/
theorem eulerLagrange_modifiedFirstLagrangian {C₁ C₂ a₀ v₀ : ℝ} {h₁ h₂ h₄ x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hdx : DifferentiableAt ℝ (deriv x) t)
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t)
    (hC₁ : C₁ ≠ 0) (hf : inertiaFactor a₀ v₀ t ≠ 0)
    (hlin : inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂ ≠ 0)
    (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * x t + h₄ t ≠ 0) :
    eulerLagrange (modifiedFirstLagrangian C₁ C₂ a₀ v₀ h₁ h₂ h₄) x t =
      2 * deriv (deriv x) t /
        (C₁ * (inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂) ^ 3) -
        generalizedForcing h₁ h₂ h₄ t (x t) := by
  rw [modifiedFirstLagrangian_def,
    eulerLagrange_sub_generalizedGaugeTimeDeriv
      (differentiableAt_firstNSL_pos hC₁ hf hlin) hh₁ hh₂ hh₄ h₂nz hdnz,
    eulerLagrange_firstNSL hx hdx hC₁ hf hlin]

/-- Equivalence between `eulerLagrange (modifiedFirstLagrangian ...) x t = 0` and the first
modified equation of motion in forcing form. -/
theorem eulerLagrange_modifiedFirstLagrangian_eq_zero_iff_eq {C₁ C₂ a₀ v₀ : ℝ}
    {h₁ h₂ h₄ x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hdx : DifferentiableAt ℝ (deriv x) t)
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t)
    (hC₁ : C₁ ≠ 0) (hf : inertiaFactor a₀ v₀ t ≠ 0)
    (hlin : inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂ ≠ 0)
    (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * x t + h₄ t ≠ 0) :
    eulerLagrange (modifiedFirstLagrangian C₁ C₂ a₀ v₀ h₁ h₂ h₄) x t = 0 ↔
      2 * deriv (deriv x) t /
        (C₁ * (inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂) ^ 3) =
        generalizedForcing h₁ h₂ h₄ t (x t) := by
  rw [eulerLagrange_modifiedFirstLagrangian hx hdx hh₁ hh₂ hh₄ hC₁ hf hlin h₂nz hdnz, sub_eq_zero]

/-- Equivalence between `eulerLagrange (modifiedFirstLagrangian ...) x t = 0` and the
acceleration-form equation `deriv (deriv x) t = modifiedFirstForce ...`. -/
theorem eulerLagrange_modifiedFirstLagrangian_eq_zero_iff_force {C₁ C₂ a₀ v₀ : ℝ}
    {h₁ h₂ h₄ x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hdx : DifferentiableAt ℝ (deriv x) t)
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t)
    (hC₁ : C₁ ≠ 0) (hf : inertiaFactor a₀ v₀ t ≠ 0)
    (hlin : inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂ ≠ 0)
    (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * x t + h₄ t ≠ 0) :
    eulerLagrange (modifiedFirstLagrangian C₁ C₂ a₀ v₀ h₁ h₂ h₄) x t = 0 ↔
      deriv (deriv x) t =
        modifiedFirstForce C₁ C₂ a₀ v₀ h₁ h₂ h₄ t (x t) (deriv x t) := by
  rw [eulerLagrange_modifiedFirstLagrangian_eq_zero_iff_eq hx hdx hh₁ hh₂ hh₄ hC₁ hf hlin h₂nz hdnz,
    modifiedFirstForce_apply]
  have hden : C₁ * (inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂) ^ 3 ≠ 0 :=
    mul_ne_zero hC₁ (pow_ne_zero 3 hlin)
  constructor
  · intro h
    rw [← h]
    field_simp [hden]
  · intro h
    rw [h]
    field_simp [hden]

/-- Explicit Euler–Lagrange formula for `modifiedSecondLagrangian`. -/
theorem eulerLagrange_modifiedSecondLagrangian {C₃ : ℝ} {h₁ h₂ h₄ x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hdx : DifferentiableAt ℝ (deriv x) t)
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t)
    (hC₃ : C₃ ≠ 0) (hv : deriv x t ≠ 0)
    (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * x t + h₄ t ≠ 0) :
    eulerLagrange (modifiedSecondLagrangian C₃ h₁ h₂ h₄) x t =
      2 * deriv (deriv x) t / (C₃ * deriv x t ^ 3) - generalizedForcing h₁ h₂ h₄ t (x t) := by
  have hL : DifferentiableAt ℝ (fun y ↦ secondNSL C₃ t (y, deriv x t)) (x t) := by
    have hconst : (fun y ↦ secondNSL C₃ t (y, deriv x t)) = fun _ ↦ 1 / (C₃ * deriv x t) := by
      funext y
      rw [secondNSL_apply]
    rw [hconst]
    exact differentiableAt_const _
  rw [modifiedSecondLagrangian_def,
    eulerLagrange_sub_generalizedGaugeTimeDeriv hL hh₁ hh₂ hh₄ h₂nz hdnz,
    eulerLagrange_secondNSL hx hdx hC₃ hv]

/-- Equivalence between `eulerLagrange (modifiedSecondLagrangian ...) x t = 0` and the second
modified equation of motion in forcing form. -/
theorem eulerLagrange_modifiedSecondLagrangian_eq_zero_iff_eq {C₃ : ℝ} {h₁ h₂ h₄ x : ℝ → ℝ}
    {t : ℝ} (hx : DifferentiableAt ℝ x t) (hdx : DifferentiableAt ℝ (deriv x) t)
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t)
    (hC₃ : C₃ ≠ 0) (hv : deriv x t ≠ 0)
    (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * x t + h₄ t ≠ 0) :
    eulerLagrange (modifiedSecondLagrangian C₃ h₁ h₂ h₄) x t = 0 ↔
      2 * deriv (deriv x) t / (C₃ * deriv x t ^ 3) = generalizedForcing h₁ h₂ h₄ t (x t) := by
  rw [eulerLagrange_modifiedSecondLagrangian hx hdx hh₁ hh₂ hh₄ hC₃ hv h₂nz hdnz, sub_eq_zero]

/-- Equivalence between `eulerLagrange (modifiedSecondLagrangian ...) x t = 0` and the
acceleration-form equation `deriv (deriv x) t = modifiedSecondForce ...`. -/
theorem eulerLagrange_modifiedSecondLagrangian_eq_zero_iff_force {C₃ : ℝ} {h₁ h₂ h₄ x : ℝ → ℝ}
    {t : ℝ} (hx : DifferentiableAt ℝ x t) (hdx : DifferentiableAt ℝ (deriv x) t)
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t)
    (hC₃ : C₃ ≠ 0) (hv : deriv x t ≠ 0)
    (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * x t + h₄ t ≠ 0) :
    eulerLagrange (modifiedSecondLagrangian C₃ h₁ h₂ h₄) x t = 0 ↔
      deriv (deriv x) t = modifiedSecondForce C₃ h₁ h₂ h₄ t (x t) (deriv x t) := by
  rw [eulerLagrange_modifiedSecondLagrangian_eq_zero_iff_eq hx hdx hh₁ hh₂ hh₄ hC₃ hv h₂nz hdnz,
    modifiedSecondForce_apply]
  have hden : C₃ * deriv x t ^ 3 ≠ 0 := mul_ne_zero hC₃ (pow_ne_zero 3 hv)
  constructor
  · intro h
    rw [← h]
    field_simp [hden]
  · intro h
    rw [h]
    field_simp [hden]

/-- Where `h₁, h₂, h₄` are differentiable at `t`, `h₂ t ≠ 0`, `h₂ t * q + h₄ t ≠ 0`,
`generalizedForcing h₁ h₂ h₄ t q ≠ 0`, `C₁ ≠ 0`, and `inertiaFactor a₀ v₀ t ≠ 0`, the repaired
force `modifiedFirstForce` is injective in velocity `v`. -/
theorem modifiedFirstForce_injective_vel {C₁ C₂ a₀ v₀ : ℝ} {h₁ h₂ h₄ : ℝ → ℝ} {t q : ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0)
    (hF : generalizedForcing h₁ h₂ h₄ t q ≠ 0) (hC₁ : C₁ ≠ 0)
    (hf : inertiaFactor a₀ v₀ t ≠ 0) :
    Function.Injective (fun v ↦ modifiedFirstForce C₁ C₂ a₀ v₀ h₁ h₂ h₄ t q v) := by
  intro v₁ v₂ h
  simp only [modifiedFirstForce_apply] at h
  rw [generalizedForcing_eq hh₁ hh₂ hh₄ h₂nz hdnz] at h hF
  have hcoeff : (1 / 2 : ℝ) *
      (((h₁ t * deriv h₂ t - deriv h₁ t * h₂ t) * q +
        (h₁ t * deriv h₄ t - deriv h₁ t * h₄ t)) / (h₂ t * q + h₄ t) ^ 2) * C₁ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hF) hC₁
  have hpow : (inertiaFactor a₀ v₀ t * v₁ - a₀ * q + C₂) ^ 3 =
      (inertiaFactor a₀ v₀ t * v₂ - a₀ * q + C₂) ^ 3 :=
    mul_left_cancel₀ hcoeff (by simpa only [mul_assoc] using h)
  have hlin := (by decide : Odd 3).strictMono_pow.injective hpow
  exact mul_left_cancel₀ hf (by linarith)

/-- Where `h₁, h₂, h₄` are differentiable at `t`, `h₂ t ≠ 0`, `h₂ t * q + h₄ t ≠ 0`,
`generalizedForcing h₁ h₂ h₄ t q ≠ 0`, and `C₃ ≠ 0`, the repaired force `modifiedSecondForce` is
injective in velocity `v`. -/
theorem modifiedSecondForce_injective_vel {C₃ : ℝ} {h₁ h₂ h₄ : ℝ → ℝ} {t q : ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0)
    (hF : generalizedForcing h₁ h₂ h₄ t q ≠ 0) (hC₃ : C₃ ≠ 0) :
    Function.Injective (fun v ↦ modifiedSecondForce C₃ h₁ h₂ h₄ t q v) := by
  intro v₁ v₂ h
  simp only [modifiedSecondForce_apply] at h
  rw [generalizedForcing_eq hh₁ hh₂ hh₄ h₂nz hdnz] at h hF
  have hcoeff : (1 / 2 : ℝ) *
      (((h₁ t * deriv h₂ t - deriv h₁ t * h₂ t) * q +
        (h₁ t * deriv h₄ t - deriv h₁ t * h₄ t)) / (h₂ t * q + h₄ t) ^ 2) * C₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hF) hC₃
  exact (by decide : Odd 3).strictMono_pow.injective
    (mul_left_cancel₀ hcoeff (by simpa only [mul_assoc] using h))

/-! ### Regularity helpers and non-vacuous stationary-action trajectory witnesses -/

private lemma contDiffAt_gaugeTimeDeriv_generalizedGauge {h₁ h₂ h₄ : ℝ → ℝ} {t q v : ℝ}
    (hh₁ : ContDiffAt ℝ 3 h₁ t) (hh₂ : ContDiffAt ℝ 3 h₂ t) (hh₄ : ContDiffAt ℝ 3 h₄ t)
    (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    ContDiffAt ℝ 2
      (fun z : ℝ × ℝ × ℝ ↦ gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) z.1 z.2.1) (t, (q, v)) := by
  have hΦ : ContDiffAt ℝ 3 (Function.uncurry (generalizedGauge h₁ h₂ h₄)) (t, q) :=
    contDiffAt_generalizedGauge hh₁ hh₂ hh₄ h₂nz hdnz
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, q),
      DifferentiableAt ℝ (Function.uncurry (generalizedGauge h₁ h₂ h₄)) p :=
    ((hΦ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).eventually (by simp)).mono fun _ hp ↦
      hp.differentiableAt one_ne_zero
  have heq : (fun p : ℝ × ℝ ↦ gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) p.1 p.2) =ᶠ[𝓝 (t, q)]
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry (generalizedGauge h₁ h₂ h₄)) p (1, 0) := by
    filter_upwards [hnear] with p hp
    rw [gaugeTimeDeriv_apply, (TauCeti.hasDerivAt_parameterCurve_uncurry hp).deriv]
  have hderiv_cd : ContDiffAt ℝ 2
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry (generalizedGauge h₁ h₂ h₄)) p (1, 0)) (t, q) :=
    (hΦ.fderiv_right (m := 2) le_rfl).clm_apply contDiffAt_const
  exact (hderiv_cd.congr_of_eventuallyEq heq).comp (t, (q, v))
    (contDiffAt_fst.prodMk contDiffAt_snd.fst)

private lemma contDiffAt_modifiedFirstLagrangian {C₁ C₂ a₀ v₀ : ℝ} {h₁ h₂ h₄ : ℝ → ℝ}
    {t q v : ℝ} (hh₁ : ContDiffAt ℝ 3 h₁ t) (hh₂ : ContDiffAt ℝ 3 h₂ t)
    (hh₄ : ContDiffAt ℝ 3 h₄ t) (hC₁ : C₁ ≠ 0) (hf : inertiaFactor a₀ v₀ t ≠ 0)
    (hlin : inertiaFactor a₀ v₀ t * v - a₀ * q + C₂ ≠ 0)
    (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry (modifiedFirstLagrangian C₁ C₂ a₀ v₀ h₁ h₂ h₄))
      (t, (q, v)) := by
  have huncurry : Function.uncurry (modifiedFirstLagrangian C₁ C₂ a₀ v₀ h₁ h₂ h₄) =
      fun z : ℝ × ℝ × ℝ ↦
        1 / (C₁ * (a₀ * z.1 + v₀) ^ 2 * ((a₀ * z.1 + v₀) * z.2.2 - a₀ * z.2.1 + C₂)) -
          gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) z.1 z.2.1 := by
    funext z
    rw [Function.uncurry_apply_pair, modifiedFirstLagrangian_apply, firstNSL_apply,
      firstNSLDenom_apply, inertiaFactor_apply]
  have hden : C₁ * (a₀ * t + v₀) ^ 2 * ((a₀ * t + v₀) * v - a₀ * q + C₂) ≠ 0 := by
    rw [← inertiaFactor_apply a₀ v₀ t]
    exact mul_ne_zero (mul_ne_zero hC₁ (pow_ne_zero 2 hf)) hlin
  have hfirst : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦
      1 / (C₁ * (a₀ * z.1 + v₀) ^ 2 * ((a₀ * z.1 + v₀) * z.2.2 - a₀ * z.2.1 + C₂)))
      (t, (q, v)) :=
    contDiffAt_const.div (by fun_prop) hden
  rw [huncurry]
  exact hfirst.sub (contDiffAt_gaugeTimeDeriv_generalizedGauge hh₁ hh₂ hh₄ h₂nz hdnz)

private lemma contDiffAt_modifiedSecondLagrangian {C₃ : ℝ} {h₁ h₂ h₄ : ℝ → ℝ} {t q v : ℝ}
    (hh₁ : ContDiffAt ℝ 3 h₁ t) (hh₂ : ContDiffAt ℝ 3 h₂ t) (hh₄ : ContDiffAt ℝ 3 h₄ t)
    (hC₃ : C₃ ≠ 0) (hv : v ≠ 0) (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry (modifiedSecondLagrangian C₃ h₁ h₂ h₄)) (t, (q, v)) := by
  have huncurry : Function.uncurry (modifiedSecondLagrangian C₃ h₁ h₂ h₄) =
      fun z : ℝ × ℝ × ℝ ↦
        1 / (C₃ * z.2.2) - gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) z.1 z.2.1 := by
    funext z
    rw [Function.uncurry_apply_pair, modifiedSecondLagrangian_apply, secondNSL_apply]
  have hsecond : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ 1 / (C₃ * z.2.2)) (t, (q, v)) :=
    contDiffAt_const.div (by fun_prop) (mul_ne_zero hC₃ hv)
  rw [huncurry]
  exact hsecond.sub (contDiffAt_gaugeTimeDeriv_generalizedGauge hh₁ hh₂ hh₄ h₂nz hdnz)

private lemma modifiedFirst_witness_properties :
    let C₁ : ℝ := 2
    let C₂ : ℝ := 1
    let a₀ : ℝ := 1
    let v₀ : ℝ := 0
    let h₁ : ℝ → ℝ := fun t ↦ 2 / (3 * t ^ 3) + 2 / (5 * t ^ 5)
    let h₂ : ℝ → ℝ := fun _ ↦ 1
    let h₄ : ℝ → ℝ := fun _ ↦ 0
    let x : ℝ → ℝ := fun t ↦ t ^ 2 + 1
    C₁ ≠ 0 ∧ C₂ ≠ 0 ∧ a₀ ≠ 0 ∧
    (∀ t ∈ uIcc (1 : ℝ) 2, ContDiffAt ℝ ∞ h₁ t ∧ ContDiffAt ℝ ∞ h₂ t ∧
      ContDiffAt ℝ ∞ h₄ t ∧ ContDiffAt ℝ ∞ x t) ∧
    (∀ t ∈ uIcc (1 : ℝ) 2,
      inertiaFactor a₀ v₀ t ≠ 0 ∧
      inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂ ≠ 0 ∧
      firstNSLDenom C₁ C₂ a₀ v₀ t (x t) (deriv x t) ≠ 0 ∧
      h₂ t ≠ 0 ∧ h₂ t * x t + h₄ t ≠ 0 ∧
      generalizedForcing h₁ h₂ h₄ t (x t) ≠ 0) ∧
    (∀ t ∈ uIcc (1 : ℝ) 2,
      eulerLagrange (modifiedFirstLagrangian C₁ C₂ a₀ v₀ h₁ h₂ h₄) x t = 0) ∧
    TauCeti.IsActionStationary ∞ (modifiedFirstLagrangian C₁ C₂ a₀ v₀ h₁ h₂ h₄) x 1 2 ∧
    (∀ t ∈ uIcc (1 : ℝ) 2,
      deriv x t = 2 * t ∧ deriv (deriv x) t = 2 ∧
      generalizedForcing h₁ h₂ h₄ t (x t) = 2 / t ^ 6) := by
  intro C₁ C₂ a₀ v₀ h₁ h₂ h₄ x
  have hx_cd : ContDiff ℝ ∞ x := by dsimp [x]; fun_prop
  have hh₂_cd : ContDiff ℝ ∞ h₂ := by dsimp [h₂]; fun_prop
  have hh₄_cd : ContDiff ℝ ∞ h₄ := by dsimp [h₄]; fun_prop
  have hx_deriv : ∀ t, deriv x t = 2 * t := fun t ↦ by
    simpa only [x, pow_one] using ((hasDerivAt_pow 2 t).add_const 1).congr_deriv (by ring) |>.deriv
  have hx_dderiv : ∀ t, deriv (deriv x) t = 2 := fun t ↦ by
    rw [show deriv x = fun s ↦ 2 * s from funext hx_deriv]
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul 2).deriv
  have ht_pos : ∀ t ∈ uIcc (1 : ℝ) 2, 1 ≤ t ∧ t ≤ 2 := fun t ht ↦ by
    rwa [uIcc_of_le (by norm_num)] at ht
  have hh₁_cd : ∀ t ∈ uIcc (1 : ℝ) 2, ContDiffAt ℝ ∞ h₁ t := fun t ht ↦ by
    have hne : t ≠ 0 := by linarith [(ht_pos t ht).1]
    dsimp [h₁]
    refine ContDiffAt.add ?_ ?_
    · exact contDiffAt_const.div (by fun_prop) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hne))
    · exact contDiffAt_const.div (by fun_prop) (mul_ne_zero (by norm_num) (pow_ne_zero 5 hne))
  have hh₁_deriv : ∀ t ∈ uIcc (1 : ℝ) 2,
      HasDerivAt h₁ (-2 / t ^ 4 - 2 / t ^ 6) t := fun t ht ↦ by
    have hne : t ≠ 0 := by linarith [(ht_pos t ht).1]
    have hpow_div : ∀ (k : ℕ) (hk : k ≠ 0),
        HasDerivAt (fun s : ℝ ↦ 2 / ((k : ℝ) * s ^ k)) (-2 / t ^ (k + 1)) t := by
      intro k hk
      refine ((hasDerivAt_const t (2 : ℝ)).fun_div ((hasDerivAt_pow k t).const_mul (k : ℝ))
        (mul_ne_zero (Nat.cast_ne_zero.mpr hk) (pow_ne_zero k hne))).congr_deriv ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [Nat.succ_eq_add_one, add_tsub_cancel_right]
      field_simp [hne]; ring
    exact ((hpow_div 3 (by norm_num)).add (hpow_div 5 (by norm_num))).congr_deriv (by ring)
  have hF_eq : ∀ t ∈ uIcc (1 : ℝ) 2,
      generalizedForcing h₁ h₂ h₄ t (x t) = 2 / t ^ 6 := fun t ht ↦ by
    have hne : t ≠ 0 := by linarith [(ht_pos t ht).1]
    have hqnz : h₂ t * x t + h₄ t ≠ 0 := by dsimp [h₂, h₄, x]; nlinarith
    rw [generalizedForcing_eq (hh₁_deriv t ht).differentiableAt (differentiableAt_const 1)
      (differentiableAt_const 0) one_ne_zero hqnz, (hh₁_deriv t ht).deriv]
    dsimp [h₂, h₄, x]
    rw [deriv_const, deriv_const]
    have hpos : t ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hne, hpos]
    ring
  have hdom : ∀ t ∈ uIcc (1 : ℝ) 2,
      inertiaFactor a₀ v₀ t ≠ 0 ∧
      inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂ ≠ 0 ∧
      firstNSLDenom C₁ C₂ a₀ v₀ t (x t) (deriv x t) ≠ 0 ∧
      h₂ t ≠ 0 ∧ h₂ t * x t + h₄ t ≠ 0 ∧
      generalizedForcing h₁ h₂ h₄ t (x t) ≠ 0 := fun t ht ↦ by
    have hne : t ≠ 0 := by linarith [(ht_pos t ht).1]
    have hf : inertiaFactor a₀ v₀ t ≠ 0 := by
      rw [inertiaFactor_apply]; dsimp [a₀, v₀]; linarith [(ht_pos t ht).1]
    have hlin : inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂ ≠ 0 := by
      rw [inertiaFactor_apply, hx_deriv]; dsimp [a₀, v₀, C₂, x]; nlinarith [(ht_pos t ht).1]
    have hden : firstNSLDenom C₁ C₂ a₀ v₀ t (x t) (deriv x t) ≠ 0 := by
      rw [firstNSLDenom_apply]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hf)) hlin
    have hqnz : h₂ t * x t + h₄ t ≠ 0 := by dsimp [h₂, h₄, x]; nlinarith
    exact ⟨hf, hlin, hden, one_ne_zero, hqnz,
      by rw [hF_eq t ht]; exact div_ne_zero (by norm_num) (pow_ne_zero 6 hne)⟩
  have hEL : ∀ t ∈ uIcc (1 : ℝ) 2,
      eulerLagrange (modifiedFirstLagrangian C₁ C₂ a₀ v₀ h₁ h₂ h₄) x t = 0 := fun t ht ↦ by
    obtain ⟨hf, hlin, _, h₂nz, hqnz, _⟩ := hdom t ht
    have hne : t ≠ 0 := by linarith [(ht_pos t ht).1]
    have hdx_d : DifferentiableAt ℝ (deriv x) t := by
      rw [show deriv x = fun s ↦ 2 * s from funext hx_deriv]; exact differentiableAt_id.const_mul 2
    rw [eulerLagrange_modifiedFirstLagrangian (hx_cd.differentiable (by simp) t) hdx_d
      (hh₁_deriv t ht).differentiableAt (differentiableAt_const 1) (differentiableAt_const 0)
      (by norm_num) hf hlin h₂nz hqnz, hF_eq t ht, hx_deriv, hx_dderiv, inertiaFactor_apply]
    dsimp [C₁, C₂, a₀, v₀, x]
    rw [show (1 * t + 0) * (2 * t) - 1 * (t ^ 2 + 1) + 1 = t ^ 2 by ring]
    field_simp [hne]; ring
  refine ⟨by norm_num, by norm_num, by norm_num,
    fun t ht ↦ ⟨hh₁_cd t ht, hh₂_cd.contDiffAt, hh₄_cd.contDiffAt, hx_cd.contDiffAt⟩,
    hdom, hEL, ?_, fun t ht ↦ ⟨hx_deriv t, hx_dderiv t, hF_eq t ht⟩⟩
  refine (isActionStationary_iff_eulerLagrange_eq_zero (n := ∞) (by simp) le_rfl
    (fun _ _ ↦ hx_cd.contDiffAt) fun t ht ↦ ?_).mpr
    fun t ht ↦ hEL t (uIoo_subset_uIcc_self ht)
  obtain ⟨hf, hlin, _, h₂nz, hqnz, _⟩ := hdom t ht
  exact contDiffAt_modifiedFirstLagrangian ((hh₁_cd t ht).of_le (by simp))
    (hh₂_cd.contDiffAt.of_le (by simp)) (hh₄_cd.contDiffAt.of_le (by simp))
    (by norm_num) hf hlin h₂nz hqnz

/-- **Non-vacuity witness for `modifiedFirstLagrangian`.** Exhibits smooth coefficient functions
and a smooth trajectory $x(t) = t^2 + 1$ on $[1, 2]$ with nonvanishing parameters, denominators,
and forcing, solving the Euler–Lagrange equation identically on $[1, 2]$ and rendering the action
stationary. -/
theorem exists_modifiedFirst_solution_witness :
    ∃ (C₁ C₂ a₀ v₀ : ℝ) (h₁ h₂ h₄ x : ℝ → ℝ),
      C₁ ≠ 0 ∧ C₂ ≠ 0 ∧ a₀ ≠ 0 ∧
      (∀ t ∈ uIcc (1 : ℝ) 2, ContDiffAt ℝ ∞ h₁ t ∧ ContDiffAt ℝ ∞ h₂ t ∧
        ContDiffAt ℝ ∞ h₄ t ∧ ContDiffAt ℝ ∞ x t) ∧
      (∀ t ∈ uIcc (1 : ℝ) 2,
        inertiaFactor a₀ v₀ t ≠ 0 ∧
        inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂ ≠ 0 ∧
        firstNSLDenom C₁ C₂ a₀ v₀ t (x t) (deriv x t) ≠ 0 ∧
        h₂ t ≠ 0 ∧ h₂ t * x t + h₄ t ≠ 0 ∧
        generalizedForcing h₁ h₂ h₄ t (x t) ≠ 0) ∧
      (∀ t ∈ uIcc (1 : ℝ) 2,
        eulerLagrange (modifiedFirstLagrangian C₁ C₂ a₀ v₀ h₁ h₂ h₄) x t = 0) ∧
      TauCeti.IsActionStationary ∞ (modifiedFirstLagrangian C₁ C₂ a₀ v₀ h₁ h₂ h₄) x 1 2 := by
  obtain ⟨hC₁, hC₂, ha₀, hcd, hdom, hEL, hstat, _⟩ := modifiedFirst_witness_properties
  exact ⟨2, 1, 1, 0, fun t ↦ 2 / (3 * t ^ 3) + 2 / (5 * t ^ 5), fun _ ↦ 1, fun _ ↦ 0,
    fun t ↦ t ^ 2 + 1, hC₁, hC₂, ha₀, hcd, hdom, hEL, hstat⟩

private lemma modifiedSecond_witness_properties :
    let C₃ : ℝ := 2
    let h₁ : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let h₂ : ℝ → ℝ := fun _ ↦ 1
    let h₄ : ℝ → ℝ := fun _ ↦ 0
    let x : ℝ → ℝ := fun t ↦ Real.exp t
    C₃ ≠ 0 ∧
    ContDiff ℝ ⊤ h₁ ∧ ContDiff ℝ ⊤ h₂ ∧ ContDiff ℝ ⊤ h₄ ∧ ContDiff ℝ ⊤ x ∧
    (∀ t, deriv x t ≠ 0 ∧ C₃ * deriv x t ≠ 0 ∧
      h₂ t ≠ 0 ∧ h₂ t * x t + h₄ t ≠ 0 ∧
      generalizedForcing h₁ h₂ h₄ t (x t) ≠ 0) ∧
    (∀ t, eulerLagrange (modifiedSecondLagrangian C₃ h₁ h₂ h₄) x t = 0) ∧
    TauCeti.IsActionStationary ∞ (modifiedSecondLagrangian C₃ h₁ h₂ h₄) x 1 2 ∧
    (∀ t, deriv x t = Real.exp t ∧ deriv (deriv x) t = Real.exp t ∧
      generalizedForcing h₁ h₂ h₄ t (x t) = (Real.exp t)⁻¹ ^ 2) := by
  intro C₃ h₁ h₂ h₄ x
  have hh₁_cd : ContDiff ℝ ⊤ h₁ := by dsimp [h₁]; fun_prop
  have hh₂_cd : ContDiff ℝ ⊤ h₂ := by dsimp [h₂]; fun_prop
  have hh₄_cd : ContDiff ℝ ⊤ h₄ := by dsimp [h₄]; fun_prop
  have hx_cd : ContDiff ℝ ⊤ x := by dsimp [x]; fun_prop
  have hx_deriv : ∀ t, deriv x t = Real.exp t := fun t ↦ (Real.hasDerivAt_exp t).deriv
  have hx_dderiv : ∀ t, deriv (deriv x) t = Real.exp t := fun t ↦ by
    rw [show deriv x = Real.exp from funext hx_deriv]; exact (Real.hasDerivAt_exp t).deriv
  have hh₁_deriv : ∀ t, deriv h₁ t = -Real.exp (-t) := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg
    simpa only [h₁, mul_neg, mul_one] using hexp.deriv
  have hF_eq : ∀ t, generalizedForcing h₁ h₂ h₄ t (x t) = (Real.exp t)⁻¹ ^ 2 := fun t ↦ by
    have hexp : Real.exp t ≠ 0 := Real.exp_ne_zero t
    have hqnz : h₂ t * x t + h₄ t ≠ 0 := by
      dsimp [h₂, h₄, x]; simpa only [one_mul, add_zero] using hexp
    rw [generalizedForcing_eq (hh₁_cd.contDiffAt.differentiableAt (by simp))
      (differentiableAt_const 1) (differentiableAt_const 0) one_ne_zero hqnz, hh₁_deriv t]
    dsimp [h₁, h₂, h₄, x]
    rw [deriv_const, deriv_const, Real.exp_neg]
    field_simp [hexp]
    ring
  have hdom : ∀ t, deriv x t ≠ 0 ∧ C₃ * deriv x t ≠ 0 ∧
      h₂ t ≠ 0 ∧ h₂ t * x t + h₄ t ≠ 0 ∧
      generalizedForcing h₁ h₂ h₄ t (x t) ≠ 0 := fun t ↦ by
    have hexp : Real.exp t ≠ 0 := Real.exp_ne_zero t
    have hv : deriv x t ≠ 0 := by rw [hx_deriv]; exact hexp
    have hqnz : h₂ t * x t + h₄ t ≠ 0 := by
      dsimp [h₂, h₄, x]; simpa only [one_mul, add_zero] using hexp
    exact ⟨hv, mul_ne_zero (by norm_num) hv, one_ne_zero, hqnz,
      by rw [hF_eq t]; exact pow_ne_zero 2 (inv_ne_zero hexp)⟩
  have hEL : ∀ t, eulerLagrange (modifiedSecondLagrangian C₃ h₁ h₂ h₄) x t = 0 := fun t ↦ by
    obtain ⟨hv, _, h₂nz, hqnz, _⟩ := hdom t
    have hdx_d : DifferentiableAt ℝ (deriv x) t := by
      rw [show deriv x = Real.exp from funext hx_deriv]; exact Real.differentiableAt_exp
    rw [eulerLagrange_modifiedSecondLagrangian (hx_cd.contDiffAt.differentiableAt (by simp)) hdx_d
      (hh₁_cd.contDiffAt.differentiableAt (by simp)) (differentiableAt_const 1)
      (differentiableAt_const 0) (by norm_num) hv h₂nz hqnz, hF_eq t, hx_deriv, hx_dderiv]
    have hexp : Real.exp t ≠ 0 := Real.exp_ne_zero t
    dsimp [C₃]; field_simp [hexp]; ring
  refine ⟨by norm_num, hh₁_cd, hh₂_cd, hh₄_cd, hx_cd, hdom, hEL, ?_,
    fun t ↦ ⟨hx_deriv t, hx_dderiv t, hF_eq t⟩⟩
  refine (isActionStationary_iff_eulerLagrange_eq_zero (n := ∞) (by simp) le_rfl
    (fun _ _ ↦ hx_cd.contDiffAt.of_le (by simp)) fun t _ ↦ ?_).mpr fun t _ ↦ hEL t
  obtain ⟨hv, _, h₂nz, hqnz, _⟩ := hdom t
  exact contDiffAt_modifiedSecondLagrangian (hh₁_cd.contDiffAt.of_le (by simp))
    (hh₂_cd.contDiffAt.of_le (by simp)) (hh₄_cd.contDiffAt.of_le (by simp))
    (by norm_num) hv h₂nz hqnz

/-- **Non-vacuity witness for `modifiedSecondLagrangian`.** Exhibits smooth coefficient functions
and $x(t) = e^t$ with $C_3 = 2$, $h_1(t) = e^{-t}$, $h_2(t) = 1$, $h_4(t) = 0$, proving
nonvanishing denominators and forcing, Euler–Lagrange vanishing for all $t$, and stationary action
on $[1, 2]$. -/
theorem exists_modifiedSecond_solution_witness :
    ∃ (C₃ : ℝ) (h₁ h₂ h₄ x : ℝ → ℝ),
      C₃ ≠ 0 ∧
      ContDiff ℝ ⊤ h₁ ∧ ContDiff ℝ ⊤ h₂ ∧ ContDiff ℝ ⊤ h₄ ∧ ContDiff ℝ ⊤ x ∧
      (∀ t, deriv x t ≠ 0 ∧ C₃ * deriv x t ≠ 0 ∧
        h₂ t ≠ 0 ∧ h₂ t * x t + h₄ t ≠ 0 ∧
        generalizedForcing h₁ h₂ h₄ t (x t) ≠ 0) ∧
      (∀ t, eulerLagrange (modifiedSecondLagrangian C₃ h₁ h₂ h₄) x t = 0) ∧
      TauCeti.IsActionStationary ∞ (modifiedSecondLagrangian C₃ h₁ h₂ h₄) x 1 2 := by
  obtain ⟨hC₃, hh₁, hh₂, hh₄, hx, hdom, hEL, hstat, _⟩ := modifiedSecond_witness_properties
  exact ⟨2, fun t ↦ Real.exp (-t), fun _ ↦ 1, fun _ ↦ 0, Real.exp,
    hC₃, hh₁, hh₂, hh₄, hx, hdom, hEL, hstat⟩

/-- **Non-nullness witness for `generalizedGaugeEnergy`.** With $h_1(t) = e^{-t}$, $h_2(t) = 1$,
$h_4(t) = 0$, and $x(t) = e^t$ on $[1, 2]$, `generalizedNullLagrangian` makes `x` action-stationary
of order `∞`, whereas `generalizedGaugeEnergy` fails the Euler–Lagrange equation on $[1, 2]$ and is
not action-stationary of order `2`. -/
theorem exists_generalizedGaugeEnergy_not_null_witness :
    ∃ (h₁ h₂ h₄ x : ℝ → ℝ),
      ContDiff ℝ ⊤ h₁ ∧ ContDiff ℝ ⊤ h₂ ∧ ContDiff ℝ ⊤ h₄ ∧ ContDiff ℝ ⊤ x ∧
      (∀ t, h₂ t ≠ 0 ∧ h₂ t * x t + h₄ t ≠ 0) ∧
      TauCeti.IsActionStationary ∞ (generalizedNullLagrangian h₁ h₂ h₄) x 1 2 ∧
      (∀ t, eulerLagrange (fun s pv ↦ generalizedGaugeEnergy h₁ h₂ h₄ s pv.1 pv.2) x t ≠ 0) ∧
      ¬ TauCeti.IsActionStationary 2
        (fun s pv ↦ generalizedGaugeEnergy h₁ h₂ h₄ s pv.1 pv.2) x 1 2 := by
  let h₁ : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let h₂ : ℝ → ℝ := fun _ ↦ 1
  let h₄ : ℝ → ℝ := fun _ ↦ 0
  let x : ℝ → ℝ := Real.exp
  obtain ⟨_, hh₁, hh₂, hh₄, hx, hdom, _, _, _⟩ := modifiedSecond_witness_properties
  have hh₁_deriv : ∀ t, deriv h₁ t = -Real.exp (-t) := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg
    simpa only [h₁, mul_neg, mul_one] using hexp.deriv
  have hEL : ∀ t,
      eulerLagrange (fun s pv ↦ generalizedGaugeEnergy h₁ h₂ h₄ s pv.1 pv.2) x t ≠ 0 := by
    intro t
    obtain ⟨_, _, h₂nz, hqnz, hFne⟩ := hdom t
    rw [eulerLagrange_generalizedGaugeEnergy (hh₁.contDiffAt.differentiableAt (by simp))
      (hh₂.contDiffAt.differentiableAt (by simp)) (hh₄.contDiffAt.differentiableAt (by simp))
      h₂nz hqnz]
    exact neg_ne_zero.mpr hFne
  have hL : ∀ t ∈ uIcc (1 : ℝ) 2, ContDiffAt ℝ 2
      (Function.uncurry (fun s pv ↦ generalizedGaugeEnergy h₁ h₂ h₄ s pv.1 pv.2))
      (t, (x t, deriv x t)) := by
    intro t _
    have hE_eq : Function.uncurry (fun s pv ↦ generalizedGaugeEnergy h₁ h₂ h₄ s pv.1 pv.2) =ᶠ[
        𝓝 (t, (x t, deriv x t))] fun z : ℝ × ℝ × ℝ ↦ Real.exp (-z.1) * Real.log z.2.1 := by
      have hpos : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (t, (x t, deriv x t)), (0 : ℝ) < z.2.1 :=
        (continuousAt_fst.comp continuousAt_snd).eventually
          (isOpen_Ioi.mem_nhds (by dsimp [x]; exact Real.exp_pos t))
      filter_upwards [hpos] with z hz
      rw [Function.uncurry_apply_pair, generalizedGaugeEnergy_apply, hh₁_deriv z.1]
      dsimp [h₁, h₂, h₄]
      rw [deriv_const, deriv_const, one_mul, add_zero, abs_of_pos hz]
      ring
    refine ContDiffAt.congr_of_eventuallyEq ?_ hE_eq
    have hexp : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ Real.exp (-z.1)) (t, (x t, deriv x t)) := by
      exact Real.contDiff_exp.contDiffAt.comp _ contDiffAt_fst.neg
    have hlog : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ Real.log z.2.1) (t, (x t, deriv x t)) :=
      contDiffAt_snd.fst.log (by dsimp [x]; exact Real.exp_ne_zero t)
    exact hexp.mul hlog
  refine ⟨h₁, h₂, h₄, x, hh₁, hh₂, hh₄, hx,
    fun t ↦ ⟨(hdom t).2.2.1, (hdom t).2.2.2.1⟩, ?_, hEL, ?_⟩
  · exact isActionStationary_generalizedNullLagrangian (by simp)
      (fun t _ ↦ ⟨hh₁.contDiffAt.of_le (by simp), hh₂.contDiffAt.of_le (by simp),
        hh₄.contDiffAt.of_le (by simp)⟩)
      (fun t _ ↦ hx.contDiffAt.of_le (by simp))
      (fun t _ ↦ ⟨(hdom t).2.2.1, (hdom t).2.2.2.1⟩)
  · intro hstat
    have hmid : ((3 : ℝ) / 2) ∈ uIoo (1 : ℝ) 2 := by rw [uIoo_of_lt (by norm_num)]; norm_num
    have h0 := (isActionStationary_iff_eulerLagrange_eq_zero (n := 2) le_rfl (by simp)
      (fun _ _ ↦ hx.contDiffAt.of_le (by simp)) hL).mp hstat (3 / 2) hmid
    exact hEL (3 / 2) h0

/-! ### Statement discrepancy identities and counterexamples -/

/-- **Erratum witness for the printed second equation of motion and $F_2$.** Exhibits the smooth
exponential solution of `modifiedSecondLagrangian` at $t = 1$ (satisfying all standing domain
assumptions, `eulerLagrange = 0`, and `TauCeti.IsActionStationary ∞`), where both the printed LHS
$2\ddot{x}/(C_3 \dot{x}^2)$ and the printed force $F_2$ using $\dot{x}^2$ disagree with the exact
equation of motion. -/
theorem writtenSecondEL_erratum :
    ∃ (C₃ : ℝ) (h₁ h₂ h₄ x : ℝ → ℝ),
      C₃ ≠ 0 ∧
      ContDiff ℝ ⊤ h₁ ∧ ContDiff ℝ ⊤ h₂ ∧ ContDiff ℝ ⊤ h₄ ∧ ContDiff ℝ ⊤ x ∧
      (∀ t, deriv x t ≠ 0 ∧ C₃ * deriv x t ≠ 0 ∧
        h₂ t ≠ 0 ∧ h₂ t * x t + h₄ t ≠ 0 ∧
        generalizedForcing h₁ h₂ h₄ t (x t) ≠ 0) ∧
      eulerLagrange (modifiedSecondLagrangian C₃ h₁ h₂ h₄) x 1 = 0 ∧
      TauCeti.IsActionStationary ∞ (modifiedSecondLagrangian C₃ h₁ h₂ h₄) x 1 2 ∧
      writtenSecondELLHS C₃ x 1 ≠ generalizedForcing h₁ h₂ h₄ 1 (x 1) ∧
      deriv (deriv x) 1 ≠ writtenModifiedSecondForce C₃ h₁ h₂ h₄ 1 (x 1) (deriv x 1) := by
  obtain ⟨hC₃, hh₁, hh₂, hh₄, hx, hdom, hEL, hstat, hvals⟩ := modifiedSecond_witness_properties
  obtain ⟨hx1, hddx1, hF1⟩ := hvals 1
  have hgt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hexp : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  refine ⟨2, fun t ↦ Real.exp (-t), fun _ ↦ 1, fun _ ↦ 0, Real.exp,
    hC₃, hh₁, hh₂, hh₄, hx, hdom, hEL 1, hstat, ?_, ?_⟩
  · rw [writtenSecondELLHS_apply, hx1, hddx1, hF1]
    intro heq
    have h1 : (2 * Real.exp 1 / (2 * Real.exp 1 ^ 2)) * Real.exp 1 ^ 2 =
        (Real.exp 1)⁻¹ ^ 2 * Real.exp 1 ^ 2 := by rw [heq]
    field_simp [hexp] at h1
    linarith
  · rw [writtenModifiedSecondForce_apply, hx1, hddx1, hF1]
    have hval : (Real.exp 1)⁻¹ ^ 2 * 2 * Real.exp 1 ^ 2 / 2 = 1 := by field_simp [hexp]
    rw [hval]
    linarith

/-- **Erratum witness for the printed first force $F_1$.** Exhibits the smooth polynomial
solution of `modifiedFirstLagrangian` at $t = 1$ (satisfying all standing domain assumptions,
`eulerLagrange = 0`, and `TauCeti.IsActionStationary ∞`), where `writtenModifiedFirstForce`
disagrees with `deriv (deriv x) 1`. -/
theorem writtenModifiedFirstForce_erratum :
    ∃ (C₁ C₂ a₀ v₀ : ℝ) (h₁ h₂ h₄ x : ℝ → ℝ),
      C₁ ≠ 0 ∧ C₂ ≠ 0 ∧ a₀ ≠ 0 ∧
      (∀ t ∈ uIcc (1 : ℝ) 2, ContDiffAt ℝ ∞ h₁ t ∧ ContDiffAt ℝ ∞ h₂ t ∧
        ContDiffAt ℝ ∞ h₄ t ∧ ContDiffAt ℝ ∞ x t) ∧
      (∀ t ∈ uIcc (1 : ℝ) 2,
        inertiaFactor a₀ v₀ t ≠ 0 ∧
        inertiaFactor a₀ v₀ t * deriv x t - a₀ * x t + C₂ ≠ 0 ∧
        firstNSLDenom C₁ C₂ a₀ v₀ t (x t) (deriv x t) ≠ 0 ∧
        h₂ t ≠ 0 ∧ h₂ t * x t + h₄ t ≠ 0 ∧
        generalizedForcing h₁ h₂ h₄ t (x t) ≠ 0) ∧
      eulerLagrange (modifiedFirstLagrangian C₁ C₂ a₀ v₀ h₁ h₂ h₄) x 1 = 0 ∧
      TauCeti.IsActionStationary ∞ (modifiedFirstLagrangian C₁ C₂ a₀ v₀ h₁ h₂ h₄) x 1 2 ∧
      deriv (deriv x) 1 ≠
        writtenModifiedFirstForce C₁ C₂ a₀ v₀ h₁ h₂ h₄ 1 (x 1) (deriv x 1) := by
  obtain ⟨hC₁, hC₂, ha₀, hcd, hdom, hEL, hstat, hvals⟩ := modifiedFirst_witness_properties
  have ht1 : (1 : ℝ) ∈ uIcc (1 : ℝ) 2 := left_mem_uIcc
  obtain ⟨hx1, hddx1, hF1⟩ := hvals 1 ht1
  refine ⟨2, 1, 1, 0, fun t ↦ 2 / (3 * t ^ 3) + 2 / (5 * t ^ 5), fun _ ↦ 1, fun _ ↦ 0,
    fun t ↦ t ^ 2 + 1, hC₁, hC₂, ha₀, hcd, hdom, hEL 1 ht1, hstat, ?_⟩
  rw [writtenModifiedFirstForce_apply, hx1, hddx1, hF1, inertiaFactor_apply]
  norm_num

/-- Algebraic expansion of `writtenGeneralizedForcing` when `h₁ t ≠ 0`, `h₂ t ≠ 0`, `h₄ t ≠ 0`,
and `h₂ t * q + h₄ t ≠ 0`, isolating the spurious velocity term and the reversed sign of the
`h₄` Wronskian. -/
theorem writtenGeneralizedForcing_eq {h₁ h₂ h₄ : ℝ → ℝ} {t q v : ℝ}
    (h₁nz : h₁ t ≠ 0) (h₂nz : h₂ t ≠ 0) (h₄nz : h₄ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    writtenGeneralizedForcing h₁ h₂ h₄ t q v =
      (h₁ t * h₂ t * v + (h₁ t * deriv h₂ t - deriv h₁ t * h₂ t) * q -
        (h₁ t * deriv h₄ t - deriv h₁ t * h₄ t)) / (h₂ t * q + h₄ t) ^ 2 := by
  rw [writtenGeneralizedForcing_apply]
  field_simp [h₁nz, h₂nz, h₄nz, hdnz]

/-- Difference identity comparing `writtenGeneralizedForcing` against `generalizedForcing` under
differentiability and nonvanishing domain assumptions. -/
theorem writtenGeneralizedForcing_sub_generalizedForcing {h₁ h₂ h₄ : ℝ → ℝ} {t q v : ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t)
    (h₁nz : h₁ t ≠ 0) (h₂nz : h₂ t ≠ 0) (h₄nz : h₄ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    writtenGeneralizedForcing h₁ h₂ h₄ t q v - generalizedForcing h₁ h₂ h₄ t q =
      (h₁ t * h₂ t * v - 2 * (h₁ t * deriv h₄ t - deriv h₁ t * h₄ t)) /
        (h₂ t * q + h₄ t) ^ 2 := by
  rw [writtenGeneralizedForcing_eq h₁nz h₂nz h₄nz hdnz,
    generalizedForcing_eq hh₁ hh₂ hh₄ h₂nz hdnz]
  field_simp [hdnz]
  ring

/-- **Erratum witness for the printed forcing formula in Section 5.** Exhibits (i) nonzero constant
functions where `generalizedForcing = 0` while `writtenGeneralizedForcing ≠ 0`, and (ii) a
nonconstant configuration with $v = 0$ where `writtenGeneralizedForcing` still disagrees with
`generalizedForcing` because of the reversed sign of the $h_4$ Wronskian. -/
theorem writtenGeneralizedForcing_erratum :
    (∃ (h₁ h₂ h₄ : ℝ → ℝ) (t q v : ℝ),
      ContDiff ℝ ⊤ h₁ ∧ ContDiff ℝ ⊤ h₂ ∧ ContDiff ℝ ⊤ h₄ ∧
      h₁ t ≠ 0 ∧ h₂ t ≠ 0 ∧ h₄ t ≠ 0 ∧ h₂ t * q + h₄ t ≠ 0 ∧
      generalizedForcing h₁ h₂ h₄ t q = 0 ∧
      writtenGeneralizedForcing h₁ h₂ h₄ t q v ≠ 0) ∧
    (∃ (h₁ h₂ h₄ : ℝ → ℝ) (t q : ℝ),
      ContDiff ℝ ⊤ h₁ ∧ ContDiff ℝ ⊤ h₂ ∧ ContDiff ℝ ⊤ h₄ ∧
      h₁ t ≠ 0 ∧ h₂ t ≠ 0 ∧ h₄ t ≠ 0 ∧ h₂ t * q + h₄ t ≠ 0 ∧
      writtenGeneralizedForcing h₁ h₂ h₄ t q 0 ≠ generalizedForcing h₁ h₂ h₄ t q) := by
  constructor
  · refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, 1, 1, 1,
      contDiff_const, contDiff_const, contDiff_const,
      one_ne_zero, one_ne_zero, one_ne_zero, by norm_num, ?_, ?_⟩
    · exact generalizedForcing_const 1 1 1 1 1 one_ne_zero (by norm_num)
    · rw [writtenGeneralizedForcing_eq one_ne_zero one_ne_zero one_ne_zero (by norm_num)]
      simp only [deriv_const, mul_zero, sub_self, add_zero, sub_zero, mul_one]
      norm_num
  · let h₁ : ℝ → ℝ := fun _ ↦ 1
    let h₂ : ℝ → ℝ := fun _ ↦ 1
    let h₄ : ℝ → ℝ := fun t ↦ t + 1
    have hh₁ : ContDiff ℝ ⊤ h₁ := contDiff_const
    have hh₂ : ContDiff ℝ ⊤ h₂ := contDiff_const
    have hh₄ : ContDiff ℝ ⊤ h₄ := by dsimp [h₄]; fun_prop
    refine ⟨h₁, h₂, h₄, 1, 1, hh₁, hh₂, hh₄,
      one_ne_zero, one_ne_zero, by norm_num [h₄], by norm_num [h₂, h₄], ?_⟩
    rw [writtenGeneralizedForcing_eq one_ne_zero one_ne_zero (by norm_num [h₄])
        (by norm_num [h₂, h₄]),
      generalizedForcing_eq (hh₁.contDiffAt.differentiableAt (by simp))
        (hh₂.contDiffAt.differentiableAt (by simp)) (hh₄.contDiffAt.differentiableAt (by simp))
        one_ne_zero (by norm_num [h₂, h₄])]
    have hd4 : deriv h₄ 1 = 1 := by
      dsimp [h₄]
      simpa only [add_zero] using ((hasDerivAt_id' (1 : ℝ)).add_const 1).deriv
    rw [show deriv h₁ 1 = 0 by exact deriv_const 1 1, hd4]
    dsimp [h₁, h₂, h₄]
    norm_num

end Papers.arxiv_2202_02447
