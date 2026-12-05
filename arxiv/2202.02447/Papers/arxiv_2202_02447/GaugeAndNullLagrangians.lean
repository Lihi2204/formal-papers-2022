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

public import Papers.arxiv_2202_02447.VariationalFoundations

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Nonstandard Null Lagrangians and Generalized Gauge Functions

Formalization of the autonomous and time-dependent nonstandard null Lagrangians and gauge
functions, their Jacobi energy functions, and their variational properties.

## Main declarations

* `Papers.arxiv_2202_02447.autonomousNullLagrangian`,
  `Papers.arxiv_2202_02447.autonomousGauge`: the autonomous nonstandard null Lagrangian
  $L_n$ and its gauge function $\Phi_n$, with `*_def` and `*_apply` lemmas.
* `Papers.arxiv_2202_02447.generalizedGauge`,
  `Papers.arxiv_2202_02447.generalizedNullLagrangian`,
  `Papers.arxiv_2202_02447.generalizedGaugeEnergy`: the generalized gauge function
  $\Phi_{gn}$, its repaired total time derivative $L_{gn} = d\Phi_{gn}/dt$, and its repaired
  energy function $E_{gn} = -\partial_t \Phi_{gn}$, with `*_def` and `*_apply` lemmas.
* `Papers.arxiv_2202_02447.writtenGeneralizedNullLagrangian`,
  `Papers.arxiv_2202_02447.writtenGeneralizedGaugeEnergy`: the verbatim printed forms of
  $L_{gn}$ and $E_{gn}$ from Section 3, with `*_def` and `*_apply` lemmas.
* `Papers.arxiv_2202_02447.totalTimeDeriv_autonomousGauge`,
  `Papers.arxiv_2202_02447.gaugeTimeDeriv_autonomousGauge`,
  `Papers.arxiv_2202_02447.eulerLagrange_autonomousNullLagrangian`,
  `Papers.arxiv_2202_02447.isActionStationary_autonomousNullLagrangian`,
  `Papers.arxiv_2202_02447.isActionStationary_autonomousNullLagrangian_of_two_le`,
  `Papers.arxiv_2202_02447.energyFunction_autonomousNullLagrangian`: variational
  properties of the autonomous null Lagrangian and gauge function.
* `Papers.arxiv_2202_02447.gaugePosDeriv_generalizedGauge`,
  `Papers.arxiv_2202_02447.gaugeTimeDeriv_generalizedGauge`,
  `Papers.arxiv_2202_02447.totalTimeDeriv_generalizedGauge`,
  `Papers.arxiv_2202_02447.generalizedGaugeEnergy_eq_phi`,
  `Papers.arxiv_2202_02447.contDiffAt_generalizedGauge`,
  `Papers.arxiv_2202_02447.eulerLagrange_generalizedNullLagrangian`,
  `Papers.arxiv_2202_02447.isActionStationary_generalizedNullLagrangian`,
  `Papers.arxiv_2202_02447.energyFunction_generalizedNullLagrangian`,
  `Papers.arxiv_2202_02447.energyFunction_generalizedNull_eq_neg_gaugeTimeDeriv`:
  partial derivatives, regularity, Euler–Lagrange vanishing, stationary action, and energy
  identities for $\Phi_{gn}$ and $L_{gn}$.
* `Papers.arxiv_2202_02447.exists_generalizedNullLagrangian_witness`: non-vacuity witness
  with smooth coefficient functions, stationary action, and nonzero energy function.
* `Papers.arxiv_2202_02447.writtenGeneralizedNullLagrangian_erratum`,
  `Papers.arxiv_2202_02447.writtenGeneralizedGaugeEnergy_eq_neg_null`,
  `Papers.arxiv_2202_02447.writtenGeneralizedGaugeEnergy_erratum`: counterexamples and
  exact identities documenting the statement discrepancies in Section 3.

## Source correspondence

Formalizes Section 3 of A. L. Segovia, L. C. Vestal, and Z. E. Musielak,
*Nonstandard Null Lagrangians and Gauge Functions and Dissipative Forces in Dynamics*,
Phys. Lett. A **453** (2022), 128457 (`arXiv:2202.02447v2`):
* Eqs. (3)–(4): autonomous null Lagrangian `autonomousNullLagrangian` and gauge function
  `autonomousGauge`.
* Eqs. (5)–(6): generalized gauge function `generalizedGauge` and its total time derivative
  `generalizedNullLagrangian`.
* Eqs. (7)–(8): energy function `generalizedGaugeEnergy` of the generalized gauge function and
  null Lagrangian.

## Formalization notes

* Eq. (5) surrounding prose: lists $h_1(t)$, $h_2(t)$, and $h_3(t)$ instead of $h_1(t)$,
  $h_2(t)$, and $h_4(t)$.
* Eq. (6): statement discrepancy in the first numerator, where $\dot{h}_4(t)$ is placed outside
  the factor $h_1(t)$ (`writtenGeneralizedNullLagrangian`). Consequently, the written expression
  disagrees with $d\Phi_{gn}/dt$ and fails to satisfy the Euler–Lagrange equation identically
  (`writtenGeneralizedNullLagrangian_erratum`).
* Eq. (8): statement discrepancy in the second term, which includes $h_2(t)\dot{x}$ in the
  numerator (`writtenGeneralizedGaugeEnergy`) and divides by $h_1(t)$ without assuming
  $h_1(t) \neq 0$. Where $h_1(t), h_2(t), h_2(t) q + h_4(t) \neq 0$, the written expression
  evaluates to $-L_{gn}$ (`writtenGeneralizedGaugeEnergy_eq_neg_null`) rather than the Jacobi
  energy function $-\partial_t \Phi_{gn}$ (`writtenGeneralizedGaugeEnergy_erratum`).
* Implicit domain conditions: $a_2 \neq 0$ for $\Phi_n$, $a_2 q + a_4 \neq 0$ for $L_n$ and
  $\Phi_n$, and $h_2(t) q + h_4(t) \neq 0$ (alongside $h_2(t) \neq 0$) for $\Phi_{gn}$, $L_{gn}$,
  and $E_{gn}$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2202_02447

/-! ### Autonomous and generalized null Lagrangians and gauges -/

/-- The autonomous nonstandard null Lagrangian $L_n(\dot{x}, x) = \frac{a_1 \dot{x}}{a_2 x +
a_4}$. -/
noncomputable def autonomousNullLagrangian (a₁ a₂ a₄ : ℝ) : ℝ → ℝ × ℝ → ℝ :=
  fun _ pv ↦ a₁ * pv.2 / (a₂ * pv.1 + a₄)

/-- Definitional unfolding of `autonomousNullLagrangian`. -/
theorem autonomousNullLagrangian_def (a₁ a₂ a₄ : ℝ) :
    autonomousNullLagrangian a₁ a₂ a₄ = fun _ pv ↦ a₁ * pv.2 / (a₂ * pv.1 + a₄) :=
  rfl

/-- Evaluation lemma for `autonomousNullLagrangian`. -/
@[simp, grind =]
theorem autonomousNullLagrangian_apply (a₁ a₂ a₄ t : ℝ) (pv : ℝ × ℝ) :
    autonomousNullLagrangian a₁ a₂ a₄ t pv = a₁ * pv.2 / (a₂ * pv.1 + a₄) :=
  rfl

/-- The autonomous gauge function $\Phi_n(x) = \frac{a_1}{a_2} \ln |a_2 x + a_4|$. -/
noncomputable def autonomousGauge (a₁ a₂ a₄ : ℝ) : ℝ → ℝ → ℝ :=
  fun _ q ↦ (a₁ / a₂) * Real.log |a₂ * q + a₄|

/-- Definitional unfolding of `autonomousGauge`. -/
theorem autonomousGauge_def (a₁ a₂ a₄ : ℝ) :
    autonomousGauge a₁ a₂ a₄ = fun _ q ↦ (a₁ / a₂) * Real.log |a₂ * q + a₄| :=
  rfl

/-- Evaluation lemma for `autonomousGauge`. -/
@[simp, grind =]
theorem autonomousGauge_apply (a₁ a₂ a₄ t q : ℝ) :
    autonomousGauge a₁ a₂ a₄ t q = (a₁ / a₂) * Real.log |a₂ * q + a₄| :=
  rfl

/-- The generalized gauge function $\Phi_{gn}(t, q) = \frac{h_1(t)}{h_2(t)} \ln |h_2(t) q +
h_4(t)|$. -/
noncomputable def generalizedGauge (h₁ h₂ h₄ : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t q ↦ (h₁ t / h₂ t) * Real.log |h₂ t * q + h₄ t|

/-- Definitional unfolding of `generalizedGauge`. -/
theorem generalizedGauge_def (h₁ h₂ h₄ : ℝ → ℝ) :
    generalizedGauge h₁ h₂ h₄ = fun t q ↦ (h₁ t / h₂ t) * Real.log |h₂ t * q + h₄ t| :=
  rfl

/-- Evaluation lemma for `generalizedGauge`. -/
@[simp, grind =]
theorem generalizedGauge_apply (h₁ h₂ h₄ : ℝ → ℝ) (t q : ℝ) :
    generalizedGauge h₁ h₂ h₄ t q = (h₁ t / h₂ t) * Real.log |h₂ t * q + h₄ t| :=
  rfl

/-- The repaired generalized nonstandard null Lagrangian $L_{gn} = d\Phi_{gn}/dt$. -/
noncomputable def generalizedNullLagrangian (h₁ h₂ h₄ : ℝ → ℝ) : ℝ → ℝ × ℝ → ℝ :=
  fun t pv ↦
    (h₁ t * (h₂ t * pv.2 + deriv h₂ t * pv.1 + deriv h₄ t)) / (h₂ t * (h₂ t * pv.1 + h₄ t)) +
      (deriv h₁ t / h₂ t - h₁ t * deriv h₂ t / h₂ t ^ 2) * Real.log |h₂ t * pv.1 + h₄ t|

/-- Definitional unfolding of `generalizedNullLagrangian`. -/
theorem generalizedNullLagrangian_def (h₁ h₂ h₄ : ℝ → ℝ) :
    generalizedNullLagrangian h₁ h₂ h₄ = fun t pv ↦
      (h₁ t * (h₂ t * pv.2 + deriv h₂ t * pv.1 + deriv h₄ t)) / (h₂ t * (h₂ t * pv.1 + h₄ t)) +
        (deriv h₁ t / h₂ t - h₁ t * deriv h₂ t / h₂ t ^ 2) * Real.log |h₂ t * pv.1 + h₄ t| :=
  rfl

/-- Evaluation lemma for `generalizedNullLagrangian`. -/
@[simp, grind =]
theorem generalizedNullLagrangian_apply (h₁ h₂ h₄ : ℝ → ℝ) (t : ℝ) (pv : ℝ × ℝ) :
    generalizedNullLagrangian h₁ h₂ h₄ t pv =
      (h₁ t * (h₂ t * pv.2 + deriv h₂ t * pv.1 + deriv h₄ t)) / (h₂ t * (h₂ t * pv.1 + h₄ t)) +
        (deriv h₁ t / h₂ t - h₁ t * deriv h₂ t / h₂ t ^ 2) * Real.log |h₂ t * pv.1 + h₄ t| :=
  rfl

/-- The repaired generalized gauge energy function $E_{gn} = -\partial_t \Phi_{gn}$. -/
noncomputable def generalizedGaugeEnergy (h₁ h₂ h₄ : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun t q _ ↦
    -(deriv h₁ t / h₂ t - h₁ t * deriv h₂ t / h₂ t ^ 2) * Real.log |h₂ t * q + h₄ t| -
      h₁ t * (deriv h₂ t * q + deriv h₄ t) / (h₂ t * (h₂ t * q + h₄ t))

/-- Definitional unfolding of `generalizedGaugeEnergy`. -/
theorem generalizedGaugeEnergy_def (h₁ h₂ h₄ : ℝ → ℝ) :
    generalizedGaugeEnergy h₁ h₂ h₄ = fun t q _ ↦
      -(deriv h₁ t / h₂ t - h₁ t * deriv h₂ t / h₂ t ^ 2) * Real.log |h₂ t * q + h₄ t| -
        h₁ t * (deriv h₂ t * q + deriv h₄ t) / (h₂ t * (h₂ t * q + h₄ t)) :=
  rfl

/-- Evaluation lemma for `generalizedGaugeEnergy`. -/
@[simp, grind =]
theorem generalizedGaugeEnergy_apply (h₁ h₂ h₄ : ℝ → ℝ) (t q v : ℝ) :
    generalizedGaugeEnergy h₁ h₂ h₄ t q v =
      -(deriv h₁ t / h₂ t - h₁ t * deriv h₂ t / h₂ t ^ 2) * Real.log |h₂ t * q + h₄ t| -
        h₁ t * (deriv h₂ t * q + deriv h₄ t) / (h₂ t * (h₂ t * q + h₄ t)) :=
  rfl

/-- The verbatim generalized null Lagrangian formula printed in Section 3 (with $\dot{h}_4(t)$
outside the factor $h_1(t)$). -/
noncomputable def writtenGeneralizedNullLagrangian (h₁ h₂ h₄ : ℝ → ℝ) : ℝ → ℝ × ℝ → ℝ :=
  fun t pv ↦
    (h₁ t * (h₂ t * pv.2 + deriv h₂ t * pv.1) + deriv h₄ t) / (h₂ t * (h₂ t * pv.1 + h₄ t)) +
      (deriv h₁ t / h₂ t - h₁ t * deriv h₂ t / h₂ t ^ 2) * Real.log |h₂ t * pv.1 + h₄ t|

/-- Definitional unfolding of `writtenGeneralizedNullLagrangian`. -/
theorem writtenGeneralizedNullLagrangian_def (h₁ h₂ h₄ : ℝ → ℝ) :
    writtenGeneralizedNullLagrangian h₁ h₂ h₄ = fun t pv ↦
      (h₁ t * (h₂ t * pv.2 + deriv h₂ t * pv.1) + deriv h₄ t) / (h₂ t * (h₂ t * pv.1 + h₄ t)) +
        (deriv h₁ t / h₂ t - h₁ t * deriv h₂ t / h₂ t ^ 2) * Real.log |h₂ t * pv.1 + h₄ t| :=
  rfl

/-- Evaluation lemma for `writtenGeneralizedNullLagrangian`. -/
@[simp, grind =]
theorem writtenGeneralizedNullLagrangian_apply (h₁ h₂ h₄ : ℝ → ℝ) (t : ℝ) (pv : ℝ × ℝ) :
    writtenGeneralizedNullLagrangian h₁ h₂ h₄ t pv =
      (h₁ t * (h₂ t * pv.2 + deriv h₂ t * pv.1) + deriv h₄ t) / (h₂ t * (h₂ t * pv.1 + h₄ t)) +
        (deriv h₁ t / h₂ t - h₁ t * deriv h₂ t / h₂ t ^ 2) * Real.log |h₂ t * pv.1 + h₄ t| :=
  rfl

/-- The verbatim generalized energy function formula printed in Section 3. -/
noncomputable def writtenGeneralizedGaugeEnergy (h₁ h₂ h₄ : ℝ → ℝ) (t q v : ℝ) : ℝ :=
  -(deriv h₁ t / h₁ t - deriv h₂ t / h₂ t) * generalizedGauge h₁ h₂ h₄ t q -
    (h₁ t / h₂ t) * ((h₂ t * v + deriv h₂ t * q + deriv h₄ t) / (h₂ t * q + h₄ t))

/-- Definitional unfolding of `writtenGeneralizedGaugeEnergy`. -/
theorem writtenGeneralizedGaugeEnergy_def (h₁ h₂ h₄ : ℝ → ℝ) :
    writtenGeneralizedGaugeEnergy h₁ h₂ h₄ = fun t q v ↦
      -(deriv h₁ t / h₁ t - deriv h₂ t / h₂ t) * generalizedGauge h₁ h₂ h₄ t q -
        (h₁ t / h₂ t) * ((h₂ t * v + deriv h₂ t * q + deriv h₄ t) / (h₂ t * q + h₄ t)) :=
  rfl

/-- Evaluation lemma for `writtenGeneralizedGaugeEnergy`. -/
@[simp, grind =]
theorem writtenGeneralizedGaugeEnergy_apply (h₁ h₂ h₄ : ℝ → ℝ) (t q v : ℝ) :
    writtenGeneralizedGaugeEnergy h₁ h₂ h₄ t q v =
      -(deriv h₁ t / h₁ t - deriv h₂ t / h₂ t) * generalizedGauge h₁ h₂ h₄ t q -
        (h₁ t / h₂ t) * ((h₂ t * v + deriv h₂ t * q + deriv h₄ t) / (h₂ t * q + h₄ t)) :=
  rfl

/-! ### Helper for local action stationarity transfer -/

/-- If a curve `x` is action-stationary for `totalTimeDeriv Φ` and `L` agrees with
`totalTimeDeriv Φ` on an open neighborhood `U` of the graph `{(t, x t) | t ∈ uIcc a b}`, then `x`
is action-stationary for `L`. -/
private lemma isActionStationary_of_eqOn_open {n : WithTop ℕ∞} {L : ℝ → ℝ × ℝ → ℝ}
    {Φ : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {a b : ℝ} (hn : 1 ≤ n)
    (hstat : TauCeti.IsActionStationary n (totalTimeDeriv Φ) x a b)
    {U : Set (ℝ × ℝ)} (hUo : IsOpen U) (hxU : ∀ t ∈ uIcc a b, (t, x t) ∈ U)
    (hLU : ∀ t q v, (t, q) ∈ U → L t (q, v) = totalTimeDeriv Φ t (q, v)) :
    TauCeti.IsActionStationary n L x a b := by
  refine ⟨hstat.contDiffAt, fun {Q} hQ0 hQ ↦ ?_⟩
  let W : Set (ℝ × ℝ) :=
    {z | ContDiffAt ℝ 1 (Function.uncurry Q) z ∧ (z.2, Function.uncurry Q z) ∈ U}
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hzQ : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 (Function.uncurry Q) w := hz.1.eventually (by simp)
    have hzU : ∀ᶠ w in 𝓝 z, (w.2, Function.uncurry Q w) ∈ U :=
      (continuousAt_snd.prodMk hz.1.continuousAt).eventually (hUo.mem_nhds hz.2)
    exact hzQ.and hzU
  have hW0 : {0} ×ˢ uIcc a b ⊆ W := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    obtain rfl : s = 0 := hs
    refine ⟨contMDiffAt_iff_contDiffAt.mp ((hQ.contMDiffAt t ht).of_le hn), ?_⟩
    simpa [Function.uncurry_apply_pair, hQ0] using hxU t ht
  obtain ⟨V₁, V₂, hV₁o, -, h0V₁, hV₂, hV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hWo hW0
  have heq : (fun s ↦ TauCeti.lagrangianAction L (Q s) a b) =ᶠ[𝓝 0]
      fun s ↦ TauCeti.lagrangianAction (totalTimeDeriv Φ) (Q s) a b := by
    filter_upwards [hV₁o.mem_nhds (h0V₁ rfl)] with s hs
    simp only [TauCeti.lagrangianAction_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hst : (s, t) ∈ W := hV ⟨hs, hV₂ ht⟩
    exact hLU t (Q s t) (deriv (Q s) t) (by simpa [Function.uncurry_apply_pair] using hst.2)
  exact (hstat.hasDerivAt hQ0 hQ).congr_of_eventuallyEq heq

/-! ### Autonomous null Lagrangian and gauge function -/

/-- On the domain `a₂ ≠ 0` and `a₂ * q + a₄ ≠ 0`, the partial time derivative of
`autonomousGauge` vanishes. -/
theorem gaugeTimeDeriv_autonomousGauge {a₁ a₂ a₄ t q : ℝ}
    (ha₂ : a₂ ≠ 0) (hdnz : a₂ * q + a₄ ≠ 0) :
    gaugeTimeDeriv (autonomousGauge a₁ a₂ a₄) t q = 0 := by
  rw [gaugeTimeDeriv_apply]
  have hfun : (fun s ↦ autonomousGauge a₁ a₂ a₄ s q) =
      fun _ ↦ (a₁ / a₂) * Real.log (a₂ * q + a₄) := by
    funext _
    rw [autonomousGauge_apply, Real.log_abs]
  have hcoeff : HasDerivAt (fun _ : ℝ ↦ a₁ / a₂) 0 t :=
    ((hasDerivAt_const t a₁).fun_div (hasDerivAt_const t a₂) ha₂).congr_deriv (by ring)
  have hlog : HasDerivAt (fun _ : ℝ ↦ Real.log (a₂ * q + a₄)) 0 t :=
    ((hasDerivAt_const t (a₂ * q + a₄)).log hdnz).congr_deriv (by ring)
  rw [hfun, (hcoeff.fun_mul hlog).deriv]
  ring

/-- Where `a₂ ≠ 0` and `a₂ * q + a₄ ≠ 0`, the total time derivative of `autonomousGauge` equals
`autonomousNullLagrangian`. -/
theorem totalTimeDeriv_autonomousGauge {a₁ a₂ a₄ t q v : ℝ}
    (ha₂ : a₂ ≠ 0) (hdnz : a₂ * q + a₄ ≠ 0) :
    totalTimeDeriv (autonomousGauge a₁ a₂ a₄) t (q, v) =
      autonomousNullLagrangian a₁ a₂ a₄ t (q, v) := by
  have hpos : gaugePosDeriv (autonomousGauge a₁ a₂ a₄) t q = a₁ / (a₂ * q + a₄) := by
    rw [gaugePosDeriv_apply]
    have hfun : (fun y ↦ autonomousGauge a₁ a₂ a₄ t y) =
        fun y ↦ (a₁ / a₂) * Real.log (a₂ * y + a₄) := by
      funext y
      rw [autonomousGauge_apply, Real.log_abs]
    have hlin : HasDerivAt (fun y ↦ a₂ * y + a₄) a₂ q := by
      simpa using (((hasDerivAt_id' q).const_mul a₂).add_const a₄)
    have hderiv := (hlin.log hdnz).const_mul (a₁ / a₂)
    rw [hfun, hderiv.deriv]
    field_simp
  rw [totalTimeDeriv_apply, gaugeTimeDeriv_autonomousGauge ha₂ hdnz, hpos,
    autonomousNullLagrangian_apply]
  ring

/-- Along any curve differentiable at `t` with `a₂ * x t + a₄ ≠ 0`, the Euler–Lagrange expression
of `autonomousNullLagrangian a₁ a₂ a₄` vanishes at `t` (for all `a₂ : ℝ`). -/
theorem eulerLagrange_autonomousNullLagrangian {a₁ a₂ a₄ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hdnz : a₂ * x t + a₄ ≠ 0) :
    eulerLagrange (autonomousNullLagrangian a₁ a₂ a₄) x t = 0 := by
  have hmom : (fun s ↦ momentumDeriv (autonomousNullLagrangian a₁ a₂ a₄) s (x s) (deriv x s)) =
      fun s ↦ a₁ / (a₂ * x s + a₄) := by
    funext s
    rw [momentumDeriv_apply]
    have haff : HasDerivAt (fun u ↦ autonomousNullLagrangian a₁ a₂ a₄ s (x s, u))
        (a₁ / (a₂ * x s + a₄)) (deriv x s) := by
      have hraw := ((hasDerivAt_id' (deriv x s)).const_mul a₁).div_const (a₂ * x s + a₄)
      refine hraw.congr_deriv ?_
      ring
    exact haff.deriv
  have hlin : HasDerivAt (fun s ↦ a₂ * x s + a₄) (a₂ * deriv x t) t := by
    simpa using (hx.hasDerivAt.const_mul a₂).add_const a₄
  have hdt_mom : HasDerivAt (fun s ↦ a₁ / (a₂ * x s + a₄))
      (-a₁ * (a₂ * deriv x t) / (a₂ * x t + a₄) ^ 2) t := by
    simpa [mul_comm, mul_assoc] using (hasDerivAt_const t a₁).fun_div hlin hdnz
  have hpos_lin : HasDerivAt (fun y ↦ a₂ * y + a₄) a₂ (x t) := by
    simpa using ((hasDerivAt_id' (x t)).const_mul a₂).add_const a₄
  have hpos : HasDerivAt (fun y ↦ autonomousNullLagrangian a₁ a₂ a₄ t (y, deriv x t))
      (-(a₁ * deriv x t) * a₂ / (a₂ * x t + a₄) ^ 2) (x t) := by
    simpa [autonomousNullLagrangian_apply, mul_comm, mul_assoc] using
      (hasDerivAt_const (x t) (a₁ * deriv x t)).fun_div hpos_lin hdnz
  rw [eulerLagrange_apply, hmom, hdt_mom.deriv, posDeriv_apply, hpos.deriv]
  ring

/-- For `1 ≤ n` and `a₂ ≠ 0`, any `C^n` curve `x` on `[a, b]` satisfying `a₂ * x t + a₄ ≠ 0`
along `[a, b]` is a stationary point of the action of `autonomousNullLagrangian a₁ a₂ a₄`. -/
theorem isActionStationary_autonomousNullLagrangian {n : WithTop ℕ∞} {a₁ a₂ a₄ : ℝ}
    {x : ℝ → ℝ} {a b : ℝ} (hn : 1 ≤ n) (ha₂ : a₂ ≠ 0)
    (hx : ∀ t ∈ uIcc a b, ContDiffAt ℝ n x t)
    (hdnz : ∀ t ∈ uIcc a b, a₂ * x t + a₄ ≠ 0) :
    TauCeti.IsActionStationary n (autonomousNullLagrangian a₁ a₂ a₄) x a b := by
  have hΦ : ∀ t ∈ uIcc a b,
      ContDiffAt ℝ 1 (Function.uncurry (autonomousGauge a₁ a₂ a₄)) (t, x t) := by
    intro t ht
    have hfun : Function.uncurry (autonomousGauge a₁ a₂ a₄) =
        fun p : ℝ × ℝ ↦ (a₁ / a₂) * Real.log (a₂ * p.2 + a₄) := by
      funext p
      rw [Function.uncurry_apply_pair, autonomousGauge_apply, Real.log_abs]
    rw [hfun]
    exact contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_snd).add contDiffAt_const
      |>.log (hdnz t ht))
  have hstat := isActionStationary_totalTimeDeriv hn hΦ hx
  let U : Set (ℝ × ℝ) := {p | a₂ * p.2 + a₄ ≠ 0}
  have hUo : IsOpen U :=
    isOpen_ne.preimage ((continuous_const.mul continuous_snd).add continuous_const)
  exact isActionStationary_of_eqOn_open hn hstat hUo (fun t ht ↦ hdnz t ht)
    fun t q v hq ↦ (totalTimeDeriv_autonomousGauge ha₂ hq).symm

/-- For `2 ≤ n ≤ ∞` and arbitrary `a₂ : ℝ`, any `C^n` curve `x` on `[a, b]` satisfying
`a₂ * x t + a₄ ≠ 0` along `[a, b]` is a stationary point of `autonomousNullLagrangian`. -/
theorem isActionStationary_autonomousNullLagrangian_of_two_le {n : WithTop ℕ∞} {a₁ a₂ a₄ : ℝ}
    {x : ℝ → ℝ} {a b : ℝ} (hn : 2 ≤ n) (hn' : n ≤ ∞)
    (hx : ∀ t ∈ uIcc a b, ContDiffAt ℝ n x t)
    (hdnz : ∀ t ∈ uIcc a b, a₂ * x t + a₄ ≠ 0) :
    TauCeti.IsActionStationary n (autonomousNullLagrangian a₁ a₂ a₄) x a b := by
  refine (isActionStationary_iff_eulerLagrange_eq_zero hn hn' hx fun t ht ↦ ?_).mpr
    fun t ht ↦ ?_
  · have hfun : Function.uncurry (autonomousNullLagrangian a₁ a₂ a₄) =
        fun p : ℝ × ℝ × ℝ ↦ (a₁ * p.2.2) / (a₂ * p.2.1 + a₄) := by
      funext p
      rfl
    rw [hfun]
    exact (contDiffAt_const.mul contDiffAt_snd.snd).div
      ((contDiffAt_const.mul contDiffAt_snd.fst).add contDiffAt_const) (hdnz t ht)
  · have ht' := uIoo_subset_uIcc_self ht
    have hxd : DifferentiableAt ℝ x t := ((hx t ht').of_le hn).differentiableAt two_ne_zero
    exact eulerLagrange_autonomousNullLagrangian hxd (hdnz t ht')

/-- On the domain `a₂ * q + a₄ ≠ 0`, the Jacobi energy function of `autonomousNullLagrangian`
vanishes. -/
theorem energyFunction_autonomousNullLagrangian {a₁ a₂ a₄ t q v : ℝ}
    (hdnz : a₂ * q + a₄ ≠ 0) :
    energyFunction (autonomousNullLagrangian a₁ a₂ a₄) t q v = 0 := by
  rw [energyFunction_apply, momentumDeriv_apply]
  have haff : HasDerivAt (fun u ↦ autonomousNullLagrangian a₁ a₂ a₄ t (q, u))
      (a₁ / (a₂ * q + a₄)) v := by
    have hraw :=
      ((hasDerivAt_id' v).const_mul a₁).fun_div (hasDerivAt_const v (a₂ * q + a₄)) hdnz
    refine hraw.congr_deriv ?_
    field_simp [hdnz]
    ring
  rw [haff.deriv, autonomousNullLagrangian_apply]
  field_simp [hdnz]
  ring

/-! ### Generalized gauge function and repaired null Lagrangian -/

/-- The partial position derivative of `generalizedGauge` equals `h₁ t / (h₂ t * q + h₄ t)`
where `h₂ t ≠ 0` and `h₂ t * q + h₄ t ≠ 0`. -/
theorem gaugePosDeriv_generalizedGauge {h₁ h₂ h₄ : ℝ → ℝ} {t q : ℝ}
    (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    gaugePosDeriv (generalizedGauge h₁ h₂ h₄) t q = h₁ t / (h₂ t * q + h₄ t) := by
  rw [gaugePosDeriv_apply]
  have hfun : (fun y ↦ generalizedGauge h₁ h₂ h₄ t y) =
      fun y ↦ (h₁ t / h₂ t) * Real.log (h₂ t * y + h₄ t) := by
    funext y
    rw [generalizedGauge_apply, Real.log_abs]
  have hlin : HasDerivAt (fun y ↦ h₂ t * y + h₄ t) (h₂ t) q := by
    simpa using ((hasDerivAt_id' q).const_mul (h₂ t)).add_const (h₄ t)
  have hderiv := (hlin.log hdnz).const_mul (h₁ t / h₂ t)
  rw [hfun, hderiv.deriv]
  field_simp

/-- The partial time derivative of `generalizedGauge` equals
`-generalizedGaugeEnergy h₁ h₂ h₄ t q 0` where `h₁, h₂, h₄` are differentiable at `t`,
`h₂ t ≠ 0`, and `h₂ t * q + h₄ t ≠ 0`. -/
theorem gaugeTimeDeriv_generalizedGauge {h₁ h₂ h₄ : ℝ → ℝ} {t q : ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) t q =
      -generalizedGaugeEnergy h₁ h₂ h₄ t q 0 := by
  rw [gaugeTimeDeriv_apply, generalizedGaugeEnergy_apply]
  have hfun : (fun s ↦ generalizedGauge h₁ h₂ h₄ s q) =
      fun s ↦ (h₁ s / h₂ s) * Real.log (h₂ s * q + h₄ s) := by
    funext s
    rw [generalizedGauge_apply, Real.log_abs]
  have hquot : HasDerivAt (fun s ↦ h₁ s / h₂ s)
      ((deriv h₁ t * h₂ t - h₁ t * deriv h₂ t) / h₂ t ^ 2) t :=
    hh₁.hasDerivAt.fun_div hh₂.hasDerivAt h₂nz
  have harg : HasDerivAt (fun s ↦ h₂ s * q + h₄ s) (deriv h₂ t * q + deriv h₄ t) t :=
    (hh₂.hasDerivAt.mul_const q).add hh₄.hasDerivAt
  have hprod := hquot.fun_mul (harg.log hdnz)
  rw [hfun, hprod.deriv, Real.log_abs]
  field_simp
  ring

/-- The total time derivative of `generalizedGauge` equals `generalizedNullLagrangian` where
`h₁, h₂, h₄` are differentiable at `t`, `h₂ t ≠ 0`, and `h₂ t * q + h₄ t ≠ 0`. -/
theorem totalTimeDeriv_generalizedGauge {h₁ h₂ h₄ : ℝ → ℝ} {t q v : ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    totalTimeDeriv (generalizedGauge h₁ h₂ h₄) t (q, v) =
      generalizedNullLagrangian h₁ h₂ h₄ t (q, v) := by
  rw [totalTimeDeriv_apply, gaugeTimeDeriv_generalizedGauge hh₁ hh₂ hh₄ h₂nz hdnz,
    gaugePosDeriv_generalizedGauge h₂nz hdnz, generalizedGaugeEnergy_apply,
    generalizedNullLagrangian_apply, Real.log_abs]
  field_simp
  ring

/-- Where `h₁ t ≠ 0`, `h₂ t ≠ 0`, and `h₂ t * q + h₄ t ≠ 0`, `generalizedGaugeEnergy` agrees with
the logarithmic-derivative form written in terms of `generalizedGauge`. -/
theorem generalizedGaugeEnergy_eq_phi {h₁ h₂ h₄ : ℝ → ℝ} {t q v : ℝ}
    (h₁nz : h₁ t ≠ 0) (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    generalizedGaugeEnergy h₁ h₂ h₄ t q v =
      -(deriv h₁ t / h₁ t - deriv h₂ t / h₂ t) * generalizedGauge h₁ h₂ h₄ t q -
        (h₁ t / h₂ t) * ((deriv h₂ t * q + deriv h₄ t) / (h₂ t * q + h₄ t)) := by
  rw [generalizedGaugeEnergy_apply, generalizedGauge_apply]
  field_simp [h₁nz, h₂nz, hdnz]

/-- Where `h₁, h₂, h₄` are `C^m` at `t`, `h₂ t ≠ 0`, and `h₂ t * q + h₄ t ≠ 0`, the uncurried
generalized gauge function is `C^m` at `(t, q)`. -/
theorem contDiffAt_generalizedGauge {m : ℕ∞ω} {h₁ h₂ h₄ : ℝ → ℝ} {t q : ℝ}
    (hh₁ : ContDiffAt ℝ m h₁ t) (hh₂ : ContDiffAt ℝ m h₂ t) (hh₄ : ContDiffAt ℝ m h₄ t)
    (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    ContDiffAt ℝ m (Function.uncurry (generalizedGauge h₁ h₂ h₄)) (t, q) := by
  have hfun : Function.uncurry (generalizedGauge h₁ h₂ h₄) =
      fun p : ℝ × ℝ ↦ (h₁ p.1 / h₂ p.1) * Real.log (h₂ p.1 * p.2 + h₄ p.1) := by
    funext p
    rw [Function.uncurry_apply_pair, generalizedGauge_apply, Real.log_abs]
  rw [hfun]
  have h₁' : ContDiffAt ℝ m (fun p : ℝ × ℝ ↦ h₁ p.1) (t, q) := hh₁.comp (t, q) contDiffAt_fst
  have h₂' : ContDiffAt ℝ m (fun p : ℝ × ℝ ↦ h₂ p.1) (t, q) := hh₂.comp (t, q) contDiffAt_fst
  have h₄' : ContDiffAt ℝ m (fun p : ℝ × ℝ ↦ h₄ p.1) (t, q) := hh₄.comp (t, q) contDiffAt_fst
  exact (h₁'.div h₂' h₂nz).mul (((h₂'.mul contDiffAt_snd).add h₄').log hdnz)

/-- Along a `C²` curve `x`, where `h₁, h₂, h₄` are `C²` at `t` with `h₂ t ≠ 0` and
`h₂ t * x t + h₄ t ≠ 0`, the Euler–Lagrange expression of `generalizedNullLagrangian h₁ h₂ h₄`
vanishes at `t`. -/
theorem eulerLagrange_generalizedNullLagrangian {h₁ h₂ h₄ x : ℝ → ℝ} {t : ℝ}
    (hh₁ : ContDiffAt ℝ 2 h₁ t) (hh₂ : ContDiffAt ℝ 2 h₂ t) (hh₄ : ContDiffAt ℝ 2 h₄ t)
    (hx : ContDiffAt ℝ 2 x t) (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * x t + h₄ t ≠ 0) :
    eulerLagrange (generalizedNullLagrangian h₁ h₂ h₄) x t = 0 := by
  have hΦ_cd : ContDiffAt ℝ 2 (Function.uncurry (generalizedGauge h₁ h₂ h₄)) (t, x t) :=
    contDiffAt_generalizedGauge hh₁ hh₂ hh₄ h₂nz hdnz
  have hEL_tot := eulerLagrange_totalTimeDeriv hΦ_cd hx
  have hnear : ∀ᶠ s in 𝓝 t,
      DifferentiableAt ℝ h₁ s ∧ DifferentiableAt ℝ h₂ s ∧ DifferentiableAt ℝ h₄ s ∧
        h₂ s ≠ 0 ∧ h₂ s * x s + h₄ s ≠ 0 := by
    have h₁n : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ h₁ s :=
      ((hh₁.of_le one_le_two).eventually (by simp)).mono fun s hs ↦ hs.differentiableAt one_ne_zero
    have h₂n : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ h₂ s :=
      ((hh₂.of_le one_le_two).eventually (by simp)).mono fun s hs ↦ hs.differentiableAt one_ne_zero
    have h₄n : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ h₄ s :=
      ((hh₄.of_le one_le_two).eventually (by simp)).mono fun s hs ↦ hs.differentiableAt one_ne_zero
    have h₂nz_n : ∀ᶠ s in 𝓝 t, h₂ s ≠ 0 := hh₂.continuousAt.eventually_ne h₂nz
    have hdnz_n : ∀ᶠ s in 𝓝 t, h₂ s * x s + h₄ s ≠ 0 :=
      ((hh₂.continuousAt.mul hx.continuousAt).add hh₄.continuousAt).eventually_ne hdnz
    exact h₁n.and (h₂n.and (h₄n.and (h₂nz_n.and hdnz_n)))
  have hmom_eq :
      (fun s ↦ momentumDeriv (generalizedNullLagrangian h₁ h₂ h₄) s (x s) (deriv x s)) =ᶠ[𝓝 t]
        fun s ↦ momentumDeriv (totalTimeDeriv (generalizedGauge h₁ h₂ h₄)) s (x s) (deriv x s) := by
    filter_upwards [hnear] with s ⟨hs₁, hs₂, hs₄, hs₂nz, hsdnz⟩
    simp only [momentumDeriv_apply]
    congr 1
    funext u
    exact (totalTimeDeriv_generalizedGauge hs₁ hs₂ hs₄ hs₂nz hsdnz).symm
  have hpos_eq :
      (fun y ↦ generalizedNullLagrangian h₁ h₂ h₄ t (y, deriv x t)) =ᶠ[𝓝 (x t)]
        fun y ↦ totalTimeDeriv (generalizedGauge h₁ h₂ h₄) t (y, deriv x t) := by
    have hy_nz : ∀ᶠ y in 𝓝 (x t), h₂ t * y + h₄ t ≠ 0 :=
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const).eventually_ne hdnz
    have hd₁ : DifferentiableAt ℝ h₁ t := hh₁.differentiableAt two_ne_zero
    have hd₂ : DifferentiableAt ℝ h₂ t := hh₂.differentiableAt two_ne_zero
    have hd₄ : DifferentiableAt ℝ h₄ t := hh₄.differentiableAt two_ne_zero
    filter_upwards [hy_nz] with y hy
    exact (totalTimeDeriv_generalizedGauge hd₁ hd₂ hd₄ h₂nz hy).symm
  rw [eulerLagrange_apply, hmom_eq.deriv_eq, posDeriv_apply, hpos_eq.deriv_eq,
    ← posDeriv_apply, ← eulerLagrange_apply, hEL_tot]

/-- For `1 ≤ n`, any `C^n` curve `x` on `[a, b]` along which `h₁, h₂, h₄` are `C²`, `h₂ t ≠ 0`,
and `h₂ t * x t + h₄ t ≠ 0` is a stationary point of the action of
`generalizedNullLagrangian h₁ h₂ h₄`. -/
theorem isActionStationary_generalizedNullLagrangian {n : WithTop ℕ∞} {h₁ h₂ h₄ x : ℝ → ℝ}
    {a b : ℝ} (hn : 1 ≤ n)
    (hh : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 h₁ t ∧ ContDiffAt ℝ 2 h₂ t ∧ ContDiffAt ℝ 2 h₄ t)
    (hx : ∀ t ∈ uIcc a b, ContDiffAt ℝ n x t)
    (hdnz : ∀ t ∈ uIcc a b, h₂ t ≠ 0 ∧ h₂ t * x t + h₄ t ≠ 0) :
    TauCeti.IsActionStationary n (generalizedNullLagrangian h₁ h₂ h₄) x a b := by
  have hΦ : ∀ t ∈ uIcc a b,
      ContDiffAt ℝ 1 (Function.uncurry (generalizedGauge h₁ h₂ h₄)) (t, x t) := by
    intro t ht
    obtain ⟨h₁t, h₂t, h₄t⟩ := hh t ht
    obtain ⟨h₂nz, hqnz⟩ := hdnz t ht
    exact contDiffAt_generalizedGauge (h₁t.of_le one_le_two) (h₂t.of_le one_le_two)
      (h₄t.of_le one_le_two) h₂nz hqnz
  have hstat := isActionStationary_totalTimeDeriv hn hΦ hx
  let U : Set (ℝ × ℝ) :=
    {p | ContDiffAt ℝ 1 h₁ p.1 ∧ ContDiffAt ℝ 1 h₂ p.1 ∧ ContDiffAt ℝ 1 h₄ p.1 ∧
      h₂ p.1 ≠ 0 ∧ h₂ p.1 * p.2 + h₄ p.1 ≠ 0}
  have hUo : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t, q⟩ ⟨ht₁, ht₂, ht₄, h₂nz, hqnz⟩
    have hn₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, q), ContDiffAt ℝ 1 h₁ p.1 :=
      continuousAt_fst.eventually (ht₁.eventually (by simp))
    have hn₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, q), ContDiffAt ℝ 1 h₂ p.1 :=
      continuousAt_fst.eventually (ht₂.eventually (by simp))
    have hn₄ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, q), ContDiffAt ℝ 1 h₄ p.1 :=
      continuousAt_fst.eventually (ht₄.eventually (by simp))
    have hnz₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, q), h₂ p.1 ≠ 0 :=
      (ht₂.continuousAt.comp continuousAt_fst).eventually_ne h₂nz
    have hnzq : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, q), h₂ p.1 * p.2 + h₄ p.1 ≠ 0 :=
      (((ht₂.continuousAt.comp continuousAt_fst).mul continuousAt_snd).add
        (ht₄.continuousAt.comp continuousAt_fst)).eventually_ne hqnz
    exact hn₁.and (hn₂.and (hn₄.and (hnz₂.and hnzq)))
  refine isActionStationary_of_eqOn_open hn hstat hUo (fun t ht ↦ ?_) (fun t q v hp ↦ ?_)
  · obtain ⟨h₁t, h₂t, h₄t⟩ := hh t ht
    obtain ⟨h₂nz, hqnz⟩ := hdnz t ht
    exact ⟨h₁t.of_le one_le_two, h₂t.of_le one_le_two, h₄t.of_le one_le_two, h₂nz, hqnz⟩
  · obtain ⟨ht₁, ht₂, ht₄, h₂nz, hqnz⟩ := hp
    exact (totalTimeDeriv_generalizedGauge (ht₁.differentiableAt one_ne_zero)
      (ht₂.differentiableAt one_ne_zero) (ht₄.differentiableAt one_ne_zero) h₂nz hqnz).symm

/-- The Jacobi energy function of `generalizedNullLagrangian` equals `generalizedGaugeEnergy`
where `h₁, h₂, h₄` are differentiable at `t`, `h₂ t ≠ 0`, and `h₂ t * q + h₄ t ≠ 0`. -/
theorem energyFunction_generalizedNullLagrangian {h₁ h₂ h₄ : ℝ → ℝ} {t q v : ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    energyFunction (generalizedNullLagrangian h₁ h₂ h₄) t q v =
      generalizedGaugeEnergy h₁ h₂ h₄ t q v := by
  have hslice : (fun u ↦ generalizedNullLagrangian h₁ h₂ h₄ t (q, u)) =
      fun u ↦ totalTimeDeriv (generalizedGauge h₁ h₂ h₄) t (q, u) := by
    funext u
    exact (totalTimeDeriv_generalizedGauge hh₁ hh₂ hh₄ h₂nz hdnz).symm
  rw [energyFunction_apply, momentumDeriv_apply, hslice,
    (totalTimeDeriv_generalizedGauge hh₁ hh₂ hh₄ h₂nz hdnz).symm,
    ← momentumDeriv_apply, ← energyFunction_apply, energyFunction_totalTimeDeriv,
    gaugeTimeDeriv_generalizedGauge hh₁ hh₂ hh₄ h₂nz hdnz]
  simp only [generalizedGaugeEnergy_apply, neg_neg]

/-- The Jacobi energy function of `generalizedNullLagrangian` equals
`-gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) t q` under the same differentiability and domain
conditions. -/
theorem energyFunction_generalizedNull_eq_neg_gaugeTimeDeriv {h₁ h₂ h₄ : ℝ → ℝ}
    {t q v : ℝ} (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t) (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    energyFunction (generalizedNullLagrangian h₁ h₂ h₄) t q v =
      -gaugeTimeDeriv (generalizedGauge h₁ h₂ h₄) t q := by
  rw [energyFunction_generalizedNullLagrangian hh₁ hh₂ hh₄ h₂nz hdnz,
    gaugeTimeDeriv_generalizedGauge hh₁ hh₂ hh₄ h₂nz hdnz]
  simp [generalizedGaugeEnergy_apply]

/-! ### Non-vacuity witness -/

/-- **Non-vacuity witness.** For $h_1(t) = t + 1$, $h_2(t) = t + 2$, $h_4(t) = t^2 + 1$, and
$x(t) = t$ on $[0, 1]$, all functions are smooth, the non-vanishing domain conditions hold on
$[0, 1]$, the Euler–Lagrange expression vanishes along $[0, 1]$, `x` is action-stationary of order
`2`, and `generalizedGaugeEnergy` is nonzero at `t = 1`. -/
theorem exists_generalizedNullLagrangian_witness :
    ∃ (h₁ h₂ h₄ x : ℝ → ℝ),
      ContDiff ℝ ⊤ h₁ ∧ ContDiff ℝ ⊤ h₂ ∧ ContDiff ℝ ⊤ h₄ ∧ ContDiff ℝ ⊤ x ∧
      (∀ t ∈ uIcc (0 : ℝ) 1, h₂ t ≠ 0 ∧ h₂ t * x t + h₄ t ≠ 0) ∧
      (∀ t ∈ uIcc (0 : ℝ) 1, eulerLagrange (generalizedNullLagrangian h₁ h₂ h₄) x t = 0) ∧
      TauCeti.IsActionStationary 2 (generalizedNullLagrangian h₁ h₂ h₄) x 0 1 ∧
      generalizedGaugeEnergy h₁ h₂ h₄ 1 (x 1) (deriv x 1) ≠ 0 := by
  let h₁ : ℝ → ℝ := fun t ↦ t + 1
  let h₂ : ℝ → ℝ := fun t ↦ t + 2
  let h₄ : ℝ → ℝ := fun t ↦ t ^ 2 + 1
  let x : ℝ → ℝ := fun t ↦ t
  have hh₁ : ContDiff ℝ ⊤ h₁ := by dsimp [h₁]; fun_prop
  have hh₂ : ContDiff ℝ ⊤ h₂ := by dsimp [h₂]; fun_prop
  have hh₄ : ContDiff ℝ ⊤ h₄ := by dsimp [h₄]; fun_prop
  have hx : ContDiff ℝ ⊤ x := by dsimp [x]; fun_prop
  have hdnz : ∀ t ∈ uIcc (0 : ℝ) 1, h₂ t ≠ 0 ∧ h₂ t * x t + h₄ t ≠ 0 := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    dsimp [h₂, h₄, x]
    constructor <;> nlinarith [ht.1, ht.2]
  have hd₁ : ∀ t, deriv h₁ t = 1 := fun t ↦ by simp [h₁]
  have hd₂ : ∀ t, deriv h₂ t = 1 := fun t ↦ by simp [h₂]
  have hd₄ : ∀ t, deriv h₄ t = 2 * t := fun t ↦ by simp [h₄]
  refine ⟨h₁, h₂, h₄, x, hh₁, hh₂, hh₄, hx, hdnz, ?_, ?_, ?_⟩
  · intro t ht
    exact eulerLagrange_generalizedNullLagrangian (hh₁.of_le (by norm_num)).contDiffAt
      (hh₂.of_le (by norm_num)).contDiffAt (hh₄.of_le (by norm_num)).contDiffAt
      (hx.of_le (by norm_num)).contDiffAt (hdnz t ht).1 (hdnz t ht).2
  · exact isActionStationary_generalizedNullLagrangian (by norm_num)
      (fun t _ ↦ ⟨(hh₁.of_le (by norm_num)).contDiffAt, (hh₂.of_le (by norm_num)).contDiffAt,
        (hh₄.of_le (by norm_num)).contDiffAt⟩)
      (fun t _ ↦ (hx.of_le (by norm_num)).contDiffAt) hdnz
  · rw [generalizedGaugeEnergy_apply, hd₁ 1, hd₂ 1, hd₄ 1]
    have hlog_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
    dsimp [h₁, h₂, h₄, x]
    norm_num
    linarith

/-! ### Discrepancy witnesses for the verbatim Section 3 formulas -/

/-- **Erratum witness for the written generalized null Lagrangian.** For the smooth functions
$h_1(t) = 2$, $h_2(t) = 1$, $h_4(t) = t$, and $x(t) = 1$ (with $h_2(t) \neq 0$ everywhere and
$h_2(1) x(1) + h_4(1) = 2 \neq 0$), `writtenGeneralizedNullLagrangian` differs from
`totalTimeDeriv (generalizedGauge h₁ h₂ h₄)` at `t = 1` and fails to satisfy the Euler–Lagrange
equation at `t = 1`. -/
theorem writtenGeneralizedNullLagrangian_erratum :
    ∃ (h₁ h₂ h₄ x : ℝ → ℝ),
      ContDiff ℝ ⊤ h₁ ∧ ContDiff ℝ ⊤ h₂ ∧ ContDiff ℝ ⊤ h₄ ∧ ContDiff ℝ ⊤ x ∧
      (∀ t, h₂ t ≠ 0) ∧ h₂ 1 * x 1 + h₄ 1 ≠ 0 ∧
      writtenGeneralizedNullLagrangian h₁ h₂ h₄ 1 (x 1, deriv x 1) ≠
        totalTimeDeriv (generalizedGauge h₁ h₂ h₄) 1 (x 1, deriv x 1) ∧
      eulerLagrange (writtenGeneralizedNullLagrangian h₁ h₂ h₄) x 1 ≠ 0 := by
  let h₁ : ℝ → ℝ := fun _ ↦ 2
  let h₂ : ℝ → ℝ := fun _ ↦ 1
  let h₄ : ℝ → ℝ := fun t ↦ t
  let x : ℝ → ℝ := fun _ ↦ 1
  have hh₁ : ContDiff ℝ ⊤ h₁ := contDiff_const
  have hh₂ : ContDiff ℝ ⊤ h₂ := contDiff_const
  have hh₄ : ContDiff ℝ ⊤ h₄ := contDiff_id
  have hx : ContDiff ℝ ⊤ x := contDiff_const
  refine ⟨h₁, h₂, h₄, x, hh₁, hh₂, hh₄, hx, fun _ ↦ one_ne_zero, by norm_num [h₂, x, h₄], ?_, ?_⟩
  · rw [totalTimeDeriv_generalizedGauge (hh₁.contDiffAt.differentiableAt (by simp))
      (hh₂.contDiffAt.differentiableAt (by simp)) (hh₄.contDiffAt.differentiableAt (by simp))
      one_ne_zero (by norm_num [h₂, x, h₄])]
    simp [h₁, h₂, h₄, x]
    norm_num
  · have hmom : (fun s ↦ momentumDeriv (writtenGeneralizedNullLagrangian h₁ h₂ h₄) s
        (x s) (deriv x s)) = fun s ↦ 2 / (1 + s) := by
      funext s
      rw [momentumDeriv_apply]
      have hfun : (fun u ↦ writtenGeneralizedNullLagrangian h₁ h₂ h₄ s (x s, u)) =
          fun u ↦ (2 * u + 1) / (1 + s) := by
        funext u
        simp [h₁, h₂, h₄, x]
      have haff : HasDerivAt (fun u ↦ (2 * u + 1) / (1 + s)) (2 / (1 + s)) (deriv x s) := by
        have hnum : HasDerivAt (fun u ↦ 2 * u + 1) 2 (deriv x s) := by
          simpa using ((hasDerivAt_id' (deriv x s)).const_mul 2).add_const 1
        exact hnum.div_const (1 + s)
      rw [hfun, haff.deriv]
    have hdt_mom : HasDerivAt (fun s ↦ 2 / (1 + s)) (-2 / (1 + 1 : ℝ) ^ 2) 1 := by
      have hden : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 1 := by
        simpa using (hasDerivAt_id' (1 : ℝ)).const_add 1
      simpa using (hasDerivAt_const (1 : ℝ) 2).fun_div hden (by norm_num)
    have hpos_fun : (fun y ↦ writtenGeneralizedNullLagrangian h₁ h₂ h₄ 1 (y, deriv x 1)) =
        fun y ↦ 1 / (y + 1) := by
      funext y
      simp [h₁, h₂, h₄, x]
    have hpos : HasDerivAt (fun y ↦ 1 / (y + 1)) (-1 / ((1 : ℝ) + 1) ^ 2) (x 1) := by
      have hden : HasDerivAt (fun y : ℝ ↦ y + 1) 1 (x 1) := by
        simpa using (hasDerivAt_id' (x 1)).add_const 1
      have hraw := (hasDerivAt_const (x 1) 1).fun_div hden (by norm_num [x])
      refine hraw.congr_deriv ?_
      norm_num [x]
    rw [eulerLagrange_apply, hmom, hdt_mom.deriv, posDeriv_apply, hpos_fun, hpos.deriv]
    norm_num

/-- Where `h₁, h₂, h₄` are differentiable at `t`, `h₁ t ≠ 0`, `h₂ t ≠ 0`, and
`h₂ t * q + h₄ t ≠ 0`, `writtenGeneralizedGaugeEnergy h₁ h₂ h₄ t q v` equals
`-generalizedNullLagrangian h₁ h₂ h₄ t (q, v)`. -/
theorem writtenGeneralizedGaugeEnergy_eq_neg_null {h₁ h₂ h₄ : ℝ → ℝ} {t q v : ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ t) (hh₂ : DifferentiableAt ℝ h₂ t)
    (hh₄ : DifferentiableAt ℝ h₄ t)
    (h₁nz : h₁ t ≠ 0) (h₂nz : h₂ t ≠ 0) (hdnz : h₂ t * q + h₄ t ≠ 0) :
    writtenGeneralizedGaugeEnergy h₁ h₂ h₄ t q v =
      -generalizedNullLagrangian h₁ h₂ h₄ t (q, v) := by
  rw [← totalTimeDeriv_generalizedGauge hh₁ hh₂ hh₄ h₂nz hdnz, totalTimeDeriv_apply,
    gaugeTimeDeriv_generalizedGauge hh₁ hh₂ hh₄ h₂nz hdnz,
    gaugePosDeriv_generalizedGauge h₂nz hdnz, neg_add, neg_neg,
    generalizedGaugeEnergy_eq_phi h₁nz h₂nz hdnz (v := 0), writtenGeneralizedGaugeEnergy_apply]
  field_simp
  ring

/-- **Erratum witness for the written generalized energy function.** For the smooth functions
$h_1(t) = 1$, $h_2(t) = 1$, $h_4(t) = 0$, and $x(t) = t$ (with $h_1, h_2, h_2 x + h_4$ nonzero at
`t = 1`), `writtenGeneralizedGaugeEnergy` evaluates to `-1` whereas the Jacobi energy function of
`generalizedNullLagrangian` evaluates to `0`. -/
theorem writtenGeneralizedGaugeEnergy_erratum :
    ∃ (h₁ h₂ h₄ x : ℝ → ℝ),
      ContDiff ℝ ⊤ h₁ ∧ ContDiff ℝ ⊤ h₂ ∧ ContDiff ℝ ⊤ h₄ ∧ ContDiff ℝ ⊤ x ∧
      h₁ 1 ≠ 0 ∧ h₂ 1 ≠ 0 ∧ h₂ 1 * x 1 + h₄ 1 ≠ 0 ∧
      writtenGeneralizedGaugeEnergy h₁ h₂ h₄ 1 (x 1) (deriv x 1) ≠
        energyFunction (generalizedNullLagrangian h₁ h₂ h₄) 1 (x 1) (deriv x 1) := by
  let h₁ : ℝ → ℝ := fun _ ↦ 1
  let h₂ : ℝ → ℝ := fun _ ↦ 1
  let h₄ : ℝ → ℝ := fun _ ↦ 0
  let x : ℝ → ℝ := fun t ↦ t
  have hh₁ : ContDiff ℝ ⊤ h₁ := contDiff_const
  have hh₂ : ContDiff ℝ ⊤ h₂ := contDiff_const
  have hh₄ : ContDiff ℝ ⊤ h₄ := contDiff_const
  have hx : ContDiff ℝ ⊤ x := contDiff_id
  refine ⟨h₁, h₂, h₄, x, hh₁, hh₂, hh₄, hx, one_ne_zero, one_ne_zero, by norm_num [h₂, x, h₄], ?_⟩
  rw [writtenGeneralizedGaugeEnergy_eq_neg_null (hh₁.contDiffAt.differentiableAt (by simp))
      (hh₂.contDiffAt.differentiableAt (by simp)) (hh₄.contDiffAt.differentiableAt (by simp))
      one_ne_zero one_ne_zero (by norm_num [h₂, x, h₄]),
    energyFunction_generalizedNullLagrangian (hh₁.contDiffAt.differentiableAt (by simp))
      (hh₂.contDiffAt.differentiableAt (by simp)) (hh₄.contDiffAt.differentiableAt (by simp))
      one_ne_zero (by norm_num [h₂, x, h₄])]
  simp [h₁, h₂, h₄, x]

end Papers.arxiv_2202_02447
