/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupam Das, Zdzislaw E. Musielak, "General
   Null Lagrangians and Their Novel Role in Classical Dynamics", arXiv:2203.04470 (v1),
   https://arxiv.org/abs/2203.04470, DOI: https://doi.org/10.1088/1402-4896/aca2fe. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04470.Composition

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Dissipative Systems with Time-Dependent Coefficients

This module formalizes dissipative second-order dynamical systems with time-dependent coefficients
via general null Lagrangians and composite Lagrangians:

1. **Operators and generating functions**:
   the time-dependent dissipative differential operator `timeDepDissipativeOp`, exponential
   generating function `timeDepGen`, anchored time antiderivative `timeAntideriv`, integral
   position coefficient `timeDepC`, and explicit `nullEOM_timeDep` (together with its
   specialization `nullEOM_timeDep_of_deriv_alpha_eq_zero` when `deriv α₁ t = 0`).
2. **Time-dependent null condition and quadratic-damping rigidity**:
   the integral-differential null condition `partialSnd_timeDepGen_eq_partialFst_iff`, global
   polynomial-coefficient rigidity `timeDep_nullCondition_forces_const_alpha`, the resulting
   algebraic dichotomy `timeDep_nullCondition_dichotomy`, and the pure quadratic-damping rigidity
   theorem `timeDep_quadDamping_forces_const_alpha`.
3. **Time-dependent damped harmonic oscillator (`α₁ = 0`)**:
   the null Lagrangian `timeDepDampedOscNullLagrangian`, its `genNullLagrangian` representation
   `timeDepDampedOscNullLagrangian_eq_genNullLagrangian`, explicit Euler–Lagrange formula
   `eulerLagrangeOp_timeDepDampedOscNullLagrangian`, nullity equivalence
   `isNullLagrangianOn_timeDepDampedOscNullLagrangian_iff`, total time derivative along `C²`
   trajectories `hasDerivAt_timeDepDampedOscNullLagrangian`, and composite Euler–Lagrange
   equivalence `eulerLagrangeOp_compLagrangian_timeDepDampedOscNull_eq_zero_iff`.
4. **Non-vacuity witnesses**:
   the constant-coefficient nonvanishing-damping witness
   `timeDep_constDampedOsc_nullCondition_witness` (verifying `timeDepC` and the integral null
   condition for any `β₀ ≠ 0` with integration constant `c₀ = β₀ / 2`) and the trajectory witness
   `timeDepDampedOscNull_witness` with genuinely non-constant time-dependent coefficients
   `β₁ t = 2 * t` and `γ₁ t = 1 + t ^ 2`.

## Main declarations

* `timeDepDissipativeOp`, `timeDepGen`, `contDiffOn_timeDepGen`, `timeAntideriv`,
  `hasDerivAt_half_timeAntideriv`, `timeDepC`, `partialFst_timeDepGen`, `partialSnd_timeDepGen`,
  `partialSnd_timeDepC`, `hasDerivAt_timeDepC_fst`, `partialFst_mul_timeDepC`, `nullEOM_timeDep`,
  `nullEOM_timeDep_of_deriv_alpha_eq_zero`: time-dependent operator, generating functions, partial
  derivatives, and `nullEOM` identities.
* `partialSnd_timeDepGen_eq_partialFst_iff`, `timeDep_nullCondition_forces_const_alpha`,
  `timeDep_nullCondition_dichotomy`, `timeDep_quadDamping_forces_const_alpha`: time-dependent null
  condition, constancy of `α₁`, and branch dichotomy.
* `timeDepDampedOscNullLagrangian`, `contDiffAt_timeDepDampedOscNullLagrangian`,
  `timeDepDampedOscNullLagrangian_eq_genNullLagrangian`,
  `eulerLagrangeOp_timeDepDampedOscNullLagrangian`,
  `isNullLagrangianOn_timeDepDampedOscNullLagrangian_iff`, `hasDerivAt_timeDepJγ`,
  `hasDerivAt_timeDepDampedOscNullLagrangian`,
  `eulerLagrangeOp_compLagrangian_timeDepDampedOscNull_eq_zero_iff`: time-dependent damped harmonic
  oscillator null Lagrangian and equation of motion.
* `timeDep_constDampedOsc_nullCondition_witness`, `timeDepDampedOscNull_witness`: non-vacuity
  witnesses.

## Source correspondence

Read against `Paper_rd_zm_v20.tex` (`arXiv:2203.04470v1`,
Section 5.3, lines 791–884):

*  (lines 795–799): `timeDepDissipativeOp`.
* – (lines 805–823): `timeDepGen`, `contDiffOn_timeDepGen`,
  `timeAntideriv`, `hasDerivAt_half_timeAntideriv`, `timeDepC`, `nullEOM_timeDep` (recording the
  extra `2 * deriv α₁ t * q t * deriv q t` term present before imposing `deriv α₁ t = 0`),
  `nullEOM_timeDep_of_deriv_alpha_eq_zero`.
*  and prose dichotomy (lines 826–844, 876–884):
  `partialSnd_timeDepGen_eq_partialFst_iff`, `timeDep_nullCondition_forces_const_alpha`,
  `timeDep_nullCondition_dichotomy`, `timeDep_quadDamping_forces_const_alpha`,
  `timeDep_constDampedOsc_nullCondition_witness`.
* – (lines 846–874): `timeDepDampedOscNullLagrangian`,
  `timeDepDampedOscNullLagrangian_eq_genNullLagrangian`,
  `eulerLagrangeOp_timeDepDampedOscNullLagrangian`,
  `isNullLagrangianOn_timeDepDampedOscNullLagrangian_iff`, `hasDerivAt_timeDepJγ`,
  `hasDerivAt_timeDepDampedOscNullLagrangian`,
  `eulerLagrangeOp_compLagrangian_timeDepDampedOscNull_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_04470

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Time-Dependent Dissipative Systems -/

section TimeDependentDissipative

/-- Second-order time-dependent dissipative differential operator
`q''(t) + α₁(t) (q'(t))² + β₁(t) q'(t) + γ₁(t) q(t)`. -/
noncomputable def timeDepDissipativeOp (α₁ β₁ γ₁ : ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 2 q t + α₁ t * (deriv q t) ^ 2 + β₁ t * deriv q t + γ₁ t * q t

/-- Definitional unfolding of `timeDepDissipativeOp`. -/
theorem timeDepDissipativeOp_def (α₁ β₁ γ₁ : ℝ → ℝ) (q : ℝ → ℝ) :
    timeDepDissipativeOp α₁ β₁ γ₁ q = fun t ↦
      iteratedDeriv 2 q t + α₁ t * (deriv q t) ^ 2 + β₁ t * deriv q t + γ₁ t * q t := (rfl)

@[simp, grind =]
theorem timeDepDissipativeOp_apply (α₁ β₁ γ₁ : ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) :
    timeDepDissipativeOp α₁ β₁ γ₁ q t =
      iteratedDeriv 2 q t + α₁ t * (deriv q t) ^ 2 + β₁ t * deriv q t + γ₁ t * q t := (rfl)

/-- Time-dependent exponential generating function `B (x, t) = B₀ * exp(α₁(t) * x + Iβ(t))`. -/
noncomputable def timeDepGen (B₀ : ℝ) (α₁ Iβ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  B₀ * Real.exp (α₁ p.2 * p.1 + Iβ p.2)

/-- Definitional unfolding of `timeDepGen`. -/
theorem timeDepGen_def (B₀ : ℝ) (α₁ Iβ : ℝ → ℝ) (p : ℝ × ℝ) :
    timeDepGen B₀ α₁ Iβ p = B₀ * Real.exp (α₁ p.2 * p.1 + Iβ p.2) := (rfl)

@[simp, grind =]
theorem timeDepGen_apply (B₀ : ℝ) (α₁ Iβ : ℝ → ℝ) (x t : ℝ) :
    timeDepGen B₀ α₁ Iβ (x, t) = B₀ * Real.exp (α₁ t * x + Iβ t) := (rfl)

/-- Regularity (`C^n`) of `timeDepGen B₀ α₁ Iβ` on `(Set.univ : Set ℝ) ×ˢ J` when `α₁, Iβ` are
`C^n` on `J`. -/
theorem contDiffOn_timeDepGen {n : WithTop ℕ∞} {J : Set ℝ} (B₀ : ℝ) {α₁ Iβ : ℝ → ℝ}
    (hα₁ : ContDiffOn ℝ n α₁ J) (hIβ : ContDiffOn ℝ n Iβ J) :
    ContDiffOn ℝ n (timeDepGen B₀ α₁ Iβ) ((Set.univ : Set ℝ) ×ˢ J) := by
  have heq : timeDepGen B₀ α₁ Iβ = fun p : ℝ × ℝ ↦ B₀ * Real.exp (α₁ p.2 * p.1 + Iβ p.2) := rfl
  rw [heq]
  have hmaps : MapsTo Prod.snd ((Set.univ : Set ℝ) ×ˢ J) J := fun _ hp ↦ hp.2
  exact contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn
    (((hα₁.comp contDiffOn_snd hmaps).mul contDiffOn_fst).add
      (hIβ.comp contDiffOn_snd hmaps)))

/-- Anchored time antiderivative `t ↦ ∫ s in t₀..t, g s`, used to represent the half-damping
integral `Iβ t = (1 / 2) * timeAntideriv β₁ t₀ t`. -/
noncomputable def timeAntideriv (g : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  ∫ s in t₀..t, g s

/-- Definitional unfolding of `timeAntideriv`. -/
theorem timeAntideriv_def (g : ℝ → ℝ) (t₀ t : ℝ) :
    timeAntideriv g t₀ t = ∫ s in t₀..t, g s := (rfl)

@[simp, grind =]
theorem timeAntideriv_apply (g : ℝ → ℝ) (t₀ t : ℝ) :
    timeAntideriv g t₀ t = ∫ s in t₀..t, g s := (rfl)

private lemma hasDerivAt_integral_of_continuousOn {J : Set ℝ} (hJ : IsOpen J)
    (hJc : Convex ℝ J) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) {g : ℝ → ℝ}
    (hg : ContinuousOn g J) :
    HasDerivAt (fun s ↦ ∫ u in t₀..s, g u) (g t) t := by
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hg.continuousAt (hJ.mem_nhds ht))
  · exact (hg.mono (hJc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
  · exact hg.stronglyMeasurableAtFilter hJ t ht

private lemma contDiffOn_one_of_hasDerivAt {J : Set ℝ} (hJ : IsOpen J) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ J, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' J) :
    ContDiffOn ℝ 1 f J := by
  rw [contDiffOn_one_iff_derivWithin hJ.uniqueDiffOn]
  refine ⟨fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt, ?_⟩
  exact hf'.congr fun t ht ↦ by rw [derivWithin_of_isOpen hJ ht, (hf t ht).deriv]

/-- Derivative of `(1 / 2) * timeAntideriv β₁ t₀` on an open convex interval `J` containing
`t₀` when `β₁` is continuous on `J`. -/
theorem hasDerivAt_half_timeAntideriv {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) {β₁ : ℝ → ℝ} (hβ₁ : ContinuousOn β₁ J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s ↦ (1 / 2) * timeAntideriv β₁ t₀ s) ((1 / 2) * β₁ t) t := by
  simp_rw [timeAntideriv_def]
  exact (hasDerivAt_integral_of_continuousOn hJ hJc ht₀ ht hβ₁).const_mul (1 / 2)

/-- Time-dependent coefficient
`C (x, t) = B₀ * (c₀ + ∫ s in t₀..t, γ₁(s) * exp(α₁(s) * x + Iβ(s)))`, where `c₀` is a scalar
integration constant for the indefinite time integral anchored at `t₀`. -/
noncomputable def timeDepC (B₀ : ℝ) (α₁ γ₁ Iβ : ℝ → ℝ) (t₀ c₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  B₀ * (c₀ + ∫ s in t₀..p.2, γ₁ s * Real.exp (α₁ s * p.1 + Iβ s))

/-- Definitional unfolding of `timeDepC`. -/
theorem timeDepC_def (B₀ : ℝ) (α₁ γ₁ Iβ : ℝ → ℝ) (t₀ c₀ : ℝ) (p : ℝ × ℝ) :
    timeDepC B₀ α₁ γ₁ Iβ t₀ c₀ p =
      B₀ * (c₀ + ∫ s in t₀..p.2, γ₁ s * Real.exp (α₁ s * p.1 + Iβ s)) := (rfl)

@[simp, grind =]
theorem timeDepC_apply (B₀ : ℝ) (α₁ γ₁ Iβ : ℝ → ℝ) (t₀ c₀ x t : ℝ) :
    timeDepC B₀ α₁ γ₁ Iβ t₀ c₀ (x, t) =
      B₀ * (c₀ + ∫ s in t₀..t, γ₁ s * Real.exp (α₁ s * x + Iβ s)) := (rfl)

private lemma hasDerivAt_exp_lin_fst (c a b x : ℝ) :
    HasDerivAt (fun y ↦ c * Real.exp (a * y + b)) (a * (c * Real.exp (a * x + b))) x := by
  have harg : HasDerivAt (fun y ↦ a * y + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  convert (harg.exp).const_mul c using 1
  ring

/-- Spatial partial derivative of `timeDepGen`. -/
@[simp, grind =]
theorem partialFst_timeDepGen (B₀ : ℝ) (α₁ Iβ : ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (timeDepGen B₀ α₁ Iβ) p = α₁ p.2 * timeDepGen B₀ α₁ Iβ p := by
  rw [partialFst_def]
  exact (hasDerivAt_exp_lin_fst B₀ (α₁ p.2) (Iβ p.2) p.1).deriv

/-- Time partial derivative of `timeDepGen` when `α₁` is differentiable at `p.2` and `Iβ` has
derivative `b` at `p.2`. -/
theorem partialSnd_timeDepGen {B₀ : ℝ} {α₁ Iβ : ℝ → ℝ} {p : ℝ × ℝ} {b : ℝ}
    (hα₁ : DifferentiableAt ℝ α₁ p.2) (hIβ : HasDerivAt Iβ b p.2) :
    partialSnd (timeDepGen B₀ α₁ Iβ) p =
      (deriv α₁ p.2 * p.1 + b) * timeDepGen B₀ α₁ Iβ p := by
  rw [partialSnd_def]
  simp_rw [timeDepGen_apply]
  have harg : HasDerivAt (fun s ↦ α₁ s * p.1 + Iβ s) (deriv α₁ p.2 * p.1 + b) p.2 :=
    (hα₁.hasDerivAt.mul_const p.1).add hIβ
  rw [((harg.exp).const_mul B₀).deriv, timeDepGen_def]
  ring

/-- Time partial derivative of `timeDepC` via the fundamental theorem of calculus on an open
convex interval `J` containing `t₀`. -/
theorem partialSnd_timeDepC {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) {t₀ : ℝ}
    (ht₀ : t₀ ∈ J) (B₀ c₀ : ℝ) {α₁ γ₁ Iβ : ℝ → ℝ} (hα₁ : ContinuousOn α₁ J)
    (hγ₁ : ContinuousOn γ₁ J) (hIβ : ContinuousOn Iβ J) {p : ℝ × ℝ} (hp : p.2 ∈ J) :
    partialSnd (timeDepC B₀ α₁ γ₁ Iβ t₀ c₀) p = γ₁ p.2 * timeDepGen B₀ α₁ Iβ p := by
  rw [partialSnd_def]
  simp_rw [timeDepC_apply]
  have hcont : ContinuousOn (fun s ↦ γ₁ s * Real.exp (α₁ s * p.1 + Iβ s)) J :=
    hγ₁.mul (Real.continuous_exp.comp_continuousOn ((hα₁.mul continuousOn_const).add hIβ))
  have hd : HasDerivAt (fun s ↦ c₀ + ∫ u in t₀..s, γ₁ u * Real.exp (α₁ u * p.1 + Iβ u))
      (γ₁ p.2 * Real.exp (α₁ p.2 * p.1 + Iβ p.2)) p.2 := by
    simpa using (hasDerivAt_integral_of_continuousOn hJ hJc ht₀ hp hcont).const_add c₀
  rw [(hd.const_mul B₀).deriv, timeDepGen_def]
  ring

/-- Spatial derivative of `timeDepC` via parametric differentiation under the interval integral on
`Set.univ ×ˢ J`. -/
theorem hasDerivAt_timeDepC_fst {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) {t₀ : ℝ}
    (ht₀ : t₀ ∈ J) (B₀ c₀ : ℝ) {α₁ γ₁ Iβ : ℝ → ℝ} (hα₁ : ContDiffOn ℝ 1 α₁ J)
    (hγ₁ : ContDiffOn ℝ 1 γ₁ J) (hIβ : ContDiffOn ℝ 1 Iβ J) (x : ℝ) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun y ↦ timeDepC B₀ α₁ γ₁ Iβ t₀ c₀ (y, t))
      (B₀ * ∫ s in t₀..t, α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s)) x := by
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ J
  have hU : IsOpen U := isOpen_univ.prod hJ
  let G : ℝ × ℝ → ℝ := fun q ↦ γ₁ q.2 * Real.exp (α₁ q.2 * q.1 + Iβ q.2)
  have hmaps : MapsTo Prod.snd U J := fun _ hp ↦ hp.2
  have hG : ContDiffOn ℝ 1 G U :=
    (hγ₁.comp contDiffOn_snd hmaps).mul (Real.contDiff_exp.comp_contDiffOn
      (((hα₁.comp contDiffOn_snd hmaps).mul contDiffOn_fst).add
        (hIβ.comp contDiffOn_snd hmaps)))
  have hsub : ({x} : Set ℝ) ×ˢ Set.uIcc t₀ t ⊆ U :=
    fun _ hq ↦ ⟨mem_univ _, hJc.ordConnected.uIcc_subset ht₀ ht hq.2⟩
  have hd := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU hG hsub).2
  have hint_eq : (∫ s in t₀..t, fderiv ℝ G (x, s) (1, 0)) =
      ∫ s in t₀..t, α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hmem : (x, s) ∈ U := ⟨mem_univ x, hJc.ordConnected.uIcc_subset ht₀ ht hs⟩
    rw [← hG.partialFst_eq_fderiv hU le_rfl hmem, partialFst_def]
    have hslice := hasDerivAt_exp_lin_fst (γ₁ s) (α₁ s) (Iβ s) x
    rw [hslice.deriv]
    ring
  rw [hint_eq] at hd
  have hd' : HasDerivAt (fun y ↦ c₀ + ∫ s in t₀..t, γ₁ s * Real.exp (α₁ s * y + Iβ s))
      (∫ s in t₀..t, α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s)) x := by
    simpa using hd.const_add c₀
  exact hd'.const_mul B₀

/-- Spatial partial derivative of `p ↦ p.1 * timeDepC B₀ α₁ γ₁ Iβ t₀ c₀ p` on `Set.univ ×ˢ J`. -/
theorem partialFst_mul_timeDepC {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) {t₀ : ℝ}
    (ht₀ : t₀ ∈ J) (B₀ c₀ : ℝ) {α₁ γ₁ Iβ : ℝ → ℝ} (hα₁ : ContDiffOn ℝ 1 α₁ J)
    (hγ₁ : ContDiffOn ℝ 1 γ₁ J) (hIβ : ContDiffOn ℝ 1 Iβ J) (x : ℝ) {t : ℝ} (ht : t ∈ J) :
    partialFst (fun p ↦ p.1 * timeDepC B₀ α₁ γ₁ Iβ t₀ c₀ p) (x, t) =
      B₀ * (c₀ + (∫ s in t₀..t, γ₁ s * Real.exp (α₁ s * x + Iβ s)) +
        x * ∫ s in t₀..t, α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s)) := by
  have hd := hasDerivAt_timeDepC_fst hJ hJc ht₀ B₀ c₀ hα₁ hγ₁ hIβ x ht
  rw [partialFst_mul_fst hd.differentiableAt, partialFst_def, hd.deriv, timeDepC_apply]
  ring

/-- Explicit `nullEOM` formula for the time-dependent generating pair `(timeDepGen, timeDepC)`:
on an open convex interval `J` containing `t₀`, `nullEOM` equals
`timeDepGen B₀ α₁ Iβ (q t, t) * (timeDepDissipativeOp α₁ β₁ γ₁ q t + 2 * deriv α₁ t * q t *
deriv q t)`. -/
theorem nullEOM_timeDep {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) {t₀ : ℝ}
    (ht₀ : t₀ ∈ J) (B₀ c₀ : ℝ) {α₁ β₁ γ₁ Iβ : ℝ → ℝ} (hα₁ : ContDiffOn ℝ 1 α₁ J)
    (hγ₁ : ContinuousOn γ₁ J) (hIβ : ∀ t ∈ J, HasDerivAt Iβ ((1 / 2) * β₁ t) t)
    {q : ℝ → ℝ} {t : ℝ} (ht : t ∈ J) :
    nullEOM (timeDepGen B₀ α₁ Iβ) (timeDepC B₀ α₁ γ₁ Iβ t₀ c₀) (fun _ ↦ 0) q t =
      timeDepGen B₀ α₁ Iβ (q t, t) *
        (timeDepDissipativeOp α₁ β₁ γ₁ q t + 2 * deriv α₁ t * q t * deriv q t) := by
  have hα_diff : DifferentiableAt ℝ α₁ t :=
    (hα₁.differentiableOn one_ne_zero t ht).differentiableAt (hJ.mem_nhds ht)
  have hIβ_cont : ContinuousOn Iβ J := fun s hs ↦ (hIβ s hs).continuousAt.continuousWithinAt
  rw [nullEOM_apply, partialFst_timeDepGen, partialSnd_timeDepGen hα_diff (hIβ t ht),
    partialSnd_timeDepC hJ hJc ht₀ B₀ c₀ hα₁.continuousOn hγ₁ hIβ_cont ht, deriv_const,
    timeDepDissipativeOp_apply]
  ring

/-- When `deriv α₁ t = 0`, `nullEOM_timeDep` reduces cleanly to
`timeDepGen B₀ α₁ Iβ (q t, t) * timeDepDissipativeOp α₁ β₁ γ₁ q t`. -/
theorem nullEOM_timeDep_of_deriv_alpha_eq_zero {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (B₀ c₀ : ℝ) {α₁ β₁ γ₁ Iβ : ℝ → ℝ} (hα₁ : ContDiffOn ℝ 1 α₁ J)
    (hγ₁ : ContinuousOn γ₁ J) (hIβ : ∀ t ∈ J, HasDerivAt Iβ ((1 / 2) * β₁ t) t)
    {q : ℝ → ℝ} {t : ℝ} (ht : t ∈ J) (hα₀ : deriv α₁ t = 0) :
    nullEOM (timeDepGen B₀ α₁ Iβ) (timeDepC B₀ α₁ γ₁ Iβ t₀ c₀) (fun _ ↦ 0) q t =
      timeDepGen B₀ α₁ Iβ (q t, t) * timeDepDissipativeOp α₁ β₁ γ₁ q t := by
  rw [nullEOM_timeDep hJ hJc ht₀ B₀ c₀ hα₁ hγ₁ hIβ ht, hα₀]
  ring

/-- Time-dependent null condition on an open convex interval `J` containing `t₀` when `B₀ ≠ 0`:
`partialSnd (timeDepGen B₀ α₁ Iβ) (x, t) = partialFst (fun p ↦ p.1 * timeDepC B₀ α₁ γ₁ Iβ t₀ c₀ p)
(x, t)` holds if and only if `(deriv α₁ t * x + (1 / 2) * β₁ t) * Real.exp (α₁ t * x + Iβ t)`
equals `c₀ + (∫ s in t₀..t, γ₁ s * Real.exp (α₁ s * x + Iβ s)) +
x * ∫ s in t₀..t, α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s)`. -/
theorem partialSnd_timeDepGen_eq_partialFst_iff {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) {B₀ : ℝ} (hB₀ : B₀ ≠ 0) (c₀ : ℝ) {α₁ β₁ γ₁ Iβ : ℝ → ℝ}
    (hα₁ : ContDiffOn ℝ 1 α₁ J) (hβ₁ : ContinuousOn β₁ J) (hγ₁ : ContDiffOn ℝ 1 γ₁ J)
    (hIβ : ∀ t ∈ J, HasDerivAt Iβ ((1 / 2) * β₁ t) t) (x : ℝ) {t : ℝ} (ht : t ∈ J) :
    partialSnd (timeDepGen B₀ α₁ Iβ) (x, t) =
        partialFst (fun p ↦ p.1 * timeDepC B₀ α₁ γ₁ Iβ t₀ c₀ p) (x, t) ↔
      (deriv α₁ t * x + (1 / 2) * β₁ t) * Real.exp (α₁ t * x + Iβ t) =
        c₀ + (∫ s in t₀..t, γ₁ s * Real.exp (α₁ s * x + Iβ s)) +
          x * ∫ s in t₀..t, α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s) := by
  have hIβ_cd : ContDiffOn ℝ 1 Iβ J :=
    contDiffOn_one_of_hasDerivAt hJ hIβ (continuousOn_const.mul hβ₁)
  have hα_diff : DifferentiableAt ℝ α₁ t :=
    (hα₁.differentiableOn one_ne_zero t ht).differentiableAt (hJ.mem_nhds ht)
  rw [partialSnd_timeDepGen hα_diff (hIβ t ht), timeDepGen_apply,
    partialFst_mul_timeDepC hJ hJc ht₀ B₀ c₀ hα₁ hγ₁ hIβ_cd x ht]
  constructor
  · intro h
    have hmul : B₀ * ((deriv α₁ t * x + (1 / 2) * β₁ t) * Real.exp (α₁ t * x + Iβ t)) =
        B₀ * (c₀ + (∫ s in t₀..t, γ₁ s * Real.exp (α₁ s * x + Iβ s)) +
          x * ∫ s in t₀..t, α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s)) := by
      linarith
    exact mul_left_cancel₀ hB₀ hmul
  · intro h
    calc
      (deriv α₁ t * x + 1 / 2 * β₁ t) * (B₀ * Real.exp (α₁ t * x + Iβ t))
          = B₀ * ((deriv α₁ t * x + 1 / 2 * β₁ t) * Real.exp (α₁ t * x + Iβ t)) := by ring
      _ = B₀ * (c₀ + (∫ s in t₀..t, γ₁ s * Real.exp (α₁ s * x + Iβ s)) +
            x * ∫ s in t₀..t, α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s)) := by rw [h]

/-- **Rigidity of time-dependent quadratic damping**: if the time-dependent null condition holds
for all `x : ℝ` and `t ∈ J` (for open convex `J` containing `t₀` and any scalar integration
constant `c₀`, with `α₁` `C²`, `β₁` `C¹`, and `γ₁` continuous), differentiating with respect to
`t` and comparing polynomial coefficients in `x` forces `deriv α₁ t = 0` (so `α₁` is constant on
`J`), `α₁ t * γ₁ t = 0`, and `(1 / 2) * deriv β₁ t + (1 / 4) * (β₁ t) ^ 2 = γ₁ t`. -/
theorem timeDep_nullCondition_forces_const_alpha {J : Set ℝ} (hJ : IsOpen J)
    (hJc : Convex ℝ J) {t₀ c₀ : ℝ} (ht₀ : t₀ ∈ J) {α₁ β₁ γ₁ Iβ : ℝ → ℝ}
    (hα₁ : ContDiffOn ℝ 2 α₁ J) (hβ₁ : ContDiffOn ℝ 1 β₁ J) (hγ₁ : ContinuousOn γ₁ J)
    (hIβ : ∀ t ∈ J, HasDerivAt Iβ ((1 / 2) * β₁ t) t)
    (hcond : ∀ x : ℝ, ∀ t ∈ J,
      (deriv α₁ t * x + (1 / 2) * β₁ t) * Real.exp (α₁ t * x + Iβ t) =
        c₀ + (∫ s in t₀..t, γ₁ s * Real.exp (α₁ s * x + Iβ s)) +
          x * ∫ s in t₀..t, α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s)) :
    (∀ t ∈ J, deriv α₁ t = 0 ∧ α₁ t * γ₁ t = 0 ∧
        (1 / 2) * deriv β₁ t + (1 / 4) * (β₁ t) ^ 2 = γ₁ t) ∧
      (∀ t₁ ∈ J, ∀ t₂ ∈ J, α₁ t₁ = α₁ t₂) := by
  have hIβ_cont : ContinuousOn Iβ J := fun s hs ↦ (hIβ s hs).continuousAt.continuousWithinAt
  have hα₁_cont : ContinuousOn α₁ J := hα₁.continuousOn
  have hpoly : ∀ x : ℝ, ∀ t ∈ J,
      deriv (deriv α₁) t * x + (1 / 2) * deriv β₁ t +
          (deriv α₁ t * x + (1 / 2) * β₁ t) ^ 2 =
        γ₁ t * (1 + α₁ t * x) := by
    intro x t ht
    have hα_at : ContDiffAt ℝ 2 α₁ t := hα₁.contDiffAt (hJ.mem_nhds ht)
    have hα_d1 : HasDerivAt α₁ (deriv α₁ t) t := (hα_at.differentiableAt two_ne_zero).hasDerivAt
    have hα_d2 : HasDerivAt (deriv α₁) (deriv (deriv α₁) t) t :=
      ((hα_at.derivWithin (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    have hβ_d1 : HasDerivAt β₁ (deriv β₁ t) t :=
      ((hβ₁.contDiffAt (hJ.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
    have hfac : HasDerivAt (fun s ↦ deriv α₁ s * x + (1 / 2) * β₁ s)
        (deriv (deriv α₁) t * x + (1 / 2) * deriv β₁ t) t :=
      (hα_d2.mul_const x).add (hβ_d1.const_mul (1 / 2))
    have hexp : HasDerivAt (fun s ↦ Real.exp (α₁ s * x + Iβ s))
        ((deriv α₁ t * x + (1 / 2) * β₁ t) * Real.exp (α₁ t * x + Iβ t)) t := by
      have harg : HasDerivAt (fun s ↦ α₁ s * x + Iβ s)
          (deriv α₁ t * x + (1 / 2) * β₁ t) t :=
        (hα_d1.mul_const x).add (hIβ t ht)
      convert harg.exp using 1
      ring
    have hLHS : HasDerivAt
        (fun s ↦ (deriv α₁ s * x + (1 / 2) * β₁ s) * Real.exp (α₁ s * x + Iβ s))
        ((deriv (deriv α₁) t * x + (1 / 2) * deriv β₁ t +
            (deriv α₁ t * x + (1 / 2) * β₁ t) ^ 2) * Real.exp (α₁ t * x + Iβ t)) t := by
      convert hfac.mul hexp using 1
      ring
    have h1_cont : ContinuousOn (fun s ↦ γ₁ s * Real.exp (α₁ s * x + Iβ s)) J :=
      hγ₁.mul (Real.continuous_exp.comp_continuousOn
        ((hα₁_cont.mul continuousOn_const).add hIβ_cont))
    have h2_cont : ContinuousOn (fun s ↦ α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s)) J :=
      (hα₁_cont.mul hγ₁).mul (Real.continuous_exp.comp_continuousOn
        ((hα₁_cont.mul continuousOn_const).add hIβ_cont))
    have hRHS : HasDerivAt
        (fun s ↦ c₀ + (∫ u in t₀..s, γ₁ u * Real.exp (α₁ u * x + Iβ u)) +
          x * ∫ u in t₀..s, α₁ u * γ₁ u * Real.exp (α₁ u * x + Iβ u))
        ((γ₁ t * (1 + α₁ t * x)) * Real.exp (α₁ t * x + Iβ t)) t := by
      have hi1 := (hasDerivAt_integral_of_continuousOn hJ hJc ht₀ ht h1_cont).const_add c₀
      have hi2 := (hasDerivAt_integral_of_continuousOn hJ hJc ht₀ ht h2_cont).const_mul x
      convert hi1.add hi2 using 1
      ring
    have hev : (fun s ↦ (deriv α₁ s * x + (1 / 2) * β₁ s) * Real.exp (α₁ s * x + Iβ s)) =ᶠ[𝓝 t]
        fun s ↦ c₀ + (∫ u in t₀..s, γ₁ u * Real.exp (α₁ u * x + Iβ u)) +
          x * ∫ u in t₀..s, α₁ u * γ₁ u * Real.exp (α₁ u * x + Iβ u) := by
      filter_upwards [hJ.mem_nhds ht] with s hs
      exact hcond x s hs
    have hd_eq : deriv
        (fun s ↦ (deriv α₁ s * x + (1 / 2) * β₁ s) * Real.exp (α₁ s * x + Iβ s)) t =
        deriv (fun s ↦ c₀ + (∫ u in t₀..s, γ₁ u * Real.exp (α₁ u * x + Iβ u)) +
          x * ∫ u in t₀..s, α₁ u * γ₁ u * Real.exp (α₁ u * x + Iβ u)) t := hev.deriv_eq
    rw [hLHS.deriv, hRHS.deriv] at hd_eq
    exact mul_right_cancel₀ (Real.exp_pos _).ne' hd_eq
  have hα_deriv_zero : ∀ t ∈ J, deriv α₁ t = 0 := fun t ht ↦ by
    have h0 := hpoly 0 t ht
    have h1 := hpoly 1 t ht
    have hm1 := hpoly (-1) t ht
    have hsq : (deriv α₁ t) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  have hpt : ∀ t ∈ J, deriv α₁ t = 0 ∧ α₁ t * γ₁ t = 0 ∧
      (1 / 2) * deriv β₁ t + (1 / 4) * (β₁ t) ^ 2 = γ₁ t := by
    intro t ht
    have hd1 : deriv α₁ t = 0 := hα_deriv_zero t ht
    have hd2 : deriv (deriv α₁) t = 0 := by
      have hev : deriv α₁ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hJ.mem_nhds ht] with s hs
        exact hα_deriv_zero s hs
      rw [hev.deriv_eq, deriv_const]
    have h0 := hpoly 0 t ht
    have h1 := hpoly 1 t ht
    rw [hd1, hd2] at h0 h1
    refine ⟨hd1, ?_, ?_⟩ <;> linarith
  refine ⟨hpt, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  exact hJ.is_const_of_deriv_eq_zero hJc.isPreconnected
    (hα₁.differentiableOn two_ne_zero) hα_deriv_zero ht₁ ht₂

/-- Dichotomy for the time-dependent null condition on an open convex interval `J` containing
`t₀` (for any scalar integration constant `c₀`): either `α₁ = 0` identically on `J`, or `α₁` is a
nonzero constant `α₀` on `J` and `β₁ = 0`, `γ₁ = 0` on `J`. -/
theorem timeDep_nullCondition_dichotomy {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    {t₀ c₀ : ℝ} (ht₀ : t₀ ∈ J) {α₁ β₁ γ₁ Iβ : ℝ → ℝ} (hα₁ : ContDiffOn ℝ 2 α₁ J)
    (hβ₁ : ContDiffOn ℝ 1 β₁ J) (hγ₁ : ContinuousOn γ₁ J)
    (hIβ : ∀ t ∈ J, HasDerivAt Iβ ((1 / 2) * β₁ t) t)
    (hcond : ∀ x : ℝ, ∀ t ∈ J,
      (deriv α₁ t * x + (1 / 2) * β₁ t) * Real.exp (α₁ t * x + Iβ t) =
        c₀ + (∫ s in t₀..t, γ₁ s * Real.exp (α₁ s * x + Iβ s)) +
          x * ∫ s in t₀..t, α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s)) :
    (∀ t ∈ J, α₁ t = 0) ∨
      (∃ α₀ : ℝ, α₀ ≠ 0 ∧ ∀ t ∈ J, α₁ t = α₀ ∧ β₁ t = 0 ∧ γ₁ t = 0) := by
  obtain ⟨hpt, hconst⟩ :=
    timeDep_nullCondition_forces_const_alpha hJ hJc ht₀ hα₁ hβ₁ hγ₁ hIβ hcond
  by_cases hzero : ∀ t ∈ J, α₁ t = 0
  · exact Or.inl hzero
  · push Not at hzero
    obtain ⟨t₁, ht₁, hne⟩ := hzero
    refine Or.inr ⟨α₁ t₁, hne, fun t ht ↦ ?_⟩
    have hα_eq : α₁ t = α₁ t₁ := hconst t ht t₁ ht₁
    have hγ_zero : ∀ s ∈ J, γ₁ s = 0 := fun s hs ↦ by
      have hprod := (hpt s hs).2.1
      rw [hconst s hs t₁ ht₁] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left hne
    have hsub : Set.uIcc t₀ t ⊆ J := hJc.ordConnected.uIcc_subset ht₀ ht
    have hint_zero : ∀ x : ℝ,
        (∫ s in t₀..t, γ₁ s * Real.exp (α₁ s * x + Iβ s)) = 0 ∧
          (∫ s in t₀..t, α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s)) = 0 := fun x ↦ by
      constructor
      · have hcongr : Set.EqOn (fun s ↦ γ₁ s * Real.exp (α₁ s * x + Iβ s)) (fun _ ↦ 0)
            (Set.uIcc t₀ t) := fun s hs ↦ by
          dsimp only; rw [hγ_zero s (hsub hs), zero_mul]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      · have hcongr : Set.EqOn (fun s ↦ α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s)) (fun _ ↦ 0)
            (Set.uIcc t₀ t) := fun s hs ↦ by
          dsimp only; rw [hγ_zero s (hsub hs), mul_zero, zero_mul]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    have hc0 := hcond 0 t ht
    rw [(hint_zero 0).1, (hint_zero 0).2, (hpt t ht).1] at hc0
    simp only [mul_zero, zero_add, add_zero] at hc0
    have hc1 := hcond 1 t ht
    rw [(hint_zero 1).1, (hint_zero 1).2, (hpt t ht).1, hα_eq] at hc1
    simp only [mul_one, zero_add, add_zero] at hc1
    have hdiff : (1 / 2) * β₁ t * (Real.exp (α₁ t₁) - 1) * Real.exp (Iβ t) = 0 := by
      rw [Real.exp_add] at hc1
      linarith
    have hexp_ne : Real.exp (α₁ t₁) - 1 ≠ 0 := by
      intro h
      exact hne (Real.exp_injective (by rw [Real.exp_zero]; linarith))
    have hβ_zero : β₁ t = 0 := by
      have h1 := (mul_eq_zero.mp hdiff).resolve_right (Real.exp_pos _).ne'
      have h2 := (mul_eq_zero.mp h1).resolve_right hexp_ne
      linarith
    exact ⟨hα_eq, hβ_zero, hγ_zero t ht⟩

/-- Quadratic-damping rigidity: when `β₁ = 0` and `γ₁ = 0` on an open convex interval `J`
containing `t₀`, the time-dependent null condition (with any scalar integration constant `c₀`)
immediately forces `deriv α₁ t = 0` for all `t ∈ J`, hence `α₁` is constant on `J`. -/
theorem timeDep_quadDamping_forces_const_alpha {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    {t₀ c₀ : ℝ} (ht₀ : t₀ ∈ J) {α₁ β₁ γ₁ Iβ : ℝ → ℝ} (hα₁ : DifferentiableOn ℝ α₁ J)
    (hβ₀ : ∀ t ∈ J, β₁ t = 0) (hγ₀ : ∀ t ∈ J, γ₁ t = 0)
    (hcond : ∀ x : ℝ, ∀ t ∈ J,
      (deriv α₁ t * x + (1 / 2) * β₁ t) * Real.exp (α₁ t * x + Iβ t) =
        c₀ + (∫ s in t₀..t, γ₁ s * Real.exp (α₁ s * x + Iβ s)) +
          x * ∫ s in t₀..t, α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s)) :
    (∀ t ∈ J, deriv α₁ t = 0) ∧ (∀ t₁ ∈ J, ∀ t₂ ∈ J, α₁ t₁ = α₁ t₂) := by
  have hderiv : ∀ t ∈ J, deriv α₁ t = 0 := fun t ht ↦ by
    have hsub : Set.uIcc t₀ t ⊆ J := hJc.ordConnected.uIcc_subset ht₀ ht
    have hint_zero : ∀ x : ℝ,
        (∫ s in t₀..t, γ₁ s * Real.exp (α₁ s * x + Iβ s)) = 0 ∧
          (∫ s in t₀..t, α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s)) = 0 := fun x ↦ by
      constructor
      · have hcongr : Set.EqOn (fun s ↦ γ₁ s * Real.exp (α₁ s * x + Iβ s)) (fun _ ↦ 0)
            (Set.uIcc t₀ t) := fun s hs ↦ by
          dsimp only; rw [hγ₀ s (hsub hs), zero_mul]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      · have hcongr : Set.EqOn (fun s ↦ α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s)) (fun _ ↦ 0)
            (Set.uIcc t₀ t) := fun s hs ↦ by
          dsimp only; rw [hγ₀ s (hsub hs), mul_zero, zero_mul]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    have hc0 := hcond 0 t ht
    rw [(hint_zero 0).1, (hint_zero 0).2, hβ₀ t ht] at hc0
    simp only [mul_zero, zero_mul, add_zero] at hc0
    have hc1 := hcond 1 t ht
    rw [(hint_zero 1).1, (hint_zero 1).2, hβ₀ t ht, ← hc0] at hc1
    simp only [mul_zero, mul_one, add_zero] at hc1
    exact (mul_eq_zero.mp hc1).resolve_right (Real.exp_pos _).ne'
  exact ⟨hderiv, fun t₁ ht₁ t₂ ht₂ ↦
    hJ.is_const_of_deriv_eq_zero hJc.isPreconnected hα₁ hderiv ht₁ ht₂⟩

/-- Null Lagrangian for the time-dependent damped harmonic oscillator:
`B₀ * (v * exp(Iβ t) + x * Jγ t)` for antiderivatives `Iβ, Jγ : ℝ → ℝ`. -/
noncomputable def timeDepDampedOscNullLagrangian (B₀ : ℝ) (Iβ Jγ : ℝ → ℝ) :
    ℝ × ℝ × ℝ → ℝ :=
  fun z ↦ B₀ * (z.2.2 * Real.exp (Iβ z.1) + z.2.1 * Jγ z.1)

/-- Definitional unfolding of `timeDepDampedOscNullLagrangian`. -/
theorem timeDepDampedOscNullLagrangian_def (B₀ : ℝ) (Iβ Jγ : ℝ → ℝ) (z : ℝ × ℝ × ℝ) :
    timeDepDampedOscNullLagrangian B₀ Iβ Jγ z =
      B₀ * (z.2.2 * Real.exp (Iβ z.1) + z.2.1 * Jγ z.1) := (rfl)

@[simp, grind =]
theorem timeDepDampedOscNullLagrangian_apply (B₀ : ℝ) (Iβ Jγ : ℝ → ℝ) (t x v : ℝ) :
    timeDepDampedOscNullLagrangian B₀ Iβ Jγ (t, x, v) =
      B₀ * (v * Real.exp (Iβ t) + x * Jγ t) := (rfl)

/-- Pointwise `C^n` regularity of `timeDepDampedOscNullLagrangian B₀ Iβ Jγ` at `(t, x, v)` when
`Iβ, Jγ` are `C^n` at `t`. -/
theorem contDiffAt_timeDepDampedOscNullLagrangian {n : WithTop ℕ∞} (B₀ : ℝ) {Iβ Jγ : ℝ → ℝ}
    {t x v : ℝ} (hIβ : ContDiffAt ℝ n Iβ t) (hJγ : ContDiffAt ℝ n Jγ t) :
    ContDiffAt ℝ n (timeDepDampedOscNullLagrangian B₀ Iβ Jγ) (t, x, v) := by
  have heq : timeDepDampedOscNullLagrangian B₀ Iβ Jγ =
      fun z : ℝ × ℝ × ℝ ↦ B₀ * (z.2.2 * Real.exp (Iβ z.1) + z.2.1 * Jγ z.1) := rfl
  rw [heq]
  have hIβ' : ContDiffAt ℝ n (fun z : ℝ × ℝ × ℝ ↦ Iβ z.1) (t, x, v) :=
    hIβ.comp (t, x, v) contDiffAt_fst
  have hJγ' : ContDiffAt ℝ n (fun z : ℝ × ℝ × ℝ ↦ Jγ z.1) (t, x, v) :=
    hJγ.comp (t, x, v) contDiffAt_fst
  have hv : ContDiffAt ℝ n (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (t, x, v) :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hx : ContDiffAt ℝ n (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (t, x, v) :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  exact contDiffAt_const.mul ((hv.mul hIβ'.exp).add (hx.mul hJγ'))

/-- Identification of `timeDepDampedOscNullLagrangian B₀ Iβ Jγ` with `genNullLagrangian`. -/
theorem timeDepDampedOscNullLagrangian_eq_genNullLagrangian (B₀ : ℝ) (Iβ Jγ : ℝ → ℝ) :
    timeDepDampedOscNullLagrangian B₀ Iβ Jγ =
      genNullLagrangian (fun p ↦ B₀ * Real.exp (Iβ p.2)) (fun p ↦ B₀ * Jγ p.2) (fun _ ↦ 0) := by
  ext ⟨t, x, v⟩
  rw [timeDepDampedOscNullLagrangian_apply, genNullLagrangian_apply]
  ring

/-- Explicit Euler–Lagrange operator on `timeDepDampedOscNullLagrangian B₀ Iβ Jγ` at `t` when
`HasDerivAt Iβ ((1 / 2) * β₁ t) t`. -/
theorem eulerLagrangeOp_timeDepDampedOscNullLagrangian (B₀ : ℝ) {β₁ Iβ Jγ q : ℝ → ℝ} {t : ℝ}
    (hIβ : HasDerivAt Iβ ((1 / 2) * β₁ t) t) :
    eulerLagrangeOp (timeDepDampedOscNullLagrangian B₀ Iβ Jγ) q t =
      B₀ * ((1 / 2) * β₁ t * Real.exp (Iβ t) - Jγ t) := by
  have hmom_fn :
      (fun s ↦ lagMom (timeDepDampedOscNullLagrangian B₀ Iβ Jγ) s (q s) (deriv q s)) =
        fun s ↦ B₀ * Real.exp (Iβ s) := by
    ext s
    rw [timeDepDampedOscNullLagrangian_eq_genNullLagrangian, lagMom_genNullLagrangian]
  have hmom_d : HasDerivAt (fun s ↦ B₀ * Real.exp (Iβ s))
      (B₀ * ((1 / 2) * β₁ t * Real.exp (Iβ t))) t := by
    convert hIβ.exp.const_mul B₀ using 1
    ring
  have hpos : lagPosDeriv (timeDepDampedOscNullLagrangian B₀ Iβ Jγ) t (q t) (deriv q t) =
      B₀ * Jγ t := by
    rw [lagPosDeriv_def]
    have hd : HasDerivAt (fun y ↦ B₀ * (deriv q t * Real.exp (Iβ t) + y * Jγ t))
        (B₀ * Jγ t) (q t) := by
      have hlin := ((hasDerivAt_id' (q t)).mul_const (Jγ t)).const_add
        (deriv q t * Real.exp (Iβ t))
      convert hlin.const_mul B₀ using 1
      ring
    exact hd.deriv
  rw [eulerLagrangeOp_def, hmom_fn, hmom_d.deriv, hpos]
  ring

/-- Characterization of `timeDepDampedOscNullLagrangian B₀ Iβ Jγ` as a null Lagrangian on
`{z | z.1 ∈ J}` when `B₀ ≠ 0`: nullity holds if and only if
`(1 / 2) * β₁ t * Real.exp (Iβ t) = Jγ t` for all `t ∈ J`. -/
theorem isNullLagrangianOn_timeDepDampedOscNullLagrangian_iff (J : Set ℝ) {B₀ : ℝ}
    (hB₀ : B₀ ≠ 0) {β₁ Iβ Jγ : ℝ → ℝ} (hIβ : ∀ t ∈ J, HasDerivAt Iβ ((1 / 2) * β₁ t) t) :
    IsNullLagrangianOn (timeDepDampedOscNullLagrangian B₀ Iβ Jγ) {z | z.1 ∈ J} ↔
      ∀ t ∈ J, (1 / 2) * β₁ t * Real.exp (Iβ t) = Jγ t := by
  constructor
  · intro hnull t ht
    have hel := hnull (fun _ ↦ (0 : ℝ)) t contDiffAt_const ht
    rw [eulerLagrangeOp_timeDepDampedOscNullLagrangian B₀ (hIβ t ht), mul_eq_zero] at hel
    exact sub_eq_zero.mp (hel.resolve_left hB₀)
  · intro hcompat q t _ ht
    rw [eulerLagrangeOp_timeDepDampedOscNullLagrangian B₀ (hIβ t ht), hcompat t ht, sub_self,
      mul_zero]

/-- Fundamental theorem of calculus helper for the `intervalIntegral` antiderivative
`t ↦ c₀ + ∫ s in t₀..t, γ₁ s * exp(Iβ s)`. -/
theorem hasDerivAt_timeDepJγ {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) {t₀ : ℝ}
    (ht₀ : t₀ ∈ J) (c₀ : ℝ) {γ₁ Iβ : ℝ → ℝ} (hγ₁ : ContinuousOn γ₁ J)
    (hIβ : ContinuousOn Iβ J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s ↦ c₀ + ∫ u in t₀..s, γ₁ u * Real.exp (Iβ u))
      (γ₁ t * Real.exp (Iβ t)) t := by
  have hcont : ContinuousOn (fun u ↦ γ₁ u * Real.exp (Iβ u)) J :=
    hγ₁.mul (Real.continuous_exp.comp_continuousOn hIβ)
  simpa using (hasDerivAt_integral_of_continuousOn hJ hJc ht₀ ht hcont).const_add c₀

private lemma hasDerivAt_second_of_contDiffAt {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) :
    HasDerivAt (deriv q) (iteratedDeriv 2 q t) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hq.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt

/-- Total time derivative of `timeDepDampedOscNullLagrangian B₀ Iβ Jγ` along a `C²` curve `q` at
`t` under the compatibility relation `(1 / 2) * β₁ t * Real.exp (Iβ t) = Jγ t`. -/
theorem hasDerivAt_timeDepDampedOscNullLagrangian (B₀ : ℝ) {β₁ γ₁ Iβ Jγ q : ℝ → ℝ} {t : ℝ}
    (hIβ : HasDerivAt Iβ ((1 / 2) * β₁ t) t)
    (hJγ : HasDerivAt Jγ (γ₁ t * Real.exp (Iβ t)) t)
    (hcompat : (1 / 2) * β₁ t * Real.exp (Iβ t) = Jγ t) (hq : ContDiffAt ℝ 2 q t) :
    HasDerivAt (fun s ↦ timeDepDampedOscNullLagrangian B₀ Iβ Jγ (s, q s, deriv q s))
      (B₀ * Real.exp (Iβ t) * timeDepDissipativeOp (fun _ ↦ 0) β₁ γ₁ q t) t := by
  have heq : (fun s ↦ timeDepDampedOscNullLagrangian B₀ Iβ Jγ (s, q s, deriv q s)) =
      fun s ↦ B₀ * (deriv q s * Real.exp (Iβ s) + q s * Jγ s) :=
    funext fun s ↦ timeDepDampedOscNullLagrangian_apply B₀ Iβ Jγ s (q s) (deriv q s)
  rw [heq]
  have hq1 : HasDerivAt q (deriv q t) t := (hq.differentiableAt two_ne_zero).hasDerivAt
  convert (((hasDerivAt_second_of_contDiffAt hq).mul hIβ.exp).add (hq1.mul hJγ)).const_mul B₀
    using 1
  rw [timeDepDissipativeOp_apply, ← hcompat]
  ring

/-- **Time-dependent damped harmonic oscillator equation from composite null Lagrangians**:
for `B₀ ≠ 0`, `C²` curve `q`, `C²` outer map `F` with nonvanishing second derivative at the
evaluated null Lagrangian, and compatible `C²` antiderivatives `Iβ, Jγ` on `J`, the
Euler–Lagrange equation of `compLagrangian F (timeDepDampedOscNullLagrangian B₀ Iβ Jγ)` at
`t ∈ J` is equivalent to `timeDepDissipativeOp (fun _ ↦ 0) β₁ γ₁ q t = 0`. -/
theorem eulerLagrangeOp_compLagrangian_timeDepDampedOscNull_eq_zero_iff {J : Set ℝ} {B₀ : ℝ}
    (hB₀ : B₀ ≠ 0) {β₁ γ₁ Iβ Jγ F q : ℝ → ℝ} {t : ℝ} (ht : t ∈ J)
    (hIβ_cd : ContDiffAt ℝ 2 Iβ t) (hJγ_cd : ContDiffAt ℝ 2 Jγ t)
    (hIβ : ∀ s ∈ J, HasDerivAt Iβ ((1 / 2) * β₁ s) s)
    (hJγ : HasDerivAt Jγ (γ₁ t * Real.exp (Iβ t)) t)
    (hcompat : ∀ s ∈ J, (1 / 2) * β₁ s * Real.exp (Iβ s) = Jγ s)
    (hq : ContDiffAt ℝ 2 q t)
    (hF : ContDiffAt ℝ 2 F (timeDepDampedOscNullLagrangian B₀ Iβ Jγ (t, q t, deriv q t)))
    (hF'' :
      iteratedDeriv 2 F (timeDepDampedOscNullLagrangian B₀ Iβ Jγ (t, q t, deriv q t)) ≠ 0) :
    eulerLagrangeOp (compLagrangian F (timeDepDampedOscNullLagrangian B₀ Iβ Jγ)) q t = 0 ↔
      timeDepDissipativeOp (fun _ ↦ 0) β₁ γ₁ q t = 0 := by
  have hnull : IsNullLagrangianOn (timeDepDampedOscNullLagrangian B₀ Iβ Jγ) {z | z.1 ∈ J} :=
    (isNullLagrangianOn_timeDepDampedOscNullLagrangian_iff J hB₀ hIβ).mpr hcompat
  have hL_cd : ContDiffAt ℝ 2 (timeDepDampedOscNullLagrangian B₀ Iβ Jγ) (t, q t, deriv q t) :=
    contDiffAt_timeDepDampedOscNullLagrangian B₀ hIβ_cd hJγ_cd
  have hmom : lagMom (timeDepDampedOscNullLagrangian B₀ Iβ Jγ) t (q t) (deriv q t) =
      B₀ * Real.exp (Iβ t) := by
    rw [timeDepDampedOscNullLagrangian_eq_genNullLagrangian, lagMom_genNullLagrangian]
  have hfac_ne : B₀ * Real.exp (Iβ t) ≠ 0 := mul_ne_zero hB₀ (Real.exp_pos _).ne'
  have hne : lagMom (timeDepDampedOscNullLagrangian B₀ Iβ Jγ) t (q t) (deriv q t) *
      iteratedDeriv 2 F (timeDepDampedOscNullLagrangian B₀ Iβ Jγ (t, q t, deriv q t)) ≠ 0 :=
    hmom ▸ mul_ne_zero hfac_ne hF''
  rw [eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero hq hL_cd hF hnull ht hne,
    (hasDerivAt_timeDepDampedOscNullLagrangian B₀ (hIβ t ht) hJγ (hcompat t ht) hq).deriv,
    mul_eq_zero, or_iff_right hfac_ne]

end TimeDependentDissipative

/-! ### 2. Non-Vacuity Witness -/

section Witnesses

private lemma iteratedDeriv_two_exp_ne_zero (y : ℝ) : iteratedDeriv 2 Real.exp y ≠ 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]
  exact (Real.exp_pos _).ne'

/-- Non-vacuity witness for `timeDepC` and `timeDep_nullCondition_forces_const_alpha` with
everywhere-nonvanishing damping `β₁ = fun _ ↦ β₀` (`β₀ ≠ 0`): for `α₁ = 0`, `β₁ = β₀`,
`γ₁ = β₀ ^ 2 / 4`, `Iβ t = (β₀ / 2) * t`, `t₀ = 0`, and integration constant `c₀ = β₀ / 2`,
both the integral null condition and the planar compatibility
`partialSnd (timeDepGen 1 α₁ Iβ) = partialFst (fun p ↦ p.1 * timeDepC 1 α₁ γ₁ Iβ 0 (β₀ / 2) p)`
hold globally on `ℝ²` while `∀ t : ℝ, β₁ t ≠ 0`. -/
theorem timeDep_constDampedOsc_nullCondition_witness {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) :
    let α₁ : ℝ → ℝ := fun _ ↦ 0
    let β₁ : ℝ → ℝ := fun _ ↦ β₀
    let γ₁ : ℝ → ℝ := fun _ ↦ β₀ ^ 2 / 4
    let Iβ : ℝ → ℝ := fun t ↦ (β₀ / 2) * t
    (∀ t : ℝ, β₁ t ≠ 0) ∧
      (∀ x t : ℝ,
        (deriv α₁ t * x + (1 / 2) * β₁ t) * Real.exp (α₁ t * x + Iβ t) =
          β₀ / 2 + (∫ s in (0 : ℝ)..t, γ₁ s * Real.exp (α₁ s * x + Iβ s)) +
            x * ∫ s in (0 : ℝ)..t, α₁ s * γ₁ s * Real.exp (α₁ s * x + Iβ s)) ∧
      (∀ x t : ℝ,
        partialSnd (timeDepGen 1 α₁ Iβ) (x, t) =
          partialFst (fun p ↦ p.1 * timeDepC 1 α₁ γ₁ Iβ 0 (β₀ / 2) p) (x, t)) := by
  dsimp only
  have hIβ : ∀ s : ℝ, HasDerivAt (fun r ↦ (β₀ / 2) * r) ((1 / 2) * β₀) s := fun s ↦ by
    convert (hasDerivAt_id' s).const_mul (β₀ / 2) using 1
    ring
  have hcond : ∀ x t : ℝ,
      (deriv (fun _ : ℝ ↦ (0 : ℝ)) t * x + (1 / 2) * β₀) *
          Real.exp ((0 : ℝ) * x + (β₀ / 2) * t) =
        β₀ / 2 + (∫ s in (0 : ℝ)..t, (β₀ ^ 2 / 4) * Real.exp ((0 : ℝ) * x + (β₀ / 2) * s)) +
          x * ∫ s in (0 : ℝ)..t,
            (0 : ℝ) * (β₀ ^ 2 / 4) * Real.exp ((0 : ℝ) * x + (β₀ / 2) * s) := fun x t ↦ by
    simp only [deriv_const', zero_mul, zero_add, intervalIntegral.integral_zero, mul_zero,
      add_zero]
    let F : ℝ → ℝ := fun s ↦ (β₀ / 2) * Real.exp ((β₀ / 2) * s)
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt F ((β₀ ^ 2 / 4) * Real.exp ((β₀ / 2) * s)) s := fun s _ ↦ by
      convert (hIβ s).exp.const_mul (β₀ / 2) using 1
      ring
    have hint_int : IntervalIntegrable
        (fun s ↦ (β₀ ^ 2 / 4) * Real.exp ((β₀ / 2) * s)) MeasureTheory.volume 0 t :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_int]
    dsimp [F]
    rw [mul_zero, Real.exp_zero]
    ring
  refine ⟨fun _ ↦ hβ₀, hcond, fun x t ↦ ?_⟩
  rw [partialSnd_timeDepGen_eq_partialFst_iff isOpen_univ convex_univ (mem_univ (0 : ℝ))
    one_ne_zero (β₀ / 2) contDiffOn_const continuousOn_const contDiffOn_const
    (fun s _ ↦ hIβ s) x (mem_univ t)]
  exact hcond x t

/-- Non-vacuity witness for `timeDepDampedOscNullLagrangian`: for `B₀ = 1`, `β₁ t = 2 * t`,
`γ₁ t = 1 + t ^ 2`, `Iβ t = t ^ 2 / 2`, and `Jγ t = t * Real.exp (t ^ 2 / 2)`, along
`q t = t * Real.exp (-(t ^ 2 / 2))`, the Lagrangian is globally null, evaluates to `1 ≠ 0`
along `q`, `timeDepDissipativeOp (fun _ ↦ 0) β₁ γ₁ q t = 0` identically, and
`eulerLagrangeOp (compLagrangian Real.exp L) q t = 0` identically. -/
theorem timeDepDampedOscNull_witness :
    let β₁ : ℝ → ℝ := fun t ↦ 2 * t
    let γ₁ : ℝ → ℝ := fun t ↦ 1 + t ^ 2
    let Iβ : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let Jγ : ℝ → ℝ := fun t ↦ t * Real.exp (t ^ 2 / 2)
    let L : ℝ × ℝ × ℝ → ℝ := timeDepDampedOscNullLagrangian 1 Iβ Jγ
    let q : ℝ → ℝ := fun t ↦ t * Real.exp (-(t ^ 2 / 2))
    IsNullLagrangian L ∧
      (∀ t : ℝ, L (t, q t, deriv q t) = 1) ∧
      (∀ t : ℝ, timeDepDissipativeOp (fun _ ↦ 0) β₁ γ₁ q t = 0) ∧
      (∀ t : ℝ, eulerLagrangeOp (compLagrangian Real.exp L) q t = 0) := by
  dsimp only
  let β₁ : ℝ → ℝ := fun t ↦ 2 * t
  let γ₁ : ℝ → ℝ := fun t ↦ 1 + t ^ 2
  let Iβ : ℝ → ℝ := fun t ↦ t ^ 2 / 2
  let Jγ : ℝ → ℝ := fun t ↦ t * Real.exp (t ^ 2 / 2)
  let L : ℝ × ℝ × ℝ → ℝ := timeDepDampedOscNullLagrangian 1 Iβ Jγ
  let q : ℝ → ℝ := fun t ↦ t * Real.exp (-(t ^ 2 / 2))
  have hIβ : ∀ t : ℝ, HasDerivAt Iβ ((1 / 2) * β₁ t) t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).div_const 2 using 1; dsimp [β₁]; ring
  have hJγ : ∀ t : ℝ, HasDerivAt Jγ (γ₁ t * Real.exp (Iβ t)) t := fun t ↦ by
    convert (hasDerivAt_id' t).fun_mul (hIβ t).exp using 1; dsimp [β₁, γ₁, Iβ]; ring
  have hcompat : ∀ t : ℝ, (1 / 2) * β₁ t * Real.exp (Iβ t) = Jγ t := fun t ↦ by
    dsimp [β₁, Iβ, Jγ]; ring
  have hnull : IsNullLagrangian L := by
    simpa [isNullLagrangian_def] using
      (isNullLagrangianOn_timeDepDampedOscNullLagrangian_iff Set.univ one_ne_zero
        (fun t _ ↦ hIβ t)).mpr fun t _ ↦ hcompat t
  have hq1 : ∀ s : ℝ, HasDerivAt q ((1 - s ^ 2) * Real.exp (-(s ^ 2 / 2))) s := fun s ↦ by
    convert (hasDerivAt_id' s).fun_mul (hIβ s).neg.exp using 1; dsimp [β₁]; ring
  have hq'_fn : deriv q = fun s ↦ (1 - s ^ 2) * Real.exp (-(s ^ 2 / 2)) :=
    funext fun s ↦ (hq1 s).deriv
  have hq2 : ∀ s : ℝ,
      HasDerivAt (deriv q) ((s ^ 3 - 3 * s) * Real.exp (-(s ^ 2 / 2))) s := fun s ↦ by
    rw [hq'_fn]
    have hpoly : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-2 * s) s := by
      convert (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s) using 1; ring
    convert hpoly.fun_mul (hIβ s).neg.exp using 1; dsimp [β₁]; ring
  have heom : ∀ t : ℝ, timeDepDissipativeOp (fun _ ↦ 0) β₁ γ₁ q t = 0 := fun t ↦ by
    rw [timeDepDissipativeOp_apply, iteratedDeriv_succ, iteratedDeriv_one, (hq2 t).deriv, hq'_fn]
    dsimp [β₁, γ₁, q]; ring
  have hval : ∀ t : ℝ, L (t, q t, deriv q t) = 1 := fun t ↦ by
    dsimp only [L]; rw [timeDepDampedOscNullLagrangian_apply, hq'_fn]; dsimp [Iβ, Jγ, q]
    have hexp : Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      1 * ((1 - t ^ 2) * Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 2) +
          t * Real.exp (-(t ^ 2 / 2)) * (t * Real.exp (t ^ 2 / 2)))
          = ((1 - t ^ 2) + t ^ 2) *
              (Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 2)) := by ring
      _ = 1 := by rw [hexp]; ring
  have hIβ_cd : ContDiff ℝ 2 Iβ := (contDiff_id.pow 2).div_const 2
  have hJγ_cd : ContDiff ℝ 2 Jγ := contDiff_id.mul (Real.contDiff_exp.comp hIβ_cd)
  have hq_cd : ContDiff ℝ 2 q := contDiff_id.mul (Real.contDiff_exp.comp hIβ_cd.neg)
  refine ⟨hnull, hval, heom, fun t ↦ ?_⟩
  rw [eulerLagrangeOp_compLagrangian_timeDepDampedOscNull_eq_zero_iff (J := Set.univ) one_ne_zero
    (mem_univ t) hIβ_cd.contDiffAt hJγ_cd.contDiffAt (fun s _ ↦ hIβ s) (hJγ t)
    (fun s _ ↦ hcompat s) hq_cd.contDiffAt Real.contDiff_exp.contDiffAt
    (iteratedDeriv_two_exp_ne_zero _)]
  exact heom t

end Witnesses

end Papers.arxiv_2203_04470

end
