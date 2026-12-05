module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ryan, "When action is not least for
   systems with action-dependent Lagrangians", arXiv:2205.10318,
   https://arxiv.org/abs/2205.10318, DOI: https://doi.org/10.1063/5.0099612. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2205_10318.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Dependent Harmonic Oscillator, Variational Eigenvalues, and Kinetic Foci

Formalization of the time-dependent harmonic oscillator (TDHO) stability and kinetic-focus
analysis under standard Lean axioms:

* Herglotz Euler–Lagrange equation of motion `x'' + γ(t) x' + freq(t)² x = 0`, explicit
  integrating-factor action `tdhoAction`, Jacobi potential `herglotzR = tdhoEffectivePotential`,
  Sturm–Liouville quadratic-form representations of `paperReducedSecondVar` and `paperSecondVar`,
  and action eigenvalue operator `herglotzJacobiOp`.
* First-order `O(t²)` Taylor remainder bounds for `C²` frequency and damping around `t = 0`,
  affine-profile effective potential `tdhoLinearEffectivePotential`, and dimensionless rescaling
  `s = ω₀ t` of the effective potential, action eigenvalue operator, quadratic form, Rayleigh
  quotient, and initial velocity.
* Rayleigh–Ritz ground-eigenvalue upper bound and equality characterization on `[0, tf]`, plus
  `C^∞` regularity, Dirichlet boundary conditions, normalization invariance, and nesting
  `ψ₁ ⊆ ψ₄ ⊆ ψ₅ ⊆ ψ₆` for all six trial wavefunctions `tdhoTrialPsi1`–`tdhoTrialPsi6`.
* Analytical proof of the benchmark kinetic-focus phenomenon (`γ₀ = 2 ω₀`, `ω₀' = ω₀² / 2`,
  `γ₀' = ω₀² / 10`): dimensionless potential `1/20 - (9/10) s - (99/400) s²`, short-time
  positivity for `0 < ω₀ tf ≤ 1`, closed-form evaluation and strict negativity of the `ψ₁`
  variational estimate at `ω₀ tf = 5/2`, global `C²` fundamental solution `tdhoFundamentalSol`
  and trajectory family `tdhoTrajectoryFamily`, and existence of a first kinetic focus
  `t_{KF} ∈ (1/ω₀, 5/(2 ω₀))` where all distinct-velocity trajectories intersect (contrasted with
  the critically damped SHO).

## Main declarations

* `Papers.arxiv_2205_10318.tdhoAction`, `isPaperHerglotzAction_tdhoAction`,
  `tdho_eulerLagrange_iff`, `tdho_herglotzR_apply`, `tdho_paperReducedSecondVar_eq_sturmQuadForm`,
  `tdho_herglotzJacobiOp_apply`.
* `Papers.arxiv_2205_10318.tdho_taylor_linear_approx_bound`, `tdhoEffectivePotential_linear_eq`,
  `tdhoLinearEffectivePotential_div_sq`, `tdho_scaleIndep_hamiltonian_rescale`,
  `tdho_sturmRayleighQuotient_rescale`, `tdho_scaled_initial_velocity`.
* `Papers.arxiv_2205_10318.tdho_rayleigh_ritz_bound`, `contDiff_tdhoTrialPsi1`–`6`,
  `tdhoTrialPsi1_eq_tdhoTrialPsi4`, `tdhoTrialPsi4_eq_tdhoTrialPsi5`,
  `tdhoTrialPsi5_eq_tdhoTrialPsi6`.
* `Papers.arxiv_2205_10318.tdhoBenchmark_scaleIndepPotential`,
  `tdhoBenchmark_paperSecondVar_pos_short_time`, `tdhoBenchmark_psi1_dimless_quadForm_neg`,
  `tdhoBenchmark_psi1_neg_at_five_halves`, `tdhoFundamentalSol`, `tdhoTrajectoryFamily`,
  `tdhoBenchmark_exists_firstKineticFocus_and_intersection`,
  `criticallyDampedSHO_no_intersection_or_kineticFocus`.

## Source correspondence

Read against `aiptemplate.tex` (`arXiv:2205.10318`, Section IV.B
`\label{subsec:SHO_g}`): `\label{eq:TDHO_EoM}`, Table II `\label{tab:Trial_functions}`, Table I
`\label{tab:Initial_conditions}`, Figs. 2–4, and
footnote 7 (lines 600–745).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_10318

open Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti Variational
open scoped Gradient Interval InnerProductSpace Topology

/-! ### 1. TDHO Herglotz Equation of Motion, Action Solution, and Jacobi Eigenvalue Operator -/

section TDHOHerglotz

private lemma hasDerivWithinAt_primitive_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r ↦ ∫ s in a..r, f s) (f t) (Icc a b) t := by
  let g : ℝ → ℝ := fun s ↦ f (projIcc a b hab s)
  have hg : Continuous g := hf.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc (h := hab))) fun s ↦ (projIcc a b hab s).2
  have hd : HasDerivAt (fun r ↦ ∫ s in a..r, g s) (f t) t := by
    simpa only [g, projIcc_of_mem hab ht] using (hg.integral_hasStrictDerivAt a t).hasDerivAt
  have hEq : ∀ r ∈ Icc a b, (∫ s in a..r, f s) = ∫ s in a..r, g s := fun r hr ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      simp only [g, projIcc_of_mem hab (uIcc_subset_Icc ⟨le_rfl, hab⟩ hr hs)]
  exact hd.hasDerivWithinAt.congr hEq (hEq t ht)

private lemma tdhoLagrangian_derivS (freq γ : ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ) :
    herglotzDerivS (tdhoLagrangian freq γ) z = -γ z.1 := by
  rw [herglotzDerivS_def]
  have hd : HasDerivAt (fun s : ℝ ↦ tdhoLagrangian freq γ (z.1, z.2.1, z.2.2.1, s))
      (-γ z.1) z.2.2.2 := by
    simp only [tdhoLagrangian_apply]
    exact (((hasDerivAt_id z.2.2.2).const_mul (-γ z.1)).const_add _).congr_deriv (by ring)
  exact hd.deriv

private lemma contDiff_tdhoU {m : ℕ∞} {freq : ℝ → ℝ} (hfreq : ContDiff ℝ m freq) :
    ContDiff ℝ m (Function.uncurry fun t q : ℝ ↦ (1 / 2 : ℝ) * freq t ^ 2 * q ^ 2) := by
  have h : (Function.uncurry fun t q : ℝ ↦ (1 / 2 : ℝ) * freq t ^ 2 * q ^ 2) =
      fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * freq p.1 ^ 2 * p.2 ^ 2 := by ext ⟨t, q⟩; rfl
  rw [h]; exact (contDiff_const.mul ((hfreq.comp contDiff_fst).pow 2)).mul (contDiff_snd.pow 2)

private lemma deriv_tdhoU (freq : ℝ → ℝ) (t q : ℝ) :
    deriv (fun q' : ℝ ↦ (1 / 2 : ℝ) * freq t ^ 2 * q' ^ 2) q = freq t ^ 2 * q :=
  (((hasDerivAt_pow 2 q).const_mul ((1 / 2 : ℝ) * freq t ^ 2)).congr_deriv
    (by push_cast; ring)).deriv

private lemma deriv_deriv_tdhoU (freq : ℝ → ℝ) (t q : ℝ) :
    deriv (deriv (fun q' : ℝ ↦ (1 / 2 : ℝ) * freq t ^ 2 * q' ^ 2)) q = freq t ^ 2 := by
  rw [show deriv (fun q' : ℝ ↦ (1 / 2 : ℝ) * freq t ^ 2 * q' ^ 2) =
    fun q' ↦ freq t ^ 2 * q' from funext (deriv_tdhoU freq t)]
  exact (((hasDerivAt_id q).const_mul (freq t ^ 2)).congr_deriv (mul_one _)).deriv

private lemma tdhoLagrangian_gradV (freq γ : ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ) :
    herglotzGradV (tdhoLagrangian freq γ) z = z.2.2.1 := by
  rw [herglotzGradV_def, gradient_eq_deriv]
  have hd : HasDerivAt (fun v : ℝ ↦ tdhoLagrangian freq γ (z.1, z.2.1, v, z.2.2.2))
      z.2.2.1 z.2.2.1 := by
    simp only [tdhoLagrangian_apply]
    exact ((((hasDerivAt_pow 2 z.2.2.1).const_mul (1 / 2 : ℝ)).sub_const _).add_const
      _).congr_deriv (by push_cast; ring)
  exact hd.deriv

private lemma tdhoLagrangian_gradQ (freq γ : ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ) :
    herglotzGradQ (tdhoLagrangian freq γ) z = -(freq z.1 ^ 2 * z.2.1) := by
  rw [herglotzGradQ_def, gradient_eq_deriv]
  have hd : HasDerivAt (fun q : ℝ ↦ tdhoLagrangian freq γ (z.1, q, z.2.2.1, z.2.2.2))
      (-(freq z.1 ^ 2 * z.2.1)) z.2.1 := by
    simp only [tdhoLagrangian_apply]
    exact (((hasDerivAt_const z.2.1 ((1 / 2 : ℝ) * z.2.2.1 ^ 2)).sub
      ((hasDerivAt_pow 2 z.2.1).const_mul ((1 / 2 : ℝ) * freq z.1 ^ 2))).add_const
      _).congr_deriv (by push_cast; ring)
  exact hd.deriv

/-- Explicit evaluation of `paperGaugeEta` for `tdhoLagrangian freq γ`:
`η(t) = exp((1/2) ∫_0^t γ(s) ds) * y(t)`. -/
theorem paperGaugeEta_tdhoLagrangian (freq γ x S₀ : ℝ → ℝ) (tf : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    paperGaugeEta (tdhoLagrangian freq γ) x S₀ tf y t =
      Real.exp ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, γ s) * y t := by
  rw [paperGaugeEta_apply]
  have hint : (∫ s in (0 : ℝ)..t,
      herglotzDerivS (tdhoLagrangian freq γ) (s, x s, derivWithin x (Icc 0 tf) s, S₀ s)) =
      -(∫ s in (0 : ℝ)..t, γ s) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ tdhoLagrangian_derivS freq γ _
  rw [hint, smul_eq_mul]; congr 2; ring

/-- **TDHO Herglotz Euler–Lagrange equivalence**: for `0 < tf`, continuous `freq, γ`, and
`x ∈ C²([0, tf])`, vanishing of `paperFirstVar` along all `C¹` Dirichlet variations `y` is
equivalent to `tdhoEoM freq γ x tf t = 0` on `[0, tf]`. -/
theorem tdho_eulerLagrange_iff {freq γ x S₀ : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hfreq : ContinuousOn freq (Icc 0 tf)) (hγ : ContinuousOn γ (Icc 0 tf))
    (hx : ContDiffOn ℝ 2 x (Icc 0 tf)) :
    (∀ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Icc 0 tf) → y 0 = 0 → y tf = 0 →
        paperFirstVar (tdhoLagrangian freq γ) x S₀ y tf = 0) ↔
      ∀ t ∈ Icc 0 tf, tdhoEoM freq γ x tf t = 0 := by
  have hu := uniqueDiffOn_Icc htf
  let W : ℝ → ℝ := fun τ ↦ Real.exp (∫ s in (0 : ℝ)..τ, γ s)
  have hW_d : ∀ τ ∈ Icc 0 tf, HasDerivWithinAt W (W τ * γ τ) (Icc 0 tf) τ := fun τ hτ ↦
    (hasDerivWithinAt_primitive_Icc htf.le hγ hτ).exp
  have hW_cont : ContinuousOn W (Icc 0 tf) := fun τ hτ ↦ (hW_d τ hτ).continuousWithinAt
  have hx1 : ContDiffOn ℝ 1 (derivWithin x (Icc 0 tf)) (Icc 0 tf) := hx.derivWithin hu le_rfl
  have hx2_cont := hx1.continuousOn_derivWithin hu le_rfl
  have heom_cont : ContinuousOn (fun τ ↦ -(tdhoEoM freq γ x tf τ * W τ)) (Icc 0 tf) := by
    refine ContinuousOn.neg (ContinuousOn.mul ?_ hW_cont)
    exact ((hx2_cont.add (hγ.mul hx1.continuousOn)).add
      ((hfreq.pow 2).mul hx.continuousOn)).congr fun τ _ ↦ by simp [tdhoEoM_apply]
  have hibp : ∀ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Icc 0 tf) → y 0 = 0 → y tf = 0 →
      paperFirstVar (tdhoLagrangian freq γ) x S₀ y tf =
        Real.exp (-(∫ s in (0 : ℝ)..tf, γ s)) *
          ∫ τ in (0 : ℝ)..tf, ⟪-(tdhoEoM freq γ x tf τ * W τ), y τ⟫_ℝ := by
    intro y hy hy0 hytf
    rw [paperFirstVar_apply, herglotzFirstVar_def]
    have hexp_b : (∫ s in (0 : ℝ)..tf,
        herglotzDerivS (tdhoLagrangian freq γ) (s, x s, derivWithin x (Icc 0 tf) s, S₀ s)) =
        -(∫ s in (0 : ℝ)..tf, γ s) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ tdhoLagrangian_derivS freq γ _
    rw [hexp_b]; congr 1
    let F : ℝ → ℝ := fun τ ↦ W τ * derivWithin x (Icc 0 tf) τ * y τ
    have hF_d : ∀ τ ∈ Ioo 0 tf, HasDerivAt F
        (((W τ * γ τ * derivWithin x (Icc 0 tf) τ +
          W τ * derivWithin (derivWithin x (Icc 0 tf)) (Icc 0 tf) τ) * y τ) +
          W τ * derivWithin x (Icc 0 tf) τ * derivWithin y (Icc 0 tf) τ) τ := fun τ hτ ↦
      (((hW_d τ (Ioo_subset_Icc_self hτ)).mul (hx1.differentiableOn one_ne_zero τ
        (Ioo_subset_Icc_self hτ)).hasDerivWithinAt).mul
        (hy.differentiableOn one_ne_zero τ (Ioo_subset_Icc_self hτ)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hτ.1 hτ.2)
    have hint1 : IntervalIntegrable (fun τ ↦ (-(freq τ ^ 2 * x τ) * y τ +
        derivWithin x (Icc 0 tf) τ * derivWithin y (Icc 0 tf) τ) * W τ) volume 0 tf :=
      ((((((hfreq.pow 2).mul hx.continuousOn).neg.mul hy.continuousOn).add
        (hx1.continuousOn.mul (hy.continuousOn_derivWithin hu le_rfl))).mul
        hW_cont)).intervalIntegrable_of_Icc htf.le
    have hint2 : IntervalIntegrable
        (fun τ ↦ ⟪-(tdhoEoM freq γ x tf τ * W τ), y τ⟫_ℝ) volume 0 tf :=
      (heom_cont.inner hy.continuousOn).intervalIntegrable_of_Icc htf.le
    have hint_F' : IntervalIntegrable (fun τ ↦
        ((W τ * γ τ * derivWithin x (Icc 0 tf) τ +
          W τ * derivWithin (derivWithin x (Icc 0 tf)) (Icc 0 tf) τ) * y τ) +
          W τ * derivWithin x (Icc 0 tf) τ * derivWithin y (Icc 0 tf) τ) volume 0 tf := by
      refine (hint1.sub hint2).congr fun τ _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, tdhoEoM_apply]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htf.le
      ((hW_cont.mul hx1.continuousOn).mul hy.continuousOn) hF_d hint_F'
    have hF_bd : (W * derivWithin x (Icc 0 tf) * y) tf - (W * derivWithin x (Icc 0 tf) * y) 0 =
        0 := by simp [hy0, hytf]
    rw [hF_bd] at hftc
    have hcongr1 : (∫ τ in (0 : ℝ)..tf,
        (⟪herglotzGradQ (tdhoLagrangian freq γ) (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ),
            y τ⟫_ℝ +
          ⟪herglotzGradV (tdhoLagrangian freq γ) (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ),
            derivWithin y (Icc 0 tf) τ⟫_ℝ) *
        Real.exp (-(∫ s in (0 : ℝ)..τ,
          herglotzDerivS (tdhoLagrangian freq γ) (s, x s, derivWithin x (Icc 0 tf) s, S₀ s)))) =
        ∫ τ in (0 : ℝ)..tf, (-(freq τ ^ 2 * x τ) * y τ + derivWithin x (Icc 0 tf) τ *
          derivWithin y (Icc 0 tf) τ) * W τ := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have hexp_τ : (∫ s in (0 : ℝ)..τ,
          herglotzDerivS (tdhoLagrangian freq γ) (s, x s, derivWithin x (Icc 0 tf) s, S₀ s)) =
          -(∫ s in (0 : ℝ)..τ, γ s) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun s _ ↦ tdhoLagrangian_derivS freq γ _
      rw [tdhoLagrangian_gradQ, tdhoLagrangian_gradV, hexp_τ, neg_neg]
      simp only [RCLike.inner_apply, conj_trivial, W]; ring
    rw [hcongr1]
    have hdiff_int : (∫ τ in (0 : ℝ)..tf, (-(freq τ ^ 2 * x τ) * y τ +
        derivWithin x (Icc 0 tf) τ * derivWithin y (Icc 0 tf) τ) * W τ) -
        (∫ τ in (0 : ℝ)..tf, ⟪-(tdhoEoM freq γ x tf τ * W τ), y τ⟫_ℝ) = 0 := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      exact (intervalIntegral.integral_congr fun τ _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial, tdhoEoM_apply]; ring).trans hftc
    linarith
  have hfl := TauCeti.fundamental_lemma_calculus_of_variations_iff htf heom_cont
  refine ⟨fun h t ht ↦ ?_, fun h y hy hy0 hytf ↦ ?_⟩
  · have h0 : ∀ τ ∈ Icc 0 tf, -(tdhoEoM freq γ x tf τ * W τ) = 0 :=
      hfl.mp fun y hy hy0 hytf ↦ by
        have hy_eq := hibp y hy hy0 hytf
        rw [h y hy hy0 hytf] at hy_eq
        exact (mul_eq_zero.mp hy_eq.symm).resolve_left (Real.exp_ne_zero _)
    exact (mul_eq_zero.mp (neg_eq_zero.mp (h0 t ht))).resolve_right (Real.exp_ne_zero _)
  · rw [hibp y hy hy0 hytf, hfl.mpr (fun t ht ↦ by rw [h t ht, zero_mul, neg_zero]) y hy hy0 hytf,
      mul_zero]

/-- Explicit integrating-factor Herglotz action profile on `[0, tf]` for any TDHO trajectory `x`
with initial action `s₀`. -/
def tdhoAction (freq γ x : ℝ → ℝ) (tf s₀ t : ℝ) : ℝ :=
  s₀ * Real.exp (-(∫ s in (0 : ℝ)..t, γ s)) +
    Real.exp (-(∫ s in (0 : ℝ)..t, γ s)) *
      ∫ τ in (0 : ℝ)..t, Real.exp (∫ s in (0 : ℝ)..τ, γ s) *
        ((1 / 2 : ℝ) * derivWithin x (Icc 0 tf) τ ^ 2 - (1 / 2 : ℝ) * freq τ ^ 2 * x τ ^ 2)

/-- Definitional unfolding of `tdhoAction`. -/
theorem tdhoAction_def (freq γ x : ℝ → ℝ) (tf s₀ : ℝ) :
    tdhoAction freq γ x tf s₀ = fun t ↦
      s₀ * Real.exp (-(∫ s in (0 : ℝ)..t, γ s)) +
        Real.exp (-(∫ s in (0 : ℝ)..t, γ s)) *
          ∫ τ in (0 : ℝ)..t, Real.exp (∫ s in (0 : ℝ)..τ, γ s) *
            ((1 / 2 : ℝ) * derivWithin x (Icc 0 tf) τ ^ 2 -
              (1 / 2 : ℝ) * freq τ ^ 2 * x τ ^ 2) := by
  ext t; rfl

@[simp, grind =]
theorem tdhoAction_apply (freq γ x : ℝ → ℝ) (tf s₀ t : ℝ) :
    tdhoAction freq γ x tf s₀ t =
      s₀ * Real.exp (-(∫ s in (0 : ℝ)..t, γ s)) +
        Real.exp (-(∫ s in (0 : ℝ)..t, γ s)) *
          ∫ τ in (0 : ℝ)..t, Real.exp (∫ s in (0 : ℝ)..τ, γ s) *
            ((1 / 2 : ℝ) * derivWithin x (Icc 0 tf) τ ^ 2 -
              (1 / 2 : ℝ) * freq τ ^ 2 * x τ ^ 2) := by
  change (fun r ↦ tdhoAction freq γ x tf s₀ r) t = _; rw [tdhoAction_def]

/-- Initial-time value `tdhoAction freq γ x tf s₀ 0 = s₀`. -/
theorem tdhoAction_zero_time (freq γ x : ℝ → ℝ) (tf s₀ : ℝ) :
    tdhoAction freq γ x tf s₀ 0 = s₀ := by
  simp [tdhoAction_apply]

/-- For `0 < tf`, continuous `freq, γ` on `[0, tf]`, and `x ∈ C¹([0, tf])`, `tdhoAction` solves
the Herglotz action initial-value problem `IsPaperHerglotzAction (tdhoLagrangian freq γ)`. -/
theorem isPaperHerglotzAction_tdhoAction {freq γ x : ℝ → ℝ} {tf : ℝ} (htf : 0 < tf)
    (hfreq : ContinuousOn freq (Icc 0 tf)) (hγ : ContinuousOn γ (Icc 0 tf))
    (hx : ContDiffOn ℝ 1 x (Icc 0 tf)) (s₀ : ℝ) :
    IsPaperHerglotzAction (tdhoLagrangian freq γ) x tf s₀ (tdhoAction freq γ x tf s₀) := by
  rw [isPaperHerglotzAction_iff, isHerglotzActionSolOn_iff]
  let P : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, γ s
  let L₀ : ℝ → ℝ := fun τ ↦
    (1 / 2 : ℝ) * derivWithin x (Icc 0 tf) τ ^ 2 - (1 / 2 : ℝ) * freq τ ^ 2 * x τ ^ 2
  let J : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, Real.exp (P τ) * L₀ τ
  have hP_d : ∀ t ∈ Icc 0 tf, HasDerivWithinAt P (γ t) (Icc 0 tf) t :=
    fun _ ht ↦ hasDerivWithinAt_primitive_Icc htf.le hγ ht
  have hP_cont : ContinuousOn P (Icc 0 tf) := fun _ ht ↦ (hP_d _ ht).continuousWithinAt
  have hL₀_cont : ContinuousOn L₀ (Icc 0 tf) :=
    (continuousOn_const.mul ((hx.continuousOn_derivWithin (uniqueDiffOn_Icc htf) le_rfl).pow
      2)).sub ((continuousOn_const.mul (hfreq.pow 2)).mul (hx.continuousOn.pow 2))
  have hJ_d : ∀ t ∈ Icc 0 tf, HasDerivWithinAt J (Real.exp (P t) * L₀ t) (Icc 0 tf) t :=
    fun _ ht ↦ hasDerivWithinAt_primitive_Icc htf.le
      ((Real.continuous_exp.comp_continuousOn hP_cont).mul hL₀_cont) ht
  have hd_S : ∀ t ∈ Icc 0 tf, HasDerivWithinAt (tdhoAction freq γ x tf s₀)
      (tdhoLagrangian freq γ (t, x t, derivWithin x (Icc 0 tf) t,
        tdhoAction freq γ x tf s₀ t)) (Icc 0 tf) t := by
    intro t ht
    have hE_d : HasDerivWithinAt (fun r ↦ Real.exp (-(P r)))
        (Real.exp (-(P t)) * -(γ t)) (Icc 0 tf) t := (hP_d t ht).neg.exp
    refine ((hE_d.const_mul s₀).add (hE_d.mul (hJ_d t ht))).congr
      (fun r _ ↦ (tdhoAction_apply freq γ x tf s₀ r).symm)
      (tdhoAction_apply freq γ x tf s₀ t).symm |>.congr_deriv ?_
    have hexp_cancel : Real.exp (-(P t)) * Real.exp (P t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [tdhoLagrangian_apply, tdhoAction_apply]
    change s₀ * (Real.exp (-(P t)) * -γ t) +
      (Real.exp (-(P t)) * -γ t * J t + Real.exp (-(P t)) * (Real.exp (P t) * L₀ t)) =
      L₀ t + -γ t * (s₀ * Real.exp (-(P t)) + Real.exp (-(P t)) * J t)
    calc s₀ * (Real.exp (-(P t)) * -γ t) +
          (Real.exp (-(P t)) * -γ t * J t + Real.exp (-(P t)) * (Real.exp (P t) * L₀ t))
        = (Real.exp (-(P t)) * Real.exp (P t)) * L₀ t +
            -γ t * (s₀ * Real.exp (-(P t)) + Real.exp (-(P t)) * J t) := by ring
      _ = L₀ t + -γ t * (s₀ * Real.exp (-(P t)) + Real.exp (-(P t)) * J t) := by
            rw [hexp_cancel, one_mul]
  exact ⟨tdhoAction_zero_time freq γ x tf s₀, fun t ht ↦ (hd_S t ht).continuousWithinAt, hd_S⟩

/-- Bilinear evaluation of `Variational.herglotzR` on `tdhoLagrangian freq γ`
for `t ∈ [0, tf]`. -/
theorem tdho_herglotzR_apply_bilin {freq γ : ℝ → ℝ} (hfreq : ContDiff ℝ 2 freq)
    (hγ : ContDiff ℝ 1 γ) (x S₀ : ℝ → ℝ) {tf t : ℝ} (htf : 0 < tf) (ht : t ∈ Icc 0 tf)
    (u₁ u₂ : ℝ) :
    herglotzR (tdhoLagrangian freq γ) x S₀ 0 tf t u₁ u₂ =
      tdhoEffectivePotential freq γ tf t * u₁ * u₂ := by
  rw [tdhoLagrangian_def, herglotzR_potentialDamping_1D (contDiff_tdhoU hfreq) hγ.neg htf ht,
    deriv_deriv_tdhoU, tdhoEffectivePotential_def]
  have hdneg : deriv (fun s ↦ -γ s) t = -deriv γ t := deriv.neg
  have hdw : derivWithin γ (Icc 0 tf) t = deriv γ t :=
    (hγ.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc htf t ht)
  rw [hdneg, hdw]; ring

/-- Scalar `1, 1` evaluation of `Variational.herglotzR` on `tdhoLagrangian freq γ`:
`herglotzR (tdhoLagrangian freq γ) x S₀ 0 tf t 1 1 = tdhoEffectivePotential freq γ tf t`. -/
theorem tdho_herglotzR_apply {freq γ : ℝ → ℝ} (hfreq : ContDiff ℝ 2 freq)
    (hγ : ContDiff ℝ 2 γ) (x S₀ : ℝ → ℝ) {tf t : ℝ} (htf : 0 < tf) (ht : t ∈ Icc 0 tf) :
    herglotzR (tdhoLagrangian freq γ) x S₀ 0 tf t 1 1 = tdhoEffectivePotential freq γ tf t := by
  rw [tdho_herglotzR_apply_bilin hfreq (hγ.of_le one_le_two) x S₀ htf ht 1 1]; ring

/-- **TDHO reduced second variation as a Sturm–Liouville quadratic form**:
`paperReducedSecondVar = sturmQuadForm 1 (-tdhoEffectivePotential) η`. -/
theorem tdho_paperReducedSecondVar_eq_sturmQuadForm {freq γ x y S₀ : ℝ → ℝ} {tf : ℝ}
    (htf : 0 < tf) (hfreq : ContDiff ℝ 2 freq) (hγ : ContDiff ℝ 2 γ)
    (hx : ContDiffOn ℝ 1 x (Icc 0 tf)) (hy : ContDiffOn ℝ 1 y (Icc 0 tf))
    (hy0 : y 0 = 0) (hytf : y tf = 0) (hS₀ : ContinuousOn S₀ (Icc 0 tf)) :
    paperReducedSecondVar (tdhoLagrangian freq γ) x S₀ y tf =
      sturmQuadForm (fun _ ↦ 1) (fun t ↦ -tdhoEffectivePotential freq γ tf t)
        (paperGaugeEta (tdhoLagrangian freq γ) x S₀ tf y) 0 tf := by
  rw [paperReducedSecondVar_apply, tdhoLagrangian_def]
  have hjac := herglotzReducedSecondVar_1D (m := 1) (contDiff_tdhoU hfreq) hγ.neg htf hx hy hy0
    hytf hS₀
  dsimp only at hjac
  have hη_eq : (fun t ↦ Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, -γ s) * y t) =
      paperGaugeEta (tdhoLagrangian freq γ) x S₀ tf y := by
    ext t; rw [paperGaugeEta_tdhoLagrangian, intervalIntegral.integral_neg]; ring_nf
  rw [hjac, sturmQuadForm_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht_icc : t ∈ Icc 0 tf := uIcc_of_le htf.le ▸ ht
  have hdneg : deriv (fun s ↦ -γ s) t = -deriv γ t := deriv.neg
  have hdw : derivWithin γ (Icc 0 tf) t = deriv γ t :=
    ((hγ.of_le one_le_two).differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc htf t ht_icc)
  have hη_t := congrFun hη_eq t
  have hderiv_η : derivWithin (fun t ↦ Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, -γ s) * y t)
      (Icc 0 tf) t =
      derivWithin (paperGaugeEta (tdhoLagrangian freq γ) x S₀ tf y) (Icc 0 tf) t := by
    rw [hη_eq]
  rw [hderiv_η, hη_t, deriv_deriv_tdhoU, hdneg, tdhoEffectivePotential_def, hdw,
    tdhoLagrangian_def]
  ring

/-- **TDHO unreduced second variation via Sturm–Liouville quadratic form**:
`paperSecondVar = exp(-∫_0^{tf} γ) * sturmQuadForm 1 (-tdhoEffectivePotential) η`. -/
theorem tdho_paperSecondVar_eq_exp_mul_sturmQuadForm {freq γ x y S₀ : ℝ → ℝ} {tf : ℝ}
    (htf : 0 < tf) (hfreq : ContDiff ℝ 2 freq) (hγ : ContDiff ℝ 2 γ)
    (hx : ContDiffOn ℝ 1 x (Icc 0 tf)) (hy : ContDiffOn ℝ 1 y (Icc 0 tf))
    (hy0 : y 0 = 0) (hytf : y tf = 0) (hS₀ : ContinuousOn S₀ (Icc 0 tf)) :
    paperSecondVar (tdhoLagrangian freq γ) x S₀ y tf =
      Real.exp (-(∫ s in (0 : ℝ)..tf, γ s)) *
        sturmQuadForm (fun _ ↦ 1) (fun t ↦ -tdhoEffectivePotential freq γ tf t)
          (paperGaugeEta (tdhoLagrangian freq γ) x S₀ tf y) 0 tf := by
  have hred := tdho_paperReducedSecondVar_eq_sturmQuadForm htf hfreq hγ hx hy hy0 hytf hS₀
  rw [paperReducedSecondVar_apply, herglotzReducedSecondVar_def] at hred
  have hexp : (∫ s in (0 : ℝ)..tf,
      herglotzDerivS (tdhoLagrangian freq γ) (s, x s, derivWithin x (Icc 0 tf) s, S₀ s)) =
      -(∫ s in (0 : ℝ)..tf, γ s) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ tdhoLagrangian_derivS freq γ _
  rw [hexp, neg_neg] at hred
  rw [paperSecondVar_apply, ← hred, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_mul]

private lemma clmOfBilin_real_apply (B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (v : ℝ) :
    continuousLinearMapOfBilin B v = B v 1 := by
  simpa only [RCLike.inner_apply, conj_trivial, one_mul] using
    continuousLinearMapOfBilin_apply (𝕜 := ℝ) B v 1

/-- **TDHO Herglotz Jacobi differential operator**: on `[0, tf]`, `herglotzJacobiOp` for
`tdhoLagrangian freq γ` reduces to `-b''(t) + tdhoEffectivePotential freq γ tf t * b(t)`. -/
theorem tdho_herglotzJacobiOp_apply {freq γ : ℝ → ℝ} (hfreq : ContDiff ℝ 2 freq)
    (hγ : ContDiff ℝ 2 γ) (x S₀ b : ℝ → ℝ) {tf t : ℝ} (htf : 0 < tf) (ht : t ∈ Icc 0 tf) :
    herglotzJacobiOp (tdhoLagrangian freq γ) x S₀ 0 tf b t =
      -derivWithin (derivWithin b (Icc 0 tf)) (Icc 0 tf) t +
        tdhoEffectivePotential freq γ tf t * b t := by
  rw [herglotzJacobiOp_def]; dsimp only
  have hP : (fun τ ↦ continuousLinearMapOfBilin
      (herglotzP (tdhoLagrangian freq γ) (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ))
      (derivWithin b (Icc 0 tf) τ)) = derivWithin b (Icc 0 tf) := by
    ext τ; rw [clmOfBilin_real_apply, tdhoLagrangian_def, herglotzP_potentialDamping_1D]; ring
  have hQ0 : ∀ z, herglotzQ (tdhoLagrangian freq γ) z = 0 := fun z ↦ by
    rw [tdhoLagrangian_def]; exact herglotzQ_potentialDamping_1D (contDiff_tdhoU hfreq) z
  have hQ1 : (fun τ ↦ continuousLinearMapOfBilin
      (herglotzQ (tdhoLagrangian freq γ) (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)) (b τ)) = 0 :=
    funext fun τ ↦ by rw [hQ0, clmOfBilin_real_apply]; simp
  rw [hP, hQ1, hQ0, derivWithin_zero, clmOfBilin_real_apply, clmOfBilin_real_apply,
    tdho_herglotzR_apply_bilin hfreq (hγ.of_le one_le_two) x S₀ htf ht]
  simp only [ContinuousLinearMap.flip_apply, zero_apply, Pi.zero_apply]; ring

/-- Equivalence between the TDHO action eigenvalue equation `herglotzJacobiOp b = λ b` for a `C²`
mode `b` on `[0, tf]` and `ODE.IsSturmLiouvilleSolOn` with potential
`q(t) = -tdhoEffectivePotential freq γ tf t + λ`. -/
theorem tdho_action_eigenvalue_iff_sturmLiouville {freq γ x S₀ b : ℝ → ℝ} {tf lam : ℝ}
    (htf : 0 < tf) (hfreq : ContDiff ℝ 2 freq) (hγ : ContDiff ℝ 2 γ)
    (hb : ContDiffOn ℝ 2 b (Icc 0 tf)) :
    (∀ t ∈ Icc 0 tf, herglotzJacobiOp (tdhoLagrangian freq γ) x S₀ 0 tf b t = lam * b t) ↔
      ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1)
        (fun t ↦ -tdhoEffectivePotential freq γ tf t + lam)
        b (derivWithin b (Icc 0 tf)) (Icc 0 tf) := by
  have hu := uniqueDiffOn_Icc htf
  have hb1 : ContDiffOn ℝ 1 (derivWithin b (Icc 0 tf)) (Icc 0 tf) := hb.derivWithin hu le_rfl
  rw [ODE.isSturmLiouvilleSolOn_iff]
  refine forall₂_congr fun t ht ↦ ?_
  rw [tdho_herglotzJacobiOp_apply hfreq hγ x S₀ b htf ht]
  have hdb : HasDerivWithinAt b (derivWithin b (Icc 0 tf) t / 1) (Icc 0 tf) t := by
    simpa only [div_one] using
      ((hb.of_le one_le_two).differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hdb2_base : HasDerivWithinAt (derivWithin b (Icc 0 tf))
      (derivWithin (derivWithin b (Icc 0 tf)) (Icc 0 tf) t) (Icc 0 tf) t :=
    (hb1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  exact ⟨fun heq ↦ ⟨zero_lt_one, hdb, hdb2_base.congr_deriv (by linarith)⟩,
    fun ⟨_, _, hdb2⟩ ↦ by linarith [hdb2.derivWithin (hu t ht)]⟩

end TDHOHerglotz

/-! ### 2. First-Order Taylor Linearization and Dimensionless Scale-Independent Hamiltonian -/

section TaylorAndRescaling

/-- Explicit `O(t²)` first-order Taylor remainder bound around `0` for any `C²` profile `f` whose
second derivative is bounded by `M` on `[0, tf]`. -/
theorem taylor_linear_remainder_le {f : ℝ → ℝ} {tf M : ℝ} (hf : ContDiff ℝ 2 f)
    (hM : ∀ s ∈ Icc 0 tf, |deriv (deriv f) s| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 tf) :
    |f t - (f 0 + t * deriv f 0)| ≤ (M / 2) * t ^ 2 := by
  have hf1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2
  have hf2_cont : Continuous (deriv (deriv f)) := (contDiff_one_iff_deriv.mp hf1).2
  let g : ℝ → ℝ := fun s ↦ f s - (f 0 + s * deriv f 0)
  have hg_d : ∀ s : ℝ, HasDerivAt g (deriv f s - deriv f 0) s := fun s ↦
    ((hf.differentiable two_ne_zero s).hasDerivAt.sub
      (((hasDerivAt_id s).mul_const (deriv f 0)).const_add (f 0))).congr_deriv (by ring)
  have hg'_bound : ∀ τ ∈ Icc 0 t, |deriv f τ - deriv f 0| ≤ M * τ := fun τ hτ ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hf1.differentiable one_ne_zero s).hasDerivAt) (hf2_cont.intervalIntegrable 0 τ)
    rw [← hftc, ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun s hs ↦ by
      rw [uIoc_of_le hτ.1] at hs; rw [Real.norm_eq_abs]
      exact hM s ⟨hs.1.le, (hs.2.trans hτ.2).trans ht.2⟩
    simpa [abs_of_nonneg hτ.1] using hle
  have hftc_g := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hg_d τ)
    ((hf1.continuous.sub continuous_const).intervalIntegrable 0 t)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc_g
  have hnorm_le : |g t| ≤ ∫ τ in (0 : ℝ)..t, M * τ := by
    rw [← hftc_g, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    exact intervalIntegral.integral_mono_on ht.1
      ((hf1.continuous.sub continuous_const).norm.intervalIntegrable 0 t)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 t)
      fun τ hτ ↦ by simpa only [Real.norm_eq_abs] using hg'_bound τ hτ
  have hint_lin : (∫ τ in (0 : ℝ)..t, M * τ) = (M / 2) * t ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  simpa only [g, hint_lin] using hnorm_le

/-- Joint `O(t²)` Taylor linearization bound on `[0, tf]` for any `C²` frequency `freq`
and damping profile `γ` around `t = 0`. -/
theorem tdho_taylor_linear_approx_bound {freq γ : ℝ → ℝ} (tf : ℝ)
    (hfreq : ContDiff ℝ 2 freq) (hγ : ContDiff ℝ 2 γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 tf,
      |freq t - (freq 0 + t * deriv freq 0)| ≤ C * t ^ 2 ∧
      |γ t - (γ 0 + t * deriv γ 0)| ≤ C * t ^ 2 := by
  have hf2 : Continuous (deriv (deriv freq)) :=
    (contDiff_one_iff_deriv.mp ((contDiff_succ_iff_deriv (n := 1)).mp hfreq).2.2).2
  have hg2 : Continuous (deriv (deriv γ)) :=
    (contDiff_one_iff_deriv.mp ((contDiff_succ_iff_deriv (n := 1)).mp hγ).2.2).2
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf2.continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg2.continuousOn
  let M := max (max Mf Mg) 0
  refine ⟨M / 2, by positivity, fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact taylor_linear_remainder_le hfreq (fun s hs ↦ (Real.norm_eq_abs _ ▸ hMf s hs).trans
      ((le_max_left Mf Mg).trans (le_max_left _ 0))) ht
  · exact taylor_linear_remainder_le hγ (fun s hs ↦ (Real.norm_eq_abs _ ▸ hMg s hs).trans
      ((le_max_right Mf Mg).trans (le_max_left _ 0))) ht

/-- Exact reduction of `tdhoEffectivePotential` to `tdhoLinearEffectivePotential` for affine
frequency `freq(t) = ω₀ + ω₀' t` and damping `γ(t) = γ₀ + γ₀' t` on `[0, tf]` (`0 < tf`). -/
theorem tdhoEffectivePotential_linear_eq (ω₀ ω₀' γ₀ γ₀' : ℝ) {tf t : ℝ} (htf : 0 < tf)
    (ht : t ∈ Icc 0 tf) :
    tdhoEffectivePotential (fun τ ↦ ω₀ + ω₀' * τ) (fun τ ↦ γ₀ + γ₀' * τ) tf t =
      tdhoLinearEffectivePotential ω₀ ω₀' γ₀ γ₀' t := by
  rw [tdhoEffectivePotential_def, tdhoLinearEffectivePotential_def]
  have hd : HasDerivWithinAt (fun τ : ℝ ↦ γ₀ + γ₀' * τ) γ₀' (Icc 0 tf) t := by
    simpa using ((hasDerivWithinAt_id t (Icc 0 tf)).const_mul γ₀').const_add γ₀
  rw [hd.derivWithin (uniqueDiffOn_Icc htf t ht)]; ring

/-- Action eigenvalue differential operator for the linearized TDHO on `[0, tf]`, matching the
effective quadratic-well Schrödinger operator `-b'' + tdhoLinearEffectivePotential b`. -/
theorem tdho_linear_herglotzJacobiOp_apply (ω₀ ω₀' γ₀ γ₀' : ℝ) (x S₀ b : ℝ → ℝ) {tf t : ℝ}
    (htf : 0 < tf) (ht : t ∈ Icc 0 tf) :
    herglotzJacobiOp (tdhoLagrangian (fun τ ↦ ω₀ + ω₀' * τ) (fun τ ↦ γ₀ + γ₀' * τ))
        x S₀ 0 tf b t =
      -derivWithin (derivWithin b (Icc 0 tf)) (Icc 0 tf) t +
        tdhoLinearEffectivePotential ω₀ ω₀' γ₀ γ₀' t * b t := by
  rw [tdho_herglotzJacobiOp_apply (by fun_prop) (by fun_prop) x S₀ b htf ht,
    tdhoEffectivePotential_linear_eq ω₀ ω₀' γ₀ γ₀' htf ht]

/-- Dimensionless rescaling of `tdhoLinearEffectivePotential` by `ω₀²` (`ω₀ ≠ 0`) under
`s = ω₀ t`. -/
theorem tdhoLinearEffectivePotential_div_sq {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (ω₀' γ₀ γ₀' t : ℝ) :
    tdhoLinearEffectivePotential ω₀ ω₀' γ₀ γ₀' t / ω₀ ^ 2 =
      tdhoScaleIndepPotential ω₀ ω₀' γ₀ γ₀' (ω₀ * t) := by
  rw [tdhoLinearEffectivePotential_def, tdhoScaleIndepPotential_def]; field_simp [hω₀]

private lemma derivWithin_comp_const_mul_Icc {ω₀ tf : ℝ} (hω₀ : 0 < ω₀) (htf : 0 < tf)
    {F : ℝ → ℝ} (hF : DifferentiableOn ℝ F (Icc 0 (ω₀ * tf))) {t : ℝ} (ht : t ∈ Icc 0 tf) :
    derivWithin (fun τ ↦ F (ω₀ * τ)) (Icc 0 tf) t =
      ω₀ * derivWithin F (Icc 0 (ω₀ * tf)) (ω₀ * t) := by
  have hmap : MapsTo (fun τ ↦ ω₀ * τ) (Icc 0 tf) (Icc 0 (ω₀ * tf)) :=
    fun τ hτ ↦ ⟨mul_nonneg hω₀.le hτ.1, mul_le_mul_of_nonneg_left hτ.2 hω₀.le⟩
  have hd_in : HasDerivWithinAt (fun τ ↦ ω₀ * τ) ω₀ (Icc 0 tf) t := by
    simpa using (hasDerivWithinAt_id t (Icc 0 tf)).const_mul ω₀
  have hd_F : HasDerivWithinAt F (derivWithin F (Icc 0 (ω₀ * tf)) (ω₀ * t))
      (Icc 0 (ω₀ * tf)) (ω₀ * t) := (hF (ω₀ * t) (hmap ht)).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun τ ↦ F (ω₀ * τ))
      (derivWithin F (Icc 0 (ω₀ * tf)) (ω₀ * t) * ω₀) (Icc 0 tf) t := hd_F.comp t hd_in hmap
  rw [hcomp.derivWithin (uniqueDiffOn_Icc htf t ht), mul_comm]

/-- **Dimensionless rescaling of the linearized TDHO Schrödinger operator**: for `0 < ω₀`,
`0 < tf`, and `B ∈ C²([0, ω₀ tf])`, setting `b(t) := B(ω₀ t)` transforms
`(-b'' + 𝒰(t) b) / ω₀²` into `-B''(ω₀ t) + tdhoScaleIndepPotential(ω₀ t) B(ω₀ t)`. -/
theorem tdho_scaleIndep_hamiltonian_rescale {ω₀ tf : ℝ} (hω₀ : 0 < ω₀) (htf : 0 < tf)
    (ω₀' γ₀ γ₀' : ℝ) {B : ℝ → ℝ} (hB : ContDiffOn ℝ 2 B (Icc 0 (ω₀ * tf))) {t : ℝ}
    (ht : t ∈ Icc 0 tf) :
    let b : ℝ → ℝ := fun τ ↦ B (ω₀ * τ)
    (-derivWithin (derivWithin b (Icc 0 tf)) (Icc 0 tf) t +
        tdhoLinearEffectivePotential ω₀ ω₀' γ₀ γ₀' t * b t) / ω₀ ^ 2 =
      -derivWithin (derivWithin B (Icc 0 (ω₀ * tf))) (Icc 0 (ω₀ * tf)) (ω₀ * t) +
        tdhoScaleIndepPotential ω₀ ω₀' γ₀ γ₀' (ω₀ * t) * B (ω₀ * t) := by
  intro b
  have hB1 : ContDiffOn ℝ 1 (derivWithin B (Icc 0 (ω₀ * tf))) (Icc 0 (ω₀ * tf)) :=
    hB.derivWithin (uniqueDiffOn_Icc (mul_pos hω₀ htf)) le_rfl
  have hd1 : EqOn (derivWithin b (Icc 0 tf))
      (fun τ ↦ ω₀ * derivWithin B (Icc 0 (ω₀ * tf)) (ω₀ * τ)) (Icc 0 tf) :=
    fun τ hτ ↦ derivWithin_comp_const_mul_Icc hω₀ htf
      ((hB.of_le one_le_two).differentiableOn one_ne_zero) hτ
  have hd2_step : derivWithin (derivWithin b (Icc 0 tf)) (Icc 0 tf) t =
      derivWithin (fun τ ↦ ω₀ * derivWithin B (Icc 0 (ω₀ * tf)) (ω₀ * τ)) (Icc 0 tf) t :=
    Filter.EventuallyEq.derivWithin_eq (eventually_nhdsWithin_of_forall hd1) (hd1 ht)
  have hmap : MapsTo (fun τ ↦ ω₀ * τ) (Icc 0 tf) (Icc 0 (ω₀ * tf)) :=
    fun τ hτ ↦ ⟨mul_nonneg hω₀.le hτ.1, mul_le_mul_of_nonneg_left hτ.2 hω₀.le⟩
  have hdiff_inner : DifferentiableWithinAt ℝ
      (fun τ ↦ derivWithin B (Icc 0 (ω₀ * tf)) (ω₀ * τ)) (Icc 0 tf) t := by
    exact (hB1.differentiableOn one_ne_zero (ω₀ * t) (hmap ht)).comp t
      ((differentiableWithinAt_id).const_mul ω₀) hmap
  rw [hd2_step, derivWithin_const_mul _ hdiff_inner,
    derivWithin_comp_const_mul_Icc hω₀ htf (hB1.differentiableOn one_ne_zero) ht]
  have hpot_eq : tdhoLinearEffectivePotential ω₀ ω₀' γ₀ γ₀' t =
      ω₀ ^ 2 * tdhoScaleIndepPotential ω₀ ω₀' γ₀ γ₀' (ω₀ * t) := by
    rw [← tdhoLinearEffectivePotential_div_sq hω₀.ne' ω₀' γ₀ γ₀' t]; field_simp [hω₀.ne']
  rw [hpot_eq]; dsimp only [b]; field_simp [hω₀.ne']

/-- Dimensionless rescaling `s = ω₀ t` (`0 < ω₀`, `0 < tf`) of `Variational.sturmQuadForm` for the
linearized TDHO potential. -/
theorem tdho_sturmQuadForm_rescale {ω₀ tf : ℝ} (hω₀ : 0 < ω₀) (htf : 0 < tf)
    (ω₀' γ₀ γ₀' : ℝ) {Ψ : ℝ → ℝ} (hΨ : ContDiffOn ℝ 1 Ψ (Icc 0 (ω₀ * tf))) :
    sturmQuadForm (fun _ ↦ 1) (fun t ↦ -tdhoLinearEffectivePotential ω₀ ω₀' γ₀ γ₀' t)
        (fun t ↦ Ψ (ω₀ * t)) 0 tf =
      ω₀ * sturmQuadForm (fun _ ↦ 1) (fun s ↦ -tdhoScaleIndepPotential ω₀ ω₀' γ₀ γ₀' s)
        Ψ 0 (ω₀ * tf) := by
  rw [sturmQuadForm_def, sturmQuadForm_def]
  let g : ℝ → ℝ := fun s ↦
    1 * derivWithin Ψ (Icc 0 (ω₀ * tf)) s ^ 2 -
      (-tdhoScaleIndepPotential ω₀ ω₀' γ₀ γ₀' s) * Ψ s ^ 2
  have hcongr : (∫ t in (0 : ℝ)..tf,
      (1 * derivWithin (fun τ ↦ Ψ (ω₀ * τ)) (Icc 0 tf) t ^ 2 -
        (-tdhoLinearEffectivePotential ω₀ ω₀' γ₀ γ₀' t) * Ψ (ω₀ * t) ^ 2)) =
      ∫ t in (0 : ℝ)..tf, ω₀ ^ 2 * g (ω₀ * t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [derivWithin_comp_const_mul_Icc hω₀ htf (hΨ.differentiableOn one_ne_zero)
      (uIcc_of_le htf.le ▸ ht)]
    have hpot : tdhoLinearEffectivePotential ω₀ ω₀' γ₀ γ₀' t =
        ω₀ ^ 2 * tdhoScaleIndepPotential ω₀ ω₀' γ₀ γ₀' (ω₀ * t) := by
      rw [← tdhoLinearEffectivePotential_div_sq hω₀.ne' ω₀' γ₀ γ₀' t]; field_simp [hω₀.ne']
    rw [hpot]; dsimp only [g]; ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun s ↦ g s) hω₀.ne', mul_zero]
  dsimp only [g, smul_eq_mul]; field_simp [hω₀.ne']

/-- **Dimensionless rescaling of the Sturm–Liouville Rayleigh quotient**: for `0 < ω₀`, `0 < tf`,
and `Ψ ∈ C¹([0, ω₀ tf])`, setting `ψ(t) := Ψ(ω₀ t)` yields
`sturmRayleighQuotient ... ψ 0 tf / ω₀² = sturmRayleighQuotient ... Ψ 0 (ω₀ tf)`. -/
theorem tdho_sturmRayleighQuotient_rescale {ω₀ tf : ℝ} (hω₀ : 0 < ω₀) (htf : 0 < tf)
    (ω₀' γ₀ γ₀' : ℝ) {Ψ : ℝ → ℝ} (hΨ : ContDiffOn ℝ 1 Ψ (Icc 0 (ω₀ * tf))) :
    sturmRayleighQuotient (fun _ ↦ 1) (fun t ↦ -tdhoLinearEffectivePotential ω₀ ω₀' γ₀ γ₀' t)
        (fun t ↦ Ψ (ω₀ * t)) 0 tf / ω₀ ^ 2 =
      sturmRayleighQuotient (fun _ ↦ 1) (fun s ↦ -tdhoScaleIndepPotential ω₀ ω₀' γ₀ γ₀' s)
        Ψ 0 (ω₀ * tf) := by
  rw [sturmRayleighQuotient_def, sturmRayleighQuotient_def,
    tdho_sturmQuadForm_rescale hω₀ htf ω₀' γ₀ γ₀' hΨ]
  have hden : (∫ t in (0 : ℝ)..tf, Ψ (ω₀ * t) ^ 2) =
      ω₀⁻¹ * ∫ s in (0 : ℝ)..(ω₀ * tf), Ψ s ^ 2 := by
    simpa only [mul_zero, smul_eq_mul] using
      intervalIntegral.integral_comp_mul_left (fun s ↦ Ψ s ^ 2) hω₀.ne' (a := 0) (b := tf)
  rw [hden]
  by_cases hN : (∫ s in (0 : ℝ)..(ω₀ * tf), Ψ s ^ 2) = 0
  · simp [hN]
  · field_simp [hω₀.ne', hN]

/-- Dimensionless initial-velocity relation `dx / d(ω₀ t)|_{t = 0} = x'(0) / ω₀` (`ω₀ ≠ 0`). -/
theorem tdho_scaled_initial_velocity {x : ℝ → ℝ} {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0)
    (hx : DifferentiableAt ℝ x 0) :
    deriv (fun s ↦ x (s / ω₀)) 0 = deriv x 0 / ω₀ := by
  have hx' : HasDerivAt x (deriv x 0) (0 / ω₀) := by simpa only [zero_div] using hx.hasDerivAt
  have hcomp : HasDerivAt (fun s ↦ x (s / ω₀)) (deriv x 0 * (1 / ω₀)) 0 :=
    hx'.comp 0 ((hasDerivAt_id 0).div_const ω₀)
  rw [hcomp.deriv]; field_simp [hω₀]

end TaylorAndRescaling

/-! ### 3. Rayleigh–Ritz Variational Upper Bound and Trial Wavefunction Hierarchy `ψ₁, …, ψ₆` -/

section RayleighRitzAndTrialFunctions

/-- **TDHO Rayleigh–Ritz variational ground-eigenvalue bound and equality characterization**:
if `φ` is a positive Dirichlet ground eigenfunction of `-φ'' + U_eff φ = λ₁ φ` on `[0, tf]`, then
every nontrivial `C¹` Dirichlet trial wavefunction `ψ` satisfies
`λ₁ ≤ sturmRayleighQuotient 1 (-U_eff) ψ 0 tf`, with equality iff `ψ` is a scalar multiple of `φ`
on `[0, tf]`. -/
theorem tdho_rayleigh_ritz_bound {U_eff φ φ₁ ψ : ℝ → ℝ} {tf lam₁ : ℝ} (htf : 0 < tf)
    (hU : ContinuousOn U_eff (Icc 0 tf))
    (hφ : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ -U_eff t + lam₁) φ φ₁ (Icc 0 tf))
    (hφ_pos : ∀ t ∈ Ioo 0 tf, 0 < φ t) (hφ0 : φ 0 = 0) (hφtf : φ tf = 0)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 tf)) (hψ0 : ψ 0 = 0) (hψtf : ψ tf = 0)
    (hψ_ne : ∃ t ∈ Icc 0 tf, ψ t ≠ 0) :
    lam₁ ≤ sturmRayleighQuotient (fun _ ↦ 1) (fun t ↦ -U_eff t) ψ 0 tf ∧
      (sturmRayleighQuotient (fun _ ↦ 1) (fun t ↦ -U_eff t) ψ 0 tf = lam₁ ↔
        ∃ c : ℝ, ∀ t ∈ Icc 0 tf, ψ t = c * φ t) := by
  refine ⟨rayleigh_le_sturmRayleighQuotient htf continuousOn_const hU.neg hφ hφ_pos hψ hψ0 hψtf
    hψ_ne, ?_⟩
  rw [sturmRayleighQuotient_eq_eigenvalue_iff (p := fun _ ↦ 1) (q := fun t ↦ -U_eff t)
    htf continuousOn_const hU.neg hφ hφ_pos hφ0 hφtf hψ hψ0 hψtf hψ_ne]
  refine ⟨fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, fun hc0 ↦ ?_, hc⟩⟩
  obtain ⟨t, ht, hne⟩ := hψ_ne
  exact hne (by simpa only [hc0, zero_mul] using hc t ht)

private lemma sin_pi_self_div {tf : ℝ} (htf : tf ≠ 0) : Real.sin (Real.pi * tf / tf) = 0 := by
  rw [mul_div_assoc, div_self htf, mul_one, Real.sin_pi]

/-- Smoothness (`ContDiff ℝ ⊤`) of `tdhoTrialPsi1`. -/
theorem contDiff_tdhoTrialPsi1 (N α tf : ℝ) : ContDiff ℝ ⊤ (tdhoTrialPsi1 N α tf) := by
  rw [show tdhoTrialPsi1 N α tf = _ from funext (tdhoTrialPsi1_def N α tf)]; fun_prop

/-- Smoothness (`ContDiff ℝ ⊤`) of `tdhoTrialPsi2`. -/
theorem contDiff_tdhoTrialPsi2 (N α tf : ℝ) : ContDiff ℝ ⊤ (tdhoTrialPsi2 N α tf) := by
  rw [show tdhoTrialPsi2 N α tf = _ from funext (tdhoTrialPsi2_def N α tf)]; fun_prop

/-- Smoothness (`ContDiff ℝ ⊤`) of `tdhoTrialPsi3`. -/
theorem contDiff_tdhoTrialPsi3 (N α tf : ℝ) : ContDiff ℝ ⊤ (tdhoTrialPsi3 N α tf) := by
  rw [show tdhoTrialPsi3 N α tf = _ from funext (tdhoTrialPsi3_def N α tf)]; fun_prop

/-- Smoothness (`ContDiff ℝ ⊤`) of `tdhoTrialPsi4`. -/
theorem contDiff_tdhoTrialPsi4 (N α β tf : ℝ) : ContDiff ℝ ⊤ (tdhoTrialPsi4 N α β tf) := by
  rw [show tdhoTrialPsi4 N α β tf = _ from funext (tdhoTrialPsi4_def N α β tf)]; fun_prop

/-- Smoothness (`ContDiff ℝ ⊤`) of `tdhoTrialPsi5`. -/
theorem contDiff_tdhoTrialPsi5 (N α β γ tf : ℝ) : ContDiff ℝ ⊤ (tdhoTrialPsi5 N α β γ tf) := by
  rw [show tdhoTrialPsi5 N α β γ tf = _ from funext (tdhoTrialPsi5_def N α β γ tf)]; fun_prop

/-- Smoothness (`ContDiff ℝ ⊤`) of `tdhoTrialPsi6`. -/
theorem contDiff_tdhoTrialPsi6 (N α β γ δ tf : ℝ) :
    ContDiff ℝ ⊤ (tdhoTrialPsi6 N α β γ δ tf) := by
  rw [show tdhoTrialPsi6 N α β γ δ tf = _ from funext (tdhoTrialPsi6_def N α β γ δ tf)]; fun_prop

@[simp, grind =]
theorem tdhoTrialPsi1_zero (N α tf : ℝ) : tdhoTrialPsi1 N α tf 0 = 0 := by
  simp [tdhoTrialPsi1_def]

@[simp, grind =]
theorem tdhoTrialPsi1_right (N α : ℝ) {tf : ℝ} (htf : tf ≠ 0) :
    tdhoTrialPsi1 N α tf tf = 0 := by
  rw [tdhoTrialPsi1_def, sin_pi_self_div htf, mul_zero]

@[simp, grind =]
theorem tdhoTrialPsi2_zero (N α tf : ℝ) : tdhoTrialPsi2 N α tf 0 = 0 := by
  simp [tdhoTrialPsi2_def]

@[simp, grind =]
theorem tdhoTrialPsi2_right (N α : ℝ) {tf : ℝ} (htf : tf ≠ 0) :
    tdhoTrialPsi2 N α tf tf = 0 := by
  rw [tdhoTrialPsi2_def, sin_pi_self_div htf, mul_zero]

@[simp, grind =]
theorem tdhoTrialPsi3_zero (N α tf : ℝ) : tdhoTrialPsi3 N α tf 0 = 0 := by
  simp [tdhoTrialPsi3_def]

@[simp, grind =]
theorem tdhoTrialPsi3_right (N α : ℝ) {tf : ℝ} (htf : tf ≠ 0) :
    tdhoTrialPsi3 N α tf tf = 0 := by
  rw [tdhoTrialPsi3_def, sin_pi_self_div htf, mul_zero]

@[simp, grind =]
theorem tdhoTrialPsi4_zero (N α β tf : ℝ) : tdhoTrialPsi4 N α β tf 0 = 0 := by
  simp [tdhoTrialPsi4_def]

@[simp, grind =]
theorem tdhoTrialPsi4_right (N α β : ℝ) {tf : ℝ} (htf : tf ≠ 0) :
    tdhoTrialPsi4 N α β tf tf = 0 := by
  rw [tdhoTrialPsi4_def, sin_pi_self_div htf, mul_zero]

@[simp, grind =]
theorem tdhoTrialPsi5_zero (N α β γ tf : ℝ) : tdhoTrialPsi5 N α β γ tf 0 = 0 := by
  simp [tdhoTrialPsi5_def]

@[simp, grind =]
theorem tdhoTrialPsi5_right (N α β γ : ℝ) {tf : ℝ} (htf : tf ≠ 0) :
    tdhoTrialPsi5 N α β γ tf tf = 0 := by
  rw [tdhoTrialPsi5_def, sin_pi_self_div htf, mul_zero]

@[simp, grind =]
theorem tdhoTrialPsi6_zero (N α β γ δ tf : ℝ) : tdhoTrialPsi6 N α β γ δ tf 0 = 0 := by
  simp [tdhoTrialPsi6_def]

@[simp, grind =]
theorem tdhoTrialPsi6_right (N α β γ δ : ℝ) {tf : ℝ} (htf : tf ≠ 0) :
    tdhoTrialPsi6 N α β γ δ tf tf = 0 := by
  rw [tdhoTrialPsi6_def, sin_pi_self_div htf, mul_zero]

/-- Scalar-multiple factorization `tdhoTrialPsi1 N α tf = N • tdhoTrialPsi1 1 α tf`. -/
theorem tdhoTrialPsi1_smul (N α tf : ℝ) : tdhoTrialPsi1 N α tf = N • tdhoTrialPsi1 1 α tf := by
  ext t; rw [Pi.smul_apply, smul_eq_mul, tdhoTrialPsi1_def, tdhoTrialPsi1_def]; ring

/-- Scalar-multiple factorization `tdhoTrialPsi2 N α tf = N • tdhoTrialPsi2 1 α tf`. -/
theorem tdhoTrialPsi2_smul (N α tf : ℝ) : tdhoTrialPsi2 N α tf = N • tdhoTrialPsi2 1 α tf := by
  ext t; rw [Pi.smul_apply, smul_eq_mul, tdhoTrialPsi2_def, tdhoTrialPsi2_def]; ring

/-- Scalar-multiple factorization `tdhoTrialPsi3 N α tf = N • tdhoTrialPsi3 1 α tf`. -/
theorem tdhoTrialPsi3_smul (N α tf : ℝ) : tdhoTrialPsi3 N α tf = N • tdhoTrialPsi3 1 α tf := by
  ext t; rw [Pi.smul_apply, smul_eq_mul, tdhoTrialPsi3_def, tdhoTrialPsi3_def]; ring

/-- Scalar-multiple factorization `tdhoTrialPsi4 N α β tf = N • tdhoTrialPsi4 1 α β tf`. -/
theorem tdhoTrialPsi4_smul (N α β tf : ℝ) :
    tdhoTrialPsi4 N α β tf = N • tdhoTrialPsi4 1 α β tf := by
  ext t; rw [Pi.smul_apply, smul_eq_mul, tdhoTrialPsi4_def, tdhoTrialPsi4_def]; ring

/-- Scalar-multiple factorization `tdhoTrialPsi5 N α β γ tf = N • tdhoTrialPsi5 1 α β γ tf`. -/
theorem tdhoTrialPsi5_smul (N α β γ tf : ℝ) :
    tdhoTrialPsi5 N α β γ tf = N • tdhoTrialPsi5 1 α β γ tf := by
  ext t; rw [Pi.smul_apply, smul_eq_mul, tdhoTrialPsi5_def, tdhoTrialPsi5_def]; ring

/-- Scalar-multiple factorization `tdhoTrialPsi6 N α β γ δ tf = N • tdhoTrialPsi6 1 α β γ δ tf`.
-/
theorem tdhoTrialPsi6_smul (N α β γ δ tf : ℝ) :
    tdhoTrialPsi6 N α β γ δ tf = N • tdhoTrialPsi6 1 α β γ δ tf := by
  ext t; rw [Pi.smul_apply, smul_eq_mul, tdhoTrialPsi6_def, tdhoTrialPsi6_def]; ring

/-- Normalization invariance of `sturmRayleighQuotient` across all six trial families `ψ₁, …, ψ₆`
for any `N ≠ 0`. -/
theorem sturmRayleighQuotient_tdhoTrialPsi_norm_invariant (p q : ℝ → ℝ) {N : ℝ} (hN : N ≠ 0)
    (α β γ δ tf : ℝ) :
    sturmRayleighQuotient p q (tdhoTrialPsi1 N α tf) 0 tf =
        sturmRayleighQuotient p q (tdhoTrialPsi1 1 α tf) 0 tf ∧
      sturmRayleighQuotient p q (tdhoTrialPsi2 N α tf) 0 tf =
        sturmRayleighQuotient p q (tdhoTrialPsi2 1 α tf) 0 tf ∧
      sturmRayleighQuotient p q (tdhoTrialPsi3 N α tf) 0 tf =
        sturmRayleighQuotient p q (tdhoTrialPsi3 1 α tf) 0 tf ∧
      sturmRayleighQuotient p q (tdhoTrialPsi4 N α β tf) 0 tf =
        sturmRayleighQuotient p q (tdhoTrialPsi4 1 α β tf) 0 tf ∧
      sturmRayleighQuotient p q (tdhoTrialPsi5 N α β γ tf) 0 tf =
        sturmRayleighQuotient p q (tdhoTrialPsi5 1 α β γ tf) 0 tf ∧
      sturmRayleighQuotient p q (tdhoTrialPsi6 N α β γ δ tf) 0 tf =
        sturmRayleighQuotient p q (tdhoTrialPsi6 1 α β γ δ tf) 0 tf := by
  rw [tdhoTrialPsi1_smul, tdhoTrialPsi2_smul, tdhoTrialPsi3_smul, tdhoTrialPsi4_smul,
    tdhoTrialPsi5_smul, tdhoTrialPsi6_smul]
  exact ⟨sturmRayleighQuotient_smul p q hN _ 0 tf, sturmRayleighQuotient_smul p q hN _ 0 tf,
    sturmRayleighQuotient_smul p q hN _ 0 tf, sturmRayleighQuotient_smul p q hN _ 0 tf,
    sturmRayleighQuotient_smul p q hN _ 0 tf, sturmRayleighQuotient_smul p q hN _ 0 tf⟩

/-- Variational hierarchy embedding `ψ₁ ⊆ ψ₄`: `tdhoTrialPsi1 N α tf = tdhoTrialPsi4 N 1 α tf`. -/
theorem tdhoTrialPsi1_eq_tdhoTrialPsi4 (N α tf : ℝ) :
    tdhoTrialPsi1 N α tf = tdhoTrialPsi4 N 1 α tf := by
  ext t; rw [tdhoTrialPsi1_def, tdhoTrialPsi4_def]

/-- Variational hierarchy embedding `ψ₄ ⊆ ψ₅`:
`tdhoTrialPsi4 N α β tf = tdhoTrialPsi5 N α β 0 tf`. -/
theorem tdhoTrialPsi4_eq_tdhoTrialPsi5 (N α β tf : ℝ) :
    tdhoTrialPsi4 N α β tf = tdhoTrialPsi5 N α β 0 tf := by
  ext t; rw [tdhoTrialPsi4_def, tdhoTrialPsi5_def]; ring

/-- Variational hierarchy embedding `ψ₅ ⊆ ψ₆`:
`tdhoTrialPsi5 N α β γ tf = tdhoTrialPsi6 N α β γ 0 tf`. -/
theorem tdhoTrialPsi5_eq_tdhoTrialPsi6 (N α β γ tf : ℝ) :
    tdhoTrialPsi5 N α β γ tf = tdhoTrialPsi6 N α β γ 0 tf := by
  ext t; rw [tdhoTrialPsi5_def, tdhoTrialPsi6_def]; ring

end RayleighRitzAndTrialFunctions

/-! ### 4. Analytical Proof of the Benchmark Kinetic Focus and Trajectory Intersection -/

section BenchmarkKineticFocus

/-- Global fundamental velocity solution `u(t)` of `u'' + γ(t) u' + freq(t)² u = 0` with initial
data `u(0) = 0`, `u'(0) = 1`, defined via `ODE.nonautFlowGlobal` on phase space `ℝ × ℝ`. -/
def tdhoFundamentalSol (freq γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (ODE.nonautFlowGlobal (fun τ (z : ℝ × ℝ) ↦ (z.2, -γ τ * z.2 - freq τ ^ 2 * z.1)) 0
    (0, 1) t).1

/-- Definitional unfolding of `tdhoFundamentalSol`. -/
theorem tdhoFundamentalSol_def (freq γ : ℝ → ℝ) :
    tdhoFundamentalSol freq γ = fun t ↦
      (ODE.nonautFlowGlobal (fun τ (z : ℝ × ℝ) ↦ (z.2, -γ τ * z.2 - freq τ ^ 2 * z.1)) 0
        (0, 1) t).1 := by rfl

@[simp, grind =]
theorem tdhoFundamentalSol_zero (freq γ : ℝ → ℝ) : tdhoFundamentalSol freq γ 0 = 0 := by
  rw [tdhoFundamentalSol_def]; dsimp only; rw [ODE.nonautFlowGlobal_init]

/-- Velocity-parametrized TDHO trajectory family `X(v₀, t) = v₀ * tdhoFundamentalSol freq γ t`
starting at `X(v₀, 0) = 0` with initial velocity `∂_t X(v₀, 0) = v₀`. -/
def tdhoTrajectoryFamily (freq γ : ℝ → ℝ) (v₀ t : ℝ) : ℝ :=
  v₀ * tdhoFundamentalSol freq γ t

/-- Definitional unfolding of `tdhoTrajectoryFamily`. -/
theorem tdhoTrajectoryFamily_def (freq γ : ℝ → ℝ) :
    tdhoTrajectoryFamily freq γ = fun v₀ t ↦ v₀ * tdhoFundamentalSol freq γ t := by
  ext v₀ t; rfl

@[simp, grind =]
theorem tdhoTrajectoryFamily_apply (freq γ : ℝ → ℝ) (v₀ t : ℝ) :
    tdhoTrajectoryFamily freq γ v₀ t = v₀ * tdhoFundamentalSol freq γ t := by
  change (fun v τ ↦ tdhoTrajectoryFamily freq γ v τ) v₀ t = _; rw [tdhoTrajectoryFamily_def]

/-- Initial-time displacement `tdhoTrajectoryFamily freq γ v₀ 0 = 0`. -/
theorem tdhoTrajectoryFamily_zero_time (freq γ : ℝ → ℝ) (v₀ : ℝ) :
    tdhoTrajectoryFamily freq γ v₀ 0 = 0 := by
  simp [tdhoTrajectoryFamily_apply]

/-- Zero-initial-velocity trajectory `tdhoTrajectoryFamily freq γ 0 t = 0`. -/
theorem tdhoTrajectoryFamily_zero_vel (freq γ : ℝ → ℝ) (t : ℝ) :
    tdhoTrajectoryFamily freq γ 0 t = 0 := by
  simp [tdhoTrajectoryFamily_apply]

private lemma hasDerivAt_tdhoFlowGlobal {freq γ : ℝ → ℝ} (hfreq : Continuous freq)
    (hγ : Continuous γ) (t : ℝ) :
    let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun τ z ↦ (z.2, -γ τ * z.2 - freq τ ^ 2 * z.1)
    HasDerivAt (ODE.nonautFlowGlobal F 0 (0, 1))
      (F t (ODE.nonautFlowGlobal F 0 (0, 1) t)) t := by
  intro F
  let a := min 0 t - 1; let b := max 0 t + 1
  have ht0 : (0 : ℝ) ∈ Icc a b := ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
  have ht : t ∈ Ioo a b := ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩
  have hcont : Continuous (Function.uncurry F) := by
    have heq : Function.uncurry F =
        fun p : ℝ × (ℝ × ℝ) ↦ (p.2.2, -γ p.1 * p.2.2 - freq p.1 ^ 2 * p.2.1) := by
      ext ⟨τ, u, v⟩ <;> rfl
    rw [heq]; fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    (hγ.norm.add (hfreq.pow 2)).continuousOn
  let K := max 1 (max M 0)
  have hlip : ∀ τ ∈ Icc a b, ∀ x y : ℝ × ℝ, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖ := by
    intro τ hτ x y
    have hcoeff : |γ τ| + freq τ ^ 2 ≤ K := by
      have h1 : |(|γ τ| + freq τ ^ 2)| ≤ M := by
        simpa only [Real.norm_eq_abs, Pi.add_apply, Pi.pow_apply] using hM τ hτ
      rw [abs_of_nonneg (by positivity)] at h1
      exact h1.trans ((le_max_left M 0).trans (le_max_right 1 _))
    have hK1 : (1 : ℝ) ≤ K := le_max_left 1 _
    rw [Prod.norm_def, Prod.norm_def]
    simp only [F, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · calc |x.2 - y.2| ≤ 1 * max |x.1 - y.1| |x.2 - y.2| := by
            rw [one_mul]; exact le_max_right _ _
        _ ≤ K * max |x.1 - y.1| |x.2 - y.2| := mul_le_mul_of_nonneg_right hK1 (by positivity)
    · have htri : |-γ τ * x.2 - freq τ ^ 2 * x.1 - (-γ τ * y.2 - freq τ ^ 2 * y.1)| ≤
          |γ τ| * |x.2 - y.2| + freq τ ^ 2 * |x.1 - y.1| := by
        rw [show -γ τ * x.2 - freq τ ^ 2 * x.1 - (-γ τ * y.2 - freq τ ^ 2 * y.1) =
          -(γ τ * (x.2 - y.2)) - freq τ ^ 2 * (x.1 - y.1) by ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (freq τ))]
      calc |-γ τ * x.2 - freq τ ^ 2 * x.1 - (-γ τ * y.2 - freq τ ^ 2 * y.1)|
          ≤ |γ τ| * max |x.1 - y.1| |x.2 - y.2| +
              freq τ ^ 2 * max |x.1 - y.1| |x.2 - y.2| :=
            htri.trans (add_le_add
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)))
        _ = (|γ τ| + freq τ ^ 2) * max |x.1 - y.1| |x.2 - y.2| := by ring
        _ ≤ K * max |x.1 - y.1| |x.2 - y.2| :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
  rw [ODE.nonautFlowGlobal_eq_nonautFlow ht0 (Ioo_subset_Icc_self ht) hcont.continuousOn hlip]
  refine (ODE.hasDerivAt_nonautFlow ht0 hcont.continuousOn hlip (0, 1) ht).congr_of_eventuallyEq
    ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact ODE.nonautFlowGlobal_eq_nonautFlow ht0 hs hcont.continuousOn hlip (0, 1)

private lemma tdhoFundamentalSol_deriv_and_ode {freq γ : ℝ → ℝ} (hfreq : Continuous freq)
    (hγ : Continuous γ) :
    ContDiff ℝ 2 (tdhoFundamentalSol freq γ) ∧
      deriv (tdhoFundamentalSol freq γ) 0 = 1 ∧
      ∀ t : ℝ, HasDerivAt (deriv (tdhoFundamentalSol freq γ))
        (-γ t * deriv (tdhoFundamentalSol freq γ) t -
          freq t ^ 2 * tdhoFundamentalSol freq γ t) t := by
  let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun τ z ↦ (z.2, -γ τ * z.2 - freq τ ^ 2 * z.1)
  let flow := ODE.nonautFlowGlobal F 0 (0, 1)
  let u := tdhoFundamentalSol freq γ
  let v := fun t ↦ (flow t).2
  have hu_eq : u = fun t ↦ (flow t).1 := funext fun t ↦ congrFun (tdhoFundamentalSol_def freq γ) t
  have hu_d : ∀ t : ℝ, HasDerivAt u (v t) t := fun t ↦ by
    rw [hu_eq]; exact hasFDerivAt_fst.comp_hasDerivAt t (hasDerivAt_tdhoFlowGlobal hfreq hγ t)
  have hv_d : ∀ t : ℝ, HasDerivAt v (-γ t * v t - freq t ^ 2 * u t) t := fun t ↦
    (hasFDerivAt_snd.comp_hasDerivAt t (hasDerivAt_tdhoFlowGlobal hfreq hγ t)).congr_deriv
      (by rw [hu_eq]; rfl)
  have hdu_eq : deriv u = v := funext fun t ↦ (hu_d t).deriv
  have hv0 : v 0 = 1 := by simp [v, flow]
  have hu_diff : Differentiable ℝ u := fun t ↦ (hu_d t).differentiableAt
  have hv_diff : Differentiable ℝ v := fun t ↦ (hv_d t).differentiableAt
  have hdv_eq : deriv v = fun t ↦ -γ t * v t - freq t ^ 2 * u t := funext fun t ↦ (hv_d t).deriv
  have hv_c1 : ContDiff ℝ 1 v := contDiff_one_iff_deriv.mpr ⟨hv_diff, by
    rw [hdv_eq]; exact (hγ.neg.mul hv_diff.continuous).sub ((hfreq.pow 2).mul hu_diff.continuous)⟩
  have hu_c2 : ContDiff ℝ 2 u :=
    (contDiff_succ_iff_deriv (n := 1)).mpr ⟨hu_diff, by simp, hdu_eq ▸ hv_c1⟩
  exact ⟨hu_c2, hdu_eq ▸ hv0, fun t ↦ hdu_eq ▸ hv_d t⟩

/-- Global `C²` regularity, initial conditions `X(v₀, 0) = 0`, `X'(v₀, 0) = v₀`, TDHO equation
of motion `tdhoEoM = 0`, and Herglotz action solution for `tdhoTrajectoryFamily`. -/
theorem tdhoTrajectoryFamily_solves_eom {freq γ : ℝ → ℝ} (hfreq : Continuous freq)
    (hγ : Continuous γ) (v₀ : ℝ) {tf : ℝ} (htf : 0 < tf) (s₀ : ℝ) :
    ContDiff ℝ 2 (tdhoTrajectoryFamily freq γ v₀) ∧
      tdhoTrajectoryFamily freq γ v₀ 0 = 0 ∧
      deriv (tdhoTrajectoryFamily freq γ v₀) 0 = v₀ ∧
      (∀ t ∈ Icc 0 tf, tdhoEoM freq γ (tdhoTrajectoryFamily freq γ v₀) tf t = 0) ∧
      IsPaperHerglotzAction (tdhoLagrangian freq γ) (tdhoTrajectoryFamily freq γ v₀) tf s₀
        (tdhoAction freq γ (tdhoTrajectoryFamily freq γ v₀) tf s₀) := by
  obtain ⟨hu_c2, hdu0, hd2u⟩ := tdhoFundamentalSol_deriv_and_ode hfreq hγ
  have hX_eq : tdhoTrajectoryFamily freq γ v₀ = fun t ↦ v₀ * tdhoFundamentalSol freq γ t :=
    funext fun t ↦ tdhoTrajectoryFamily_apply freq γ v₀ t
  have hx_c2 : ContDiff ℝ 2 (tdhoTrajectoryFamily freq γ v₀) := by
    rw [hX_eq]; exact contDiff_const.mul hu_c2
  have hdx : deriv (tdhoTrajectoryFamily freq γ v₀) =
      fun t ↦ v₀ * deriv (tdhoFundamentalSol freq γ) t := funext fun t ↦ by
    rw [hX_eq]; exact ((hu_c2.differentiable two_ne_zero t).hasDerivAt.const_mul v₀).deriv
  have hd2x : ∀ t : ℝ, deriv (deriv (tdhoTrajectoryFamily freq γ v₀)) t =
      v₀ * (-γ t * deriv (tdhoFundamentalSol freq γ) t -
        freq t ^ 2 * tdhoFundamentalSol freq γ t) :=
    fun t ↦ by rw [hdx]; exact ((hd2u t).const_mul v₀).deriv
  have hu := uniqueDiffOn_Icc htf
  refine ⟨hx_c2, tdhoTrajectoryFamily_zero_time freq γ v₀,
    (congrFun hdx 0).trans (by rw [hdu0, mul_one]), fun t ht ↦ ?_,
    isPaperHerglotzAction_tdhoAction htf hfreq.continuousOn hγ.continuousOn
      (hx_c2.contDiffOn.of_le one_le_two) s₀⟩
  have hdw1 : EqOn (derivWithin (tdhoTrajectoryFamily freq γ v₀) (Icc 0 tf))
      (deriv (tdhoTrajectoryFamily freq γ v₀)) (Icc 0 tf) := fun τ hτ ↦
    (hx_c2.differentiable two_ne_zero τ).hasDerivAt.hasDerivWithinAt.derivWithin (hu τ hτ)
  have hdw2 : derivWithin (derivWithin (tdhoTrajectoryFamily freq γ v₀) (Icc 0 tf))
      (Icc 0 tf) t = deriv (deriv (tdhoTrajectoryFamily freq γ v₀)) t := by
    rw [Filter.EventuallyEq.derivWithin_eq (eventually_nhdsWithin_of_forall hdw1) (hdw1 ht)]
    have hx1 : ContDiff ℝ 1 (deriv (tdhoTrajectoryFamily freq γ v₀)) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hx_c2).2.2
    exact (hx1.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt.derivWithin (hu t ht)
  rw [tdhoEoM_apply, hdw2, hdw1 ht, hd2x t, hdx, tdhoTrajectoryFamily_apply]; ring

private lemma isSturmLiouvilleSolOn_gauge_tdhoFundamentalSol {freq γ : ℝ → ℝ}
    (hfreq : Continuous freq) (hγ : ContDiff ℝ 1 γ) {tf : ℝ} (htf : 0 < tf) :
    let u := tdhoFundamentalSol freq γ
    let E := fun t ↦ Real.exp ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, γ s)
    let η := fun t ↦ E t * u t
    let η₁ := fun t ↦ E t * (deriv u t + (1 / 2 : ℝ) * γ t * u t)
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ -tdhoEffectivePotential freq γ tf t)
      η η₁ (Icc 0 tf) ∧ η 0 = 0 ∧ η₁ 0 = 1 := by
  intro u E η η₁
  obtain ⟨hu_c2, hdu0, hd2u⟩ := tdhoFundamentalSol_deriv_and_ode hfreq hγ.continuous
  have hE_d : ∀ t : ℝ, HasDerivAt E (E t * ((1 / 2 : ℝ) * γ t)) t := fun t ↦
    ((hγ.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul (1 / 2 : ℝ)).exp
  refine ⟨ODE.isSturmLiouvilleSolOn_iff.mpr fun t ht ↦ ⟨zero_lt_one, ?_, ?_⟩,
    by simp [η, E, u], by simp [η₁, E, u, hdu0]⟩
  · exact (((hE_d t).mul (hu_c2.differentiable two_ne_zero t).hasDerivAt).congr_deriv
      (by simp only [η₁, div_one]; ring)).hasDerivWithinAt
  · have hγ_d := (hγ.differentiable one_ne_zero t).hasDerivAt
    have hd_inner := (hd2u t).add
      ((hγ_d.const_mul (1 / 2 : ℝ)).mul (hu_c2.differentiable two_ne_zero t).hasDerivAt)
    have hdw : derivWithin γ (Icc 0 tf) t = deriv γ t :=
      hγ_d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc htf t ht)
    refine (((hE_d t).mul hd_inner).congr_deriv ?_).hasDerivWithinAt
    rw [tdhoEffectivePotential_def, hdw]; simp only [η, u, Pi.add_apply, Pi.mul_apply]; ring

/-- Exact dimensionless effective potential for the benchmark parameters
`γ₀ = 2 ω₀`, `ω₀' = ω₀² / 2`, `γ₀' = ω₀² / 10` (`ω₀ ≠ 0`). -/
theorem tdhoBenchmark_scaleIndepPotential {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (s : ℝ) :
    tdhoScaleIndepPotential ω₀ (ω₀ ^ 2 / 2) (2 * ω₀) (ω₀ ^ 2 / 10) s =
      1 / 20 - (9 / 10 : ℝ) * s - (99 / 400 : ℝ) * s ^ 2 := by
  rw [tdhoScaleIndepPotential_def]; field_simp [hω₀]; ring

private lemma benchmark_neg_eff_contOn {ω₀ tf : ℝ} (htf : 0 < tf) :
    let freq := fun τ ↦ ω₀ + (ω₀ ^ 2 / 2) * τ
    let γ := fun τ ↦ 2 * ω₀ + (ω₀ ^ 2 / 10) * τ
    ContinuousOn (fun t ↦ -tdhoEffectivePotential freq γ tf t) (Icc 0 tf) := by
  intro freq γ
  have hlin : ContinuousOn
      (fun t ↦ -tdhoLinearEffectivePotential ω₀ (ω₀ ^ 2 / 2) (2 * ω₀) (ω₀ ^ 2 / 10) t)
      (Icc 0 tf) := by
    rw [show (fun t ↦ -tdhoLinearEffectivePotential ω₀ (ω₀ ^ 2 / 2) (2 * ω₀) (ω₀ ^ 2 / 10) t) =
      _ from funext fun t ↦ congrArg Neg.neg (tdhoLinearEffectivePotential_def _ _ _ _ t)]
    fun_prop
  exact hlin.congr fun t ht ↦ by rw [tdhoEffectivePotential_linear_eq _ _ _ _ htf ht]

/-- **Short-time dynamical stability of the benchmark TDHO (`0 < ω₀ tf ≤ 1`)**: for every
nontrivial `C¹` Dirichlet variation `y` on `[0, tf]`, `0 < paperSecondVar ... y tf`, and no
kinetic focus occurs in `(0, tf]`. -/
theorem tdhoBenchmark_paperSecondVar_pos_short_time {ω₀ tf : ℝ} (hω₀ : 0 < ω₀) (htf : 0 < tf)
    (hsf : ω₀ * tf ≤ 1) :
    let freq := fun τ ↦ ω₀ + (ω₀ ^ 2 / 2) * τ
    let γ := fun τ ↦ 2 * ω₀ + (ω₀ ^ 2 / 10) * τ
    (∀ (x y S₀ : ℝ → ℝ), ContDiffOn ℝ 1 x (Icc 0 tf) → ContDiffOn ℝ 1 y (Icc 0 tf) →
      y 0 = 0 → y tf = 0 → (∃ t ∈ Icc 0 tf, y t ≠ 0) → ContinuousOn S₀ (Icc 0 tf) →
      0 < paperSecondVar (tdhoLagrangian freq γ) x S₀ y tf) ∧
    (∀ t ∈ Ioc 0 tf, tdhoFundamentalSol freq γ t ≠ 0 ∧
      ∀ v₀ : ℝ, ¬ IsKineticFocus1D (tdhoTrajectoryFamily freq γ) v₀ t) := by
  intro freq γ
  have hq_bound : ∀ t ∈ Icc 0 tf,
      -tdhoEffectivePotential freq γ tf t ≤ (439 / 400 : ℝ) * ω₀ ^ 2 := by
    intro t ht
    rw [tdhoEffectivePotential_linear_eq _ _ _ _ htf ht]
    have hpot : tdhoLinearEffectivePotential ω₀ (ω₀ ^ 2 / 2) (2 * ω₀) (ω₀ ^ 2 / 10) t =
        ω₀ ^ 2 * (1 / 20 - (9 / 10 : ℝ) * (ω₀ * t) - (99 / 400 : ℝ) * (ω₀ * t) ^ 2) := by
      rw [← tdhoBenchmark_scaleIndepPotential hω₀.ne' (ω₀ * t),
        ← tdhoLinearEffectivePotential_div_sq hω₀.ne']
      field_simp [hω₀.ne']
    rw [hpot]
    have hs0 : 0 ≤ ω₀ * t := mul_nonneg hω₀.le ht.1
    have hs1 : ω₀ * t ≤ 1 := (mul_le_mul_of_nonneg_left ht.2 hω₀.le).trans hsf
    have hs2 : (ω₀ * t) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hMq : (439 / 400 : ℝ) * ω₀ ^ 2 < 1 * (Real.pi / (tf - 0)) ^ 2 := by
    have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hdiv : ω₀ ≤ 1 / tf := (le_div_iff₀ htf).mpr hsf
    have hpi_tf : 3 * ω₀ < Real.pi / (tf - 0) := by
      rw [sub_zero, div_eq_mul_inv, ← one_div]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hpi hω₀)
        (mul_le_mul_of_nonneg_left hdiv Real.pi_pos.le)
    nlinarith
  have hq_cont := benchmark_neg_eff_contOn (ω₀ := ω₀) htf
  refine ⟨fun x y S₀ hx hy hy0 hytf hy_ne hS₀ ↦ ?_, ?_⟩
  · rw [tdho_paperSecondVar_eq_exp_mul_sturmQuadForm htf (by fun_prop) (by fun_prop)
      hx hy hy0 hytf hS₀]
    let η := paperGaugeEta (tdhoLagrangian freq γ) x S₀ tf y
    have hE_c1 : ContDiffOn ℝ 1 (fun t ↦ Real.exp ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, γ s))
        (Icc 0 tf) := by
      have hprim : ContDiff ℝ 1 (fun t ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, γ s) :=
        contDiff_one_iff_deriv.mpr
          ⟨fun t ↦ (((by fun_prop : Continuous γ).integral_hasStrictDerivAt 0
            t).hasDerivAt.const_mul (1 / 2 : ℝ)).differentiableAt,
           by
             rw [show deriv (fun t ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, γ s) =
               fun t ↦ (1 / 2 : ℝ) * γ t from funext fun t ↦
               (((by fun_prop : Continuous γ).integral_hasStrictDerivAt 0
                 t).hasDerivAt.const_mul (1 / 2 : ℝ)).deriv]
             fun_prop⟩
      exact hprim.exp.contDiffOn
    have hη_c1 : ContDiffOn ℝ 1 η (Icc 0 tf) :=
      (hE_c1.mul hy).congr fun t _ ↦ paperGaugeEta_tdhoLagrangian freq γ x S₀ tf y t
    obtain ⟨t₀, ht₀, hyt₀⟩ := hy_ne
    have hη_ne : ∃ t ∈ Icc 0 tf, η t ≠ 0 :=
      ⟨t₀, ht₀, by
        rw [show η t₀ = _ from paperGaugeEta_tdhoLagrangian freq γ x S₀ tf y t₀]
        exact mul_ne_zero (Real.exp_ne_zero _) hyt₀⟩
    exact mul_pos (Real.exp_pos _)
      (sturmQuadForm_pos_of_bound htf continuousOn_const hq_cont zero_lt_one
        (fun _ _ ↦ le_rfl) hq_bound hMq hη_c1 (by simp [hy0]) (by simp [hytf]) hη_ne)
  · obtain ⟨hsl, hη0, hη1_0⟩ :=
      isSturmLiouvilleSolOn_gauge_tdhoFundamentalSol (freq := freq) (γ := γ)
        (by fun_prop) (by fun_prop) htf
    have hη1_ne : (Real.exp ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..0, γ s) *
        (deriv (tdhoFundamentalSol freq γ) 0 +
          (1 / 2 : ℝ) * γ 0 * tdhoFundamentalSol freq γ 0)) ≠ 0 := by
      have h1 : Real.exp ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..0, γ s) *
          (deriv (tdhoFundamentalSol freq γ) 0 +
            (1 / 2 : ℝ) * γ 0 * tdhoFundamentalSol freq γ 0) = 1 := hη1_0
      rw [h1]; exact one_ne_zero
    have hne_η := ne_zero_Ioc_of_bound htf continuousOn_const hq_cont zero_lt_one
      (fun _ _ ↦ le_rfl) hq_bound hMq hsl hη0 hη1_ne
    intro t ht
    have hu_ne : tdhoFundamentalSol freq γ t ≠ 0 := fun hu0 ↦ hne_η t ht (by simp [hu0])
    refine ⟨hu_ne, fun v₀ hkf ↦ hu_ne ?_⟩
    rw [isKineticFocus1D_iff] at hkf
    have hd : HasDerivAt (fun v : ℝ ↦ tdhoTrajectoryFamily freq γ v t)
        (tdhoFundamentalSol freq γ t) v₀ := by
      have heq : (fun v : ℝ ↦ tdhoTrajectoryFamily freq γ v t) =
          fun v ↦ v * tdhoFundamentalSol freq γ t :=
        funext fun v ↦ tdhoTrajectoryFamily_apply freq γ v t
      rw [heq]
      exact ((hasDerivAt_id v₀).mul_const (tdhoFundamentalSol freq γ t)).congr_deriv (one_mul _)
    rw [← hd.deriv]; exact hkf.2.2

private def benchmarkPolyQ (ω s : ℝ) : ℝ :=
  ((3 / 20 : ℝ) * s + (-17 / 80 : ℝ) * s ^ 2 + (-227 / 1200 : ℝ) * s ^ 3 +
    (-189 / 3200 : ℝ) * s ^ 4 + (-99 / 16000 : ℝ) * s ^ 5) +
  ω ^ 2 * ((1 / 8 : ℝ) * s + (1 / 16 : ℝ) * s ^ 2 + (1 / 96 : ℝ) * s ^ 3)

private def benchmarkPolyC (ω s : ℝ) : ℝ :=
  ((-1 / 8 : ℝ) + (-1 / 16 : ℝ) * s) +
  ω⁻¹ ^ 2 * ((17 / 40 : ℝ) + (227 / 200 : ℝ) * s + (567 / 800 : ℝ) * s ^ 2 +
    (99 / 800 : ℝ) * s ^ 3) +
  ω⁻¹ ^ 4 * ((-567 / 400 : ℝ) + (-297 / 400 : ℝ) * s)

private def benchmarkPolyD (ω s : ℝ) : ℝ :=
  ω * ((1 / 8 : ℝ) + (1 / 8 : ℝ) * s + (1 / 32 : ℝ) * s ^ 2) +
  ω⁻¹ * ((-7 / 80 : ℝ) + (17 / 40 : ℝ) * s + (227 / 400 : ℝ) * s ^ 2 +
    (189 / 800 : ℝ) * s ^ 3 + (99 / 3200 : ℝ) * s ^ 4) +
  ω⁻¹ ^ 3 * ((-227 / 200 : ℝ) + (-567 / 400 : ℝ) * s + (-297 / 800 : ℝ) * s ^ 2) +
  ω⁻¹ ^ 5 * (297 / 400 : ℝ)

private def benchmarkAntideriv (s : ℝ) : ℝ :=
  let ω := 4 * Real.pi / 5
  benchmarkPolyQ ω s + benchmarkPolyC ω s * Real.cos (ω * s) +
    benchmarkPolyD ω s * Real.sin (ω * s)

/-- Exact closed-form evaluation and strict negativity (`< 0`) of the dimensionless `ψ₁`
Sturm–Liouville quadratic form at `s_f = 5 / 2` and variational parameter `1 / 2`. -/
theorem tdhoBenchmark_psi1_dimless_quadForm_neg :
    let q := fun s : ℝ ↦ -(1 / 20 - (9 / 10 : ℝ) * s - (99 / 400 : ℝ) * s ^ 2)
    let Ψ := tdhoTrialPsi1 1 (1 / 2) (5 / 2)
    sturmQuadForm (fun _ ↦ 1) q Ψ 0 (5 / 2) =
        (133 / 240 : ℝ) * Real.pi ^ 2 - 85727 / 12288 +
          58885 / (4096 * Real.pi ^ 2) - 37125 / (8192 * Real.pi ^ 4) ∧
      sturmQuadForm (fun _ ↦ 1) q Ψ 0 (5 / 2) < 0 := by
  intro q Ψ
  let k : ℝ := 2 * Real.pi / 5; let ω : ℝ := 4 * Real.pi / 5
  have hΨ_eq : Ψ = fun r ↦ (1 + (1 / 2 : ℝ) * r) * Real.sin (k * r) := by
    ext r; rw [show Ψ r = _ from tdhoTrialPsi1_def 1 (1 / 2) (5 / 2) r]
    rw [show Real.pi * r / (5 / 2 : ℝ) = k * r by dsimp [k]; ring, one_mul]
  have hΨ_d : ∀ s : ℝ, HasDerivAt Ψ
      ((1 / 2 : ℝ) * Real.sin (k * s) + k * (1 + (1 / 2 : ℝ) * s) * Real.cos (k * s)) s :=
    fun s ↦ by
      rw [hΨ_eq]
      have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + (1 / 2 : ℝ) * r) (1 / 2 : ℝ) s := by
        simpa using ((hasDerivAt_id s).const_mul (1 / 2 : ℝ)).const_add 1
      have hd2 : HasDerivAt (fun r : ℝ ↦ Real.sin (k * r)) (Real.cos (k * s) * k) s :=
        (((hasDerivAt_id s).const_mul k).congr_deriv (mul_one k)).sin
      exact (hd1.mul hd2).congr_deriv (by ring)
  have hF_d : ∀ s : ℝ, HasDerivAt benchmarkAntideriv
      (1 * ((1 / 2 : ℝ) * Real.sin (k * s) + k * (1 + (1 / 2 : ℝ) * s) * Real.cos (k * s)) ^ 2 -
        q s * Ψ s ^ 2) s := by
    intro s
    have hdQ : HasDerivAt (benchmarkPolyQ ω)
        (((3 / 20 : ℝ) + (-17 / 40 : ℝ) * s + (-227 / 400 : ℝ) * s ^ 2 +
          (-189 / 800 : ℝ) * s ^ 3 + (-99 / 3200 : ℝ) * s ^ 4) +
        ω ^ 2 * ((1 / 8 : ℝ) + (1 / 8 : ℝ) * s + (1 / 32 : ℝ) * s ^ 2)) s := by
      unfold benchmarkPolyQ
      refine ((((((((hasDerivAt_id s).const_mul (3 / 20 : ℝ)).add
        ((hasDerivAt_pow 2 s).const_mul (-17 / 80 : ℝ))).add
        ((hasDerivAt_pow 3 s).const_mul (-227 / 1200 : ℝ))).add
        ((hasDerivAt_pow 4 s).const_mul (-189 / 3200 : ℝ))).add
        ((hasDerivAt_pow 5 s).const_mul (-99 / 16000 : ℝ))).add
        (((((hasDerivAt_id s).const_mul (1 / 8 : ℝ)).add
          ((hasDerivAt_pow 2 s).const_mul (1 / 16 : ℝ))).add
          ((hasDerivAt_pow 3 s).const_mul (1 / 96 : ℝ))).const_mul (ω ^ 2)))).congr_deriv
        (by push_cast; ring)
    have hdC : HasDerivAt (benchmarkPolyC ω)
        ((-1 / 16 : ℝ) +
        ω⁻¹ ^ 2 * ((227 / 200 : ℝ) + (567 / 400 : ℝ) * s + (297 / 800 : ℝ) * s ^ 2) +
        ω⁻¹ ^ 4 * (-297 / 400 : ℝ)) s := by
      unfold benchmarkPolyC
      refine (((((hasDerivAt_id s).const_mul (-1 / 16 : ℝ)).const_add (-1 / 8 : ℝ)).add
        ((((((hasDerivAt_id s).const_mul (227 / 200 : ℝ)).const_add (17 / 40 : ℝ)).add
          ((hasDerivAt_pow 2 s).const_mul (567 / 800 : ℝ))).add
          ((hasDerivAt_pow 3 s).const_mul (99 / 800 : ℝ))).const_mul (ω⁻¹ ^ 2))).add
        ((((hasDerivAt_id s).const_mul (-297 / 400 : ℝ)).const_add (-567 / 400 : ℝ)).const_mul
          (ω⁻¹ ^ 4))).congr_deriv (by push_cast; ring)
    have hdD : HasDerivAt (benchmarkPolyD ω)
        (ω * ((1 / 8 : ℝ) + (1 / 16 : ℝ) * s) +
        ω⁻¹ * ((17 / 40 : ℝ) + (227 / 200 : ℝ) * s + (567 / 800 : ℝ) * s ^ 2 +
          (99 / 800 : ℝ) * s ^ 3) +
        ω⁻¹ ^ 3 * ((-567 / 400 : ℝ) + (-297 / 400 : ℝ) * s)) s := by
      unfold benchmarkPolyD
      refine (((((((((hasDerivAt_id s).const_mul (1 / 8 : ℝ)).const_add (1 / 8 : ℝ)).add
        ((hasDerivAt_pow 2 s).const_mul (1 / 32 : ℝ))).const_mul ω).add
        (((((((hasDerivAt_id s).const_mul (17 / 40 : ℝ)).const_add (-7 / 80 : ℝ)).add
          ((hasDerivAt_pow 2 s).const_mul (227 / 400 : ℝ))).add
          ((hasDerivAt_pow 3 s).const_mul (189 / 800 : ℝ))).add
          ((hasDerivAt_pow 4 s).const_mul (99 / 3200 : ℝ))).const_mul ω⁻¹)).add
        ((((((hasDerivAt_id s).const_mul (-567 / 400 : ℝ)).const_add (-227 / 200 : ℝ)).add
          ((hasDerivAt_pow 2 s).const_mul (-297 / 800 : ℝ)))).const_mul (ω⁻¹ ^ 3))).add
        (hasDerivAt_const s (ω⁻¹ ^ 5 * (297 / 400 : ℝ))))).congr_deriv (by push_cast; ring)
    have hd_cos : HasDerivAt (fun r ↦ Real.cos (ω * r)) (-Real.sin (ω * s) * ω) s :=
      (((hasDerivAt_id s).const_mul ω).congr_deriv (mul_one ω)).cos
    have hd_sin : HasDerivAt (fun r ↦ Real.sin (ω * r)) (Real.cos (ω * s) * ω) s :=
      (((hasDerivAt_id s).const_mul ω).congr_deriv (mul_one ω)).sin
    have hd_tot := (hdQ.add (hdC.mul hd_cos)).add (hdD.mul hd_sin)
    change HasDerivAt benchmarkAntideriv _ s at hd_tot
    refine hd_tot.congr_deriv ?_
    have hωs : ω * s = 2 * (k * s) := by dsimp [ω, k]; ring
    rw [hωs, Real.cos_two_mul', Real.sin_two_mul, congrFun hΨ_eq s]
    dsimp only [benchmarkPolyC, benchmarkPolyD, q, ω, k]
    field_simp [Real.pi_ne_zero]
    ring_nf; simp only [Real.cos_sq']; ring
  have hval : sturmQuadForm (fun _ ↦ 1) q Ψ 0 (5 / 2) =
      (133 / 240 : ℝ) * Real.pi ^ 2 - 85727 / 12288 +
        58885 / (4096 * Real.pi ^ 2) - 37125 / (8192 * Real.pi ^ 4) := by
    rw [sturmQuadForm_def]
    have hcongr : (∫ s in (0 : ℝ)..(5 / 2), (1 * derivWithin Ψ (Icc 0 (5 / 2)) s ^ 2 -
        q s * Ψ s ^ 2)) =
        ∫ s in (0 : ℝ)..(5 / 2),
          (1 * ((1 / 2 : ℝ) * Real.sin (k * s) +
            k * (1 + (1 / 2 : ℝ) * s) * Real.cos (k * s)) ^ 2 - q s * Ψ s ^ 2) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_icc : s ∈ Icc (0 : ℝ) (5 / 2) := by
        rw [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 5 / 2)]; exact hs
      rw [(hΨ_d s).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 5 / 2) s hs_icc)]
    have hΨ_cont : Continuous Ψ := (contDiff_tdhoTrialPsi1 1 (1 / 2) (5 / 2)).continuous
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_d s)
      (Continuous.intervalIntegrable (by fun_prop) 0 (5 / 2))]
    unfold benchmarkAntideriv
    have harg5 : 4 * Real.pi / 5 * (5 / 2 : ℝ) = 2 * Real.pi := by ring
    have harg0 : 4 * Real.pi / 5 * (0 : ℝ) = 0 := by ring
    dsimp only
    rw [harg5, harg0, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    dsimp only [benchmarkPolyQ, benchmarkPolyC, benchmarkPolyD]
    field_simp [Real.pi_ne_zero]; ring
  refine ⟨hval, ?_⟩
  rw [hval]
  let x := Real.pi ^ 2
  have hx_lo : (3.1415 : ℝ) ^ 2 < x := sq_lt_sq' (by linarith [Real.pi_gt_d4]) Real.pi_gt_d4
  have hx_hi : x < (3.1416 : ℝ) ^ 2 := sq_lt_sq' (by linarith [Real.pi_gt_d4]) Real.pi_lt_d4
  have hx2_lo : (3.1415 : ℝ) ^ 4 < x ^ 2 := by nlinarith
  have hx3_hi : x ^ 3 < (3.1416 : ℝ) ^ 6 := by nlinarith
  have hnum_neg : (133 / 240 : ℝ) * x ^ 3 - (85727 / 12288 : ℝ) * x ^ 2 +
      (58885 / 4096 : ℝ) * x - 37125 / 8192 < 0 := by linarith
  have hrat : (133 / 240 : ℝ) * Real.pi ^ 2 - 85727 / 12288 +
      58885 / (4096 * Real.pi ^ 2) - 37125 / (8192 * Real.pi ^ 4) =
      ((133 / 240 : ℝ) * x ^ 3 - (85727 / 12288 : ℝ) * x ^ 2 +
        (58885 / 4096 : ℝ) * x - 37125 / 8192) / x ^ 2 := by
    dsimp only [x]; field_simp [Real.pi_ne_zero]
  rw [hrat]; exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (sq_pos_of_pos Real.pi_pos))

/-- **Strict negativity of the `ψ₁` quadratic form, Rayleigh quotient, and `paperSecondVar` at
`tf = 5 / (2 ω₀)` (`ω₀ tf = 2.5`)**: for every `ω₀ > 0`, at `tf = 5 / (2 ω₀)` and `α = ω₀ / 2`,
both `sturmQuadForm` and `sturmRayleighQuotient` of `tdhoTrialPsi1 1 (ω₀ / 2) tf` are strictly
negative, and the corresponding Dirichlet variation has `paperSecondVar < 0`. -/
theorem tdhoBenchmark_psi1_neg_at_five_halves {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    let tf := 5 / (2 * ω₀)
    let freq := fun τ ↦ ω₀ + (ω₀ ^ 2 / 2) * τ
    let γ := fun τ ↦ 2 * ω₀ + (ω₀ ^ 2 / 10) * τ
    let ψ := tdhoTrialPsi1 1 (ω₀ / 2) tf
    sturmQuadForm (fun _ ↦ 1) (fun t ↦ -tdhoLinearEffectivePotential ω₀ (ω₀ ^ 2 / 2) (2 * ω₀)
        (ω₀ ^ 2 / 10) t) ψ 0 tf < 0 ∧
      sturmRayleighQuotient (fun _ ↦ 1) (fun t ↦ -tdhoLinearEffectivePotential ω₀ (ω₀ ^ 2 / 2)
        (2 * ω₀) (ω₀ ^ 2 / 10) t) ψ 0 tf < 0 ∧
      ∀ (x S₀ : ℝ → ℝ), ContDiffOn ℝ 1 x (Icc 0 tf) → ContinuousOn S₀ (Icc 0 tf) →
        ∃ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Icc 0 tf) ∧ y 0 = 0 ∧ y tf = 0 ∧
          paperSecondVar (tdhoLagrangian freq γ) x S₀ y tf < 0 := by
  intro tf freq γ ψ
  have htf : 0 < tf := by dsimp [tf]; positivity
  have hωtf : ω₀ * tf = 5 / 2 := by dsimp [tf]; field_simp [hω₀.ne']
  let Ψ := tdhoTrialPsi1 1 (1 / 2) (5 / 2)
  have hψ_eq : ψ = fun t ↦ Ψ (ω₀ * t) := by
    ext t; rw [show ψ t = _ from tdhoTrialPsi1_def 1 (ω₀ / 2) tf t,
      show Ψ (ω₀ * t) = _ from tdhoTrialPsi1_def 1 (1 / 2) (5 / 2) (ω₀ * t)]
    have harg : Real.pi * t / (5 / (2 * ω₀)) = Real.pi * (ω₀ * t) / (5 / 2) := by
      field_simp [hω₀.ne']
    rw [show Real.pi * t / tf = Real.pi * (ω₀ * t) / (5 / 2) from harg]; ring
  have hQ_resc := tdho_sturmQuadForm_rescale hω₀ htf (ω₀ ^ 2 / 2) (2 * ω₀) (ω₀ ^ 2 / 10)
    (((contDiff_tdhoTrialPsi1 1 (1 / 2) (5 / 2)).of_le le_top).contDiffOn)
  have hpot_congr : (fun s ↦ -tdhoScaleIndepPotential ω₀ (ω₀ ^ 2 / 2) (2 * ω₀) (ω₀ ^ 2 / 10) s) =
      fun s ↦ -(1 / 20 - (9 / 10 : ℝ) * s - (99 / 400 : ℝ) * s ^ 2) :=
    funext fun s ↦ congrArg Neg.neg (tdhoBenchmark_scaleIndepPotential hω₀.ne' s)
  rw [← hψ_eq, hωtf, hpot_congr] at hQ_resc
  have hQ_neg : sturmQuadForm (fun _ ↦ 1)
      (fun t ↦ -tdhoLinearEffectivePotential ω₀ (ω₀ ^ 2 / 2) (2 * ω₀) (ω₀ ^ 2 / 10) t)
      ψ 0 tf < 0 := by
    rw [hQ_resc]; exact mul_neg_of_pos_of_neg hω₀ tdhoBenchmark_psi1_dimless_quadForm_neg.2
  have hden_pos : 0 < ∫ t in (0 : ℝ)..tf, ψ t ^ 2 := by
    refine intervalIntegral.integral_pos htf
      ((contDiff_tdhoTrialPsi1 1 (ω₀ / 2) tf).continuous.pow 2).continuousOn
      (fun t _ ↦ sq_nonneg (ψ t)) ⟨tf / 2, ⟨by linarith, by linarith⟩, sq_pos_of_ne_zero ?_⟩
    rw [show ψ (tf / 2) = _ from tdhoTrialPsi1_def 1 (ω₀ / 2) tf (tf / 2),
      show Real.pi * (tf / 2) / tf = Real.pi / 2 by field_simp [htf.ne'], Real.sin_pi_div_two]
    linarith [show (0 : ℝ) < (ω₀ / 2) * (tf / 2) by positivity]
  refine ⟨hQ_neg, by rw [sturmRayleighQuotient_def]; exact div_neg_of_neg_of_pos hQ_neg hden_pos,
    fun x S₀ hx hS₀ ↦ ?_⟩
  let y : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, γ s) * ψ t
  have hy_c1 : ContDiffOn ℝ 1 y (Icc 0 tf) := by
    have hprim : ContDiff ℝ 1 (fun t ↦ -(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, γ s) :=
      contDiff_one_iff_deriv.mpr
        ⟨fun t ↦ (((by fun_prop : Continuous γ).integral_hasStrictDerivAt 0
          t).hasDerivAt.const_mul (-(1 / 2 : ℝ))).differentiableAt,
         by
           rw [show deriv (fun t ↦ -(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, γ s) =
             fun t ↦ -(1 / 2 : ℝ) * γ t from funext fun t ↦
             (((by fun_prop : Continuous γ).integral_hasStrictDerivAt 0
               t).hasDerivAt.const_mul (-(1 / 2 : ℝ))).deriv]
           fun_prop⟩
    exact (hprim.exp.mul ((contDiff_tdhoTrialPsi1 1 (ω₀ / 2) tf).of_le le_top)).contDiffOn
  have hy0 : y 0 = 0 := by simp [y, ψ]
  have hytf : y tf = 0 := by simp [y, ψ, htf.ne']
  refine ⟨y, hy_c1, hy0, hytf, ?_⟩
  rw [tdho_paperSecondVar_eq_exp_mul_sturmQuadForm htf (by fun_prop) (by fun_prop)
    hx hy_c1 hy0 hytf hS₀]
  have hη_eq : paperGaugeEta (tdhoLagrangian freq γ) x S₀ tf y = ψ := by
    ext t; rw [paperGaugeEta_tdhoLagrangian]; dsimp only [y]
    rw [← mul_assoc, ← Real.exp_add, show (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, γ s) +
      -(1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, γ s) = 0 by ring, Real.exp_zero, one_mul]
  have hq_congr : sturmQuadForm (fun _ ↦ 1) (fun t ↦ -tdhoEffectivePotential freq γ tf t) ψ 0 tf =
      sturmQuadForm (fun _ ↦ 1)
        (fun t ↦ -tdhoLinearEffectivePotential ω₀ (ω₀ ^ 2 / 2) (2 * ω₀) (ω₀ ^ 2 / 10) t)
        ψ 0 tf := by
    rw [sturmQuadForm_def, sturmQuadForm_def]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [tdhoEffectivePotential_linear_eq _ _ _ _ htf (uIcc_of_le htf.le ▸ ht)]
  rw [hη_eq, hq_congr]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) hQ_neg

/-- **Existence of the benchmark TDHO first kinetic focus `t_{KF} ∈ (1 / ω₀, 5 / (2 ω₀))` and
exact intersection of distinct-velocity trajectories**: all trajectories `X(v, t)` starting at
`x(0) = 0` with arbitrary distinct initial velocities remain distinct on `(0, t_{KF})` and
intersect for the first time at `t_{KF}`. -/
theorem tdhoBenchmark_exists_firstKineticFocus_and_intersection {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    let freq := fun τ ↦ ω₀ + (ω₀ ^ 2 / 2) * τ
    let γ := fun τ ↦ 2 * ω₀ + (ω₀ ^ 2 / 10) * τ
    let X := tdhoTrajectoryFamily freq γ
    ∃ tKF ∈ Ioo (1 / ω₀) (5 / (2 * ω₀)),
      (∀ v₀ : ℝ, IsFirstKineticFocus1D X v₀ tKF) ∧
      (∀ v₁ v₂ : ℝ, X v₁ tKF = X v₂ tKF) ∧
      (∀ v₁ v₂ : ℝ, v₁ ≠ v₂ → ∀ t ∈ Ioo 0 tKF, X v₁ t ≠ X v₂ t) := by
  intro freq γ X
  let tf := 5 / (2 * ω₀)
  have htf : 0 < tf := by dsimp [tf]; positivity
  let u := tdhoFundamentalSol freq γ
  have hu_cont : Continuous u :=
    (tdhoFundamentalSol_deriv_and_ode (freq := freq) (γ := γ) (by fun_prop)
      (by fun_prop)).1.continuous
  have hshort := (tdhoBenchmark_paperSecondVar_pos_short_time hω₀ (tf := 1 / ω₀)
    (by positivity) (by rw [mul_one_div_cancel hω₀.ne'])).2
  obtain ⟨hsl, _, _⟩ := isSturmLiouvilleSolOn_gauge_tdhoFundamentalSol (freq := freq) (γ := γ)
    (by fun_prop) (by fun_prop) htf
  have hQ_neg : sturmQuadForm (fun _ ↦ 1) (fun t ↦ -tdhoEffectivePotential freq γ tf t)
      (tdhoTrialPsi1 1 (ω₀ / 2) tf) 0 tf < 0 := by
    refine (?_ : _ = _).trans_lt (tdhoBenchmark_psi1_neg_at_five_halves hω₀).1
    rw [sturmQuadForm_def, sturmQuadForm_def]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [tdhoEffectivePotential_linear_eq _ _ _ _ htf (uIcc_of_le htf.le ▸ ht)]
  obtain ⟨T, hT_ioo, hηT⟩ := exists_mem_Ioo_eq_zero_of_sturmQuadForm_neg htf continuousOn_const
    (benchmark_neg_eff_contOn htf) hsl
    (((contDiff_tdhoTrialPsi1 1 (ω₀ / 2) tf).of_le le_top).contDiffOn)
    (tdhoTrialPsi1_zero 1 (ω₀ / 2) tf) (tdhoTrialPsi1_right 1 (ω₀ / 2) htf.ne') hQ_neg
  have huT : u T = 0 := (mul_eq_zero.mp hηT).resolve_left (Real.exp_ne_zero _)
  have hT_gt : 1 / ω₀ < T := by by_contra hle; exact (hshort T ⟨hT_ioo.1, not_lt.mp hle⟩).1 huT
  let Z : Set ℝ := {t ∈ Icc (1 / ω₀) T | u t = 0}
  have hZ_ne : Z.Nonempty := ⟨T, ⟨hT_gt.le, le_rfl⟩, huT⟩
  have hZ_bdd : BddBelow Z := ⟨1 / ω₀, fun t ht ↦ ht.1.1⟩
  let tKF := sInf Z
  have htKF_mem : tKF ∈ Z :=
    (isClosed_Icc.inter (isClosed_eq hu_cont continuous_const)).csInf_mem hZ_ne hZ_bdd
  have htKF_gt : 1 / ω₀ < tKF := lt_of_le_of_ne htKF_mem.1.1 fun heq ↦
    (hshort (1 / ω₀) ⟨by positivity, le_rfl⟩).1 (heq ▸ htKF_mem.2)
  have hu_nz : ∀ t ∈ Ioo 0 tKF, u t ≠ 0 := fun t ht hu0 ↦ by
    by_cases hle : t ≤ 1 / ω₀
    · exact (hshort t ⟨ht.1, hle⟩).1 hu0
    · push Not at hle
      linarith [csInf_le hZ_bdd ⟨⟨hle.le, ht.2.le.trans htKF_mem.1.2⟩, hu0⟩, ht.2]
  have hderiv_X : ∀ v₀ t : ℝ,
      DifferentiableAt ℝ (fun v ↦ X v t) v₀ ∧ deriv (fun v ↦ X v t) v₀ = u t := fun v₀ t ↦ by
    have hd : HasDerivAt (fun v : ℝ ↦ X v t) (u t) v₀ := by
      rw [show (fun v : ℝ ↦ X v t) = fun v ↦ v * u t from
        funext fun v ↦ tdhoTrajectoryFamily_apply freq γ v t]
      exact ((hasDerivAt_id v₀).mul_const (u t)).congr_deriv (one_mul _)
    exact ⟨hd.differentiableAt, hd.deriv⟩
  refine ⟨tKF, ⟨htKF_gt, htKF_mem.1.2.trans_lt hT_ioo.2⟩, fun v₀ ↦ ?_,
    fun v₁ v₂ ↦ by simp [X, tdhoTrajectoryFamily_apply, u, htKF_mem.2],
    fun v₁ v₂ hv t ht heq ↦ ?_⟩
  · rw [isFirstKineticFocus1D_iff, isKineticFocus1D_iff]
    exact ⟨⟨lt_trans (by positivity) htKF_gt, (hderiv_X v₀ tKF).1,
      (hderiv_X v₀ tKF).2.trans htKF_mem.2⟩, fun t ht ↦ (hderiv_X v₀ t).2 ▸ hu_nz t ht⟩
  · simp only [X, tdhoTrajectoryFamily_apply] at heq
    exact hv (mul_right_cancel₀ (hu_nz t ht) heq)

/-- Contrast with the critically damped time-independent harmonic oscillator (`a = 2 ω₀`):
trajectories with distinct initial velocities never intersect for `t > 0`, and no kinetic focus
exists at any positive time. -/
theorem criticallyDampedSHO_no_intersection_or_kineticFocus (ω₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    (∀ v₁ v₂ : ℝ, v₁ ≠ v₂ →
      criticallyDampedSHOTrajectory ω₀ v₁ t ≠ criticallyDampedSHOTrajectory ω₀ v₂ t) ∧
    (∀ v₀ : ℝ, ¬ IsKineticFocus1D (criticallyDampedSHOTrajectory ω₀) v₀ t) := by
  have hfac : t * Real.exp (-(ω₀ * t)) ≠ 0 := mul_ne_zero ht.ne' (Real.exp_ne_zero _)
  refine ⟨fun v₁ v₂ hv heq ↦ hv ?_, fun v₀ hkf ↦ hfac ?_⟩
  · rw [criticallyDampedSHOTrajectory_def, criticallyDampedSHOTrajectory_def, mul_assoc,
      mul_assoc] at heq
    exact mul_right_cancel₀ hfac heq
  · rw [isKineticFocus1D_iff] at hkf
    have hd : HasDerivAt (fun v : ℝ ↦ criticallyDampedSHOTrajectory ω₀ v t)
        (t * Real.exp (-(ω₀ * t))) v₀ := by
      have heq : (fun v : ℝ ↦ criticallyDampedSHOTrajectory ω₀ v t) =
          fun v ↦ v * (t * Real.exp (-(ω₀ * t))) := by
        ext v; rw [criticallyDampedSHOTrajectory_def, mul_assoc]
      rw [heq]
      exact ((hasDerivAt_id v₀).mul_const (t * Real.exp (-(ω₀ * t)))).congr_deriv (one_mul _)
    rw [← hd.deriv]; exact hkf.2.2

end BenchmarkKineticFocus

end Papers.arxiv_2205_10318

end
