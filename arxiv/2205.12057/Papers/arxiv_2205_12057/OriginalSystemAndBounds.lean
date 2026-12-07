module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Polekhin, "Asymptotically Stable
   Non-Falling Solutions of the Kapitza-Whitney Pendulum", arXiv:2205.12057 (v2),
   https://arxiv.org/abs/2205.12057. Original paper copyright (c) 2022 Ivan Polekhin, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12057.AveragedDuffing
public import Papers.arxiv_2205_12057.AveragedSmallForcing
public import Papers.arxiv_2205_12057.AveragedSmallForcingBranches
public import Papers.arxiv_2205_12057.EquationsOfMotion
public import PaperLib.Analysis.ODE.PeriodicPoincare
public import PaperLib.Analysis.ODE.PeriodicStability.BogolyubovAveraging
public import PaperLib.Analysis.ODE.PeriodicStability.NonautStability
public import PaperLib.Analysis.ODE.PeriodicStability.PeriodicTubeFlow
public import PaperLib.Analysis.ODE.PeriodicStability.PoincareStability

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Original System Persistence, Stability Specializations, and Poincaré Norm (`arXiv:2205.12057`)

Formalization of Sections 3.2, 4.1 (stabilized lifting), and 4.2 of Ivan Polekhin's preprint
(`main.tex`, lines 303--335, 344--354, 396--412):

## Main declarations

- **Section 3.2 (Standard averaging form, time rescaling, and persistence)**:
  * `Papers.arxiv_2205_12057.standardAveragingField`,
    `Papers.arxiv_2205_12057.hasDerivAt_timeRescale_iff`,
    `Papers.arxiv_2205_12057.originalField3D_eq_timeRescale_standardAveragingField`.
  * `Papers.arxiv_2205_12057.originalSystem_periodic_asymptoticallyStable_of_averaged`.
  * `originalSystem_strictNonFalling_periodic_asymptoticallyStable_of_averaged`
    (non-falling persistence).
  * `originalSystem_commensurable_periodic_asymptoticallyStable_of_averaged`
    (general commensurable periods `p / q`).
- **Section 4.1--4.2 (Equilibrium `a > √2`, lifted specializations, and Poincaré norm `Φ`)**:
  * `Papers.arxiv_2205_12057.upwardEquilibrium_asymptoticallyStable_of_gt_sqrt_two`.
  * `Papers.arxiv_2205_12057.originalSystem_zeroForcing_upward_periodic_asymptoticallyStable`.
  * `Papers.arxiv_2205_12057.originalSystem_prop1_smallForcing_nonFalling_asymptoticallyStable`.
  * `Papers.arxiv_2205_12057.originalSystem_prop2_upward_nonFalling_asymptoticallyStable`.
  * `Papers.arxiv_2205_12057.originalSystem_prop3_duffing_nonFalling_asymptoticallyStable` and
    `Papers.arxiv_2205_12057.originalSystem_prop3_explicit_witness`.
  * `Papers.arxiv_2205_12057.originalSystem_inverseForcing_of_schurCohn`.
  * `Papers.arxiv_2205_12057.lipschitzWith_averagedField`,
    `Papers.arxiv_2205_12057.poincareDisplacementNorm`,
    `Papers.arxiv_2205_12057.continuous_poincareDisplacementNorm`,
    `Papers.arxiv_2205_12057.poincareDisplacementNorm_eq_zero_iff_exists_periodic`.

## Source correspondence

- `main.tex`: Section 3.2 (lines 303--335), Section 4.1 (lines
  344--354), and Section 4.2 (lines 396--412).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff ENNReal Matrix.Norms.Operator NNReal

namespace Papers.arxiv_2205_12057

/-! ## Section 3.2: Standard Form of Averaging and Time Rescaling -/

section StandardForm

/-- Standard-form vector field `eps • X t x` from `\eqref{eq33_1}` (`dx / dtau = eps X(tau, x)`). -/
@[expose] noncomputable def standardAveragingField {E : Type*} [SMul ℝ E] (X : ℝ → E → E)
    (eps t : ℝ) (z : E) : E :=
  eps • X t z

/-- Definitional equality for `standardAveragingField`. -/
theorem standardAveragingField_def {E : Type*} [SMul ℝ E] (X : ℝ → E → E) :
    standardAveragingField X = fun eps t z ↦ eps • X t z := rfl

/-- Pointwise evaluation for `standardAveragingField`. -/
@[simp, grind =]
theorem standardAveragingField_apply {E : Type*} [SMul ℝ E] (X : ℝ → E → E)
    (eps t : ℝ) (z : E) : standardAveragingField X eps t z = eps • X t z := rfl

/-- Time rescaling equivalence `HasDerivAt (fun s ↦ x (eps * s)) (eps • v) tau ↔ HasDerivAt x v
(eps * tau)` for `eps ≠ 0`. -/
theorem hasDerivAt_timeRescale_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eps tau : ℝ} (heps : eps ≠ 0) {x : ℝ → E} {v : E} :
    HasDerivAt (fun s ↦ x (eps * s)) (eps • v) tau ↔ HasDerivAt x v (eps * tau) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdiv : HasDerivAt (fun t ↦ t / eps) (1 / eps) (eps * tau) :=
      (hasDerivAt_id' (eps * tau)).div_const eps
    have hcomp := h.scomp_of_eq (eps * tau) hdiv (by field_simp [heps])
    change HasDerivAt (fun t ↦ x (eps * (t / eps))) ((1 / eps) • (eps • v)) (eps * tau) at hcomp
    have heq : (fun t ↦ x (eps * (t / eps))) = x := funext fun t ↦ by field_simp [heps]
    rw [heq] at hcomp
    refine hcomp.congr_deriv ?_
    rw [smul_smul, one_div, inv_mul_cancel₀ heps, one_smul]
  · have hmul : HasDerivAt (fun s ↦ eps * s) eps tau :=
      ((hasDerivAt_id' tau).const_mul eps).congr_deriv (by ring)
    exact h.scomp_of_eq tau hmul rfl

/-- Exact correspondence between the 3D extended original Kapitza--Whitney system
`(φ, p, s)' = (originalField μ h_eps' F (eps * tau) (φ, p), 1)` in fast time `tau = t / eps`,
the standard averaging form `\eqref{eq33_1}`, and the averaged 3D vector field `averagedField3D`. -/
theorem originalField3D_eq_timeRescale_standardAveragingField (a μ : ℝ) (F : ℝ → ℝ)
    {eps : ℝ} (heps : eps ≠ 0) (tau : ℝ) (z : ℝ × ℝ) (s : ℝ) :
    let X3D : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun tau' w ↦
      let p := originalField μ (fun r ↦ a * Real.cos r) (fun _ ↦ F w.2.2) tau' (w.1, w.2.1)
      (p.1, p.2, 1)
    standardAveragingField X3D eps tau (z.1, z.2, eps * tau) =
      eps • (let p := originalField μ (deriv (fastPivotLaw a eps)) F (eps * tau) z
        (p.1, p.2, 1)) ∧
    (2 * Real.pi)⁻¹ • ∫ tau' in (0 : ℝ)..(2 * Real.pi), X3D tau' (z.1, z.2, s) =
      averagedField3D a μ F (z.1, z.2, s) := by
  intro X3D
  refine ⟨?_, ?_⟩
  · have hdiv : (eps * tau) / eps = tau := by field_simp [heps]
    simp only [standardAveragingField_apply, X3D, originalField_apply,
      (hasDerivAt_fastPivotLaw heps (eps * tau)).deriv, hdiv]
  · let g : ℝ → ℝ × ℝ := fun tau' ↦
      originalField μ (fun r ↦ a * Real.cos r) (fun _ ↦ F s) tau' z
    have hg_cont : Continuous g := by dsimp only [g, originalField_def]; fun_prop
    have hg_int : IntervalIntegrable g volume 0 (2 * Real.pi) := hg_cont.intervalIntegrable _ _
    have hX_cont : Continuous fun tau' ↦ X3D tau' (z.1, z.2, s) := by
      dsimp only [X3D, originalField_def]; fun_prop
    have hX_int : IntervalIntegrable (fun tau' ↦ X3D tau' (z.1, z.2, s))
        volume 0 (2 * Real.pi) := hX_cont.intervalIntegrable _ _
    have hfst : (∫ tau' in (0 : ℝ)..(2 * Real.pi), (X3D tau' (z.1, z.2, s)).1) =
        (∫ tau' in (0 : ℝ)..(2 * Real.pi), X3D tau' (z.1, z.2, s)).1 :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).intervalIntegral_comp_comm hX_int
    have hsnd1 : (∫ tau' in (0 : ℝ)..(2 * Real.pi), (X3D tau' (z.1, z.2, s)).2.1) =
        (∫ tau' in (0 : ℝ)..(2 * Real.pi), X3D tau' (z.1, z.2, s)).2.1 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).intervalIntegral_comp_comm hX_int
    have hsnd2 : (∫ tau' in (0 : ℝ)..(2 * Real.pi), (X3D tau' (z.1, z.2, s)).2.2) =
        (∫ tau' in (0 : ℝ)..(2 * Real.pi), X3D tau' (z.1, z.2, s)).2.2 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).intervalIntegral_comp_comm hX_int
    have hgfst : (∫ tau' in (0 : ℝ)..(2 * Real.pi), (g tau').1) =
        (∫ tau' in (0 : ℝ)..(2 * Real.pi), g tau').1 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hg_int
    have hgsnd : (∫ tau' in (0 : ℝ)..(2 * Real.pi), (g tau').2) =
        (∫ tau' in (0 : ℝ)..(2 * Real.pi), g tau').2 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hg_int
    have havg := integral_originalField_fastPivot_eq_averagedField a μ F s z
    have havg1 : (2 * Real.pi)⁻¹ * (∫ tau' in (0 : ℝ)..(2 * Real.pi), g tau').1 =
        (averagedField a μ F s z).1 := congrArg Prod.fst havg
    have havg2 : (2 * Real.pi)⁻¹ * (∫ tau' in (0 : ℝ)..(2 * Real.pi), g tau').2 =
        (averagedField a μ F s z).2 := congrArg Prod.snd havg
    rw [← hgfst] at havg1
    rw [← hgsnd] at havg2
    have h1 : (∫ tau' in (0 : ℝ)..(2 * Real.pi), (X3D tau' (z.1, z.2, s)).1) =
        ∫ tau' in (0 : ℝ)..(2 * Real.pi), (g tau').1 := rfl
    have h2 : (∫ tau' in (0 : ℝ)..(2 * Real.pi), (X3D tau' (z.1, z.2, s)).2.1) =
        ∫ tau' in (0 : ℝ)..(2 * Real.pi), (g tau').2 := rfl
    have h3 : (∫ tau' in (0 : ℝ)..(2 * Real.pi), (X3D tau' (z.1, z.2, s)).2.2) =
        2 * Real.pi := by
      simp only [X3D, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    ext
    · simp only [Prod.smul_fst, smul_eq_mul, averagedField3D_apply]
      rw [← hfst, h1]
      simpa only [averagedField_apply] using havg1
    · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, averagedField3D_apply]
      rw [← hsnd1, h2]
      simpa only [averagedField_apply] using havg2
    · simp only [Prod.smul_snd, smul_eq_mul, averagedField3D_apply]
      rw [← hsnd2, h3, inv_mul_cancel₀ hpi]

end StandardForm

/-! ## Section 3.2: Persistence and Asymptotic Stability in the Original System -/

section OriginalSystemPersistence

private lemma analyticOnNhd_averagedField_univ (a μ : ℝ) {F : ℝ → ℝ}
    (hF_an : AnalyticOnNhd ℝ F univ) :
    AnalyticOnNhd ℝ (Function.uncurry (averagedField a μ F)) univ := by
  intro q _
  have ht : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ r.1) q := analyticAt_fst
  have hφ : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ r.2.1) q := analyticAt_fst.comp analyticAt_snd
  have hp : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ r.2.2) q := analyticAt_snd.comp analyticAt_snd
  have hF_q : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ F r.1) q := (hF_an q.1 trivial).comp ht
  change AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ (r.2.2,
    -Real.sin r.2.1 - μ * r.2.2 - (a ^ 2 / 4) * Real.sin (2 * r.2.1) + F r.1 * Real.cos r.2.1)) q
  exact hp.prod ((((Real.analyticAt_sin.comp hφ).neg.sub (analyticAt_const.mul hp)).sub
    (analyticAt_const.mul (Real.analyticAt_sin.comp (analyticAt_const.mul hφ)))).add
    (hF_q.mul (Real.analyticAt_cos.comp hφ)))

private noncomputable def fastPivotHarmonicA (a μ : ℝ) (j : ℕ) (_ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if j = 0 then (-a * Real.sin z.1, μ * a * Real.sin z.1 + a * z.2 * Real.cos z.1)
  else (0, -(a ^ 2 / 4) * Real.sin (2 * z.1))

private lemma analyticOnNhd_fastPivotHarmonicA (a μ : ℝ) (j : ℕ) :
    AnalyticOnNhd ℝ (Function.uncurry (fastPivotHarmonicA a μ j)) univ := by
  by_cases hj : j = 0
  · subst hj
    intro q _
    have hφ : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ r.2.1) q := analyticAt_fst.comp analyticAt_snd
    have hp : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ r.2.2) q := analyticAt_snd.comp analyticAt_snd
    change AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦
      (-a * Real.sin r.2.1, μ * a * Real.sin r.2.1 + a * r.2.2 * Real.cos r.2.1)) q
    exact (analyticAt_const.mul (Real.analyticAt_sin.comp hφ)).prod
      ((analyticAt_const.mul (Real.analyticAt_sin.comp hφ)).add
        ((analyticAt_const.mul hp).mul (Real.analyticAt_cos.comp hφ)))
  · intro q _
    have hφ : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ r.2.1) q := analyticAt_fst.comp analyticAt_snd
    have heq : Function.uncurry (fastPivotHarmonicA a μ j) =
        fun r : ℝ × (ℝ × ℝ) ↦ ((0 : ℝ), -(a ^ 2 / 4) * Real.sin (2 * r.2.1)) := by
      ext r <;> simp [Function.uncurry_def, fastPivotHarmonicA, ite_eq_right hj]
    rw [heq]
    exact analyticAt_const.prod
      (analyticAt_const.mul (Real.analyticAt_sin.comp (analyticAt_const.mul hφ)))

private lemma averagedField_add_fastOsc_eq_originalField (a μ : ℝ) (F : ℝ → ℝ)
    {omega₀ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hω : omega₀ ≠ 0) (t : ℝ) (z : ℝ × ℝ) :
    averagedField a μ F t z +
        ODE.fastOscHarmonicTerm omega₀ 2 k (fastPivotHarmonicA a μ) (fun _ _ _ ↦ (0, 0)) t z =
      originalField μ (deriv (fastPivotLaw a (1 / ((k : ℝ) * omega₀)))) F t z := by
  have hden : (k : ℝ) * omega₀ ≠ 0 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    exact mul_ne_zero hk_pos.ne' hω
  have heps : (1 / ((k : ℝ) * omega₀)) ≠ 0 := one_div_ne_zero hden
  rw [originalField_fastPivot_fourier_decomp a μ F heps t z, ODE.fastOscHarmonicTerm_apply,
    Finset.sum_range_succ, Finset.sum_range_one]
  have harg : t / (1 / ((k : ℝ) * omega₀)) = (k : ℝ) * omega₀ * t := by
    field_simp [hden]
  rw [harg]
  have h10 : (1 : ℕ) ≠ 0 := by decide
  simp only [fastPivotHarmonicA, ite_true, ite_eq_right h10.elim, zero_add, Nat.cast_one]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_zero, add_zero, one_mul] <;> ring_nf

private lemma isPendulumForcedSol_of_originalSystemSol {μ : ℝ} {h F : ℝ → ℝ}
    (hh2 : ∀ t, DifferentiableAt ℝ (deriv h) t)
    {x : ℝ → ℝ × ℝ} (hx : ∀ t : ℝ, HasDerivAt x (originalField μ (deriv h) F t (x t)) t) :
    IsPendulumForcedSol 1 1 1 μ h F (fun t ↦ (x t).1) := by
  have hfst : ∀ t : ℝ, deriv (fun s ↦ (x s).1) t + deriv h t * Real.sin ((x t).1) = (x t).2 := by
    intro t
    have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx t)
    simp only [originalField_apply] at hd
    change HasDerivAt (fun s ↦ (x s).1) ((x t).2 - deriv h t * Real.sin (x t).1) t at hd
    linarith [hd.deriv]
  refine (isPendulumForcedSol_unit_iff_isOriginalSystemSol hh2).mpr fun t ↦ ?_
  have heq : (fun s ↦ ((x s).1, deriv (fun r ↦ (x r).1) s +
      deriv h s * Real.sin (x s).1)) = x := funext fun s ↦ Prod.ext rfl (hfst s)
  have hxt : ((x t).1, deriv (fun r ↦ (x r).1) t + deriv h t * Real.sin (x t).1) = x t :=
    Prod.ext rfl (hfst t)
  rw [heq, hxt]
  exact hx t

/-- **Section 3.2 (Persistence and asymptotic stability in `\eqref{eq2}` and `\eqref{eq1}`)**:
if the averaged system `\eqref{eq3}` admits a `2π`-periodic solution `xBar` inside an open set `U`
whose period-`2π` variational monodromy matrix satisfies the strict Schur--Cohn inequalities
`|M₀.det| < 1` and `|M₀.trace| < 1 + M₀.det`, then for all sufficiently large `k : ℕ`
(`ε = 1 / k`), the original system `\eqref{eq2}` admits a `2π`-periodic solution `x_k` inside `U`
within `C / k` of `xBar` that has strict Schur--Cohn monodromy and is locally asymptotically stable
on `Set.Ici t₀` for all `t₀ : ℝ`, and its angular coordinate solves `\eqref{eq1}`. -/
theorem originalSystem_periodic_asymptoticallyStable_of_averaged
    {a μ : ℝ} {F : ℝ → ℝ} (hF_an : AnalyticOnNhd ℝ F univ)
    (hF_per : Function.Periodic F (2 * Real.pi))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {xBar : ℝ → ℝ × ℝ}
    (hxBar_per : ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ F) xBar)
    (hxBar_U : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), xBar t ∈ U)
    (hSC : let M₀ := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
        let vec := fderiv ℝ (fun z ↦ averagedField a μ F s z) (xBar s)
          (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) (2 * Real.pi) 0;
      |M₀.det| < 1 ∧ |M₀.trace| < 1 + M₀.det) :
    ∃ (C : ℝ) (K₀ : ℕ), 0 ≤ C ∧ 1 ≤ K₀ ∧ ∀ k ≥ K₀, ∃ x_k : ℝ → ℝ × ℝ,
      let eps : ℝ := 1 / (k : ℝ)
      let f_k : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := originalField μ (deriv (fastPivotLaw a eps)) F
      ODE.IsNonautPeriodicODESol (2 * Real.pi) f_k x_k ∧
      IsPendulumForcedSol 1 1 1 μ (fastPivotLaw a eps) F (fun t ↦ (x_k t).1) ∧
      (∀ t : ℝ, x_k t ∈ U) ∧
      (∀ t : ℝ, ‖x_k t - xBar t‖ ≤ C / (k : ℝ)) ∧
      (let M_k := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
          let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
          let vec := fderiv ℝ (fun z ↦ f_k s z) (x_k s) (if j = 0 then (1, 0) else (0, 1))
          if i = 0 then vec.1 else vec.2) (2 * Real.pi) 0;
        |M_k.det| < 1 ∧ |M_k.trace| < 1 + M_k.det) ∧
      ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn f_k x_k t₀ := by
  have hf₀_an : AnalyticOnNhd ℝ (Function.uncurry (averagedField a μ F)) (univ ×ˢ U) :=
    (analyticOnNhd_averagedField_univ a μ hF_an).mono (subset_univ _)
  have hf₀_per : ∀ t z, averagedField a μ F (t + 2 * Real.pi) z = averagedField a μ F t z :=
    fun t z ↦ by simp only [averagedField_apply, hF_per t]
  have hA_an : ∀ j < 2, AnalyticOnNhd ℝ
      (Function.uncurry (fastPivotHarmonicA a μ j)) (univ ×ˢ U) := fun j _ ↦
    (analyticOnNhd_fastPivotHarmonicA a μ j).mono (subset_univ _)
  let B₀ : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ _ _ ↦ (0, 0)
  have hB_an : ∀ j < 2, AnalyticOnNhd ℝ (Function.uncurry (B₀ j)) (univ ×ˢ U) := fun _ _ ↦ by
    change AnalyticOnNhd ℝ (fun _ : ℝ × (ℝ × ℝ) ↦ ((0 : ℝ), (0 : ℝ))) ((univ : Set ℝ) ×ˢ U)
    exact analyticOnNhd_const
  obtain ⟨C, K₀, hC0, hK₀, hk_fn⟩ :=
    ODE.exists_asymptoticallyStable_periodic_sol_of_fastOscAveraging Real.two_pi_pos zero_lt_one
      (one_mul _) 2 hU hf₀_an hf₀_per hA_an hB_an (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      hxBar_per hxBar_U hSC
  refine ⟨C, K₀, hC0, hK₀, fun k hk ↦ ?_⟩
  obtain ⟨x_k, hxk_sol, hxk_U, hxk_dist, hxk_SC, hxk_stab⟩ := hk_fn k hk
  have hk1 : 1 ≤ k := hK₀.trans hk
  have heps : 1 / (k : ℝ) ≠ 0 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    exact one_div_ne_zero hk_pos.ne'
  have hfk_eq : (fun t z ↦ averagedField a μ F t z +
        ODE.fastOscHarmonicTerm 1 2 k (fastPivotHarmonicA a μ) (fun _ _ _ ↦ (0, 0)) t z) =
      originalField μ (deriv (fastPivotLaw a (1 / (k : ℝ)))) F := by
    funext t z
    simpa only [mul_one] using
      averagedField_add_fastOsc_eq_originalField a μ F hk1 one_ne_zero t z
  rw [hfk_eq] at hxk_sol hxk_SC hxk_stab
  have hpend := isPendulumForcedSol_of_originalSystemSol
    (fun t ↦ (hasDerivAt_deriv_fastPivotLaw heps t).differentiableAt) hxk_sol.2
  exact ⟨x_k, hxk_sol, hpend, hxk_U, hxk_dist, hxk_SC, hxk_stab⟩

/-- **Section 3.2 (Non-falling persistence in `\eqref{eq2}` and `\eqref{eq1}`)**:
refines `originalSystem_periodic_asymptoticallyStable_of_averaged` when `xBar` is strictly
non-falling, showing that for all sufficiently large `k` the persistent `2π`-periodic solution
`x_k` of `\eqref{eq2}`/`\eqref{eq1}` also remains strictly non-falling (`φ_k(t) ∈ (π/2, 3π/2)`). -/
theorem originalSystem_strictNonFalling_periodic_asymptoticallyStable_of_averaged
    {a μ : ℝ} {F : ℝ → ℝ} (hF_an : AnalyticOnNhd ℝ F univ)
    (hF_per : Function.Periodic F (2 * Real.pi))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {xBar : ℝ → ℝ × ℝ}
    (hxBar_per : ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ F) xBar)
    (hxBar_U : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), xBar t ∈ U)
    (hxBar_snf : IsStrictNonFalling (fun t ↦ (xBar t).1))
    (hSC : let M₀ := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
        let vec := fderiv ℝ (fun z ↦ averagedField a μ F s z) (xBar s)
          (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) (2 * Real.pi) 0;
      |M₀.det| < 1 ∧ |M₀.trace| < 1 + M₀.det) :
    ∃ (C : ℝ) (K₁ : ℕ), 0 ≤ C ∧ 1 ≤ K₁ ∧ ∀ k ≥ K₁, ∃ x_k : ℝ → ℝ × ℝ,
      let eps : ℝ := 1 / (k : ℝ)
      let f_k : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := originalField μ (deriv (fastPivotLaw a eps)) F
      ODE.IsNonautPeriodicODESol (2 * Real.pi) f_k x_k ∧
      IsPendulumForcedSol 1 1 1 μ (fastPivotLaw a eps) F (fun t ↦ (x_k t).1) ∧
      IsStrictNonFalling (fun t ↦ (x_k t).1) ∧
      IsNonFalling (fun t ↦ (x_k t).1) ∧
      (∀ t : ℝ, x_k t ∈ U) ∧
      (∀ t : ℝ, ‖x_k t - xBar t‖ ≤ C / (k : ℝ)) ∧
      (let M_k := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
          let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
          let vec := fderiv ℝ (fun z ↦ f_k s z) (x_k s) (if j = 0 then (1, 0) else (0, 1))
          if i = 0 then vec.1 else vec.2) (2 * Real.pi) 0;
        |M_k.det| < 1 ∧ |M_k.trace| < 1 + M_k.det) ∧
      ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn f_k x_k t₀ := by
  obtain ⟨C, K₀, hC0, hK₀, hk_fn⟩ :=
    originalSystem_periodic_asymptoticallyStable_of_averaged hF_an hF_per hU hxBar_per hxBar_U hSC
  let margin : ℝ → ℝ := fun t ↦ min ((xBar t).1 - Real.pi / 2) (3 * Real.pi / 2 - (xBar t).1)
  have hm_cont : Continuous margin := by
    have h1 := continuous_fst.comp hxBar_per.continuous
    exact (h1.sub continuous_const).min (continuous_const.sub h1)
  obtain ⟨tMin, _, htMin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr Real.two_pi_pos.le) (hm_cont.continuousOn (s := Icc 0 (2 * Real.pi)))
  have hm_pos : 0 < margin tMin := lt_min (by linarith [(hxBar_snf tMin).1])
    (by linarith [(hxBar_snf tMin).2])
  have hm_all : ∀ t : ℝ, margin tMin ≤ margin t := fun t ↦ by
    let j : ℤ := ⌊t / (2 * Real.pi)⌋
    have hfl := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * Real.pi)))
    have hlt := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
    have hmem : t - (j : ℝ) * (2 * Real.pi) ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith, by linarith⟩
    have hm_per : Function.Periodic margin (2 * Real.pi) := fun s ↦ by
      simp only [margin, hxBar_per.1 s]
    have hle := htMin hmem
    change margin tMin ≤ margin (t - (j : ℝ) * (2 * Real.pi)) at hle
    rwa [hm_per.sub_int_mul_eq j] at hle
  obtain ⟨K_nf, hK_nf⟩ := exists_nat_gt (C / margin tMin)
  let K₁ : ℕ := max K₀ K_nf
  refine ⟨C, K₁, hC0, hK₀.trans (le_max_left _ _), fun k hk ↦ ?_⟩
  obtain ⟨x_k, hxk_sol, hpend, hxk_U, hxk_dist, hxk_SC, hxk_stab⟩ :=
    hk_fn k ((le_max_left _ _).trans hk)
  have hk_gt : C / margin tMin < (k : ℝ) :=
    hK_nf.trans_le (by exact_mod_cast (le_max_right K₀ K_nf).trans hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (show 1 ≤ k from (hK₀.trans (le_max_left _ _)).trans hk)
  have hC_lt : C / (k : ℝ) < margin tMin := by
    rw [div_lt_iff₀ hk_pos]
    have h1 := (div_lt_iff₀ hm_pos).mp hk_gt
    linarith
  have hsnf : IsStrictNonFalling (fun t ↦ (x_k t).1) := fun t ↦ by
    have hd : |(x_k t).1 - (xBar t).1| < margin tMin :=
      ((le_max_left _ _ : |(x_k t).1 - (xBar t).1| ≤ ‖x_k t - xBar t‖).trans
        (hxk_dist t)).trans_lt hC_lt
    have hm_t := hm_all t
    have hlo : Real.pi / 2 < (x_k t).1 := by
      linarith [(abs_lt.mp hd).1, le_trans hm_t (min_le_left _ _)]
    have hhi : (x_k t).1 < 3 * Real.pi / 2 := by
      linarith [(abs_lt.mp hd).2, le_trans hm_t (min_le_right _ _)]
    exact ⟨hlo, hhi⟩
  exact ⟨x_k, hxk_sol, hpend, hsnf, hsnf.isNonFalling, hxk_U, hxk_dist, hxk_SC, hxk_stab⟩

private lemma schurCohn_pow {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : |M.det| < 1) (htr : |M.trace| < 1 + M.det) {p : ℕ} (hp : 1 ≤ p) :
    |(M ^ p).det| < 1 ∧ |(M ^ p).trace| < 1 + (M ^ p).det := by
  obtain ⟨P, θ, hP, ⟨hθ0, hθ1⟩, hP_contr⟩ := ODE.exists_posDef_norm_mulVec_le_of_schurCohn hdet htr
  obtain ⟨c₁, c₂, hc₁, _, hP_equiv⟩ := ODE.prodFinTwo_posDef_norm_equiv P hP
  let normP : (Fin 2 → ℝ) → ℝ := fun v ↦
    Real.sqrt (dotProduct ![v 0, v 1] (P *ᵥ ![v 0, v 1]))
  have hP_pos_of_ne : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < normP v := fun v hv ↦ by
    have hpos_vec : 0 < ‖(v 0, v 1)‖ := by
      rw [norm_pos_iff]
      intro h0
      apply hv
      ext i
      fin_cases i
      · exact congrArg Prod.fst h0
      · exact congrArg Prod.snd h0
    exact (mul_pos hc₁ hpos_vec).trans_le (hP_equiv (v 0, v 1)).1
  have hP_pow : ∀ (n : ℕ) (v : Fin 2 → ℝ), normP ((M ^ n) *ᵥ v) ≤ θ ^ n * normP v := by
    intro n v
    induction n with
    | zero => simp [normP]
    | succ n ih =>
      have hvec_eq : (M ^ (n + 1)) *ᵥ v = M *ᵥ ((M ^ n) *ᵥ v) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hvec_eq]
      have hstep := hP_contr (((M ^ n) *ᵥ v) 0, ((M ^ n) *ᵥ v) 1)
      have hv_eq : ![(M *ᵥ ((M ^ n) *ᵥ v)) 0, (M *ᵥ ((M ^ n) *ᵥ v)) 1] =
          ![((ODE.prodMatrixCLM M) (((M ^ n) *ᵥ v) 0, ((M ^ n) *ᵥ v) 1)).1,
            ((ODE.prodMatrixCLM M) (((M ^ n) *ᵥ v) 0, ((M ^ n) *ᵥ v) 1)).2] := by
        ext i; fin_cases i <;>
          simp [ODE.prodMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hstep' : normP (M *ᵥ ((M ^ n) *ᵥ v)) ≤ θ * normP ((M ^ n) *ᵥ v) := by
        dsimp only [normP]
        rw [hv_eq]
        exact hstep
      exact hstep'.trans ((mul_le_mul_of_nonneg_left ih hθ0.le).trans_eq (by rw [pow_succ']; ring))
  have hpow_eig : ∀ (ρ : ℝ) (v : Fin 2 → ℝ), 1 ≤ |ρ| → v ≠ 0 → (M ^ p) *ᵥ v = ρ • v → False := by
    intro ρ v hρ hv heig
    have hcontr : normP ((M ^ p) *ᵥ v) ≤ θ ^ p * normP v := hP_pow p v
    have hθp_lt : θ ^ p < 1 := pow_lt_one₀ hθ0.le hθ1 (by omega)
    have hnorm_pos : 0 < normP v := hP_pos_of_ne v hv
    have hnorm_rho : normP (ρ • v) = |ρ| * normP v := by
      let u : Fin 2 → ℝ := ![v 0, v 1]
      have hvec : ![((ρ • v) 0), ((ρ • v) 1)] = ρ • u := by
        ext i; fin_cases i <;> simp [u]
      have hdot : dotProduct (ρ • u) (P *ᵥ (ρ • u)) = ρ ^ 2 * dotProduct u (P *ᵥ u) := by
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      dsimp only [normP]
      rw [hvec, hdot, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq_eq_abs]
    rw [heig, hnorm_rho] at hcontr
    have h1 : |ρ| * normP v ≤ θ ^ p * normP v := hcontr
    have h2 : |ρ| ≤ θ ^ p := le_of_mul_le_mul_right h1 hnorm_pos
    linarith
  have hdet_pow : |(M ^ p).det| < 1 := by
    rw [Matrix.det_pow, abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hdet (by omega)
  have htr_pow : |(M ^ p).trace| < 1 + (M ^ p).det := by
    rw [abs_lt]
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · obtain ⟨ρ, v, hρ, hv, heig⟩ :=
          ODE.exists_eigenvector_norm_gt_one_of_not_schurCohn (M := M ^ p) (Or.inl (by linarith))
        exact hpow_eig ρ v hρ.le hv heig
      · have hdet_eq : (1 + M ^ p).det = 0 := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.add_apply, Matrix.one_apply_eq,
            Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
          have htr_m := Matrix.trace_fin_two (M ^ p)
          have hdet_m := Matrix.det_fin_two (M ^ p)
          linarith
        obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_eq
        have heig : (M ^ p) *ᵥ v = (-1 : ℝ) • v := by
          rw [Matrix.add_mulVec, Matrix.one_mulVec] at hmv
          ext i; have hi := congrFun hmv i; simp [eq_neg_of_add_eq_zero_right hi]
        exact hpow_eig (-1) v (by norm_num) hv heig
    · by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · obtain ⟨ρ, v, hρ, hv, heig⟩ :=
          ODE.exists_eigenvector_norm_gt_one_of_not_schurCohn (M := M ^ p) (Or.inr (by linarith))
        exact hpow_eig ρ v hρ.le hv heig
      · have hdet_eq : (1 - M ^ p).det = 0 := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.sub_apply, Matrix.one_apply_eq,
            Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_sub]
          have htr_m := Matrix.trace_fin_two (M ^ p)
          have hdet_m := Matrix.det_fin_two (M ^ p)
          linarith
        obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_eq
        have heig : (M ^ p) *ᵥ v = (1 : ℝ) • v := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hmv
          ext i; have hi := congrFun hmv i; simp [(eq_of_sub_eq_zero hi).symm]
        exact hpow_eig 1 v (by norm_num) hv heig
  exact ⟨hdet_pow, htr_pow⟩

/-- **Section 3.2 (General commensurable periods `ε = p / q`)**: for any rational period ratio
`p ≥ 1` (`2π * (p / q)` commensurable with `2π`), an asymptotically stable `2π`-periodic solution
`xBar` of `\eqref{eq3}` inside `U` with strict Schur--Cohn monodromy persists for all sufficiently
large `q : ℕ` (`ε = p / q`) as a `(2π * p)`-periodic, locally asymptotically stable solution of
`\eqref{eq2}`/`\eqref{eq1}` within `C / q` of `xBar`. -/
theorem originalSystem_commensurable_periodic_asymptoticallyStable_of_averaged
    {a μ : ℝ} {F : ℝ → ℝ} (hF_an : AnalyticOnNhd ℝ F univ)
    (hF_per : Function.Periodic F (2 * Real.pi))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {xBar : ℝ → ℝ × ℝ}
    (hxBar_per : ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ F) xBar)
    (hxBar_U : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), xBar t ∈ U)
    (hSC : let M₀ := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
        let vec := fderiv ℝ (fun z ↦ averagedField a μ F s z) (xBar s)
          (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) (2 * Real.pi) 0;
      |M₀.det| < 1 ∧ |M₀.trace| < 1 + M₀.det)
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ (C : ℝ) (K₀ : ℕ), 0 ≤ C ∧ 1 ≤ K₀ ∧ ∀ q ≥ K₀, ∃ x_q : ℝ → ℝ × ℝ,
      let eps : ℝ := (p : ℝ) / (q : ℝ)
      let f_q : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := originalField μ (deriv (fastPivotLaw a eps)) F
      ODE.IsNonautPeriodicODESol ((p : ℝ) * (2 * Real.pi)) f_q x_q ∧
      IsPendulumForcedSol 1 1 1 μ (fastPivotLaw a eps) F (fun t ↦ (x_q t).1) ∧
      (∀ t : ℝ, x_q t ∈ U) ∧
      (∀ t : ℝ, ‖x_q t - xBar t‖ ≤ C / (q : ℝ)) ∧
      ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn f_q x_q t₀ := by
  let T : ℝ := (p : ℝ) * (2 * Real.pi)
  let omega₀ : ℝ := 1 / (p : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hT_pos : 0 < T := mul_pos hp_pos Real.two_pi_pos
  have hω_pos : 0 < omega₀ := one_div_pos.mpr hp_pos
  have hωT : omega₀ * T = 2 * Real.pi := by dsimp only [omega₀, T]; field_simp [hp_pos.ne']
  have hf₀_an : AnalyticOnNhd ℝ (Function.uncurry (averagedField a μ F)) (univ ×ˢ U) :=
    (analyticOnNhd_averagedField_univ a μ hF_an).mono (subset_univ _)
  have hf₀_per : ∀ t z, averagedField a μ F (t + T) z = averagedField a μ F t z := fun t z ↦ by
    have hFp := hF_per.nat_mul p t
    rw [show t + (p : ℝ) * (2 * Real.pi) = t + T from rfl] at hFp
    simp only [averagedField_apply, hFp]
  have hxBar_T : ODE.IsNonautPeriodicODESol T (averagedField a μ F) xBar :=
    ⟨hxBar_per.1.nat_mul p, hxBar_per.2⟩
  have hxBar_U_all : ∀ t : ℝ, xBar t ∈ U := fun t ↦ by
    let m : ℤ := ⌊t / (2 * Real.pi)⌋
    have hfl := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * Real.pi)))
    have hlt := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
    rw [(hxBar_per.1.sub_int_mul_eq m).symm]
    exact hxBar_U _ ⟨by linarith, by linarith⟩
  have hA_an : ∀ j < 2, AnalyticOnNhd ℝ
      (Function.uncurry (fastPivotHarmonicA a μ j)) (univ ×ˢ U) := fun j _ ↦
    (analyticOnNhd_fastPivotHarmonicA a μ j).mono (subset_univ _)
  let B₀ : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ _ _ ↦ (0, 0)
  have hB_an : ∀ j < 2, AnalyticOnNhd ℝ (Function.uncurry (B₀ j)) (univ ×ˢ U) := fun _ _ ↦ by
    change AnalyticOnNhd ℝ (fun _ : ℝ × (ℝ × ℝ) ↦ ((0 : ℝ), (0 : ℝ))) ((univ : Set ℝ) ×ˢ U)
    exact analyticOnNhd_const
  let A_ext : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j : Fin 2 ↦
    let vec := fderiv ℝ (fun z ↦ averagedField a μ F t z) (xBar t)
      (if j = 0 then (1, 0) else (0, 1))
    if i = 0 then vec.1 else vec.2
  have hA_ext_eq : ∀ t : ℝ, A_ext t = Matrix.of ![![0, 1],
      ![-Real.cos (xBar t).1 - (a ^ 2 / 2) * Real.cos (2 * (xBar t).1) -
        F t * Real.sin (xBar t).1, -μ]] := fun t ↦ by
    ext i j
    dsimp only [A_ext]
    rw [Matrix.of_apply, show (fun z ↦ averagedField a μ F t z) = averagedField a μ F t from rfl,
      (hasFDerivAt_averagedField a μ F t (xBar t)).fderiv]
    fin_cases i <;> fin_cases j <;> simp [ODE.prodMatrixCLM_apply]
  have hA_ext_cont : Continuous A_ext := by
    rw [funext hA_ext_eq]
    refine continuous_matrix fun i j ↦ ?_
    have hx_c := continuous_fst.comp hxBar_per.continuous
    have hF_c := hF_an.continuous
    fin_cases i <;> fin_cases j <;> first | exact continuous_const |
      exact (((Real.continuous_cos.comp hx_c).neg).sub
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul hx_c)))).sub
        (hF_c.mul (Real.continuous_sin.comp hx_c))
  have hA_ext_per : Function.Periodic A_ext (2 * Real.pi) := fun t ↦ by
    rw [hA_ext_eq, hA_ext_eq, show (xBar (t + 2 * Real.pi)).1 = (xBar t).1 from
      congrArg Prod.fst (hxBar_per.1 t), hF_per t]
  let A_small : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j : Fin 2 ↦
    let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
    let vec := fderiv ℝ (fun z ↦ averagedField a μ F s z) (xBar s)
      (if j = 0 then (1, 0) else (0, 1))
    if i = 0 then vec.1 else vec.2
  let A_big : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j : Fin 2 ↦
    let s := projIcc 0 T hT_pos.le t
    let vec := fderiv ℝ (fun z ↦ averagedField a μ F s z) (xBar s)
      (if j = 0 then (1, 0) else (0, 1))
    if i = 0 then vec.1 else vec.2
  have hA_small_cont : Continuous A_small := by
    have hs : Continuous (fun t ↦ (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t : ℝ)) :=
      continuous_subtype_val.comp (continuous_projIcc (h := Real.two_pi_pos.le))
    have hcomp : A_small = A_ext ∘ fun t ↦ (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t : ℝ) :=
      rfl
    rw [hcomp]
    exact hA_ext_cont.comp hs
  have hA_big_cont : Continuous A_big := by
    have hs : Continuous (fun t ↦ (projIcc 0 T hT_pos.le t : ℝ)) :=
      continuous_subtype_val.comp (continuous_projIcc (h := hT_pos.le))
    have hcomp : A_big = A_ext ∘ fun t ↦ (projIcc 0 T hT_pos.le t : ℝ) := rfl
    rw [hcomp]
    exact hA_ext_cont.comp hs
  obtain ⟨K₁, hK₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA_ext_cont.continuousOn (s := Icc 0 (2 * Real.pi)))
  obtain ⟨K₂, hK₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA_ext_cont.continuousOn (s := Icc 0 T))
  have hK₁_nn : 0 ≤ max K₁ 0 := le_max_right _ _
  have hK₂_nn : 0 ≤ max K₂ 0 := le_max_right _ _
  have hsmall_eq : TauCeti.dysonSeriesLeft A_small (2 * Real.pi) =
      TauCeti.dysonSeriesLeft A_ext (2 * Real.pi) := by
    have hdiff0 : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ‖A_small t - A_ext t‖ ≤ 0 := fun t ht ↦ by
      have hs : (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t : ℝ) = t :=
        congrArg Subtype.val (projIcc_of_mem Real.two_pi_pos.le ht)
      have hsub : A_small t = A_ext t := by
        dsimp only [A_small, A_ext]; simp only [hs]
      rw [hsub, sub_self, norm_zero]
    have hle := ODE.dysonSeriesLeft_sub_le Real.two_pi_pos.le hK₁_nn hK₁_nn le_rfl
      hA_small_cont hA_ext_cont
      (fun t ht ↦ by
        have hs : (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t : ℝ) = t :=
          congrArg Subtype.val (projIcc_of_mem Real.two_pi_pos.le ht)
        change ‖A_ext (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t)‖ ≤ max K₁ 0
        rw [hs]
        exact (hK₁ t ht).trans (le_max_left _ _))
      (fun t ht ↦ (hK₁ t ht).trans (le_max_left _ _)) hdiff0
    rw [mul_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hbig_eq : TauCeti.dysonSeriesLeft A_big T = TauCeti.dysonSeriesLeft A_ext T := by
    have hdiff0 : ∀ t ∈ Icc (0 : ℝ) T, ‖A_big t - A_ext t‖ ≤ 0 := fun t ht ↦ by
      have hs : (projIcc 0 T hT_pos.le t : ℝ) = t :=
        congrArg Subtype.val (projIcc_of_mem hT_pos.le ht)
      have hsub : A_big t = A_ext t := by dsimp only [A_big, A_ext]; simp only [hs]
      rw [hsub, sub_self, norm_zero]
    have hle := ODE.dysonSeriesLeft_sub_le hT_pos.le hK₂_nn hK₂_nn le_rfl
      hA_big_cont hA_ext_cont
      (fun t ht ↦ by
        have hs : (projIcc 0 T hT_pos.le t : ℝ) = t :=
          congrArg Subtype.val (projIcc_of_mem hT_pos.le ht)
        change ‖A_ext (projIcc 0 T hT_pos.le t)‖ ≤ max K₂ 0
        rw [hs]
        exact (hK₂ t ht).trans (le_max_left _ _))
      (fun t ht ↦ (hK₂ t ht).trans (le_max_left _ _)) hdiff0
    rw [mul_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hSC_big : let M₀ := TauCeti.monodromyOp A_big T 0;
      |M₀.det| < 1 ∧ |M₀.trace| < 1 + M₀.det := by
    dsimp only
    rw [TauCeti.monodromyOp_zero_right, hbig_eq]
    have hpow : TauCeti.dysonSeriesLeft A_ext T =
        TauCeti.dysonSeriesLeft A_ext (2 * Real.pi) ^ p :=
      TauCeti.dysonSeriesLeft_natCast_mul_of_periodic hA_ext_cont hA_ext_per p
    rw [hpow, ← hsmall_eq, ← TauCeti.monodromyOp_zero_right A_small (2 * Real.pi)]
    exact schurCohn_pow hSC.1 hSC.2 hp
  obtain ⟨C, K₀, hC0, hK₀, hk_fn⟩ :=
    ODE.exists_asymptoticallyStable_periodic_sol_of_fastOscAveraging hT_pos hω_pos hωT 2 hU
      hf₀_an hf₀_per hA_an hB_an (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      hxBar_T (fun t _ ↦ hxBar_U_all t) hSC_big
  refine ⟨C, K₀, hC0, hK₀, fun q hq ↦ ?_⟩
  obtain ⟨x_q, hxq_sol, hxq_U, hxq_dist, _, hxq_stab⟩ := hk_fn q hq
  have hq1 : 1 ≤ q := hK₀.trans hq
  have heps_eq : (p : ℝ) / (q : ℝ) = 1 / ((q : ℝ) * omega₀) := by
    dsimp only [omega₀]; field_simp [hp_pos.ne']
  have heps_ne : ((p : ℝ) / (q : ℝ)) ≠ 0 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    exact div_ne_zero hp_pos.ne' hq_pos.ne'
  have hfk_eq : (fun t z ↦ averagedField a μ F t z +
        ODE.fastOscHarmonicTerm omega₀ 2 q (fastPivotHarmonicA a μ) (fun _ _ _ ↦ (0, 0)) t z) =
      originalField μ (deriv (fastPivotLaw a ((p : ℝ) / (q : ℝ)))) F := by
    funext t z
    rw [heps_eq]
    exact averagedField_add_fastOsc_eq_originalField a μ F hq1 hω_pos.ne' t z
  rw [hfk_eq] at hxq_sol hxq_stab
  have hpend := isPendulumForcedSol_of_originalSystemSol
    (fun t ↦ (hasDerivAt_deriv_fastPivotLaw heps_ne t).differentiableAt) hxq_sol.2
  exact ⟨x_q, hxq_sol, hpend, hxq_U, hxq_dist, hxq_stab⟩

end OriginalSystemPersistence

/-! ## Section 4.1--4.2: Equilibrium Stability, Lifted Analytical Cases, and Poincaré Norm -/

section SpecializationsAndPoincareNorm

/-- **Classical Kapitza upward stability (`a > √2`, Section 4.2)**: for `μ > 0` and
`2 < a ^ 2` (in particular `a > √2`), the upward equilibrium `(π, 0)` of the unforced averaged
system `\eqref{eq3}` (`F ≡ 0`) has strict Schur--Cohn period-`2π` monodromy and is locally
asymptotically stable on `Set.Ici t₀` for every `t₀ : ℝ`. -/
theorem upwardEquilibrium_asymptoticallyStable_of_gt_sqrt_two {a μ : ℝ}
    (hμ : 0 < μ) (ha : 2 < a ^ 2) :
    (let M₀ := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
        let vec := fderiv ℝ (fun z ↦ averagedField a μ 0 s z) (upwardEquilibrium s)
          (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) (2 * Real.pi) 0;
      |M₀.det| < 1 ∧ |M₀.trace| < 1 + M₀.det) ∧
    ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn (averagedField a μ 0) upwardEquilibrium t₀ := by
  let A_var : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-(a ^ 2 / 2 - 1), -μ]]
  have hA_eq : (fun t : ℝ ↦ Matrix.of fun i j : Fin 2 ↦
      let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
      let vec := fderiv ℝ (fun z ↦ averagedField a μ 0 s z) (upwardEquilibrium s)
        (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then vec.1 else vec.2) = fun _ ↦ A_var := by
    ext t i j
    dsimp only
    rw [upwardEquilibrium_apply]
    have hfd := (hasFDerivAt_averagedField a μ 0
      (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) (Real.pi, 0)).fderiv
    rw [show (fun z ↦ averagedField a μ 0 (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) z) =
        averagedField a μ 0 (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) from rfl, hfd]
    fin_cases i <;> fin_cases j <;>
      simp [A_var, ODE.prodMatrixCLM_apply, Real.cos_pi, Real.cos_two_pi, Real.sin_pi]
  have htr_neg : A_var.trace < 0 := by
    rw [Matrix.trace_fin_two]
    simp only [A_var, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hdet_pos : 0 < A_var.det := by
    rw [Matrix.det_fin_two]
    simp only [A_var, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  obtain ⟨hdet, htr⟩ := ODE.monodromyOp_const_hurwitz_schurCohn Real.two_pi_pos htr_neg hdet_pos
  have hSC : let M₀ := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
        let vec := fderiv ℝ (fun z ↦ averagedField a μ 0 s z) (upwardEquilibrium s)
          (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) (2 * Real.pi) 0;
      |M₀.det| < 1 ∧ |M₀.trace| < 1 + M₀.det := by
    dsimp only; rw [hA_eq]; exact ⟨hdet, htr⟩
  have hfield_c1 : ContDiffOn ℝ 1 (Function.uncurry (averagedField a μ 0)) univ :=
    (analyticOnNhd_averagedField_univ a μ analyticOnNhd_const).contDiffOn isOpen_univ.uniqueDiffOn
  refine ⟨hSC, fun t₀ ↦ ODE.isNonautAsymptoticallyStableOn_of_monodromy_schurCohn Real.two_pi_pos
    isOpen_univ hfield_c1 (fun _ _ ↦ rfl) (isNonautPeriodicODESol_upwardEquilibrium a μ)
    (fun _ _ ↦ trivial) hSC.1 hSC.2 t₀⟩

/-- **Kapitza pendulum zero-forcing lift (`a > √2`)**: for `μ > 0` and `2 < a ^ 2`, there exists
`K₀ ≥ 1` such that for all `k ≥ K₀`, the unforced original system `\eqref{eq2}`/`\eqref{eq1}`
with `ε = 1 / k` has a `2π`-periodic strictly non-falling asymptotically stable solution within
`C / k` of `upwardEquilibrium`. -/
theorem originalSystem_zeroForcing_upward_periodic_asymptoticallyStable
    {a μ : ℝ} (hμ : 0 < μ) (ha : 2 < a ^ 2) :
    ∃ (C : ℝ) (K₀ : ℕ), 0 ≤ C ∧ 1 ≤ K₀ ∧ ∀ k ≥ K₀, ∃ x_k : ℝ → ℝ × ℝ,
      let eps : ℝ := 1 / (k : ℝ)
      let f_k : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := originalField μ (deriv (fastPivotLaw a eps)) 0
      ODE.IsNonautPeriodicODESol (2 * Real.pi) f_k x_k ∧
      IsPendulumForcedSol 1 1 1 μ (fastPivotLaw a eps) 0 (fun t ↦ (x_k t).1) ∧
      IsStrictNonFalling (fun t ↦ (x_k t).1) ∧
      (∀ t : ℝ, ‖x_k t - upwardEquilibrium t‖ ≤ C / (k : ℝ)) ∧
      ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn f_k x_k t₀ := by
  obtain ⟨hSC, _⟩ := upwardEquilibrium_asymptoticallyStable_of_gt_sqrt_two hμ ha
  obtain ⟨C, K₀, hC0, hK₀, hk_fn⟩ :=
    originalSystem_strictNonFalling_periodic_asymptoticallyStable_of_averaged
      analyticOnNhd_const (fun _ ↦ rfl) isOpen_univ (isNonautPeriodicODESol_upwardEquilibrium a μ)
      (fun _ _ ↦ trivial) isStrictNonFalling_upwardEquilibrium hSC
  refine ⟨C, K₀, hC0, hK₀, fun k hk ↦ ?_⟩
  obtain ⟨x_k, hxk_sol, hpend, hsnf, _, _, hxk_dist, _, hxk_stab⟩ := hk_fn k hk
  exact ⟨x_k, hxk_sol, hpend, hsnf, hxk_dist, hxk_stab⟩

/-- **Lifted Proposition 1 for the original system `\eqref{eq2}`/`\eqref{eq1}`**:
for `μ > 0`, `2 < a ^ 2`, and a real-analytic `2π`-periodic forcing `f`, for all sufficiently small
`c > 0` and all sufficiently large `k ≥ K₀ c` (`ε = 1 / k`), the original system `\eqref{eq2}` and
`\eqref{eq1}` with `F(t) = c * f(t)` admits a `2π`-periodic strictly non-falling, locally
asymptotically stable solution converging to the Proposition 1 averaged branch `x c` as `k → ∞`. -/
theorem originalSystem_prop1_smallForcing_nonFalling_asymptoticallyStable
    {a μ : ℝ} (hμ : 0 < μ) (ha : 2 < a ^ 2) {f : ℝ → ℝ}
    (hf_an : AnalyticOnNhd ℝ f univ) (hf_per : Function.Periodic f (2 * Real.pi)) :
    ∃ (xBar : ℝ → ℝ → ℝ × ℝ) (δ : ℝ), 0 < δ ∧ ∀ c ∈ Ioo 0 δ,
      ∃ (C : ℝ) (K₀ : ℕ), 0 ≤ C ∧ 1 ≤ K₀ ∧ ∀ k ≥ K₀, ∃ x_k : ℝ → ℝ × ℝ,
        let eps : ℝ := 1 / (k : ℝ)
        let f_k : ℝ → (ℝ × ℝ) → (ℝ × ℝ) :=
          originalField μ (deriv (fastPivotLaw a eps)) (fun s ↦ c * f s)
        ODE.IsNonautPeriodicODESol (2 * Real.pi) f_k x_k ∧
        IsPendulumForcedSol 1 1 1 μ (fastPivotLaw a eps) (fun s ↦ c * f s)
          (fun t ↦ (x_k t).1) ∧
        IsStrictNonFalling (fun t ↦ (x_k t).1) ∧
        (∀ t : ℝ, ‖x_k t - xBar c t‖ ≤ C / (k : ℝ)) ∧
        ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn f_k x_k t₀ := by
  obtain ⟨V, hV_open, h0_V, _, _, _, z₀, hz₀_an, hz₀_base, xBar, δ₁, hδ₁_pos,
      hx_spec, _, hx0_eq, hx_pos⟩ :=
    proposition_one_averaged_small_forcing hμ ha hf_an hf_per
  obtain ⟨C₀, hC₀_ev⟩ := ((hz₀_an 0 h0_V).differentiableAt.hasFDerivAt.isBigO_sub).bound
  obtain ⟨C₀', _, hC₀'_ev⟩ :
      ∃ C₀' ≥ 0, ∀ᶠ c : ℝ in 𝓝 0, ‖z₀ c - (Real.pi, (0 : ℝ))‖ ≤ C₀' * |c| := by
    refine ⟨max C₀ 0, le_max_right _ _, hC₀_ev.mono fun c hc ↦ ?_⟩
    rw [hz₀_base, sub_zero, Real.norm_eq_abs] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  obtain ⟨L, M_f, hL_pos, hM_f_nn, hM_f_bd, hgr⟩ :=
    averagedField_gronwall_bound (a := a) (φ₀ := Real.pi) (abs_nonneg μ) zero_le_one
      Real.sin_pi hf_an.continuous
  let C_w : ℝ := C₀' * Real.exp (L * (2 * Real.pi)) + M_f / L * (Real.exp (L * (2 * Real.pi)) - 1)
  have hC_w_nn : 0 ≤ C_w := add_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (mul_nonneg (div_nonneg hM_f_nn hL_pos.le)
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hL_pos.le Real.two_pi_pos.le))))
  have hc1_ev : ∀ᶠ c : ℝ in 𝓝 0, |c| ≤ 1 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun c hc ↦ by
      simpa [Real.dist_eq] using (Metric.mem_ball.mp hc).le
  obtain ⟨δ_w, hδ_w_pos, hδ_w_ball⟩ :=
    Metric.mem_nhds_iff.mp ((hV_open.eventually_mem h0_V).and (hc1_ev.and hC₀'_ev))
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-(a ^ 2 / 2 - 1), -μ]]
  have htr0 : A₀.trace < 0 := by
    rw [Matrix.trace_fin_two]; simp only [A₀, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linarith
  have hdet0 : 0 < A₀.det := by
    rw [Matrix.det_fin_two]; simp only [A₀, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linarith
  obtain ⟨hdet_sc0, htr_sc0⟩ := ODE.monodromyOp_const_hurwitz_schurCohn Real.two_pi_pos htr0 hdet0
  rw [TauCeti.monodromyOp_zero_right] at hdet_sc0 htr_sc0
  obtain ⟨η, hη_pos, hSC_ball⟩ := ODE.schurCohn_open_ball hdet_sc0 htr_sc0
  let K₀ : ℝ := max 1 (a ^ 2 / 2 + μ + 1)
  have hK₀_nn : 0 ≤ K₀ := by positivity
  let C_A : ℝ := (1 + a ^ 2) * C_w + M_f
  have hC_A_nn : 0 ≤ C_A := by positivity
  let K₁ : ℝ := K₀ + C_A
  have hK₁_nn : 0 ≤ K₁ := by positivity
  let C_D : ℝ := (2 * Real.pi) * Real.exp ((K₁ + K₀) * (2 * Real.pi)) * C_A
  let δ_sc : ℝ := min 1 (η / (C_D + 1))
  let δ : ℝ := min δ₁ (min δ_w δ_sc)
  refine ⟨xBar, δ, lt_min hδ₁_pos (lt_min hδ_w_pos (lt_min zero_lt_one (by positivity))),
    fun c hc ↦ ?_⟩
  obtain ⟨hc1, hct⟩ := lt_min_iff.mp hc.2
  obtain ⟨hcw, hc_sc⟩ := lt_min_iff.mp hct
  have hmem_ball : c ∈ Metric.ball (0 : ℝ) δ_w := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hc.1]; exact hcw
  obtain ⟨hcV, hc_le1, hz0_bd⟩ := hδ_w_ball hmem_ball
  have hxc_sol := (hx_spec c hcV).1
  have hxc_snf : IsStrictNonFalling (fun t ↦ (xBar c t).1) :=
    (hx_pos c ⟨hc.1, hc1⟩).2
  have hxc_bd : ∀ t : ℝ, ‖xBar c t - (Real.pi, (0 : ℝ))‖ ≤ C_w * c := fun t ↦ by
    have hgr_t := hgr (le_rfl : |μ| ≤ |μ|) hc_le1 hxc_sol t
    rw [(hx_spec c hcV).2.1, gronwallBound_of_K_ne_0 hL_pos.ne'] at hgr_t
    have hc_abs : |c| = c := abs_of_pos hc.1
    rw [hc_abs] at hz0_bd hgr_t
    calc ‖xBar c t - (Real.pi, (0 : ℝ))‖
        ≤ ‖z₀ c - (Real.pi, (0 : ℝ))‖ * Real.exp (L * (2 * Real.pi)) +
            M_f * c / L * (Real.exp (L * (2 * Real.pi)) - 1) := hgr_t
      _ ≤ (C₀' * c) * Real.exp (L * (2 * Real.pi)) +
            M_f * c / L * (Real.exp (L * (2 * Real.pi)) - 1) := by
          gcongr
      _ = C_w * c := by dsimp only [C_w]; ring
  let A_c : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j : Fin 2 ↦
    let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
    let vec := fderiv ℝ (fun z ↦ averagedField a μ (fun r ↦ c * f r) s z) (xBar c s)
      (if j = 0 then (1, 0) else (0, 1))
    if i = 0 then vec.1 else vec.2
  have hA_c_eq : ∀ t : ℝ, A_c t =
      let s := (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t : ℝ)
      Matrix.of ![![0, 1], ![-Real.cos (xBar c s).1 - (a ^ 2 / 2) * Real.cos (2 * (xBar c s).1) -
        (c * f s) * Real.sin (xBar c s).1, -μ]] := fun t ↦ by
    ext i j; dsimp only [A_c]; simp only [Matrix.of_apply]
    rw [show (fun z ↦ averagedField a μ (fun r ↦ c * f r) _ z) =
        averagedField a μ (fun r ↦ c * f r) _ from rfl,
      (hasFDerivAt_averagedField a μ (fun r ↦ c * f r) _ _).fderiv]
    fin_cases i <;> fin_cases j <;> simp [ODE.prodMatrixCLM_apply]
  have hA_c_cont : Continuous A_c := by
    rw [funext hA_c_eq]; refine continuous_matrix fun i j ↦ ?_
    have hs_c : Continuous (fun t : ℝ ↦ (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t : ℝ)) :=
      continuous_subtype_val.comp (continuous_projIcc (h := Real.two_pi_pos.le))
    have hx_c := continuous_fst.comp (hxc_sol.continuous.comp hs_c)
    have hf_c := hf_an.continuous.comp hs_c
    fin_cases i <;> fin_cases j <;> first | exact continuous_const |
      exact (((Real.continuous_cos.comp hx_c).neg).sub
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul hx_c)))).sub
        ((continuous_const.mul hf_c).mul (Real.continuous_sin.comp hx_c))
  have hA0_norm : ‖A₀‖ ≤ K₀ := by
    rw [Matrix.linfty_opNorm_def, ← NNReal.coe_mk K₀ hK₀_nn, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    have h00 : A₀ 0 0 = 0 := rfl; have h01 : A₀ 0 1 = 1 := rfl
    have h10 : A₀ 1 0 = -(a ^ 2 / 2 - 1) := rfl; have h11 : A₀ 1 1 = -μ := rfl
    rw [← NNReal.coe_le_coe]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [Fin.sum_univ_two, h00, h01, h10, h11, NNReal.coe_add, NNReal.coe_mk,
        coe_nnNorm, Real.norm_eq_abs]
    · norm_num; exact le_max_left _ _
    · rw [abs_neg, abs_neg, abs_of_pos (by linarith : 0 < a ^ 2 / 2 - 1), abs_of_pos hμ]
      exact (by linarith : a ^ 2 / 2 - 1 + μ ≤ a ^ 2 / 2 + μ + 1).trans (le_max_right _ _)
  have hAc_diff : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ‖A_c t - A₀‖ ≤ C_A * c := fun t ht ↦ by
    have hs : (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem Real.two_pi_pos.le ht)
    have hφ_bd : |(xBar c t).1 - Real.pi| ≤ C_w * c :=
      (le_max_left _ _ : |(xBar c t).1 - Real.pi| ≤ ‖xBar c t - (Real.pi, (0 : ℝ))‖).trans
        (hxc_bd t)
    have ht1 : |-Real.cos (xBar c t).1 - (-Real.cos Real.pi)| ≤ C_w * c := by
      have h := Real.lipschitzWith_cos.dist_le_mul (xBar c t).1 Real.pi
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
      rw [show -Real.cos (xBar c t).1 - -Real.cos Real.pi =
          -(Real.cos (xBar c t).1 - Real.cos Real.pi) by ring, abs_neg]
      exact h.trans hφ_bd
    have ht2 : |(a ^ 2 / 2) * Real.cos (2 * (xBar c t).1) -
        (a ^ 2 / 2) * Real.cos (2 * Real.pi)| ≤ a ^ 2 * C_w * c := by
      have h := Real.lipschitzWith_cos.dist_le_mul (2 * (xBar c t).1) (2 * Real.pi)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
      rw [show |2 * (xBar c t).1 - 2 * Real.pi| = 2 * |(xBar c t).1 - Real.pi| by
        rw [← mul_sub, abs_mul, abs_of_pos two_pos]] at h
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      calc (a ^ 2 / 2) * |Real.cos (2 * (xBar c t).1) - Real.cos (2 * Real.pi)|
          ≤ (a ^ 2 / 2) * (2 * C_w * c) := by gcongr; linarith
        _ = a ^ 2 * C_w * c := by ring
    have ht3 : |(c * f t) * Real.sin (xBar c t).1| ≤ M_f * c := by
      rw [abs_mul, abs_mul, abs_of_pos hc.1]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hM_f_bd t ht) hc.1.le)
        (Real.abs_sin_le_one _) (abs_nonneg _) (mul_nonneg hc.1.le hM_f_nn)).trans_eq (by ring)
    have h10_bd : |(A_c t - A₀) 1 0| ≤ C_A * c := by
      rw [Matrix.sub_apply, hA_c_eq t]
      dsimp only []; rw [hs]
      simp only [A₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcos_eq : -Real.cos (xBar c t).1 - (a ^ 2 / 2) * Real.cos (2 * (xBar c t).1) -
          c * f t * Real.sin (xBar c t).1 - -(a ^ 2 / 2 - 1) =
          (-Real.cos (xBar c t).1 - -Real.cos Real.pi) -
            ((a ^ 2 / 2) * Real.cos (2 * (xBar c t).1) - (a ^ 2 / 2) * Real.cos (2 * Real.pi)) -
            c * f t * Real.sin (xBar c t).1 := by
        rw [Real.cos_pi, Real.cos_two_pi]; ring
      rw [hcos_eq]
      have htri := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ht1 ht2)) ht3)
      exact htri.trans_eq (by dsimp only [C_A]; ring)
    have hrow0 : ∀ j : Fin 2, (A_c t - A₀) 0 j = 0 := fun j ↦ by
      fin_cases j <;> simp [hA_c_eq t, A₀]
    have h11 : (A_c t - A₀) 1 1 = 0 := by simp [hA_c_eq t, A₀]
    rw [Matrix.linfty_opNorm_def, ← NNReal.coe_mk (C_A * c) (mul_nonneg hC_A_nn hc.1.le),
      NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [Fin.sum_univ_two, hrow0, nnNorm_zero, add_zero, NNReal.coe_zero, NNReal.coe_mk]
      exact mul_nonneg hC_A_nn hc.1.le
    · simp only [Fin.sum_univ_two, h11, nnNorm_zero, add_zero, NNReal.coe_mk, coe_nnNorm,
        Real.norm_eq_abs]; exact h10_bd
  have hAc_norm : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ‖A_c t‖ ≤ K₁ := fun t ht ↦ by
    have h1 := (hAc_diff t ht).trans (mul_le_of_le_one_right hC_A_nn (abs_le.mp hc_le1).2)
    exact (by simpa using norm_add_le (A_c t - A₀) A₀ : ‖A_c t‖ ≤ ‖A_c t - A₀‖ + ‖A₀‖).trans
      (by linarith)
  have hSC_c : let M₀ := TauCeti.monodromyOp A_c (2 * Real.pi) 0;
      |M₀.det| < 1 ∧ |M₀.trace| < 1 + M₀.det := by
    have hle := ODE.dysonSeriesLeft_sub_le Real.two_pi_pos.le hK₁_nn hK₀_nn
      (mul_nonneg hC_A_nn hc.1.le) hA_c_cont continuous_const hAc_norm (fun _ _ ↦ hA0_norm) hAc_diff
    have hlt : ‖TauCeti.dysonSeriesLeft A_c (2 * Real.pi) -
        TauCeti.dysonSeriesLeft (fun _ ↦ A₀) (2 * Real.pi)‖ < η := by
      have hc_lt_eta : c < η / (C_D + 1) := hc_sc.trans_le (min_le_right _ _)
      have hden : 0 < C_D + 1 := by positivity
      have h1 := (lt_div_iff₀ hden).mp hc_lt_eta
      have h2 : C_D * c < η := by
        have h3 : C_D * c ≤ (C_D + 1) * c := mul_le_mul_of_nonneg_right (by linarith) hc.1.le
        linarith
      exact hle.trans_lt (by rwa [show (2 * Real.pi) * Real.exp ((K₁ + K₀) * (2 * Real.pi)) *
        (C_A * c) = C_D * c by dsimp only [C_D]; ring])
    dsimp only; rw [TauCeti.monodromyOp_zero_right]
    exact hSC_ball (TauCeti.dysonSeriesLeft A_c (2 * Real.pi)) hlt
  have hcf_an : AnalyticOnNhd ℝ (fun s : ℝ ↦ c * f s) univ := analyticOnNhd_const.mul hf_an
  have hcf_per : Function.Periodic (fun s : ℝ ↦ c * f s) (2 * Real.pi) := fun s ↦ by
    simp only [hf_per s]
  obtain ⟨C, K₀', hC0, hK₀', hk_fn⟩ :=
    originalSystem_strictNonFalling_periodic_asymptoticallyStable_of_averaged hcf_an hcf_per
      isOpen_univ hxc_sol (fun _ _ ↦ trivial) hxc_snf hSC_c
  refine ⟨C, K₀', hC0, hK₀', fun k hk ↦ ?_⟩
  obtain ⟨x_k, hxk_sol, hpend, hsnf, _, _, hxk_dist, _, hxk_stab⟩ := hk_fn k hk
  exact ⟨x_k, hxk_sol, hpend, hsnf, hxk_dist, hxk_stab⟩

/-- **Lifted Proposition 2 for the original system `\eqref{eq2}`/`\eqref{eq1}`**:
for `2 < a ^ 2` with `√(a ^ 2 / 2 - 1) ∉ ℤ` and any real-analytic `2π`-periodic forcing `f`,
there exists `δ > 0` such that for all `μ ∈ (0, δ)` and all sufficiently large `k ≥ K₀ μ`
(`ε = 1 / k`), `\eqref{eq2}`/`\eqref{eq1}` with `F(t) = μ f(t)` admits a `2π`-periodic strictly
non-falling, locally asymptotically stable solution. -/
theorem originalSystem_prop2_upward_nonFalling_asymptoticallyStable
    {a : ℝ} (ha : 2 < a ^ 2) {f : ℝ → ℝ}
    (hf_an : AnalyticOnNhd ℝ f univ) (hf_per : Function.Periodic f (2 * Real.pi))
    (hlam : ∀ n : ℤ, Real.sqrt (a ^ 2 / 2 - 1) ≠ (n : ℝ)) :
    ∃ δ > 0, ∀ μ ∈ Ioo 0 δ, ∃ xBar : ℝ → ℝ × ℝ,
      ∃ (C : ℝ) (K₀ : ℕ), 0 ≤ C ∧ 1 ≤ K₀ ∧ ∀ k ≥ K₀, ∃ x_k : ℝ → ℝ × ℝ,
        let eps : ℝ := 1 / (k : ℝ)
        let f_k : ℝ → (ℝ × ℝ) → (ℝ × ℝ) :=
          originalField μ (deriv (fastPivotLaw a eps)) (fun s ↦ μ * f s)
        ODE.IsNonautPeriodicODESol (2 * Real.pi) f_k x_k ∧
        IsPendulumForcedSol 1 1 1 μ (fastPivotLaw a eps) (fun s ↦ μ * f s)
          (fun t ↦ (x_k t).1) ∧
        IsStrictNonFalling (fun t ↦ (x_k t).1) ∧
        (∀ t : ℝ, ‖x_k t - xBar t‖ ≤ C / (k : ℝ)) ∧
        ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn f_k x_k t₀ := by
  obtain ⟨δ, hδ, hprop2⟩ := proposition_two_upward_nonfalling_monodromy ha hf_an hf_per hlam
  refine ⟨δ, hδ, fun μ hμ ↦ ?_⟩
  obtain ⟨xBar, hxBar_sol, hxBar_snf, hxBar_SC, _⟩ := hprop2 μ hμ
  have hmf_an : AnalyticOnNhd ℝ (fun s : ℝ ↦ μ * f s) univ := analyticOnNhd_const.mul hf_an
  have hmf_per : Function.Periodic (fun s : ℝ ↦ μ * f s) (2 * Real.pi) := fun s ↦ by
    simp only [hf_per s]
  obtain ⟨C, K₀, hC0, hK₀, hk_fn⟩ :=
    originalSystem_strictNonFalling_periodic_asymptoticallyStable_of_averaged hmf_an hmf_per
      isOpen_univ hxBar_sol (fun _ _ ↦ trivial) hxBar_snf hxBar_SC
  refine ⟨xBar, C, K₀, hC0, hK₀, fun k hk ↦ ?_⟩
  obtain ⟨x_k, hxk_sol, hpend, hsnf, _, _, hxk_dist, _, hxk_stab⟩ := hk_fn k hk
  exact ⟨x_k, hxk_sol, hpend, hsnf, hxk_dist, hxk_stab⟩

private lemma monodromy_averagedField_eq_dampedHill {a μ : ℝ} {F : ℝ → ℝ}
    (hF_cont : Continuous F)
    {z : ℝ → ℝ × ℝ} (hz_sol : ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ F) z) :
    TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
        let vec := fderiv ℝ (fun w ↦ averagedField a μ F s w) (z s)
          (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) (2 * Real.pi) 0 =
      TauCeti.monodromyOp (ODE.dampedHillCompanion (fun t ↦ Real.cos (z t).1 +
        (a ^ 2 / 2) * Real.cos (2 * (z t).1) + F t * Real.sin (z t).1) μ) (2 * Real.pi) 0 := by
  let q : ℝ → ℝ := fun t ↦
    Real.cos (z t).1 + (a ^ 2 / 2) * Real.cos (2 * (z t).1) + F t * Real.sin (z t).1
  let A₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j : Fin 2 ↦
    let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
    let vec := fderiv ℝ (fun w ↦ averagedField a μ F s w) (z s)
      (if j = 0 then (1, 0) else (0, 1))
    if i = 0 then vec.1 else vec.2
  let A₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := ODE.dampedHillCompanion q μ
  have hA₁_eq : ∀ t : ℝ, A₁ t =
      ODE.dampedHillCompanion q μ (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) := fun t ↦ by
    ext i j; dsimp only [A₁]
    rw [Matrix.of_apply, show (fun w ↦ averagedField a μ F _ w) = averagedField a μ F _ from rfl,
      (hasFDerivAt_averagedField a μ F _ _).fderiv]
    fin_cases i <;> fin_cases j <;>
      simp [ODE.prodMatrixCLM_apply, ODE.dampedHillCompanion_apply, q]; ring
  have hq_cont : Continuous q := by
    have hx := continuous_fst.comp hz_sol.continuous
    exact ((Real.continuous_cos.comp hx).add
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul hx)))).add
      (hF_cont.mul (Real.continuous_sin.comp hx))
  have hA₂_cont : Continuous A₂ := ODE.continuous_dampedHillCompanion hq_cont μ
  have hA₁_cont : Continuous A₁ := by
    rw [funext hA₁_eq]
    exact hA₂_cont.comp (continuous_subtype_val.comp (continuous_projIcc (h := Real.two_pi_pos.le)))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA₂_cont.continuousOn (s := Icc 0 (2 * Real.pi)))
  have hK_nn : 0 ≤ max K 0 := le_max_right _ _
  have hdiff : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ‖A₁ t - A₂ t‖ ≤ 0 := fun t ht ↦ by
    have hs : (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem Real.two_pi_pos.le ht)
    rw [hA₁_eq t, hs, sub_self, norm_zero]
  have hle := ODE.dysonSeriesLeft_sub_le Real.two_pi_pos.le hK_nn hK_nn le_rfl hA₁_cont hA₂_cont
    (fun t ht ↦ by
      have hs : (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t : ℝ) = t :=
        congrArg Subtype.val (projIcc_of_mem Real.two_pi_pos.le ht)
      rw [hA₁_eq t, hs]; exact (hK t ht).trans (le_max_left _ _))
    (fun t ht ↦ (hK t ht).trans (le_max_left _ _)) hdiff
  rw [mul_zero] at hle
  rw [TauCeti.monodromyOp_zero_right, TauCeti.monodromyOp_zero_right]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- **Lifted Proposition 3 for the original system `\eqref{eq2}`/`\eqref{eq1}`**:
under the repaired Proposition 3 hypotheses for a real-analytic `2π`-periodic horizontal
forcing `F`, both the averaged system `\eqref{eq3}` and, for all sufficiently large `k`
(`ε = 1 / k`), the original system `\eqref{eq2}`/`\eqref{eq1}` admit `2π`-periodic strictly
non-falling, locally asymptotically stable solutions. -/
theorem originalSystem_prop3_duffing_nonFalling_asymptoticallyStable
    {k_exp : ℝ≥0∞} {a μ : ℝ} (ha : 2 < a ^ 2) (hμ : 0 < μ) {F : ℝ → ℝ}
    (hF_an : AnalyticOnNhd ℝ F univ) (hF_per : Function.Periodic F (2 * Real.pi))
    (hF_max : ∀ t, -F t * Real.cos (phiMaxTwo a) < kapitzaEffectiveForce a (phiMaxTwo a))
    (hF_min : ∀ t, kapitzaEffectiveForce a (phiMinTwo a) < -F t * Real.cos (phiMinTwo a))
    {f : ℝ → ℝ} (hf_mem : ODE.MemDampedTorresSet k_exp μ f)
    (hf_le : ∀ᵐ t ∂Measure.restrict volume (Ioo 0 (2 * Real.pi)),
      ∀ φ ∈ Icc (phiMaxTwo a) (phiMinTwo a),
        Real.cos φ + (a ^ 2 / 2) * Real.cos (2 * φ) + F t * Real.sin φ ≤ f t)
    (hnondeg : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → Function.Periodic φ (2 * Real.pi) →
      (∀ t, φ t ∈ Ioo (phiMaxTwo a) (phiMinTwo a)) →
      (∀ t, deriv (deriv φ) t + μ * deriv φ t +
        Real.sin (φ t) + (a ^ 2 / 4) * Real.sin (2 * φ t) - F t * Real.cos (φ t) = 0) →
      let q : ℝ → ℝ := fun t ↦
        Real.cos (φ t) + (a ^ 2 / 2) * Real.cos (2 * φ t) + F t * Real.sin (φ t)
      let M := TauCeti.monodromyOp (ODE.dampedHillCompanion q μ) (2 * Real.pi) 0
      (1 - M).det ≠ 0 ∨ ((∀ t, 0 ≤ q t) ∧ ODE.IsPosPeriodicAE (2 * Real.pi) q)) :
    ∃ z : ℝ → ℝ × ℝ, ∃ (C : ℝ) (K₀ : ℕ), 0 ≤ C ∧ 1 ≤ K₀ ∧ ∀ k ≥ K₀, ∃ x_k : ℝ → ℝ × ℝ,
      let eps : ℝ := 1 / (k : ℝ)
      let f_k : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := originalField μ (deriv (fastPivotLaw a eps)) F
      ODE.IsNonautPeriodicODESol (2 * Real.pi) f_k x_k ∧
      IsPendulumForcedSol 1 1 1 μ (fastPivotLaw a eps) F (fun t ↦ (x_k t).1) ∧
      IsStrictNonFalling (fun t ↦ (x_k t).1) ∧
      (∀ t : ℝ, ‖x_k t - z t‖ ≤ C / (k : ℝ)) ∧
      ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn f_k x_k t₀ := by
  obtain ⟨z, hz_sol, hz_snf, _, _, hz_SC, _⟩ :=
    repaired_proposition_three_averaged_duffing ha hμ (hF_an.contDiff.of_le le_top) hF_per
      hF_max hF_min hf_mem hf_le hnondeg
  have hSC' : let M₀ := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
        let vec := fderiv ℝ (fun w ↦ averagedField a μ F s w) (z s)
          (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) (2 * Real.pi) 0;
      |M₀.det| < 1 ∧ |M₀.trace| < 1 + M₀.det := by
    dsimp only; rw [monodromy_averagedField_eq_dampedHill hF_an.continuous hz_sol]
    exact hz_SC
  obtain ⟨C, K₀, hC0, hK₀, hk_fn⟩ :=
    originalSystem_strictNonFalling_periodic_asymptoticallyStable_of_averaged hF_an hF_per
      isOpen_univ hz_sol (fun _ _ ↦ trivial) hz_snf hSC'
  refine ⟨z, C, K₀, hC0, hK₀, fun k hk ↦ ?_⟩
  obtain ⟨x_k, hxk_sol, hpend, hsnf, _, _, hxk_dist, _, hxk_stab⟩ := hk_fn k hk
  exact ⟨x_k, hxk_sol, hpend, hsnf, hxk_dist, hxk_stab⟩

/-- **Explicit original-system non-falling witness (Section 3.1/3.2)**: for `a = 3 / 2`, `μ = 1`,
and `F(t) = (1 / 200) cos t`, for all sufficiently large `k` (`ε = 1 / k`), the original system
`\eqref{eq2}`/`\eqref{eq1}` unconditionally admits a `2π`-periodic strictly non-falling, locally
asymptotically stable solution without any extra hypotheses. -/
theorem originalSystem_prop3_explicit_witness :
    let a : ℝ := 3 / 2
    let μ : ℝ := 1
    let F : ℝ → ℝ := fun t ↦ (1 / 200 : ℝ) * Real.cos t
    ∃ z : ℝ → ℝ × ℝ, ∃ (C : ℝ) (K₀ : ℕ), 0 ≤ C ∧ 1 ≤ K₀ ∧ ∀ k ≥ K₀, ∃ x_k : ℝ → ℝ × ℝ,
      let eps : ℝ := 1 / (k : ℝ)
      let f_k : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := originalField μ (deriv (fastPivotLaw a eps)) F
      ODE.IsNonautPeriodicODESol (2 * Real.pi) f_k x_k ∧
      IsPendulumForcedSol 1 1 1 μ (fastPivotLaw a eps) F (fun t ↦ (x_k t).1) ∧
      IsStrictNonFalling (fun t ↦ (x_k t).1) ∧
      (∀ t : ℝ, ‖x_k t - z t‖ ≤ C / (k : ℝ)) ∧
      ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn f_k x_k t₀ := by
  intro a μ F
  obtain ⟨hF_an, hF_per, _, _, _, _, _, z, hz_sol, hz_snf, _, _, _, hz_SC, _⟩ :=
    proposition_three_explicit_analytic_witness
  have hSC' : let M₀ := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
        let vec := fderiv ℝ (fun w ↦ averagedField a μ F s w) (z s)
          (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) (2 * Real.pi) 0;
      |M₀.det| < 1 ∧ |M₀.trace| < 1 + M₀.det := by
    dsimp only; rw [monodromy_averagedField_eq_dampedHill hF_an.continuous hz_sol]
    exact hz_SC
  obtain ⟨C, K₀, hC0, hK₀, hk_fn⟩ :=
    originalSystem_strictNonFalling_periodic_asymptoticallyStable_of_averaged hF_an hF_per
      isOpen_univ hz_sol (fun _ _ ↦ trivial) hz_snf hSC'
  refine ⟨z, C, K₀, hC0, hK₀, fun k hk ↦ ?_⟩
  obtain ⟨x_k, hxk_sol, hpend, hsnf, _, _, hxk_dist, _, hxk_stab⟩ := hk_fn k hk
  exact ⟨x_k, hxk_sol, hpend, hsnf, hxk_dist, hxk_stab⟩

/-- **Lifted Lemma 1 (Section 4.1, lines 353--354)**: for any real-analytic `2π`-periodic strictly
non-falling trajectory `φ` (such as `polekhinCosineSol A`) stabilized in `\eqref{eq3}` with strict
Schur--Cohn variational monodromy under `F = inverseForcing a μ φ`, the original system
`\eqref{eq2}`/`\eqref{eq1}` admits for all sufficiently large `k` (`ε = 1 / k`) a `2π`-periodic
strictly non-falling asymptotically stable solution within `C / k` of `(φ, φ')`. -/
theorem originalSystem_inverseForcing_of_schurCohn (a μ : ℝ) {φ : ℝ → ℝ}
    (hφ_an : AnalyticOnNhd ℝ φ univ) (hφ_per : Function.Periodic φ (2 * Real.pi))
    (hφ_nf : IsStrictNonFalling φ)
    (hSC : let M₀ := TauCeti.monodromyOp (ODE.dampedHillCompanion (fun t ↦ Real.cos (φ t) +
        (a ^ 2 / 2) * Real.cos (2 * φ t) +
        inverseForcing a μ φ t * Real.sin (φ t)) μ) (2 * Real.pi) 0;
      |M₀.det| < 1 ∧ |M₀.trace| < 1 + M₀.det) :
    ∃ (C : ℝ) (K₀ : ℕ), 0 ≤ C ∧ 1 ≤ K₀ ∧ ∀ k ≥ K₀, ∃ x_k : ℝ → ℝ × ℝ,
      let eps : ℝ := 1 / (k : ℝ)
      let F := inverseForcing a μ φ
      let f_k : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := originalField μ (deriv (fastPivotLaw a eps)) F
      ODE.IsNonautPeriodicODESol (2 * Real.pi) f_k x_k ∧
      IsPendulumForcedSol 1 1 1 μ (fastPivotLaw a eps) F (fun t ↦ (x_k t).1) ∧
      IsStrictNonFalling (fun t ↦ (x_k t).1) ∧
      (∀ t : ℝ, ‖x_k t - (φ t, deriv φ t)‖ ≤ C / (k : ℝ)) ∧
      ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn f_k x_k t₀ := by
  have hF_an : AnalyticOnNhd ℝ (inverseForcing a μ φ) univ :=
    analyticOnNhd_inverseForcing a μ hφ_an hφ_nf
  obtain ⟨F₀, ⟨hF₀_per, hF₀_sol⟩, hF₀_uniq⟩ :=
    existsUnique_periodic_forcing_of_strictNonFalling a μ (hφ_an.contDiff.of_le le_top)
      hφ_per hφ_nf
  have hF_per : Function.Periodic (inverseForcing a μ φ) (2 * Real.pi) := fun t ↦ by
    simp only [inverseForcing_def, hφ_per t, hφ_per.deriv t, hφ_per.deriv.deriv t]
  have hsol : ODE.IsNonautPeriodicODESol (2 * Real.pi)
      (averagedField a μ (inverseForcing a μ φ)) (fun t ↦ (φ t, deriv φ t)) := by
    have h1 : ∀ t : ℝ, HasDerivAt φ (deriv φ t) t := fun t ↦
      (hφ_an t trivial).differentiableAt.hasDerivAt
    have h2 : ∀ t : ℝ, HasDerivAt (deriv φ)
        (-Real.sin (φ t) - μ * deriv φ t - (a ^ 2 / 4) * Real.sin (2 * φ t) +
          inverseForcing a μ φ t * Real.cos (φ t)) t := fun t ↦ by
      refine (hφ_an.deriv t trivial).differentiableAt.hasDerivAt.congr_deriv ?_
      simp only [inverseForcing_def, div_mul_cancel₀ _ (hφ_nf.cos_neg t).ne]; ring
    exact ⟨fun t ↦ Prod.ext (hφ_per t) (hφ_per.deriv t), fun t ↦ (h1 t).prodMk (h2 t)⟩
  have hSC' : let M₀ := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
        let vec := fderiv ℝ (fun w ↦ averagedField a μ (inverseForcing a μ φ) s w)
          (φ s, deriv φ s) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) (2 * Real.pi) 0;
      |M₀.det| < 1 ∧ |M₀.trace| < 1 + M₀.det := by
    dsimp only; rw [monodromy_averagedField_eq_dampedHill hF_an.continuous hsol]
    exact hSC
  obtain ⟨C, K₀, hC0, hK₀, hk_fn⟩ :=
    originalSystem_strictNonFalling_periodic_asymptoticallyStable_of_averaged hF_an hF_per
      isOpen_univ hsol (fun _ _ ↦ trivial) hφ_nf hSC'
  refine ⟨C, K₀, hC0, hK₀, fun k hk ↦ ?_⟩
  obtain ⟨x_k, hxk_sol, hpend, hsnf, _, _, hxk_dist, _, hxk_stab⟩ := hk_fn k hk
  exact ⟨x_k, hxk_sol, hpend, hsnf, hxk_dist, hxk_stab⟩

/-- Global spatial Lipschitz continuity of `averagedField a μ F t` on `t ∈ Icc 0 (2 * π)` for any
bounded forcing `|F t| ≤ M_F`. -/
theorem lipschitzWith_averagedField {a μ M_F : ℝ} (hM_F : 0 ≤ M_F) {F : ℝ → ℝ}
    (hF_bd : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), |F t| ≤ M_F) :
    ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      LipschitzWith (1 + |μ| + a ^ 2 / 2 + M_F).toNNReal (averagedField a μ F t) := by
  intro t ht
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  have hd1 : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := by
    simpa only [Prod.fst_sub, Real.norm_eq_abs] using norm_fst_le (z₁ - z₂)
  have hd2 : |z₁.2 - z₂.2| ≤ ‖z₁ - z₂‖ := by
    simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (z₁ - z₂)
  have h1 : |z₁.2 - z₂.2| ≤ (1 + |μ| + a ^ 2 / 2 + M_F) * ‖z₁ - z₂‖ := by
    have hle : 1 ≤ 1 + |μ| + a ^ 2 / 2 + M_F := by
      have : 0 ≤ |μ| + a ^ 2 / 2 + M_F := by positivity
      linarith
    exact hd2.trans (le_mul_of_one_le_left (norm_nonneg _) hle)
  have hsin1 : |Real.sin z₁.1 - Real.sin z₂.1| ≤ ‖z₁ - z₂‖ := by
    have h := Real.lipschitzWith_sin.dist_le_mul z₁.1 z₂.1
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
    exact h.trans hd1
  have hsin2 : |(a ^ 2 / 4) * (Real.sin (2 * z₁.1) - Real.sin (2 * z₂.1))| ≤
      (a ^ 2 / 2) * ‖z₁ - z₂‖ := by
    have h := Real.lipschitzWith_sin.dist_le_mul (2 * z₁.1) (2 * z₂.1)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
    rw [show |2 * z₁.1 - 2 * z₂.1| = 2 * |z₁.1 - z₂.1| by
      rw [← mul_sub, abs_mul, abs_of_pos two_pos]] at h
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (a ^ 2 / 4) * |Real.sin (2 * z₁.1) - Real.sin (2 * z₂.1)|
        ≤ (a ^ 2 / 4) * (2 * ‖z₁ - z₂‖) := by gcongr; linarith
      _ = (a ^ 2 / 2) * ‖z₁ - z₂‖ := by ring
  have hcos1 : |F t * (Real.cos z₁.1 - Real.cos z₂.1)| ≤ M_F * ‖z₁ - z₂‖ := by
    have h := Real.lipschitzWith_cos.dist_le_mul z₁.1 z₂.1
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
    rw [abs_mul]
    exact mul_le_mul (hF_bd t ht) (h.trans hd1) (abs_nonneg _) hM_F
  have hmu : |μ * (z₁.2 - z₂.2)| ≤ |μ| * ‖z₁ - z₂‖ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd2 (abs_nonneg _)
  have hdiff2 : |(averagedField a μ F t z₁).2 - (averagedField a μ F t z₂).2| ≤
      (1 + |μ| + a ^ 2 / 2 + M_F) * ‖z₁ - z₂‖ := by
    simp only [averagedField_apply]
    have heq : (-Real.sin z₁.1 - μ * z₁.2 - (a ^ 2 / 4) * Real.sin (2 * z₁.1) +
        F t * Real.cos z₁.1) -
        (-Real.sin z₂.1 - μ * z₂.2 - (a ^ 2 / 4) * Real.sin (2 * z₂.1) +
        F t * Real.cos z₂.1) =
        -(Real.sin z₁.1 - Real.sin z₂.1) - μ * (z₁.2 - z₂.2) -
          (a ^ 2 / 4) * (Real.sin (2 * z₁.1) - Real.sin (2 * z₂.1)) +
          F t * (Real.cos z₁.1 - Real.cos z₂.1) := by ring
    rw [heq]
    have ht12 : |-(Real.sin z₁.1 - Real.sin z₂.1) - μ * (z₁.2 - z₂.2)| ≤
        ‖z₁ - z₂‖ + |μ| * ‖z₁ - z₂‖ :=
      (abs_sub _ _).trans (add_le_add (by rwa [abs_neg]) hmu)
    have htri : |-(Real.sin z₁.1 - Real.sin z₂.1) - μ * (z₁.2 - z₂.2) -
          (a ^ 2 / 4) * (Real.sin (2 * z₁.1) - Real.sin (2 * z₂.1)) +
          F t * (Real.cos z₁.1 - Real.cos z₂.1)| ≤
        ‖z₁ - z₂‖ + |μ| * ‖z₁ - z₂‖ + (a ^ 2 / 2) * ‖z₁ - z₂‖ + M_F * ‖z₁ - z₂‖ :=
      (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ht12 hsin2)) hcos1)
    exact htri.trans_eq (by ring)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (by simpa [averagedField_apply] using h1) hdiff2

/-- Poincaré period-`2π` displacement norm
`Φ(φ₀, p₀) = √((φ(2π; φ₀, p₀) - φ₀) ^ 2 + (p(2π; φ₀, p₀) - p₀) ^ 2)` for the averaged system
`\eqref{eq3}` (Section 4.2, line 406). -/
noncomputable def poincareDisplacementNorm (a μ : ℝ) (F : ℝ → ℝ) (z₀ : ℝ × ℝ) : ℝ :=
  let zEnd := ODE.poincareReturnMap (averagedField a μ F) 0 (2 * Real.pi) z₀
  Real.sqrt ((zEnd.1 - z₀.1) ^ 2 + (zEnd.2 - z₀.2) ^ 2)

/-- Definitional equality for `poincareDisplacementNorm`. -/
theorem poincareDisplacementNorm_def (a μ : ℝ) (F : ℝ → ℝ) :
    poincareDisplacementNorm a μ F = fun z₀ ↦
      let zEnd := ODE.poincareReturnMap (averagedField a μ F) 0 (2 * Real.pi) z₀
      Real.sqrt ((zEnd.1 - z₀.1) ^ 2 + (zEnd.2 - z₀.2) ^ 2) := by
  rfl

/-- Pointwise evaluation of `poincareDisplacementNorm`. -/
@[simp, grind =]
theorem poincareDisplacementNorm_apply (a μ : ℝ) (F : ℝ → ℝ) (z₀ : ℝ × ℝ) :
    poincareDisplacementNorm a μ F z₀ =
      let zEnd := ODE.poincareReturnMap (averagedField a μ F) 0 (2 * Real.pi) z₀
      Real.sqrt ((zEnd.1 - z₀.1) ^ 2 + (zEnd.2 - z₀.2) ^ 2) := by
  rfl

/-- Nonnegativity of `poincareDisplacementNorm`. -/
theorem poincareDisplacementNorm_nonneg (a μ : ℝ) (F : ℝ → ℝ) (z₀ : ℝ × ℝ) :
    0 ≤ poincareDisplacementNorm a μ F z₀ :=
  Real.sqrt_nonneg _

/-- Continuity of `poincareDisplacementNorm a μ F` on `ℝ × ℝ` for any continuous forcing `F`. -/
theorem continuous_poincareDisplacementNorm (a μ : ℝ) {F : ℝ → ℝ} (hF_cont : Continuous F) :
    Continuous (poincareDisplacementNorm a μ F) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF_cont.continuousOn (s := Icc 0 (2 * Real.pi)))
  let M_F : ℝ := max M₀ 0
  have hM_F : 0 ≤ M_F := le_max_right _ _
  have hF_bd : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), |F t| ≤ M_F := fun t ht ↦
    (by simpa [Real.norm_eq_abs] using hM₀ t ht : |F t| ≤ M₀).trans (le_max_left _ _)
  have hcont_t : ∀ z, ContinuousOn (fun t ↦ averagedField a μ F t z) (Icc 0 (2 * Real.pi)) :=
    fun z ↦ (show Continuous (fun t ↦ averagedField a μ F t z) by
      rw [funext fun t ↦ averagedField_apply a μ F t z]; fun_prop).continuousOn
  have hret_cont : Continuous (ODE.poincareReturnMap (averagedField a μ F) 0 (2 * Real.pi)) :=
    ODE.continuous_poincareReturnMap (t₀ := 0) Real.two_pi_pos.le
      (by simpa only [zero_add] using hcont_t)
      (by simpa only [zero_add] using lipschitzWith_averagedField hM_F hF_bd)
  rw [poincareDisplacementNorm_def]
  have hf1 : Continuous fun z₀ : ℝ × ℝ ↦
      (ODE.poincareReturnMap (averagedField a μ F) 0 (2 * Real.pi) z₀).1 - z₀.1 :=
    (continuous_fst.comp hret_cont).sub continuous_fst
  have hf2 : Continuous fun z₀ : ℝ × ℝ ↦
      (ODE.poincareReturnMap (averagedField a μ F) 0 (2 * Real.pi) z₀).2 - z₀.2 :=
    (continuous_snd.comp hret_cont).sub continuous_snd
  exact ((hf1.pow 2).add (hf2.pow 2)).sqrt

/-- **Zero characterization of `Φ(φ₀, p₀)` (Section 4.2, line 408)**: for any continuous
`2π`-periodic horizontal force `F`, the zeros of `poincareDisplacementNorm a μ F` are precisely
the initial states `(φ₀, p₀)` of `2π`-periodic solutions of the averaged system `\eqref{eq3}`. -/
theorem poincareDisplacementNorm_eq_zero_iff_exists_periodic (a μ : ℝ) {F : ℝ → ℝ}
    (hF_cont : Continuous F) (hF_per : Function.Periodic F (2 * Real.pi)) (z₀ : ℝ × ℝ) :
    poincareDisplacementNorm a μ F z₀ = 0 ↔
      ∃ z : ℝ → ℝ × ℝ, ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ F) z ∧
        z 0 = z₀ := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF_cont.continuousOn (s := Icc 0 (2 * Real.pi)))
  let M_F : ℝ := max M₀ 0
  have hM_F : 0 ≤ M_F := le_max_right _ _
  have hF_bd : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), |F t| ≤ M_F := fun t ht ↦
    (by simpa [Real.norm_eq_abs] using hM₀ t ht : |F t| ≤ M₀).trans (le_max_left _ _)
  have hcont_t : ∀ z, ContinuousOn (fun t ↦ averagedField a μ F t z) (Icc 0 (2 * Real.pi)) :=
    fun z ↦ (show Continuous (fun t ↦ averagedField a μ F t z) by
      rw [funext fun t ↦ averagedField_apply a μ F t z]; fun_prop).continuousOn
  have hlip := lipschitzWith_averagedField (a := a) (μ := μ) hM_F hF_bd
  have hret_eq_iff : poincareDisplacementNorm a μ F z₀ = 0 ↔
      ODE.poincareReturnMap (averagedField a μ F) 0 (2 * Real.pi) z₀ = z₀ := by
    rw [poincareDisplacementNorm_apply]
    let zEnd := ODE.poincareReturnMap (averagedField a μ F) 0 (2 * Real.pi) z₀
    have hnn : 0 ≤ (zEnd.1 - z₀.1) ^ 2 + (zEnd.2 - z₀.2) ^ 2 := by positivity
    rw [Real.sqrt_eq_zero hnn]
    constructor
    · intro hsum
      have h1 : (zEnd.1 - z₀.1) ^ 2 = 0 := by nlinarith [sq_nonneg (zEnd.2 - z₀.2)]
      have h2 : (zEnd.2 - z₀.2) ^ 2 = 0 := by nlinarith [sq_nonneg (zEnd.1 - z₀.1)]
      exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)) (sub_eq_zero.mp (sq_eq_zero_iff.mp h2))
    · intro heq
      change zEnd = z₀ at heq
      simp [heq]
  rw [hret_eq_iff]
  constructor
  · intro hfix
    obtain ⟨x, _, hx0, hx_sol, hx_ret, _⟩ :=
      ODE.poincareReturnMap_spec (t₀ := 0) Real.two_pi_pos.le
        (by simpa only [zero_add] using hcont_t) (by simpa only [zero_add] using hlip) z₀
    have hx_per_f : ∀ t y, averagedField a μ F (t + 2 * Real.pi) y = averagedField a μ F t y :=
      fun t y ↦ by simp only [averagedField_apply, hF_per t]
    have hx_eq_end : x (0 + 2 * Real.pi) = x 0 := by rw [hx_ret, hfix, hx0]
    obtain ⟨z, hz_sol, hz_agree, _⟩ :=
      ODE.exists_isNonautPeriodicODESol_of_eq_endpoint (K := univ) Real.two_pi_pos hx_per_f
        (fun _ _ ↦ trivial) (by simpa only [zero_add] using hx_sol) hx_eq_end
    refine ⟨z, hz_sol, ?_⟩
    rw [hz_agree (left_mem_Icc.mpr (by linarith [Real.two_pi_pos])), hx0]
  · rintro ⟨z, hz_sol, hz0⟩
    have hper0 := hz_sol.1 0
    have heq_ret := ODE.poincareReturnMap_eq_of_sol (t₀ := 0) Real.two_pi_pos.le
      (by simpa only [zero_add] using hcont_t) (by simpa only [zero_add] using hlip)
      hz_sol.continuous.continuousOn (fun t _ ↦ hz_sol.2 t)
    rw [hz0] at heq_ret hper0
    rw [heq_ret, hper0]

end SpecializationsAndPoincareNorm

end Papers.arxiv_2205_12057
