module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. C. Vestal, Z. E. Musielak, "Null
   Lagrangians and Gauge Functions in Dynamical Systems: Forces and Nonlinearities",
   arXiv:2210.08144 (v1), https://arxiv.org/abs/2210.08144. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import PaperLib.Analysis.ODE.HarmonicOscillator
public import PaperLib.Analysis.Variational.NullLagrangian
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Variational Foundations, Energy Gauge Terms, and Force Injection

Formalization of the 1D variational framework and force-injection mechanism from Sections 2.1,
2.2, 3.1, and 3.2 of `JPA_vm.tex` (`arXiv:2210.08144v1`), under
standard Lean axioms.

## Main declarations

* `lagrangianTimeDeriv`, `totalLagrangian`, `nullLagrangianOfGauge`,
  `eulerLagrange1D_nullLagrangianOfGauge_eq_zero`, `isActionStationary_nullLagrangianOfGauge`,
  `eulerLagrange1D_totalLagrangian_gauge`: partial time derivative `∂_t L`, total Lagrangian
  `L_s + L_n`, gauge null Lagrangian `L_n = D_t Φ`, and Euler–Lagrange / action invariance.
* `energyFunction`, `energyFunction_eq_legendreHamiltonian`,
  `energyFunction_nullLagrangianOfGauge`, `energyFunction_totalLagrangian_gauge`,
  `hasDerivAt_energyFunction`, `hasDerivAt_energyFunction_of_eulerLagrange1D_eq_zero`,
  `hasDerivAt_energyFunction_totalLagrangian_gauge`: energy function `E_L = v ∂_v L - L`,
  Legendre bridge, gauge splitting, and energy-rate law `dE/dt = x' EL(L) - ∂_t L`.
* `energyGaugeTerm`, `eulerLagrange1D_energyGaugeTerm`, `energyGaugeTerm_eq_zero_of_timeIndep`,
  `eq_and_null_of_spaceIndep`, `forall_eulerLagrange1D_energyGaugeTerm_eq_zero_iff`,
  `addSepCounterexPhi`, `erratum_eq5_counterexample`: characterization of null energy terms
  `E_n = -∂_t Φ` via `∂_x ∂_t Φ = 0` (`Φ(x, t) = A(x) + B(t)`) and counterexample.
* `modifiedLagrangian`, `eulerLagrange1D_modifiedLagrangian`,
  `eulerLagrange1D_modifiedLagrangian_eq_zero_iff`, `constForceGauge`, `stdHarmonicLagrangian`,
  `eulerLagrange1D_stdHarmonicLagrangian`, `eulerLagrange1D_modified_stdHarmonic_iff`,
  `isForcedHarmonicSol_of_modified_stdHarmonic`, `eulerLagrange1D_modified_stdHarmonic_add`:
  modified Lagrangian `L_s + σ E_n`, constant-force benchmark, and harmonic-oscillator injection.

## Source correspondence

Read against `JPA_vm.tex`:
* –: `totalLagrangian`, `nullLagrangianOfGauge`,
  `eulerLagrange1D_nullLagrangianOfGauge_eq_zero`, `isActionStationary_nullLagrangianOfGauge`,
  `eulerLagrange1D_totalLagrangian_gauge`.
* –: `energyFunction`, `energyFunction_eq_legendreHamiltonian`,
  `energyFunction_nullLagrangianOfGauge`, `energyFunction_totalLagrangian_gauge`,
  `hasDerivAt_energyFunction`, `hasDerivAt_energyFunction_of_eulerLagrange1D_eq_zero`,
  `hasDerivAt_energyFunction_totalLagrangian_gauge`, `energyGaugeTerm`.
* : `energyGaugeTerm_eq_zero_of_timeIndep`, `eq_and_null_of_spaceIndep`,
  `forall_eulerLagrange1D_energyGaugeTerm_eq_zero_iff`, `erratum_eq5_counterexample`.
* –: `modifiedLagrangian`, `eulerLagrange1D_modifiedLagrangian`,
  `eulerLagrange1D_modifiedLagrangian_eq_zero_iff`, `constForceGauge`.
* , : `stdHarmonicLagrangian`,
  `eulerLagrange1D_stdHarmonicLagrangian`, `eulerLagrange1D_modified_stdHarmonic_iff`,
  `isForcedHarmonicSol_of_modified_stdHarmonic`, `eulerLagrange1D_modified_stdHarmonic_add`.

## Formalization Notes

* Around  (Section 2.2 of `arXiv:2210.08144v1`), the paper claims that
  `E_n(x, t) = -∂_t Φ(x, t)` is a null Lagrangian if and only if `Φ` is independent of `x`
  (`Φ = Φ(t)` and `∂_t Φ = dΦ/dt`). Space-independence is sufficient
  (`eq_and_null_of_spaceIndep`), but necessity fails for additively separable
  `Φ(x, t) = A(x) + B(t)`: on any open convex rectangle `I ×ˢ J`, `E_n` is null for `C²` `Φ` iff
  `∂_x ∂_t Φ = 0`, iff `Φ(x, t) = A(x) + B(t)`
  (`forall_eulerLagrange1D_energyGaugeTerm_eq_zero_iff`), witnessed by
  `addSepCounterexPhi (x, t) = x ^ 2 + t ^ 2` (`erratum_eq5_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2210_08144

open PaperLib Set TauCeti
open scoped ContDiff Topology

/-! ### 1. Partial Time Derivatives, Total Lagrangians, and Gauge Invariance -/

section GaugeInvariance

/-- Explicit partial time derivative `∂_t L(v, x, t)` of `L : ℝ × ℝ × ℝ → ℝ` at `(v, x, t)`.
Takes the totalized fallback value `0` when the time slice is not differentiable at `t`. -/
noncomputable def lagrangianTimeDeriv (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) : ℝ :=
  deriv (fun s ↦ L (v, x, s)) t

/-- Definitional unfolding of `lagrangianTimeDeriv`. -/
theorem lagrangianTimeDeriv_def (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) :
    lagrangianTimeDeriv L v x t = deriv (fun s ↦ L (v, x, s)) t := rfl
/-- Partial time derivative of a constant Lagrangian vanishes. -/
@[simp] theorem lagrangianTimeDeriv_const (c v x t : ℝ) :
    lagrangianTimeDeriv (fun _ ↦ c) v x t = 0 := by simp [lagrangianTimeDeriv_def]
/-- Partial time derivative of the zero Lagrangian vanishes. -/
@[simp, grind =] theorem lagrangianTimeDeriv_zero (v x t : ℝ) :
    lagrangianTimeDeriv 0 v x t = 0 := by simp [lagrangianTimeDeriv_def]
/-- Partial time derivative of an autonomous Lagrangian vanishes. -/
@[simp] theorem lagrangianTimeDeriv_autonomous (L₀ : ℝ × ℝ → ℝ) (v x t : ℝ) :
    lagrangianTimeDeriv (fun (w, q, _) ↦ L₀ (w, q)) v x t = 0 := by
  simp [lagrangianTimeDeriv_def]
/-- Linearity of `lagrangianTimeDeriv` under negation. -/
@[simp] theorem lagrangianTimeDeriv_neg (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) :
    lagrangianTimeDeriv (fun p ↦ -L p) v x t = -lagrangianTimeDeriv L v x t :=
  deriv.neg (f := fun s ↦ L (v, x, s)) (x := t)
/-- Linearity of `lagrangianTimeDeriv` under scalar multiplication. -/
@[simp] theorem lagrangianTimeDeriv_const_smul (c : ℝ) (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) :
    lagrangianTimeDeriv (fun p ↦ c * L p) v x t = c * lagrangianTimeDeriv L v x t :=
  deriv_const_mul_field c

/-- Sum `L_s + L_n` of a standard Lagrangian and an auxiliary or null Lagrangian. -/
def totalLagrangian (Ls Ln : ℝ × ℝ × ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ := fun p ↦ Ls p + Ln p

/-- Definitional unfolding of `totalLagrangian`. -/
theorem totalLagrangian_def (Ls Ln : ℝ × ℝ × ℝ → ℝ) :
    totalLagrangian Ls Ln = fun p ↦ Ls p + Ln p := rfl
/-- Pointwise evaluation of `totalLagrangian`. -/
@[simp, grind =] theorem totalLagrangian_apply (Ls Ln : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    totalLagrangian Ls Ln p = Ls p + Ln p := rfl

/-- Gauge-induced null Lagrangian `L_n(v, x, t) = ∂_x Φ(x, t) * v + ∂_t Φ(x, t)` associated with
a planar gauge function `Φ : ℝ × ℝ → ℝ`. -/
noncomputable def nullLagrangianOfGauge (Φ : ℝ × ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun (v, x, t) ↦ totalTimeDeriv Φ v x t

/-- Definitional unfolding of `nullLagrangianOfGauge`. -/
theorem nullLagrangianOfGauge_def (Φ : ℝ × ℝ → ℝ) :
    nullLagrangianOfGauge Φ = fun (v, x, t) ↦ totalTimeDeriv Φ v x t := rfl
/-- Pointwise evaluation of `nullLagrangianOfGauge`. -/
@[simp, grind =] theorem nullLagrangianOfGauge_apply (Φ : ℝ × ℝ → ℝ) (v x t : ℝ) :
    nullLagrangianOfGauge Φ (v, x, t) = totalTimeDeriv Φ v x t := rfl
/-- Velocity partial derivative of `nullLagrangianOfGauge Φ` equals `∂_x Φ`. -/
@[simp] theorem lagrangianVelDeriv_nullLagrangianOfGauge (Φ : ℝ × ℝ → ℝ) (v x t : ℝ) :
    lagrangianVelDeriv (nullLagrangianOfGauge Φ) v x t = partialFst Φ (x, t) :=
  lagrangianVelDeriv_totalTimeDeriv Φ v x t
/-- Canonical momentum of `nullLagrangianOfGauge Φ` along `x` equals `∂_x Φ(x(t), t)`. -/
@[simp] theorem lagrangianMomentum_nullLagrangianOfGauge (Φ : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    lagrangianMomentum (nullLagrangianOfGauge Φ) x t = partialFst Φ (x t, t) :=
  lagrangianMomentum_totalTimeDeriv Φ x t

/-- For a `C²` gauge function `Φ` on an open planar domain `Ω`, `nullLagrangianOfGauge Φ`
identically annihilates `eulerLagrange1D` along every `C²` curve in `Ω`. -/
theorem eulerLagrange1D_nullLagrangianOfGauge_eq_zero {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ Ω) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hp : (x t, t) ∈ Ω) :
    eulerLagrange1D (nullLagrangianOfGauge Φ) x t = 0 :=
  eulerLagrange1D_totalTimeDeriv_eq_zero hΩ hΦ hx hp

/-- Every `C³` gauge function `Φ` on an open domain `Ω` makes every `C^n` (`2 ≤ n ≤ ∞`) curve
inside `Ω` action-stationary for `nullLagrangianOfGauge Φ`. -/
theorem isActionStationary_nullLagrangianOfGauge {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ Ω)
    {q : ℝ → ℝ} {a b : ℝ} (hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ n q t ∧ (q t, t) ∈ Ω) :
    IsActionStationary n (fun t (qv : ℝ × ℝ) ↦ nullLagrangianOfGauge Φ (qv.2, qv.1, t)) q a b :=
  isActionStationary_totalTimeDeriv hn hn' hΩ hΦ hq

private lemma differentiableAt_vel_slice {L : ℝ × ℝ × ℝ → ℝ} {v q s : ℝ}
    (hL : ContDiffAt ℝ 1 L (v, q, s)) : DifferentiableAt ℝ (fun w ↦ L (w, q, s)) v :=
  (hL.differentiableAt one_ne_zero).comp v (differentiableAt_id.prodMk (differentiableAt_const _))
private lemma differentiableAt_pos_slice {L : ℝ × ℝ × ℝ → ℝ} {v q s : ℝ}
    (hL : ContDiffAt ℝ 1 L (v, q, s)) : DifferentiableAt ℝ (fun y ↦ L (v, y, s)) q :=
  (hL.differentiableAt one_ne_zero).comp q
    ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
private lemma differentiableAt_nullGauge_vel (Φ : ℝ × ℝ → ℝ) (v q s : ℝ) :
    DifferentiableAt ℝ (fun w ↦ nullLagrangianOfGauge Φ (w, q, s)) v := by
  simp only [nullLagrangianOfGauge_apply, totalTimeDeriv_def]
  exact (differentiableAt_id.const_mul (partialFst Φ (q, s))).add_const (partialSnd Φ (q, s))
private lemma differentiableAt_nullGauge_pos {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ Ω) {v q s : ℝ} (hp : (q, s) ∈ Ω) :
    DifferentiableAt ℝ (fun y ↦ nullLagrangianOfGauge Φ (v, y, s)) q := by
  simp only [nullLagrangianOfGauge_apply, totalTimeDeriv_def]
  exact (((hΦ.partialFst hΩ).differentiableAt_fst hΩ le_rfl hp).mul_const v).add
    ((hΦ.partialSnd hΩ).differentiableAt_fst hΩ le_rfl hp)
private lemma contDiffAt_lagrangianMomentum {L : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 2 L (deriv x t, x t, t)) (hx : ContDiffAt ℝ 2 x t) :
    ContDiffAt ℝ 1 (lagrangianMomentum L x) t := by
  have hL1 : ContDiffAt ℝ 2 (Function.uncurry (fun s w ↦ L (w, x s, s))) (t, deriv x t) :=
    hL.comp (t, deriv x t)
      (contDiffAt_snd.prodMk ((hx.comp (t, deriv x t) contDiffAt_fst).prodMk contDiffAt_fst))
  have hm : lagrangianMomentum L x =
      fun s ↦ fderiv ℝ (fun w ↦ L (w, x s, s)) (deriv x s) (1 : ℝ) :=
    funext fun s ↦ by simp [lagrangianMomentum_def, lagrangianVelDeriv_def]
  exact hm ▸
    (ContDiffAt.fderiv hL1 (hx.derivWithin (m := 1) le_rfl) le_rfl).clm_apply contDiffAt_const

/-- Adding a `C²` gauge-induced null Lagrangian `nullLagrangianOfGauge Φ` to a `C²` Lagrangian
`Ls` leaves the 1D Euler–Lagrange expression invariant along any `C²` trajectory in `Ω`. -/
theorem eulerLagrange1D_totalLagrangian_gauge {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Ls : ℝ × ℝ × ℝ → ℝ} {Φ : ℝ × ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hLs : ContDiffAt ℝ 2 Ls (deriv x t, x t, t)) (hΦ : ContDiffOn ℝ 2 Φ Ω)
    (hx : ContDiffAt ℝ 2 x t) (hp : (x t, t) ∈ Ω) :
    eulerLagrange1D (totalLagrangian Ls (nullLagrangianOfGauge Φ)) x t =
      eulerLagrange1D Ls x t := by
  have hjet := ((hx.derivWithin (m := 1) le_rfl).prodMk
    ((hx.of_le one_le_two).prodMk contDiffAt_id)).continuousAt
  have hm : lagrangianMomentum (totalLagrangian Ls (nullLagrangianOfGauge Φ)) x =ᶠ[𝓝 t]
      fun s ↦ lagrangianMomentum Ls x s + lagrangianMomentum (nullLagrangianOfGauge Φ) x s := by
    filter_upwards [hjet.preimage_mem_nhds ((hLs.of_le one_le_two).eventually (by simp))] with s hs
    simp only [lagrangianMomentum_def, lagrangianVelDeriv_def, totalLagrangian_apply]
    exact deriv_fun_add (differentiableAt_vel_slice hs)
      (differentiableAt_nullGauge_vel Φ (deriv x s) (x s) s)
  have hmΦ : ContDiffAt ℝ 1 (lagrangianMomentum (nullLagrangianOfGauge Φ) x) t := by
    rw [funext (lagrangianMomentum_nullLagrangianOfGauge Φ x)]
    exact ((hΦ.partialFst (n := 1) hΩ).contDiffAt (hΩ.mem_nhds hp)).comp (f := fun s ↦ (x s, s)) t
      ((hx.of_le one_le_two).prodMk contDiffAt_id)
  have hpos : lagrangianPosDeriv (totalLagrangian Ls (nullLagrangianOfGauge Φ))
      (deriv x t) (x t) t =
      lagrangianPosDeriv Ls (deriv x t) (x t) t +
        lagrangianPosDeriv (nullLagrangianOfGauge Φ) (deriv x t) (x t) t := by
    simp only [lagrangianPosDeriv_def, totalLagrangian_apply]
    exact deriv_fun_add (differentiableAt_pos_slice (hLs.of_le one_le_two))
      (differentiableAt_nullGauge_pos hΩ hΦ hp)
  have hsum : eulerLagrange1D (totalLagrangian Ls (nullLagrangianOfGauge Φ)) x t =
      eulerLagrange1D Ls x t + eulerLagrange1D (nullLagrangianOfGauge Φ) x t := by
    rw [eulerLagrange1D_def, hm.deriv_eq,
      deriv_fun_add ((contDiffAt_lagrangianMomentum hLs hx).differentiableAt one_ne_zero)
        (hmΦ.differentiableAt one_ne_zero), hpos, eulerLagrange1D_def, eulerLagrange1D_def]; ring
  rw [hsum, eulerLagrange1D_nullLagrangianOfGauge_eq_zero hΩ hΦ hx hp, add_zero]

end GaugeInvariance

/-! ### 2. Energy Function, Legendre Bridge, and Necessary Energy-Rate Condition -/

section EnergyFunction

/-- Energy function `E_L(v, x, t) = v * ∂_v L(v, x, t) - L(v, x, t)` of `L : ℝ × ℝ × ℝ → ℝ`. -/
noncomputable def energyFunction (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) : ℝ :=
  v * lagrangianVelDeriv L v x t - L (v, x, t)

/-- Definitional unfolding of `energyFunction`. -/
theorem energyFunction_def (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) :
    energyFunction L v x t = v * lagrangianVelDeriv L v x t - L (v, x, t) := rfl
/-- Pointwise evaluation of `energyFunction`. -/
@[simp, grind =] theorem energyFunction_apply (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) :
    energyFunction L v x t = v * lagrangianVelDeriv L v x t - L (v, x, t) := rfl
/-- Energy function of a constant Lagrangian `c` is `-c`. -/
theorem energyFunction_const (c v x t : ℝ) :
    energyFunction (fun _ ↦ c) v x t = -c := by simp
/-- Energy function of the zero Lagrangian is `0`. -/
theorem energyFunction_zero (v x t : ℝ) :
    energyFunction 0 v x t = 0 := by simp
/-- Linearity of `energyFunction` under negation. -/
theorem energyFunction_neg (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) :
    energyFunction (fun p ↦ -L p) v x t = -energyFunction L v x t := by
  simp only [energyFunction_def, lagrangianVelDeriv_neg]; ring
/-- Linearity of `energyFunction` under scalar multiplication. -/
theorem energyFunction_const_smul (c : ℝ) (L : ℝ × ℝ × ℝ → ℝ) (v x t : ℝ) :
    energyFunction (fun p ↦ c * L p) v x t = c * energyFunction L v x t := by
  simp only [energyFunction_def, lagrangianVelDeriv_const_smul]; ring
/-- Energy function of a velocity-independent term `U(x, t)` is `-U(x, t)`. -/
theorem energyFunction_posOnly (U : ℝ × ℝ → ℝ) (v x t : ℝ) :
    energyFunction (fun (_, q, s) ↦ U (q, s)) v x t = -U (x, t) := by simp

/-- Additivity of `energyFunction` at points `(v, x, t)` where both Lagrangians are
differentiable in velocity. -/
theorem energyFunction_add {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {v x t : ℝ}
    (h₁ : DifferentiableAt ℝ (fun w ↦ L₁ (w, x, t)) v)
    (h₂ : DifferentiableAt ℝ (fun w ↦ L₂ (w, x, t)) v) :
    energyFunction (fun p ↦ L₁ p + L₂ p) v x t =
      energyFunction L₁ v x t + energyFunction L₂ v x t := by
  rw [energyFunction_def, lagrangianVelDeriv_def, deriv_fun_add h₁ h₂, energyFunction_def,
    energyFunction_def, lagrangianVelDeriv_def, lagrangianVelDeriv_def]; ring

/-- Bridge between `energyFunction` and `TauCeti.legendreHamiltonian` along
`TauCeti.linearLegendreMap` for an autonomous Lagrangian `L₀ : ℝ × ℝ → ℝ` (in `(q, v)` order). -/
theorem energyFunction_eq_legendreHamiltonian (L₀ : ℝ × ℝ → ℝ)
    (w : ℝ × StrongDual ℝ ℝ → ℝ) {x v t : ℝ} (hw : w (linearLegendreMap L₀ (x, v)) = v) :
    energyFunction (fun (u, q, _) ↦ L₀ (q, u)) v x t =
      legendreHamiltonian L₀ w (linearLegendreMap L₀ (x, v)) := by
  rw [legendreHamiltonian_linearLegendreMap hw, energyFunction_def, lagrangianVelDeriv_def]
  have hf : fderiv ℝ (fun u ↦ L₀ (x, u)) v v = v * deriv (fun u ↦ L₀ (x, u)) v := by
    calc fderiv ℝ (fun u ↦ L₀ (x, u)) v v
        = fderiv ℝ (fun u ↦ L₀ (x, u)) v (v • (1 : ℝ)) := by simp
      _ = v * fderiv ℝ (fun u ↦ L₀ (x, u)) v (1 : ℝ) := by rw [map_smul, smul_eq_mul]
      _ = v * deriv (fun u ↦ L₀ (x, u)) v := by rw [fderiv_apply_one_eq_deriv]
  rw [hf]

/-- Energy function of a gauge-induced null Lagrangian `E_n(x, t) = -∂_t Φ(x, t)`. -/
theorem energyFunction_nullLagrangianOfGauge (Φ : ℝ × ℝ → ℝ) (v x t : ℝ) :
    energyFunction (nullLagrangianOfGauge Φ) v x t = -partialSnd Φ (x, t) := by
  rw [energyFunction_def, lagrangianVelDeriv_nullLagrangianOfGauge, nullLagrangianOfGauge_apply,
    totalTimeDeriv_def]; ring

/-- Splitting of the total energy function `E_tot = E_s - ∂_t Φ` under addition of a gauge-induced
null Lagrangian. -/
theorem energyFunction_totalLagrangian_gauge (Ls : ℝ × ℝ × ℝ → ℝ) (Φ : ℝ × ℝ → ℝ)
    {v x t : ℝ} (hLs : DifferentiableAt ℝ (fun w ↦ Ls (w, x, t)) v) :
    energyFunction (totalLagrangian Ls (nullLagrangianOfGauge Φ)) v x t =
      energyFunction Ls v x t - partialSnd Φ (x, t) := by
  rw [totalLagrangian_def, energyFunction_add hLs (differentiableAt_nullGauge_vel Φ v x t),
    energyFunction_nullLagrangianOfGauge, sub_eq_add_neg]

private lemma lagrangianVelDeriv_eq_fderiv {L : ℝ × ℝ × ℝ → ℝ} {v q s : ℝ}
    (hL : DifferentiableAt ℝ L (v, q, s)) :
    lagrangianVelDeriv L v q s = fderiv ℝ L (v, q, s) (1, 0, 0) := by
  rw [lagrangianVelDeriv_def]
  exact (hL.hasFDerivAt.comp_hasDerivAt v
    ((hasDerivAt_id v).prodMk (hasDerivAt_const v (q, s)))).deriv
private lemma lagrangianPosDeriv_eq_fderiv {L : ℝ × ℝ × ℝ → ℝ} {v q s : ℝ}
    (hL : DifferentiableAt ℝ L (v, q, s)) :
    lagrangianPosDeriv L v q s = fderiv ℝ L (v, q, s) (0, 1, 0) := by
  rw [lagrangianPosDeriv_def]
  exact (hL.hasFDerivAt.comp_hasDerivAt q
    ((hasDerivAt_const q v).prodMk ((hasDerivAt_id q).prodMk (hasDerivAt_const q s)))).deriv
private lemma lagrangianTimeDeriv_eq_fderiv {L : ℝ × ℝ × ℝ → ℝ} {v q s : ℝ}
    (hL : DifferentiableAt ℝ L (v, q, s)) :
    lagrangianTimeDeriv L v q s = fderiv ℝ L (v, q, s) (0, 0, 1) := by
  rw [lagrangianTimeDeriv_def]
  exact (hL.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s v).prodMk ((hasDerivAt_const s q).prodMk (hasDerivAt_id s)))).deriv

/-- Necessary energy-rate identity `dE/dt = x' * EL(L) - ∂_t L` along a `C²` curve `x` for a `C²`
Lagrangian `L` at `(x'(t), x(t), t)`. -/
theorem hasDerivAt_energyFunction {L : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 2 L (deriv x t, x t, t)) (hx : ContDiffAt ℝ 2 x t) :
    HasDerivAt (fun s ↦ energyFunction L (deriv x s) (x s) s)
      (deriv x t * eulerLagrange1D L x t - lagrangianTimeDeriv L (deriv x t) (x t) t) t := by
  have hx1 : HasDerivAt x (deriv x t) t := (hx.differentiableAt two_ne_zero).hasDerivAt
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hx.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hm : HasDerivAt (lagrangianMomentum L x) (deriv (lagrangianMomentum L x) t) t :=
    ((contDiffAt_lagrangianMomentum hL hx).differentiableAt one_ne_zero).hasDerivAt
  have hdL : DifferentiableAt ℝ L (deriv x t, x t, t) := hL.differentiableAt two_ne_zero
  have hcomp : HasDerivAt (fun s ↦ L (deriv x s, x s, s))
      (fderiv ℝ L (deriv x t, x t, t) (deriv (deriv x) t, deriv x t, 1)) t :=
    hdL.hasFDerivAt.comp_hasDerivAt t (hx2.prodMk (hx1.prodMk (hasDerivAt_id t)))
  have hsplit : fderiv ℝ L (deriv x t, x t, t) (deriv (deriv x) t, deriv x t, 1) =
      deriv (deriv x) t * lagrangianVelDeriv L (deriv x t) (x t) t +
        deriv x t * lagrangianPosDeriv L (deriv x t) (x t) t +
        lagrangianTimeDeriv L (deriv x t) (x t) t := by
    have hvec : (deriv (deriv x) t, deriv x t, (1 : ℝ)) =
        deriv (deriv x) t • (1, 0, 0) + deriv x t • (0, 1, 0) + (0, 0, 1) := by ext <;> simp
    rw [hvec, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      lagrangianVelDeriv_eq_fderiv hdL, lagrangianPosDeriv_eq_fderiv hdL,
      lagrangianTimeDeriv_eq_fderiv hdL]
  have heq : (fun s ↦ energyFunction L (deriv x s) (x s) s) =
      fun s ↦ deriv x s * lagrangianMomentum L x s - L (deriv x s, x s, s) :=
    funext fun s ↦ by rw [energyFunction_def, lagrangianMomentum_def]
  rw [heq]
  refine ((hx2.fun_mul hm).fun_sub hcomp).congr_deriv ?_
  rw [hsplit, lagrangianMomentum_def, eulerLagrange1D_def]; ring

/-- Along a `C²` Euler–Lagrange solution, the energy function satisfies `dE/dt = -∂_t L`. -/
theorem hasDerivAt_energyFunction_of_eulerLagrange1D_eq_zero {L : ℝ × ℝ × ℝ → ℝ}
    {x : ℝ → ℝ} {t : ℝ} (hL : ContDiffAt ℝ 2 L (deriv x t, x t, t))
    (hx : ContDiffAt ℝ 2 x t) (hEL : eulerLagrange1D L x t = 0) :
    HasDerivAt (fun s ↦ energyFunction L (deriv x s) (x s) s)
      (-lagrangianTimeDeriv L (deriv x t) (x t) t) t := by
  simpa [hEL] using hasDerivAt_energyFunction hL hx

/-- Along a `C²` solution of the Euler–Lagrange equation for an autonomous `C²` Lagrangian `L₀`,
the total energy of `L₀ + L_n` (for a `C²` gauge `Φ` on an open planar domain `Ω`) satisfies
`dE_tot/dt = -∂_t L_tot`. -/
theorem hasDerivAt_energyFunction_totalLagrangian_gauge {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {L₀ : ℝ × ℝ → ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ Ω)
    {x : ℝ → ℝ} {t : ℝ} (hL₀ : ContDiffAt ℝ 2 L₀ (deriv x t, x t))
    (hx : ContDiffAt ℝ 2 x t) (hp : (x t, t) ∈ Ω)
    (hEL : eulerLagrange1D (fun (v, q, _) ↦ L₀ (v, q)) x t = 0) :
    HasDerivAt
      (fun s ↦ energyFunction
        (totalLagrangian (fun (v, q, _) ↦ L₀ (v, q)) (nullLagrangianOfGauge Φ))
        (deriv x s) (x s) s)
      (-lagrangianTimeDeriv
        (totalLagrangian (fun (v, q, _) ↦ L₀ (v, q)) (nullLagrangianOfGauge Φ))
        (deriv x t) (x t) t) t := by
  let Ls : ℝ × ℝ × ℝ → ℝ := fun (v, q, _) ↦ L₀ (v, q)
  have hLs : ContDiffAt ℝ 2 Ls (deriv x t, x t, t) :=
    hL₀.comp (deriv x t, x t, t) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have hEs : HasDerivAt (fun s ↦ energyFunction Ls (deriv x s) (x s) s) 0 t := by
    simpa [Ls] using hasDerivAt_energyFunction_of_eulerLagrange1D_eq_zero hLs hx hEL
  have hSnd : HasDerivAt (fun s ↦ partialSnd Φ (x s, s))
      (deriv x t * partialFst (partialSnd Φ) (x t, t) + partialSnd (partialSnd Φ) (x t, t)) t := by
    simpa [smul_eq_mul] using hasDerivAt_comp_curve hΩ (hΦ.partialSnd hΩ) hp
      (hx.differentiableAt two_ne_zero).hasDerivAt (hasDerivAt_id t)
  have hjet := (hx.derivWithin (m := 1) le_rfl).continuousAt.prodMk hx.continuousAt
  have hev : (fun s ↦ energyFunction (totalLagrangian Ls (nullLagrangianOfGauge Φ))
      (deriv x s) (x s) s) =ᶠ[𝓝 t]
      fun s ↦ energyFunction Ls (deriv x s) (x s) s - partialSnd Φ (x s, s) := by
    filter_upwards [hjet.preimage_mem_nhds ((hL₀.of_le one_le_two).eventually (by simp))] with s hs
    have hs' : ContDiffAt ℝ 1 L₀ (deriv x s, x s) := hs
    exact energyFunction_totalLagrangian_gauge Ls Φ
      ((hs'.differentiableAt one_ne_zero).comp (deriv x s)
        (differentiableAt_id.prodMk (differentiableAt_const _)))
  have htime : lagrangianTimeDeriv (totalLagrangian Ls (nullLagrangianOfGauge Φ))
      (deriv x t) (x t) t =
      partialSnd (partialFst Φ) (x t, t) * deriv x t + partialSnd (partialSnd Φ) (x t, t) := by
    rw [lagrangianTimeDeriv_def]
    have h1 : HasDerivAt (fun s ↦ partialFst Φ (x t, s) * deriv x t + partialSnd Φ (x t, s))
        (partialSnd (partialFst Φ) (x t, t) * deriv x t + partialSnd (partialSnd Φ) (x t, t)) t :=
      (((hΦ.partialFst hΩ).differentiableAt_snd hΩ le_rfl hp).hasDerivAt.mul_const
        (deriv x t)).fun_add ((hΦ.partialSnd hΩ).differentiableAt_snd hΩ le_rfl hp).hasDerivAt
    simpa [Ls, totalLagrangian_apply, nullLagrangianOfGauge_apply, totalTimeDeriv_def,
      partialSnd_def] using ((hasDerivAt_const t (L₀ (deriv x t, x t))).fun_add h1).deriv
  refine ((hEs.fun_sub hSnd).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [htime, partialFst_partialSnd_eq_partialSnd_partialFst hΩ hΦ hp]; ring

end EnergyFunction

/-! ### 3. Energy Gauge Term, Rectangular Characterization, and Counterexample -/

section EnergyGaugeCharacterization

/-- Energy gauge term `E_n(x, t) = -∂_t Φ(x, t)` viewed as a velocity-independent Lagrangian on
`ℝ × ℝ × ℝ`. -/
noncomputable def energyGaugeTerm (Φ : ℝ × ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun (_, x, t) ↦ -partialSnd Φ (x, t)

/-- Definitional unfolding of `energyGaugeTerm`. -/
theorem energyGaugeTerm_def (Φ : ℝ × ℝ → ℝ) :
    energyGaugeTerm Φ = fun (_, x, t) ↦ -partialSnd Φ (x, t) := rfl
/-- Pointwise evaluation of `energyGaugeTerm`. -/
@[simp, grind =] theorem energyGaugeTerm_apply (Φ : ℝ × ℝ → ℝ) (v x t : ℝ) :
    energyGaugeTerm Φ (v, x, t) = -partialSnd Φ (x, t) := rfl
/-- Velocity partial derivative of `energyGaugeTerm Φ` vanishes identically. -/
@[simp] theorem lagrangianVelDeriv_energyGaugeTerm (Φ : ℝ × ℝ → ℝ) (v x t : ℝ) :
    lagrangianVelDeriv (energyGaugeTerm Φ) v x t = 0 := by simp [lagrangianVelDeriv_def]
/-- Canonical momentum of `energyGaugeTerm Φ` vanishes identically. -/
@[simp] theorem lagrangianMomentum_energyGaugeTerm (Φ : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    lagrangianMomentum (energyGaugeTerm Φ) x t = 0 := by simp [lagrangianMomentum_def]

/-- Exact Euler–Lagrange evaluation of `energyGaugeTerm Φ`: `EL(-∂_t Φ) = ∂_x ∂_t Φ`. -/
@[simp] theorem eulerLagrange1D_energyGaugeTerm (Φ : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D (energyGaugeTerm Φ) x t = partialFst (partialSnd Φ) (x t, t) := by
  have hm : lagrangianMomentum (energyGaugeTerm Φ) x = fun _ ↦ 0 :=
    funext (lagrangianMomentum_energyGaugeTerm Φ x)
  have hpos : lagrangianPosDeriv (energyGaugeTerm Φ) (deriv x t) (x t) t =
      -partialFst (partialSnd Φ) (x t, t) := by
    rw [lagrangianPosDeriv_def]; simp [partialFst_def]
  rw [eulerLagrange1D_def, hm, deriv_const, hpos]; ring

/-- A time-independent gauge function `Φ(x, t) = ψ(x)` produces a vanishing energy gauge term. -/
theorem energyGaugeTerm_eq_zero_of_timeIndep {Φ : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ}
    (hΦ : ∀ x t, Φ (x, t) = ψ x) : energyGaugeTerm Φ = 0 := by
  ext ⟨v, x, t⟩
  have hslice : (fun y ↦ Φ (x, y)) = fun _ ↦ ψ x := funext (hΦ x)
  rw [energyGaugeTerm_apply, partialSnd_def, hslice, deriv_const, neg_zero]; rfl

/-- Sufficiency of space-independence: if `Φ(x, t) = χ(t)`, then `∂_t Φ = D_t Φ` everywhere and
`energyGaugeTerm Φ` has vanishing Euler–Lagrange expression along every curve. -/
theorem eq_and_null_of_spaceIndep {Φ : ℝ × ℝ → ℝ} {χ : ℝ → ℝ}
    (hΦ : ∀ q s, Φ (q, s) = χ s) (v q t : ℝ) (γ : ℝ → ℝ) :
    partialSnd Φ (q, t) = totalTimeDeriv Φ v q t ∧
      eulerLagrange1D (energyGaugeTerm Φ) γ t = 0 := by
  have hfst : ∀ a b, partialFst Φ (a, b) = 0 := fun a b ↦ by
    have hs : (fun z ↦ Φ (z, b)) = fun _ ↦ χ b := funext fun z ↦ hΦ z b
    rw [partialFst_def, hs, deriv_const]
  refine ⟨by rw [totalTimeDeriv_def, hfst q t, zero_mul, zero_add], ?_⟩
  have hps : partialSnd Φ = fun p ↦ deriv χ p.2 := funext fun ⟨a, b⟩ ↦ by
    have hs : (fun s ↦ Φ (a, s)) = χ := funext fun s ↦ hΦ a s
    rw [partialSnd_def, hs]
  rw [eulerLagrange1D_energyGaugeTerm, hps, partialFst_comp_snd]

/-- Equivalence between `energyGaugeTerm Φ` annihilating `eulerLagrange1D` on all `C²` curves in
an open rectangle `I ×ˢ J` and vanishing of the mixed partial `∂_x ∂_t Φ` on `I ×ˢ J`. -/
theorem forall_eulerLagrange1D_energyGaugeTerm_eq_zero_iff_partial {I J : Set ℝ}
    (Φ : ℝ × ℝ → ℝ) :
    (∀ x : ℝ → ℝ, ∀ t : ℝ, ContDiffAt ℝ 2 x t → (x t, t) ∈ I ×ˢ J →
      eulerLagrange1D (energyGaugeTerm Φ) x t = 0) ↔
      ∀ p ∈ I ×ˢ J, partialFst (partialSnd Φ) p = 0 := by
  refine ⟨fun h ⟨q₀, t₀⟩ hp ↦ ?_, fun h x t _ hp ↦ ?_⟩
  · simpa [eulerLagrange1D_energyGaugeTerm] using h (fun _ ↦ q₀) t₀ contDiffAt_const hp
  · rw [eulerLagrange1D_energyGaugeTerm]; exact h (x t, t) hp

/-- Sharp characterization on an open convex rectangle `I ×ˢ J`: for a `C²` gauge `Φ`,
`energyGaugeTerm Φ` is a null Lagrangian on `I ×ˢ J` if and only if `∂_x ∂_t Φ = 0` on `I ×ˢ J`,
which holds if and only if `Φ` separates additively as `Φ(x, t) = A(x) + B(t)` with `A, B` `C²`. -/
theorem forall_eulerLagrange1D_energyGaugeTerm_eq_zero_iff {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ (I ×ˢ J)) :
    ((∀ x : ℝ → ℝ, ∀ t : ℝ, ContDiffAt ℝ 2 x t → (x t, t) ∈ I ×ˢ J →
        eulerLagrange1D (energyGaugeTerm Φ) x t = 0) ↔
      ∀ p ∈ I ×ˢ J, partialFst (partialSnd Φ) p = 0) ∧
    ((∀ x : ℝ → ℝ, ∀ t : ℝ, ContDiffAt ℝ 2 x t → (x t, t) ∈ I ×ˢ J →
        eulerLagrange1D (energyGaugeTerm Φ) x t = 0) ↔
      ∃ A B : ℝ → ℝ, ContDiffOn ℝ 2 A I ∧ ContDiffOn ℝ 2 B J ∧
        ∀ x ∈ I, ∀ t ∈ J, Φ (x, t) = A x + B t) := by
  have h1 := forall_eulerLagrange1D_energyGaugeTerm_eq_zero_iff_partial (I := I) (J := J) Φ
  refine ⟨h1, h1.trans ⟨fun hzero ↦ ?_, ?_⟩⟩
  · by_cases hne : (I ×ˢ J).Nonempty
    · obtain ⟨⟨x₀, t₀⟩, hx₀, ht₀⟩ := hne
      let G : ℝ × ℝ → ℝ := fun p ↦ Φ p - Φ (x₀, p.2)
      have hG : ContDiffOn ℝ 1 G (I ×ˢ J) := (hΦ.of_le one_le_two).sub
        ((hΦ.of_le one_le_two).comp (contDiffOn_const.prodMk contDiffOn_snd) fun _ hp ↦ ⟨hx₀, hp.2⟩)
      have hGSnd : ∀ p ∈ I ×ˢ J, partialSnd G p = 0 := fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ by
        have hsub := partialSnd_sub (F := Φ) (G := fun p ↦ Φ (x₀, p.2))
          (hΦ.differentiableAt_snd (hI.prod hJ) one_le_two (p := (x, t)) ⟨hx, ht⟩)
          (hΦ.differentiableAt_snd (hI.prod hJ) one_le_two (p := (x₀, t)) ⟨hx₀, ht⟩)
        have hSnd_eq := eq_of_partialFst_eq_zero hI hIc hJ (hΦ.partialSnd (hI.prod hJ))
          hzero hx hx₀ ht
        have hright : partialSnd (fun p : ℝ × ℝ ↦ Φ (x₀, p.2)) (x, t) = partialSnd Φ (x₀, t) := by
          rw [partialSnd_def, partialSnd_def]
        rw [show G = fun p ↦ Φ p - Φ (x₀, p.2) from rfl, hsub, hright, hSnd_eq, sub_self]
      refine ⟨fun x ↦ Φ (x, t₀), fun t ↦ Φ (x₀, t) - Φ (x₀, t₀),
        hΦ.comp (contDiffOn_id.prodMk contDiffOn_const) fun x hx ↦ ⟨hx, ht₀⟩,
        (hΦ.comp (contDiffOn_const.prodMk contDiffOn_id) fun t ht ↦ ⟨hx₀, ht⟩).sub
          contDiffOn_const, fun x hx t ht ↦ ?_⟩
      have hconst := eq_of_partialSnd_eq_zero hI hJ hJc hG hGSnd hx ht ht₀
      dsimp only [G] at hconst; linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨fun _ ↦ 0, fun _ ↦ 0, contDiffOn_const, contDiffOn_const, fun x hx t ht ↦
        (hne ▸ (Set.mk_mem_prod hx ht : (x, t) ∈ I ×ˢ J)).elim⟩
  · rintro ⟨A, B, _, _, hsep⟩ ⟨x, t⟩ hp
    have hSnd_eq : EqOn (partialSnd Φ) (fun p ↦ deriv B p.2) (I ×ˢ J) := fun ⟨q, s⟩ hqs ↦ by
      rw [partialSnd_congrOn (hI.prod hJ) hqs (F := Φ) (G := fun p ↦ A p.1 + B p.2)
        fun ⟨q', s'⟩ ⟨hq', hs'⟩ ↦ hsep q' hq' s' hs', partialSnd_def]
      exact deriv_const_add (A q)
    rw [partialFst_congrOn (hI.prod hJ) hp hSnd_eq, partialFst_comp_snd]

/-- Additively separable counterexample gauge function `Φ(x, t) = x ^ 2 + t ^ 2`. -/
def addSepCounterexPhi (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- Definitional unfolding of `addSepCounterexPhi`. -/
theorem addSepCounterexPhi_def (p : ℝ × ℝ) : addSepCounterexPhi p = p.1 ^ 2 + p.2 ^ 2 := rfl
/-- Pointwise evaluation of `addSepCounterexPhi`. -/
@[simp, grind =] theorem addSepCounterexPhi_apply (x t : ℝ) :
    addSepCounterexPhi (x, t) = x ^ 2 + t ^ 2 := rfl

/-- Counterexample refuting the necessity of `Φ = Φ(t)` for `E_n = -∂_t Φ` to be a null
Lagrangian: `Φ(x, t) = x ^ 2 + t ^ 2` is smooth, depends genuinely on both `x` and `t`, fails
`∂_t Φ = D_t Φ` along `x(t) = t` at `t = 1`, yet `energyGaugeTerm Φ` has identically vanishing
Euler–Lagrange expression along every `C²` curve. -/
theorem erratum_eq5_counterexample :
    ContDiff ℝ ∞ addSepCounterexPhi ∧ partialFst addSepCounterexPhi (1, 1) ≠ 0 ∧
      energyGaugeTerm addSepCounterexPhi (0, 1, 1) ≠ 0 ∧
      (¬ ∃ χ : ℝ → ℝ, ∀ x t, addSepCounterexPhi (x, t) = χ t) ∧
      partialSnd addSepCounterexPhi (id 1, 1) ≠
        totalTimeDeriv addSepCounterexPhi (deriv id 1) (id 1) 1 ∧
      ∀ x : ℝ → ℝ, ∀ t : ℝ, ContDiffAt ℝ 2 x t →
        eulerLagrange1D (energyGaugeTerm addSepCounterexPhi) x t = 0 := by
  have hCD : ContDiff ℝ ∞ addSepCounterexPhi := (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  have hFst : ∀ q s, partialFst addSepCounterexPhi (q, s) = 2 * q := fun q s ↦ by
    simp [partialFst_def, addSepCounterexPhi_def]
  have hSnd : ∀ q s, partialSnd addSepCounterexPhi (q, s) = 2 * s := fun q s ↦ by
    simp [partialSnd_def, addSepCounterexPhi_def]
  refine ⟨hCD, by rw [hFst 1 1]; norm_num, by rw [energyGaugeTerm_apply, hSnd 1 1]; norm_num, ?_,
    by simp [totalTimeDeriv_def, hFst 1 1, hSnd 1 1], fun x t hx ↦ ?_⟩
  · rintro ⟨χ, hχ⟩; have h0 := hχ 0 0; have h1 := hχ 1 0
    simp only [addSepCounterexPhi_apply] at h0 h1; linarith
  · refine ((forall_eulerLagrange1D_energyGaugeTerm_eq_zero_iff isOpen_univ convex_univ
      isOpen_univ convex_univ (hCD.contDiffOn.of_le (by simp))).2.mpr ?_) x t hx
      ⟨mem_univ _, mem_univ _⟩
    exact ⟨fun q ↦ q ^ 2, fun s ↦ s ^ 2, (contDiff_id.pow 2).contDiffOn,
      (contDiff_id.pow 2).contDiffOn, fun _ _ _ _ ↦ rfl⟩

end EnergyGaugeCharacterization

/-! ### 4. Modified Lagrangians and Force / Nonlinearity Injection -/

section ModifiedLagrangian

/-- Modified Lagrangian `L_s(v, x) + σ * E_n(x, t)` adding `σ` times the energy gauge term
`E_n = -∂_t Φ` to an autonomous standard Lagrangian `L_s : ℝ × ℝ → ℝ` (in `(v, x)` order). -/
noncomputable def modifiedLagrangian (Ls : ℝ × ℝ → ℝ) (σ : ℝ) (Φ : ℝ × ℝ → ℝ) :
    ℝ × ℝ × ℝ → ℝ :=
  fun (v, x, t) ↦ Ls (v, x) + σ * energyGaugeTerm Φ (v, x, t)

/-- Definitional unfolding of `modifiedLagrangian`. -/
theorem modifiedLagrangian_def (Ls : ℝ × ℝ → ℝ) (σ : ℝ) (Φ : ℝ × ℝ → ℝ) :
    modifiedLagrangian Ls σ Φ = fun (v, x, t) ↦ Ls (v, x) + σ * energyGaugeTerm Φ (v, x, t) :=
  rfl
/-- Pointwise evaluation of `modifiedLagrangian`. -/
@[simp, grind =] theorem modifiedLagrangian_apply (Ls : ℝ × ℝ → ℝ) (σ : ℝ) (Φ : ℝ × ℝ → ℝ)
    (v x t : ℝ) :
    modifiedLagrangian Ls σ Φ (v, x, t) = Ls (v, x) + σ * energyGaugeTerm Φ (v, x, t) := rfl

/-- Euler–Lagrange formula for `modifiedLagrangian Ls σ Φ`:
`EL(L_s + σ E_n) = EL(L_s) + σ ∂_x ∂_t Φ`. -/
theorem eulerLagrange1D_modifiedLagrangian {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Ls : ℝ × ℝ → ℝ} (σ : ℝ) {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ Ω)
    {x : ℝ → ℝ} {t : ℝ} (hLs : ContDiffAt ℝ 1 Ls (deriv x t, x t)) (hp : (x t, t) ∈ Ω) :
    eulerLagrange1D (modifiedLagrangian Ls σ Φ) x t =
      eulerLagrange1D (fun (v, q, _) ↦ Ls (v, q)) x t + σ * partialFst (partialSnd Φ) (x t, t) := by
  have hm : lagrangianMomentum (modifiedLagrangian Ls σ Φ) x =
      lagrangianMomentum (fun (v, q, _) ↦ Ls (v, q)) x := funext fun s ↦ by
    simp only [lagrangianMomentum_def, lagrangianVelDeriv_def, modifiedLagrangian_apply,
      energyGaugeTerm_apply]
    exact deriv_add_const (σ * (-partialSnd Φ (x s, s)))
  have hLsPos : DifferentiableAt ℝ (fun q ↦ Ls (deriv x t, q)) (x t) :=
    (hLs.differentiableAt one_ne_zero).comp (x t)
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hg : HasDerivAt (fun q ↦ σ * (-partialSnd Φ (q, t)))
      (σ * (-partialFst (partialSnd Φ) (x t, t))) (x t) :=
    (((hΦ.partialSnd hΩ).differentiableAt_fst hΩ le_rfl hp).hasDerivAt.neg.const_mul σ)
  have hpos : lagrangianPosDeriv (modifiedLagrangian Ls σ Φ) (deriv x t) (x t) t =
      lagrangianPosDeriv (fun (v, q, _) ↦ Ls (v, q)) (deriv x t) (x t) t -
        σ * partialFst (partialSnd Φ) (x t, t) := by
    simp only [lagrangianPosDeriv_def, modifiedLagrangian_apply, energyGaugeTerm_apply]
    rw [deriv_fun_add hLsPos hg.differentiableAt, hg.deriv]; ring
  rw [eulerLagrange1D_def, hm, hpos, eulerLagrange1D_def]; ring

/-- Vanishing equivalence for `eulerLagrange1D (modifiedLagrangian Ls σ Φ)`:
`EL(L_s + σ E_n) = 0 ↔ EL(L_s) = -σ ∂_x ∂_t Φ`. -/
theorem eulerLagrange1D_modifiedLagrangian_eq_zero_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Ls : ℝ × ℝ → ℝ} (σ : ℝ) {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ Ω)
    {x : ℝ → ℝ} {t : ℝ} (hLs : ContDiffAt ℝ 1 Ls (deriv x t, x t)) (hp : (x t, t) ∈ Ω) :
    eulerLagrange1D (modifiedLagrangian Ls σ Φ) x t = 0 ↔
      eulerLagrange1D (fun (v, q, _) ↦ Ls (v, q)) x t =
        -σ * partialFst (partialSnd Φ) (x t, t) := by
  rw [eulerLagrange1D_modifiedLagrangian hΩ σ hΦ hLs hp, add_eq_zero_iff_eq_neg]; ring_nf

/-- Specialization of `eulerLagrange1D_modifiedLagrangian_eq_zero_iff` at `σ = -1`, where
`L_s - E_n = L_s + ∂_t Φ` yields `EL(L_s) = ∂_x ∂_t Φ`. -/
theorem eulerLagrange1D_modifiedLagrangian_neg_one_eq_zero_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Ls : ℝ × ℝ → ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ Ω)
    {x : ℝ → ℝ} {t : ℝ} (hLs : ContDiffAt ℝ 1 Ls (deriv x t, x t)) (hp : (x t, t) ∈ Ω) :
    eulerLagrange1D (modifiedLagrangian Ls (-1) Φ) x t = 0 ↔
      eulerLagrange1D (fun (v, q, _) ↦ Ls (v, q)) x t = partialFst (partialSnd Φ) (x t, t) := by
  simpa using eulerLagrange1D_modifiedLagrangian_eq_zero_iff hΩ (-1) hΦ hLs hp

/-- Linear bilinear gauge function `Φ_1(x, t) = c_1 x t` generating a constant force. -/
def constForceGauge (c₁ : ℝ) (p : ℝ × ℝ) : ℝ := c₁ * p.1 * p.2

/-- Definitional unfolding of `constForceGauge`. -/
theorem constForceGauge_def (c₁ : ℝ) (p : ℝ × ℝ) : constForceGauge c₁ p = c₁ * p.1 * p.2 := rfl
/-- Pointwise evaluation of `constForceGauge`. -/
@[simp, grind =] theorem constForceGauge_apply (c₁ x t : ℝ) :
    constForceGauge c₁ (x, t) = c₁ * x * t := rfl

/-- Null Lagrangian, energy gauge term, and forced Euler–Lagrange equivalence for
`constForceGauge c₁`. -/
theorem constForceGauge_formulas (c₁ σ : ℝ) {Ls : ℝ × ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hLs : ContDiffAt ℝ 1 Ls (deriv x t, x t)) (v q s : ℝ) :
    nullLagrangianOfGauge (constForceGauge c₁) (v, q, s) = c₁ * (v * s + q) ∧
      energyGaugeTerm (constForceGauge c₁) (v, q, s) = -c₁ * q ∧
      (eulerLagrange1D (modifiedLagrangian Ls σ (constForceGauge c₁)) x t = 0 ↔
        eulerLagrange1D (fun (w, y, _) ↦ Ls (w, y)) x t = -σ * c₁) := by
  have hΦ : ContDiff ℝ ∞ (constForceGauge c₁) := (contDiff_const.mul contDiff_fst).mul contDiff_snd
  have hFst : ∀ a b, partialFst (constForceGauge c₁) (a, b) = c₁ * b := fun a b ↦ by
    simp [partialFst_def, constForceGauge_apply]
  have hSnd : ∀ a b, partialSnd (constForceGauge c₁) (a, b) = c₁ * a := fun a b ↦ by
    simp [partialSnd_def, constForceGauge_apply]
  have hMix : partialFst (partialSnd (constForceGauge c₁)) (x t, t) = c₁ := by
    have heq : partialSnd (constForceGauge c₁) = fun p ↦ c₁ * p.1 := funext fun ⟨a, b⟩ ↦ hSnd a b
    rw [heq, partialFst_def]; simp
  refine ⟨by rw [nullLagrangianOfGauge_apply, totalTimeDeriv_def, hFst q s, hSnd q s]; ring,
    by rw [energyGaugeTerm_apply, hSnd q s]; ring, ?_⟩
  rw [eulerLagrange1D_modifiedLagrangian_eq_zero_iff isOpen_univ σ
    (hΦ.contDiffOn.of_le (by simp)) hLs (mem_univ _), hMix]

/-- Standard unit-frequency undriven harmonic oscillator Lagrangian `v ^ 2 / 2 - x ^ 2 / 2` in
`(v, x)` order. -/
noncomputable def stdHarmonicLagrangian : ℝ × ℝ → ℝ := fun (v, x) ↦ v ^ 2 / 2 - x ^ 2 / 2

/-- Definitional unfolding of `stdHarmonicLagrangian`. -/
theorem stdHarmonicLagrangian_def (p : ℝ × ℝ) :
    stdHarmonicLagrangian p = p.1 ^ 2 / 2 - p.2 ^ 2 / 2 := rfl
/-- Pointwise evaluation of `stdHarmonicLagrangian`. -/
@[simp, grind =] theorem stdHarmonicLagrangian_apply (v x : ℝ) :
    stdHarmonicLagrangian (v, x) = v ^ 2 / 2 - x ^ 2 / 2 := rfl

/-- Exact Euler–Lagrange expression of `stdHarmonicLagrangian`: `x''(t) + x(t)`. -/
theorem eulerLagrange1D_stdHarmonicLagrangian (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange1D (fun (v, q, _) ↦ stdHarmonicLagrangian (v, q)) x t =
      deriv (deriv x) t + x t := by
  have hm : lagrangianMomentum (fun (v, q, _) ↦ stdHarmonicLagrangian (v, q)) x = deriv x := by
    ext s; rw [lagrangianMomentum_def, lagrangianVelDeriv_def]; simp [stdHarmonicLagrangian_apply]
  have hpos : lagrangianPosDeriv (fun (v, q, _) ↦ stdHarmonicLagrangian (v, q))
      (deriv x t) (x t) t = -x t := by
    rw [lagrangianPosDeriv_def]; simp [stdHarmonicLagrangian_apply]
  rw [eulerLagrange1D_def, hm, hpos]; ring

private lemma contDiffAt_stdHarmonicLagrangian (p : ℝ × ℝ) :
    ContDiffAt ℝ 1 stdHarmonicLagrangian p :=
  (((contDiff_fst.pow 2).div_const 2).sub ((contDiff_snd.pow 2).div_const 2)).contDiffAt

/-- Forced / nonlinear harmonic oscillator conversion at `σ = -1`:
`EL(L_s - E_n) = 0 ↔ x''(t) + x(t) = ∂_x ∂_t Φ(x(t), t)`. -/
theorem eulerLagrange1D_modified_stdHarmonic_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ Ω) (x : ℝ → ℝ) (t : ℝ) (hp : (x t, t) ∈ Ω) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1) Φ) x t = 0 ↔
      deriv (deriv x) t + x t = partialFst (partialSnd Φ) (x t, t) := by
  rw [eulerLagrange1D_modifiedLagrangian_neg_one_eq_zero_iff hΩ hΦ
    (contDiffAt_stdHarmonicLagrangian _) hp, eulerLagrange1D_stdHarmonicLagrangian]

/-- Bridge from `modifiedLagrangian stdHarmonicLagrangian (-1) Φ` to `ODE.IsForcedHarmonicSol`:
a global `C²` Euler–Lagrange trajectory whose gauge forcing `∂_x ∂_t Φ(x(t), t)` equals `F(t)`
solves `y'' + y = F` (`ODE.IsForcedHarmonicSol 1 (-F)`). -/
theorem isForcedHarmonicSol_of_modified_stdHarmonic {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    {x F : ℝ → ℝ} (hx : ∀ t, ContDiffAt ℝ 2 x t)
    (hF : ∀ t, partialFst (partialSnd Φ) (x t, t) = F t)
    (hEL : ∀ t, eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1) Φ) x t = 0) :
    ODE.IsForcedHarmonicSol 1 (-F) (x 0) (deriv x 0) x := by
  refine ⟨deriv x, fun t ↦ ((hx t).differentiableAt two_ne_zero).hasDerivAt, ?_, rfl, rfl⟩
  intro t
  have hode := (eulerLagrange1D_modified_stdHarmonic_iff isOpen_univ
    (hΦ.contDiffOn.of_le le_rfl) x t (mem_univ _)).mp (hEL t)
  have hdd : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    (((hx t).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  refine hdd.congr_deriv ?_; have hFt := hF t; simp only [Pi.neg_apply]; linarith

/-- Additive combination of a forcing gauge `Φ_F` and a nonlinearity gauge `Φ_H` in
`modifiedLagrangian stdHarmonicLagrangian (-1) (Φ_F + Φ_H)` sums their right-hand sides
`∂_x ∂_t Φ_F + ∂_x ∂_t Φ_H`. -/
theorem eulerLagrange1D_modified_stdHarmonic_add {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ_F Φ_H : ℝ × ℝ → ℝ} (hΦF : ContDiffOn ℝ 2 Φ_F Ω) (hΦH : ContDiffOn ℝ 2 Φ_H Ω)
    (x : ℝ → ℝ) (t : ℝ) (hp : (x t, t) ∈ Ω) :
    eulerLagrange1D (modifiedLagrangian stdHarmonicLagrangian (-1) (Φ_F + Φ_H)) x t = 0 ↔
      deriv (deriv x) t + x t =
        partialFst (partialSnd Φ_F) (x t, t) + partialFst (partialSnd Φ_H) (x t, t) := by
  have hadd : ContDiffOn ℝ 2 (Φ_F + Φ_H) Ω := hΦF.add hΦH
  rw [eulerLagrange1D_modified_stdHarmonic_iff hΩ hadd x t hp]
  have heq : EqOn (partialSnd (Φ_F + Φ_H)) (fun p ↦ partialSnd Φ_F p + partialSnd Φ_H p) Ω :=
    fun p hp' ↦ (hΦF.of_le one_le_two).partialSnd_add (hΦH.of_le one_le_two) hΩ hp'
  rw [partialFst_congrOn hΩ hp heq,
    (hΦF.partialSnd hΩ).partialFst_add (hΦH.partialSnd hΩ) hΩ hp]

end ModifiedLagrangian

end Papers.arxiv_2210_08144

end
