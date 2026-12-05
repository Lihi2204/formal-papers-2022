/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupam Das, Z. E. Musielak, "New Role of
   Null Lagrangians in Derivation of Equations of Motion for Dynamical Systems",
   arXiv:2210.09105 (v1), https://arxiv.org/abs/2210.09105, DOI:
   https://doi.org/10.1088/1402-4896/acbdcf. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.NullLagrangian

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Null Lagrangians and the Previous Method for Second-Order ODEs

Formalization of Sections 1 and 2 of R. Das and Z. E. Musielak, *New Role of Null Lagrangians in
Derivation of Equations of Motion for Dynamical Systems* (`arXiv:2210.09105v1`,
`HO_rd_zm_v12.tex`, lines 84–407), built on `PaperLib.Analysis.Variational.NullLagrangian`
(`TauCeti` namespace) 1D Euler–Lagrange calculus, tangent-bundle local trivializations, stationary
action, total time derivatives, and planar rectangular Poincaré exactness.

## Main declarations

* Composition & covariance:
  `Papers.arxiv_2210_09105.eulerLagrange1D_comp_eq_zero_iff_deriv`,
  `Papers.arxiv_2210_09105.isActionStationary_comp_totalTimeDeriv_iff_deriv`,
  `Papers.arxiv_2210_09105.localTrivCoordLagrangian_comp`,
  `Papers.arxiv_2210_09105.localTrivCoordLagrangian_comp_overlap`.
* General EOM & gauge PDE (`\label{phinulleom}`–`\label{phi3}`):
  `Papers.arxiv_2210_09105.deriv_totalTimeDeriv_eq_phinulleom`,
  `Papers.arxiv_2210_09105.generalEOMResidual`,
  `Papers.arxiv_2210_09105.IsGaugeSystemSol`,
  `Papers.arxiv_2210_09105.deriv_totalTimeDeriv_eq_of_isGaugeSystemSol`,
  `Papers.arxiv_2210_09105.deriv_totalTimeDeriv_eq_zero_iff_generalEOMResidual`,
  `Papers.arxiv_2210_09105.isGaugeSystemSol_of_deriv_totalTimeDeriv_eq`.
* Compatibility, Erratum 1, & existence:
  `Papers.arxiv_2210_09105.coeffRelation_and_crossCompat_of_isGaugeSystemSol`,
  `Papers.arxiv_2210_09105.erratum_relationGen_insufficient_witness`,
  `Papers.arxiv_2210_09105.exists_gaugeSystemSol_of_coeffRelation_and_crossCompat`,
  `Papers.arxiv_2210_09105.autonomous_coeffRelation_and_deriv_beta_of_isGaugeSystemSol`,
  `Papers.arxiv_2210_09105.erratum_autonomous_relation1_insufficient_witness`,
  `Papers.arxiv_2210_09105.exists_gaugeSystemSol_of_autonomous`.
* Time-only, constant-coeff, & Riccati Erratum 2 (`\label{relation2}`–`\label{sol-beta}`):
  `Papers.arxiv_2210_09105.timeOnly_coeffRelation_of_relation`,
  `Papers.arxiv_2210_09105.timeOnly_coeffRelation_of_isGaugeSystemSol`,
  `Papers.arxiv_2210_09105.exists_gaugeSystemSol_of_timeOnly`,
  `Papers.arxiv_2210_09105.constCoeff_relation_of_isGaugeSystemSol`,
  `Papers.arxiv_2210_09105.constCoeff_gauge_satisfies`,
  `Papers.arxiv_2210_09105.riccati_ode_of_timeOnly`,
  `Papers.arxiv_2210_09105.erratum_solBeta_sq_fails`,
  `Papers.arxiv_2210_09105.erratum_solBeta_sq_numeric_witness`,
  `Papers.arxiv_2210_09105.repaired_solBeta_satisfies`,
  `Papers.arxiv_2210_09105.eq_repaired_solBeta_of_ode`,
  `Papers.arxiv_2210_09105.solBeta_gauge_satisfies`.
* Inertia, second law, quadratic damping, & witness (`\label{phi_inertia}`–`\label{eom-damp}`):
  `Papers.arxiv_2210_09105.inertiaGauge`,
  `Papers.arxiv_2210_09105.inertiaNullLagrangian`,
  `Papers.arxiv_2210_09105.inertiaGauge_isGaugeSystemSol`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_inertiaNullLagrangian_eq_zero`,
  `Papers.arxiv_2210_09105.deriv_inertiaNullLagrangian_eq_zero_iff`,
  `Papers.arxiv_2210_09105.secondLaw_coeffRelation_eq`,
  `Papers.arxiv_2210_09105.secondLaw_coeff_sol_satisfies`,
  `Papers.arxiv_2210_09105.eq_div_of_secondLaw_coeffRelation`,
  `Papers.arxiv_2210_09105.secondLawGauge`,
  `Papers.arxiv_2210_09105.secondLawNullLagrangian`,
  `Papers.arxiv_2210_09105.secondLawGauge_isGaugeSystemSol`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_secondLawNullLagrangian_eq_zero`,
  `Papers.arxiv_2210_09105.deriv_secondLawNullLagrangian_eq_zero_iff`,
  `Papers.arxiv_2210_09105.quadDampingGauge`,
  `Papers.arxiv_2210_09105.quadDampingNullLagrangian`,
  `Papers.arxiv_2210_09105.quadDampingGauge_isGaugeSystemSol`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_quadDampingNullLagrangian_eq_zero`,
  `Papers.arxiv_2210_09105.deriv_quadDampingNullLagrangian_eq_zero_iff`,
  `Papers.arxiv_2210_09105.previousMethod_joint_witness`.

## Source correspondence & errata

`HO_rd_zm_v12.tex` (`arXiv:2210.09105v1`, Sections 1–2,
lines 84–407): `\label{eom-null}` (128–183); `\label{phinulleom}`–`\label{phi3}` (185–244);
`\label{relation-gen}`–`\label{relation1}` (245–271); `\label{relation2}`–`\label{sol-beta}`
(273–310); `\label{phi_inertia}`–`\label{eom-damp}` (312–395).
* **Erratum 1 (missing Schwarz cross-compatibility `∂_t α = (1 / 2) * ∂_x β`)**:
  `\label{relation-gen}` (249–257) claims `(1 / 2) * (∂_t β + (1 / 2) * β ^ 2) =`
  `x * ∂_x γ + γ * (1 + x * α)` suffices for gauge existence. Schwarz symmetry forces
  `∂_t α = (1 / 2) * ∂_x β` (`coeffRelation_and_crossCompat_of_isGaugeSystemSol`); `(t, 0, 0)`
  satisfies `\label{relation-gen}` on any nonempty open `Ω` with no `C³` gauge solution
  (`erratum_relationGen_insufficient_witness`). Autonomously, `∂_x β = 0` is
  forced and `(0, 2 * x, (1 / 3) * x ^ 2)` fails
  (`erratum_autonomous_relation1_insufficient_witness`).
* **Erratum 2 (exponent typo in `\label{sol-beta}`)**:
  Lines 302–305 state `β(t) = 2 / (c₁ + t) ^ 2` for `β'(t) + (1 / 2) * β(t) ^ 2 = 0`, failing for
  `c₁ + t ≠ 0, 1 / 2` (`erratum_solBeta_sq_fails`), giving `-2 ≠ 0` at `(0, 1)`
  (`erratum_solBeta_sq_numeric_witness`). The true nonvanishing solution is `2 / (c₁ + t)`
  (`repaired_solBeta_satisfies`, `eq_repaired_solBeta_of_ode`), with gauge `(c₁ + t) * x`
  (`solBeta_gauge_satisfies`).
* Minor typo in `\label{eom-damp}` (line 389): `\alpha_2(x)` for `\alpha(x)`.
-/

@[expose] public section

namespace Papers.arxiv_2210_09105

open Filter MeasureTheory Set
open scoped ContDiff Interval Manifold Topology

private lemma deriv_linear_add (a b x : ℝ) : deriv (fun q ↦ a * q + b) x = a :=
  (by simpa using ((hasDerivAt_id x).const_mul a).add_const b :
    HasDerivAt (fun q ↦ a * q + b) a x).deriv

private lemma deriv_linear (a x : ℝ) : deriv (fun q ↦ a * q) x = a := by simp

private lemma deriv_add_linear_add (a b c x : ℝ) : deriv (fun s ↦ a + b * s + c) x = b :=
  (by simpa using (((hasDerivAt_id x).const_mul b).const_add a).add_const c :
    HasDerivAt (fun s ↦ a + b * s + c) b x).deriv

private lemma hasDerivAt_integral_continuous (t₀ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ u in t₀..s, f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable t₀ t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

private lemma hasDerivAt_exp_integral (x₀ : ℝ) {α : ℝ → ℝ} (hα : Continuous α) (x : ℝ) :
    HasDerivAt (fun q ↦ Real.exp (∫ u in x₀..q, α u))
      (α x * Real.exp (∫ u in x₀..x, α u)) x := by
  simpa [mul_comm] using (hasDerivAt_integral_continuous x₀ hα x).exp

/-! ### 1. Total-Time-Derivative Equation and Composition Method -/

private lemma contDiffAt_totalTimeDeriv_triple {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ Ω) {v q s : ℝ} (hp : (q, s) ∈ Ω) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ TauCeti.totalTimeDeriv Φ p.1 p.2.1 p.2.2) (v, q, s) := by
  have hFst := ((hΦ.partialFst (n := 2) hΩ).contDiffAt (hΩ.mem_nhds hp)).comp (v, q, s)
    (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd)
  have hSnd := ((hΦ.partialSnd (n := 2) hΩ).contDiffAt (hΩ.mem_nhds hp)).comp (v, q, s)
    (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd)
  simpa [TauCeti.totalTimeDeriv_def] using (hFst.mul contDiffAt_fst).add hSnd

/-- For a Lagrangian `Lnull` whose Euler–Lagrange expression vanishes along `x` at `t`,
post-composition `F ∘ Lnull` satisfies the Euler–Lagrange equation at `t` iff
`d/dt Lnull(x'(t), x(t), t) = 0`, provided `∂_v Lnull(x'(t), x(t), t) * F''(Lnull(x'(t), x(t), t))`
is nonzero. -/
theorem eulerLagrange1D_comp_eq_zero_iff_deriv {Lnull : ℝ × ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    {x : ℝ → ℝ} {t : ℝ} (hL : ContDiffAt ℝ 2 Lnull (deriv x t, x t, t))
    (hF : ContDiffAt ℝ 2 F (Lnull (deriv x t, x t, t))) (hx : ContDiffAt ℝ 2 x t)
    (hEL : TauCeti.eulerLagrange1D Lnull x t = 0)
    (hne : TauCeti.lagrangianVelDeriv Lnull (deriv x t) (x t) t *
      deriv (deriv F) (Lnull (deriv x t, x t, t)) ≠ 0) :
    TauCeti.eulerLagrange1D (fun p ↦ F (Lnull p)) x t = 0 ↔
      deriv (fun s ↦ Lnull (deriv x s, x s, s)) t = 0 := by
  rw [TauCeti.eulerLagrange1D_comp hL hF hx, hEL, mul_zero, zero_add, mul_eq_zero]; simp [hne]

/-- Along a `C^n` curve `q` (`2 ≤ n ≤ ∞`) inside an open planar domain `Ω` where `Φ` is `C³`, if
`F` is `C²` along the total-time-derivative curve and `∂_x Φ(q t, t) * F''(D_t Φ(q' t, q t, t))`
is nonvanishing on `uIoo a b`, then `q` is action-stationary for `F ∘ totalTimeDeriv Φ` on
`uIcc a b` iff `d/dt totalTimeDeriv Φ (q' t) (q t) t = 0` on `uIoo a b`. -/
theorem isActionStationary_comp_totalTimeDeriv_iff_deriv
    {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ Ω)
    {F : ℝ → ℝ} {q : ℝ → ℝ} {a b : ℝ}
    (hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ n q t ∧ (q t, t) ∈ Ω)
    (hF : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 F (TauCeti.totalTimeDeriv Φ (deriv q t) (q t) t))
    (hnonvan : ∀ t ∈ uIoo a b, partialFst Φ (q t, t) *
        deriv (deriv F) (TauCeti.totalTimeDeriv Φ (deriv q t) (q t) t) ≠ 0) :
    TauCeti.IsActionStationary n
        (fun t (qv : ℝ × ℝ) ↦ F (TauCeti.totalTimeDeriv Φ qv.2 qv.1 t)) q a b ↔
      ∀ t ∈ uIoo a b, deriv (fun s ↦ TauCeti.totalTimeDeriv Φ (deriv q s) (q s) s) t = 0 := by
  let Lnull : ℝ × ℝ × ℝ → ℝ := fun (v, y, s) ↦ TauCeti.totalTimeDeriv Φ v y s
  have hLcomp : ∀ t ∈ uIcc a b,
      ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ F (Lnull (z.2.2, z.2.1, z.1))) (t, q t, deriv q t) :=
    fun t ht ↦ by
      have hFst := ((hΦ.partialFst (n := 2) hΩ).contDiffAt (hΩ.mem_nhds (hq t ht).2)).comp
        (t, q t, deriv q t) (contDiffAt_snd.fst.prodMk contDiffAt_fst)
      have hSnd := ((hΦ.partialSnd (n := 2) hΩ).contDiffAt (hΩ.mem_nhds (hq t ht).2)).comp
        (t, q t, deriv q t) (contDiffAt_snd.fst.prodMk contDiffAt_fst)
      exact (hF t ht).comp (t, q t, deriv q t)
        (by simpa [Lnull, TauCeti.totalTimeDeriv_def] using (hFst.mul contDiffAt_snd.snd).add hSnd)
  rw [TauCeti.isActionStationary_iff_eulerLagrange1D hn hn'
    (L := fun p ↦ F (Lnull p)) (fun t ht ↦ (hq t ht).1) hLcomp]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩ <;>
  · have htc := uIoo_subset_uIcc_self ht; have hq2 := (hq t htc).1.of_le hn
    have hL2 := contDiffAt_totalTimeDeriv_triple hΩ hΦ (hq t htc).2 (v := deriv q t)
    have hEL := TauCeti.eulerLagrange1D_totalTimeDeriv_eq_zero hΩ (hΦ.of_le (by norm_num)) hq2
      (hq t htc).2
    have hne : TauCeti.lagrangianVelDeriv Lnull (deriv q t) (q t) t *
        deriv (deriv F) (Lnull (deriv q t, q t, t)) ≠ 0 := by
      simpa [Lnull, TauCeti.lagrangianVelDeriv_totalTimeDeriv] using hnonvan t ht
    have heqv := eulerLagrange1D_comp_eq_zero_iff_deriv hL2 (hF t htc) hq2 hEL hne
    first | exact heqv.mp (h t ht) | exact heqv.mpr (h t ht)

/-- Post-composition commutes with passing to a local tangent-bundle coordinate trivialization. -/
@[simp] theorem localTrivCoordLagrangian_comp {Q : Type*} [TopologicalSpace Q] [ChartedSpace ℝ Q]
    [IsManifold 𝓘(ℝ, ℝ) ∞ Q] (q₀ : Q) (Lcoord : ℝ × ℝ × ℝ → ℝ) (F : ℝ → ℝ)
    (p : TangentBundle 𝓘(ℝ, ℝ) Q) (t : ℝ) :
    TauCeti.localTrivCoordLagrangian q₀ (fun z ↦ F (Lcoord z)) p t =
      F (TauCeti.localTrivCoordLagrangian q₀ Lcoord p t) := by
  rw [TauCeti.localTrivCoordLagrangian_def, TauCeti.localTrivCoordLagrangian_def]

/-- Overlap transformation law on `TangentBundle 𝓘(ℝ, ℝ) Q` for a post-composed coordinate
Lagrangian `F ∘ L₁` on the intersection of extended chart sources centered at `q₀` and `q₁`. -/
theorem localTrivCoordLagrangian_comp_overlap {Q : Type*} [TopologicalSpace Q] [ChartedSpace ℝ Q]
    [IsManifold 𝓘(ℝ, ℝ) ∞ Q] (q₀ q₁ : Q) (L₁ : ℝ × ℝ × ℝ → ℝ) (F : ℝ → ℝ)
    {p : TangentBundle 𝓘(ℝ, ℝ) Q} {t : ℝ}
    (hp : p.1 ∈ (extChartAt 𝓘(ℝ, ℝ) q₀).source ∩ (extChartAt 𝓘(ℝ, ℝ) q₁).source) :
    TauCeti.localTrivCoordLagrangian q₁ (fun z ↦ F (L₁ z)) p t =
      F (L₁ (tangentCoordChange 𝓘(ℝ, ℝ) q₀ q₁ p.1
          ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) q₀ p).2),
        (extChartAt 𝓘(ℝ, ℝ) q₁ ∘ (extChartAt 𝓘(ℝ, ℝ) q₀).symm)
          (extChartAt 𝓘(ℝ, ℝ) q₀ p.1), t)) :=
  TauCeti.localTrivCoordLagrangian_overlap q₀ q₁ (fun z ↦ F (L₁ z)) hp

/-! ### 2. General Second-Order Equation of Motion and Gauge System -/

/-- Explicit second-order expansion of `d/dt [totalTimeDeriv Φ (x' t) (x t) t]`. -/
theorem deriv_totalTimeDeriv_eq_phinulleom {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ Ω) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hp : (x t, t) ∈ Ω) :
    deriv (fun s ↦ TauCeti.totalTimeDeriv Φ (deriv x s) (x s) s) t =
      partialFst Φ (x t, t) * deriv (deriv x) t +
        (partialFst (partialFst Φ) (x t, t) * deriv x t +
          2 * partialFst (partialSnd Φ) (x t, t)) * deriv x t +
        partialSnd (partialSnd Φ) (x t, t) := by
  rw [(TauCeti.hasDerivAt_totalTimeDeriv_eq hΩ hΦ hx hp).deriv,
    partialFst_partialSnd_eq_partialSnd_partialFst hΩ hΦ hp]

/-- Residual `x''(t) + α(x(t), t) * x'(t) ^ 2 + β(x(t), t) * x'(t) + γ(x(t), t) * x(t)` of a
general second-order ordinary differential equation along `x : ℝ → ℝ` at `t`. -/
noncomputable def generalEOMResidual (α β γ : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t + α (x t, t) * deriv x t ^ 2 + β (x t, t) * deriv x t + γ (x t, t) * x t

/-- Definitional unfolding of `generalEOMResidual`. -/
theorem generalEOMResidual_def (α β γ : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    generalEOMResidual α β γ x t = deriv (deriv x) t + α (x t, t) * deriv x t ^ 2 +
      β (x t, t) * deriv x t + γ (x t, t) * x t := rfl

@[simp] theorem generalEOMResidual_zero_coeffs (x : ℝ → ℝ) (t : ℝ) :
    generalEOMResidual 0 0 0 x t = deriv (deriv x) t := by simp [generalEOMResidual_def]

@[simp] theorem generalEOMResidual_const_traj (α β γ : ℝ × ℝ → ℝ) (c t : ℝ) :
    generalEOMResidual α β γ (fun _ ↦ c) t = γ (c, t) * c := by simp [generalEOMResidual_def]

/-- Predicate expressing that `Φ : ℝ × ℝ → ℝ` solves the first- and second-order gauge PDE
system for coefficients `(α, β, γ)` on `Ω ⊆ ℝ × ℝ` with nonvanishing `∂_x Φ`. -/
def IsGaugeSystemSol (Φ α β γ : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, partialFst Φ p ≠ 0 ∧ partialFst (partialFst Φ) p = α p * partialFst Φ p ∧
    partialSnd (partialFst Φ) p = (1 / 2) * β p * partialFst Φ p ∧
    partialSnd (partialSnd Φ) p = γ p * p.1 * partialFst Φ p

/-- Definitional unfolding of `IsGaugeSystemSol`. -/
theorem isGaugeSystemSol_def (Φ α β γ : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsGaugeSystemSol Φ α β γ Ω =
      ∀ p ∈ Ω, partialFst Φ p ≠ 0 ∧ partialFst (partialFst Φ) p = α p * partialFst Φ p ∧
        partialSnd (partialFst Φ) p = (1 / 2) * β p * partialFst Φ p ∧
        partialSnd (partialSnd Φ) p = γ p * p.1 * partialFst Φ p := rfl

/-- Pointwise characterization of `IsGaugeSystemSol`. -/
theorem isGaugeSystemSol_iff (Φ α β γ : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsGaugeSystemSol Φ α β γ Ω ↔
      ∀ p ∈ Ω, partialFst Φ p ≠ 0 ∧ partialFst (partialFst Φ) p = α p * partialFst Φ p ∧
        partialSnd (partialFst Φ) p = (1 / 2) * β p * partialFst Φ p ∧
        partialSnd (partialSnd Φ) p = γ p * p.1 * partialFst Φ p := Iff.rfl

@[simp] theorem isGaugeSystemSol_empty (Φ α β γ : ℝ × ℝ → ℝ) : IsGaugeSystemSol Φ α β γ ∅ :=
  fun _ hp ↦ hp.elim

/-- Congruence of `IsGaugeSystemSol` on an open planar domain `Ω`. -/
theorem isGaugeSystemSol_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ₁ Φ₂ α₁ α₂ β₁ β₂ γ₁ γ₂ : ℝ × ℝ → ℝ} (hΦ : EqOn Φ₁ Φ₂ Ω)
    (hα : EqOn α₁ α₂ Ω) (hβ : EqOn β₁ β₂ Ω) (hγ : EqOn γ₁ γ₂ Ω) :
    IsGaugeSystemSol Φ₁ α₁ β₁ γ₁ Ω ↔ IsGaugeSystemSol Φ₂ α₂ β₂ γ₂ Ω := by
  have hfst : EqOn (partialFst Φ₁) (partialFst Φ₂) Ω := fun p hp ↦ partialFst_congrOn hΩ hp hΦ
  have hsnd : EqOn (partialSnd Φ₁) (partialSnd Φ₂) Ω := fun p hp ↦ partialSnd_congrOn hΩ hp hΦ
  refine forall₂_congr fun p hp ↦ ?_
  rw [hfst hp, partialFst_congrOn hΩ hp hfst, partialSnd_congrOn hΩ hp hfst,
    partialSnd_congrOn hΩ hp hsnd, hα hp, hβ hp, hγ hp]

/-- Forward factorization: if `Φ` is `C²` on an open set `Ω` and solves the gauge system for
`(α, β, γ)` on `Ω`, then along every `C²` curve `x` at `t` with `(x t, t) ∈ Ω`,
`d/dt totalTimeDeriv Φ(x', x, t) = ∂_x Φ(x t, t) * generalEOMResidual α β γ x t`. -/
theorem deriv_totalTimeDeriv_eq_of_isGaugeSystemSol {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ α β γ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ Ω) (hsol : IsGaugeSystemSol Φ α β γ Ω)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hp : (x t, t) ∈ Ω) :
    deriv (fun s ↦ TauCeti.totalTimeDeriv Φ (deriv x s) (x s) s) t =
      partialFst Φ (x t, t) * generalEOMResidual α β γ x t := by
  rcases hsol (x t, t) hp with ⟨_, h1, h2, h3⟩
  rw [(TauCeti.hasDerivAt_totalTimeDeriv_eq hΩ hΦ hx hp).deriv, h1, h2, h3, generalEOMResidual_def]
  ring

/-- Equivalence between `d/dt totalTimeDeriv Φ = 0` and vanishing of `generalEOMResidual α β γ`
along a `C²` curve in `Ω` when `Φ` is `C²` and satisfies `IsGaugeSystemSol Φ α β γ Ω`. -/
theorem deriv_totalTimeDeriv_eq_zero_iff_generalEOMResidual {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ α β γ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ Ω) (hsol : IsGaugeSystemSol Φ α β γ Ω)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hp : (x t, t) ∈ Ω) :
    deriv (fun s ↦ TauCeti.totalTimeDeriv Φ (deriv x s) (x s) s) t = 0 ↔
      generalEOMResidual α β γ x t = 0 := by
  rw [deriv_totalTimeDeriv_eq_of_isGaugeSystemSol hΩ hΦ hsol hx hp, mul_eq_zero]
  simp [(hsol (x t, t) hp).1]

/-- Converse characterization: if `Φ` is `C²` on an open planar domain `Ω` with nonvanishing `∂_x Φ`
and `d/dt totalTimeDeriv Φ = ∂_x Φ * generalEOMResidual α β γ` holds for every `C²` trajectory in
`Ω`, then `IsGaugeSystemSol Φ α β γ Ω` holds. -/
theorem isGaugeSystemSol_of_deriv_totalTimeDeriv_eq {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ α β γ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ Ω) (hne : ∀ p ∈ Ω, partialFst Φ p ≠ 0)
    (heq : ∀ x : ℝ → ℝ, ∀ t : ℝ, ContDiffAt ℝ 2 x t → (x t, t) ∈ Ω →
      deriv (fun s ↦ TauCeti.totalTimeDeriv Φ (deriv x s) (x s) s) t =
        partialFst Φ (x t, t) * generalEOMResidual α β γ x t) :
    IsGaugeSystemSol Φ α β γ Ω := by
  rintro ⟨q₀, t₀⟩ hp
  have hprobe : ∀ v : ℝ,
      partialFst (partialFst Φ) (q₀, t₀) * v ^ 2 +
        2 * partialSnd (partialFst Φ) (q₀, t₀) * v + partialSnd (partialSnd Φ) (q₀, t₀) =
      partialFst Φ (q₀, t₀) * (α (q₀, t₀) * v ^ 2 + β (q₀, t₀) * v + γ (q₀, t₀) * q₀) :=
    fun v ↦ by
      let x : ℝ → ℝ := fun s ↦ q₀ + v * (s - t₀)
      have hx2 : ContDiffAt ℝ 2 x t₀ :=
        (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)) :
          ContDiff ℝ ∞ x).contDiffAt.of_le (by simp)
      have hx1 : ∀ s : ℝ, deriv x s = v := fun s ↦
        (by simpa [x] using ((hasDerivAt_id s).sub_const t₀).const_mul v |>.const_add q₀ :
          HasDerivAt x v s).deriv
      have hx2d : deriv (deriv x) t₀ = 0 := by rw [show deriv x = fun _ ↦ v from funext hx1]; simp
      have hmem : (x t₀, t₀) ∈ Ω := by simpa [x] using hp
      have hR := heq x t₀ hx2 hmem
      rw [generalEOMResidual_def, (TauCeti.hasDerivAt_totalTimeDeriv_eq hΩ hΦ hx2 hmem).deriv,
        show x t₀ = q₀ by simp [x], hx1 t₀, hx2d] at hR
      linear_combination hR
  have h0 := hprobe 0; have h1 := hprobe 1; have hm1 := hprobe (-1)
  exact ⟨hne (q₀, t₀) hp, by linear_combination (h1 + hm1) / 2 - h0,
    by linear_combination (h1 - hm1) / 4, by linear_combination h0⟩

/-! ### 3. Coefficient Compatibility, Erratum 1, and Repaired Existence -/

/-- Necessary compatibility conditions: if `Φ` is `C³` on an open set `Ω`, `α, β, γ` are `C¹` on
`Ω`, and `IsGaugeSystemSol Φ α β γ Ω`, then at every `p ∈ Ω` both the main compatibility relation
and the Schwarz cross-compatibility identity `partialSnd α p = (1 / 2) * partialFst β p` hold. -/
theorem coeffRelation_and_crossCompat_of_isGaugeSystemSol {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ α β γ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ Ω) (hα : ContDiffOn ℝ 1 α Ω)
    (hβ : ContDiffOn ℝ 1 β Ω) (hγ : ContDiffOn ℝ 1 γ Ω) (hsol : IsGaugeSystemSol Φ α β γ Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    ((1 / 2) * (partialSnd β p + (1 / 2) * β p ^ 2) =
      partialFst γ p * p.1 + γ p * (1 + α p * p.1)) ∧
    partialSnd α p = (1 / 2) * partialFst β p := by
  have hΦ2 := hΦ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hFst2 := hΦ.partialFst (n := 2) hΩ; have hSnd2 := hΦ.partialSnd (n := 2) hΩ
  have hFst1 := hFst2.of_le one_le_two; have hne := (hsol p hp).1
  have hEq1 : EqOn (partialFst (partialFst Φ)) (fun q ↦ α q * partialFst Φ q) Ω :=
    fun q hq ↦ (hsol q hq).2.1
  have hEq2 : EqOn (partialSnd (partialFst Φ)) (fun q ↦ (1 / 2) * β q * partialFst Φ q) Ω :=
    fun q hq ↦ (hsol q hq).2.2.1
  have hEq3 : EqOn (partialFst (partialSnd Φ)) (fun q ↦ (1 / 2) * β q * partialFst Φ q) Ω :=
    fun q hq ↦ by
      rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hΦ2 hq]; exact (hsol q hq).2.2.1
  have hEq4 : EqOn (partialSnd (partialSnd Φ)) (fun q ↦ γ q * q.1 * partialFst Φ q) Ω :=
    fun q hq ↦ (hsol q hq).2.2.2
  have hcross : partialSnd α p = (1 / 2) * partialFst β p := by
    have hsym := partialFst_partialSnd_eq_partialSnd_partialFst hΩ hFst2 hp
    rw [partialFst_congrOn hΩ hp hEq2, partialSnd_congrOn hΩ hp hEq1] at hsym
    have hL : partialFst (fun q ↦ (1 / 2) * β q * partialFst Φ q) p =
        (1 / 2) * (partialFst β p * partialFst Φ p + β p * partialFst (partialFst Φ) p) := by
      rw [show (fun q ↦ (1 / 2) * β q * partialFst Φ q) =
          fun q ↦ (1 / 2 : ℝ) • (β q * partialFst Φ q) from funext fun q ↦ by simp [mul_assoc],
        partialFst_const_smul, hβ.partialFst_mul hFst1 hΩ hp, smul_eq_mul]
    rw [hL, hα.partialSnd_mul hFst1 hΩ hp, (hsol p hp).2.1, (hsol p hp).2.2.1] at hsym
    exact mul_right_cancel₀ hne (by linear_combination -hsym)
  have hrel : (1 / 2) * (partialSnd β p + (1 / 2) * β p ^ 2) =
      partialFst γ p * p.1 + γ p * (1 + α p * p.1) := by
    have hsym := partialFst_partialSnd_eq_partialSnd_partialFst hΩ hSnd2 hp
    rw [partialFst_congrOn hΩ hp hEq4, partialSnd_congrOn hΩ hp hEq3] at hsym
    have hL : partialFst (fun q ↦ γ q * q.1 * partialFst Φ q) p =
        (partialFst γ p * p.1 + γ p * 1) * partialFst Φ p +
          γ p * p.1 * partialFst (partialFst Φ) p := by
      rw [(hγ.mul contDiffOn_fst).partialFst_mul hFst1 hΩ hp,
        hγ.partialFst_mul (contDiffOn_fst : ContDiffOn ℝ 1 Prod.fst Ω) hΩ hp, partialFst_fst]
    have hR : partialSnd (fun q ↦ (1 / 2) * β q * partialFst Φ q) p =
        (1 / 2) * (partialSnd β p * partialFst Φ p + β p * partialSnd (partialFst Φ) p) := by
      rw [show (fun q ↦ (1 / 2) * β q * partialFst Φ q) =
          fun q ↦ (1 / 2 : ℝ) • (β q * partialFst Φ q) from funext fun q ↦ by simp [mul_assoc],
        partialSnd_const_smul, hβ.partialSnd_mul hFst1 hΩ hp, smul_eq_mul]
    rw [hL, hR, (hsol p hp).2.1, (hsol p hp).2.2.1] at hsym
    exact mul_right_cancel₀ hne (by linear_combination -hsym)
  exact ⟨hrel, hcross⟩

/-- Insufficient-condition counterexample for the general gauge compatibility identity: the `C^∞`
coefficients `α(x, t) = t`, `β = 0`, `γ = 0` satisfy the algebraic compatibility identity on every
nonempty open planar set `Ω`, yet no `C³` gauge function `Φ` on `Ω` solves `IsGaugeSystemSol`. -/
theorem erratum_relationGen_insufficient_witness {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2) ∧ ContDiff ℝ ∞ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) ∧
      (∀ p ∈ Ω, (1 / 2) * (partialSnd (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p + (1 / 2) * (0 : ℝ) ^ 2) =
        partialFst (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p * p.1 + (0 : ℝ) * (1 + p.2 * p.1)) ∧
      ¬ ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 3 Φ Ω ∧ IsGaugeSystemSol Φ (fun p ↦ p.2) 0 0 Ω := by
  refine ⟨contDiff_snd, contDiff_const, fun p _ ↦ by simp, ?_⟩
  rintro ⟨Φ, hΦ, hsol⟩; obtain ⟨p, hp⟩ := hne
  have hc := (coeffRelation_and_crossCompat_of_isGaugeSystemSol hΩ hΦ
    contDiff_snd.contDiffOn contDiff_const.contDiffOn contDiff_const.contDiffOn hsol hp).2
  simp at hc

/-- **Repaired sufficiency theorem on open convex rectangles**: if `α, β, γ` are `C^n` (`1 ≤ n`,
`n : ℕ∞`) on an open convex rectangle `I ×ˢ J` and satisfy both the main compatibility relation
and Schwarz cross-compatibility `partialSnd α = (1 / 2) * partialFst β`, then there exists a
`C^(n + 2)` gauge solution `Φ` with `0 < partialFst Φ` on `I ×ˢ J` satisfying
`IsGaugeSystemSol Φ α β γ (I ×ˢ J)`, annihilating `eulerLagrange1D` via `totalTimeDeriv Φ`, and
factoring `d/dt totalTimeDeriv Φ = partialFst Φ * generalEOMResidual α β γ`. -/
theorem exists_gaugeSystemSol_of_coeffRelation_and_crossCompat {n : ℕ∞} (hn : 1 ≤ n)
    {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {α β γ : ℝ × ℝ → ℝ} (hα : ContDiffOn ℝ n α (I ×ˢ J))
    (hβ : ContDiffOn ℝ n β (I ×ˢ J)) (hγ : ContDiffOn ℝ n γ (I ×ˢ J))
    (hrel : ∀ p ∈ I ×ˢ J, (1 / 2) * (partialSnd β p + (1 / 2) * β p ^ 2) =
      partialFst γ p * p.1 + γ p * (1 + α p * p.1))
    (hcompat : ∀ p ∈ I ×ˢ J, partialSnd α p = (1 / 2) * partialFst β p) :
    ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ (n + 2 : ℕ∞) Φ (I ×ˢ J) ∧
      (∀ p ∈ I ×ˢ J, 0 < partialFst Φ p) ∧ IsGaugeSystemSol Φ α β γ (I ×ˢ J) ∧
      (∀ x : ℝ → ℝ, ∀ t : ℝ, ContDiffAt ℝ 2 x t → (x t, t) ∈ I ×ˢ J →
        TauCeti.eulerLagrange1D (fun (v, q, s) ↦ TauCeti.totalTimeDeriv Φ v q s) x t = 0) ∧
      (∀ x : ℝ → ℝ, ∀ t : ℝ, ContDiffAt ℝ 2 x t → (x t, t) ∈ I ×ˢ J →
        deriv (fun s ↦ TauCeti.totalTimeDeriv Φ (deriv x s) (x s) s) t =
          partialFst Φ (x t, t) * generalEOMResidual α β γ x t) := by
  by_cases hne : (I ×ˢ J).Nonempty
  · obtain ⟨⟨z₀, y₀⟩, hz₀, hy₀⟩ := hne; have hΩ := hI.prod hJ
    have hn_wt : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
    have hle_n1 : (n : WithTop ℕ∞) ≤ ((n + 1 : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast (le_self_add : n ≤ n + 1)
    have hn1_ge1 : (1 : ℕ∞) ≤ n + 1 := le_trans hn le_self_add
    have hn1_wt : (1 : WithTop ℕ∞) ≤ ((n + 1 : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast hn1_ge1
    have h2_n2 : (2 : WithTop ℕ∞) ≤ ((n + 2 : ℕ∞) : WithTop ℕ∞) := by
      rw [WithTop.coe_add]
      exact (show (2 : WithTop ℕ∞) ≤ 1 + 2 by norm_num).trans (add_le_add_left hn_wt 2)
    obtain ⟨u, hu_cd, _, hu_fst, hu_snd⟩ := exists_potential_of_closed_rect hn hI hIc hJ hJc
      hz₀ hy₀ (c₀ := 0) hα (contDiffOn_const.mul hβ) fun p hp ↦ by
        rw [hcompat p hp]; symm; simpa [smul_eq_mul] using partialFst_const_smul (1 / 2 : ℝ) β p
    let P₁ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (u p)
    have hP₁_cd : ContDiffOn ℝ (n + 1 : ℕ∞) P₁ (I ×ˢ J) := hu_cd.exp
    have hP₁_1 := hP₁_cd.of_le hn1_wt
    have hP₁_fst : ∀ p ∈ I ×ˢ J, partialFst P₁ p = α p * P₁ p := fun p hp ↦ by
      rw [partialFst_comp_scalar (Real.hasDerivAt_exp (u p)).differentiableAt
        (hu_cd.differentiableAt_fst hΩ hn1_wt hp), Real.deriv_exp, hu_fst p hp]; ring
    have hP₁_snd : ∀ p ∈ I ×ˢ J, partialSnd P₁ p = (1 / 2) * β p * P₁ p := fun p hp ↦ by
      rw [partialSnd_comp_scalar (Real.hasDerivAt_exp (u p)).differentiableAt
        (hu_cd.differentiableAt_snd hΩ hn1_wt hp), Real.deriv_exp, hu_snd p hp]; ring
    have hclosed2 : ∀ p ∈ I ×ˢ J, partialSnd (fun q ↦ (1 / 2) * β q * P₁ q) p =
        partialFst (fun q ↦ γ q * q.1 * P₁ q) p := fun p hp ↦ by
      have hL : partialSnd (fun q ↦ (1 / 2) * β q * P₁ q) p =
          (1 / 2) * (partialSnd β p + (1 / 2) * β p ^ 2) * P₁ p := by
        rw [show (fun q ↦ (1 / 2) * β q * P₁ q) = fun q ↦ (1 / 2 : ℝ) • (β q * P₁ q) from
            funext fun q ↦ by simp [mul_assoc],
          partialSnd_const_smul, (hβ.of_le hn_wt).partialSnd_mul hP₁_1 hΩ hp,
          hP₁_snd p hp, smul_eq_mul]; ring
      have hR : partialFst (fun q ↦ γ q * q.1 * P₁ q) p =
          (partialFst γ p * p.1 + γ p * (1 + α p * p.1)) * P₁ p := by
        rw [((hγ.of_le hn_wt).mul contDiffOn_fst).partialFst_mul hP₁_1 hΩ hp,
          (hγ.of_le hn_wt).partialFst_mul (contDiffOn_fst : ContDiffOn ℝ 1 Prod.fst (I ×ˢ J))
            hΩ hp, partialFst_fst, hP₁_fst p hp]; ring
      rw [hL, hR, hrel p hp]
    obtain ⟨Q₁, hQ₁_cd, _, hQ₁_fst, hQ₁_snd⟩ := exists_potential_of_closed_rect hn hI hIc hJ hJc
      hz₀ hy₀ (c₀ := 0) ((contDiffOn_const.mul hβ).mul (hP₁_cd.of_le hle_n1))
      ((hγ.mul contDiffOn_fst).mul (hP₁_cd.of_le hle_n1)) hclosed2
    obtain ⟨Φ, hΦ_cd, _, hΦ_fst, hΦ_snd⟩ := exists_potential_of_closed_rect hn1_ge1 hI hIc hJ hJc
      hz₀ hy₀ (c₀ := 0) hP₁_cd hQ₁_cd (fun p hp ↦ by rw [hP₁_snd p hp, hQ₁_fst p hp])
    have hΦ_n2 : ContDiffOn ℝ (n + 2 : ℕ∞) Φ (I ×ˢ J) := by
      have heq : ((n + 1 : ℕ∞) + 1 : ℕ∞) = n + 2 := by simp [add_assoc, one_add_one_eq_two]
      exact heq ▸ hΦ_cd
    have hΦ_2 := hΦ_n2.of_le h2_n2
    have hsol : IsGaugeSystemSol Φ α β γ (I ×ˢ J) := fun p hp ↦ ⟨
      by rw [hΦ_fst p hp]; exact Real.exp_ne_zero (u p),
      by rw [partialFst_congrOn hΩ hp hΦ_fst, hP₁_fst p hp, hΦ_fst p hp],
      by rw [partialSnd_congrOn hΩ hp hΦ_fst, hP₁_snd p hp, hΦ_fst p hp],
      by rw [partialSnd_congrOn hΩ hp hΦ_snd, hQ₁_snd p hp, hΦ_fst p hp]⟩
    exact ⟨Φ, hΦ_n2, fun p hp ↦ by rw [hΦ_fst p hp]; exact Real.exp_pos (u p), hsol,
      fun x t hx hp ↦ TauCeti.eulerLagrange1D_totalTimeDeriv_eq_zero hΩ hΦ_2 hx hp,
      fun x t hx hp ↦ deriv_totalTimeDeriv_eq_of_isGaugeSystemSol hΩ hΦ_2 hsol hx hp⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]
    exact ⟨fun p ↦ p.1, contDiffOn_fst, fun _ h ↦ h.elim, isGaugeSystemSol_empty _ _ _ _,
      fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim⟩

/-! ### 4. Section 2 Special Cases -/

private lemma isOpen_nonempty_nontrivial {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) :
    I.Nontrivial := by
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI x₀ hx₀
  refine ⟨x₀, hx₀, x₀ + r / 2, hball ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
  exact half_lt_self hr

/-! #### 4a. Autonomous Coefficients and Erratum 1b -/

/-- Autonomous necessity: for autonomous coefficients `(α(x), β(x), γ(x))` on a rectangle
`I ×ˢ J` with `I, J` open and `J` nonempty, any `C³` gauge solution forces both the autonomous
compatibility identity and `deriv β q = 0` on `I`. -/
theorem autonomous_coeffRelation_and_deriv_beta_of_isGaugeSystemSol {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (hJne : J.Nonempty) {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 3 Φ (I ×ˢ J)) {α β γ : ℝ → ℝ} (hα : ContDiffOn ℝ 1 α I)
    (hβ : ContDiffOn ℝ 1 β I) (hγ : ContDiffOn ℝ 1 γ I)
    (hsol : IsGaugeSystemSol Φ (fun p ↦ α p.1) (fun p ↦ β p.1) (fun p ↦ γ p.1) (I ×ˢ J))
    {q : ℝ} (hq : q ∈ I) :
    ((1 / 4) * β q ^ 2 = deriv γ q * q + (1 + α q * q) * γ q) ∧ deriv β q = 0 := by
  obtain ⟨t₀, ht₀⟩ := hJne
  have hα' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ α p.1) (I ×ˢ J) := hα.comp contDiffOn_fst fun _ h ↦ h.1
  have hβ' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ β p.1) (I ×ˢ J) := hβ.comp contDiffOn_fst fun _ h ↦ h.1
  have hγ' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ γ p.1) (I ×ˢ J) := hγ.comp contDiffOn_fst fun _ h ↦ h.1
  have hc := coeffRelation_and_crossCompat_of_isGaugeSystemSol (hI.prod hJ) hΦ hα' hβ' hγ'
    hsol (p := (q, t₀)) ⟨hq, ht₀⟩
  simp only [partialFst_comp_fst, partialSnd_comp_fst] at hc
  exact ⟨by linear_combination hc.1, by linear_combination -2 * hc.2⟩

/-- Autonomous insufficient-condition counterexample: the coefficients `α(x) = 0`, `β(x) = 2 * x`,
`γ(x) = (1 / 3) * x ^ 2` satisfy the autonomous compatibility equation everywhere on `ℝ`, yet on
any nonempty open rectangle `I ×ˢ J` admit no `C³` gauge solution. -/
theorem erratum_autonomous_relation1_insufficient_witness {I J : Set ℝ} (hI : IsOpen I)
    (hJ : IsOpen J) (hne : (I ×ˢ J).Nonempty) :
    (∀ q : ℝ, (1 / 4) * (2 * q) ^ 2 =
      deriv (fun x ↦ (1 / 3 : ℝ) * x ^ 2) q * q + (1 + (0 : ℝ) * q) * ((1 / 3 : ℝ) * q ^ 2)) ∧
      ¬ ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 3 Φ (I ×ˢ J) ∧
        IsGaugeSystemSol Φ 0 (fun p ↦ 2 * p.1) (fun p ↦ (1 / 3) * p.1 ^ 2) (I ×ˢ J) := by
  refine ⟨fun q ↦ ?_, ?_⟩
  · rw [(((hasDerivAt_pow 2 q).const_mul (1 / 3 : ℝ)).congr_deriv (by ring) :
      HasDerivAt (fun x : ℝ ↦ (1 / 3 : ℝ) * x ^ 2) ((2 / 3 : ℝ) * q) q).deriv]; ring
  · rintro ⟨Φ, hΦ, hsol⟩; obtain ⟨⟨q₀, t₀⟩, hq₀, ht₀⟩ := hne
    have hβ1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ 2 * x) I := (contDiff_const.mul contDiff_id).contDiffOn
    have hγ1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ (1 / 3 : ℝ) * x ^ 2) I :=
      (contDiff_const.mul (contDiff_id.pow 2)).contDiffOn
    have hdb := (autonomous_coeffRelation_and_deriv_beta_of_isGaugeSystemSol hI hJ ⟨t₀, ht₀⟩ hΦ
      contDiffOn_const hβ1 hγ1 hsol hq₀).2
    rw [deriv_linear] at hdb; norm_num at hdb

/-- Repaired autonomous sufficiency on an open convex rectangle `I ×ˢ J`: when `β` is constant `β₀`
and `(1 / 4) * β₀ ^ 2 = deriv γ q * q + (1 + α q * q) * γ q` holds on `I`, a `C^(n + 2)` gauge
solution exists on `I ×ˢ J`. -/
theorem exists_gaugeSystemSol_of_autonomous {n : ℕ∞} (hn : 1 ≤ n) {I J : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J) {α γ : ℝ → ℝ}
    (hα : ContDiffOn ℝ n α I) (hγ : ContDiffOn ℝ n γ I) (β₀ : ℝ)
    (hrel : ∀ q ∈ I, (1 / 4) * β₀ ^ 2 = deriv γ q * q + (1 + α q * q) * γ q) :
    ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ (n + 2 : ℕ∞) Φ (I ×ˢ J) ∧
      (∀ p ∈ I ×ˢ J, 0 < partialFst Φ p) ∧
      IsGaugeSystemSol Φ (fun p ↦ α p.1) (fun _ ↦ β₀) (fun p ↦ γ p.1) (I ×ˢ J) := by
  have hα' : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ α p.1) (I ×ˢ J) := hα.comp contDiffOn_fst fun _ h ↦ h.1
  have hγ' : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ γ p.1) (I ×ˢ J) := hγ.comp contDiffOn_fst fun _ h ↦ h.1
  obtain ⟨Φ, hΦ, hpos, hsol, _, _⟩ := exists_gaugeSystemSol_of_coeffRelation_and_crossCompat hn hI
    hIc hJ hJc hα' contDiffOn_const hγ'
    (fun p hp ↦ by
      simp only [partialSnd_const, partialFst_comp_fst]; linear_combination hrel p.1 hp.1)
    (fun p _ ↦ by simp)
  exact ⟨Φ, hΦ, hpos, hsol⟩

/-! #### 4b. Time-Only and Constant Coefficients -/

/-- Time-only compatibility reduction: on `I ×ˢ J` where `I` contains two distinct points, if the
compatibility relation holds on `I ×ˢ J` for time-only coefficients `(α(t), β(t), γ(t))` and
`γ t ≠ 0`, then `α t = 0` and `(1 / 2) * (deriv β t + (1 / 2) * β t ^ 2) = γ t`. -/
theorem timeOnly_coeffRelation_of_relation {I J : Set ℝ} (hIne : I.Nontrivial)
    {α β γ : ℝ → ℝ} {t : ℝ} (ht : t ∈ J)
    (hrel : ∀ p ∈ I ×ˢ J,
      (1 / 2) * (partialSnd (fun q ↦ β q.2) p + (1 / 2) * β p.2 ^ 2) =
        partialFst (fun q ↦ γ q.2) p * p.1 + γ p.2 * (1 + α p.2 * p.1))
    (hγ : γ t ≠ 0) :
    α t = 0 ∧ (1 / 2) * (deriv β t + (1 / 2) * β t ^ 2) = γ t := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hIne
  have h1 := hrel (x₁, t) ⟨hx₁, ht⟩; have h2 := hrel (x₂, t) ⟨hx₂, ht⟩
  simp only [partialSnd_comp_snd, partialFst_comp_snd, zero_mul, zero_add] at h1 h2
  have hα : α t = 0 := by
    rcases mul_eq_zero.mp (by linear_combination h2 - h1 : γ t * α t * (x₁ - x₂) = 0) with hga | hx
    · exact (mul_eq_zero.mp hga).resolve_left hγ
    · exact absurd (sub_eq_zero.mp hx) hne
  refine ⟨hα, ?_⟩; rw [hα, zero_mul, add_zero, mul_one] at h1; exact h1

/-- Gauge-solution corollary for time-only coefficients on an open rectangle `I ×ˢ J` with `I`
nonempty. -/
theorem timeOnly_coeffRelation_of_isGaugeSystemSol {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hIne : I.Nonempty) {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (I ×ˢ J)) {α β γ : ℝ → ℝ}
    (hα : ContDiffOn ℝ 1 α J) (hβ : ContDiffOn ℝ 1 β J) (hγ : ContDiffOn ℝ 1 γ J)
    (hsol : IsGaugeSystemSol Φ (fun p ↦ α p.2) (fun p ↦ β p.2) (fun p ↦ γ p.2) (I ×ˢ J))
    {t : ℝ} (ht : t ∈ J) (hγt : γ t ≠ 0) :
    α t = 0 ∧ (1 / 2) * (deriv β t + (1 / 2) * β t ^ 2) = γ t :=
  timeOnly_coeffRelation_of_relation (isOpen_nonempty_nontrivial hI hIne) ht
    (fun _ hp ↦ (coeffRelation_and_crossCompat_of_isGaugeSystemSol (hI.prod hJ) hΦ
      (hα.comp contDiffOn_snd fun _ h ↦ h.2 : ContDiffOn ℝ 1 (fun p ↦ α p.2) (I ×ˢ J))
      (hβ.comp contDiffOn_snd fun _ h ↦ h.2 : ContDiffOn ℝ 1 (fun p ↦ β p.2) (I ×ˢ J))
      (hγ.comp contDiffOn_snd fun _ h ↦ h.2 : ContDiffOn ℝ 1 (fun p ↦ γ p.2) (I ×ˢ J))
      hsol hp).1) hγt

/-- Time-only sufficiency on an open convex rectangle `I ×ˢ J`: when `α = 0` and
`(1 / 2) * (deriv β t + (1 / 2) * β t ^ 2) = γ t` on `J`, a `C^(n + 2)` gauge solution exists. -/
theorem exists_gaugeSystemSol_of_timeOnly {n : ℕ∞} (hn : 1 ≤ n) {I J : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J) {β γ : ℝ → ℝ}
    (hβ : ContDiffOn ℝ n β J) (hγ : ContDiffOn ℝ n γ J)
    (hrel : ∀ t ∈ J, (1 / 2) * (deriv β t + (1 / 2) * β t ^ 2) = γ t) :
    ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ (n + 2 : ℕ∞) Φ (I ×ˢ J) ∧
      (∀ p ∈ I ×ˢ J, 0 < partialFst Φ p) ∧
      IsGaugeSystemSol Φ 0 (fun p ↦ β p.2) (fun p ↦ γ p.2) (I ×ˢ J) := by
  have hβ' : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ β p.2) (I ×ˢ J) := hβ.comp contDiffOn_snd fun _ h ↦ h.2
  have hγ' : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ γ p.2) (I ×ˢ J) := hγ.comp contDiffOn_snd fun _ h ↦ h.2
  obtain ⟨Φ, hΦ, hpos, hsol, _, _⟩ := exists_gaugeSystemSol_of_coeffRelation_and_crossCompat hn hI
    hIc hJ hJc (α := fun _ ↦ (0 : ℝ)) contDiffOn_const hβ' hγ'
    (fun p hp ↦ by
      simp only [partialSnd_comp_snd, partialFst_comp_snd, zero_mul, zero_add, add_zero, mul_one]
      exact hrel p.2 hp.2)
    (fun p _ ↦ by simp)
  exact ⟨Φ, hΦ, hpos, hsol⟩

/-- Constant-coefficient necessity on a nonempty open rectangle `I ×ˢ J`: any `C³` gauge solution
for constants `(α₀, β₀, γ₀)` forces `γ₀ ≠ 0 → α₀ = 0` and `β₀ ^ 2 = 4 * γ₀`. -/
theorem constCoeff_relation_of_isGaugeSystemSol {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hne : (I ×ˢ J).Nonempty) {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (I ×ˢ J))
    {α₀ β₀ γ₀ : ℝ}
    (hsol : IsGaugeSystemSol Φ (fun _ ↦ α₀) (fun _ ↦ β₀) (fun _ ↦ γ₀) (I ×ˢ J)) :
    (γ₀ ≠ 0 → α₀ = 0) ∧ β₀ ^ 2 = 4 * γ₀ := by
  obtain ⟨⟨x₀, t₀⟩, hx₀, ht₀⟩ := hne
  have hrel : ∀ p ∈ I ×ˢ J, (1 / 2) * (partialSnd (fun _ ↦ β₀) p + (1 / 2) * β₀ ^ 2) =
      partialFst (fun _ ↦ γ₀) p * p.1 + γ₀ * (1 + α₀ * p.1) := fun _ hp ↦
    (coeffRelation_and_crossCompat_of_isGaugeSystemSol (hI.prod hJ) hΦ contDiffOn_const
      contDiffOn_const contDiffOn_const hsol hp).1
  by_cases hγ : γ₀ = 0
  · have h0 := hrel (x₀, t₀) ⟨hx₀, ht₀⟩
    simp only [partialSnd_const, partialFst_const, zero_add, zero_mul, hγ] at h0
    rw [hγ]; exact ⟨fun h ↦ absurd rfl h, by linear_combination 4 * h0⟩
  · have ht := timeOnly_coeffRelation_of_relation (isOpen_nonempty_nontrivial hI ⟨x₀, hx₀⟩) ht₀
      (α := fun _ ↦ α₀) (β := fun _ ↦ β₀) (γ := fun _ ↦ γ₀) hrel hγ
    refine ⟨fun _ ↦ ht.1, ?_⟩
    have h0 : (1 / 2) * (0 + (1 / 2) * β₀ ^ 2) = γ₀ := by simpa using ht.2
    linear_combination 4 * h0

/-- Explicit global `C^∞` gauge solution `Φ(x, t) = Real.exp ((β₀ / 2) * t) * x` for compatible
constant coefficients `(0, β₀, γ₀)` with `β₀ ^ 2 = 4 * γ₀`. -/
theorem constCoeff_gauge_satisfies {β₀ γ₀ : ℝ} (hrel : β₀ ^ 2 = 4 * γ₀) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp ((β₀ / 2) * p.2) * p.1) ∧
      IsGaugeSystemSol (fun p : ℝ × ℝ ↦ Real.exp ((β₀ / 2) * p.2) * p.1)
        0 (fun _ ↦ β₀) (fun _ ↦ γ₀) Set.univ := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦ Real.exp ((β₀ / 2) * p.2) * p.1
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ (β₀ / 2) * s) (β₀ / 2) t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul (β₀ / 2)
  have hfst : partialFst Φ = fun p ↦ Real.exp ((β₀ / 2) * p.2) := funext fun ⟨x, t⟩ ↦ by
    rw [partialFst_def]; exact deriv_linear (Real.exp ((β₀ / 2) * t)) x
  have hsnd : partialSnd Φ = fun p ↦ (β₀ / 2) * Real.exp ((β₀ / 2) * p.2) * p.1 := funext
    fun ⟨x, t⟩ ↦ (by simpa [mul_comm, mul_left_comm, mul_assoc] using (h1 t).exp.mul_const x :
      HasDerivAt (fun s ↦ Real.exp ((β₀ / 2) * s) * x)
        ((β₀ / 2) * Real.exp ((β₀ / 2) * t) * x) t).deriv
  refine ⟨(contDiff_const.mul contDiff_snd).exp.mul contDiff_fst, fun ⟨x, t⟩ _ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hfst]; exact Real.exp_ne_zero _
  · rw [hfst]; simpa using partialFst_comp_snd (fun s ↦ Real.exp ((β₀ / 2) * s)) (x, t)
  · rw [hfst, partialSnd_def, (by simpa [mul_comm] using (h1 t).exp :
      HasDerivAt (fun s ↦ Real.exp ((β₀ / 2) * s)) ((β₀ / 2) * Real.exp ((β₀ / 2) * t)) t).deriv]
    ring
  · rw [hsnd, hfst, partialSnd_def]
    have hd : HasDerivAt (fun s ↦ (β₀ / 2) * Real.exp ((β₀ / 2) * s) * x)
        ((β₀ / 2) ^ 2 * Real.exp ((β₀ / 2) * t) * x) t := by
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using
        (((h1 t).exp).const_mul (β₀ / 2)).mul_const x
    rw [hd.deriv, show (β₀ / 2) ^ 2 = γ₀ by linear_combination hrel / 4]; ring

/-! #### 4c. Time-Only Damping Riccati and Erratum 2 -/

/-- Specialization of the time-only compatibility ODE when `α = 0` and `γ = 0`. -/
theorem riccati_ode_of_timeOnly {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hIne : I.Nonempty) {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (I ×ˢ J)) {β : ℝ → ℝ}
    (hβ : ContDiffOn ℝ 1 β J)
    (hsol : IsGaugeSystemSol Φ 0 (fun p ↦ β p.2) 0 (I ×ˢ J)) {t : ℝ} (ht : t ∈ J) :
    deriv β t + (1 / 2) * β t ^ 2 = 0 := by
  obtain ⟨x₀, hx₀⟩ := hIne
  have hβ' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ β p.2) (I ×ˢ J) := hβ.comp contDiffOn_snd fun _ h ↦ h.2
  have hsol' : IsGaugeSystemSol Φ (fun _ ↦ (0 : ℝ)) (fun p ↦ β p.2) (fun _ ↦ (0 : ℝ)) (I ×ˢ J) :=
    hsol
  have hc := (coeffRelation_and_crossCompat_of_isGaugeSystemSol (hI.prod hJ) hΦ
    contDiffOn_const hβ' contDiffOn_const hsol' (p := (x₀, t)) ⟨hx₀, ht⟩).1
  simp only [partialSnd_comp_snd, partialFst_const, zero_mul, add_zero] at hc
  linear_combination 2 * hc

/-- Counterexample for the squared-denominator Riccati ansatz: the function
`β(t) = 2 / (c₁ + t) ^ 2` fails the Riccati ODE `deriv β t + (1 / 2) * β t ^ 2 = 0` whenever
`c₁ + t ≠ 0` and `c₁ + t ≠ 1 / 2`. -/
theorem erratum_solBeta_sq_fails {c₁ t : ℝ} (h1 : c₁ + t ≠ 0) (h2 : c₁ + t ≠ 1 / 2) :
    deriv (fun s ↦ 2 / (c₁ + s) ^ 2) t + (1 / 2) * (2 / (c₁ + t) ^ 2) ^ 2 ≠ 0 := by
  have hsq : HasDerivAt (fun s ↦ (c₁ + s) ^ 2) (2 * (c₁ + t)) t := by
    simpa [pow_one] using ((hasDerivAt_id t).const_add c₁).fun_pow 2
  have hd : HasDerivAt (fun s ↦ 2 / (c₁ + s) ^ 2)
      (-(2 * (2 * (c₁ + t))) / ((c₁ + t) ^ 2) ^ 2) t := by
    simpa using (hasDerivAt_const t (2 : ℝ)).fun_div hsq (pow_ne_zero 2 h1)
  rw [hd.deriv, show -(2 * (2 * (c₁ + t))) / ((c₁ + t) ^ 2) ^ 2 + (1 / 2) * (2 / (c₁ + t) ^ 2) ^ 2 =
      2 * (1 - 2 * (c₁ + t)) / (c₁ + t) ^ 4 by field_simp; ring]
  exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr fun h ↦ h2 (by linarith)))
    (pow_ne_zero 4 h1)

/-- Concrete numeric counterexample for the squared-denominator Riccati ansatz at `c₁ = 0, t = 1`,
yielding residual `-2 ≠ 0`. -/
theorem erratum_solBeta_sq_numeric_witness :
    deriv (fun s : ℝ ↦ 2 / (0 + s) ^ 2) 1 + (1 / 2) * (2 / (0 + 1 : ℝ) ^ 2) ^ 2 = -2 ∧
      (-2 : ℝ) ≠ 0 := by
  have hsq : HasDerivAt (fun s : ℝ ↦ (0 + s) ^ 2) 2 1 := by
    simpa [pow_one] using ((hasDerivAt_id (1 : ℝ)).const_add 0).fun_pow 2
  have hd : HasDerivAt (fun s : ℝ ↦ 2 / (0 + s) ^ 2) (-4) 1 := by
    simpa using ((hasDerivAt_const (1 : ℝ) (2 : ℝ)).fun_div hsq (by norm_num)).congr_deriv
      (by norm_num)
  refine ⟨?_, by norm_num⟩; rw [hd.deriv]; norm_num

/-- Repaired Riccati solution: `β(t) = 2 / (c₁ + t)` satisfies `deriv β t + (1 / 2) * β t ^ 2 = 0`
whenever `c₁ + t ≠ 0`. -/
theorem repaired_solBeta_satisfies {c₁ t : ℝ} (ht : c₁ + t ≠ 0) :
    deriv (fun s ↦ 2 / (c₁ + s)) t + (1 / 2) * (2 / (c₁ + t)) ^ 2 = 0 := by
  have hd : HasDerivAt (fun s ↦ 2 / (c₁ + s)) (-2 / (c₁ + t) ^ 2) t := by
    simpa [neg_div] using (hasDerivAt_const t (2 : ℝ)).fun_div ((hasDerivAt_id t).const_add c₁) ht
  rw [hd.deriv]; field_simp; ring

/-- Uniqueness of the repaired Riccati solution: any nonvanishing differentiable solution `β` of
`deriv β t + (1 / 2) * β t ^ 2 = 0` on an open convex set `J` has the form `β t = 2 / (c₁ + t)`
for some constant `c₁` with `c₁ + t ≠ 0` on `J`. -/
theorem eq_repaired_solBeta_of_ode {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) {β : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ β J) (hne : ∀ t ∈ J, β t ≠ 0)
    (hode : ∀ t ∈ J, deriv β t + (1 / 2) * β t ^ 2 = 0) :
    ∃ c₁ : ℝ, ∀ t ∈ J, c₁ + t ≠ 0 ∧ β t = 2 / (c₁ + t) := by
  by_cases hJne : J.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hJne; let g : ℝ → ℝ := fun t ↦ 2 / β t - t
    have hg_diff : DifferentiableOn ℝ g J :=
      (differentiableOn_const (2 : ℝ)).fun_div hdiff hne |>.sub differentiableOn_id
    have hg_deriv : EqOn (deriv g) 0 J := fun t ht ↦ by
      have hdt := (hdiff.differentiableAt (hJ.mem_nhds ht)).hasDerivAt
      have hdg : HasDerivAt g (-(2 * deriv β t) / β t ^ 2 - 1) t := by
        simpa [g] using
          ((hasDerivAt_const t (2 : ℝ)).fun_div hdt (hne t ht)).fun_sub (hasDerivAt_id t)
      rw [Pi.zero_apply, hdg.deriv]
      have hbt := hne t ht; have hode_t := hode t ht
      field_simp; linear_combination -2 * hode_t
    refine ⟨2 / β t₀ - t₀, fun t ht ↦ ?_⟩
    have hconst := hJ.is_const_of_deriv_eq_zero hJc.isPreconnected hg_diff hg_deriv ht ht₀
    have hsum : (2 / β t₀ - t₀) + t = 2 / β t := by dsimp only [g] at hconst; linarith
    have hbt := hne t ht
    refine ⟨by rw [hsum]; exact div_ne_zero two_ne_zero hbt, ?_⟩; rw [hsum]; field_simp
  · rw [Set.not_nonempty_iff_eq_empty] at hJne; exact ⟨0, fun t ht ↦ (hJne ▸ ht).elim⟩

/-- Explicit gauge verification for the repaired Riccati coefficient: `Φ(x, t) = (c₁ + t) * x`
is `C^∞` and satisfies `IsGaugeSystemSol` for `(0, 2 / (c₁ + t), 0)` on `{(x, t) | c₁ + t ≠ 0}`. -/
theorem solBeta_gauge_satisfies (c₁ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (c₁ + p.2) * p.1) ∧
      IsGaugeSystemSol (fun p : ℝ × ℝ ↦ (c₁ + p.2) * p.1) 0 (fun p ↦ 2 / (c₁ + p.2)) 0
        {p : ℝ × ℝ | c₁ + p.2 ≠ 0} := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦ (c₁ + p.2) * p.1
  have hfst : partialFst Φ = fun p ↦ c₁ + p.2 := funext fun ⟨x, t⟩ ↦ by
    rw [partialFst_def]; exact deriv_linear (c₁ + t) x
  have hsnd : partialSnd Φ = fun p ↦ p.1 := funext fun ⟨x, t⟩ ↦
    (by simpa using ((hasDerivAt_id t).const_add c₁).mul_const x :
      HasDerivAt (fun s ↦ (c₁ + s) * x) x t).deriv
  refine ⟨(contDiff_const.add contDiff_snd).mul contDiff_fst, ?_⟩
  rw [isGaugeSystemSol_iff]; rintro ⟨x, t⟩ ht; have ht' : c₁ + t ≠ 0 := ht
  refine ⟨by rw [hfst]; exact ht', by rw [hfst]; simp, ?_, by rw [hsnd]; simp⟩
  rw [hfst, partialSnd_def, show (fun y : ℝ ↦ c₁ + y) = fun s ↦ c₁ + 1 * s + 0 from
    funext fun s ↦ by ring, deriv_add_linear_add]; field_simp

/-! #### 4d. Law of Inertia -/

/-- Gauge function `Φ(x, t) = c₁ * x + c₂ * t + c₃` for the law of inertia. -/
def inertiaGauge (c₁ c₂ c₃ : ℝ) (p : ℝ × ℝ) : ℝ := c₁ * p.1 + c₂ * p.2 + c₃

/-- Null Lagrangian `L(v, x, t) = c₁ * v + c₂` for the law of inertia. -/
def inertiaNullLagrangian (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := c₁ * p.1 + c₂

/-- Definitional unfolding of `inertiaGauge`. -/
theorem inertiaGauge_def (c₁ c₂ c₃ : ℝ) (p : ℝ × ℝ) :
    inertiaGauge c₁ c₂ c₃ p = c₁ * p.1 + c₂ * p.2 + c₃ := rfl

/-- Definitional unfolding of `inertiaNullLagrangian`. -/
theorem inertiaNullLagrangian_def (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    inertiaNullLagrangian c₁ c₂ p = c₁ * p.1 + c₂ := rfl

@[simp] theorem partialFst_inertiaGauge (c₁ c₂ c₃ : ℝ) (p : ℝ × ℝ) :
    partialFst (inertiaGauge c₁ c₂ c₃) p = c₁ := by
  rw [partialFst_def]; simp [inertiaGauge_def, add_assoc, deriv_linear_add]

@[simp] theorem partialSnd_inertiaGauge (c₁ c₂ c₃ : ℝ) (p : ℝ × ℝ) :
    partialSnd (inertiaGauge c₁ c₂ c₃) p = c₂ := by
  rw [partialSnd_def]; exact deriv_add_linear_add (c₁ * p.1) c₂ c₃ p.2

@[simp] theorem totalTimeDeriv_inertiaGauge (c₁ c₂ c₃ v x t : ℝ) :
    TauCeti.totalTimeDeriv (inertiaGauge c₁ c₂ c₃) v x t =
      inertiaNullLagrangian c₁ c₂ (v, x, t) := by
  simp [TauCeti.totalTimeDeriv_def, inertiaNullLagrangian_def]

@[simp] theorem inertiaNullLagrangian_zero (p : ℝ × ℝ × ℝ) : inertiaNullLagrangian 0 0 p = 0 := by
  simp [inertiaNullLagrangian_def]

/-- `inertiaGauge c₁ c₂ c₃` is globally `C^∞` and solves `IsGaugeSystemSol` for `(0, 0, 0)` on
`Set.univ` whenever `c₁ ≠ 0`. -/
theorem inertiaGauge_isGaugeSystemSol {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ c₃ : ℝ) :
    ContDiff ℝ ∞ (inertiaGauge c₁ c₂ c₃) ∧
      IsGaugeSystemSol (inertiaGauge c₁ c₂ c₃) 0 0 0 Set.univ := by
  have hfst : partialFst (inertiaGauge c₁ c₂ c₃) = fun _ ↦ c₁ :=
    funext (partialFst_inertiaGauge c₁ c₂ c₃)
  have hsnd : partialSnd (inertiaGauge c₁ c₂ c₃) = fun _ ↦ c₂ :=
    funext (partialSnd_inertiaGauge c₁ c₂ c₃)
  refine ⟨((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).add
    contDiff_const, fun p _ ↦ ⟨by simpa using hc₁, by rw [hfst]; simp,
      by rw [hfst]; simp, by rw [hsnd]; simp⟩⟩

/-- `inertiaNullLagrangian c₁ c₂` identically annihilates `eulerLagrange1D`. -/
theorem eulerLagrange1D_inertiaNullLagrangian_eq_zero (c₁ c₂ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    TauCeti.eulerLagrange1D (inertiaNullLagrangian c₁ c₂) x t = 0 := by
  have hm : TauCeti.lagrangianMomentum (inertiaNullLagrangian c₁ c₂) x = fun _ ↦ c₁ := funext
    fun s ↦ by
      rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
      exact deriv_linear_add c₁ c₂ (deriv x s)
  have hp : TauCeti.lagrangianPosDeriv (inertiaNullLagrangian c₁ c₂) (deriv x t) (x t) t = 0 := by
    simp [TauCeti.lagrangianPosDeriv_def, inertiaNullLagrangian_def]
  rw [TauCeti.eulerLagrange1D_def, hm, hp]; simp

/-- For `c₁ ≠ 0` and `x` `C²` at `t`, the total derivative of `inertiaNullLagrangian c₁ c₂`
vanishes at `t` iff `deriv (deriv x) t = 0` (the law of inertia). -/
theorem deriv_inertiaNullLagrangian_eq_zero_iff {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ : ℝ)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) :
    deriv (fun s ↦ inertiaNullLagrangian c₁ c₂ (deriv x s, x s, s)) t = 0 ↔
      deriv (deriv x) t = 0 := by
  have hd2 := ((hx.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hd : HasDerivAt (fun s ↦ inertiaNullLagrangian c₁ c₂ (deriv x s, x s, s))
      (c₁ * deriv (deriv x) t) t := by
    simpa [inertiaNullLagrangian_def] using (hd2.const_mul c₁).add_const c₂
  rw [hd.deriv, mul_eq_zero]; simp [hc₁]

/-! #### 4e. Second Law of Dynamics -/

/-- When `α = 0` and `β = 0`, the compatibility relation reduces to
`partialFst γ p * p.1 + γ p = 0`. -/
theorem secondLaw_coeffRelation_eq (γ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    ((1 / 2) * (partialSnd (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p + (1 / 2) * (0 : ℝ) ^ 2) =
      partialFst γ p * p.1 + γ p * (1 + (0 : ℝ) * p.1)) ↔
      partialFst γ p * p.1 + γ p = 0 := by simp [partialSnd_const, eq_comm]

/-- The function `γ(x, t) = f₀(t) / x` solves `partialFst γ (x, t) * x + γ(x, t) = 0` on
`{p : ℝ × ℝ | p.1 ≠ 0}`. -/
theorem secondLaw_coeff_sol_satisfies (f₀ : ℝ → ℝ) {x t : ℝ} (hx : x ≠ 0) :
    partialFst (fun p : ℝ × ℝ ↦ f₀ p.2 / p.1) (x, t) * x + f₀ t / x = 0 := by
  have hd : HasDerivAt (fun q : ℝ ↦ f₀ t / q) (-f₀ t / x ^ 2) x := by
    simpa [neg_div] using (hasDerivAt_const x (f₀ t)).fun_div (hasDerivAt_id x) hx
  rw [partialFst_def, hd.deriv]; field_simp; ring

/-- Uniqueness on an open convex interval in `{x ≠ 0}`: any differentiable solution `γ` of
`partialFst γ (x, t) * x + γ(x, t) = 0` on `I ×ˢ J` (`∀ x ∈ I, x ≠ 0`) has the form
`γ(x, t) = f₀(t) / x` for some `f₀ : ℝ → ℝ`. -/
theorem eq_div_of_secondLaw_coeffRelation {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hIne : ∀ x ∈ I, x ≠ 0) {γ : ℝ × ℝ → ℝ}
    (hdiff : ∀ t ∈ J, DifferentiableOn ℝ (fun x ↦ γ (x, t)) I)
    (hrel : ∀ p ∈ I ×ˢ J, partialFst γ p * p.1 + γ p = 0) :
    ∃ f₀ : ℝ → ℝ, ∀ p ∈ I ×ˢ J, γ p = f₀ p.2 / p.1 := by
  by_cases hne : I.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨fun t ↦ x₀ * γ (x₀, t), fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_⟩
    let g : ℝ → ℝ := fun q ↦ q * γ (q, t)
    have hg_diff : DifferentiableOn ℝ g I := differentiableOn_id.mul (hdiff t ht)
    have hg_deriv : EqOn (deriv g) 0 I := fun q hq ↦ by
      have hdq := ((hdiff t ht).differentiableAt (hI.mem_nhds hq)).hasDerivAt
      have hdg : HasDerivAt g (1 * γ (q, t) + q * partialFst γ (q, t)) q :=
        (hasDerivAt_id q).fun_mul hdq
      rw [Pi.zero_apply, hdg.deriv]; linarith [hrel (q, t) ⟨hq, ht⟩]
    have hconst := hI.is_const_of_deriv_eq_zero hIc.isPreconnected hg_diff hg_deriv hx hx₀
    exact eq_div_of_mul_eq (hIne x hx) (by dsimp only [g] at hconst; linarith)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨fun _ ↦ 0, fun p hp ↦ (hne ▸ hp.1).elim⟩

/-- Gauge function `Φ(x, t) = c₁ * x + c₁ * ∫ tb in t₀..t, ∫ tt in t₀..tb, f₀ tt` for the
second law of dynamics. -/
noncomputable def secondLawGauge (t₀ : ℝ) (f₀ : ℝ → ℝ) (c₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  c₁ * p.1 + c₁ * ∫ tb in t₀..p.2, ∫ tt in t₀..tb, f₀ tt

/-- Null Lagrangian `L(v, x, t) = c₁ * v + c₁ * ∫ tt in t₀..t, f₀ tt` for the second law of
dynamics. -/
noncomputable def secondLawNullLagrangian (t₀ : ℝ) (f₀ : ℝ → ℝ) (c₁ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  c₁ * p.1 + c₁ * ∫ tt in t₀..p.2.2, f₀ tt

/-- Definitional unfolding of `secondLawGauge`. -/
theorem secondLawGauge_def (t₀ : ℝ) (f₀ : ℝ → ℝ) (c₁ : ℝ) (p : ℝ × ℝ) :
    secondLawGauge t₀ f₀ c₁ p = c₁ * p.1 + c₁ * ∫ tb in t₀..p.2, ∫ tt in t₀..tb, f₀ tt := rfl

/-- Definitional unfolding of `secondLawNullLagrangian`. -/
theorem secondLawNullLagrangian_def (t₀ : ℝ) (f₀ : ℝ → ℝ) (c₁ : ℝ) (p : ℝ × ℝ × ℝ) :
    secondLawNullLagrangian t₀ f₀ c₁ p = c₁ * p.1 + c₁ * ∫ tt in t₀..p.2.2, f₀ tt := rfl

@[simp] theorem secondLawGauge_base (t₀ : ℝ) (f₀ : ℝ → ℝ) (c₁ x : ℝ) :
    secondLawGauge t₀ f₀ c₁ (x, t₀) = c₁ * x := by simp [secondLawGauge_def]

@[simp] theorem partialFst_secondLawGauge (t₀ : ℝ) (f₀ : ℝ → ℝ) (c₁ : ℝ) (p : ℝ × ℝ) :
    partialFst (secondLawGauge t₀ f₀ c₁) p = c₁ := by
  rw [partialFst_def]
  exact deriv_linear_add c₁ (c₁ * ∫ tb in t₀..p.2, ∫ tt in t₀..tb, f₀ tt) p.1

@[simp] theorem secondLawNullLagrangian_base (t₀ : ℝ) (f₀ : ℝ → ℝ) (c₁ v x : ℝ) :
    secondLawNullLagrangian t₀ f₀ c₁ (v, x, t₀) = c₁ * v := by simp [secondLawNullLagrangian_def]

/-- When `f₀` is continuous and `c₁ ≠ 0`, `secondLawGauge t₀ f₀ c₁` solves `IsGaugeSystemSol` for
`(0, 0, fun p ↦ f₀ p.2 / p.1)` on `{p : ℝ × ℝ | p.1 ≠ 0}`, and its total time derivative equals
`secondLawNullLagrangian t₀ f₀ c₁`. -/
theorem secondLawGauge_isGaugeSystemSol (t₀ : ℝ) {f₀ : ℝ → ℝ} (hf₀ : Continuous f₀) {c₁ : ℝ}
    (hc₁ : c₁ ≠ 0) :
    (∀ v x t : ℝ, TauCeti.totalTimeDeriv (secondLawGauge t₀ f₀ c₁) v x t =
      secondLawNullLagrangian t₀ f₀ c₁ (v, x, t)) ∧
    IsGaugeSystemSol (secondLawGauge t₀ f₀ c₁) 0 0 (fun p ↦ f₀ p.2 / p.1)
      {p : ℝ × ℝ | p.1 ≠ 0} := by
  let F₁ : ℝ → ℝ := fun tb ↦ ∫ tt in t₀..tb, f₀ tt
  have hF₁_deriv := hasDerivAt_integral_continuous t₀ hf₀
  have hF₂_deriv := hasDerivAt_integral_continuous t₀
    (continuous_iff_continuousAt.mpr fun t ↦ (hF₁_deriv t).continuousAt)
  have hsnd_eq : partialSnd (secondLawGauge t₀ f₀ c₁) = fun p ↦ c₁ * F₁ p.2 := funext fun ⟨x, t⟩ ↦
    (by simpa using ((hF₂_deriv t).const_mul c₁).const_add (c₁ * x) :
      HasDerivAt (fun s ↦ c₁ * x + c₁ * ∫ tb in t₀..s, F₁ tb) (c₁ * F₁ t) t).deriv
  refine ⟨fun v x t ↦ ?_, fun ⟨x, t⟩ hx ↦ ?_⟩
  · rw [TauCeti.totalTimeDeriv_def, partialFst_secondLawGauge, hsnd_eq, secondLawNullLagrangian_def]
  · have hx' : x ≠ 0 := hx
    have hfst : partialFst (secondLawGauge t₀ f₀ c₁) = fun _ ↦ c₁ :=
      funext (partialFst_secondLawGauge t₀ f₀ c₁)
    refine ⟨by simpa using hc₁, by rw [hfst]; simp, by rw [hfst]; simp, ?_⟩
    rw [hsnd_eq, partialFst_secondLawGauge, partialSnd_def, ((hF₁_deriv t).const_mul c₁).deriv]
    field_simp

/-- `secondLawNullLagrangian t₀ f₀ c₁` identically annihilates `eulerLagrange1D`. -/
theorem eulerLagrange1D_secondLawNullLagrangian_eq_zero (t₀ : ℝ) (f₀ : ℝ → ℝ) (c₁ : ℝ)
    (x : ℝ → ℝ) (t : ℝ) :
    TauCeti.eulerLagrange1D (secondLawNullLagrangian t₀ f₀ c₁) x t = 0 := by
  have hm : TauCeti.lagrangianMomentum (secondLawNullLagrangian t₀ f₀ c₁) x = fun _ ↦ c₁ :=
    funext fun s ↦ by
      rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
      exact deriv_linear_add c₁ (c₁ * ∫ tt in t₀..s, f₀ tt) (deriv x s)
  have hp : TauCeti.lagrangianPosDeriv (secondLawNullLagrangian t₀ f₀ c₁)
      (deriv x t) (x t) t = 0 := by
    simp [TauCeti.lagrangianPosDeriv_def, secondLawNullLagrangian_def]
  rw [TauCeti.eulerLagrange1D_def, hm, hp]; simp

/-- For continuous `f₀`, `c₁ ≠ 0`, and `x` `C²` at `t`, the total time derivative of
`secondLawNullLagrangian t₀ f₀ c₁` vanishes at `t` iff `deriv (deriv x) t = -f₀ t`. -/
theorem deriv_secondLawNullLagrangian_eq_zero_iff (t₀ : ℝ) {f₀ : ℝ → ℝ} (hf₀ : Continuous f₀)
    {c₁ : ℝ} (hc₁ : c₁ ≠ 0) {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) :
    deriv (fun s ↦ secondLawNullLagrangian t₀ f₀ c₁ (deriv x s, x s, s)) t = 0 ↔
      deriv (deriv x) t = -f₀ t := by
  have hd2 := ((hx.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hd : HasDerivAt (fun s ↦ secondLawNullLagrangian t₀ f₀ c₁ (deriv x s, x s, s))
      (c₁ * (deriv (deriv x) t + f₀ t)) t :=
    ((hd2.const_mul c₁).fun_add
      ((hasDerivAt_integral_continuous t₀ hf₀ t).const_mul c₁)).congr_deriv (by ring)
  rw [hd.deriv, mul_eq_zero]; simp [hc₁, add_eq_zero_iff_eq_neg]

/-! #### 4f. Quadratic Damping -/

/-- Gauge function `Φ(x, t) = c₁ * (∫ xi in x₀..x, Real.exp (∫ u in x₀..xi, α u)) + c₂ * t + c₃`
for quadratic damping. -/
noncomputable def quadDampingGauge (x₀ : ℝ) (α : ℝ → ℝ) (c₁ c₂ c₃ : ℝ) (p : ℝ × ℝ) : ℝ :=
  c₁ * (∫ xi in x₀..p.1, Real.exp (∫ u in x₀..xi, α u)) + c₂ * p.2 + c₃

/-- Null Lagrangian `L(v, x, t) = c₁ * v * Real.exp (∫ u in x₀..x, α u) + c₂` for quadratic
damping. -/
noncomputable def quadDampingNullLagrangian (x₀ : ℝ) (α : ℝ → ℝ) (c₁ c₂ : ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  c₁ * p.1 * Real.exp (∫ u in x₀..p.2.1, α u) + c₂

/-- Definitional unfolding of `quadDampingGauge`. -/
theorem quadDampingGauge_def (x₀ : ℝ) (α : ℝ → ℝ) (c₁ c₂ c₃ : ℝ) (p : ℝ × ℝ) :
    quadDampingGauge x₀ α c₁ c₂ c₃ p =
      c₁ * (∫ xi in x₀..p.1, Real.exp (∫ u in x₀..xi, α u)) + c₂ * p.2 + c₃ := rfl

/-- Definitional unfolding of `quadDampingNullLagrangian`. -/
theorem quadDampingNullLagrangian_def (x₀ : ℝ) (α : ℝ → ℝ) (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    quadDampingNullLagrangian x₀ α c₁ c₂ p =
      c₁ * p.1 * Real.exp (∫ u in x₀..p.2.1, α u) + c₂ := rfl

@[simp] theorem quadDampingGauge_base (x₀ : ℝ) (α : ℝ → ℝ) (c₁ c₂ c₃ t : ℝ) :
    quadDampingGauge x₀ α c₁ c₂ c₃ (x₀, t) = c₂ * t + c₃ := by simp [quadDampingGauge_def]

@[simp] theorem partialSnd_quadDampingGauge (x₀ : ℝ) (α : ℝ → ℝ) (c₁ c₂ c₃ : ℝ) (p : ℝ × ℝ) :
    partialSnd (quadDampingGauge x₀ α c₁ c₂ c₃) p = c₂ := by
  rw [partialSnd_def]; dsimp only [quadDampingGauge]; exact deriv_add_linear_add _ c₂ c₃ p.2

@[simp] theorem quadDampingNullLagrangian_base (x₀ : ℝ) (α : ℝ → ℝ) (c₁ c₂ v s : ℝ) :
    quadDampingNullLagrangian x₀ α c₁ c₂ (v, x₀, s) = c₁ * v + c₂ := by
  simp [quadDampingNullLagrangian_def]

@[simp] theorem lagrangianVelDeriv_quadDampingNullLagrangian (x₀ : ℝ) (α : ℝ → ℝ)
    (c₁ c₂ v x t : ℝ) :
    TauCeti.lagrangianVelDeriv (quadDampingNullLagrangian x₀ α c₁ c₂) v x t =
      c₁ * Real.exp (∫ u in x₀..x, α u) := by
  rw [TauCeti.lagrangianVelDeriv_def]
  have h : (fun w ↦ quadDampingNullLagrangian x₀ α c₁ c₂ (w, x, t)) =
      fun w ↦ c₁ * Real.exp (∫ u in x₀..x, α u) * w + c₂ := funext fun w ↦ by
    simp [quadDampingNullLagrangian_def]; ring
  rw [h, deriv_linear_add]

/-- For continuous `α` and `c₁ ≠ 0`, `quadDampingGauge x₀ α c₁ c₂ c₃` satisfies
`IsGaugeSystemSol` globally on `Set.univ` for `(fun p ↦ α p.1, 0, 0)`, and its total time
derivative equals `quadDampingNullLagrangian x₀ α c₁ c₂`. -/
theorem quadDampingGauge_isGaugeSystemSol (x₀ : ℝ) {α : ℝ → ℝ} (hα : Continuous α)
    {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ c₃ : ℝ) :
    (∀ v x t : ℝ, TauCeti.totalTimeDeriv (quadDampingGauge x₀ α c₁ c₂ c₃) v x t =
      quadDampingNullLagrangian x₀ α c₁ c₂ (v, x, t)) ∧
    IsGaugeSystemSol (quadDampingGauge x₀ α c₁ c₂ c₃) (fun p ↦ α p.1) 0 0 Set.univ := by
  let Eα : ℝ → ℝ := fun xi ↦ Real.exp (∫ u in x₀..xi, α u)
  have hEα_deriv := hasDerivAt_exp_integral x₀ hα
  have hG_deriv := hasDerivAt_integral_continuous x₀
    (continuous_iff_continuousAt.mpr fun x ↦ (hEα_deriv x).continuousAt)
  have hfst_eq : partialFst (quadDampingGauge x₀ α c₁ c₂ c₃) = fun p ↦ c₁ * Eα p.1 := funext
    fun ⟨x, t⟩ ↦ (by simpa using (((hG_deriv x).const_mul c₁).add_const (c₂ * t)).add_const c₃ :
      HasDerivAt (fun q ↦ c₁ * (∫ xi in x₀..q, Eα xi) + c₂ * t + c₃) (c₁ * Eα x) x).deriv
  have hsnd_eq : partialSnd (quadDampingGauge x₀ α c₁ c₂ c₃) = fun _ ↦ c₂ :=
    funext (partialSnd_quadDampingGauge x₀ α c₁ c₂ c₃)
  refine ⟨fun v x t ↦ ?_, fun ⟨x, t⟩ _ ↦ ?_⟩
  · rw [TauCeti.totalTimeDeriv_def, hfst_eq, hsnd_eq, quadDampingNullLagrangian_def]; ring
  · refine ⟨by rw [hfst_eq]; exact mul_ne_zero hc₁ (Real.exp_ne_zero _), ?_, ?_, ?_⟩
    · rw [hfst_eq, partialFst_def, ((hEα_deriv x).const_mul c₁).deriv]; ring
    · rw [hfst_eq]; simpa using partialSnd_comp_fst (fun q ↦ c₁ * Eα q) (x, t)
    · rw [hsnd_eq]; simp

/-- For continuous `α` and differentiable `x` at `t`, `quadDampingNullLagrangian x₀ α c₁ c₂`
annihilates `eulerLagrange1D` at `t`. -/
theorem eulerLagrange1D_quadDampingNullLagrangian_eq_zero (x₀ : ℝ) {α : ℝ → ℝ} (hα : Continuous α)
    (c₁ c₂ : ℝ) {x : ℝ → ℝ} {t : ℝ} (hx : DifferentiableAt ℝ x t) :
    TauCeti.eulerLagrange1D (quadDampingNullLagrangian x₀ α c₁ c₂) x t = 0 := by
  have hm_fun : TauCeti.lagrangianMomentum (quadDampingNullLagrangian x₀ α c₁ c₂) x =
      fun s ↦ c₁ * Real.exp (∫ u in x₀..x s, α u) := funext fun s ↦ by
    rw [TauCeti.lagrangianMomentum_def, lagrangianVelDeriv_quadDampingNullLagrangian]
  have hm_deriv : HasDerivAt (TauCeti.lagrangianMomentum (quadDampingNullLagrangian x₀ α c₁ c₂) x)
      (c₁ * (α (x t) * Real.exp (∫ u in x₀..x t, α u) * deriv x t)) t := by
    rw [hm_fun]; simpa [Function.comp_def] using
      ((hasDerivAt_exp_integral x₀ hα (x t)).comp t hx.hasDerivAt).const_mul c₁
  have hp_deriv : HasDerivAt (fun q ↦ quadDampingNullLagrangian x₀ α c₁ c₂ (deriv x t, q, t))
      (c₁ * deriv x t * (α (x t) * Real.exp (∫ u in x₀..x t, α u))) (x t) := by
    simpa [quadDampingNullLagrangian_def] using
      ((hasDerivAt_exp_integral x₀ hα (x t)).const_mul (c₁ * deriv x t)).add_const c₂
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def, hm_deriv.deriv, hp_deriv.deriv]
  ring

/-- For continuous `α`, `c₁ ≠ 0`, and `x` `C²` at `t`, the total time derivative of
`quadDampingNullLagrangian x₀ α c₁ c₂` vanishes at `t` iff
`deriv (deriv x) t + α (x t) * deriv x t ^ 2 = 0`. -/
theorem deriv_quadDampingNullLagrangian_eq_zero_iff (x₀ : ℝ) {α : ℝ → ℝ} (hα : Continuous α)
    {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ : ℝ) {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) :
    deriv (fun s ↦ quadDampingNullLagrangian x₀ α c₁ c₂ (deriv x s, x s, s)) t = 0 ↔
      deriv (deriv x) t + α (x t) * deriv x t ^ 2 = 0 := by
  have hx1 := (hx.differentiableAt two_ne_zero).hasDerivAt
  have hx2 := ((hx.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hE := (hasDerivAt_exp_integral x₀ hα (x t)).comp t hx1
  have hprod : HasDerivAt (fun s ↦ quadDampingNullLagrangian x₀ α c₁ c₂ (deriv x s, x s, s))
      (c₁ * Real.exp (∫ u in x₀..x t, α u) * (deriv (deriv x) t + α (x t) * deriv x t ^ 2)) t :=
    (((hx2.const_mul c₁).fun_mul hE).add_const c₂).congr_deriv
      (by dsimp only [Function.comp_def]; ring)
  rw [hprod.deriv, mul_eq_zero]; simp [hc₁, Real.exp_ne_zero]

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness across the four differential mechanisms:
1. Riccati-damped trajectory `x₁(t) = (1 + t)⁻¹` for `β(t) = 2 / (1 + t)` on `Ioi (-1)`.
2. Sinusoidal trajectory `x₂(t) = Real.sin t` for `f₀ = Real.sin` on `Ioo 0 π`.
3. Quadratic-damping logarithmic trajectory `x₃` on `Ioi (-1)` for `α = 1`.
4. Critically damped constant-coefficient oscillator `x₄(t) = t * Real.exp (-t)` for
   `β₀ = 2, γ₀ = 1` with post-composition `F(u) = u ^ 2` via
   `eulerLagrange1D_comp_eq_zero_iff_deriv` and
   `isActionStationary_comp_totalTimeDeriv_iff_deriv`. -/
theorem previousMethod_joint_witness :
    (∀ t ∈ Set.Ioi (-1 : ℝ), deriv (fun s ↦ (1 + s)⁻¹) t ≠ 0 ∧
      generalEOMResidual 0 (fun p ↦ 2 / (1 + p.2)) 0 (fun s ↦ (1 + s)⁻¹) t = 0 ∧
      deriv (fun s ↦ TauCeti.totalTimeDeriv (fun p ↦ (1 + p.2) * p.1)
        (deriv (fun r ↦ (1 + r)⁻¹) s) ((1 + s)⁻¹) s) t = 0) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) Real.pi, Real.sin t ≠ 0 ∧
      generalEOMResidual 0 0 (fun p ↦ Real.sin p.2 / p.1) Real.sin t = 0 ∧
      TauCeti.eulerLagrange1D (secondLawNullLagrangian 0 Real.sin 1) Real.sin t = 0 ∧
      deriv (fun s ↦ secondLawNullLagrangian 0 Real.sin 1
        (deriv Real.sin s, Real.sin s, s)) t = 0) ∧
    (∃ x₃ : ℝ → ℝ, ContDiffOn ℝ ∞ x₃ (Set.Ioi (-1 : ℝ)) ∧
      ∀ t ∈ Set.Ioi (-1 : ℝ), 0 < deriv x₃ t ∧ generalEOMResidual (fun _ ↦ 1) 0 0 x₃ t = 0 ∧
        TauCeti.eulerLagrange1D (quadDampingNullLagrangian 0 (fun _ ↦ 1) 1 0) x₃ t = 0 ∧
        deriv (fun s ↦ quadDampingNullLagrangian 0 (fun _ ↦ 1) 1 0
          (deriv x₃ s, x₃ s, s)) t = 0) ∧
    (let Φ₄ : ℝ × ℝ → ℝ := fun p ↦ Real.exp p.2 * p.1
     let x₄ : ℝ → ℝ := fun t ↦ t * Real.exp (-t)
     let F : ℝ → ℝ := fun u ↦ u ^ 2
     (∀ t : ℝ, generalEOMResidual 0 (fun _ ↦ 2) (fun _ ↦ 1) x₄ t = 0 ∧
        TauCeti.eulerLagrange1D
          (fun p ↦ F (TauCeti.totalTimeDeriv Φ₄ p.1 p.2.1 p.2.2)) x₄ t = 0) ∧
      TauCeti.IsActionStationary ∞
        (fun t (qv : ℝ × ℝ) ↦ F (TauCeti.totalTimeDeriv Φ₄ qv.2 qv.1 t)) x₄ 0 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht; have hne : 1 + t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have hinv_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ (1 + s)⁻¹) t :=
      (contDiffAt_const.add contDiffAt_id).inv hne
    have hd1 : ∀ s ∈ Set.Ioi (-1 : ℝ),
        HasDerivAt (fun r : ℝ ↦ (1 + r)⁻¹) (-((1 + s) ^ 2)⁻¹) s := fun s hs ↦ by
      have hsne : 1 + s ≠ 0 := by linarith [Set.mem_Ioi.mp hs]
      exact (((hasDerivAt_id s).const_add 1).fun_inv hsne).congr_deriv (by dsimp; field_simp)
    have hd2 : HasDerivAt (fun s : ℝ ↦ -((1 + s) ^ 2)⁻¹) (2 / (1 + t) ^ 3) t :=
      ((by simpa [pow_one] using ((hasDerivAt_id t).const_add 1).fun_pow 2 :
        HasDerivAt (fun s ↦ (1 + s) ^ 2) (2 * (1 + t)) t).fun_inv
        (pow_ne_zero 2 hne)).neg.congr_deriv (by field_simp)
    have hdx : deriv (fun r ↦ (1 + r)⁻¹) t = -((1 + t) ^ 2)⁻¹ := (hd1 t ht).deriv
    have hdxx : deriv (deriv (fun r ↦ (1 + r)⁻¹)) t = 2 / (1 + t) ^ 3 := by
      have hev : deriv (fun r ↦ (1 + r)⁻¹) =ᶠ[𝓝 t] fun s ↦ -((1 + s) ^ 2)⁻¹ :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ (hd1 s hs).deriv
      rw [hev.deriv_eq, hd2.deriv]
    have hEOM : generalEOMResidual 0 (fun p ↦ 2 / (1 + p.2)) 0 (fun s ↦ (1 + s)⁻¹) t = 0 := by
      rw [generalEOMResidual_def, hdxx, hdx]; simp only [Pi.zero_apply, zero_mul, add_zero]
      field_simp; ring
    refine ⟨by rw [hdx]; exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hne)), hEOM, ?_⟩
    have hcd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (1 + p.2) * p.1) {p : ℝ × ℝ | 1 + p.2 ≠ 0} :=
      ((solBeta_gauge_satisfies 1).1.contDiffOn).of_le (by simp)
    rw [deriv_totalTimeDeriv_eq_of_isGaugeSystemSol
      ((continuous_const.add continuous_snd).isOpen_preimage _ isOpen_ne)
      hcd (solBeta_gauge_satisfies 1).2 hinv_cd (by simpa using hne), hEOM, mul_zero]
  · intro t ht; have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hd2 : deriv (deriv Real.sin) t = -Real.sin t := by rw [Real.deriv_sin, Real.deriv_cos]
    refine ⟨hsin_pos.ne', ?_, eulerLagrange1D_secondLawNullLagrangian_eq_zero 0 Real.sin 1 _ t, ?_⟩
    · rw [generalEOMResidual_def, hd2]; simp only [Pi.zero_apply, zero_mul, add_zero]
      field_simp [hsin_pos.ne']; ring
    · rw [deriv_secondLawNullLagrangian_eq_zero_iff 0 Real.continuous_sin one_ne_zero
        Real.contDiff_sin.contDiffAt, hd2]
  · refine ⟨fun t ↦ Real.log (t + 2), ContDiffOn.log (contDiffOn_id.add contDiffOn_const)
        fun s hs ↦ by linarith [Set.mem_Ioi.mp hs], fun t ht ↦ ?_⟩
    have ht2 : 0 < t + 2 := by linarith [Set.mem_Ioi.mp ht]
    have hcd : ContDiffAt ℝ 2 (fun s ↦ Real.log (s + 2)) t :=
      ((contDiff_id.add contDiff_const).contDiffAt : ContDiffAt ℝ 2 (fun s ↦ s + 2) t).log ht2.ne'
    have hd1 : ∀ s ∈ Set.Ioi (-1 : ℝ),
        HasDerivAt (fun r ↦ Real.log (r + 2)) ((s + 2)⁻¹) s := fun s hs ↦ by
      have hs2 : s + 2 ≠ 0 := by linarith [Set.mem_Ioi.mp hs]
      simpa using ((hasDerivAt_id s).add_const 2).log hs2
    have hd2 : HasDerivAt (fun s ↦ (s + 2)⁻¹) (-((t + 2) ^ 2)⁻¹) t :=
      (((hasDerivAt_id t).add_const 2).fun_inv ht2.ne').congr_deriv (by dsimp; field_simp)
    have hdx : deriv (fun r ↦ Real.log (r + 2)) t = (t + 2)⁻¹ := (hd1 t ht).deriv
    have hdxx : deriv (deriv (fun r ↦ Real.log (r + 2))) t = -((t + 2) ^ 2)⁻¹ := by
      have hev : deriv (fun r ↦ Real.log (r + 2)) =ᶠ[𝓝 t] fun s ↦ (s + 2)⁻¹ :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ (hd1 s hs).deriv
      rw [hev.deriv_eq, hd2.deriv]
    have hEOM : generalEOMResidual (fun _ ↦ 1) 0 0 (fun s ↦ Real.log (s + 2)) t = 0 := by
      rw [generalEOMResidual_def, hdxx, hdx]
      simp only [Pi.zero_apply, zero_mul, add_zero, one_mul]; field_simp; ring
    refine ⟨by rw [hdx]; positivity, hEOM,
      eulerLagrange1D_quadDampingNullLagrangian_eq_zero 0 continuous_const 1 0
        (hcd.differentiableAt two_ne_zero), ?_⟩
    rw [deriv_quadDampingNullLagrangian_eq_zero_iff 0 continuous_const one_ne_zero 0 hcd]
    simpa [generalEOMResidual_def] using hEOM
  · dsimp only; let Φ₄ : ℝ × ℝ → ℝ := fun p ↦ Real.exp p.2 * p.1
    let x₄ : ℝ → ℝ := fun t ↦ t * Real.exp (-t); let F : ℝ → ℝ := fun u ↦ u ^ 2
    have hΦ₄_cd : ContDiffOn ℝ 3 Φ₄ Set.univ := ((contDiff_snd.exp).mul contDiff_fst).contDiffOn
    have hgauge : IsGaugeSystemSol Φ₄ 0 (fun _ ↦ 2) (fun _ ↦ 1) Set.univ := by
      simpa [Φ₄] using (constCoeff_gauge_satisfies (β₀ := 2) (γ₀ := 1) (by norm_num)).2
    have hx₄_cd : ContDiff ℝ ∞ x₄ := contDiff_id.mul (contDiff_id.neg.exp)
    have hx₄_d1 : ∀ s : ℝ, deriv x₄ s = (1 - s) * Real.exp (-s) := fun s ↦
      (((hasDerivAt_id s).fun_mul ((hasDerivAt_id s).neg.exp)).congr_deriv
        (by dsimp; ring)).deriv
    have hx₄_d2 : ∀ s : ℝ, deriv (deriv x₄) s = (s - 2) * Real.exp (-s) := fun s ↦ by
      rw [show deriv x₄ = fun r ↦ (1 - r) * Real.exp (-r) from funext hx₄_d1]
      exact ((((hasDerivAt_id s).const_sub 1).fun_mul ((hasDerivAt_id s).neg.exp)).congr_deriv
        (by dsimp; ring)).deriv
    have hEOM : ∀ t : ℝ, generalEOMResidual 0 (fun _ ↦ 2) (fun _ ↦ 1) x₄ t = 0 := fun t ↦ by
      rw [generalEOMResidual_def, hx₄_d2, hx₄_d1]; simp only [x₄, Pi.zero_apply, zero_mul, add_zero]
      ring
    have hF_cd : ∀ t : ℝ, ContDiffAt ℝ 2 F (TauCeti.totalTimeDeriv Φ₄ (deriv x₄ t) (x₄ t) t) :=
      fun _ ↦ ((contDiff_id.pow 2).contDiffAt : ContDiffAt ℝ 2 F _)
    have hF_d2 : ∀ u : ℝ, deriv (deriv F) u = 2 := fun u ↦ by
      rw [show deriv F = fun v ↦ 2 * v from funext fun v ↦
        (by simpa [F, pow_one] using (hasDerivAt_id v).fun_pow 2 : HasDerivAt F (2 * v) v).deriv]
      exact deriv_linear 2 u
    have hΦ₄_fst : ∀ p : ℝ × ℝ, partialFst Φ₄ p = Real.exp p.2 := fun p ↦ by
      rw [partialFst_def]; exact deriv_linear (Real.exp p.2) p.1
    have hderiv_null : ∀ t : ℝ,
        deriv (fun s ↦ TauCeti.totalTimeDeriv Φ₄ (deriv x₄ s) (x₄ s) s) t = 0 := fun t ↦ by
      rw [deriv_totalTimeDeriv_eq_of_isGaugeSystemSol isOpen_univ
        (hΦ₄_cd.of_le (by norm_num)) hgauge (hx₄_cd.contDiffAt.of_le (by simp))
        (Set.mem_univ _), hEOM, mul_zero]
    have hnonvan : ∀ t : ℝ, partialFst Φ₄ (x₄ t, t) *
        deriv (deriv F) (TauCeti.totalTimeDeriv Φ₄ (deriv x₄ t) (x₄ t) t) ≠ 0 := fun t ↦ by
      rw [hΦ₄_fst, hF_d2]; exact mul_ne_zero (Real.exp_ne_zero t) two_ne_zero
    refine ⟨fun t ↦ ⟨hEOM t, ?_⟩, ?_⟩
    · have hLnull := contDiffAt_totalTimeDeriv_triple isOpen_univ hΦ₄_cd (Set.mem_univ (x₄ t, t))
        (v := deriv x₄ t)
      have hEL0 := TauCeti.eulerLagrange1D_totalTimeDeriv_eq_zero isOpen_univ
        (hΦ₄_cd.of_le (by norm_num)) ((hx₄_cd.contDiffAt (x := t)).of_le (by simp))
        (Set.mem_univ (x₄ t, t))
      have hne' : TauCeti.lagrangianVelDeriv
          (fun p : ℝ × ℝ × ℝ ↦ TauCeti.totalTimeDeriv Φ₄ p.1 p.2.1 p.2.2)
          (deriv x₄ t) (x₄ t) t *
          deriv (deriv F) (TauCeti.totalTimeDeriv Φ₄ (deriv x₄ t) (x₄ t) t) ≠ 0 := by
        simpa [TauCeti.lagrangianVelDeriv_totalTimeDeriv] using hnonvan t
      exact (eulerLagrange1D_comp_eq_zero_iff_deriv hLnull (hF_cd t)
        (hx₄_cd.contDiffAt.of_le (by simp)) hEL0 hne').mpr (hderiv_null t)
    · exact (isActionStationary_comp_totalTimeDeriv_iff_deriv (n := ∞) (by norm_num) le_rfl
        isOpen_univ hΦ₄_cd (fun t _ ↦ ⟨hx₄_cd.contDiffAt, Set.mem_univ _⟩)
        (fun t _ ↦ hF_cd t) (fun t _ ↦ hnonvan t)).mpr fun t _ ↦ hderiv_null t

end Papers.arxiv_2210_09105
