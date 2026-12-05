module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleonora Svanberg, "Theories with
   higher-order time derivatives and the Ostrogradsky ghost", arXiv:2211.14319 (v1),
   https://arxiv.org/abs/2211.14319. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14319.CoupledSecondOrderAnalysis

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hamiltonian Analysis of Degenerate Coupled Second-Order Lagrangians

Formalization under standard Lean axioms of Section 4.4 (`\label{sec:degcouple}`, lines
613–806) of Eleonora Svanberg's thesis *Theories with higher-order time derivatives and the
Ostrogradsky ghost* (`arXiv:2211.14319v1`). Single-variable second-order systems (Sections 4.1
and 4.2) are formalized in `Papers.arxiv-2211.14319.SecondOrderAnalysis`, and non-degenerate
coupled second-order systems (Section 4.3) are formalized in
`Papers.arxiv-2211.14319.CoupledSecondOrderAnalysis`.

The module covers:
1. **Degenerate kinetic-matrix classification & Case 0** (Eqs. (653)–(673)): classifying
   $\det \mathbf{K} = 0$ into $\mathbf{K} = 0$ (Case 1), $\partial_{\dot{x}} p_x \neq 0$ (Case 2),
   and $\partial_{\dot{q}} p \neq 0$ (Case 3), proving that non-vanishing off-diagonal entries
   ($\partial_{\dot{x}} p \neq 0$) force both diagonal entries to be non-zero (Case 0), and
   proving that $\det \mathbf{K} = 0$ precludes any simultaneous local $C^1$ velocity inversion
   $(\dot{q}, \dot{x})(p, p_x)$.
2. **Case 1 ($\mathbf{K} = 0$)** (`\label{eq:twoconst}`, Eqs. (675)–(705)): proving velocity
   independence of both canonical momenta $(p, p_x)$, establishing the affine decomposition
   $L(\phi, \dot{\phi}, \ddot{\phi}; x, \dot{x}) = \ddot{\phi}\,L_0(\dot{\phi}, \phi, x) +
   L_2(\dot{\phi}, \phi, x, \dot{x})$ with $L_0$ independent of $\dot{x}$, and proving both
   action reduction and Euler--Lagrange reduction in $\phi$ and $x$ to the first-order reduced
   Lagrangian $L_{\mathrm{red}} = L_2 - \dot{\phi}\,\partial_\phi L_1 - \dot{x}\,\partial_x L_1$.
3. **Cases 2 & 3 (one diagonal kinetic term non-zero)** (`\label{eq:const}`,
   `\label{eq:lambdaconst}`, Eqs. (707)–(806)): proving local single-velocity inversion
   $\dot{x}(p_x, \dot{q}; q, x, \phi)$ when $\partial_{\dot{x}} p_x \neq 0$, establishing
   Schur-complement constancy $\partial_{\dot{q}} \mathcal{P} = 0$ for $\mathcal{P} =
   \partial_{\dot{q}} L(\phi, q, \dot{q}; x, \dot{x}(p_x, \dot{q}; q, x, \phi))$ when $\det
   \mathbf{K} = 0$, deriving the primary constraint $\chi_p = p - \mathcal{P} \approx 0$ and
   secondary constraint $\Theta = P_\phi - \theta \approx 0$ restricting $P_\phi$, proving that
   the $4 \times 4$ Dirac bracket matrix of $(\Lambda, \psi, \chi_p, \Theta)$ has determinant
   $\{\chi_p, \Theta\}^2$, proving the symmetric Case 3 reduction when $\partial_{\dot{q}} p \neq
   0$, and instantiating the entire Case 2 chain on a concrete ghost-free coupled benchmark witness.

## Main declarations

- **Classification & Case 0**: `coupledKineticMatrix_det_zero_cases`,
  `case0_offDiag_ne_zero_implies`, `no_simultaneous_velocity_inverse_of_det_zero`.
- **Case 1 ($\mathbf{K} = 0$)**: `case1_momenta_independent_of_velocities`, `case1ChiP`,
  `case1ChiX`, `case1_affine_decomposition`, `coupledReducedLagrangian`,
  `case1_action_reduction`, `case1_eulerLagrange_phi_reduction`,
  `case1_eulerLagrange_x_reduction`.
- **Cases 2 & 3 and Benchmark Witness**: `exists_local_case2_xDot_inverse`,
  `case2_schur_constancy`, `case2ChiP`, `case2PrimaryConstraints`, `case2TotalHamiltonian`,
  `case2SecondaryConstraint`, `case2_dirac_consistency_chain`,
  `det_diracBracketMatrix_case2AllConstraints`, `exists_local_case3_qDot_inverse`,
  `case3_schur_constancy`, `case3ChiX`, `case3_dirac_consistency_chain`,
  `degenerateCoupledBenchmarkLagrangian`, `degenerateCoupledBenchmark_properties`.

## Source correspondence

Corresponds to `text.tex`, Section 4.4 (`\label{sec:degcouple}`,
lines 613–806):
- Eqs. (653)–(673) (Classification & Case 0): `coupledKineticMatrix_det_zero_cases`,
  `case0_offDiag_ne_zero_implies`, `no_simultaneous_velocity_inverse_of_det_zero`.
- Eqs. (675)–(705) (Case 1, `\label{eq:twoconst}`): `case1_momenta_independent_of_velocities`,
  `case1ChiP`, `case1ChiX`, `case1_affine_decomposition`, `coupledReducedLagrangian`,
  `case1_action_reduction`, `case1_eulerLagrange_phi_reduction`,
  `case1_eulerLagrange_x_reduction`.
- Eqs. (707)–(806) (Cases 2 & 3, `\label{eq:const}`, `\label{eq:lambdaconst}`):
  `exists_local_case2_xDot_inverse`, `case2_schur_constancy`, `case2ChiP`,
  `case2PrimaryConstraints`, `case2TotalHamiltonian`, `case2SecondaryConstraint`,
  `case2_dirac_consistency_chain`, `det_diracBracketMatrix_case2AllConstraints`,
  `exists_local_case3_qDot_inverse`, `case3_schur_constancy`, `case3ChiX`,
  `case3_dirac_consistency_chain`, `degenerateCoupledBenchmark_properties`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix Topology
open Dynamics

namespace Papers.arxiv_2211_14319

/-! ### Private Calculus and Determinant Helpers -/

private lemma deriv_lin_deg (a b x : ℝ) : deriv (fun s : ℝ ↦ a * s + b) x = a := by
  rw [deriv_add_const, deriv_const_mul_field, deriv_id'']; ring

private lemma diffAt_fst4_deg (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (i : Fin 4) :
    DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 i) w :=
  (differentiableAt_pi.mp (differentiableAt_fst (𝕜 := ℝ))) i

private lemma diffAt_snd4_deg (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (i : Fin 4) :
    DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 i) w :=
  (differentiableAt_pi.mp (differentiableAt_snd (𝕜 := ℝ))) i

private lemma coordPosPartial_const4_deg (i : Fin 4) (F : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ))
    (h : ∀ s : ℝ, F (Function.update w.1 i s, w.2) = F w) :
    coordPosPartial i F w = 0 := by
  rw [coordPosPartial_apply, funext h, deriv_const]

private lemma coordVelPartial_const4_deg (i : Fin 4) (F : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ))
    (h : ∀ s : ℝ, F (w.1, Function.update w.2 i s) = F w) :
    coordVelPartial i F w = 0 := by
  rw [coordVelPartial_apply, funext h, deriv_const]

private lemma contDiff_antideriv_triple {L₀ : ℝ × ℝ × ℝ → ℝ} {n : ℕ∞} (hL₀ : ContDiff ℝ n L₀) :
    ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ ∫ u in (0 : ℝ)..p.1, L₀ (u, p.2.1, p.2.2)) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ ∫ u in (0 : ℝ)..p.1, L₀ (u, p.2.1, p.2.2)) =
      fun p : ℝ × ℝ × ℝ ↦ p.1 * ∫ s in (0 : ℝ)..(1 : ℝ), L₀ (s * p.1, p.2.1, p.2.2) := by
    ext p
    simpa only [smul_eq_mul, zero_mul, one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (fun u ↦ L₀ (u, p.2.1, p.2.2)) p.1
        (a := 0) (b := 1)).symm
  rw [heq]
  exact contDiff_fst.mul
    (hL₀.comp ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))).parametric_intervalIntegral

private lemma deriv_triple_first {L₀ : ℝ × ℝ × ℝ → ℝ} (hL₀ : Continuous L₀) (v φ x : ℝ) :
    deriv (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, L₀ (s, φ, x)) v = L₀ (v, φ, x) := by
  have hcont : Continuous (fun s : ℝ ↦ L₀ (s, φ, x)) :=
    hL₀.comp (continuous_id.prodMk continuous_const)
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 v)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 v)) hcont.continuousAt).deriv

private lemma deriv_triple_second {L₀ : ℝ × ℝ × ℝ → ℝ} (hL₀ : ContDiff ℝ 1 L₀) (v φ x : ℝ) :
    deriv (fun s : ℝ ↦ ∫ u in (0 : ℝ)..v, L₀ (u, s, x)) φ =
      ∫ u in (0 : ℝ)..v, deriv (fun s : ℝ ↦ L₀ (u, s, x)) φ := by
  have hF : ContDiffOn ℝ 1 (Function.uncurry fun s u ↦ L₀ (u, s, x))
      (Set.univ ×ˢ Set.uIcc 0 v) :=
    (hL₀.comp (contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const))).contDiffOn
  have hd : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..v, L₀ (u, s, x))
      ((∫ u in (0 : ℝ)..v, fderiv ℝ (fun s : ℝ ↦ L₀ (u, s, x)) φ) 1) φ :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      Filter.univ_mem hF (x₀ := φ)).hasDerivAt
  rw [hd.deriv]
  have hcont : Continuous (fun u : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ L₀ (u, s, x)) φ) := by
    have heq : (fun u : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ L₀ (u, s, x)) φ) =
        fun u : ℝ ↦ (fderiv ℝ L₀ (u, φ, x)).comp
          ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) := by
      ext u
      have hinj : HasFDerivAt (fun s : ℝ ↦ (u, s, x))
          ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) φ :=
        ((hasFDerivAt_const u φ).prodMk
          ((hasFDerivAt_id φ).prodMk (hasFDerivAt_const x φ))).congr_fderiv
            (ContinuousLinearMap.ext fun s ↦ by simp)
      exact congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M 1)
        ((hL₀.differentiable one_ne_zero (u, φ, x)).hasFDerivAt.comp φ hinj).fderiv
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ × ℝ) ℝ).flip
      ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.inl ℝ ℝ ℝ))).continuous.comp
      ((hL₀.continuous_fderiv one_ne_zero).comp
        (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
  let ev : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  exact (ev.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 v)).symm

private lemma deriv_triple_third {L₀ : ℝ × ℝ × ℝ → ℝ} (hL₀ : ContDiff ℝ 1 L₀) (v φ x : ℝ) :
    deriv (fun s : ℝ ↦ ∫ u in (0 : ℝ)..v, L₀ (u, φ, s)) x =
      ∫ u in (0 : ℝ)..v, deriv (fun s : ℝ ↦ L₀ (u, φ, s)) x := by
  have hF : ContDiffOn ℝ 1 (Function.uncurry fun s u ↦ L₀ (u, φ, s))
      (Set.univ ×ˢ Set.uIcc 0 v) :=
    (hL₀.comp (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst))).contDiffOn
  have hd : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..v, L₀ (u, φ, s))
      ((∫ u in (0 : ℝ)..v, fderiv ℝ (fun s : ℝ ↦ L₀ (u, φ, s)) x) 1) x :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      Filter.univ_mem hF (x₀ := x)).hasDerivAt
  rw [hd.deriv]
  have hcont : Continuous (fun u : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ L₀ (u, φ, s)) x) := by
    have heq : (fun u : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ L₀ (u, φ, s)) x) =
        fun u : ℝ ↦ (fderiv ℝ L₀ (u, φ, x)).comp
          ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) := by
      ext u
      have hinj : HasFDerivAt (fun s : ℝ ↦ (u, φ, s))
          ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) x :=
        ((hasFDerivAt_const u x).prodMk
          ((hasFDerivAt_const φ x).prodMk (hasFDerivAt_id x))).congr_fderiv
            (ContinuousLinearMap.ext fun s ↦ by simp)
      exact congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M 1)
        ((hL₀.differentiable one_ne_zero (u, φ, x)).hasFDerivAt.comp x hinj).fderiv
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ × ℝ) ℝ).flip
      ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.inr ℝ ℝ ℝ))).continuous.comp
      ((hL₀.continuous_fderiv one_ne_zero).comp
        (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
  let ev : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  exact (ev.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 v)).symm

private lemma fderiv_triple_apply {F : ℝ × ℝ × ℝ → ℝ} {v φ x : ℝ}
    (hF : DifferentiableAt ℝ F (v, φ, x)) (dv dφ dx : ℝ) :
    fderiv ℝ F (v, φ, x) (dv, dφ, dx) =
      deriv (fun u ↦ F (u, φ, x)) v * dv +
      deriv (fun s ↦ F (v, s, x)) φ * dφ +
      deriv (fun r ↦ F (v, φ, r)) x * dx := by
  have hvec : (dv, dφ, dx) =
      dv • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      dφ • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      dx • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hv : deriv (fun u ↦ F (u, φ, x)) v = fderiv ℝ F (v, φ, x) (1, 0, 0) := by
    have hc : HasDerivAt (fun u : ℝ ↦ (u, φ, x)) (1, 0, 0) v :=
      (hasDerivAt_id v).prodMk ((hasDerivAt_const v φ).prodMk (hasDerivAt_const v x))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hF.hasFDerivAt.comp_hasDerivAt v hc).deriv
  have hφ : deriv (fun s ↦ F (v, s, x)) φ = fderiv ℝ F (v, φ, x) (0, 1, 0) := by
    have hc : HasDerivAt (fun s : ℝ ↦ (v, s, x)) (0, 1, 0) φ :=
      (hasDerivAt_const φ v).prodMk ((hasDerivAt_id φ).prodMk (hasDerivAt_const φ x))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hF.hasFDerivAt.comp_hasDerivAt φ hc).deriv
  have hx : deriv (fun r ↦ F (v, φ, r)) x = fderiv ℝ F (v, φ, x) (0, 0, 1) := by
    have hc : HasDerivAt (fun r : ℝ ↦ (v, φ, r)) (0, 0, 1) x :=
      (hasDerivAt_const x v).prodMk ((hasDerivAt_const x φ).prodMk (hasDerivAt_id x))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hF.hasFDerivAt.comp_hasDerivAt x hc).deriv
  conv_lhs => rw [hvec]
  simp only [map_add, map_smul, smul_eq_mul, ← hv, ← hφ, ← hx]
  ring

private lemma hasDerivAt_comp_triple_real {F : ℝ × ℝ × ℝ → ℝ} {v φ x : ℝ → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (v t, φ t, x t))
    (hv : DifferentiableAt ℝ v t) (hφ : DifferentiableAt ℝ φ t) (hx : DifferentiableAt ℝ x t) :
    HasDerivAt (fun s : ℝ ↦ F (v s, φ s, x s))
      (deriv (fun u ↦ F (u, φ t, x t)) (v t) * deriv v t +
        deriv (fun s ↦ F (v t, s, x t)) (φ t) * deriv φ t +
        deriv (fun r ↦ F (v t, φ t, r)) (x t) * deriv x t) t := by
  have hcomp : HasDerivAt (fun s : ℝ ↦ F (v s, φ s, x s))
      (fderiv ℝ F (v t, φ t, x t) (deriv v t, deriv φ t, deriv x t)) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hF.hasFDerivAt.comp_hasDerivAt t (hv.hasDerivAt.prodMk (hφ.hasDerivAt.prodMk hx.hasDerivAt))
  convert hcomp using 1
  exact (fderiv_triple_apply hF (deriv v t) (deriv φ t) (deriv x t)).symm

private lemma contDiff_triple_v {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2.1, p.2.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2.1, p.2.2)) p.1) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ F p (1, 0, 0) := funext fun p ↦ by
    have hc : HasDerivAt (fun u : ℝ ↦ (u, p.2.1, p.2.2)) (1, 0, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      ((hF.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.1 hc).deriv
  rw [heq]; exact (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma contDiff_triple_phi {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ deriv (fun s ↦ F (p.1, s, p.2.2)) p.2.1) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun s ↦ F (p.1, s, p.2.2)) p.2.1) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ F p (0, 1, 0) := funext fun p ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ (p.1, s, p.2.2)) (0, 1, 0) p.2.1 :=
      (hasDerivAt_const p.2.1 p.1).prodMk
        ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      ((hF.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.2.1 hc).deriv
  rw [heq]; exact (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma contDiff_triple_x {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ deriv (fun r ↦ F (p.1, p.2.1, r)) p.2.2) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun r ↦ F (p.1, p.2.1, r)) p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ F p (0, 0, 1) := funext fun p ↦ by
    have hc : HasDerivAt (fun r : ℝ ↦ (p.1, p.2.1, r)) (0, 0, 1) p.2.2 :=
      (hasDerivAt_const p.2.2 p.1).prodMk
        ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      ((hF.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.2.2 hc).deriv
  rw [heq]; exact (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-! ### Section 4.4: Degenerate Coupling (`\label{sec:degcouple}`) -/

section DegenerateCoupling

/-! #### Classification of $\det \mathbf{K} = 0$ and Case 0 -/

/-- Classification of a degenerate $2 \times 2$ coupled kinetic matrix $\mathbf{K}$ (Section 4.4,
Eqs. (653)–(656)): when $L$ is $C^2$ at $((\phi, q, v), (x, u))$ and $\det \mathbf{K} = 0$, either
(Case 1) $\mathbf{K} = 0$, (Case 2) $K_{11} = \partial_{\dot{x}} p_x \neq 0$, or
(Case 3) $K_{00} = \partial_{\dot{q}} p \neq 0$. -/
theorem coupledKineticMatrix_det_zero_cases {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ} {φ q v x u : ℝ}
    (hL : ContDiffAt ℝ 2 (coupledVelLagrangian L φ q x) (![q, x], ![v, u]))
    (hdet : (coupledKineticMatrix L φ q v x u).det = 0) :
    coupledKineticMatrix L φ q v x u = 0 ∨
      coupledKineticMatrix L φ q v x u 1 1 ≠ 0 ∨
      coupledKineticMatrix L φ q v x u 0 0 ≠ 0 :=
  isSymm_fin_two_det_zero_cases (isSymm_coupledKineticMatrix hL) hdet

/-- Case 0 of Section 4.4 (`\subsubsection{Case 0: All terms are non-zero}`, lines 657–673):
when $L$ is $C^2$ and $\det \mathbf{K} = 0$, if the off-diagonal mixed derivative $K_{01} =
\partial_{\dot{x}} p$ (or $K_{10} = \partial_{\dot{q}} p_x$) is non-zero, then BOTH diagonal
entries $K_{00} = \partial_{\dot{q}} p$ and $K_{11} = \partial_{\dot{x}} p_x$ must also be
non-zero. -/
theorem case0_offDiag_ne_zero_implies {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ} {φ q v x u : ℝ}
    (hL : ContDiffAt ℝ 2 (coupledVelLagrangian L φ q x) (![q, x], ![v, u]))
    (hdet : (coupledKineticMatrix L φ q v x u).det = 0)
    (hoff : coupledKineticMatrix L φ q v x u 0 1 ≠ 0) :
    coupledKineticMatrix L φ q v x u 0 0 ≠ 0 ∧ coupledKineticMatrix L φ q v x u 1 1 ≠ 0 := by
  have heq := det_coupledKineticMatrix_eq hL
  rw [hdet] at heq
  have hprod : coupledKineticMatrix L φ q v x u 0 0 * coupledKineticMatrix L φ q v x u 1 1 =
      (coupledKineticMatrix L φ q v x u 0 1) ^ 2 := by linarith
  have hsq : (coupledKineticMatrix L φ q v x u 0 1) ^ 2 ≠ 0 := pow_ne_zero 2 hoff
  rw [← hprod] at hsq
  exact ⟨left_ne_zero_of_mul hsq, right_ne_zero_of_mul hsq⟩

/-- Obstruction to simultaneous 2-velocity inversion when $\det \mathbf{K} = 0$ (Section 4.4,
lines 657–673): if a $C^1$ local inverse map `vel : (Fin 2 → ℝ) → (Fin 2 → ℝ)` inverts the
momentum map $(v, u) \mapsto (p(v, u), p_x(v, u))$ near $(v_0, u_0)$, then necessarily
$\det \mathbf{K}(\phi_0, q_0, v_0, x_0, u_0) \neq 0$. -/
theorem no_simultaneous_velocity_inverse_of_det_zero
    {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ} {φ₀ q₀ v₀ x₀ u₀ : ℝ}
    (hL : ContDiffAt ℝ 2
      (fun w : Fin 2 → ℝ ↦ L ![φ₀, q₀, w 0] (x₀, w 1)) ![v₀, u₀])
    (vel : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hvel : DifferentiableAt ℝ vel
      ![deriv (fun v : ℝ ↦ L ![φ₀, q₀, v] (x₀, u₀)) v₀,
        deriv (fun u : ℝ ↦ L ![φ₀, q₀, v₀] (x₀, u)) u₀])
    (hvel₀ : vel ![deriv (fun v : ℝ ↦ L ![φ₀, q₀, v] (x₀, u₀)) v₀,
      deriv (fun u : ℝ ↦ L ![φ₀, q₀, v₀] (x₀, u)) u₀] = ![v₀, u₀])
    (hinv : ∀ᶠ y in 𝓝 ![deriv (fun v : ℝ ↦ L ![φ₀, q₀, v] (x₀, u₀)) v₀,
        deriv (fun u : ℝ ↦ L ![φ₀, q₀, v₀] (x₀, u)) u₀],
      ![deriv (fun v : ℝ ↦ L ![φ₀, q₀, v] (x₀, vel y 1)) (vel y 0),
        deriv (fun u : ℝ ↦ L ![φ₀, q₀, vel y 0] (x₀, u)) (vel y 1)] = y) :
    (coupledKineticMatrix L φ₀ q₀ v₀ x₀ u₀).det ≠ 0 := by
  let G : (Fin 2 → ℝ) → ℝ := fun w ↦ L ![φ₀, q₀, w 0] (x₀, w 1)
  let mom : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun w ↦
    ![deriv (fun v : ℝ ↦ L ![φ₀, q₀, v] (x₀, w 1)) (w 0),
      deriv (fun u : ℝ ↦ L ![φ₀, q₀, w 0] (x₀, u)) (w 1)]
  let w₀ : Fin 2 → ℝ := ![v₀, u₀]
  have hw₀0 : w₀ 0 = v₀ := rfl
  have hw₀1 : w₀ 1 = u₀ := rfl
  have hmom_w₀ : mom w₀ = ![deriv (fun v : ℝ ↦ L ![φ₀, q₀, v] (x₀, u₀)) v₀,
      deriv (fun u : ℝ ↦ L ![φ₀, q₀, v₀] (x₀, u)) u₀] := by
    ext i; fin_cases i <;> simp [mom, w₀]
  have hG_ev : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℝ G w := by
    filter_upwards [hL.eventually (by simp)] with w hw
    have hcw : ContDiffAt ℝ 2 G w := hw
    exact hcw.differentiableAt (by norm_num)
  have hmom_eq_fderiv : ∀ᶠ w in 𝓝 w₀,
      mom w = ![fderiv ℝ G w (Pi.single 0 1), fderiv ℝ G w (Pi.single 1 1)] := by
    filter_upwards [hG_ev] with w hw
    ext i
    have hFw : HasFDerivAt G (fderiv ℝ G w) (Function.update w i (w i)) := by
      rw [Function.update_eq_self]; exact hw.hasFDerivAt
    have hupd : HasDerivAt (fun s : ℝ ↦ Function.update w i s) (Pi.single i 1) (w i) := by
      convert (hasFDerivAt_update w (i := i) (w i)).hasDerivAt using 1
      ext r; by_cases hri : r = i <;> simp [hri]
    have hdir := (hFw.comp_hasDerivAt (w i) hupd).deriv.symm
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hdir ⊢
    · simp only [mom, Matrix.cons_val_zero]
      rw [hdir]; congr 1
    · simp only [mom, Matrix.cons_val_one]
      rw [hdir]; congr 1
  have hfd_G : DifferentiableAt ℝ (fderiv ℝ G) w₀ :=
    (hL.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hfd_pi_diff : DifferentiableAt ℝ
      (fun w : Fin 2 → ℝ ↦ ![fderiv ℝ G w (Pi.single 0 1), fderiv ℝ G w (Pi.single 1 1)]) w₀ := by
    rw [differentiableAt_pi]; intro i; fin_cases i <;>
      simpa using hfd_G.clm_apply (differentiableAt_const _)
  have hmom_diff : DifferentiableAt ℝ mom w₀ :=
    hfd_pi_diff.congr_of_eventuallyEq hmom_eq_fderiv
  have hmom_fderiv : ∀ j : Fin 2,
      fderiv ℝ mom w₀ (Pi.single j 1) =
        fun i : Fin 2 ↦ coupledKineticMatrix L φ₀ q₀ v₀ x₀ u₀ i j := by
    intro j
    have hmw : HasFDerivAt mom (fderiv ℝ mom w₀) (Function.update w₀ j (w₀ j)) := by
      rw [Function.update_eq_self]; exact hmom_diff.hasFDerivAt
    have hupd : HasDerivAt (fun s : ℝ ↦ Function.update w₀ j s) (Pi.single j 1) (w₀ j) := by
      convert (hasFDerivAt_update w₀ (i := j) (w₀ j)).hasDerivAt using 1
      ext r; by_cases hri : r = j <;> simp [hri]
    ext i
    have hi_dir : fderiv ℝ mom w₀ (Pi.single j 1) i =
        deriv (fun s : ℝ ↦ mom (Function.update w₀ j s) i) (w₀ j) := by
      have hproj : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)
          ((mom ∘ Function.update w₀ j) (w₀ j)) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt
      have hc := (hproj.comp_hasDerivAt (w₀ j) (hmw.comp_hasDerivAt (w₀ j) hupd)).deriv
      exact hc.symm
    rw [hi_dir]
    obtain ⟨hk00, hk01, hk10, hk11⟩ := coupledKineticMatrix_entries L φ₀ q₀ v₀ x₀ u₀
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hk00]; simp [mom, w₀, Function.update_of_ne]
    · rw [hk01]; simp [mom, w₀, Function.update_of_ne]
    · rw [hk10]; simp [mom, w₀, Function.update_of_ne]
    · rw [hk11]; simp [mom, w₀, Function.update_of_ne]
  let y₀ : Fin 2 → ℝ := mom w₀
  have hvel_y₀ : vel y₀ = w₀ := by simpa [y₀, hmom_w₀] using hvel₀
  have hvel_diff_y₀ : DifferentiableAt ℝ vel y₀ := by simpa [y₀, hmom_w₀] using hvel
  have hcomp_ev : (mom ∘ vel) =ᶠ[𝓝 y₀] id := by
    have hinv' : ∀ᶠ y in 𝓝 y₀, mom (vel y) = y := by simpa [y₀, hmom_w₀, mom] using hinv
    exact hinv'
  have hchain : (fderiv ℝ mom w₀).comp (fderiv ℝ vel y₀) =
      ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
    have hmom_at_vel : DifferentiableAt ℝ mom (vel y₀) := by rwa [hvel_y₀]
    have hcomp_fd : HasFDerivAt (mom ∘ vel) ((fderiv ℝ mom (vel y₀)).comp (fderiv ℝ vel y₀)) y₀ :=
      hmom_at_vel.hasFDerivAt.comp y₀ hvel_diff_y₀.hasFDerivAt
    have hid_fd : HasFDerivAt (mom ∘ vel) (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) y₀ :=
      (hasFDerivAt_id y₀).congr_of_eventuallyEq hcomp_ev
    have heq := hcomp_fd.unique hid_fd
    rwa [hvel_y₀] at heq
  let K : Matrix (Fin 2) (Fin 2) ℝ := coupledKineticMatrix L φ₀ q₀ v₀ x₀ u₀
  let J : Matrix (Fin 2) (Fin 2) ℝ := fun k j ↦ fderiv ℝ vel y₀ (Pi.single j 1) k
  have hKJ : K * J = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hv_vec : fderiv ℝ vel y₀ (Pi.single j 1) =
        J 0 j • Pi.single 0 (1 : ℝ) + J 1 j • Pi.single 1 (1 : ℝ) := by
      ext k; fin_cases k <;> simp [J]
    have happly := congrFun (congrArg (fun M : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ M (Pi.single j 1))
      hchain) i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at happly
    conv_lhs at happly => rw [hv_vec, map_add, map_smul, map_smul]
    rw [hmom_fderiv 0, hmom_fderiv 1] at happly
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at happly
    change K i 0 * J 0 j + K i 1 * J 1 j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    have hone : (Pi.single j (1 : ℝ) : Fin 2 → ℝ) i = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      fin_cases i <;> fin_cases j <;> simp
    linarith [happly]
  have hdet_mul : K.det * J.det = 1 := by
    rw [← Matrix.det_mul, hKJ, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet_mul

/-! #### Case 1: $\mathbf{K} = 0$ (`\label{eq:twoconst}`, Eqs. (675)–(705)) -/

private lemma deriv_fin2_slice0 {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ} {φ q x v u : ℝ}
    (hG : DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ L ![φ, q, w 0] (x, w 1)) ![v, u]) :
    deriv (fun r : ℝ ↦ L ![φ, q, r] (x, u)) v =
      fderiv ℝ (fun w : Fin 2 → ℝ ↦ L ![φ, q, w 0] (x, w 1)) ![v, u] (Pi.single 0 1) := by
  let G : (Fin 2 → ℝ) → ℝ := fun w ↦ L ![φ, q, w 0] (x, w 1)
  have hself : Function.update ![v, u] 0 v = ![v, u] := by ext i; fin_cases i <;> rfl
  have hw : HasFDerivAt G (fderiv ℝ G ![v, u]) (Function.update ![v, u] 0 v) := by
    rw [hself]; exact hG.hasFDerivAt
  have hupd : HasDerivAt (fun s : ℝ ↦ Function.update ![v, u] 0 s) (Pi.single 0 1) v := by
    convert (hasFDerivAt_update ![v, u] (i := 0) v).hasDerivAt using 1
    ext r; by_cases hri : r = 0 <;> simp [hri]
  have hdir := (hw.comp_hasDerivAt v hupd).deriv.symm
  rw [hdir]
  have heq : (G ∘ Function.update ![v, u] 0) =
      fun r : ℝ ↦ L ![φ, q, r] (x, u) := funext fun s ↦ by
    change L ![φ, q, Function.update ![v, u] 0 s 0] (x, Function.update ![v, u] 0 s 1) = _
    simp [Function.update_of_ne]
  rw [heq]

private lemma deriv_fin2_slice1 {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ} {φ q x v u : ℝ}
    (hG : DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ L ![φ, q, w 0] (x, w 1)) ![v, u]) :
    deriv (fun r : ℝ ↦ L ![φ, q, v] (x, r)) u =
      fderiv ℝ (fun w : Fin 2 → ℝ ↦ L ![φ, q, w 0] (x, w 1)) ![v, u] (Pi.single 1 1) := by
  let G : (Fin 2 → ℝ) → ℝ := fun w ↦ L ![φ, q, w 0] (x, w 1)
  have hself : Function.update ![v, u] 1 u = ![v, u] := by ext i; fin_cases i <;> rfl
  have hw : HasFDerivAt G (fderiv ℝ G ![v, u]) (Function.update ![v, u] 1 u) := by
    rw [hself]; exact hG.hasFDerivAt
  have hupd : HasDerivAt (fun s : ℝ ↦ Function.update ![v, u] 1 s) (Pi.single 1 1) u := by
    convert (hasFDerivAt_update ![v, u] (i := 1) u).hasDerivAt using 1
    ext r; by_cases hri : r = 1 <;> simp [hri]
  have hdir := (hw.comp_hasDerivAt u hupd).deriv.symm
  rw [hdir]
  have heq : (G ∘ Function.update ![v, u] 1) =
      fun r : ℝ ↦ L ![φ, q, v] (x, r) := funext fun s ↦ by
    change L ![φ, q, Function.update ![v, u] 1 s 0] (x, Function.update ![v, u] 1 s 1) = _
    simp [Function.update_of_ne]
  rw [heq]

/-- Case 1 velocity independence of canonical momenta (Section 4.4, Eqs. (685)–(688)):
when $L$ is $C^2$ in $(v, u)$ and $\mathbf{K} = 0$ identically in $(v, u)$, both canonical
momenta $p = \partial_{\dot{q}} L$ and $p_x = \partial_{\dot{x}} L$ are independent of
$(\dot{q}, \dot{x})$. -/
theorem case1_momenta_independent_of_velocities {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ} {φ q x : ℝ}
    (hL : ContDiff ℝ 2 (fun w : Fin 2 → ℝ ↦ L ![φ, q, w 0] (x, w 1)))
    (hK : ∀ v u : ℝ, coupledKineticMatrix L φ q v x u = 0) (v u : ℝ) :
    deriv (fun v' : ℝ ↦ L ![φ, q, v'] (x, u)) v = deriv (fun v' : ℝ ↦ L ![φ, q, v'] (x, 0)) 0 ∧
      deriv (fun u' : ℝ ↦ L ![φ, q, v] (x, u')) u =
        deriv (fun u' : ℝ ↦ L ![φ, q, 0] (x, u')) 0 := by
  let G : (Fin 2 → ℝ) → ℝ := fun w ↦ L ![φ, q, w 0] (x, w 1)
  have hG_diff : Differentiable ℝ G := hL.differentiable (by norm_num)
  have hfd_G : Differentiable ℝ (fderiv ℝ G) :=
    (hL.fderiv_right le_rfl).differentiable one_ne_zero
  have hp_diff : ∀ u' : ℝ,
      Differentiable ℝ (fun v' : ℝ ↦ deriv (fun r ↦ L ![φ, q, r] (x, u')) v') :=
    fun u' ↦ by
      rw [show (fun v' : ℝ ↦ deriv (fun r ↦ L ![φ, q, r] (x, u')) v') =
          fun v' : ℝ ↦ fderiv ℝ G ![v', u'] (Pi.single 0 1) from
        funext fun v' ↦ deriv_fin2_slice0 (hG_diff ![v', u'])]
      have harg : Differentiable ℝ (fun v' : ℝ ↦ (![v', u'] : Fin 2 → ℝ)) := by
        rw [differentiable_pi]; intro i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        · exact (differentiable_id : Differentiable ℝ fun x : ℝ ↦ x)
        · exact differentiable_const u'
      exact (hfd_G.comp harg).clm_apply (differentiable_const _)
  have hp_u_diff : ∀ v' : ℝ,
      Differentiable ℝ (fun u' : ℝ ↦ deriv (fun r ↦ L ![φ, q, r] (x, u')) v') :=
    fun v' ↦ by
      rw [show (fun u' : ℝ ↦ deriv (fun r ↦ L ![φ, q, r] (x, u')) v') =
          fun u' : ℝ ↦ fderiv ℝ G ![v', u'] (Pi.single 0 1) from
        funext fun u' ↦ deriv_fin2_slice0 (hG_diff ![v', u'])]
      have harg : Differentiable ℝ (fun u' : ℝ ↦ (![v', u'] : Fin 2 → ℝ)) := by
        rw [differentiable_pi]; intro i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        · exact differentiable_const v'
        · exact (differentiable_id : Differentiable ℝ fun x : ℝ ↦ x)
      exact (hfd_G.comp harg).clm_apply (differentiable_const _)
  have hpx_v_diff : ∀ u' : ℝ,
      Differentiable ℝ (fun v' : ℝ ↦ deriv (fun r ↦ L ![φ, q, v'] (x, r)) u') :=
    fun u' ↦ by
      rw [show (fun v' : ℝ ↦ deriv (fun r ↦ L ![φ, q, v'] (x, r)) u') =
          fun v' : ℝ ↦ fderiv ℝ G ![v', u'] (Pi.single 1 1) from
        funext fun v' ↦ deriv_fin2_slice1 (hG_diff ![v', u'])]
      have harg : Differentiable ℝ (fun v' : ℝ ↦ (![v', u'] : Fin 2 → ℝ)) := by
        rw [differentiable_pi]; intro i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        · exact (differentiable_id : Differentiable ℝ fun x : ℝ ↦ x)
        · exact differentiable_const u'
      exact (hfd_G.comp harg).clm_apply (differentiable_const _)
  have hpx_u_diff : ∀ v' : ℝ,
      Differentiable ℝ (fun u' : ℝ ↦ deriv (fun r ↦ L ![φ, q, v'] (x, r)) u') :=
    fun v' ↦ by
      rw [show (fun u' : ℝ ↦ deriv (fun r ↦ L ![φ, q, v'] (x, r)) u') =
          fun u' : ℝ ↦ fderiv ℝ G ![v', u'] (Pi.single 1 1) from
        funext fun u' ↦ deriv_fin2_slice1 (hG_diff ![v', u'])]
      have harg : Differentiable ℝ (fun u' : ℝ ↦ (![v', u'] : Fin 2 → ℝ)) := by
        rw [differentiable_pi]; intro i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        · exact differentiable_const v'
        · exact (differentiable_id : Differentiable ℝ fun x : ℝ ↦ x)
      exact (hfd_G.comp harg).clm_apply (differentiable_const _)
  constructor
  · have h1 : deriv (fun v' : ℝ ↦ L ![φ, q, v'] (x, u)) v =
        deriv (fun v' : ℝ ↦ L ![φ, q, v'] (x, u)) 0 :=
      is_const_of_deriv_eq_zero (hp_diff u) (fun s ↦ by
        have hk := congrFun (congrFun (hK s u) 0) 0
        rw [(coupledKineticMatrix_entries L φ q s x u).1] at hk
        exact hk) v 0
    have h2 : deriv (fun v' : ℝ ↦ L ![φ, q, v'] (x, u)) 0 =
        deriv (fun v' : ℝ ↦ L ![φ, q, v'] (x, 0)) 0 :=
      is_const_of_deriv_eq_zero (hp_u_diff 0) (fun s ↦ by
        have hk := congrFun (congrFun (hK 0 s) 0) 1
        rw [(coupledKineticMatrix_entries L φ q 0 x s).2.1] at hk
        exact hk) u 0
    exact h1.trans h2
  · have h1 : deriv (fun u' : ℝ ↦ L ![φ, q, v] (x, u')) u =
        deriv (fun u' : ℝ ↦ L ![φ, q, v] (x, u')) 0 :=
      is_const_of_deriv_eq_zero (hpx_u_diff v) (fun s ↦ by
        have hk := congrFun (congrFun (hK v s) 1) 1
        rw [(coupledKineticMatrix_entries L φ q v x s).2.2.2] at hk
        exact hk) u 0
    have h2 : deriv (fun u' : ℝ ↦ L ![φ, q, v] (x, u')) 0 =
        deriv (fun u' : ℝ ↦ L ![φ, q, 0] (x, u')) 0 :=
      is_const_of_deriv_eq_zero (hpx_v_diff 0) (fun s ↦ by
        have hk := congrFun (congrFun (hK s 0) 1) 0
        rw [(coupledKineticMatrix_entries L φ q s x 0).2.2.1] at hk
        exact hk) v 0
    exact h1.trans h2

/-- Case 1 primary constraint $\chi_p := p - P(q, x, \phi) \approx 0$ (`\eqref{eq:twoconst}`,
Eq. (687)). -/
def case1ChiP (P : ℝ → ℝ → ℝ → ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  w.2 1 - P (w.1 1) (w.1 3) (w.1 0)

/-- Case 1 primary constraint $\chi_x := p_x - X(q, x, \phi) \approx 0$ (`\eqref{eq:twoconst}`,
Eq. (688)). -/
def case1ChiX (X : ℝ → ℝ → ℝ → ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  w.2 3 - X (w.1 1) (w.1 3) (w.1 0)

/-- Affine decomposition in Case 1 (Section 4.4, Eqs. (693)–(698)): when $L$ is $C^2$ and
$\partial_{\dot{q}}^2 L = 0$ and $\partial_{\dot{x}\dot{q}}^2 L = 0$, $L$ is affine in $\dot{q}$
with coefficient $L_0(q, \phi, x) := \partial_{\dot{q}} L(\phi, q, 0; x, 0)$ independent of
$\dot{x}$: $L(\phi, q, v; x, u) = v \cdot L_0(q, \phi, x) + L_2(q, \phi, x, u)$ where
$L_2(q, \phi, x, u) := L(\phi, q, 0; x, u)$. -/
theorem case1_affine_decomposition {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ} {φ q x : ℝ}
    (hL : ContDiff ℝ 2 (fun w : Fin 2 → ℝ ↦ L ![φ, q, w 0] (x, w 1)))
    (hK00 : ∀ v u : ℝ, coupledKineticMatrix L φ q v x u 0 0 = 0)
    (hK01 : ∀ v u : ℝ, coupledKineticMatrix L φ q v x u 0 1 = 0) (v u : ℝ) :
    L ![φ, q, v] (x, u) =
      v * deriv (fun r : ℝ ↦ L ![φ, q, r] (x, 0)) 0 + L ![φ, q, 0] (x, u) := by
  let G : (Fin 2 → ℝ) → ℝ := fun w ↦ L ![φ, q, w 0] (x, w 1)
  have hG_diff : Differentiable ℝ G := hL.differentiable (by norm_num)
  have hfd_G : Differentiable ℝ (fderiv ℝ G) :=
    (hL.fderiv_right le_rfl).differentiable one_ne_zero
  have hslice_v : ContDiff ℝ 2 (fun r : ℝ ↦ L ![φ, q, r] (x, u)) := by
    have heq : (fun r : ℝ ↦ L ![φ, q, r] (x, u)) = G ∘ (fun r : ℝ ↦ ![r, u]) := funext fun r ↦ rfl
    rw [heq]
    refine hL.comp ?_
    rw [contDiff_pi]; intro i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact contDiff_id
    · exact contDiff_const
  have hd_zero : ∀ r : ℝ, deriv (deriv (fun s : ℝ ↦ L ![φ, q, s] (x, u))) r = 0 := fun r ↦ by
    have hk := hK00 r u
    rw [(coupledKineticMatrix_entries L φ q r x u).1] at hk
    exact hk
  have hlin := eq_linear_of_deriv_deriv_eq_zero hslice_v hd_zero v
  have hp_indep : deriv (fun r : ℝ ↦ L ![φ, q, r] (x, u)) 0 =
      deriv (fun r : ℝ ↦ L ![φ, q, r] (x, 0)) 0 := by
    have hp_u_diff : Differentiable ℝ (fun u' : ℝ ↦ deriv (fun r ↦ L ![φ, q, r] (x, u')) 0) := by
      rw [show (fun u' : ℝ ↦ deriv (fun r ↦ L ![φ, q, r] (x, u')) 0) =
          fun u' : ℝ ↦ fderiv ℝ G ![0, u'] (Pi.single 0 1) from
        funext fun u' ↦ deriv_fin2_slice0 (hG_diff ![0, u'])]
      have harg : Differentiable ℝ (fun u' : ℝ ↦ (![0, u'] : Fin 2 → ℝ)) := by
        rw [differentiable_pi]; intro i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        · exact differentiable_const 0
        · exact (differentiable_id : Differentiable ℝ fun x : ℝ ↦ x)
      exact (hfd_G.comp harg).clm_apply (differentiable_const _)
    exact is_const_of_deriv_eq_zero hp_u_diff (fun s ↦ by
      have hk := hK01 0 s
      rw [(coupledKineticMatrix_entries L φ q 0 x s).2.1] at hk
      exact hk) u 0
  rw [hlin, hp_indep]

/-- First-order reduced Lagrangian in Case 1 (Section 4.4, Eq. (702)):
$L_{\mathrm{red}}(\dot{\phi}, \phi, x, \dot{x}) = L_2(\dot{\phi}, \phi, x, \dot{x}) -
\dot{\phi}\,\partial_\phi L_1(\dot{\phi}, \phi, x) - \dot{x}\,\partial_x L_1(\dot{\phi}, \phi, x)$,
where $L_1(v, \phi, x) = \int_0^v L_0(s, \phi, x)\,\mathrm{d}s$. -/
noncomputable def coupledReducedLagrangian
    (L₀ : ℝ × ℝ × ℝ → ℝ) (L₂ : ℝ × ℝ × ℝ × ℝ → ℝ)
    (v φ x u : ℝ) : ℝ :=
  let L₁ : ℝ × ℝ × ℝ → ℝ := fun p ↦ ∫ s in (0 : ℝ)..p.1, L₀ (s, p.2.1, p.2.2)
  L₂ (v, φ, x, u) - v * deriv (fun φ' : ℝ ↦ L₁ (v, φ', x)) φ -
    u * deriv (fun x' : ℝ ↦ L₁ (v, φ, x')) x

/-- Coupled Case 1 action reduction by integration by parts (Section 4.4, Eq. (702)):
$\int_a^b (\ddot{\phi}\,L_0(\dot{\phi}, \phi, x) + L_2(\dot{\phi}, \phi, x, \dot{x}))\,\mathrm{d}t
= \int_a^b L_{\mathrm{red}}(\dot{\phi}, \phi, x, \dot{x})\,\mathrm{d}t +
L_1(\dot{\phi}, \phi, x)\big|_a^b$. -/
theorem case1_action_reduction {L₀ : ℝ × ℝ × ℝ → ℝ} {L₂ : ℝ × ℝ × ℝ × ℝ → ℝ}
    {φ x : ℝ → ℝ} (a b : ℝ)
    (hL₀ : ContDiff ℝ 1 L₀) (hL₂ : Continuous L₂)
    (hφ : ContDiff ℝ 2 φ) (hx : ContDiff ℝ 1 x) :
    let L₁ : ℝ × ℝ × ℝ → ℝ := fun p ↦ ∫ s in (0 : ℝ)..p.1, L₀ (s, p.2.1, p.2.2)
    ∫ t in a..b, (deriv (deriv φ) t * L₀ (deriv φ t, φ t, x t) +
        L₂ (deriv φ t, φ t, x t, deriv x t)) =
      (∫ t in a..b, coupledReducedLagrangian L₀ L₂ (deriv φ t) (φ t) (x t) (deriv x t)) +
        L₁ (deriv φ b, φ b, x b) - L₁ (deriv φ a, φ a, x a) := by
  intro L₁
  have hL₁_cd := contDiff_antideriv_triple (n := (1 : ℕ∞)) hL₀
  have hL₁_diff := hL₁_cd.differentiable one_ne_zero
  have hφ1 := hφ.differentiable (by norm_num)
  have hφ2 := hφ.differentiable_deriv_two
  have hx1 := hx.differentiable one_ne_zero
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s ↦ L₁ (deriv φ s, φ s, x s))
      (deriv (deriv φ) t * L₀ (deriv φ t, φ t, x t) +
        deriv φ t * deriv (fun φ' : ℝ ↦ L₁ (deriv φ t, φ', x t)) (φ t) +
        deriv x t * deriv (fun x' : ℝ ↦ L₁ (deriv φ t, φ t, x')) (x t)) t := fun t _ ↦ by
    have hd := hasDerivAt_comp_triple_real (hL₁_diff (deriv φ t, φ t, x t))
      (hφ2 t) (hφ1 t) (hx1 t)
    convert hd using 1
    rw [deriv_triple_first hL₀.continuous (deriv φ t) (φ t) (x t)]; ring
  have hcont_dφ :
      Continuous (fun p : ℝ × ℝ × ℝ ↦ deriv (fun φ' : ℝ ↦ L₁ (p.1, φ', p.2.2)) p.2.1) := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun φ' : ℝ ↦ L₁ (p.1, φ', p.2.2)) p.2.1) =
        fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ L₁ p (0, 1, 0) := funext fun p ↦ by
      have hc : HasDerivAt (fun s : ℝ ↦ (p.1, s, p.2.2)) (0, 1, 0) p.2.1 :=
        (hasDerivAt_const p.2.1 p.1).prodMk
          ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        ((hL₁_diff p).hasFDerivAt.comp_hasDerivAt p.2.1 hc).deriv
    rw [heq]; exact (hL₁_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcont_dx :
      Continuous (fun p : ℝ × ℝ × ℝ ↦ deriv (fun x' : ℝ ↦ L₁ (p.1, p.2.1, x')) p.2.2) := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun x' : ℝ ↦ L₁ (p.1, p.2.1, x')) p.2.2) =
        fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ L₁ p (0, 0, 1) := funext fun p ↦ by
      have hc : HasDerivAt (fun r : ℝ ↦ (p.1, p.2.1, r)) (0, 0, 1) p.2.2 :=
        (hasDerivAt_const p.2.2 p.1).prodMk
          ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        ((hL₁_diff p).hasFDerivAt.comp_hasDerivAt p.2.2 hc).deriv
    rw [heq]; exact (hL₁_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcurve3 : Continuous (fun t : ℝ ↦ (deriv φ t, φ t, x t)) :=
    hφ2.continuous.prodMk (hφ1.continuous.prodMk hx1.continuous)
  have hx_deriv_cont : Continuous (deriv x) := hx.continuous_deriv le_rfl
  have hφ2_deriv_cont : Continuous (deriv (deriv φ)) := (hφ.deriv' (n := 1)).continuous_deriv le_rfl
  have hint_ibp : IntervalIntegrable (fun t ↦
      deriv (deriv φ) t * L₀ (deriv φ t, φ t, x t) +
      deriv φ t * deriv (fun φ' : ℝ ↦ L₁ (deriv φ t, φ', x t)) (φ t) +
      deriv x t * deriv (fun x' : ℝ ↦ L₁ (deriv φ t, φ t, x')) (x t)) volume a b :=
    Continuous.intervalIntegrable (((hφ2_deriv_cont.mul (hL₀.continuous.comp hcurve3)).add
      (hφ2.continuous.mul (hcont_dφ.comp hcurve3))).add
      (hx_deriv_cont.mul (hcont_dx.comp hcurve3))) a b
  have hint_red : IntervalIntegrable (fun t ↦
      coupledReducedLagrangian L₀ L₂ (deriv φ t) (φ t) (x t) (deriv x t)) volume a b :=
    Continuous.intervalIntegrable (((hL₂.comp (hφ2.continuous.prodMk
      (hφ1.continuous.prodMk (hx1.continuous.prodMk hx_deriv_cont)))).sub
      (hφ2.continuous.mul (hcont_dφ.comp hcurve3))).sub
      (hx_deriv_cont.mul (hcont_dx.comp hcurve3))) a b
  have hadd := intervalIntegral.integral_add hint_ibp hint_red
  rw [show (fun t ↦ (deriv (deriv φ) t * L₀ (deriv φ t, φ t, x t) +
          deriv φ t * deriv (fun φ' : ℝ ↦ L₁ (deriv φ t, φ', x t)) (φ t) +
          deriv x t * deriv (fun x' : ℝ ↦ L₁ (deriv φ t, φ t, x')) (x t)) +
        coupledReducedLagrangian L₀ L₂ (deriv φ t) (φ t) (x t) (deriv x t)) =
      fun t ↦ deriv (deriv φ) t * L₀ (deriv φ t, φ t, x t) +
        L₂ (deriv φ t, φ t, x t, deriv x t) from funext fun t ↦ by
      simp only [coupledReducedLagrangian, L₁]; ring,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ibp] at hadd
  rw [hadd, add_sub_assoc, add_comm]

private lemma contDiff_quad_v {F : ℝ × ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2.1, p.2.2.1, p.2.2.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ × ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2.1, p.2.2.1, p.2.2.2)) p.1) =
      fun p : ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ F p (1, 0, 0, 0) := funext fun p ↦ by
    have hc : HasDerivAt (fun u : ℝ ↦ (u, p.2.1, p.2.2.1, p.2.2.2)) (1, 0, 0, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk ((hasDerivAt_const p.1 p.2.1).prodMk
        ((hasDerivAt_const p.1 p.2.2.1).prodMk (hasDerivAt_const p.1 p.2.2.2)))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      ((hF.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.1 hc).deriv
  rw [heq]; exact (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma contDiff_quad_u {F : ℝ × ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ × ℝ ↦
      deriv (fun u ↦ F (p.1, p.2.1, p.2.2.1, u)) p.2.2.2) := by
  have heq : (fun p : ℝ × ℝ × ℝ × ℝ ↦
        deriv (fun u ↦ F (p.1, p.2.1, p.2.2.1, u)) p.2.2.2) =
      fun p : ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ F p (0, 0, 0, 1) := funext fun p ↦ by
    have hc : HasDerivAt (fun u : ℝ ↦ (p.1, p.2.1, p.2.2.1, u)) (0, 0, 0, 1) p.2.2.2 :=
      (hasDerivAt_const p.2.2.2 p.1).prodMk ((hasDerivAt_const p.2.2.2 p.2.1).prodMk
        ((hasDerivAt_const p.2.2.2 p.2.2.1).prodMk (hasDerivAt_id p.2.2.2)))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      ((hF.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.2.2.2 hc).deriv
  rw [heq]; exact (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma deriv_antideriv_triple_symm {L₀ : ℝ × ℝ × ℝ → ℝ} (hL₀ : ContDiff ℝ 2 L₀)
    (v φ x : ℝ) :
    let L₁ : ℝ × ℝ × ℝ → ℝ := fun p ↦ ∫ r in (0 : ℝ)..p.1, L₀ (r, p.2.1, p.2.2)
    deriv (fun r : ℝ ↦ deriv (fun s : ℝ ↦ L₁ (v, s, r)) φ) x =
      deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ L₁ (v, s, r)) x) φ := by
  intro L₁
  have hL₁_cd : ContDiff ℝ 2 L₁ := contDiff_antideriv_triple (n := (2 : ℕ∞)) hL₀
  have hsym := (hL₁_cd.contDiffAt.isSymmSndFDerivAt (n := 2) (by norm_num)
    (x := (v, φ, x))).eq (0, 1, 0) (0, 0, 1)
  have h1 : deriv (fun r : ℝ ↦ deriv (fun s : ℝ ↦ L₁ (v, s, r)) φ) x =
      fderiv ℝ (fderiv ℝ L₁) (v, φ, x) (0, 0, 1) (0, 1, 0) := by
    have heq : (fun r : ℝ ↦ deriv (fun s : ℝ ↦ L₁ (v, s, r)) φ) =
        fun r : ℝ ↦ fderiv ℝ L₁ (v, φ, r) (0, 1, 0) := funext fun r ↦ by
      have hc : HasDerivAt (fun s : ℝ ↦ (v, s, r)) (0, 1, 0) φ :=
        (hasDerivAt_const φ v).prodMk ((hasDerivAt_id φ).prodMk (hasDerivAt_const φ r))
      exact ((hL₁_cd.differentiable (by norm_num) (v, φ, r)).hasFDerivAt.comp_hasDerivAt φ
        hc).deriv
    rw [heq]
    have hc : HasDerivAt (fun r : ℝ ↦ (v, φ, r)) (0, 0, 1) x :=
      (hasDerivAt_const x v).prodMk ((hasDerivAt_const x φ).prodMk (hasDerivAt_id x))
    have hf := ((hL₁_cd.fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero (v, φ, x)).hasFDerivAt.comp_hasDerivAt x hc
    exact ((ContinuousLinearMap.apply ℝ ℝ (0, 1, 0)).hasFDerivAt.comp_hasDerivAt x hf).deriv
  have h2 : deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ L₁ (v, s, r)) x) φ =
      fderiv ℝ (fderiv ℝ L₁) (v, φ, x) (0, 1, 0) (0, 0, 1) := by
    have heq : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ L₁ (v, s, r)) x) =
        fun s : ℝ ↦ fderiv ℝ L₁ (v, s, x) (0, 0, 1) := funext fun s ↦ by
      have hc : HasDerivAt (fun r : ℝ ↦ (v, s, r)) (0, 0, 1) x :=
        (hasDerivAt_const x v).prodMk ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))
      exact ((hL₁_cd.differentiable (by norm_num) (v, s, x)).hasFDerivAt.comp_hasDerivAt x
        hc).deriv
    rw [heq]
    have hc : HasDerivAt (fun s : ℝ ↦ (v, s, x)) (0, 1, 0) φ :=
      (hasDerivAt_const φ v).prodMk ((hasDerivAt_id φ).prodMk (hasDerivAt_const φ x))
    have hf := ((hL₁_cd.fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero (v, φ, x)).hasFDerivAt.comp_hasDerivAt φ hc
    exact ((ContinuousLinearMap.apply ℝ ℝ (0, 0, 1)).hasFDerivAt.comp_hasDerivAt φ hf).deriv
  rw [h1, h2, hsym]

/-- Pointwise Euler--Lagrange reduction in $\phi$ for Case 1 (Section 4.4, line 704):
along any $C^3 \times C^2$ trajectory $(\phi, x)$, the second-order Euler--Lagrange expression in
$\phi$ of $L(\phi, \dot{\phi}, \ddot{\phi}; x, \dot{x}) = \ddot{\phi}\,L_0(\dot{\phi}, \phi, x)
+ L_2(\dot{\phi}, \phi, x, \dot{x})$ coincides identically with the first-order Euler--Lagrange
expression in $\phi$ of `coupledReducedLagrangian L₀ L₂`. -/
theorem case1_eulerLagrange_phi_reduction {L₀ : ℝ × ℝ × ℝ → ℝ} {L₂ : ℝ × ℝ × ℝ × ℝ → ℝ}
    {φ x : ℝ → ℝ} (t : ℝ)
    (hL₀ : ContDiff ℝ 2 L₀) (hL₂ : ContDiff ℝ 2 L₂)
    (hφ : ContDiff ℝ 3 φ) (hx : ContDiff ℝ 2 x) :
    deriv (fun φ' : ℝ ↦ deriv (deriv φ) t * L₀ (deriv φ t, φ', x t) +
        L₂ (deriv φ t, φ', x t, deriv x t)) (φ t) -
      deriv (fun s : ℝ ↦ deriv (fun v' : ℝ ↦ deriv (deriv φ) s * L₀ (v', φ s, x s) +
        L₂ (v', φ s, x s, deriv x s)) (deriv φ s)) t +
      deriv (deriv (fun s : ℝ ↦ deriv (fun a' : ℝ ↦ a' * L₀ (deriv φ s, φ s, x s) +
        L₂ (deriv φ s, φ s, x s, deriv x s)) (deriv (deriv φ) s))) t =
    deriv (fun φ' : ℝ ↦
        coupledReducedLagrangian L₀ L₂ (deriv φ t) φ' (x t) (deriv x t)) (φ t) -
      deriv (fun s : ℝ ↦ deriv (fun v' : ℝ ↦
        coupledReducedLagrangian L₀ L₂ v' (φ s) (x s) (deriv x s)) (deriv φ s)) t := by
  let L₁ : ℝ × ℝ × ℝ → ℝ := fun p ↦ ∫ r in (0 : ℝ)..p.1, L₀ (r, p.2.1, p.2.2)
  let L₁_φ : ℝ × ℝ × ℝ → ℝ := fun p ↦ deriv (fun φ' : ℝ ↦ L₁ (p.1, φ', p.2.2)) p.2.1
  let L₁_x : ℝ × ℝ × ℝ → ℝ := fun p ↦ deriv (fun x' : ℝ ↦ L₁ (p.1, p.2.1, x')) p.2.2
  let L₀_v : ℝ × ℝ × ℝ → ℝ := fun p ↦ deriv (fun u : ℝ ↦ L₀ (u, p.2.1, p.2.2)) p.1
  let L₀_φ : ℝ × ℝ × ℝ → ℝ := fun p ↦ deriv (fun φ' : ℝ ↦ L₀ (p.1, φ', p.2.2)) p.2.1
  let L₀_x : ℝ × ℝ × ℝ → ℝ := fun p ↦ deriv (fun x' : ℝ ↦ L₀ (p.1, p.2.1, x')) p.2.2
  let L₂_v : ℝ × ℝ × ℝ × ℝ → ℝ :=
    fun p ↦ deriv (fun u : ℝ ↦ L₂ (u, p.2.1, p.2.2.1, p.2.2.2)) p.1
  have hL₁_cd := contDiff_antideriv_triple (n := (2 : ℕ∞)) hL₀
  have hL₁_φ_cd : ContDiff ℝ 1 L₁_φ := contDiff_triple_phi hL₁_cd
  have hL₁_x_cd : ContDiff ℝ 1 L₁_x := contDiff_triple_x hL₁_cd
  have hL₁_φ_d := hL₁_φ_cd.differentiable one_ne_zero
  have hL₁_x_d := hL₁_x_cd.differentiable one_ne_zero
  have hL₀_v_d := (contDiff_triple_v hL₀).differentiable one_ne_zero
  have hL₀_φ_d := (contDiff_triple_phi hL₀).differentiable one_ne_zero
  have hL₀_x_d := (contDiff_triple_x hL₀).differentiable one_ne_zero
  have hL₂_v_d := (contDiff_quad_v hL₂).differentiable one_ne_zero
  have hL₀_d := hL₀.differentiable (by norm_num)
  have hL₂_d := hL₂.differentiable (by norm_num)
  have hφ0 := hφ.differentiable (by norm_num)
  have hφ1_cd := hφ.deriv' (n := 2)
  have hφ1 := hφ1_cd.differentiable (by norm_num)
  have hφ2 := hφ1_cd.differentiable_deriv_two
  have hx0 := hx.differentiable (by norm_num)
  have hx1 := (hx.deriv' (n := 1)).differentiable one_ne_zero
  have hmix_vφ : ∀ v φ' x' : ℝ, deriv (fun u : ℝ ↦ L₁_φ (u, φ', x')) v = L₀_φ (v, φ', x') := by
    intro v φ' x'
    have heq : (fun u : ℝ ↦ L₁_φ (u, φ', x')) =
        fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, L₀_φ (r, φ', x') := funext fun u ↦
      deriv_triple_second (hL₀.of_le (by norm_num)) u φ' x'
    rw [heq]
    exact deriv_triple_first (contDiff_triple_phi hL₀).continuous v φ' x'
  have hmix_vx : ∀ v φ' x' : ℝ, deriv (fun u : ℝ ↦ L₁_x (u, φ', x')) v = L₀_x (v, φ', x') := by
    intro v φ' x'
    have heq : (fun u : ℝ ↦ L₁_x (u, φ', x')) =
        fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, L₀_x (r, φ', x') := funext fun u ↦
      deriv_triple_third (hL₀.of_le (by norm_num)) u φ' x'
    rw [heq]
    exact deriv_triple_first (contDiff_triple_x hL₀).continuous v φ' x'
  have hmix_φx : ∀ v φ' x' : ℝ,
      deriv (fun r : ℝ ↦ L₁_φ (v, φ', r)) x' = deriv (fun s : ℝ ↦ L₁_x (v, s, x')) φ' :=
    fun v φ' x' ↦ deriv_antideriv_triple_symm hL₀ v φ' x'
  have hd_L₀_φ : DifferentiableAt ℝ (fun φ' : ℝ ↦ L₀ (deriv φ t, φ', x t)) (φ t) :=
    (hL₀_d (deriv φ t, φ t, x t)).comp (φ t)
      ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
  have hd_L₂_φ : DifferentiableAt ℝ (fun φ' : ℝ ↦ L₂ (deriv φ t, φ', x t, deriv x t)) (φ t) :=
    (hL₂_d (deriv φ t, φ t, x t, deriv x t)).comp (φ t)
      ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk
        ((differentiableAt_const _).prodMk (differentiableAt_const _))))
  have h1_lhs : deriv (fun φ' : ℝ ↦ deriv (deriv φ) t * L₀ (deriv φ t, φ', x t) +
      L₂ (deriv φ t, φ', x t, deriv x t)) (φ t) =
      deriv (deriv φ) t * L₀_φ (deriv φ t, φ t, x t) +
        deriv (fun φ' : ℝ ↦ L₂ (deriv φ t, φ', x t, deriv x t)) (φ t) :=
    ((hd_L₀_φ.hasDerivAt.const_mul (deriv (deriv φ) t)).add hd_L₂_φ.hasDerivAt).deriv
  have h2_fn : (fun s : ℝ ↦ deriv (fun v' : ℝ ↦ deriv (deriv φ) s * L₀ (v', φ s, x s) +
      L₂ (v', φ s, x s, deriv x s)) (deriv φ s)) =
      fun s : ℝ ↦ deriv (deriv φ) s * L₀_v (deriv φ s, φ s, x s) +
        L₂_v (deriv φ s, φ s, x s, deriv x s) := funext fun s ↦ by
    have hd_L₀_v : DifferentiableAt ℝ (fun v' : ℝ ↦ L₀ (v', φ s, x s)) (deriv φ s) :=
      (hL₀_d (deriv φ s, φ s, x s)).comp (deriv φ s)
        (differentiableAt_id.prodMk ((differentiableAt_const _).prodMk (differentiableAt_const _)))
    have hd_L₂_v : DifferentiableAt ℝ (fun v' : ℝ ↦ L₂ (v', φ s, x s, deriv x s)) (deriv φ s) :=
      (hL₂_d (deriv φ s, φ s, x s, deriv x s)).comp (deriv φ s)
        (differentiableAt_id.prodMk ((differentiableAt_const _).prodMk
          ((differentiableAt_const _).prodMk (differentiableAt_const _))))
    exact ((hd_L₀_v.hasDerivAt.const_mul (deriv (deriv φ) s)).add hd_L₂_v.hasDerivAt).deriv
  have h3_inner : (fun s : ℝ ↦ deriv (fun a' : ℝ ↦ a' * L₀ (deriv φ s, φ s, x s) +
      L₂ (deriv φ s, φ s, x s, deriv x s)) (deriv (deriv φ) s)) =
      fun s : ℝ ↦ L₀ (deriv φ s, φ s, x s) := by ext s; simp
  have h3_d1 : deriv (fun s : ℝ ↦ L₀ (deriv φ s, φ s, x s)) =
      fun s : ℝ ↦ deriv (deriv φ) s * L₀_v (deriv φ s, φ s, x s) +
        deriv φ s * L₀_φ (deriv φ s, φ s, x s) +
        deriv x s * L₀_x (deriv φ s, φ s, x s) := funext fun s ↦ by
    rw [(hasDerivAt_comp_triple_real (hL₀_d (deriv φ s, φ s, x s))
      (hφ1 s) (hφ0 s) (hx0 s)).deriv]; ring
  have hd_prod1 : DifferentiableAt ℝ (fun s ↦ deriv (deriv φ) s * L₀_v (deriv φ s, φ s, x s)) t :=
    (hφ2 t).mul ((hL₀_v_d (deriv φ t, φ t, x t)).comp (g := L₀_v) t
      ((hφ1 t).prodMk ((hφ0 t).prodMk (hx0 t))))
  have hd_prod2 : DifferentiableAt ℝ (fun s ↦ L₂_v (deriv φ s, φ s, x s, deriv x s)) t :=
    (hL₂_v_d (deriv φ t, φ t, x t, deriv x t)).comp (g := L₂_v) t
      ((hφ1 t).prodMk ((hφ0 t).prodMk ((hx0 t).prodMk (hx1 t))))
  have hd_prod3 : DifferentiableAt ℝ (fun s ↦ deriv φ s * L₀_φ (deriv φ s, φ s, x s)) t :=
    (hφ1 t).mul ((hL₀_φ_d (deriv φ t, φ t, x t)).comp (g := L₀_φ) t
      ((hφ1 t).prodMk ((hφ0 t).prodMk (hx0 t))))
  have hd_prod4 : DifferentiableAt ℝ (fun s ↦ deriv x s * L₀_x (deriv φ s, φ s, x s)) t :=
    (hx1 t).mul ((hL₀_x_d (deriv φ t, φ t, x t)).comp (g := L₀_x) t
      ((hφ1 t).prodMk ((hφ0 t).prodMk (hx0 t))))
  have hd_L1φ : DifferentiableAt ℝ (fun s ↦ L₁_φ (deriv φ s, φ s, x s)) t :=
    (hL₁_φ_d (deriv φ t, φ t, x t)).comp (g := L₁_φ) t
      ((hφ1 t).prodMk ((hφ0 t).prodMk (hx0 t)))
  have h1_rhs : deriv (fun φ' : ℝ ↦
      coupledReducedLagrangian L₀ L₂ (deriv φ t) φ' (x t) (deriv x t)) (φ t) =
      deriv (fun φ' : ℝ ↦ L₂ (deriv φ t, φ', x t, deriv x t)) (φ t) -
        deriv φ t * deriv (fun φ' : ℝ ↦ L₁_φ (deriv φ t, φ', x t)) (φ t) -
        deriv x t * deriv (fun φ' : ℝ ↦ L₁_x (deriv φ t, φ', x t)) (φ t) := by
    have hd_1φ : DifferentiableAt ℝ (fun φ' : ℝ ↦ L₁_φ (deriv φ t, φ', x t)) (φ t) :=
      (hL₁_φ_d (deriv φ t, φ t, x t)).comp (g := L₁_φ) (φ t)
        ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
    have hd_1x : DifferentiableAt ℝ (fun φ' : ℝ ↦ L₁_x (deriv φ t, φ', x t)) (φ t) :=
      (hL₁_x_d (deriv φ t, φ t, x t)).comp (g := L₁_x) (φ t)
        ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
    have hfun : (fun φ' : ℝ ↦ coupledReducedLagrangian L₀ L₂ (deriv φ t) φ' (x t) (deriv x t)) =
        fun φ' ↦ L₂ (deriv φ t, φ', x t, deriv x t) - deriv φ t * L₁_φ (deriv φ t, φ', x t) -
          deriv x t * L₁_x (deriv φ t, φ', x t) := rfl
    rw [hfun]
    exact ((hd_L₂_φ.hasDerivAt.sub (hd_1φ.hasDerivAt.const_mul (deriv φ t))).sub
      (hd_1x.hasDerivAt.const_mul (deriv x t))).deriv
  have h2_rhs_fn : (fun s : ℝ ↦ deriv (fun v' : ℝ ↦
      coupledReducedLagrangian L₀ L₂ v' (φ s) (x s) (deriv x s)) (deriv φ s)) =
      fun s : ℝ ↦ L₂_v (deriv φ s, φ s, x s, deriv x s) - L₁_φ (deriv φ s, φ s, x s) -
        deriv φ s * L₀_φ (deriv φ s, φ s, x s) - deriv x s * L₀_x (deriv φ s, φ s, x s) :=
    funext fun s ↦ by
      have hd_L₂_v : DifferentiableAt ℝ (fun v' : ℝ ↦ L₂ (v', φ s, x s, deriv x s)) (deriv φ s) :=
        (hL₂_d (deriv φ s, φ s, x s, deriv x s)).comp (deriv φ s)
          (differentiableAt_id.prodMk ((differentiableAt_const _).prodMk
            ((differentiableAt_const _).prodMk (differentiableAt_const _))))
      have hd_1φ : DifferentiableAt ℝ (fun v' : ℝ ↦ L₁_φ (v', φ s, x s)) (deriv φ s) :=
        (hL₁_φ_d (deriv φ s, φ s, x s)).comp (g := L₁_φ) (deriv φ s)
          (differentiableAt_id.prodMk
            ((differentiableAt_const _).prodMk (differentiableAt_const _)))
      have hd_1x : DifferentiableAt ℝ (fun v' : ℝ ↦ L₁_x (v', φ s, x s)) (deriv φ s) :=
        (hL₁_x_d (deriv φ s, φ s, x s)).comp (g := L₁_x) (deriv φ s)
          (differentiableAt_id.prodMk
            ((differentiableAt_const _).prodMk (differentiableAt_const _)))
      have hmul : HasDerivAt (fun v' ↦ v' * L₁_φ (v', φ s, x s))
          (1 * L₁_φ (deriv φ s, φ s, x s) +
            deriv φ s * deriv (fun v' ↦ L₁_φ (v', φ s, x s)) (deriv φ s))
          (deriv φ s) := (hasDerivAt_id (deriv φ s)).mul hd_1φ.hasDerivAt
      have hd := ((hd_L₂_v.hasDerivAt.sub hmul).sub
        (hd_1x.hasDerivAt.const_mul (deriv x s))).deriv
      change deriv (fun v' ↦ L₂ (v', φ s, x s, deriv x s) - v' * L₁_φ (v', φ s, x s) -
        deriv x s * L₁_x (v', φ s, x s)) (deriv φ s) = _
      have heq_f : (fun v' ↦ L₂ (v', φ s, x s, deriv x s) - v' * L₁_φ (v', φ s, x s) -
          deriv x s * L₁_x (v', φ s, x s)) =
          ((fun v' ↦ L₂ (v', φ s, x s, deriv x s)) - fun v' ↦ v' * L₁_φ (v', φ s, x s)) -
            fun v' ↦ deriv x s * L₁_x (v', φ s, x s) := rfl
      rw [heq_f, hd, hmix_vφ, hmix_vx]; ring
  have hL1φ_deriv : deriv (fun s : ℝ ↦ L₁_φ (deriv φ s, φ s, x s)) t =
      deriv (deriv φ) t * L₀_φ (deriv φ t, φ t, x t) +
        deriv φ t * deriv (fun φ' : ℝ ↦ L₁_φ (deriv φ t, φ', x t)) (φ t) +
        deriv x t * deriv (fun x' : ℝ ↦ L₁_φ (deriv φ t, φ t, x')) (x t) := by
    rw [(hasDerivAt_comp_triple_real (hL₁_φ_d (deriv φ t, φ t, x t))
      (hφ1 t) (hφ0 t) (hx0 t)).deriv, hmix_vφ]; ring
  rw [h1_lhs, h2_fn, h3_inner, h3_d1, h1_rhs, h2_rhs_fn]
  have hd_lhs2 : deriv (fun s ↦ deriv (deriv φ) s * L₀_v (deriv φ s, φ s, x s) +
      L₂_v (deriv φ s, φ s, x s, deriv x s)) t =
      deriv (fun s ↦ deriv (deriv φ) s * L₀_v (deriv φ s, φ s, x s)) t +
        deriv (fun s ↦ L₂_v (deriv φ s, φ s, x s, deriv x s)) t :=
    (hd_prod1.hasDerivAt.add hd_prod2.hasDerivAt).deriv
  have hd_lhs3 : deriv (fun s ↦ deriv (deriv φ) s * L₀_v (deriv φ s, φ s, x s) +
      deriv φ s * L₀_φ (deriv φ s, φ s, x s) + deriv x s * L₀_x (deriv φ s, φ s, x s)) t =
      deriv (fun s ↦ deriv (deriv φ) s * L₀_v (deriv φ s, φ s, x s)) t +
        deriv (fun s ↦ deriv φ s * L₀_φ (deriv φ s, φ s, x s)) t +
        deriv (fun s ↦ deriv x s * L₀_x (deriv φ s, φ s, x s)) t :=
    ((hd_prod1.hasDerivAt.add hd_prod3.hasDerivAt).add hd_prod4.hasDerivAt).deriv
  have hd_rhs2 : deriv (fun s ↦ L₂_v (deriv φ s, φ s, x s, deriv x s) -
      L₁_φ (deriv φ s, φ s, x s) - deriv φ s * L₀_φ (deriv φ s, φ s, x s) -
      deriv x s * L₀_x (deriv φ s, φ s, x s)) t =
      deriv (fun s ↦ L₂_v (deriv φ s, φ s, x s, deriv x s)) t -
        deriv (fun s ↦ L₁_φ (deriv φ s, φ s, x s)) t -
        deriv (fun s ↦ deriv φ s * L₀_φ (deriv φ s, φ s, x s)) t -
        deriv (fun s ↦ deriv x s * L₀_x (deriv φ s, φ s, x s)) t :=
    (((hd_prod2.hasDerivAt.sub hd_L1φ.hasDerivAt).sub hd_prod3.hasDerivAt).sub
      hd_prod4.hasDerivAt).deriv
  rw [hd_lhs2, hd_lhs3, hd_rhs2, hL1φ_deriv, hmix_φx]
  ring

/-- Pointwise Euler--Lagrange reduction in $x$ for Case 1 (Section 4.4, line 704):
along any $C^2 \times C^2$ trajectory $(\phi, x)$, the first-order Euler--Lagrange expression in
$x$ of $L(\phi, \dot{\phi}, \ddot{\phi}; x, \dot{x}) = \ddot{\phi}\,L_0(\dot{\phi}, \phi, x)
+ L_2(\dot{\phi}, \phi, x, \dot{x})$ coincides identically with the first-order Euler--Lagrange
expression in $x$ of `coupledReducedLagrangian L₀ L₂`. -/
theorem case1_eulerLagrange_x_reduction {L₀ : ℝ × ℝ × ℝ → ℝ} {L₂ : ℝ × ℝ × ℝ × ℝ → ℝ}
    {φ x : ℝ → ℝ} (t : ℝ)
    (hL₀ : ContDiff ℝ 2 L₀) (hL₂ : ContDiff ℝ 2 L₂)
    (hφ : ContDiff ℝ 2 φ) (hx : ContDiff ℝ 2 x) :
    deriv (fun x' : ℝ ↦ deriv (deriv φ) t * L₀ (deriv φ t, φ t, x') +
        L₂ (deriv φ t, φ t, x', deriv x t)) (x t) -
      deriv (fun s : ℝ ↦ deriv (fun u' : ℝ ↦ deriv (deriv φ) s * L₀ (deriv φ s, φ s, x s) +
        L₂ (deriv φ s, φ s, x s, u')) (deriv x s)) t =
    deriv (fun x' : ℝ ↦
        coupledReducedLagrangian L₀ L₂ (deriv φ t) (φ t) x' (deriv x t)) (x t) -
      deriv (fun s : ℝ ↦ deriv (fun u' : ℝ ↦
        coupledReducedLagrangian L₀ L₂ (deriv φ s) (φ s) (x s) u') (deriv x s)) t := by
  let L₁ : ℝ × ℝ × ℝ → ℝ := fun p ↦ ∫ r in (0 : ℝ)..p.1, L₀ (r, p.2.1, p.2.2)
  let L₁_φ : ℝ × ℝ × ℝ → ℝ := fun p ↦ deriv (fun φ' : ℝ ↦ L₁ (p.1, φ', p.2.2)) p.2.1
  let L₁_x : ℝ × ℝ × ℝ → ℝ := fun p ↦ deriv (fun x' : ℝ ↦ L₁ (p.1, p.2.1, x')) p.2.2
  let L₀_x : ℝ × ℝ × ℝ → ℝ := fun p ↦ deriv (fun x' : ℝ ↦ L₀ (p.1, p.2.1, x')) p.2.2
  let L₂_u : ℝ × ℝ × ℝ × ℝ → ℝ :=
    fun p ↦ deriv (fun u : ℝ ↦ L₂ (p.1, p.2.1, p.2.2.1, u)) p.2.2.2
  have hL₁_cd := contDiff_antideriv_triple (n := (2 : ℕ∞)) hL₀
  have hL₁_φ_cd : ContDiff ℝ 1 L₁_φ := contDiff_triple_phi hL₁_cd
  have hL₁_x_cd : ContDiff ℝ 1 L₁_x := contDiff_triple_x hL₁_cd
  have hL₁_φ_d := hL₁_φ_cd.differentiable one_ne_zero
  have hL₁_x_d := hL₁_x_cd.differentiable one_ne_zero
  have hL₂_u_d := (contDiff_quad_u hL₂).differentiable one_ne_zero
  have hL₀_d := hL₀.differentiable (by norm_num)
  have hL₂_d := hL₂.differentiable (by norm_num)
  have hφ0 := hφ.differentiable (by norm_num)
  have hφ1 := (hφ.deriv' (n := 1)).differentiable one_ne_zero
  have hx0 := hx.differentiable (by norm_num)
  have hx1 := (hx.deriv' (n := 1)).differentiable one_ne_zero
  have hmix_vx : ∀ v φ' x' : ℝ, deriv (fun u : ℝ ↦ L₁_x (u, φ', x')) v = L₀_x (v, φ', x') := by
    intro v φ' x'
    have heq : (fun u : ℝ ↦ L₁_x (u, φ', x')) =
        fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, L₀_x (r, φ', x') := funext fun u ↦
      deriv_triple_third (hL₀.of_le (by norm_num)) u φ' x'
    rw [heq]
    exact deriv_triple_first (contDiff_triple_x hL₀).continuous v φ' x'
  have hmix_φx : ∀ v φ' x' : ℝ,
      deriv (fun r : ℝ ↦ L₁_φ (v, φ', r)) x' = deriv (fun s : ℝ ↦ L₁_x (v, s, x')) φ' :=
    fun v φ' x' ↦ deriv_antideriv_triple_symm hL₀ v φ' x'
  have hd_L₀_x : DifferentiableAt ℝ (fun x' : ℝ ↦ L₀ (deriv φ t, φ t, x')) (x t) :=
    (hL₀_d (deriv φ t, φ t, x t)).comp (x t)
      ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))
  have hd_L₂_x : DifferentiableAt ℝ (fun x' : ℝ ↦ L₂ (deriv φ t, φ t, x', deriv x t)) (x t) :=
    (hL₂_d (deriv φ t, φ t, x t, deriv x t)).comp (x t)
      ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
        (differentiableAt_id.prodMk (differentiableAt_const _))))
  have h1_lhs : deriv (fun x' : ℝ ↦ deriv (deriv φ) t * L₀ (deriv φ t, φ t, x') +
      L₂ (deriv φ t, φ t, x', deriv x t)) (x t) =
      deriv (deriv φ) t * L₀_x (deriv φ t, φ t, x t) +
        deriv (fun x' : ℝ ↦ L₂ (deriv φ t, φ t, x', deriv x t)) (x t) :=
    ((hd_L₀_x.hasDerivAt.const_mul (deriv (deriv φ) t)).add hd_L₂_x.hasDerivAt).deriv
  have h2_lhs_fn : (fun s : ℝ ↦ deriv (fun u' : ℝ ↦ deriv (deriv φ) s * L₀ (deriv φ s, φ s, x s) +
      L₂ (deriv φ s, φ s, x s, u')) (deriv x s)) =
      fun s : ℝ ↦ L₂_u (deriv φ s, φ s, x s, deriv x s) := funext fun s ↦ by
    rw [deriv_const_add]
  have h1_rhs : deriv (fun x' : ℝ ↦
      coupledReducedLagrangian L₀ L₂ (deriv φ t) (φ t) x' (deriv x t)) (x t) =
      deriv (fun x' : ℝ ↦ L₂ (deriv φ t, φ t, x', deriv x t)) (x t) -
        deriv φ t * deriv (fun x' : ℝ ↦ L₁_φ (deriv φ t, φ t, x')) (x t) -
        deriv x t * deriv (fun x' : ℝ ↦ L₁_x (deriv φ t, φ t, x')) (x t) := by
    have hd_1φ : DifferentiableAt ℝ (fun x' : ℝ ↦ L₁_φ (deriv φ t, φ t, x')) (x t) :=
      (hL₁_φ_d (deriv φ t, φ t, x t)).comp (g := L₁_φ) (x t)
        ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))
    have hd_1x : DifferentiableAt ℝ (fun x' : ℝ ↦ L₁_x (deriv φ t, φ t, x')) (x t) :=
      (hL₁_x_d (deriv φ t, φ t, x t)).comp (g := L₁_x) (x t)
        ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))
    have hfun : (fun x' : ℝ ↦ coupledReducedLagrangian L₀ L₂ (deriv φ t) (φ t) x' (deriv x t)) =
        fun x' ↦ L₂ (deriv φ t, φ t, x', deriv x t) - deriv φ t * L₁_φ (deriv φ t, φ t, x') -
          deriv x t * L₁_x (deriv φ t, φ t, x') := rfl
    rw [hfun]
    exact ((hd_L₂_x.hasDerivAt.sub (hd_1φ.hasDerivAt.const_mul (deriv φ t))).sub
      (hd_1x.hasDerivAt.const_mul (deriv x t))).deriv
  have h2_rhs_fn : (fun s : ℝ ↦ deriv (fun u' : ℝ ↦
      coupledReducedLagrangian L₀ L₂ (deriv φ s) (φ s) (x s) u') (deriv x s)) =
      fun s : ℝ ↦ L₂_u (deriv φ s, φ s, x s, deriv x s) - L₁_x (deriv φ s, φ s, x s) :=
    funext fun s ↦ by
      have hd_L₂_u : DifferentiableAt ℝ (fun u' : ℝ ↦ L₂ (deriv φ s, φ s, x s, u')) (deriv x s) :=
        (hL₂_d (deriv φ s, φ s, x s, deriv x s)).comp (deriv x s)
          ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
            ((differentiableAt_const _).prodMk differentiableAt_id)))
      have hd_u : HasDerivAt (fun u' : ℝ ↦ u' * L₁_x (deriv φ s, φ s, x s))
          (1 * L₁_x (deriv φ s, φ s, x s)) (deriv x s) :=
        (hasDerivAt_id (deriv x s)).mul_const (L₁_x (deriv φ s, φ s, x s))
      have hd := ((hd_L₂_u.hasDerivAt.sub_const
        (deriv φ s * L₁_φ (deriv φ s, φ s, x s))).sub hd_u).deriv
      change deriv (fun u' ↦ L₂ (deriv φ s, φ s, x s, u') -
        deriv φ s * L₁_φ (deriv φ s, φ s, x s) - u' * L₁_x (deriv φ s, φ s, x s)) (deriv x s) = _
      have heq_f : (fun u' ↦ L₂ (deriv φ s, φ s, x s, u') -
          deriv φ s * L₁_φ (deriv φ s, φ s, x s) - u' * L₁_x (deriv φ s, φ s, x s)) =
          (fun u' ↦ L₂ (deriv φ s, φ s, x s, u') - deriv φ s * L₁_φ (deriv φ s, φ s, x s)) -
            fun u' ↦ u' * L₁_x (deriv φ s, φ s, x s) := rfl
      rw [heq_f, hd]; ring
  have hd_L₂u : DifferentiableAt ℝ (fun s ↦ L₂_u (deriv φ s, φ s, x s, deriv x s)) t :=
    (hL₂_u_d (deriv φ t, φ t, x t, deriv x t)).comp (g := L₂_u) t
      ((hφ1 t).prodMk ((hφ0 t).prodMk ((hx0 t).prodMk (hx1 t))))
  have hd_L1x : DifferentiableAt ℝ (fun s ↦ L₁_x (deriv φ s, φ s, x s)) t :=
    (hL₁_x_d (deriv φ t, φ t, x t)).comp (g := L₁_x) t
      ((hφ1 t).prodMk ((hφ0 t).prodMk (hx0 t)))
  have hL1x_deriv : deriv (fun s : ℝ ↦ L₁_x (deriv φ s, φ s, x s)) t =
      deriv (deriv φ) t * L₀_x (deriv φ t, φ t, x t) +
        deriv φ t * deriv (fun φ' : ℝ ↦ L₁_x (deriv φ t, φ', x t)) (φ t) +
        deriv x t * deriv (fun x' : ℝ ↦ L₁_x (deriv φ t, φ t, x')) (x t) := by
    rw [(hasDerivAt_comp_triple_real (hL₁_x_d (deriv φ t, φ t, x t))
      (hφ1 t) (hφ0 t) (hx0 t)).deriv, hmix_vx]; ring
  rw [h1_lhs, h2_lhs_fn, h1_rhs, h2_rhs_fn, deriv_fun_sub hd_L₂u hd_L1x, hL1x_deriv, hmix_φx]
  ring

end DegenerateCoupling

end Papers.arxiv_2211_14319
