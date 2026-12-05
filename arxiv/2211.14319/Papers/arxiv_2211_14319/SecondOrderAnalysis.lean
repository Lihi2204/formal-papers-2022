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

public import PaperLib.Dynamics.Hamiltonian.HigherEulerLagrange
public import PaperLib.Dynamics.Hamiltonian.Ostrogradsky
public import PaperLib.Dynamics.Hamiltonian.DegenerateLagrangian
public import PaperLib.Dynamics.Hamiltonian.DiracConstraints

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
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hamiltonian Analysis of Single-Variable Second-Order Lagrangians

Formalization under standard Lean axioms of Sections 4.1 and 4.2 (`\label{sec:hamanalysis}`,
lines 511–566) of Eleonora Svanberg's thesis *Theories with higher-order time derivatives and the
Ostrogradsky ghost* (`arXiv:2211.14319v1`). Coupled second-order systems (Sections 4.3 and 4.4)
are formalized in `Papers.arxiv-2211.14319.CoupledSecondOrderAnalysis`.

The module carries out the Dirac--Bergmann Hamiltonian constraint analysis for single-variable
second-order Lagrangians in both the non-degenerate and degenerate regimes:
1. **Non-degenerate single variable** (Section 4.1, `\label{sec:nondegsingle}`): introducing
   $q = \dot{\phi}$ and a Lagrange multiplier $\lambda$ on $(\phi, q, \lambda)$, inverting
   $p = \partial_{\dot{q}} L(\phi, q, \dot{q})$ locally for $\dot{q}(p, q, \phi)$ when
   $\partial^2 L / \partial \dot{q}^2 \neq 0$, constructing the repaired total Hamiltonian $H_T$,
   proving that the primary constraints $(\Lambda, \psi) = (P_\lambda, P_\phi - \lambda)$ have
   invertible Dirac bracket matrix $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ and uniquely
   fix $(\mu, \nu)$ without constraining $P_\phi$, and establishing unboundedness from below in
   $P_\phi$ whenever $q \neq 0$.
2. **Degenerate single variable** (Section 4.2): showing that $\partial^2 L / \partial
   \ddot{\phi}^2 = 0$ forces the affine form $L(\ddot{\phi}, \dot{\phi}, \phi) =
   \ddot{\phi}\,L_0(\dot{\phi}, \phi) + L_2(\dot{\phi}, \phi)$, reducing both the action and
   Euler--Lagrange equations by integration by parts to first order via
   $L_1(\dot{\phi}, \phi) = \int_0^{\dot{\phi}} L_0(u, \phi)\,\mathrm{d}u$, proving the
   Hamiltonian counterpart in which the third primary constraint $\chi_p = p - L_0(q, \phi)$
   generates the secondary constraint $\Theta = P_\phi - (\partial_q L_2 - q\,\partial_\phi L_0)$
   restricting $P_\phi$ and uniquely fixing all three multipliers $(\mu, \nu, \sigma)$ whenever
   $\{\Theta, \chi_p\} \neq 0$, and verifying the entire chain on a concrete benchmark witness.

## Main declarations

- **Section 4.1 (`Non-degenerate single variable`)**: `secondOrderEL_expanded_eq`,
  `secondOrderEL_plus_sign_counterexample`, `singleAugLagrangian`, `singleAugLagrangian_def`,
  `singleAugLagrangian_apply`, `singleAugLagrangian_eq_scalarLagrangeMultiplierLagrangian`,
  `canonicalMomenta_singleAugLagrangian`, `singleLambdaConstraint`, `singlePsiConstraint`,
  `singlePrimaryConstraints`, `diracBracketMatrix_singlePrimaryConstraints`,
  `det_diracBracketMatrix_singlePrimaryConstraints`, `exists_local_single_velocity_inverse`,
  `singleBaseHamiltonian`, `singleTotalHamiltonian`, `singleTotalHamiltonian_eq_legendre`,
  `singleTotalHamiltonian_omitted_L_counterexample`, `singleTotalHamiltonian_dirac_consistency`,
  `singleTotalHamiltonian_not_bddBelow_on_constraintSurface`.
- **Section 4.2 (`Degenerate single variable`)**: `degenerateSingle_affine_decomposition`,
  `singleReducedLagrangian`, `degenerateSingle_action_reduction`,
  `degenerateSingle_eulerLagrange_reduction`, `degenerateSingleChiP`,
  `degenerateSinglePrimaryConstraints`, `degenerateSingleSecondaryConstraint`,
  `degenerateSingle_dirac_consistency`, `degenerateSingleBenchmarkLagrangian`,
  `degenerateSingleBenchmark_properties`.

## Source correspondence

Corresponds to `text.tex`, Section 4 (`\label{sec:hamanalysis}`,
lines 511–566):
- Section 4.1 (`\label{sec:nondegsingle}`, `\label{eq:L2}`, `\label{eq:Hdeg}`, `\label{eq:H2}`,
  lines 516–552): `secondOrderEL_expanded_eq`, `singleAugLagrangian`,
  `canonicalMomenta_singleAugLagrangian`, `diracBracketMatrix_singlePrimaryConstraints`,
  `exists_local_single_velocity_inverse`, `singleTotalHamiltonian_eq_legendre`,
  `singleTotalHamiltonian_dirac_consistency`,
  `singleTotalHamiltonian_not_bddBelow_on_constraintSurface`.
- Section 4.2 (lines 556–566): `degenerateSingle_affine_decomposition`,
  `degenerateSingle_action_reduction`, `degenerateSingle_eulerLagrange_reduction`,
  `degenerateSingle_dirac_consistency`, `degenerateSingleBenchmark_properties`.

## Formalization notes

- In Section 4.1, equation `\eqref{eq:L2}` (line 519) displays a plus sign inside the curly
  brackets, $\frac{\partial L}{\partial \phi} - \frac{\mathrm{d}}{\mathrm{d}t}\left\{
  \left(\frac{\partial L}{\partial \dot{\phi}}\right) + \frac{\mathrm{d}}{\mathrm{d}t}
  \left(\frac{\partial L}{\partial \ddot{\phi}}\right)\right\} = 0$; the true second-order
  Euler--Lagrange equation has a minus sign inside the curly brackets, matching the physical
  Ostrogradsky momentum $P_0 = \partial_{\dot{\phi}} L - \frac{\mathrm{d}}{\mathrm{d}t}
  \partial_{\ddot{\phi}} L$ (`secondOrderEL_expanded_eq` and
  `secondOrderEL_plus_sign_counterexample`).
- In Section 4.1, the second line of equation `\eqref{eq:H2}` (line 542) writes
  $H_T = P_\phi q + p\dot{q} + (\dot{\lambda} + \mu)\Lambda + (\dot{\phi} - q + \nu)\psi$,
  omitting the $-L(\dot{q}, q, \phi)$ term present in the first line of `\eqref{eq:H2}`
  (and in the coupled analogue `\eqref{eq:Hcouple}`); the repaired total Hamiltonian includes
  $-L(\dot{q}, q, \phi)$ (`singleTotalHamiltonian_eq_legendre` and
  `singleTotalHamiltonian_omitted_L_counterexample`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix Topology
open Dynamics

namespace Papers.arxiv_2211_14319

/-! ### Private Calculus and Phase-Space Helpers -/

private lemma iteratedDeriv_two_eq (φ : ℝ → ℝ) :
    iteratedDeriv 2 φ = deriv (deriv φ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma deriv_linear (a b x : ℝ) :
    deriv (fun s : ℝ ↦ a * s + b) x = a := by
  rw [deriv_add_const, deriv_const_mul_field, deriv_id'']
  ring

private lemma fderiv_apply_one {g : ℝ → ℝ} {x : ℝ} (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ g x 1 = deriv g x := by
  have h := DFunLike.congr_fun hg.hasDerivAt.hasFDerivAt.fderiv 1
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h
  exact h

private lemma fderiv_fin_apply {k : ℕ} {F : (Fin (k + 1) → ℝ) → ℝ} {u : Fin (k + 1) → ℝ}
    (hF : DifferentiableAt ℝ F u) (v : Fin (k + 1) → ℝ) :
    fderiv ℝ F u v = ∑ j : Fin (k + 1), scalarJetPartial F u j * v j := by
  have hv : v = ∑ j : Fin (k + 1), Pi.single j (v j) := by
    ext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · exact fun j _ hji ↦ Pi.single_eq_of_ne hji.symm _
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  conv_lhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hFu : HasFDerivAt F (fderiv ℝ F u) (Function.update u j (u j)) := by
    rw [Function.update_eq_self]; exact hF.hasFDerivAt
  have hupd : HasDerivAt (fun s : ℝ ↦ Function.update u j s) (Pi.single j 1) (u j) := by
    convert (hasFDerivAt_update u (i := j) (u j)).hasDerivAt using 1
    ext r; by_cases hri : r = j <;> simp [hri]
  have hsingle : fderiv ℝ F u (Pi.single j (v j)) =
      v j * fderiv ℝ F u (Pi.single j 1) := by
    have hvj : Pi.single j (v j) = v j • Pi.single j (1 : ℝ) := by
      ext i; by_cases hij : i = j <;> simp [hij]
    rw [hvj, map_smul, smul_eq_mul]
  have hd_eq : fderiv ℝ F u (Pi.single j 1) = deriv (fun v : ℝ ↦ F (Function.update u j v)) (u j) :=
    (hFu.comp_hasDerivAt (u j) hupd).deriv.symm
  rw [hsingle, scalarJetPartial_apply, hd_eq]; ring

private lemma coordPosPartial_comp_fin {m k : ℕ} {F : (Fin (k + 1) → ℝ) → ℝ}
    {g : (Fin m → ℝ) × (Fin m → ℝ) → (Fin (k + 1) → ℝ)} {w : (Fin m → ℝ) × (Fin m → ℝ)}
    (hF : DifferentiableAt ℝ F (g w)) (hg : DifferentiableAt ℝ g w) (i : Fin m) :
    coordPosPartial i (fun w' ↦ F (g w')) w =
      ∑ j : Fin (k + 1), scalarJetPartial F (g w) j * coordPosPartial i (fun w' ↦ g w' j) w := by
  change coordPosPartial i (F ∘ g) w = _
  rw [coordPosPartial_eq_fderiv (hF.comp w hg) i, fderiv_comp w hF hg,
    ContinuousLinearMap.comp_apply, fderiv_fin_apply hF]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hgj : DifferentiableAt ℝ (fun w' ↦ g w' j) w := (differentiableAt_pi.mp hg) j
  rw [coordPosPartial_eq_fderiv hgj i]
  have hproj : fderiv ℝ (fun w' ↦ g w' j) w =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) j).comp
        (fderiv ℝ g w) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) j).hasFDerivAt.comp w
      hg.hasFDerivAt).fderiv
  rw [hproj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

private lemma coordVelPartial_comp_fin {m k : ℕ} {F : (Fin (k + 1) → ℝ) → ℝ}
    {g : (Fin m → ℝ) × (Fin m → ℝ) → (Fin (k + 1) → ℝ)} {w : (Fin m → ℝ) × (Fin m → ℝ)}
    (hF : DifferentiableAt ℝ F (g w)) (hg : DifferentiableAt ℝ g w) (i : Fin m) :
    coordVelPartial i (fun w' ↦ F (g w')) w =
      ∑ j : Fin (k + 1), scalarJetPartial F (g w) j * coordVelPartial i (fun w' ↦ g w' j) w := by
  change coordVelPartial i (F ∘ g) w = _
  rw [coordVelPartial_eq_fderiv (hF.comp w hg) i, fderiv_comp w hF hg,
    ContinuousLinearMap.comp_apply, fderiv_fin_apply hF]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hgj : DifferentiableAt ℝ (fun w' ↦ g w' j) w := (differentiableAt_pi.mp hg) j
  rw [coordVelPartial_eq_fderiv hgj i]
  have hproj : fderiv ℝ (fun w' ↦ g w' j) w =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) j).comp
        (fderiv ℝ g w) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) j).hasFDerivAt.comp w
      hg.hasFDerivAt).fderiv
  rw [hproj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

private lemma scalarJetPartial_comp_fin {n k : ℕ} {F : (Fin (k + 1) → ℝ) → ℝ}
    {g : (Fin (n + 1) → ℝ) → (Fin (k + 1) → ℝ)} {u : Fin (n + 1) → ℝ}
    (hF : DifferentiableAt ℝ F (g u)) (hg : DifferentiableAt ℝ g u) (i : Fin (n + 1)) :
    scalarJetPartial (fun u' ↦ F (g u')) u i =
      ∑ j : Fin (k + 1), scalarJetPartial F (g u) j * scalarJetPartial (fun u' ↦ g u' j) u i := by
  rw [scalarJetPartial_apply]
  have hupd : HasDerivAt (fun s : ℝ ↦ Function.update u i s) (Pi.single i 1) (u i) := by
    convert (hasFDerivAt_update u (i := i) (u i)).hasDerivAt using 1
    ext r; by_cases hri : r = i <;> simp [hri]
  have hgu : HasFDerivAt g (fderiv ℝ g u) (Function.update u i (u i)) := by
    rw [Function.update_eq_self]; exact hg.hasFDerivAt
  have hFg : HasFDerivAt F (fderiv ℝ F (g u)) (g (Function.update u i (u i))) := by
    rw [Function.update_eq_self]; exact hF.hasFDerivAt
  have hcomp_deriv : deriv (fun v : ℝ ↦ F (g (Function.update u i v))) (u i) =
      fderiv ℝ F (g u) (fderiv ℝ g u (Pi.single i 1)) :=
    (hFg.comp_hasDerivAt (u i) (hgu.comp_hasDerivAt (u i) hupd)).deriv
  rw [hcomp_deriv, fderiv_fin_apply hF]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hgj : DifferentiableAt ℝ (fun u' ↦ g u' j) u := (differentiableAt_pi.mp hg) j
  have hgj_u : HasFDerivAt (fun u' ↦ g u' j) (fderiv ℝ (fun u' ↦ g u' j) u)
      (Function.update u i (u i)) := by
    rw [Function.update_eq_self]; exact hgj.hasFDerivAt
  have hproj : fderiv ℝ (fun u' ↦ g u' j) u =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) j).comp
        (fderiv ℝ g u) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) j).hasFDerivAt.comp u
      hg.hasFDerivAt).fderiv
  have hgj_deriv : deriv (fun v : ℝ ↦ g (Function.update u i v) j) (u i) =
      fderiv ℝ (fun u' ↦ g u' j) u (Pi.single i 1) :=
    (hgj_u.comp_hasDerivAt (u i) hupd).deriv
  rw [scalarJetPartial_apply (L := fun u' ↦ g u' j), hgj_deriv, hproj,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

private lemma contDiffAt_scalarJetPartial_fin {n r : ℕ} {L : (Fin (n + 1) → ℝ) → ℝ}
    {u : Fin (n + 1) → ℝ} (hL : ContDiffAt ℝ (r + 1) L u) (k : Fin (n + 1)) :
    ContDiffAt ℝ r (fun u' ↦ scalarJetPartial L u' k) u := by
  have hupd : ContDiff ℝ (r + 1) (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ Function.update p.1 k p.2) := by
    rw [contDiff_pi]; intro i
    rcases eq_or_ne i k with rfl | hik
    · rw [show (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ Function.update p.1 i p.2 i) = Prod.snd from
        funext fun p ↦ Function.update_self i p.2 p.1]
      exact contDiff_snd
    · rw [show (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ Function.update p.1 k p.2 i) =
        (fun u' : Fin (n + 1) → ℝ ↦ u' i) ∘ Prod.fst from
        funext fun p ↦ Function.update_of_ne hik p.2 p.1]
      exact (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) i).comp contDiff_fst
  have hcomp : ContDiffAt ℝ (r + 1)
      (Function.uncurry fun (u' : Fin (n + 1) → ℝ) (v : ℝ) ↦ L (Function.update u' k v))
      (u, u k) := (Function.update_eq_self k u ▸ hL).comp (u, u k) hupd.contDiffAt
  have hfd := ContDiffAt.fderiv
    (f := fun (u' : Fin (n + 1) → ℝ) (v : ℝ) ↦ L (Function.update u' k v))
    hcomp (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) k).contDiffAt le_rfl
  have hev : (fun u' ↦ scalarJetPartial L u' k) =ᶠ[𝓝 u]
      fun u' ↦ fderiv ℝ (fun v : ℝ ↦ L (Function.update u' k v)) (u' k) 1 := by
    filter_upwards [hL.eventually (by simp)] with u' hu'
    have hL' : ContDiffAt ℝ (r + 1) L (Function.update u' k (u' k)) := by
      rwa [Function.update_eq_self]
    have hd : DifferentiableAt ℝ (fun v : ℝ ↦ L (Function.update u' k v)) (u' k) :=
      (hL'.differentiableAt (by exact_mod_cast Nat.succ_ne_zero r)).comp (u' k)
        (hasFDerivAt_update u' (u' k)).differentiableAt
    rw [scalarJetPartial_apply, fderiv_apply_one hd]
  exact (hfd.clm_apply contDiffAt_const).congr_of_eventuallyEq hev

private lemma contDiff_scalarJetPartial_fin {n r : ℕ} {L : (Fin (n + 1) → ℝ) → ℝ}
    (hL : ContDiff ℝ (r + 1) L) (k : Fin (n + 1)) :
    ContDiff ℝ r (fun u' ↦ scalarJetPartial L u' k) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_scalarJetPartial_fin hL.contDiffAt k

private lemma diffAt_fst_coord {m : ℕ} (w : (Fin m → ℝ) × (Fin m → ℝ)) (i : Fin m) :
    DifferentiableAt ℝ (fun w' : (Fin m → ℝ) × (Fin m → ℝ) ↦ w'.1 i) w :=
  (differentiableAt_pi.mp (differentiableAt_fst (𝕜 := ℝ))) i

private lemma diffAt_snd_coord {m : ℕ} (w : (Fin m → ℝ) × (Fin m → ℝ)) (i : Fin m) :
    DifferentiableAt ℝ (fun w' : (Fin m → ℝ) × (Fin m → ℝ) ↦ w'.2 i) w :=
  (differentiableAt_pi.mp (differentiableAt_snd (𝕜 := ℝ))) i

/-! ### Section 4.1: Non-Degenerate Single Variable (`\label{sec:nondegsingle}`) -/

section NonDegenerateSingle

private lemma secondOrderMomentum_eq (L : (Fin 3 → ℝ) → ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    scalarOstrogradskyMomentum L φ 0 t =
      scalarJetPartial L (jetProlongation 2 φ t) 1 -
        deriv (fun s ↦ scalarJetPartial L (jetProlongation 2 φ s) 2) t := by
  rw [scalarOstrogradskyMomentum_def]
  have hsub : 2 - (0 : Fin 2).1 = 2 := rfl
  rw [← (finCongr hsub.symm).sum_comp, Fin.sum_univ_two]
  simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, pow_zero, one_mul, iteratedDeriv_zero,
    Fin.val_one, pow_one, neg_one_mul, iteratedDeriv_one]
  have hi0 : (⟨0 + 0 + 1, by omega⟩ : Fin 3) = 1 := rfl
  have hi1 : (⟨0 + 1 + 1, by omega⟩ : Fin 3) = 2 := rfl
  rw [hi0, hi1]
  ring

/-- Repaired second-order Euler--Lagrange expansion (correcting the sign inside braces in
`\eqref{eq:L2}`):
$\mathcal{E}_2(L)(\phi)(t) = \partial_\phi L(j^2\phi(t)) - \frac{\mathrm{d}}{\mathrm{d}t}\left(
\partial_{\dot{\phi}} L(j^2\phi(t)) - \frac{\mathrm{d}}{\mathrm{d}t}\partial_{\ddot{\phi}}
L(j^2\phi(t))\right)$. -/
theorem secondOrderEL_expanded_eq {L : (Fin 3 → ℝ) → ℝ} {φ : ℝ → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 3 L (jetProlongation 2 φ t))
    (hφ : ContDiffAt ℝ 4 φ t) :
    scalarHigherEulerLagrange L φ t =
      scalarJetPartial L (jetProlongation 2 φ t) 0 -
        deriv (fun s ↦ scalarJetPartial L (jetProlongation 2 φ s) 1 -
          deriv (fun r ↦ scalarJetPartial L (jetProlongation 2 φ r) 2) s) t := by
  have hd := (hasDerivAt_scalarOstrogradskyMomentum_zero (n := 2) hL hφ).deriv
  have hfun : (fun s ↦ scalarOstrogradskyMomentum L φ 0 s) =
      fun s ↦ scalarJetPartial L (jetProlongation 2 φ s) 1 -
        deriv (fun r ↦ scalarJetPartial L (jetProlongation 2 φ r) 2) s :=
    funext fun s ↦ secondOrderMomentum_eq L φ s
  rw [hfun] at hd
  linarith

/-- Counterexample to the literal plus-sign formula printed in `\eqref{eq:L2}`: for
$L(\phi, \dot{\phi}, \ddot{\phi}) = \frac{1}{2}\ddot{\phi}^2$ and
$\phi(t) = \frac{1}{24}t^4$, the true Euler--Lagrange expression at $t = 0$ is $1$, whereas
replacing the inner minus sign by a plus sign yields $-1$. -/
theorem secondOrderEL_plus_sign_counterexample :
    let L : (Fin 3 → ℝ) → ℝ := fun j ↦ (1 / 2 : ℝ) * (j 2) ^ 2
    let φ : ℝ → ℝ := fun t ↦ (1 / 24 : ℝ) * t ^ 4
    scalarHigherEulerLagrange L φ 0 = 1 ∧
      scalarJetPartial L (jetProlongation 2 φ 0) 0 -
        deriv (fun s ↦ scalarJetPartial L (jetProlongation 2 φ s) 1 +
          deriv (fun r ↦ scalarJetPartial L (jetProlongation 2 φ r) 2) s) 0 = -1 := by
  intro L φ
  have hL_part0 : ∀ j : Fin 3 → ℝ, scalarJetPartial L j 0 = 0 := fun j ↦ by
    rw [scalarJetPartial_apply]
    have hfun : (fun v : ℝ ↦ L (Function.update j 0 v)) = fun _ ↦ (1 / 2 : ℝ) * (j 2) ^ 2 :=
      funext fun v ↦ by simp [L, Function.update_of_ne]
    rw [hfun, deriv_const]
  have hL_part1 : ∀ j : Fin 3 → ℝ, scalarJetPartial L j 1 = 0 := fun j ↦ by
    rw [scalarJetPartial_apply]
    have hfun : (fun v : ℝ ↦ L (Function.update j 1 v)) = fun _ ↦ (1 / 2 : ℝ) * (j 2) ^ 2 :=
      funext fun v ↦ by simp [L, Function.update_of_ne]
    rw [hfun, deriv_const]
  have hL_part2 : ∀ j : Fin 3 → ℝ, scalarJetPartial L j 2 = j 2 := fun j ↦ by
    rw [scalarJetPartial_apply]
    have hfun : (fun v : ℝ ↦ L (Function.update j 2 v)) = fun v ↦ (1 / 2 : ℝ) * (v * v) :=
      funext fun v ↦ by simp [L]; ring
    rw [hfun]
    have hd : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * (v * v)) ((1 / 2 : ℝ) * (1 * j 2 + j 2 * 1))
        (j 2) :=
      ((hasDerivAt_id (j 2)).fun_mul (hasDerivAt_id (j 2))).const_mul (1 / 2 : ℝ)
    rw [hd.deriv]; ring
  have hd1 : deriv φ = fun s : ℝ ↦ (1 / 6 : ℝ) * s ^ 3 := by
    ext s
    have hpow : (fun t : ℝ ↦ (1 / 24 : ℝ) * t ^ 4) =
        fun t ↦ (1 / 24 : ℝ) * ((t * t) * (t * t)) := funext fun t ↦ by ring
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 24 : ℝ) * ((t * t) * (t * t)))
        ((1 / 24 : ℝ) * ((1 * s + s * 1) * (s * s) + (s * s) * (1 * s + s * 1))) s :=
      (((hasDerivAt_id s).mul (hasDerivAt_id s)).mul
        ((hasDerivAt_id s).mul (hasDerivAt_id s))).const_mul (1 / 24 : ℝ)
    rw [show φ = fun t : ℝ ↦ (1 / 24 : ℝ) * t ^ 4 from rfl, hpow, hd.deriv]; ring
  have hd2 : deriv (deriv φ) = fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 := by
    ext s
    have hpow : (fun t : ℝ ↦ (1 / 6 : ℝ) * t ^ 3) =
        fun t ↦ (1 / 6 : ℝ) * ((t * t) * t) := funext fun t ↦ by ring
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 6 : ℝ) * ((t * t) * t))
        ((1 / 6 : ℝ) * ((1 * s + s * 1) * s + (s * s) * 1)) s :=
      (((hasDerivAt_id s).mul (hasDerivAt_id s)).mul (hasDerivAt_id s)).const_mul (1 / 6 : ℝ)
    rw [hd1, hpow, hd.deriv]; ring
  have hjet2 : ∀ s : ℝ, jetProlongation 2 φ s 2 = (1 / 2 : ℝ) * s ^ 2 := fun s ↦ by
    rw [jetProlongation_apply]; change iteratedDeriv 2 φ s = _; rw [iteratedDeriv_two_eq, hd2]
  have hd3 : ∀ s : ℝ, deriv (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) s = s := fun s ↦ by
    have hpow : (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) = fun r ↦ (1 / 2 : ℝ) * (r * r) :=
      funext fun r ↦ by ring
    have hd : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (r * r))
        ((1 / 2 : ℝ) * (1 * s + s * 1)) s :=
      ((hasDerivAt_id s).mul (hasDerivAt_id s)).const_mul (1 / 2 : ℝ)
    rw [hpow, hd.deriv]; ring
  have hd3_eta : (deriv fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) = id := funext hd3
  refine ⟨?_, ?_⟩
  · rw [scalarHigherEulerLagrange_fin_three, hL_part0]
    simp_rw [hL_part1, hL_part2, hjet2]
    rw [deriv_const, iteratedDeriv_two_eq, hd3_eta, deriv_id]; norm_num
  · rw [hL_part0]
    simp_rw [hL_part1, hL_part2, hjet2]
    have hsum : (fun s : ℝ ↦ 0 + deriv (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) s) = id :=
      funext fun s ↦ by rw [hd3 s, zero_add]; rfl
    rw [hsum, deriv_id]; norm_num

/-- First-order augmented Lagrangian $L_{\mathrm{aug}}(\phi, q, \lambda; \dot{\phi}, \dot{q},
\dot{\lambda}) = L(\phi, q, \dot{q}) + \lambda(\dot{\phi} - q)$ on `(Fin 3 → ℝ) × (Fin 3 → ℝ)`,
with configuration coordinates `(φ, q, λ)` and velocities `(φ̇, q̇, λ̇)`. -/
noncomputable def singleAugLagrangian (L : (Fin 3 → ℝ) → ℝ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  L ![z.1 0, z.1 1, z.2 1] + z.1 2 * (z.2 0 - z.1 1)

/-- Unfolding `singleAugLagrangian`. -/
theorem singleAugLagrangian_def (L : (Fin 3 → ℝ) → ℝ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    singleAugLagrangian L z =
      L ![z.1 0, z.1 1, z.2 1] + z.1 2 * (z.2 0 - z.1 1) :=
  (rfl)

/-- Evaluation formula for `singleAugLagrangian`. -/
@[simp]
theorem singleAugLagrangian_apply (L : (Fin 3 → ℝ) → ℝ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    singleAugLagrangian L z =
      L ![z.1 0, z.1 1, z.2 1] + z.1 2 * (z.2 0 - z.1 1) :=
  (rfl)

/-- Identification of `singleAugLagrangian` with `Dynamics.scalarLagrangeMultiplierLagrangian`
for $m = 1$. -/
theorem singleAugLagrangian_eq_scalarLagrangeMultiplierLagrangian (L : (Fin 3 → ℝ) → ℝ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    singleAugLagrangian L z =
      scalarLagrangeMultiplierLagrangian L
        ((![z.1 0, z.1 1], ![z.1 2]), (![z.2 0, z.2 1], ![z.2 2])) := by
  rw [singleAugLagrangian_def, scalarLagrangeMultiplierLagrangian_def, Fin.sum_univ_one]
  have hsnoc : Fin.snoc (![z.1 0, z.1 1] : Fin 2 → ℝ) ((![z.2 0, z.2 1] : Fin 2 → ℝ) (Fin.last 1)) =
      ![z.1 0, z.1 1, z.2 1] := by
    ext i; fin_cases i <;> rfl
  rw [hsnoc]; rfl

/-- Canonical momenta of `singleAugLagrangian L`:
$P_\phi = \lambda$, $p = \partial_{\dot{q}} L(\phi, q, \dot{q})$, and $P_\lambda = 0$. -/
theorem canonicalMomenta_singleAugLagrangian (L : (Fin 3 → ℝ) → ℝ)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    canonicalMomenta (singleAugLagrangian L) z 0 = z.1 2 ∧
      canonicalMomenta (singleAugLagrangian L) z 1 = scalarJetPartial L ![z.1 0, z.1 1, z.2 1] 2 ∧
      canonicalMomenta (singleAugLagrangian L) z 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [canonicalMomenta_apply, coordVelPartial_apply]
    have heq : (fun s : ℝ ↦ singleAugLagrangian L (z.1, Function.update z.2 0 s)) =
        fun s ↦ z.1 2 * s + (L ![z.1 0, z.1 1, z.2 1] - z.1 2 * z.1 1) := funext fun s ↦ by
      rw [singleAugLagrangian_apply]
      have hvec : ![z.1 0, z.1 1, Function.update z.2 0 s 1] = ![z.1 0, z.1 1, z.2 1] := by
        ext i; fin_cases i <;> simp [Function.update_of_ne]
      rw [hvec]
      change L ![z.1 0, z.1 1, z.2 1] + z.1 2 * (Function.update z.2 0 s 0 - z.1 1) = _
      rw [Function.update_self]; ring
    rw [heq, deriv_linear]
  · rw [canonicalMomenta_apply, coordVelPartial_apply, scalarJetPartial_apply]
    have heq : (fun s : ℝ ↦ singleAugLagrangian L (z.1, Function.update z.2 1 s)) =
        fun s ↦ L (Function.update ![z.1 0, z.1 1, z.2 1] 2 s) +
          z.1 2 * (z.2 0 - z.1 1) := funext fun s ↦ by
      rw [singleAugLagrangian_apply]
      have hvec : ![z.1 0, z.1 1, Function.update z.2 1 s 1] =
          Function.update ![z.1 0, z.1 1, z.2 1] 2 s := by
        ext i; fin_cases i <;> rfl
      rw [hvec]; simp [Function.update_of_ne]
    rw [heq, deriv_add_const]; rfl
  · rw [canonicalMomenta_apply, coordVelPartial_apply]
    have heq : (fun s : ℝ ↦ singleAugLagrangian L (z.1, Function.update z.2 2 s)) =
        fun _ ↦ L ![z.1 0, z.1 1, z.2 1] + z.1 2 * (z.2 0 - z.1 1) := funext fun s ↦ by
      rw [singleAugLagrangian_apply]
      have hvec : ![z.1 0, z.1 1, Function.update z.2 2 s 1] = ![z.1 0, z.1 1, z.2 1] := by
        ext i; fin_cases i <;> simp [Function.update_of_ne]
      rw [hvec]; simp [Function.update_of_ne]
    rw [heq, deriv_const]

/-- Primary constraint $\Lambda := P_\lambda \approx 0$ on 3-DOF phase space
`(Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
def singleLambdaConstraint (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ := w.2 2

/-- Primary constraint $\psi := P_\phi - \lambda \approx 0$ on 3-DOF phase space
`(Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
def singlePsiConstraint (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ := w.2 0 - w.1 2

/-- Primary constraint pair $(\Lambda, \psi)$ for the single-variable second-order system. -/
def singlePrimaryConstraints : Fin 2 → (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ :=
  ![singleLambdaConstraint, singlePsiConstraint]

private lemma bracket_singleLambda (G : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ)
    (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    phasePoissonBracket singleLambdaConstraint G w = -coordPosPartial 2 G w := by
  rw [phasePoissonBracket_def, Fin.sum_univ_three]
  have hp : ∀ i : Fin 3, coordPosPartial i singleLambdaConstraint w = 0 := fun i ↦
    coordPosPartial_coordVel i 2 w
  have hv0 : coordVelPartial 0 singleLambdaConstraint w = 0 := by
    change coordVelPartial 0 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.2 2) w = 0
    rw [coordVelPartial_coordVel]; simp
  have hv1 : coordVelPartial 1 singleLambdaConstraint w = 0 := by
    change coordVelPartial 1 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.2 2) w = 0
    rw [coordVelPartial_coordVel]; simp
  have hv2 : coordVelPartial 2 singleLambdaConstraint w = 1 := by
    change coordVelPartial 2 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.2 2) w = 1
    rw [coordVelPartial_coordVel]; simp
  rw [hp 0, hp 1, hp 2, hv0, hv1, hv2]
  ring

private lemma bracket_singlePsi (G : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ)
    (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    phasePoissonBracket singlePsiConstraint G w =
      -coordPosPartial 0 G w - coordVelPartial 2 G w := by
  have hd : DifferentiableAt ℝ (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.2 0) w :=
    diffAt_snd_coord w 0
  have hd' : DifferentiableAt ℝ (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.1 2) w :=
    diffAt_fst_coord w 2
  have hsub : singlePsiConstraint = fun w' ↦ w'.2 0 - w'.1 2 := rfl
  rw [hsub, phasePoissonBracket_sub_left hd hd', phasePoissonBracket_def, phasePoissonBracket_def,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp

/-- The Dirac bracket matrix of the primary constraints $(\Lambda, \psi)$ is
$\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ everywhere on phase space. -/
theorem diracBracketMatrix_singlePrimaryConstraints (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    diracBracketMatrix singlePrimaryConstraints w = !![0, 1; -1, 0] := by
  ext r s; fin_cases r <;> fin_cases s
  · simp [diracBracketMatrix_apply, singlePrimaryConstraints]
  · change phasePoissonBracket singleLambdaConstraint singlePsiConstraint w = 1
    rw [bracket_singleLambda]
    change -coordPosPartial 2 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.2 0 - w'.1 2) w = 1
    rw [coordPosPartial_sub 2 (diffAt_snd_coord w 0) (diffAt_fst_coord w 2),
      coordPosPartial_coordVel, coordPosPartial_coordPos]
    norm_num
  · change phasePoissonBracket singlePsiConstraint singleLambdaConstraint w = -1
    rw [bracket_singlePsi]
    change -coordPosPartial 0 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.2 2) w -
      coordVelPartial 2 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.2 2) w = -1
    rw [coordPosPartial_coordVel, coordVelPartial_coordVel]
    norm_num
  · simp [diracBracketMatrix_apply, singlePrimaryConstraints]

/-- The Dirac bracket matrix of $(\Lambda, \psi)$ has determinant $1 \neq 0$ everywhere. -/
theorem det_diracBracketMatrix_singlePrimaryConstraints (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (diracBracketMatrix singlePrimaryConstraints w).det = 1 := by
  rw [diracBracketMatrix_singlePrimaryConstraints, Matrix.det_fin_two]
  norm_num

/-- Local velocity inversion (`\label{eq:Hdeg}`): when $\partial^2 L / \partial \dot{q}^2
(\phi_0, q_0, v_0) \neq 0$, $p = \partial_{\dot{q}} L(\phi, q, \dot{q})$ can be locally
inverted for $\dot{q}(p, q, \phi)$ of class $C^r$ on an open neighborhood $W$. -/
theorem exists_local_single_velocity_inverse {r : ℕ} (hr : 1 ≤ r)
    {L : (Fin 3 → ℝ) → ℝ} {φ₀ q₀ v₀ : ℝ}
    (hL : ContDiffAt ℝ (r + 1) L ![φ₀, q₀, v₀])
    (hderiv : deriv (fun v : ℝ ↦ scalarJetPartial L ![φ₀, q₀, v] 2) v₀ ≠ 0) :
    ∃ (W : Set ((Fin 2 → ℝ) × ℝ)) (qDot : (Fin 2 → ℝ) → ℝ → ℝ),
      IsOpen W ∧
      (![φ₀, q₀], scalarJetPartial L ![φ₀, q₀, v₀] 2) ∈ W ∧
      ContDiffOn ℝ r (Function.uncurry qDot) W ∧
      (∀ u ∈ W, scalarJetPartial L ![u.1 0, u.1 1, qDot u.1 u.2] 2 = u.2) ∧
      qDot ![φ₀, q₀] (scalarJetPartial L ![φ₀, q₀, v₀] 2) = v₀ := by
  have hsnoc0 : Fin.snoc (![φ₀, q₀] : Fin 2 → ℝ) v₀ = ![φ₀, q₀, v₀] := by
    ext i; fin_cases i <;> rfl
  have hlast : Fin.last (1 + 1) = (2 : Fin 3) := rfl
  have hL' : ContDiffAt ℝ (r + 1) L (Fin.snoc (![φ₀, q₀] : Fin 2 → ℝ) v₀) := by
    rwa [hsnoc0]
  have hderiv' : deriv (fun v : ℝ ↦
      scalarJetPartial L (Fin.snoc (![φ₀, q₀] : Fin 2 → ℝ) v) (Fin.last (1 + 1))) v₀ ≠ 0 := by
    have hfun : (fun v : ℝ ↦
        scalarJetPartial L (Fin.snoc (![φ₀, q₀] : Fin 2 → ℝ) v) (Fin.last (1 + 1))) =
        fun v : ℝ ↦ scalarJetPartial L ![φ₀, q₀, v] 2 := funext fun v ↦ by
      rw [hlast]; congr 1; ext i; fin_cases i <;> rfl
    rwa [hfun]
  obtain ⟨W, qDot, hW, hp₀, hcd, hinv, hbase⟩ :=
    exists_local_scalarOstrogradskyInverse_of_deriv_ne_zero hr hL' hderiv'
  rw [hsnoc0, hlast] at hp₀ hbase
  refine ⟨W, qDot, hW, hp₀, hcd, fun u hu ↦ ?_, hbase⟩
  have h := hinv u hu
  rw [hlast] at h
  have hsnoc_u : Fin.snoc u.1 (qDot u.1 u.2) = ![u.1 0, u.1 1, qDot u.1 u.2] := by
    ext i; fin_cases i <;> rfl
  rwa [hsnoc_u] at h

/-- Canonical base Hamiltonian $H_{\mathrm{base}}(\phi, q, \lambda, P_\phi, p, P_\lambda) =
P_\phi q + p\,\dot{q}(p, q, \phi) - L(\phi, q, \dot{q}(p, q, \phi))$ for the single-variable
second-order system. -/
noncomputable def singleBaseHamiltonian (L : (Fin 3 → ℝ) → ℝ)
    (qDot : (Fin 2 → ℝ) → ℝ → ℝ) (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  w.2 0 * w.1 1 + w.2 1 * qDot ![w.1 0, w.1 1] (w.2 1) -
    L ![w.1 0, w.1 1, qDot ![w.1 0, w.1 1] (w.2 1)]

/-- Repaired total Hamiltonian (correcting `\eqref{eq:H2}` by retaining $-L(\phi, q, \dot{q})$):
$H_T = P_\phi q + p\,\dot{q} - L(\phi, q, \dot{q}) + (\dot{\lambda} + \mu)\Lambda +
(\dot{\phi} - q + \nu)\psi$. -/
noncomputable def singleTotalHamiltonian (L : (Fin 3 → ℝ) → ℝ)
    (qDot : (Fin 2 → ℝ) → ℝ → ℝ)
    (φDot lamDot μ ν : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ)
    (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  diracTotalHamiltonian (singleBaseHamiltonian L qDot)
    ![fun w' ↦ lamDot w' + μ w', fun w' ↦ φDot w' - w'.1 1 + ν w']
    singlePrimaryConstraints w

/-- Exact Legendre-to-total-Hamiltonian identity (repaired `\eqref{eq:H2}`):
$P_\phi \dot{\phi} + p\dot{q} + P_\lambda \dot{\lambda} -
(L(\phi, q, \dot{q}) + \lambda(\dot{\phi} - q)) + \mu\Lambda + \nu\psi = H_T$. -/
theorem singleTotalHamiltonian_eq_legendre (L : (Fin 3 → ℝ) → ℝ)
    (qDot : (Fin 2 → ℝ) → ℝ → ℝ)
    (φDot lamDot μ ν : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ)
    (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    let qVel := qDot ![w.1 0, w.1 1] (w.2 1)
    w.2 0 * φDot w + w.2 1 * qVel + w.2 2 * lamDot w -
      (L ![w.1 0, w.1 1, qVel] + w.1 2 * (φDot w - w.1 1)) +
      μ w * singleLambdaConstraint w + ν w * singlePsiConstraint w =
      singleTotalHamiltonian L qDot φDot lamDot μ ν w := by
  simp only [singleTotalHamiltonian, diracTotalHamiltonian_apply, singleBaseHamiltonian,
    singlePrimaryConstraints, singleLambdaConstraint, singlePsiConstraint, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Counterexample showing that omitting $-L(\dot{q}, q, \phi)$ in the second line of
`\eqref{eq:H2}` violates the Legendre transformation identity even on the primary constraint
surface: for $L = \frac{1}{2}\dot{q}^2$ and $\dot{q}(p) = p$ at $(\phi, q, \lambda) = (0, 1, 2)$,
$(P_\phi, p, P_\lambda) = (2, 1, 0)$, the Legendre transform equals $\frac{5}{2}$ whereas the
expression without $-L$ equals $3$. -/
theorem singleTotalHamiltonian_omitted_L_counterexample :
    let L : (Fin 3 → ℝ) → ℝ := fun j ↦ (1 / 2 : ℝ) * (j 2) ^ 2
    let qDot : (Fin 2 → ℝ) → ℝ → ℝ := fun _ p ↦ p
    let w : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![0, 1, 2], ![2, 1, 0])
    w ∈ constraintSurface singlePrimaryConstraints ∧
      singleTotalHamiltonian L qDot (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) w =
        (5 / 2 : ℝ) ∧
      w.2 0 * w.1 1 + w.2 1 * qDot ![w.1 0, w.1 1] (w.2 1) +
        (0 + 0) * singleLambdaConstraint w + (1 - w.1 1 + 0) * singlePsiConstraint w = 3 := by
  intro L qDot w
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_constraintSurface]; intro s; fin_cases s <;> simp [singlePrimaryConstraints,
      singleLambdaConstraint, singlePsiConstraint, w]
  · simp [singleTotalHamiltonian, diracTotalHamiltonian_apply, singleBaseHamiltonian,
      singlePrimaryConstraints, singleLambdaConstraint, singlePsiConstraint, L, qDot, w]
    norm_num
  · simp [singleLambdaConstraint, singlePsiConstraint, qDot, w]
    norm_num

private lemma singleBaseHamiltonian_partials {L : (Fin 3 → ℝ) → ℝ}
    {qDot : (Fin 2 → ℝ) → ℝ → ℝ} {W : Set ((Fin 2 → ℝ) × ℝ)}
    {w : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hW : IsOpen W)
    (hwW : (![w.1 0, w.1 1], w.2 1) ∈ W)
    (hqDot : ContDiffOn ℝ 1 (Function.uncurry qDot) W)
    (hL : ContDiffAt ℝ 2 L ![w.1 0, w.1 1, qDot ![w.1 0, w.1 1] (w.2 1)])
    (hinv : ∀ u ∈ W, scalarJetPartial L ![u.1 0, u.1 1, qDot u.1 u.2] 2 = u.2) :
    DifferentiableAt ℝ (singleBaseHamiltonian L qDot) w ∧
      coordPosPartial 0 (singleBaseHamiltonian L qDot) w =
        -scalarJetPartial L ![w.1 0, w.1 1, qDot ![w.1 0, w.1 1] (w.2 1)] 0 ∧
      coordPosPartial 2 (singleBaseHamiltonian L qDot) w = 0 ∧
      coordVelPartial 2 (singleBaseHamiltonian L qDot) w = 0 := by
  let arg : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 2 → ℝ) × ℝ :=
    fun w' ↦ (![w'.1 0, w'.1 1], w'.2 1)
  have harg_diff : DifferentiableAt ℝ arg w := by
    refine DifferentiableAt.prodMk ?_ (diffAt_snd_coord w 1)
    rw [differentiableAt_pi]; intro i; fin_cases i
    · exact diffAt_fst_coord w 0
    · exact diffAt_fst_coord w 1
  have hqDot_at : ContDiffAt ℝ 1 (Function.uncurry qDot) (arg w) :=
    hqDot.contDiffAt (hW.mem_nhds hwW)
  have hqVel_diff : DifferentiableAt ℝ (fun w' ↦ qDot ![w'.1 0, w'.1 1] (w'.2 1)) w :=
    (hqDot_at.differentiableAt one_ne_zero).comp w harg_diff
  let j : (Fin 3 → ℝ) × (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun w' ↦ ![w'.1 0, w'.1 1, qDot ![w'.1 0, w'.1 1] (w'.2 1)]
  have hj_diff : DifferentiableAt ℝ j w := by
    rw [differentiableAt_pi]; intro i; fin_cases i
    · exact diffAt_fst_coord w 0
    · exact diffAt_fst_coord w 1
    · exact hqVel_diff
  have hL_diff : DifferentiableAt ℝ L (j w) := hL.differentiableAt (by norm_num)
  have hp_inv : scalarJetPartial L (j w) 2 = w.2 1 := hinv (arg w) hwW
  let f1 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun w' ↦ w'.2 0 * w'.1 1
  let f2 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ :=
    fun w' ↦ w'.2 1 * qDot ![w'.1 0, w'.1 1] (w'.2 1)
  let f12 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun w' ↦ f1 w' + f2 w'
  let f3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun w' ↦ L (j w')
  have h1 : DifferentiableAt ℝ f1 w := (diffAt_snd_coord w 0).mul (diffAt_fst_coord w 1)
  have h2 : DifferentiableAt ℝ f2 w := (diffAt_snd_coord w 1).mul hqVel_diff
  have h3 : DifferentiableAt ℝ f3 w := hL_diff.comp w hj_diff
  have hH_diff : DifferentiableAt ℝ (singleBaseHamiltonian L qDot) w := (h1.add h2).sub h3
  refine ⟨hH_diff, ?_, ?_, ?_⟩
  · have hpos0 : coordPosPartial 0 f3 w =
        scalarJetPartial L (j w) 0 +
          scalarJetPartial L (j w) 2 *
            coordPosPartial 0 (fun w' ↦ qDot ![w'.1 0, w'.1 1] (w'.2 1)) w := by
      dsimp only [f3]
      rw [coordPosPartial_comp_fin hL_diff hj_diff 0, Fin.sum_univ_three]
      have hj0 : coordPosPartial 0 (fun w' ↦ j w' 0) w = 1 := by
        change coordPosPartial 0 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.1 0) w = 1
        rw [coordPosPartial_coordPos]; simp
      have hj1 : coordPosPartial 0 (fun w' ↦ j w' 1) w = 0 := by
        change coordPosPartial 0 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.1 1) w = 0
        rw [coordPosPartial_coordPos]; simp
      have hj2 : (fun w' ↦ j w' 2) = fun w' ↦ qDot ![w'.1 0, w'.1 1] (w'.2 1) := rfl
      rw [hj0, hj1, hj2]; ring
    change coordPosPartial 0 (fun w' ↦ f12 w' - f3 w') w = _
    rw [coordPosPartial_sub 0 (F := f12) (G := f3) (h1.add h2) h3]
    change coordPosPartial 0 (fun w' ↦ f1 w' + f2 w') w - coordPosPartial 0 f3 w = _
    rw [coordPosPartial_add 0 (F := f1) (G := f2) h1 h2]
    dsimp only [f1, f2]
    rw [coordPosPartial_mul 0 (diffAt_snd_coord w 0) (diffAt_fst_coord w 1),
      coordPosPartial_mul 0 (diffAt_snd_coord w 1) hqVel_diff,
      coordPosPartial_coordVel, coordPosPartial_coordPos, coordPosPartial_coordVel,
      hpos0, hp_inv]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero]
    dsimp only [j]
    ring
  · rw [coordPosPartial_apply]
    have heq : (fun s : ℝ ↦ singleBaseHamiltonian L qDot (Function.update w.1 2 s, w.2)) =
        fun _ ↦ singleBaseHamiltonian L qDot w := funext fun s ↦ by
      simp only [singleBaseHamiltonian, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    rw [heq, deriv_const]
  · rw [coordVelPartial_apply]
    have heq : (fun s : ℝ ↦ singleBaseHamiltonian L qDot (w.1, Function.update w.2 2 s)) =
        fun _ ↦ singleBaseHamiltonian L qDot w := funext fun s ↦ by
      simp only [singleBaseHamiltonian, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    rw [heq, deriv_const]

/-- Dirac consistency of $(\Lambda, \psi)$ for `singleTotalHamiltonian` (Eqs. (548)–(551)):
on the primary constraint surface inside the inversion chart $W$, $\{\Lambda, H_T\} = 0$ and
$\{\psi, H_T\} = 0$ uniquely fix the multipliers $(\mu, \nu)$ without constraining $P_\phi$. -/
theorem singleTotalHamiltonian_dirac_consistency {L : (Fin 3 → ℝ) → ℝ}
    {qDot : (Fin 2 → ℝ) → ℝ → ℝ} {W : Set ((Fin 2 → ℝ) × ℝ)}
    {φDot lamDot μ ν : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ}
    {w : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hwC : w ∈ constraintSurface singlePrimaryConstraints)
    (hW : IsOpen W) (hwW : (![w.1 0, w.1 1], w.2 1) ∈ W)
    (hqDot : ContDiffOn ℝ 1 (Function.uncurry qDot) W)
    (hL : ContDiffAt ℝ 2 L ![w.1 0, w.1 1, qDot ![w.1 0, w.1 1] (w.2 1)])
    (hinv : ∀ u ∈ W, scalarJetPartial L ![u.1 0, u.1 1, qDot u.1 u.2] 2 = u.2)
    (hφDot : DifferentiableAt ℝ φDot w) (hlamDot : DifferentiableAt ℝ lamDot w)
    (hμ : DifferentiableAt ℝ μ w) (hν : DifferentiableAt ℝ ν w) :
    (phasePoissonBracket singleLambdaConstraint
        (singleTotalHamiltonian L qDot φDot lamDot μ ν) w = 0 ∧
      phasePoissonBracket singlePsiConstraint
        (singleTotalHamiltonian L qDot φDot lamDot μ ν) w = 0) ↔
    (ν w = w.1 1 - φDot w ∧
      μ w = scalarJetPartial L ![w.1 0, w.1 1, qDot ![w.1 0, w.1 1] (w.2 1)] 0 - lamDot w) := by
  obtain ⟨hH_diff, hpos0, hpos2, hvel2⟩ := singleBaseHamiltonian_partials hW hwW hqDot hL hinv
  let mult : Fin 2 → (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ :=
    ![fun w' ↦ lamDot w' + μ w', fun w' ↦ φDot w' - w'.1 1 + ν w']
  have hmult_diff : ∀ s : Fin 2, DifferentiableAt ℝ (mult s) w := fun s ↦ by
    fin_cases s
    · exact hlamDot.add hμ
    · exact (hφDot.sub (diffAt_fst_coord w 1)).add hν
  have hψ_diff : ∀ s : Fin 2, DifferentiableAt ℝ (singlePrimaryConstraints s) w := fun s ↦ by
    fin_cases s
    · exact diffAt_snd_coord w 2
    · exact (diffAt_snd_coord w 0).sub (diffAt_fst_coord w 2)
  have hbr0 : phasePoissonBracket (singlePrimaryConstraints 0)
      (diracTotalHamiltonian (singleBaseHamiltonian L qDot) mult singlePrimaryConstraints) w =
      φDot w - w.1 1 + ν w := by
    rw [phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface
        hwC hH_diff hmult_diff hψ_diff 0,
      Fin.sum_univ_two, diracBracketMatrix_singlePrimaryConstraints]
    change phasePoissonBracket singleLambdaConstraint (singleBaseHamiltonian L qDot) w +
      (!![0, 1; -1, 0] 0 0 * mult 0 w + !![0, 1; -1, 0] 0 1 * mult 1 w) = _
    rw [bracket_singleLambda, hpos2]
    simp [mult, Matrix.of_apply]
  have hbr1 : phasePoissonBracket (singlePrimaryConstraints 1)
      (diracTotalHamiltonian (singleBaseHamiltonian L qDot) mult singlePrimaryConstraints) w =
      scalarJetPartial L ![w.1 0, w.1 1, qDot ![w.1 0, w.1 1] (w.2 1)] 0 - lamDot w - μ w := by
    rw [phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface
        hwC hH_diff hmult_diff hψ_diff 1,
      Fin.sum_univ_two, diracBracketMatrix_singlePrimaryConstraints]
    change phasePoissonBracket singlePsiConstraint (singleBaseHamiltonian L qDot) w +
      (!![0, 1; -1, 0] 1 0 * mult 0 w + !![0, 1; -1, 0] 1 1 * mult 1 w) = _
    rw [bracket_singlePsi, hpos0, hvel2]
    simp [mult, Matrix.of_apply]; ring
  change phasePoissonBracket (singlePrimaryConstraints 0)
      (diracTotalHamiltonian (singleBaseHamiltonian L qDot) mult singlePrimaryConstraints) w = 0 ∧
    phasePoissonBracket (singlePrimaryConstraints 1)
      (diracTotalHamiltonian (singleBaseHamiltonian L qDot) mult singlePrimaryConstraints) w = 0 ↔ _
  rw [hbr0, hbr1]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hν_eq, hμ_eq⟩; exact ⟨by linarith, by linarith⟩

/-- Ostrogradsky instability on the primary constraint surface: for any $((\phi, q), p)$ with
$q \neq 0$, varying $(P_\phi, \lambda)$ along the constraint surface $\Lambda = \psi = 0$ (i.e.
$P_\lambda = 0$ and $\lambda = P_\phi$) drives `singleTotalHamiltonian` below any bound $B$. -/
theorem singleTotalHamiltonian_not_bddBelow_on_constraintSurface
    (L : (Fin 3 → ℝ) → ℝ) (qDot : (Fin 2 → ℝ) → ℝ → ℝ)
    (φDot lamDot μ ν : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ)
    (φ q p : ℝ) (hq : q ≠ 0) (B : ℝ) :
    ∃ w : (Fin 3 → ℝ) × (Fin 3 → ℝ),
      w ∈ constraintSurface singlePrimaryConstraints ∧
      w.1 0 = φ ∧ w.1 1 = q ∧ w.2 1 = p ∧
      singleTotalHamiltonian L qDot φDot lamDot μ ν w < B := by
  let H₀ := p * qDot ![φ, q] p - L ![φ, q, qDot ![φ, q] p]
  let P_φ := (B - H₀ - 1) / q
  let w : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![φ, q, P_φ], ![P_φ, p, 0])
  have hwC : w ∈ constraintSurface singlePrimaryConstraints := by
    rw [mem_constraintSurface]; intro s; fin_cases s <;>
      simp [singlePrimaryConstraints, singleLambdaConstraint, singlePsiConstraint, w]
  refine ⟨w, hwC, rfl, rfl, rfl, ?_⟩
  have hval : singleTotalHamiltonian L qDot φDot lamDot μ ν w = P_φ * q + H₀ := by
    simp only [singleTotalHamiltonian, diracTotalHamiltonian_apply, singleBaseHamiltonian,
      mem_constraintSurface.mp hwC, mul_zero, Finset.sum_const_zero, add_zero, w, H₀]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hval]
  have hmul : P_φ * q = B - H₀ - 1 := div_mul_cancel₀ _ hq
  linarith

end NonDegenerateSingle

/-! ### Section 4.2: Degenerate Single Variable -/

section DegenerateSingle

private lemma secondOrderEL_eq_secondOrderScalarEL (L : (Fin 3 → ℝ) → ℝ)
    (φ : ℝ → ℝ) (t : ℝ) :
    scalarHigherEulerLagrange L φ t =
      secondOrderScalarEL (fun p ↦ L ![p.2.2, p.2.1, p.1]) φ t := by
  rw [scalarHigherEulerLagrange_fin_three, secondOrderScalarEL_apply, iteratedDeriv_two_eq]
  have h0 : scalarJetPartial L (jetProlongation 2 φ t) 0 =
      deriv (fun s ↦ L ![s, deriv φ t, deriv (deriv φ) t]) (φ t) := by
    rw [scalarJetPartial_apply]
    have hfun : (fun s : ℝ ↦ L (Function.update (jetProlongation 2 φ t) 0 s)) =
        fun s ↦ L ![s, deriv φ t, deriv (deriv φ) t] := funext fun s ↦ by
      congr 1; ext i; fin_cases i <;>
        simp [jetProlongation_apply, iteratedDeriv_one, iteratedDeriv_two_eq]
    rw [hfun]; simp [jetProlongation_apply]
  have h1 : (fun s ↦ scalarJetPartial L (jetProlongation 2 φ s) 1) =
      fun s ↦ deriv (fun u ↦ L ![φ s, u, deriv (deriv φ) s]) (deriv φ s) := funext fun s ↦ by
    rw [scalarJetPartial_apply]
    have hfun : (fun u : ℝ ↦ L (Function.update (jetProlongation 2 φ s) 1 u)) =
        fun u ↦ L ![φ s, u, deriv (deriv φ) s] := funext fun u ↦ by
      congr 1; ext i; fin_cases i <;>
        simp [jetProlongation_apply, iteratedDeriv_two_eq]
    rw [hfun]; simp [jetProlongation_apply, iteratedDeriv_one]
  have h2 : (fun s ↦ scalarJetPartial L (jetProlongation 2 φ s) 2) =
      fun s ↦ deriv (fun w ↦ L ![φ s, deriv φ s, w]) (deriv (deriv φ) s) := funext fun s ↦ by
    rw [scalarJetPartial_apply]
    have hfun : (fun w : ℝ ↦ L (Function.update (jetProlongation 2 φ s) 2 w)) =
        fun w ↦ L ![φ s, deriv φ s, w] := funext fun w ↦ by
      congr 1; ext i; fin_cases i <;>
        simp [jetProlongation_apply, iteratedDeriv_one]
    rw [hfun]; simp [jetProlongation_apply, iteratedDeriv_two_eq]
  rw [h0, h1, h2]

/-- Degeneracy $\partial^2 L / \partial \ddot{\phi}^2 = 0$ implies the global affine
decomposition $L(\phi, \dot{\phi}, \ddot{\phi}) = \ddot{\phi}\,L_0(\dot{\phi}, \phi) +
L_2(\dot{\phi}, \phi)$ with $L_0(\dot{\phi}, \phi) = \partial_{\ddot{\phi}}
L(\phi, \dot{\phi}, 0)$ and $L_2(\dot{\phi}, \phi) = L(\phi, \dot{\phi}, 0)$. -/
theorem degenerateSingle_affine_decomposition {L : (Fin 3 → ℝ) → ℝ}
    (hL : ContDiff ℝ 2 L)
    (hdeg : ∀ (φ v a : ℝ), deriv (fun w : ℝ ↦ scalarJetPartial L ![φ, v, w] 2) a = 0) :
    let L₀ : ℝ × ℝ → ℝ := fun p ↦ scalarJetPartial L ![p.2, p.1, 0] 2
    let L₂ : ℝ × ℝ → ℝ := fun p ↦ L ![p.2, p.1, 0]
    ContDiff ℝ 1 L₀ ∧ ContDiff ℝ 2 L₂ ∧
      ∀ (φ v a : ℝ), L ![φ, v, a] = a * L₀ (v, φ) + L₂ (v, φ) := by
  intro L₀ L₂
  have hinj : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (![p.2, p.1, 0] : Fin 3 → ℝ)) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_snd
    · exact contDiff_fst
    · exact contDiff_const
  refine ⟨(contDiff_scalarJetPartial_fin (r := 1) hL 2).comp (hinj.of_le le_top),
    hL.comp (hinj.of_le le_top), fun φ v a ↦ ?_⟩
  let f : ℝ → ℝ := fun w ↦ L ![φ, v, w]
  have hf_cd : ContDiff ℝ 2 f := by
    have hvec : ContDiff ℝ ⊤ (fun w : ℝ ↦ (![φ, v, w] : Fin 3 → ℝ)) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_id
    exact hL.comp (hvec.of_le le_top)
  have hf_d1 : ∀ w : ℝ, deriv f w = scalarJetPartial L ![φ, v, w] 2 := fun w ↦ by
    rw [scalarJetPartial_apply]
    have hfun : (fun s : ℝ ↦ L (Function.update ![φ, v, w] 2 s)) = f := funext fun s ↦ by
      congr 1; ext i; fin_cases i <;> rfl
    rw [hfun]; rfl
  have hf'' : ∀ w : ℝ, deriv (deriv f) w = 0 := fun w ↦ by
    rw [show deriv f = fun s ↦ scalarJetPartial L ![φ, v, s] 2 from funext hf_d1]
    exact hdeg φ v w
  have hlin := eq_linear_of_deriv_deriv_eq_zero hf_cd hf'' a
  rwa [hf_d1 0] at hlin

/-- First-order reduced Lagrangian
$L_{\mathrm{red}}(\dot{\phi}, \phi) = L_2(\dot{\phi}, \phi) - \dot{\phi}\,
\partial_\phi L_1(\dot{\phi}, \phi)$ associated to a degenerate second-order Lagrangian with
$L_1(v, q) = \int_0^v L_0(u, q)\,\mathrm{d}u$. -/
noncomputable def singleReducedLagrangian (L₀ L₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  L₂ p - p.1 * deriv (fun s ↦ ∫ u in (0 : ℝ)..p.1, L₀ (u, s)) p.2

/-- Action reduction for a degenerate single-variable second-order Lagrangian (Section 4.2,
Eq. (563)): if $\partial^2 L / \partial \ddot{\phi}^2 = 0$, the action of $L$ equals the
action of `singleReducedLagrangian L₀ L₂` plus boundary terms $L_1(\dot{\phi}, \phi)|_a^b$. -/
theorem degenerateSingle_action_reduction {L : (Fin 3 → ℝ) → ℝ} {φ : ℝ → ℝ} (a b : ℝ)
    (hL : ContDiff ℝ 2 L)
    (hdeg : ∀ (φ₀ v₀ a₀ : ℝ), deriv (fun w : ℝ ↦ scalarJetPartial L ![φ₀, v₀, w] 2) a₀ = 0)
    (hφ : ContDiff ℝ 2 φ) :
    let L₀ : ℝ × ℝ → ℝ := fun p ↦ scalarJetPartial L ![p.2, p.1, 0] 2
    let L₂ : ℝ × ℝ → ℝ := fun p ↦ L ![p.2, p.1, 0]
    let L₁ : ℝ × ℝ → ℝ := fun p ↦ ∫ u in (0 : ℝ)..p.1, L₀ (u, p.2)
    ∫ t in a..b, L (jetProlongation 2 φ t) =
      (∫ t in a..b, singleReducedLagrangian L₀ L₂ (deriv φ t, φ t)) +
        L₁ (deriv φ b, φ b) - L₁ (deriv φ a, φ a) := by
  obtain ⟨hL₀, hL₂, hdec⟩ := degenerateSingle_affine_decomposition hL hdeg
  have hL_eq : ∀ t : ℝ, L (jetProlongation 2 φ t) =
      deriv (deriv φ) t * scalarJetPartial L ![φ t, deriv φ t, 0] 2 +
        L ![φ t, deriv φ t, 0] := fun t ↦ by
    have hj : jetProlongation 2 φ t = ![φ t, deriv φ t, deriv (deriv φ) t] := by
      ext i; fin_cases i <;>
        simp [jetProlongation_apply, iteratedDeriv_one, iteratedDeriv_two_eq]
    rw [hj, hdec (φ t) (deriv φ t) (deriv (deriv φ) t)]
  simp_rw [hL_eq]
  exact ibp_secondOrder_affine_action_eq a b hL₀ hL₂.continuous hφ

/-- Pointwise Euler--Lagrange reduction for a degenerate single-variable second-order
Lagrangian (Section 4.2, Eq. (563)): when $L \in C^3$ and $\partial^2 L / \partial \ddot{\phi}^2
= 0$, $\mathcal{E}_2(L)(\phi)(t)$ coincides with the first-order Euler--Lagrange expression of
`singleReducedLagrangian L₀ L₂`. -/
theorem degenerateSingle_eulerLagrange_reduction {L : (Fin 3 → ℝ) → ℝ} {φ : ℝ → ℝ} (t : ℝ)
    (hL : ContDiff ℝ 3 L)
    (hdeg : ∀ (φ₀ v₀ a₀ : ℝ), deriv (fun w : ℝ ↦ scalarJetPartial L ![φ₀, v₀, w] 2) a₀ = 0)
    (hφ : ContDiff ℝ 3 φ) :
    let L₀ : ℝ × ℝ → ℝ := fun p ↦ scalarJetPartial L ![p.2, p.1, 0] 2
    let L₂ : ℝ × ℝ → ℝ := fun p ↦ L ![p.2, p.1, 0]
    scalarHigherEulerLagrange L φ t =
      firstOrderScalarEL (singleReducedLagrangian L₀ L₂) φ t := by
  intro L₀ L₂
  obtain ⟨_, hL₂, hdec⟩ := degenerateSingle_affine_decomposition (hL.of_le (by norm_num)) hdeg
  have hinj : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (![p.2, p.1, 0] : Fin 3 → ℝ)) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_snd
    · exact contDiff_fst
    · exact contDiff_const
  have hL₀_2 : ContDiff ℝ 2 L₀ :=
    (contDiff_scalarJetPartial_fin (r := 2) hL 2).comp (hinj.of_le le_top)
  have hL_eq : L = fun j : Fin 3 → ℝ ↦ j 2 * L₀ (j 1, j 0) + L₂ (j 1, j 0) := funext fun j ↦ by
    have hj : j = ![j 0, j 1, j 2] := by ext i; fin_cases i <;> rfl
    conv_lhs => rw [hj, hdec (j 0) (j 1) (j 2)]
  rw [secondOrderEL_eq_secondOrderScalarEL, hL_eq]
  have hcomp : (fun p : ℝ × ℝ × ℝ ↦ p.1 * L₀ (p.2.1, p.2.2) + L₂ (p.2.1, p.2.2)) =
      fun p : ℝ × ℝ × ℝ ↦ ![p.2.2, p.2.1, p.1] 2 *
          L₀ (![p.2.2, p.2.1, p.1] 1, ![p.2.2, p.2.1, p.1] 0) +
        L₂ (![p.2.2, p.2.1, p.1] 1, ![p.2.2, p.2.1, p.1] 0) := rfl
  rw [← hcomp]
  exact ibp_secondOrder_affine_eulerLagrange_eq t hL₀_2 hL₂ hφ

/-- Primary constraint $\chi_p := p - L_0(q, \phi) \approx 0$ arising when
$\partial^2 L / \partial \dot{q}^2 = 0$ in Section 4.2. -/
noncomputable def degenerateSingleChiP (L₀ : ℝ × ℝ → ℝ)
    (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  w.2 1 - L₀ (w.1 1, w.1 0)

/-- The three primary constraints $(\Lambda, \psi, \chi_p)$ of the degenerate single-variable
second-order system on `(Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
noncomputable def degenerateSinglePrimaryConstraints (L₀ : ℝ × ℝ → ℝ) :
    Fin 3 → (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ :=
  ![singleLambdaConstraint, singlePsiConstraint, degenerateSingleChiP L₀]

/-- Secondary constraint $\Theta := P_\phi - (\partial_q L_2(q, \phi) -
q\,\partial_\phi L_0(q, \phi)) \approx 0$ generated by Dirac consistency $\dot{\chi}_p \approx 0$
(Section 4.2, line 565), fixing $P_\phi$ and eliminating the Ostrogradsky ghost. -/
noncomputable def degenerateSingleSecondaryConstraint (L₀ L₂ : ℝ × ℝ → ℝ)
    (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  w.2 0 - (deriv (fun u ↦ L₂ (u, w.1 0)) (w.1 1) -
    w.1 1 * deriv (fun s ↦ L₀ (w.1 1, s)) (w.1 0))

/-- Full Dirac consistency chain for the degenerate single-variable second-order system
(Section 4.2, line 565): starting from the total Hamiltonian
$H_T = P_\phi q - L_2(q, \phi) + (\dot{\lambda} + \mu)\Lambda + (\dot{\phi} - q + \nu)\psi +
\sigma\chi_p$,
(1) $\{\Lambda, H_T\} = 0$ fixes $\nu = q - \dot{\phi}$;
(2) $\{\chi_p, H_T\} = 0$ on the primary constraint surface (with $\nu = q - \dot{\phi}$)
reduces to the secondary constraint $\Theta = P_\phi - (\partial_q L_2 - q\,\partial_\phi L_0)
= 0$, restricting $P_\phi$;
(3) $\{\psi, H_T\} = 0$ fixes $\mu$ in terms of $\sigma$;
(4) $\{\Theta, \chi_p\} = \partial_\phi L_0 - \partial_q^2 L_2 + \partial_q(q\,\partial_\phi L_0)
\neq 0$ (generically nonzero), which when nonvanishing uniquely fixes $\sigma$. -/
theorem degenerateSingle_dirac_consistency {L₀ L₂ : ℝ × ℝ → ℝ}
    (hL₀ : ContDiff ℝ 2 L₀) (hL₂ : ContDiff ℝ 2 L₂)
    {φDot lamDot μ ν σ : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ}
    {w : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hwC : w ∈ constraintSurface (degenerateSinglePrimaryConstraints L₀))
    (hφDot : DifferentiableAt ℝ φDot w) (hlamDot : DifferentiableAt ℝ lamDot w)
    (hμ : DifferentiableAt ℝ μ w) (hν : DifferentiableAt ℝ ν w)
    (hσ : DifferentiableAt ℝ σ w) :
    let Hbase : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ :=
      fun w' ↦ w'.2 0 * w'.1 1 - L₂ (w'.1 1, w'.1 0)
    let mult : Fin 3 → (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ :=
      ![fun w' ↦ lamDot w' + μ w', fun w' ↦ φDot w' - w'.1 1 + ν w', σ]
    let HT : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ :=
      diracTotalHamiltonian Hbase mult (degenerateSinglePrimaryConstraints L₀)
    phasePoissonBracket singleLambdaConstraint HT w = φDot w - w.1 1 + ν w ∧
      phasePoissonBracket (degenerateSingleChiP L₀) HT w =
        -degenerateSingleSecondaryConstraint L₀ L₂ w -
          (φDot w - w.1 1 + ν w) * deriv (fun s ↦ L₀ (w.1 1, s)) (w.1 0) ∧
      phasePoissonBracket singlePsiConstraint HT w =
        deriv (fun s ↦ L₂ (w.1 1, s)) (w.1 0) - lamDot w - μ w +
          σ w * deriv (fun s ↦ L₀ (w.1 1, s)) (w.1 0) ∧
      phasePoissonBracket (degenerateSingleSecondaryConstraint L₀ L₂)
        (degenerateSingleChiP L₀) w =
        deriv (fun s ↦ L₀ (w.1 1, s)) (w.1 0) -
          deriv (fun s ↦ deriv (fun u ↦ L₂ (u, w.1 0)) s -
            s * deriv (fun r ↦ L₀ (s, r)) (w.1 0)) (w.1 1) := by
  intro Hbase mult HT
  have hL₀_d := hL₀.differentiable (by norm_num)
  have hL₂_d := hL₂.differentiable (by norm_num)
  have hp_map : DifferentiableAt ℝ (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ (w'.1 1, w'.1 0)) w :=
    (diffAt_fst_coord w 1).prodMk (diffAt_fst_coord w 0)
  have hH_diff : DifferentiableAt ℝ Hbase w :=
    ((diffAt_snd_coord w 0).mul (diffAt_fst_coord w 1)).sub ((hL₂_d _).comp w hp_map)
  have hmult_diff : ∀ s : Fin 3, DifferentiableAt ℝ (mult s) w := fun s ↦ by
    fin_cases s
    · exact hlamDot.add hμ
    · exact (hφDot.sub (diffAt_fst_coord w 1)).add hν
    · exact hσ
  have hχ_diff : DifferentiableAt ℝ (degenerateSingleChiP L₀) w :=
    (diffAt_snd_coord w 1).sub ((hL₀_d _).comp w hp_map)
  have hψ_diff : ∀ s : Fin 3,
      DifferentiableAt ℝ (degenerateSinglePrimaryConstraints L₀ s) w := fun s ↦ by
    fin_cases s
    · exact diffAt_snd_coord w 2
    · exact (diffAt_snd_coord w 0).sub (diffAt_fst_coord w 2)
    · exact hχ_diff
  have hH_pos0 : coordPosPartial 0 Hbase w = -deriv (fun s ↦ L₂ (w.1 1, s)) (w.1 0) := by
    have hL2_0 : coordPosPartial 0 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ L₂ (w'.1 1, w'.1 0)) w =
        deriv (fun s ↦ L₂ (w.1 1, s)) (w.1 0) := by
      rw [coordPosPartial_apply]
      have heq : (fun s : ℝ ↦ L₂ (Function.update w.1 0 s 1, Function.update w.1 0 s 0)) =
          fun s ↦ L₂ (w.1 1, s) := funext fun s ↦ by
        simp [Function.update_of_ne]
      rw [heq]
    let g1 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun w' ↦ w'.2 0 * w'.1 1
    let g2 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun w' ↦ L₂ (w'.1 1, w'.1 0)
    change coordPosPartial 0 (fun w' ↦ g1 w' - g2 w') w = _
    rw [coordPosPartial_sub 0 (F := g1) (G := g2)
        ((diffAt_snd_coord w 0).mul (diffAt_fst_coord w 1)) ((hL₂_d _).comp w hp_map)]
    dsimp only [g1, g2]
    rw [coordPosPartial_mul 0 (diffAt_snd_coord w 0) (diffAt_fst_coord w 1),
      coordPosPartial_coordVel, coordPosPartial_coordPos, hL2_0]
    simp
  have hH_pos1 : coordPosPartial 1 Hbase w =
      w.2 0 - deriv (fun u ↦ L₂ (u, w.1 0)) (w.1 1) := by
    have hL2_1 : coordPosPartial 1 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ L₂ (w'.1 1, w'.1 0)) w =
        deriv (fun u ↦ L₂ (u, w.1 0)) (w.1 1) := by
      rw [coordPosPartial_apply]
      have heq : (fun u : ℝ ↦ L₂ (Function.update w.1 1 u 1, Function.update w.1 1 u 0)) =
          fun u ↦ L₂ (u, w.1 0) := funext fun u ↦ by
        simp [Function.update_of_ne]
      rw [heq]
    let g1 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun w' ↦ w'.2 0 * w'.1 1
    let g2 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun w' ↦ L₂ (w'.1 1, w'.1 0)
    change coordPosPartial 1 (fun w' ↦ g1 w' - g2 w') w = _
    rw [coordPosPartial_sub 1 (F := g1) (G := g2)
        ((diffAt_snd_coord w 0).mul (diffAt_fst_coord w 1)) ((hL₂_d _).comp w hp_map)]
    dsimp only [g1, g2]
    rw [coordPosPartial_mul 1 (diffAt_snd_coord w 0) (diffAt_fst_coord w 1),
      coordPosPartial_coordVel, coordPosPartial_coordPos, hL2_1]
    simp
  have hH_pos2 : coordPosPartial 2 Hbase w = 0 := by
    rw [coordPosPartial_apply]
    have heq : (fun s : ℝ ↦ Hbase (Function.update w.1 2 s, w.2)) = fun _ ↦ Hbase w :=
      funext fun s ↦ by simp [Hbase, Function.update_of_ne]
    rw [heq, deriv_const]
  have hH_vel0 : coordVelPartial 0 Hbase w = w.1 1 := by
    rw [coordVelPartial_apply]
    have heq : (fun s : ℝ ↦ Hbase (w.1, Function.update w.2 0 s)) =
        fun s ↦ w.1 1 * s - L₂ (w.1 1, w.1 0) := funext fun s ↦ by
      simp [Hbase]; ring
    rw [heq, deriv_sub_const, deriv_const_mul_field, deriv_id'']; ring
  have hH_vel1 : coordVelPartial 1 Hbase w = 0 := by
    rw [coordVelPartial_apply]
    have heq : (fun s : ℝ ↦ Hbase (w.1, Function.update w.2 1 s)) = fun _ ↦ Hbase w :=
      funext fun s ↦ by simp [Hbase, Function.update_of_ne]
    rw [heq, deriv_const]
  have hH_vel2 : coordVelPartial 2 Hbase w = 0 := by
    rw [coordVelPartial_apply]
    have heq : (fun s : ℝ ↦ Hbase (w.1, Function.update w.2 2 s)) = fun _ ↦ Hbase w :=
      funext fun s ↦ by simp [Hbase, Function.update_of_ne]
    rw [heq, deriv_const]
  have hchi_pos0 : coordPosPartial 0 (degenerateSingleChiP L₀) w =
      -deriv (fun s ↦ L₀ (w.1 1, s)) (w.1 0) := by
    rw [coordPosPartial_apply]
    have heq : (fun s : ℝ ↦ degenerateSingleChiP L₀ (Function.update w.1 0 s, w.2)) =
        fun s ↦ w.2 1 - L₀ (w.1 1, s) := funext fun s ↦ by
      simp [degenerateSingleChiP, Function.update_of_ne]
    rw [heq, deriv_const_sub]
  have hchi_pos1 : coordPosPartial 1 (degenerateSingleChiP L₀) w =
      -deriv (fun u ↦ L₀ (u, w.1 0)) (w.1 1) := by
    rw [coordPosPartial_apply]
    have heq : (fun u : ℝ ↦ degenerateSingleChiP L₀ (Function.update w.1 1 u, w.2)) =
        fun u ↦ w.2 1 - L₀ (u, w.1 0) := funext fun u ↦ by
      simp [degenerateSingleChiP, Function.update_of_ne]
    rw [heq, deriv_const_sub]
  have hchi_pos2 : coordPosPartial 2 (degenerateSingleChiP L₀) w = 0 := by
    rw [coordPosPartial_apply]
    have heq : (fun s : ℝ ↦ degenerateSingleChiP L₀ (Function.update w.1 2 s, w.2)) =
        fun _ ↦ degenerateSingleChiP L₀ w := funext fun s ↦ by
      simp [degenerateSingleChiP, Function.update_of_ne]
    rw [heq, deriv_const]
  have hchi_vel0 : coordVelPartial 0 (degenerateSingleChiP L₀) w = 0 := by
    rw [coordVelPartial_apply]
    have heq : (fun s : ℝ ↦ degenerateSingleChiP L₀ (w.1, Function.update w.2 0 s)) =
        fun _ ↦ degenerateSingleChiP L₀ w := funext fun s ↦ by
      simp [degenerateSingleChiP, Function.update_of_ne]
    rw [heq, deriv_const]
  have hchi_vel1 : coordVelPartial 1 (degenerateSingleChiP L₀) w = 1 := by
    rw [coordVelPartial_apply]
    have heq : (fun s : ℝ ↦ degenerateSingleChiP L₀ (w.1, Function.update w.2 1 s)) =
        fun s ↦ s - L₀ (w.1 1, w.1 0) := funext fun s ↦ by
      simp [degenerateSingleChiP]
    rw [heq, deriv_sub_const, deriv_id'']
  have hchi_vel2 : coordVelPartial 2 (degenerateSingleChiP L₀) w = 0 := by
    rw [coordVelPartial_apply]
    have heq : (fun s : ℝ ↦ degenerateSingleChiP L₀ (w.1, Function.update w.2 2 s)) =
        fun _ ↦ degenerateSingleChiP L₀ w := funext fun s ↦ by
      simp [degenerateSingleChiP, Function.update_of_ne]
    rw [heq, deriv_const]
  have hbr_Lam_psi : phasePoissonBracket singleLambdaConstraint singlePsiConstraint w = 1 := by
    rw [bracket_singleLambda]
    change -coordPosPartial 2 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.2 0 - w'.1 2) w = 1
    rw [coordPosPartial_sub 2 (diffAt_snd_coord w 0) (diffAt_fst_coord w 2),
      coordPosPartial_coordVel, coordPosPartial_coordPos]
    norm_num
  have hbr_psi_Lam : phasePoissonBracket singlePsiConstraint singleLambdaConstraint w = -1 := by
    rw [phasePoissonBracket_swap, hbr_Lam_psi]
  have hbr_Lam_chi :
      phasePoissonBracket singleLambdaConstraint (degenerateSingleChiP L₀) w = 0 := by
    rw [bracket_singleLambda, hchi_pos2, neg_zero]
  have hbr_psi_chi : phasePoissonBracket singlePsiConstraint (degenerateSingleChiP L₀) w =
      deriv (fun s ↦ L₀ (w.1 1, s)) (w.1 0) := by
    rw [bracket_singlePsi, hchi_pos0, hchi_vel2]; ring
  have hbr_chi_Lam :
      phasePoissonBracket (degenerateSingleChiP L₀) singleLambdaConstraint w = 0 := by
    rw [phasePoissonBracket_swap, hbr_Lam_chi, neg_zero]
  have hbr_chi_psi : phasePoissonBracket (degenerateSingleChiP L₀) singlePsiConstraint w =
      -deriv (fun s ↦ L₀ (w.1 1, s)) (w.1 0) := by
    rw [phasePoissonBracket_swap, hbr_psi_chi]
  have hbr_chi_H : phasePoissonBracket (degenerateSingleChiP L₀) Hbase w =
      -(w.2 0 - deriv (fun u ↦ L₂ (u, w.1 0)) (w.1 1)) -
        w.1 1 * deriv (fun s ↦ L₀ (w.1 1, s)) (w.1 0) := by
    rw [phasePoissonBracket_def, Fin.sum_univ_three]
    rw [hchi_pos0, hchi_pos1, hchi_pos2, hchi_vel0, hchi_vel1, hchi_vel2,
      hH_pos0, hH_pos1, hH_pos2, hH_vel0, hH_vel1, hH_vel2]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change phasePoissonBracket (degenerateSinglePrimaryConstraints L₀ 0) HT w = _
    rw [phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface
        hwC hH_diff hmult_diff hψ_diff 0, Fin.sum_univ_three]
    have h00 : diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 0 0 = 0 := by
      rw [diracBracketMatrix_apply, phasePoissonBracket_self]
    have h01 : diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 0 1 = 1 :=
      hbr_Lam_psi
    have h02 : diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 0 2 = 0 :=
      hbr_Lam_chi
    change phasePoissonBracket singleLambdaConstraint Hbase w +
      (diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 0 0 * mult 0 w +
        diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 0 1 * mult 1 w +
        diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 0 2 * mult 2 w) = _
    rw [h00, h01, h02, bracket_singleLambda, hH_pos2]
    simp [mult]
  · change phasePoissonBracket (degenerateSinglePrimaryConstraints L₀ 2) HT w = _
    rw [phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface
        hwC hH_diff hmult_diff hψ_diff 2, Fin.sum_univ_three]
    have h20 : diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 2 0 = 0 :=
      hbr_chi_Lam
    have h21 : diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 2 1 =
        -deriv (fun s ↦ L₀ (w.1 1, s)) (w.1 0) :=
      hbr_chi_psi
    have h22 : diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 2 2 = 0 := by
      rw [diracBracketMatrix_apply, phasePoissonBracket_self]
    change phasePoissonBracket (degenerateSingleChiP L₀) Hbase w +
      (diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 2 0 * mult 0 w +
        diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 2 1 * mult 1 w +
        diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 2 2 * mult 2 w) = _
    rw [h20, h21, h22, hbr_chi_H]
    simp only [mult, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add,
      degenerateSingleSecondaryConstraint]
    ring
  · change phasePoissonBracket (degenerateSinglePrimaryConstraints L₀ 1) HT w = _
    rw [phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface
        hwC hH_diff hmult_diff hψ_diff 1, Fin.sum_univ_three]
    have h10 : diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 1 0 = -1 :=
      hbr_psi_Lam
    have h11 : diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 1 1 = 0 := by
      rw [diracBracketMatrix_apply, phasePoissonBracket_self]
    have h12 : diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 1 2 =
        deriv (fun s ↦ L₀ (w.1 1, s)) (w.1 0) :=
      hbr_psi_chi
    change phasePoissonBracket singlePsiConstraint Hbase w +
      (diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 1 0 * mult 0 w +
        diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 1 1 * mult 1 w +
        diracBracketMatrix (degenerateSinglePrimaryConstraints L₀) w 1 2 * mult 2 w) = _
    rw [h10, h11, h12, bracket_singlePsi, hH_pos0, hH_vel2]
    have hm2 : mult 2 w = σ w := rfl
    rw [hm2]
    simp only [mult, Matrix.cons_val_zero, zero_mul, add_zero]
    ring
  · rw [phasePoissonBracket_def, Fin.sum_univ_three]
    have hTp1 : coordPosPartial 1 (degenerateSingleSecondaryConstraint L₀ L₂) w =
        -deriv (fun s ↦ deriv (fun u ↦ L₂ (u, w.1 0)) s -
          s * deriv (fun r ↦ L₀ (s, r)) (w.1 0)) (w.1 1) := by
      rw [coordPosPartial_apply]
      have heq : (fun s : ℝ ↦
          degenerateSingleSecondaryConstraint L₀ L₂ (Function.update w.1 1 s, w.2)) =
          fun s ↦ w.2 0 - (deriv (fun u ↦ L₂ (u, w.1 0)) s -
            s * deriv (fun r ↦ L₀ (s, r)) (w.1 0)) := funext fun s ↦ by
        simp [degenerateSingleSecondaryConstraint, Function.update_of_ne]
      rw [heq, deriv_const_sub]
    have hTv0 : coordVelPartial 0 (degenerateSingleSecondaryConstraint L₀ L₂) w = 1 := by
      rw [coordVelPartial_apply]
      have heq : (fun s : ℝ ↦
          degenerateSingleSecondaryConstraint L₀ L₂ (w.1, Function.update w.2 0 s)) =
          fun s ↦ s - (deriv (fun u ↦ L₂ (u, w.1 0)) (w.1 1) -
            w.1 1 * deriv (fun r ↦ L₀ (w.1 1, r)) (w.1 0)) := funext fun s ↦ by
        simp [degenerateSingleSecondaryConstraint]
      rw [heq, deriv_sub_const, deriv_id'']
    have hTv1 : coordVelPartial 1 (degenerateSingleSecondaryConstraint L₀ L₂) w = 0 := by
      rw [coordVelPartial_apply]
      have heq : (fun s : ℝ ↦
          degenerateSingleSecondaryConstraint L₀ L₂ (w.1, Function.update w.2 1 s)) =
          fun _ ↦ degenerateSingleSecondaryConstraint L₀ L₂ w := funext fun s ↦ by
        simp [degenerateSingleSecondaryConstraint, Function.update_of_ne]
      rw [heq, deriv_const]
    have hTv2 : coordVelPartial 2 (degenerateSingleSecondaryConstraint L₀ L₂) w = 0 := by
      rw [coordVelPartial_apply]
      have heq : (fun s : ℝ ↦
          degenerateSingleSecondaryConstraint L₀ L₂ (w.1, Function.update w.2 2 s)) =
          fun _ ↦ degenerateSingleSecondaryConstraint L₀ L₂ w := funext fun s ↦ by
        simp [degenerateSingleSecondaryConstraint, Function.update_of_ne]
      rw [heq, deriv_const]
    rw [hTp1, hTv0, hTv1, hTv2, hchi_pos0, hchi_pos1, hchi_pos2, hchi_vel0, hchi_vel1, hchi_vel2]
    ring

/-- Concrete degenerate single-variable second-order benchmark Lagrangian
$L_{\mathrm{deg}}(\phi, \dot{\phi}, \ddot{\phi}) = -\ddot{\phi}\,\phi + \frac{1}{2}\dot{\phi}^2$
on `Fin 3 → ℝ`. -/
noncomputable def degenerateSingleBenchmarkLagrangian (j : Fin 3 → ℝ) : ℝ :=
  -j 2 * j 0 + (1 / 2 : ℝ) * (j 1) ^ 2

/-- Verification of Section 4.2 on `degenerateSingleBenchmarkLagrangian`:
(1) $L_0(\dot{\phi}, \phi) = -\phi$ and $L_2(\dot{\phi}, \phi) = \frac{1}{2}\dot{\phi}^2$;
(2) `singleReducedLagrangian L₀ L₂ (v, φ) = (3 / 2) * v ^ 2`;
(3) the secondary constraint is $\Theta = P_\phi - 2q$ with $\{\Theta, \chi_p\} = -3 \neq 0$. -/
theorem degenerateSingleBenchmark_properties (φ v a : ℝ) (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    let L₀ : ℝ × ℝ → ℝ := fun p ↦ -p.2
    let L₂ : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * p.1 ^ 2
    degenerateSingleBenchmarkLagrangian ![φ, v, a] = a * L₀ (v, φ) + L₂ (v, φ) ∧
      singleReducedLagrangian L₀ L₂ (v, φ) = (3 / 2 : ℝ) * v ^ 2 ∧
      degenerateSingleSecondaryConstraint L₀ L₂ w = w.2 0 - 2 * w.1 1 ∧
      phasePoissonBracket (degenerateSingleSecondaryConstraint L₀ L₂)
        (degenerateSingleChiP L₀) w = -3 := by
  intro L₀ L₂
  have hL₀ : ContDiff ℝ 2 L₀ := contDiff_snd.neg
  have hL₂ : ContDiff ℝ 2 L₂ := contDiff_const.mul (contDiff_fst.pow 2)
  have hd_L₀ : ∀ q φ' : ℝ, deriv (fun s : ℝ ↦ L₀ (q, s)) φ' = -1 := fun q φ' ↦ by
    have hfun : (fun s : ℝ ↦ L₀ (q, s)) = fun s : ℝ ↦ -s := rfl
    rw [hfun, deriv_neg]
  have hd_L₂ : ∀ q φ' : ℝ, deriv (fun u : ℝ ↦ L₂ (u, φ')) q = q := fun q φ' ↦ by
    have hfun : (fun u : ℝ ↦ L₂ (u, φ')) = fun u : ℝ ↦ (1 / 2 : ℝ) * (u * u) :=
      funext fun u ↦ by simp [L₂]; ring
    rw [hfun]
    have hd : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (u * u))
        ((1 / 2 : ℝ) * (1 * q + q * 1)) q :=
      ((hasDerivAt_id q).fun_mul (hasDerivAt_id q)).const_mul (1 / 2 : ℝ)
    rw [hd.deriv]; ring
  have hΘ : degenerateSingleSecondaryConstraint L₀ L₂ =
      fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.2 0 - 2 * w'.1 1 := funext fun w' ↦ by
    rw [degenerateSingleSecondaryConstraint, hd_L₂, hd_L₀]; ring
  refine ⟨?_, ?_, congrFun hΘ w, ?_⟩
  · simp [degenerateSingleBenchmarkLagrangian, L₀, L₂]
  · rw [singleReducedLagrangian]
    have hint : (fun s : ℝ ↦ ∫ u in (0 : ℝ)..v, L₀ (u, s)) = fun s : ℝ ↦ (-v) * s :=
      funext fun s ↦ by
        simp only [L₀, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hint, deriv_const_mul_field, deriv_id'']
    dsimp only [L₂]; ring
  · rw [hΘ]
    rw [phasePoissonBracket_def, Fin.sum_univ_three]
    have hp0 :
        coordPosPartial 0 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.2 0 - 2 * w'.1 1) w = 0 := by
      rw [coordPosPartial_apply]; simp [Function.update_of_ne]
    have hp1 :
        coordPosPartial 1 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.2 0 - 2 * w'.1 1) w = -2 := by
      rw [coordPosPartial_apply]
      have heq : (fun s : ℝ ↦ w.2 0 - 2 * Function.update w.1 1 s 1) =
          fun s ↦ (-2) * s + w.2 0 := funext fun s ↦ by rw [Function.update_self]; ring
      rw [heq, deriv_linear]
    have hp2 :
        coordPosPartial 2 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.2 0 - 2 * w'.1 1) w = 0 := by
      rw [coordPosPartial_apply]; simp [Function.update_of_ne]
    have hv0 :
        coordVelPartial 0 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.2 0 - 2 * w'.1 1) w = 1 := by
      rw [coordVelPartial_apply]
      have heq : (fun s : ℝ ↦ Function.update w.2 0 s 0 - 2 * w.1 1) =
          fun s ↦ s - 2 * w.1 1 := funext fun s ↦ by rw [Function.update_self]
      rw [heq, deriv_sub_const, deriv_id'']
    have hv1 :
        coordVelPartial 1 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.2 0 - 2 * w'.1 1) w = 0 := by
      rw [coordVelPartial_apply]; simp [Function.update_of_ne]
    have hv2 :
        coordVelPartial 2 (fun w' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ w'.2 0 - 2 * w'.1 1) w = 0 := by
      rw [coordVelPartial_apply]; simp [Function.update_of_ne]
    have hcp0 : coordPosPartial 0 (degenerateSingleChiP L₀) w = 1 := by
      rw [coordPosPartial_apply]
      have heq : (fun s : ℝ ↦ degenerateSingleChiP L₀ (Function.update w.1 0 s, w.2)) =
          fun s ↦ s + w.2 1 := funext fun s ↦ by
        simp [degenerateSingleChiP, L₀]; ring
      rw [heq, deriv_add_const, deriv_id'']
    have hcp1 : coordPosPartial 1 (degenerateSingleChiP L₀) w = 0 := by
      rw [coordPosPartial_apply]; simp [degenerateSingleChiP, L₀, Function.update_of_ne]
    have hcv0 : coordVelPartial 0 (degenerateSingleChiP L₀) w = 0 := by
      rw [coordVelPartial_apply]; simp [degenerateSingleChiP, L₀, Function.update_of_ne]
    have hcv1 : coordVelPartial 1 (degenerateSingleChiP L₀) w = 1 := by
      rw [coordVelPartial_apply]
      have heq : (fun s : ℝ ↦ degenerateSingleChiP L₀ (w.1, Function.update w.2 1 s)) =
          fun s ↦ s + w.1 0 := funext fun s ↦ by
        simp [degenerateSingleChiP, L₀]
      rw [heq, deriv_add_const, deriv_id'']
    rw [hp0, hp1, hp2, hv0, hv1, hv2, hcp0, hcp1, hcv0, hcv1]
    ring

end DegenerateSingle

end Papers.arxiv_2211_14319
