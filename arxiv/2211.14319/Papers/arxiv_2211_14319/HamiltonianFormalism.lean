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
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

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
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Introduction to the Hamiltonian Formalism and Variational Euler--Lagrange Equations

Formalization under standard Lean axioms of Appendix A (`\label{sec:EL}`) and Section 3
(`\label{sec:introham}`) of Eleonora Svanberg's thesis *Theories with higher-order time
derivatives and the Ostrogradsky ghost* (`arXiv:2211.14319v1`).

## Main declarations

- **Appendix A (`\label{sec:EL}`)**: `multiJetPartial`, `multiJetPartial_apply`,
  `multiJetPartial_eq_jetSlotDeriv`, `higherEulerLagrange_apply_single`,
  `higherEulerLagrange_fin_two_apply_single`, `hasDerivAt_secondOrderAction`,
  `secondOrder_eulerLagrange_variational`, `nthOrder_eulerLagrange_variational`.
- **Ostrogradsky Theorem**: `ostrogradskyTheorem_multiDOF`, `ostrogradskyTheorem_scalar`.
- **Section 3.1 (Degeneracy & Example E1)**: `firstOrder_el_iff_kineticMatrix`,
  `firstOrder_accel_eq_inv_mulVec`, `degeneracy_det_eq_zero_iff`, `lagrangianConstraint`,
  `lagrangianConstraint_apply`, `lagrangianConstraint_of_el`, `exampleE1Lagrangian`,
  `exampleE1Lagrangian_apply`, `kineticMatrix_exampleE1_entry`, `kineticMatrix_exampleE1`,
  `det_kineticMatrix_exampleE1`, `nullVec_exampleE1`, `lagrangianResidual_exampleE1`,
  `constraint_exampleE1`, `exampleE1_el_implies_potential_sum_zero`, `exampleE1ToRot`,
  `exampleE1FromRot`, `exampleE1FromRot_toRot`, `exampleE1ToRot_fromRot`, `exampleE1RotLagrangian`,
  `exampleE1RotLagrangian_apply`, `exampleE1Lagrangian_fromRot`,
  `exampleE1RotLagrangian_psi_el_iff`.
- **Section 3.2 (Primary constraints, Figure 1 & Examples E2--E3)**:
  `coordVelPartial_canonicalMomenta_eq_kineticMatrix`, `legendreMap`, `legendreMap_apply`,
  `legendreMap_local_diffeo_iff_det_ne_zero`, `exampleE2Momenta_eq`,
  `exampleE2PrimaryConstraint`, `exampleE2PrimaryConstraint_apply`,
  `figure1_image_subset_constraint`, `figure1_fiber_collapse`,
  `figure1_normal_orthogonal_tangent`, `legendre_variation_orth_tangent`, `diracNormalDelta`,
  `diracNormalDelta_apply`, `exists_multipliers_diracNormalDelta_eq`,
  `diracTotalHamiltonian_variational_hamilton_eqs`, `coordVelPartial_diracTotalHamiltonian_expand`,
  `neg_coordPosPartial_diracTotalHamiltonian_expand`, `weak_hamilton_eqs_diracTotalHamiltonian`,
  `exampleE3CanonicalHamiltonian`, `exampleE3TotalHamiltonian`, `exampleE3TotalHamiltonian_apply`,
  `exampleE3TotalHamiltonian_eq_diracTotalHamiltonian`, `exampleE3TotalHamiltonian_legendre_eq`.
- **Section 3.3 (Secondary constraints, Dirac termination & Example E4)**:
  `dirac_secondary_constraint_evolution`, `dirac_secondClass_unique_multipliers`,
  `dirac_nullVec_secondary_constraint`, `dirac_firstClass_gauge_freedom`,
  `dirac_consistency_trichotomy`, `exampleE4SecondaryConstraint`,
  `exampleE4SecondaryConstraint_apply`, `exampleE4_primary_evolution`,
  `exampleE4_primary_evolution_weak`, `exampleE4CoeffA`, `exampleE4CoeffB`, `exampleE4RemainderPsi`,
  `exampleE4CoeffB_eq_hessian_sum`, `exampleE4_secondary_evolution`,
  `exampleE4_fixes_multiplier_of_ne_zero`.

## Source correspondence

Corresponds to `text.tex`, Appendix A (lines 931--970) and
Section 3 (lines 224--509) of `arXiv:2211.14319v1`:
- Appendix A (`\label{sec:EL}`): `hasDerivAt_secondOrderAction`,
  `secondOrder_eulerLagrange_variational` (Eq. `(A.6)`), `nthOrder_eulerLagrange_variational`
  (`\label{eq:EL}`, Eq. `(A.7)`).
- Section 3 (`\label{sec:introham}`): Ostrogradsky Theorem (line 226:
  `ostrogradskyTheorem_multiDOF`, `ostrogradskyTheorem_scalar`); Section 3.1 (`\label{eq:defK}`,
  `\label{eq:degcond}`, `\label{eq:lagconst}`, Example `(E1)` `(E1.1)`--`(E1.4)`); Section 3.2
  (`\label{eq:Hdef}`, `\label{eq:defmom}`, Example `(E2)` `(E2.1)`,
  Figure 1 `\label{fig:primconst}`, `\label{eq:vecvarH}`, `\label{eq:defdelta}`,
  `\label{eq:defHtot}`, Example `(E3)` `(E3.1)`--`(E3.2b)`); Section 3.3
  (`\label{eq:secondaryconst}`, 3-case termination, Example `(E4)` `(E4.1)`--`(E4.4)`).

- Note on Section 3.1, Eq. `(E1.2b)`: the source displays
  $M_i = (\partial V / \partial q^1, \partial V / \partial q^2)^{\mathrm{T}}$ for
  $L = \frac{1}{2}(\dot{q}^1 - \dot{q}^2)^2 - V(q^1, q^2)$, omitting the minus sign in
  $M_i = \partial L / \partial q^i - (\partial^2 L / \partial \dot{q}^i \partial q^j)\dot{q}^j =
  -\partial V / \partial q^i$ (which cancels when equated to zero in `(E1.3)`).
- Note on Section 3.2, Eq. `(39a)` (first subequation following Eq. `(36)`): the source writes
  $\dot{q}^i = \frac{\partial(H + \mu^s\psi_s)}{\partial p_i}
  + \frac{\partial\mu^s}{\partial p_i}\psi_s$; by the product rule
  $\frac{\partial(H + \mu^s\psi_s)}{\partial p_i} = \frac{\partial H}{\partial p_i}
  + \frac{\partial\mu^s}{\partial p_i}\psi_s + \mu^s\frac{\partial\psi_s}{\partial p_i}$, the
  multiplier-derivative term carries the minus sign $-\frac{\partial\mu^s}{\partial p_i}\psi_s$
  (which vanishes on the primary constraint surface $\psi_s = 0$).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval Matrix Topology
open Dynamics

namespace Papers.arxiv_2211_14319

/-! ### Private Calculus and Linear-Algebra Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma iteratedDeriv_comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Λ : F →L[ℝ] ℝ) {m : ℕ} {g : ℝ → F} {t : ℝ} (hg : ContDiffAt ℝ m g t) :
    iteratedDeriv m (fun s ↦ Λ (g s)) t = Λ (iteratedDeriv m g t) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hev : (fun s ↦ iteratedDeriv m (fun r ↦ Λ (g r)) s) =ᶠ[𝓝 t]
        fun s ↦ Λ (iteratedDeriv m g s) := by
      filter_upwards [(hg.eventually (by simp)).mono fun s hs ↦
        hs.of_le (Nat.cast_le.mpr (Nat.le_succ m))] with s hs
      exact ih hs
    have hcd : ContDiffAt ℝ 1 (iteratedDeriv m g) t := by
      rw [iteratedDeriv_eq_equiv_comp]
      exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m)
        F).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp t
          (hg.iteratedFDeriv_right (i := m) (m := 1) (by exact_mod_cast (by omega : 1 + m ≤ m + 1)))
    rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
    exact (Λ.hasFDerivAt.comp_hasDerivAt t (hcd.differentiableAt one_ne_zero).hasDerivAt).deriv

private lemma contDiffAt_iteratedDeriv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m k r : ℕ} {f : ℝ → F} {t : ℝ} (hf : ContDiffAt ℝ r f t) (hmkr : m + k ≤ r) :
    ContDiffAt ℝ m (iteratedDeriv k f) t := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k)
    F).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp t
      (hf.iteratedFDeriv_right (i := k) (m := m) (by exact_mod_cast hmkr))

private lemma contDiffAt_jetSlotDeriv_local {m n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : (Fin (n + 1) → E) → ℝ}
    {j : Fin (n + 1) → E} (hL : ContDiffAt ℝ (m + 1) L j) (k : Fin (n + 1)) :
    ContDiffAt ℝ m (fun j' ↦ jetSlotDeriv L j' k) j := by
  have hupd : ContDiff ℝ (m + 1) (fun p : (Fin (n + 1) → E) × E ↦ Function.update p.1 k p.2) := by
    rw [contDiff_pi]; intro i
    rcases eq_or_ne i k with rfl | hik
    · simpa [Function.update_self] using contDiff_snd (𝕜 := ℝ) (E := Fin (n + 1) → E) (F := E)
    · rw [show (fun p : (Fin (n + 1) → E) × E ↦ Function.update p.1 k p.2 i) =
        (fun j' : Fin (n + 1) → E ↦ j' i) ∘ Prod.fst from
        funext fun p ↦ Function.update_of_ne hik p.2 p.1]
      exact (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ E) i).comp
        (contDiff_fst (𝕜 := ℝ) (E := Fin (n + 1) → E) (F := E))
  have hcomp : ContDiffAt ℝ (m + 1)
      (Function.uncurry fun (j' : Fin (n + 1) → E) (v : E) ↦ L (Function.update j' k v))
      (j, j k) := (Function.update_eq_self k j ▸ hL).comp (j, j k) hupd.contDiffAt
  rw [show (fun j' ↦ jetSlotDeriv L j' k) =
      fun j' ↦ fderiv ℝ (fun v : E ↦ L (Function.update j' k v)) (j' k) from
    funext fun j' ↦ jetSlotDeriv_def L j' k]
  exact ContDiffAt.fderiv (f := fun (j' : Fin (n + 1) → E) (v : E) ↦ L (Function.update j' k v))
    hcomp (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ E) k).contDiffAt le_rfl

private lemma contDiffAt_jetSlotDeriv_jetProlongation_local {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : (Fin (n + 1) → E) → ℝ}
    {φ : ℝ → E} {t : ℝ} (hL : ContDiffAt ℝ (n + 1) L (jetProlongation n φ t))
    (hφ : ContDiffAt ℝ (2 * n) φ t) (k : Fin (n + 1)) :
    ContDiffAt ℝ n (fun s ↦ jetSlotDeriv L (jetProlongation n φ s) k) t := by
  have hjet : (fun s ↦ jetProlongation n φ s) = fun s (r : Fin (n + 1)) ↦ iteratedDeriv r.1 φ s :=
    funext fun s ↦ funext fun r ↦ jetProlongation_apply n φ s r
  have hcd : ContDiffAt ℝ n (fun s ↦ jetProlongation n φ s) t := by
    rw [hjet]; exact contDiffAt_pi.2 fun r : Fin (n + 1) ↦
      contDiffAt_iteratedDeriv_le (m := n) (k := r.1) (r := 2 * n) hφ (by omega)
  exact (contDiffAt_jetSlotDeriv_local hL k).comp t hcd

private lemma differentiableAt_coordPos {m : ℕ} (i : Fin m)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    DifferentiableAt ℝ (fun w : (Fin m → ℝ) × (Fin m → ℝ) ↦ w.1 i) z :=
  differentiableAt_pi.mp differentiableAt_fst i

private lemma differentiableAt_coordVel {m : ℕ} (i : Fin m)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    DifferentiableAt ℝ (fun w : (Fin m → ℝ) × (Fin m → ℝ) ↦ w.2 i) z :=
  differentiableAt_pi.mp differentiableAt_snd i

private lemma deriv_half_sq (x : ℝ) :
    deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) x = x := by
  have heq : (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) = fun s : ℝ ↦ (1 / 2 : ℝ) * (s * s) :=
    funext fun s ↦ by ring
  have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s * s))
      ((1 / 2 : ℝ) * (1 * x + x * 1)) x :=
    ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (1 / 2 : ℝ)
  rw [heq, hd.deriv]; ring

private noncomputable def matrixMulVecEquiv {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (hdet : K.det ≠ 0) : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
  have hu : IsUnit K.det := isUnit_iff_ne_zero.mpr hdet
  let toLin : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ∑ j : Fin m, K i j • ContinuousLinearMap.proj j
  let invLin : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ∑ j : Fin m, K⁻¹ i j • ContinuousLinearMap.proj j
  have hto : ∀ v, toLin v = K.mulVec v := fun v ↦ by
    ext i; simp [toLin, Matrix.mulVec, dotProduct]
  have hinv : ∀ w, invLin w = K⁻¹.mulVec w := fun w ↦ by
    ext i; simp [invLin, Matrix.mulVec, dotProduct]
  { toFun := toLin
    map_add' := toLin.map_add
    map_smul' := toLin.map_smul
    invFun := invLin
    left_inv := fun v ↦ by
      rw [hto, hinv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul K hu, Matrix.one_mulVec]
    right_inv := fun w ↦ by
      rw [hinv, hto, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hu, Matrix.one_mulVec]
    continuous_toFun := toLin.continuous
    continuous_invFun := invLin.continuous }

private noncomputable def blockTriangularEquiv_fin {F G H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D₁ : F →L[ℝ] H) (M : G ≃L[ℝ] H) : (F × G) ≃L[ℝ] (F × H) where
  toFun p := (p.1, D₁ p.1 + M p.2)
  map_add' p q := by ext <;> simp [add_add_add_comm]
  map_smul' c p := by ext <;> simp [smul_add]
  invFun q := (q.1, M.symm (q.2 - D₁ q.1))
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk ((D₁.continuous.comp continuous_fst).add
    (M.continuous.comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk (M.symm.continuous.comp
    (continuous_snd.sub (D₁.continuous.comp continuous_fst)))

/-! ### Appendix A: Variational Higher-Order Euler--Lagrange Equations -/

section AppendixA

/-- The coordinate partial derivative $\partial L / \partial \phi^{i(k)}(j)$ of a multi-coordinate
$n$-th order Lagrangian $L \colon (\mathrm{Fin}(n + 1) \to \mathbb{R}^d) \to \mathbb{R}$ with
respect to the $i$-th coordinate of the $k$-th jet slot. -/
noncomputable def multiJetPartial {n d : ℕ} (L : (Fin (n + 1) → (Fin d → ℝ)) → ℝ)
    (j : Fin (n + 1) → (Fin d → ℝ)) (k : Fin (n + 1)) (i : Fin d) : ℝ :=
  deriv (fun s : ℝ ↦ L (Function.update j k (Function.update (j k) i s))) (j k i)

/-- Evaluation formula for `multiJetPartial`. -/
@[simp, grind =]
theorem multiJetPartial_apply {n d : ℕ} (L : (Fin (n + 1) → (Fin d → ℝ)) → ℝ)
    (j : Fin (n + 1) → (Fin d → ℝ)) (k : Fin (n + 1)) (i : Fin d) :
    multiJetPartial L j k i =
      deriv (fun s : ℝ ↦ L (Function.update j k (Function.update (j k) i s))) (j k i) :=
  (rfl)

/-- For a Fr\'echet-differentiable multi-coordinate Lagrangian `L` at `j`, `multiJetPartial L j k i`
equals `jetSlotDeriv L j k (Pi.single i 1)`. -/
theorem multiJetPartial_eq_jetSlotDeriv {n d : ℕ} {L : (Fin (n + 1) → (Fin d → ℝ)) → ℝ}
    {j : Fin (n + 1) → (Fin d → ℝ)} (hL : DifferentiableAt ℝ L j)
    (k : Fin (n + 1)) (i : Fin d) :
    multiJetPartial L j k i = jetSlotDeriv L j k (Pi.single i 1) := by
  have hLj : HasFDerivAt L (fderiv ℝ L j) (Function.update j k (j k)) := by
    rw [Function.update_eq_self]; exact hL.hasFDerivAt
  have hslot_diff : DifferentiableAt ℝ (fun u : Fin d → ℝ ↦ L (Function.update j k u)) (j k) :=
    (hLj.comp (j k) (hasFDerivAt_update j (j k))).differentiableAt
  have hslot_fd : HasFDerivAt (fun u : Fin d → ℝ ↦ L (Function.update j k u))
      (jetSlotDeriv L j k) (Function.update (j k) i (j k i)) := by
    rw [Function.update_eq_self, jetSlotDeriv_def]; exact hslot_diff.hasFDerivAt
  have hcoord : HasDerivAt (fun s : ℝ ↦ Function.update (j k) i s) (Pi.single i 1) (j k i) := by
    rw [hasDerivAt_pi]; intro i'
    rcases eq_or_ne i' i with rfl | hi'
    · simpa [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (j k i')
    · simpa [Function.update_of_ne hi', Pi.single_eq_of_ne hi'] using
        hasDerivAt_const (j k i) (j k i')
  exact (hslot_fd.comp_hasDerivAt (j k i) hcoord).deriv

/-- Coordinate component of `Dynamics.higherEulerLagrange` for $n$-th order multi-coordinate
Lagrangians. -/
theorem higherEulerLagrange_apply_single {n d : ℕ} {L : (Fin (n + 1) → (Fin d → ℝ)) → ℝ}
    {φ : ℝ → (Fin d → ℝ)} {t : ℝ}
    (hL : ContDiffAt ℝ (n + 1) L (jetProlongation n φ t))
    (hφ : ContDiffAt ℝ (2 * n) φ t) (i : Fin d) :
    higherEulerLagrange L φ t (Pi.single i 1) =
      ∑ k : Fin (n + 1), (-1 : ℝ) ^ k.1 *
        iteratedDeriv k.1 (fun s ↦ multiJetPartial L (jetProlongation n φ s) k i) t := by
  rw [higherEulerLagrange_apply]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg ((-1 : ℝ) ^ k.1 * ·) ?_
  have hjet : jetProlongation n φ = fun s (r : Fin (n + 1)) ↦ iteratedDeriv r.1 φ s :=
    funext fun s ↦ funext fun r ↦ jetProlongation_apply n φ s r
  have hjet_cont : ContinuousAt (jetProlongation n φ) t := by
    rw [hjet]; exact (contDiffAt_pi.2 fun r : Fin (n + 1) ↦
      contDiffAt_iteratedDeriv_le (m := 0) (k := r.1) (r := 2 * n) hφ (by omega)).continuousAt
  have hL_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ L (jetProlongation n φ s) := by
    filter_upwards [hjet_cont.preimage_mem_nhds (hL.eventually (by simp))] with s hs
    have hs' : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) L (jetProlongation n φ s) := hs
    exact hs'.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)
  have hpart_ev : (fun s ↦ multiJetPartial L (jetProlongation n φ s) k i) =ᶠ[𝓝 t]
      fun s ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1))
        (jetSlotDeriv L (jetProlongation n φ s) k) :=
    hL_ev.mono fun s hs ↦ multiJetPartial_eq_jetSlotDeriv hs k i
  rw [hpart_ev.iteratedDeriv_eq]
  exact (iteratedDeriv_comp_clm (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1))
    ((contDiffAt_jetSlotDeriv_jetProlongation_local hL hφ k).of_le
      (by exact_mod_cast (by omega : k.1 ≤ n)))).symm

/-- Coordinate component of `Dynamics.higherEulerLagrange` for second-order ($n = 2$)
multi-coordinate Lagrangians. -/
theorem higherEulerLagrange_fin_two_apply_single {d : ℕ} {L : (Fin 3 → (Fin d → ℝ)) → ℝ}
    {φ : ℝ → (Fin d → ℝ)} {t : ℝ}
    (hL : ContDiffAt ℝ 3 L (jetProlongation 2 φ t))
    (hφ : ContDiffAt ℝ 4 φ t) (i : Fin d) :
    higherEulerLagrange L φ t (Pi.single i 1) =
      multiJetPartial L (jetProlongation 2 φ t) 0 i -
        deriv (fun s ↦ multiJetPartial L (jetProlongation 2 φ s) 1 i) t +
        iteratedDeriv 2 (fun s ↦ multiJetPartial L (jetProlongation 2 φ s) 2 i) t := by
  rw [higherEulerLagrange_apply_single hL hφ i, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_mul, iteratedDeriv_zero, Fin.val_one, pow_one,
    neg_one_mul, iteratedDeriv_one, Fin.val_two, even_two, Even.neg_pow, one_pow]
  ring

private lemma higherEulerLagrange_eval_pi {n d : ℕ} (L : (Fin (n + 1) → (Fin d → ℝ)) → ℝ)
    (φ : ℝ → (Fin d → ℝ)) (t : ℝ) (v : Fin d → ℝ) :
    higherEulerLagrange L φ t v =
      ∑ i : Fin d, higherEulerLagrange L φ t (Pi.single i 1) * v i := by
  have hv : v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) := by
    ext r; rw [Finset.sum_apply, Finset.sum_eq_single r] <;> simp +contextual
  conv_lhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- **First variation formula for second-order multi-coordinate actions** (Appendix A):
for $L \colon (\mathrm{Fin}\,3 \to \mathbb{R}^d) \to \mathbb{R}$, $t_1 < t_2$, and $\eta$ with
$\eta(t_1) = \eta(t_2) = 0$ and $\dot{\eta}(t_1) = \dot{\eta}(t_2) = 0$, the first variation of
$S[\phi] = \int_{t_1}^{t_2} L(\phi, \dot{\phi}, \ddot{\phi})\,\mathrm{d}t$ at $\varepsilon = 0$
integrates $(\partial_{\phi^i} L - \frac{\mathrm{d}}{\mathrm{d}t}\partial_{\dot{\phi}^i} L +
\frac{\mathrm{d}^2}{\mathrm{d}t^2}\partial_{\ddot{\phi}^i} L)\eta^i$. -/
theorem hasDerivAt_secondOrderAction {d : ℕ} {L : (Fin 3 → (Fin d → ℝ)) → ℝ}
    {φ η : ℝ → (Fin d → ℝ)} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hL : ∀ t ∈ Icc t₁ t₂, ContDiffAt ℝ 3 L (jetProlongation 2 φ t))
    (hφ : ∀ t ∈ Icc t₁ t₂, ContDiffAt ℝ 4 φ t)
    (hη : ∀ t ∈ Icc t₁ t₂, ContDiffAt ℝ 2 η t)
    (hη_t₁ : η t₁ = 0) (hη_t₂ : η t₂ = 0)
    (hdη_t₁ : deriv η t₁ = 0) (hdη_t₂ : deriv η t₂ = 0) :
    HasDerivAt (fun ε : ℝ ↦ higherLagrangianAction L (fun t ↦ φ t + ε • η t) t₁ t₂)
      (∫ t in t₁..t₂, ∑ i : Fin d,
        (multiJetPartial L (jetProlongation 2 φ t) 0 i -
          deriv (fun s ↦ multiJetPartial L (jetProlongation 2 φ s) 1 i) t +
          iteratedDeriv 2 (fun s ↦ multiJetPartial L (jetProlongation 2 φ s) 2 i) t) *
          η t i) 0 := by
  have huIcc : uIcc t₁ t₂ = Icc t₁ t₂ := uIcc_of_le ht.le
  have hbdry : ∀ j < 2, iteratedDeriv j η t₁ = 0 ∧ iteratedDeriv j η t₂ = 0 := by
    intro j hj; interval_cases j
    · exact ⟨by simpa using hη_t₁, by simpa using hη_t₂⟩
    · exact ⟨by simpa [iteratedDeriv_one] using hdη_t₁,
        by simpa [iteratedDeriv_one] using hdη_t₂⟩
  have hvar := hasDerivAt_higherLagrangianAction
    (fun t hmem ↦ hL t (huIcc ▸ hmem)) (fun t hmem ↦ hφ t (huIcc ▸ hmem))
    (fun t hmem ↦ hη t (huIcc ▸ hmem)) hbdry
  refine hvar.congr_deriv (intervalIntegral.integral_congr fun t hmem ↦ ?_)
  have htIcc : t ∈ Icc t₁ t₂ := huIcc ▸ hmem
  rw [higherEulerLagrange_eval_pi]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [higherEulerLagrange_fin_two_apply_single (hL t htIcc) (hφ t htIcc) i]

/-- **Second-order multi-coordinate Euler--Lagrange equation** (du Bois--Reymond stationarity,
Appendix A): if $t_1 < t_2$ and $S[\phi]$ is stationary at $\phi$ with respect to compactly
supported smooth variations in $(t_1, t_2)$, then $\partial_{\phi^i} L -
\frac{\mathrm{d}}{\mathrm{d}t}\partial_{\dot{\phi}^i} L +
\frac{\mathrm{d}^2}{\mathrm{d}t^2}\partial_{\ddot{\phi}^i} L = 0$ on $(t_1, t_2)$. -/
theorem secondOrder_eulerLagrange_variational {d : ℕ} {L : (Fin 3 → (Fin d → ℝ)) → ℝ}
    {φ : ℝ → (Fin d → ℝ)} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hL : ∀ t ∈ Icc t₁ t₂, ContDiffAt ℝ 3 L (jetProlongation 2 φ t))
    (hφ : ∀ t ∈ Icc t₁ t₂, ContDiffAt ℝ 4 φ t)
    (hstat : ∀ η : ℝ → (Fin d → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo t₁ t₂ →
      HasDerivAt (fun ε : ℝ ↦ higherLagrangianAction L (fun t ↦ φ t + ε • η t) t₁ t₂) 0 0) :
    ∀ t ∈ Ioo t₁ t₂, ∀ i : Fin d,
      multiJetPartial L (jetProlongation 2 φ t) 0 i -
        deriv (fun s ↦ multiJetPartial L (jetProlongation 2 φ s) 1 i) t +
        iteratedDeriv 2 (fun s ↦ multiJetPartial L (jetProlongation 2 φ s) 2 i) t = 0 := by
  have hEL := higherEulerLagrange_eq_zero_of_isStationary ht hL hφ hstat
  intro t ht_oo i
  rw [← higherEulerLagrange_fin_two_apply_single (hL t (Ioo_subset_Icc_self ht_oo))
    (hφ t (Ioo_subset_Icc_self ht_oo)) i, hEL t ht_oo, zero_apply]

/-- **General $n$-th order multi-coordinate Euler--Lagrange equation** (Appendix A):
$\sum_{k=0}^n (-1)^k \frac{\mathrm{d}^k}{\mathrm{d}t^k}(\partial L / \partial \phi^{i(k)}) = 0$
on $(t_1, t_2)$ for stationary curves of $S[\phi]$. -/
theorem nthOrder_eulerLagrange_variational {n d : ℕ} {L : (Fin (n + 1) → (Fin d → ℝ)) → ℝ}
    {φ : ℝ → (Fin d → ℝ)} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hL : ∀ t ∈ Icc t₁ t₂, ContDiffAt ℝ (n + 1) L (jetProlongation n φ t))
    (hφ : ∀ t ∈ Icc t₁ t₂, ContDiffAt ℝ (2 * n) φ t)
    (hstat : ∀ η : ℝ → (Fin d → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo t₁ t₂ →
      HasDerivAt (fun ε : ℝ ↦ higherLagrangianAction L (fun t ↦ φ t + ε • η t) t₁ t₂) 0 0) :
    ∀ t ∈ Ioo t₁ t₂, ∀ i : Fin d,
      ∑ k : Fin (n + 1), (-1 : ℝ) ^ k.1 *
        iteratedDeriv k.1 (fun s ↦ multiJetPartial L (jetProlongation n φ s) k i) t = 0 := by
  have hEL := higherEulerLagrange_eq_zero_of_isStationary ht hL hφ hstat
  intro t ht_oo i
  rw [← higherEulerLagrange_apply_single (hL t (Ioo_subset_Icc_self ht_oo))
    (hφ t (Ioo_subset_Icc_self ht_oo)) i, hEL t ht_oo, zero_apply]

end AppendixA

/-! ### Section 3: The Ostrogradsky Theorem -/

section OstrogradskyTheorem

/-- **The Ostrogradsky Theorem (multi-DOF formulation)**: for an $(m' + 2)$-nd order Lagrangian
$L \colon (\mathrm{Fin}(m' + 3) \to \mathbb{R}^d) \to \mathbb{R}$ ($m' + 2 \ge 2$) of class
$C^{r+1}$ ($r \ge 1$) near $(Q_0, v_0)$ with $(Q_0)_1 \neq 0$ and non-degenerate highest-order
Hessian $\det(\partial^2 L / \partial v_i \partial v_j)(Q_0, v_0) \neq 0$, a local $C^r$
Ostrogradsky Hamiltonian exists on an open neighborhood $\Omega$ of the phase-space lift of
$(Q_0, v_0)$ and is unbounded from below on $\Omega$. -/
theorem ostrogradskyTheorem_multiDOF {m' d r : ℕ} (hr : 1 ≤ r)
    {L : (Fin (m' + 3) → (Fin d → ℝ)) → ℝ}
    {Q₀ : Fin (m' + 2) → (Fin d → ℝ)} {v₀ : Fin d → ℝ}
    (hL : ContDiffAt ℝ (r + 1) L (Fin.snoc Q₀ v₀))
    (hdet : (highestJetHessianMatrix L Q₀ v₀).det ≠ 0)
    (hQ₁ : Q₀ ⟨1, by omega⟩ ≠ 0) :
    ∃ (W : Set ((Fin (m' + 2) → (Fin d → ℝ)) × StrongDual ℝ (Fin d → ℝ)))
      (A : (Fin (m' + 2) → (Fin d → ℝ)) → StrongDual ℝ (Fin d → ℝ) → (Fin d → ℝ)),
      IsOpen W ∧
      (Q₀, jetSlotDeriv L (Fin.snoc Q₀ v₀) (Fin.last (m' + 2))) ∈ W ∧
      ContDiffOn ℝ r (Function.uncurry A) W ∧
      (∀ p ∈ W,
        jetSlotDeriv L (Fin.snoc p.1 (A p.1 p.2)) (Fin.last (m' + 2)) = p.2) ∧
      A Q₀ (jetSlotDeriv L (Fin.snoc Q₀ v₀) (Fin.last (m' + 2))) = v₀ ∧
      let Ω : Set ((Fin (m' + 2) → (Fin d → ℝ)) ×
          (Fin (m' + 2) → StrongDual ℝ (Fin d → ℝ))) :=
        {z | (z.1, z.2 (Fin.last (m' + 1))) ∈ W}
      IsOpen Ω ∧
      (∀ P₀ : Fin (m' + 2) → StrongDual ℝ (Fin d → ℝ),
        P₀ (Fin.last (m' + 1)) =
          jetSlotDeriv L (Fin.snoc Q₀ v₀) (Fin.last (m' + 2)) →
          (Q₀, P₀) ∈ Ω) ∧
      (∀ B : ℝ, ∃ z ∈ Ω, ostrogradskyHamiltonian L A z < B) ∧
      ¬ BddBelow (ostrogradskyHamiltonian L A '' Ω) :=
  exists_local_ostrogradskyHamiltonian_not_bddBelow_of_det_ne_zero hr hL hdet hQ₁

/-- **The Ostrogradsky Theorem (scalar formulation)**: for an $(m' + 2)$-nd order scalar
Lagrangian $L \colon (\mathrm{Fin}(m' + 3) \to \mathbb{R}) \to \mathbb{R}$ ($m' + 2 \ge 2$) of
class $C^{r+1}$ ($r \ge 1$) near $(Q_0, v_0)$ with $(Q_0)_1 \neq 0$ and
$\partial^2 L / \partial v^2(Q_0, v_0) \neq 0$, a local $C^r$ scalar Ostrogradsky Hamiltonian
exists on an open neighborhood $\Omega \subseteq \mathbb{R}^{m'+2} \times \mathbb{R}^{m'+2}$ and
is unbounded from below on $\Omega$. -/
theorem ostrogradskyTheorem_scalar {m' r : ℕ} (hr : 1 ≤ r)
    {L : (Fin (m' + 3) → ℝ) → ℝ} {Q₀ : Fin (m' + 2) → ℝ} {v₀ : ℝ}
    (hL : ContDiffAt ℝ (r + 1) L (Fin.snoc Q₀ v₀))
    (hderiv : deriv (fun v : ℝ ↦ scalarJetPartial L (Fin.snoc Q₀ v)
      (Fin.last (m' + 2))) v₀ ≠ 0)
    (hQ₁ : Q₀ ⟨1, by omega⟩ ≠ 0) :
    ∃ (W : Set ((Fin (m' + 2) → ℝ) × ℝ)) (A : (Fin (m' + 2) → ℝ) → ℝ → ℝ),
      IsOpen W ∧
      (Q₀, scalarJetPartial L (Fin.snoc Q₀ v₀) (Fin.last (m' + 2))) ∈ W ∧
      ContDiffOn ℝ r (Function.uncurry A) W ∧
      (∀ p ∈ W,
        scalarJetPartial L (Fin.snoc p.1 (A p.1 p.2)) (Fin.last (m' + 2)) = p.2) ∧
      A Q₀ (scalarJetPartial L (Fin.snoc Q₀ v₀) (Fin.last (m' + 2))) = v₀ ∧
      let Ω : Set ((Fin (m' + 2) → ℝ) × (Fin (m' + 2) → ℝ)) :=
        {z | (z.1, z.2 (Fin.last (m' + 1))) ∈ W}
      IsOpen Ω ∧
      (∀ P₀ : Fin (m' + 2) → ℝ,
        P₀ (Fin.last (m' + 1)) =
          scalarJetPartial L (Fin.snoc Q₀ v₀) (Fin.last (m' + 2)) →
          (Q₀, P₀) ∈ Ω) ∧
      (∀ B : ℝ, ∃ z ∈ Ω, scalarOstrogradskyHamiltonian L A z < B) ∧
      ¬ BddBelow (scalarOstrogradskyHamiltonian L A '' Ω) :=
  exists_local_scalarOstrogradskyHamiltonian_not_bddBelow hr hL hderiv hQ₁

end OstrogradskyTheorem

/-! ### Section 3.1: Degeneracy and Example (E1) -/

section Degeneracy

/-- Matrix form of the first-order Euler--Lagrange equations (Section 3.1):
$\partial_{q^i} L - \frac{\mathrm{d}}{\mathrm{d}t}\partial_{\dot{q}^i} L = 0$
holds for all $i$ if and only if $K(q, \dot{q})\,\ddot{q} = M(q, \dot{q})$. -/
theorem firstOrder_el_iff_kineticMatrix {m : ℕ} {L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {q : ℝ → Fin m → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 2 L (q t, deriv q t)) (hq : ContDiffAt ℝ 2 q t) :
    (∀ i : Fin m, coordPosPartial i L (q t, deriv q t) -
      deriv (fun s ↦ coordVelPartial i L (q s, deriv q s)) t = 0) ↔
    (kineticMatrix L (q t, deriv q t)).mulVec (deriv (deriv q) t) =
      lagrangianResidual L (q t, deriv q t) := by
  have heq : (∀ i : Fin m, coordPosPartial i L (q t, deriv q t) -
      deriv (fun s ↦ coordVelPartial i L (q s, deriv q s)) t = 0) ↔
      (∀ i : Fin m, deriv (fun s ↦ coordVelPartial i L (q s, deriv q s)) t =
        coordPosPartial i L (q t, deriv q t)) :=
    forall_congr' fun _ ↦ sub_eq_zero.trans eq_comm
  exact heq.trans (eulerLagrange_iff_kineticMatrix_mulVec hL hq)

/-- Newtonian acceleration form $\ddot{q} = K(q, \dot{q})^{-1} M(q, \dot{q})$ when the kinetic
matrix is invertible ($\det K \neq 0$, Section 3.1). -/
theorem firstOrder_accel_eq_inv_mulVec {m : ℕ} {L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {q : ℝ → Fin m → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 2 L (q t, deriv q t)) (hq : ContDiffAt ℝ 2 q t)
    (hdet : (kineticMatrix L (q t, deriv q t)).det ≠ 0) :
    (∀ i : Fin m, coordPosPartial i L (q t, deriv q t) -
      deriv (fun s ↦ coordVelPartial i L (q s, deriv q s)) t = 0) ↔
    deriv (deriv q) t =
      (kineticMatrix L (q t, deriv q t))⁻¹.mulVec (lagrangianResidual L (q t, deriv q t)) := by
  rw [firstOrder_el_iff_kineticMatrix hL hq]
  set K := kineticMatrix L (q t, deriv q t)
  set M := lagrangianResidual L (q t, deriv q t)
  have hu : IsUnit K.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨fun hKM ↦ ?_, fun hq'' ↦ ?_⟩
  · rw [← Matrix.one_mulVec (deriv (deriv q) t), ← Matrix.nonsing_inv_mul K hu,
      ← Matrix.mulVec_mulVec, hKM]
  · rw [hq'', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hu, Matrix.one_mulVec]

/-- Degeneracy condition $\det K(q, \dot{q}) = 0$ if and only if $K(q, \dot{q})$ has a nonzero
null eigenvector $Y$ (Section 3.1). -/
theorem degeneracy_det_eq_zero_iff {m : ℕ} (L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    (kineticMatrix L z).det = 0 ↔
      ∃ Y : Fin m → ℝ, Y ≠ 0 ∧ (kineticMatrix L z).mulVec Y = 0 :=
  det_kineticMatrix_eq_zero_iff L z

/-- The Lagrangian constraint $\Phi_Y(\dot{q}, q) := Y \cdot M(\dot{q}, q)$ associated to a
vector $Y \in \mathbb{R}^m$ (Section 3.1). -/
noncomputable def lagrangianConstraint {m : ℕ} (L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (Y : Fin m → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) : ℝ :=
  dotProduct Y (lagrangianResidual L z)

/-- Evaluation formula for `lagrangianConstraint`. -/
@[simp, grind =]
theorem lagrangianConstraint_apply {m : ℕ} (L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (Y : Fin m → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    lagrangianConstraint L Y z = dotProduct Y (lagrangianResidual L z) :=
  (rfl)

/-- Along any $C^2$ Euler--Lagrange trajectory of a $C^2$ Lagrangian `L`, any null vector `Y` of
the kinetic matrix satisfies the algebraic Lagrangian constraint
$\Phi_Y(\dot{q}, q) = Y \cdot M(\dot{q}, q) = 0$ (Section 3.1). -/
theorem lagrangianConstraint_of_el {m : ℕ} {L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {q : ℝ → Fin m → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 2 L (q t, deriv q t)) (hq : ContDiffAt ℝ 2 q t)
    (hEL : ∀ i : Fin m, coordPosPartial i L (q t, deriv q t) -
      deriv (fun s ↦ coordVelPartial i L (q s, deriv q s)) t = 0)
    {Y : Fin m → ℝ} (hY : (kineticMatrix L (q t, deriv q t)).mulVec Y = 0) :
    lagrangianConstraint L Y (q t, deriv q t) = 0 := by
  rw [lagrangianConstraint_apply]
  exact dotProduct_lagrangianResidual_eq_zero_of_nullVec hL hq
    (fun i ↦ (sub_eq_zero.mp (hEL i)).symm) hY

/-! #### Example (E1): Two-Coordinate Degenerate Lagrangian -/

/-- The two-coordinate degenerate Lagrangian
$L(q, \dot{q}) = \frac{1}{2}(\dot{q}^1 - \dot{q}^2)^2 - V(q^1, q^2)$ of Example `(E1)`
(Section 3.1). -/
noncomputable def exampleE1Lagrangian (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (z.2 0 - z.2 1) ^ 2 - V z.1

/-- Evaluation formula for `exampleE1Lagrangian`. -/
@[simp, grind =]
theorem exampleE1Lagrangian_apply (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    exampleE1Lagrangian V z = (1 / 2 : ℝ) * (z.2 0 - z.2 1) ^ 2 - V z.1 :=
  (rfl)

private lemma deriv_half_sq_sub (a c x : ℝ) :
    deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * (s - a) ^ 2 - c) x = x - a := by
  have heq : (fun s : ℝ ↦ (1 / 2 : ℝ) * (s - a) ^ 2 - c) =
      fun s : ℝ ↦ (1 / 2 : ℝ) * ((s - a) * (s - a)) - c := funext fun s ↦ by ring
  have hlin : HasDerivAt (fun s : ℝ ↦ s - a) (1 - 0) x :=
    (hasDerivAt_id x).sub (hasDerivAt_const x a)
  have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ((s - a) * (s - a)) - c)
      ((1 / 2 : ℝ) * ((1 - 0) * (x - a) + (x - a) * (1 - 0)) - 0) x :=
    ((hlin.mul hlin).const_mul (1 / 2 : ℝ)).sub (hasDerivAt_const x c)
  rw [heq, hd.deriv]; ring

/-- First velocity partial derivative $\partial L / \partial \dot{q}^1 = \dot{q}^1 - \dot{q}^2$
of `exampleE1Lagrangian V`. -/
theorem coordVelPartial_exampleE1Lagrangian_zero (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    coordVelPartial 0 (exampleE1Lagrangian V) z = z.2 0 - z.2 1 := by
  rw [coordVelPartial_apply]
  have hfun : (fun s : ℝ ↦ exampleE1Lagrangian V (z.1, Function.update z.2 0 s)) =
      fun s : ℝ ↦ (1 / 2 : ℝ) * (s - z.2 1) ^ 2 - V z.1 := by
    ext s; simp [exampleE1Lagrangian_apply]
  rw [hfun, deriv_half_sq_sub]

/-- Second velocity partial derivative $\partial L / \partial \dot{q}^2 = \dot{q}^2 - \dot{q}^1$
of `exampleE1Lagrangian V`. -/
theorem coordVelPartial_exampleE1Lagrangian_one (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    coordVelPartial 1 (exampleE1Lagrangian V) z = z.2 1 - z.2 0 := by
  rw [coordVelPartial_apply]
  have hfun : (fun s : ℝ ↦ exampleE1Lagrangian V (z.1, Function.update z.2 1 s)) =
      fun s : ℝ ↦ (1 / 2 : ℝ) * (s - z.2 0) ^ 2 - V z.1 := by
    ext s; simp only [exampleE1Lagrangian_apply, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; ring
  rw [hfun, deriv_half_sq_sub]

/-- Entrywise kinetic matrix $K_{ij} = (-1)^{i+j}$ of `exampleE1Lagrangian V`. -/
theorem kineticMatrix_exampleE1_entry (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (i j : Fin 2) :
    kineticMatrix (exampleE1Lagrangian V) z i j = if i = j then 1 else -1 := by
  rw [kineticMatrix_apply]
  rcases fin2_cases i with rfl | rfl
  · rw [show coordVelPartial 0 (exampleE1Lagrangian V) = fun w ↦ w.2 0 - w.2 1 from
        funext (coordVelPartial_exampleE1Lagrangian_zero V),
      coordVelPartial_sub j (differentiableAt_coordVel 0 z) (differentiableAt_coordVel 1 z),
      coordVelPartial_coordVel, coordVelPartial_coordVel]
    rcases fin2_cases j with rfl | rfl <;> norm_num
  · rw [show coordVelPartial 1 (exampleE1Lagrangian V) = fun w ↦ w.2 1 - w.2 0 from
        funext (coordVelPartial_exampleE1Lagrangian_one V),
      coordVelPartial_sub j (differentiableAt_coordVel 1 z) (differentiableAt_coordVel 0 z),
      coordVelPartial_coordVel, coordVelPartial_coordVel]
    rcases fin2_cases j with rfl | rfl <;> norm_num

/-- Explicit kinetic matrix $K = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ of
Example `(E1)`. -/
theorem kineticMatrix_exampleE1 (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    kineticMatrix (exampleE1Lagrangian V) z =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1 := by
  ext i j; exact kineticMatrix_exampleE1_entry V z i j

/-- The kinetic matrix of `exampleE1Lagrangian V` is singular: $\det K = 0$. -/
theorem det_kineticMatrix_exampleE1 (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (kineticMatrix (exampleE1Lagrangian V) z).det = 0 := by
  rw [Matrix.det_fin_two, kineticMatrix_exampleE1_entry, kineticMatrix_exampleE1_entry,
    kineticMatrix_exampleE1_entry, kineticMatrix_exampleE1_entry]
  norm_num

/-- The vector $Y = (1, 1)^{\mathrm{T}}$ is a null eigenvector of the kinetic matrix of
Example `(E1)`. -/
theorem nullVec_exampleE1 (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (kineticMatrix (exampleE1Lagrangian V) z).mulVec ![1, 1] = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
  rw [kineticMatrix_exampleE1_entry, kineticMatrix_exampleE1_entry]
  rcases fin2_cases i with rfl | rfl <;> norm_num

/-- The Lagrangian residual vector $M_i(q, v) = -\partial_{q^i} V(q)$ of `exampleE1Lagrangian V`
(correcting the omitted minus sign in `(E1.2b)`). -/
theorem lagrangianResidual_exampleE1 (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (i : Fin 2) :
    lagrangianResidual (exampleE1Lagrangian V) z i =
      -deriv (fun s ↦ V (Function.update z.1 i s)) (z.1 i) := by
  rw [lagrangianResidual_apply, coordPosPartial_apply]
  have hpos : deriv (fun s : ℝ ↦ exampleE1Lagrangian V (Function.update z.1 i s, z.2)) (z.1 i) =
      -deriv (fun s ↦ V (Function.update z.1 i s)) (z.1 i) := by
    rw [show (fun s : ℝ ↦ exampleE1Lagrangian V (Function.update z.1 i s, z.2)) =
      fun s : ℝ ↦ (1 / 2 : ℝ) * (z.2 0 - z.2 1) ^ 2 - V (Function.update z.1 i s) from rfl,
      deriv_const_sub]
  have hzero : ∀ j : Fin 2,
      coordPosPartial j (coordVelPartial i (exampleE1Lagrangian V)) z = 0 := fun j ↦ by
    rcases fin2_cases i with rfl | rfl
    · rw [show coordVelPartial 0 (exampleE1Lagrangian V) = fun w ↦ w.2 0 - w.2 1 from
          funext (coordVelPartial_exampleE1Lagrangian_zero V),
        coordPosPartial_sub j (differentiableAt_coordVel 0 z) (differentiableAt_coordVel 1 z),
        coordPosPartial_coordVel, coordPosPartial_coordVel, sub_self]
    · rw [show coordVelPartial 1 (exampleE1Lagrangian V) = fun w ↦ w.2 1 - w.2 0 from
          funext (coordVelPartial_exampleE1Lagrangian_one V),
        coordPosPartial_sub j (differentiableAt_coordVel 1 z) (differentiableAt_coordVel 0 z),
        coordPosPartial_coordVel, coordPosPartial_coordVel, sub_self]
  rw [hpos]
  simp only [hzero, zero_mul, Finset.sum_const_zero, sub_zero]

/-- Contraction of $Y = (1, 1)^{\mathrm{T}}$ with the Lagrangian residual of Example `(E1)` gives
$-(\partial_{q^1} V + \partial_{q^2} V)$. -/
theorem constraint_exampleE1 (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    dotProduct ![1, 1] (lagrangianResidual (exampleE1Lagrangian V) z) =
      -(deriv (fun s ↦ V (Function.update z.1 0 s)) (z.1 0) +
        deriv (fun s ↦ V (Function.update z.1 1 s)) (z.1 1)) := by
  simp only [dotProduct, Fin.sum_univ_two, lagrangianResidual_exampleE1,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  ring

/-- Along any $C^2$ Euler--Lagrange trajectory of `exampleE1Lagrangian V`, the potential satisfies
$\partial_{q^1} V(q) + \partial_{q^2} V(q) = 0$ (`(E1.3)`). -/
theorem exampleE1_el_implies_potential_sum_zero {V : (Fin 2 → ℝ) → ℝ}
    {q : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hV : ContDiffAt ℝ 2 V (q t)) (hq : ContDiffAt ℝ 2 q t)
    (hEL : ∀ i : Fin 2, coordPosPartial i (exampleE1Lagrangian V) (q t, deriv q t) -
      deriv (fun s ↦ coordVelPartial i (exampleE1Lagrangian V) (q s, deriv q s)) t = 0) :
    deriv (fun s ↦ V (Function.update (q t) 0 s)) (q t 0) +
      deriv (fun s ↦ V (Function.update (q t) 1 s)) (q t 1) = 0 := by
  have hkin : ContDiff ℝ 2 (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      (1 / 2 : ℝ) * (w.2 0 - w.2 1) ^ 2) :=
    contDiff_const.mul (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd).sub
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_snd) |>.pow 2)
  have hL : ContDiffAt ℝ 2 (exampleE1Lagrangian V) (q t, deriv q t) :=
    hkin.contDiffAt.sub (hV.comp (q t, deriv q t) contDiff_fst.contDiffAt)
  have hcon := lagrangianConstraint_of_el hL hq hEL (nullVec_exampleE1 V (q t, deriv q t))
  rw [lagrangianConstraint_apply, constraint_exampleE1] at hcon
  linarith

/-- Forward coordinate change $(\phi, \psi) = (q^1 - q^2, q^1 + q^2)$ of Example `(E1)`
(Eq. `(E1.4)`). -/
def exampleE1ToRot (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![q 0 - q 1, q 0 + q 1]

/-- Inverse coordinate change $(q^1, q^2) = ((\phi + \psi)/2, (\psi - \phi)/2)$ of
Example `(E1)`. -/
noncomputable def exampleE1FromRot (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(w 0 + w 1) / 2, (w 1 - w 0) / 2]

/-- Left inverse property `exampleE1FromRot (exampleE1ToRot q) = q`. -/
@[simp]
theorem exampleE1FromRot_toRot (q : Fin 2 → ℝ) :
    exampleE1FromRot (exampleE1ToRot q) = q := by
  ext i; rcases fin2_cases i with rfl | rfl <;>
    simp [exampleE1FromRot, exampleE1ToRot]

/-- Right inverse property `exampleE1ToRot (exampleE1FromRot w) = w`. -/
@[simp]
theorem exampleE1ToRot_fromRot (w : Fin 2 → ℝ) :
    exampleE1ToRot (exampleE1FromRot w) = w := by
  ext i; rcases fin2_cases i with rfl | rfl
  · simp [exampleE1FromRot, exampleE1ToRot]; ring
  · simp [exampleE1FromRot, exampleE1ToRot]; ring

/-- Rotated Lagrangian
$L(\dot{\phi}, \phi, \dot{\psi}, \psi) = \frac{1}{2}\dot{\phi}^2 - V((\phi+\psi)/2, (\psi-\phi)/2)$
of Example `(E1)` (Eq. `(E1.4)`). -/
noncomputable def exampleE1RotLagrangian (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (z.2 0) ^ 2 - V (exampleE1FromRot z.1)

/-- Evaluation formula for `exampleE1RotLagrangian`. -/
@[simp, grind =]
theorem exampleE1RotLagrangian_apply (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    exampleE1RotLagrangian V z = (1 / 2 : ℝ) * (z.2 0) ^ 2 - V (exampleE1FromRot z.1) :=
  (rfl)

/-- Pulling back `exampleE1Lagrangian V` along `exampleE1FromRot` yields
`exampleE1RotLagrangian V`. -/
theorem exampleE1Lagrangian_fromRot (V : (Fin 2 → ℝ) → ℝ) (w vw : Fin 2 → ℝ) :
    exampleE1Lagrangian V (exampleE1FromRot w, exampleE1FromRot vw) =
      exampleE1RotLagrangian V (w, vw) := by
  simp only [exampleE1Lagrangian_apply, exampleE1RotLagrangian_apply, exampleE1FromRot,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The $\psi$-component Euler--Lagrange equation for `exampleE1RotLagrangian V` holds if and only
if $\partial_\psi V(\phi, \psi) = 0$ (Section 3.1). -/
theorem exampleE1RotLagrangian_psi_el_iff (V : (Fin 2 → ℝ) → ℝ)
    (w : ℝ → Fin 2 → ℝ) (t : ℝ) :
    (coordPosPartial 1 (exampleE1RotLagrangian V) (w t, deriv w t) -
      deriv (fun s ↦ coordVelPartial 1 (exampleE1RotLagrangian V) (w s, deriv w s)) t = 0) ↔
    deriv (fun s ↦ V (exampleE1FromRot (Function.update (w t) 1 s))) (w t 1) = 0 := by
  have hvel : ∀ z : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      coordVelPartial 1 (exampleE1RotLagrangian V) z = 0 := fun z ↦ by
    rw [coordVelPartial_apply]
    have hfun : (fun s : ℝ ↦ exampleE1RotLagrangian V (z.1, Function.update z.2 1 s)) =
        fun _ : ℝ ↦ (1 / 2 : ℝ) * (z.2 0) ^ 2 - V (exampleE1FromRot z.1) :=
      funext fun s ↦ by simp [exampleE1RotLagrangian_apply]
    rw [hfun, deriv_const]
  have hpos : coordPosPartial 1 (exampleE1RotLagrangian V) (w t, deriv w t) =
      -deriv (fun s ↦ V (exampleE1FromRot (Function.update (w t) 1 s))) (w t 1) := by
    rw [coordPosPartial_apply]
    rw [show (fun s : ℝ ↦ exampleE1RotLagrangian V (Function.update (w t) 1 s, deriv w t)) =
      fun s : ℝ ↦ (1 / 2 : ℝ) * (deriv w t 0) ^ 2 -
        V (exampleE1FromRot (Function.update (w t) 1 s)) from rfl, deriv_const_sub]
  simp_rw [hvel, deriv_const, sub_zero, hpos, neg_eq_zero]

end Degeneracy

/-! ### Section 3.2: Primary Constraints, Figure 1, Total Hamiltonian, and Examples (E2)--(E3) -/

section PrimaryConstraints

/-- Velocity Jacobian of canonical momenta coincides with the kinetic Hessian matrix:
$K_{ij}(q, \dot{q}) = \partial p_i / \partial \dot{q}^j$ (Section 3.2). -/
theorem coordVelPartial_canonicalMomenta_eq_kineticMatrix {m : ℕ}
    (L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) (i j : Fin m) :
    coordVelPartial j (fun w ↦ canonicalMomenta L w i) z = kineticMatrix L z i j :=
  rfl

/-- The velocity-to-momentum Legendre map $(q, \dot{q}) \mapsto (q, p(q, \dot{q}))$. -/
noncomputable def legendreMap {m : ℕ} (L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : (Fin m → ℝ) × (Fin m → ℝ) :=
  (z.1, canonicalMomenta L z)

/-- Evaluation formula for `legendreMap`. -/
@[simp, grind =]
theorem legendreMap_apply {m : ℕ} (L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : legendreMap L z = (z.1, canonicalMomenta L z) := (rfl)

private lemma contDiffAt_canonicalMomenta {m r : ℕ} {L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z₀ : (Fin m → ℝ) × (Fin m → ℝ)} (hL : ContDiffAt ℝ (r + 1) L z₀) :
    ContDiffAt ℝ r (canonicalMomenta L) z₀ := by
  rw [contDiffAt_pi]; intro i
  refine ContDiffAt.congr_of_eventuallyEq
    ((ContinuousLinearMap.apply ℝ ℝ (0, Pi.single i 1)).contDiff.contDiffAt.comp z₀
      (hL.fderiv_right (m := r) le_rfl)) ?_
  filter_upwards [hL.eventually (by simp)] with z hz
  exact coordVelPartial_eq_fderiv (hz.differentiableAt (by exact_mod_cast Nat.succ_ne_zero r)) i

private lemma hasFDerivAt_legendreMap {m r : ℕ} (hr : 1 ≤ r)
    {L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z₀ : (Fin m → ℝ) × (Fin m → ℝ)}
    (hL : ContDiffAt ℝ (r + 1) L z₀) :
    HasFDerivAt (legendreMap L)
      ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin m → ℝ)).prod
        (ContinuousLinearMap.pi fun i ↦
          (∑ j : Fin m, coordPosPartial j (coordVelPartial i L) z₀ •
            (ContinuousLinearMap.proj j).comp
              (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin m → ℝ))) +
          (∑ j : Fin m, kineticMatrix L z₀ i j •
            (ContinuousLinearMap.proj j).comp
              (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → ℝ))))) z₀ := by
  have hL2 : ContDiffAt ℝ 2 L z₀ := hL.of_le (by exact_mod_cast (by omega : 2 ≤ r + 1))
  have hp_diff : DifferentiableAt ℝ (canonicalMomenta L) z₀ :=
    differentiableAt_pi.mpr fun i ↦ differentiableAt_coordVelPartial hL2 i
  refine (hasFDerivAt_fst (𝕜 := ℝ)).prodMk (hp_diff.hasFDerivAt.congr_fderiv ?_)
  refine ContinuousLinearMap.ext fun δz ↦ funext fun i ↦ ?_
  have hcoord : HasFDerivAt (coordVelPartial i L)
      ((ContinuousLinearMap.proj i).comp (fderiv ℝ (canonicalMomenta L) z₀)) z₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.comp z₀
      hp_diff.hasFDerivAt
  have hfd_i : fderiv ℝ (canonicalMomenta L) z₀ δz i =
      fderiv ℝ (coordVelPartial i L) z₀ δz :=
    (DFunLike.congr_fun hcoord.fderiv δz).symm
  rw [hfd_i, fderiv_apply_eq_sum_coordPartials (differentiableAt_coordVelPartial hL2 i) δz]
  simp only [ContinuousLinearMap.pi_apply, add_apply, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, smul_eq_mul, kineticMatrix_apply]

/-- **Local velocity-to-momentum diffeomorphism theorem** (Section 3.2): for a $C^{r+1}$
Lagrangian ($r \ge 1$) near $z_0 = (q_0, \dot{q}_0)$, the kinetic matrix $K(z_0)$ is invertible
($\det K(z_0) \neq 0$) if and only if $(q, \dot{q}) \mapsto (q, p(q, \dot{q}))$ admits a local
$C^r$ inverse around $z_0$. -/
theorem legendreMap_local_diffeo_iff_det_ne_zero {m r : ℕ} (hr : 1 ≤ r)
    {L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z₀ : (Fin m → ℝ) × (Fin m → ℝ)}
    (hL : ContDiffAt ℝ (r + 1) L z₀) :
    (kineticMatrix L z₀).det ≠ 0 ↔
      ∃ e : OpenPartialHomeomorph ((Fin m → ℝ) × (Fin m → ℝ)) ((Fin m → ℝ) × (Fin m → ℝ)),
        z₀ ∈ e.source ∧
        (∀ z ∈ e.source, e z = legendreMap L z) ∧
        ContDiffAt ℝ r e.symm (legendreMap L z₀) := by
  have hr_ne : (r : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hΦ_cd : ContDiffAt ℝ r (legendreMap L) z₀ :=
    contDiffAt_fst.prodMk (contDiffAt_canonicalMomenta hL)
  have hΦ_fd := hasFDerivAt_legendreMap hr hL
  constructor
  · intro hdet
    let D₁ : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun i ↦
      ∑ j : Fin m, coordPosPartial j (coordVelPartial i L) z₀ • ContinuousLinearMap.proj j
    let M : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) := matrixMulVecEquiv (kineticMatrix L z₀) hdet
    let DΦ := blockTriangularEquiv_fin D₁ M
    have hΦ_eqv : HasFDerivAt (legendreMap L) (DΦ : _ →L[ℝ] _) z₀ := by
      refine hΦ_fd.congr_fderiv (ContinuousLinearMap.ext fun δz ↦ Prod.ext rfl ?_)
      ext i; simp [DΦ, blockTriangularEquiv_fin, D₁, M, matrixMulVecEquiv]
    let e := hΦ_cd.toOpenPartialHomeomorph (legendreMap L) hΦ_eqv hr_ne
    exact ⟨e, hΦ_cd.mem_toOpenPartialHomeomorph_source hΦ_eqv hr_ne, fun _ _ ↦ rfl,
      hΦ_cd.to_localInverse hΦ_eqv hr_ne⟩
  · rintro ⟨e, hz₀_src, he_eq, he_symm_cd⟩
    rw [ne_eq, degeneracy_det_eq_zero_iff]
    rintro ⟨Y, hY_ne, hKY⟩
    have hid_ev : id =ᶠ[𝓝 z₀] (e.symm ∘ legendreMap L) := by
      filter_upwards [e.open_source.mem_nhds hz₀_src] with z hz
      simp only [id_eq, Function.comp_apply, ← he_eq z hz, e.left_inv hz]
    have hcomp_fd := ((he_symm_cd.differentiableAt hr_ne).hasFDerivAt.comp z₀
      hΦ_fd).congr_of_eventuallyEq hid_ev
    have hcomp_id := hcomp_fd.unique (hasFDerivAt_id z₀)
    have h0Y : fderiv ℝ (legendreMap L) z₀ (0, Y) = 0 := by
      rw [hΦ_fd.fderiv]
      ext i <;> [change (0 : Fin m → ℝ) i = 0; change _ = (0 : Fin m → ℝ) i]
      · rfl
      · have hi := congrFun hKY i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
        simpa [ContinuousLinearMap.pi_apply] using hi
    have hY0 : ((0 : Fin m → ℝ), Y) = 0 := by
      have happ := DFunLike.congr_fun hcomp_id ((0 : Fin m → ℝ), Y)
      rw [ContinuousLinearMap.comp_apply, ← hΦ_fd.fderiv, h0Y, map_zero] at happ
      exact happ.symm
    exact hY_ne (congrArg Prod.snd hY0)

/-! #### Example (E2) and Figure 1 Geometry -/

/-- Canonical momenta of Example `(E1)`/`(E2)`: $p_1 = \dot{q}^1 - \dot{q}^2$ and
$p_2 = \dot{q}^2 - \dot{q}^1$ (Eq. `(E2.1)`). -/
theorem exampleE2Momenta_eq (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    canonicalMomenta (exampleE1Lagrangian V) z 0 = z.2 0 - z.2 1 ∧
      canonicalMomenta (exampleE1Lagrangian V) z 1 = z.2 1 - z.2 0 :=
  ⟨coordVelPartial_exampleE1Lagrangian_zero V z, coordVelPartial_exampleE1Lagrangian_one V z⟩

/-- The primary constraint $\psi(q, p) = p_1 + p_2$ of Example `(E2)` (Section 3.2). -/
def exampleE2PrimaryConstraint (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  z.2 0 + z.2 1

/-- Evaluation formula for `exampleE2PrimaryConstraint`. -/
@[simp, grind =]
theorem exampleE2PrimaryConstraint_apply (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    exampleE2PrimaryConstraint z = z.2 0 + z.2 1 :=
  (rfl)

private lemma coordVelPartial_exampleE2PrimaryConstraint
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (i : Fin 2) :
    coordVelPartial i exampleE2PrimaryConstraint z = 1 := by
  rw [show exampleE2PrimaryConstraint = fun w ↦ w.2 0 + w.2 1 from rfl,
    coordVelPartial_add i (differentiableAt_coordVel 0 z) (differentiableAt_coordVel 1 z),
    coordVelPartial_coordVel, coordVelPartial_coordVel]
  rcases fin2_cases i with rfl | rfl <;> norm_num

/-- **Figure 1 (`\label{fig:primconst}`), image on constraint line**: every $(q, \dot{q})$ maps
under the Legendre map $(q, \dot{q}) \mapsto (q, p(q, \dot{q}))$ into the primary constraint
surface $\psi = p_1 + p_2 = 0$. -/
theorem figure1_image_subset_constraint (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    legendreMap (exampleE1Lagrangian V) z ∈
      constraintSurface (fun _ : Fin 1 ↦ exampleE2PrimaryConstraint) := by
  rw [mem_constraintSurface]; intro s; fin_cases s
  simp only [legendreMap_apply, exampleE2PrimaryConstraint_apply]
  obtain ⟨h0, h1⟩ := exampleE2Momenta_eq V z
  rw [h0, h1]; ring

/-- **Figure 1 (`\label{fig:primconst}`), fiber collapse**: all velocity vectors on the red line
$\dot{q}^2 - \dot{q}^1 = c$ map to the single momentum point $p = (-c, c)$ on the constraint
surface $p_1 + p_2 = 0$. -/
theorem figure1_fiber_collapse (V : (Fin 2 → ℝ) → ℝ) (q v : Fin 2 → ℝ) (c : ℝ) :
    (v 1 - v 0 = c ↔ canonicalMomenta (exampleE1Lagrangian V) (q, v) = ![-c, c]) ∧
      exampleE2PrimaryConstraint (q, ![-c, c]) = 0 := by
  obtain ⟨h0, h1⟩ := exampleE2Momenta_eq V (q, v)
  refine ⟨⟨fun hc ↦ ?_, fun hp ↦ ?_⟩, ?_⟩
  · ext i; rcases fin2_cases i with rfl | rfl
    · rw [h0]; simp; linarith
    · rw [h1]; simp; linarith
  · have hp0 := congrFun hp 0
    rw [h0] at hp0
    simp at hp0
    linarith
  · simp [exampleE2PrimaryConstraint_apply]

/-- **Figure 1 (`\label{fig:primconst}`), orthogonality of normal and tangent vectors**:
the momentum gradient $\nabla_p \psi = (1, 1)$ is orthogonal to every tangent vector
$(\delta p_1, \delta p_2)$ with $\delta p_1 + \delta p_2 = 0$. -/
theorem figure1_normal_orthogonal_tangent (z : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (δp : Fin 2 → ℝ) (htan : δp 0 + δp 1 = 0) :
    dotProduct (fun i ↦ coordVelPartial i exampleE2PrimaryConstraint z) δp = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, coordVelPartial_exampleE2PrimaryConstraint, one_mul]
  exact htan

/-! #### Variational Derivation of Dirac Total Hamiltonian -/

/-- **Variational orthogonality along the constraint surface** (Section 3.2): when
$p_i = \partial L / \partial \dot{q}^i$ and
$\delta H = \dot{q}^i \delta p_i - (\partial L / \partial q^i)\delta q^i$, the variational covector
$(\partial_q H + \partial_q L, \partial_p H - \dot{q})$ annihilates $(\delta q, \delta p)$. -/
theorem legendre_variation_orth_tangent {m : ℕ}
    {L H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {q v p δq δv δp : Fin m → ℝ}
    (hL : DifferentiableAt ℝ L (q, v)) (hH : DifferentiableAt ℝ H (q, p))
    (hp : p = canonicalMomenta L (q, v))
    (hleg : fderiv ℝ H (q, p) (δq, δp) =
      dotProduct v δp + dotProduct p δv - fderiv ℝ L (q, v) (δq, δv)) :
    ∑ i : Fin m, (coordPosPartial i H (q, p) + coordPosPartial i L (q, v)) * δq i +
      ∑ i : Fin m, (coordVelPartial i H (q, p) - v i) * δp i = 0 := by
  have h1 := hleg
  rw [fderiv_apply_eq_sum_coordPartials hH, fderiv_apply_eq_sum_coordPartials hL] at h1
  have hp_cancel : dotProduct p δv = ∑ i : Fin m, coordVelPartial i L (q, v) * δv i := by
    simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [congrFun hp i, canonicalMomenta_apply]
  rw [hp_cancel] at h1
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, dotProduct] at h1 ⊢
  linarith

/-- The variational normal vector
$\delta = (\partial_q H + \partial_q L,\; \partial_p H - \dot{q})$ normal to the primary
constraint surface (Section 3.2). -/
noncomputable def diracNormalDelta {m : ℕ} (H L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) (v : Fin m → ℝ) : (Fin m → ℝ) × (Fin m → ℝ) :=
  (fun i ↦ coordPosPartial i H z + coordPosPartial i L (z.1, v),
    fun j ↦ coordVelPartial j H z - v j)

/-- Evaluation formula for `diracNormalDelta`. -/
@[simp, grind =]
theorem diracNormalDelta_apply {m : ℕ} (H L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) (v : Fin m → ℝ) :
    diracNormalDelta H L z v =
      (fun i ↦ coordPosPartial i H z + coordPosPartial i L (z.1, v),
        fun j ↦ coordVelPartial j H z - v j) :=
  (rfl)

/-- **Normal-space decomposition of $\delta$** (Section 3.2): if `diracNormalDelta H L z v` is
orthogonal to all tangent vectors $(\delta q, \delta p)$ of `constraintSurface ψ` at `z`, then
there exist multipliers $\mu^s$ with $\delta = -\sum_s \mu^s (\nabla_q \psi_s, \nabla_p \psi_s)$. -/
theorem exists_multipliers_diracNormalDelta_eq {m k : ℕ}
    {H L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} {v : Fin m → ℝ}
    (hvar : ∀ δ : (Fin m → ℝ) × (Fin m → ℝ),
      (∀ s : Fin k, ∑ i : Fin m,
        (coordPosPartial i (ψ s) z * δ.1 i + coordVelPartial i (ψ s) z * δ.2 i) = 0) →
      ∑ i : Fin m, ((diracNormalDelta H L z v).1 i * δ.1 i +
        (diracNormalDelta H L z v).2 i * δ.2 i) = 0) :
    ∃ μ : Fin k → ℝ,
      (∀ i : Fin m, coordPosPartial i H z + coordPosPartial i L (z.1, v) =
        -∑ s : Fin k, μ s * coordPosPartial i (ψ s) z) ∧
      (∀ i : Fin m, coordVelPartial i H z - v i =
        -∑ s : Fin k, μ s * coordVelPartial i (ψ s) z) := by
  let g : Fin k → Fin (m + m) → ℝ := fun s ↦
    Fin.append (fun i ↦ coordPosPartial i (ψ s) z) (fun i ↦ coordVelPartial i (ψ s) z)
  let w : Fin (m + m) → ℝ :=
    Fin.append (diracNormalDelta H L z v).1 (diracNormalDelta H L z v).2
  have hw : ∀ u ∈ ⋂ s : Fin k, {u : Fin (m + m) → ℝ | dotProduct (g s) u = 0},
      dotProduct w u = 0 := by
    intro u hu; rw [Set.mem_iInter] at hu
    have hvar' := hvar (fun i ↦ u (Fin.castAdd m i), fun i ↦ u (Fin.natAdd m i)) fun s ↦ by
      have hs := hu s; rw [Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_add] at hs
      simpa only [g, Fin.append_left, Fin.append_right, ← Finset.sum_add_distrib] using hs
    rw [dotProduct, Fin.sum_univ_add, ← Finset.sum_add_distrib]
    simpa only [w, Fin.append_left, Fin.append_right] using hvar'
  obtain ⟨μ, hμ⟩ := exists_multipliers_of_orth_ker hw
  refine ⟨μ, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa only [w, g, diracNormalDelta_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Fin.append_left] using congrFun hμ (Fin.castAdd m i)
  · simpa only [w, g, diracNormalDelta_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Fin.append_right] using congrFun hμ (Fin.natAdd m i)

/-- **Constrained variational derivation of Dirac's total Hamiltonian** (Section 3.2):
combining `exists_multipliers_hamilton_eqs_on_constraintSurface` and
`hamilton_eqs_diracTotalHamiltonian`, any trajectory $(q, p)$ on `constraintSurface ψ` whose
velocity $(\dot{q}(t), \dot{p}(t))$ satisfies the constrained variation identity solves the
multiplier-augmented Hamilton equations for $H_T = H + \sum_s \mu^s\psi_s$. -/
theorem diracTotalHamiltonian_variational_hamilton_eqs {m k : ℕ}
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {q p : ℝ → Fin m → ℝ} {t : ℝ}
    (hz : (q t, p t) ∈ constraintSurface ψ) (hH : DifferentiableAt ℝ H (q t, p t))
    (hψ : ∀ s : Fin k, DifferentiableAt ℝ (ψ s) (q t, p t))
    (hvar : ∀ δ : (Fin m → ℝ) × (Fin m → ℝ),
      (∀ s : Fin k, ∑ i : Fin m,
        (coordPosPartial i (ψ s) (q t, p t) * δ.1 i +
          coordVelPartial i (ψ s) (q t, p t) * δ.2 i) = 0) →
      ∑ i : Fin m, (deriv p t i * δ.1 i - deriv q t i * δ.2 i) =
        -∑ i : Fin m, (coordPosPartial i H (q t, p t) * δ.1 i +
          coordVelPartial i H (q t, p t) * δ.2 i)) :
    ∃ μ : Fin k → ℝ,
      (∀ i : Fin m, deriv q t i = coordVelPartial i H (q t, p t) +
        ∑ s : Fin k, μ s * coordVelPartial i (ψ s) (q t, p t)) ∧
      (∀ i : Fin m, deriv p t i = -coordPosPartial i H (q t, p t) -
        ∑ s : Fin k, μ s * coordPosPartial i (ψ s) (q t, p t)) := by
  obtain ⟨μ, hq, hp⟩ := exists_multipliers_hamilton_eqs_on_constraintSurface
    (v := (deriv q t, deriv p t)) hz hH hψ hvar
  exact ⟨μ, (hamilton_eqs_diracTotalHamiltonian hz hH
    (fun _ ↦ differentiableAt_const _) hψ).mp ⟨hq, hp⟩⟩

/-- Product-rule expansion for momentum derivatives of $H_T = H + \mu^s\psi_s$ (Section 3.2,
correcting the sign of the $\partial \mu^s / \partial p_i$ term):
$\partial_{p_i} H + \mu^s\partial_{p_i}\psi_s =
\partial_{p_i} H_T - (\partial_{p_i}\mu^s)\psi_s$. -/
theorem coordVelPartial_diracTotalHamiltonian_expand {m k : ℕ}
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hH : DifferentiableAt ℝ H z)
    (hμ : ∀ s : Fin k, DifferentiableAt ℝ (μ s) z)
    (hψ : ∀ s : Fin k, DifferentiableAt ℝ (ψ s) z) (i : Fin m) :
    coordVelPartial i H z + ∑ s : Fin k, μ s z * coordVelPartial i (ψ s) z =
      coordVelPartial i (diracTotalHamiltonian H μ ψ) z -
        ∑ s : Fin k, coordVelPartial i (μ s) z * ψ s z := by
  have hdef : diracTotalHamiltonian H μ ψ = fun w ↦ H w + ∑ s : Fin k, μ s w * ψ s w :=
    funext fun w ↦ diracTotalHamiltonian_apply H μ ψ w
  rw [hdef,
    coordVelPartial_add i hH (DifferentiableAt.fun_sum fun s _ ↦ (hμ s).fun_mul (hψ s)),
    coordVelPartial_finset_sum Finset.univ i (F := fun s w ↦ μ s w * ψ s w)
      fun s _ ↦ (hμ s).fun_mul (hψ s),
    add_sub_assoc, add_right_inj, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [coordVelPartial_mul i (hμ s) (hψ s)]
  ring

/-- Product-rule expansion for position derivatives of $H_T = H + \mu^s\psi_s$ (Section 3.2):
$-\partial_{q^i} H - \mu^s\partial_{q^i}\psi_s =
-\partial_{q^i} H_T + (\partial_{q^i}\mu^s)\psi_s$. -/
theorem neg_coordPosPartial_diracTotalHamiltonian_expand {m k : ℕ}
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hH : DifferentiableAt ℝ H z)
    (hμ : ∀ s : Fin k, DifferentiableAt ℝ (μ s) z)
    (hψ : ∀ s : Fin k, DifferentiableAt ℝ (ψ s) z) (i : Fin m) :
    -coordPosPartial i H z - ∑ s : Fin k, μ s z * coordPosPartial i (ψ s) z =
      -coordPosPartial i (diracTotalHamiltonian H μ ψ) z +
        ∑ s : Fin k, coordPosPartial i (μ s) z * ψ s z := by
  have hdef : diracTotalHamiltonian H μ ψ = fun w ↦ H w + ∑ s : Fin k, μ s w * ψ s w :=
    funext fun w ↦ diracTotalHamiltonian_apply H μ ψ w
  rw [hdef,
    coordPosPartial_add i hH (DifferentiableAt.fun_sum fun s _ ↦ (hμ s).fun_mul (hψ s)),
    coordPosPartial_finset_sum Finset.univ i (F := fun s w ↦ μ s w * ψ s w)
      fun s _ ↦ (hμ s).fun_mul (hψ s)]
  have hsum : -∑ s : Fin k, μ s z * coordPosPartial i (ψ s) z =
      -∑ s : Fin k, coordPosPartial i (fun w ↦ μ s w * ψ s w) z +
        ∑ s : Fin k, coordPosPartial i (μ s) z * ψ s z := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [coordPosPartial_mul i (hμ s) (hψ s)]; ring
  rw [neg_add, sub_eq_add_neg, hsum, add_assoc]

/-- **Weak Hamilton equations on `constraintSurface ψ`** (Section 3.2): on the primary constraint
surface $\psi_s = 0$, the multiplier-derivative terms vanish, so
$\partial_{p_i} H + \mu^s\partial_{p_i}\psi_s \approx \{q^i, H_T\}$ and
$-\partial_{q^i} H - \mu^s\partial_{q^i}\psi_s \approx \{p_i, H_T\}$. -/
theorem weak_hamilton_eqs_diracTotalHamiltonian {m k : ℕ}
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    (hH : ∀ z ∈ constraintSurface ψ, DifferentiableAt ℝ H z)
    (hμ : ∀ z ∈ constraintSurface ψ, ∀ s : Fin k, DifferentiableAt ℝ (μ s) z)
    (hψ : ∀ z ∈ constraintSurface ψ, ∀ s : Fin k, DifferentiableAt ℝ (ψ s) z) (i : Fin m) :
    WeakEqOn (constraintSurface ψ)
        (fun z ↦ coordVelPartial i H z + ∑ s : Fin k, μ s z * coordVelPartial i (ψ s) z)
        (phasePoissonBracket (fun w ↦ w.1 i) (diracTotalHamiltonian H μ ψ)) ∧
      WeakEqOn (constraintSurface ψ)
        (fun z ↦ -coordPosPartial i H z - ∑ s : Fin k, μ s z * coordPosPartial i (ψ s) z)
        (phasePoissonBracket (fun w ↦ w.2 i) (diracTotalHamiltonian H μ ψ)) := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only
    have hbr : phasePoissonBracket (fun w ↦ w.1 i) (diracTotalHamiltonian H μ ψ) z =
        coordVelPartial i (diracTotalHamiltonian H μ ψ) z := by
      simp only [phasePoissonBracket_def, coordPosPartial_coordPos,
        coordVelPartial_coordPos, zero_mul, sub_zero]
      rw [Finset.sum_eq_single i] <;> simp +contextual
    rw [hbr, coordVelPartial_diracTotalHamiltonian_expand (hH z hz) (hμ z hz) (hψ z hz) i]
    simp [mem_constraintSurface.mp hz]
  · dsimp only
    have hbr : phasePoissonBracket (fun w ↦ w.2 i) (diracTotalHamiltonian H μ ψ) z =
        -coordPosPartial i (diracTotalHamiltonian H μ ψ) z := by
      simp only [phasePoissonBracket_def, coordPosPartial_coordVel,
        coordVelPartial_coordVel, zero_mul, zero_sub]
      rw [Finset.sum_eq_single i] <;> simp +contextual
    rw [hbr, neg_coordPosPartial_diracTotalHamiltonian_expand (hH z hz) (hμ z hz) (hψ z hz) i]
    simp [mem_constraintSurface.mp hz]

/-! #### Example (E3): Total Hamiltonian for the Two-Coordinate Degenerate System -/

/-- Canonical Hamiltonian $H(q, p) = \frac{1}{2}p_1^2 + V(q^1, q^2)$ of Example `(E3)`. -/
noncomputable def exampleE3CanonicalHamiltonian (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (z.2 0) ^ 2 + V z.1

/-- Total Hamiltonian $H_T = \frac{1}{2}p_1^2 + V(q^1, q^2) + (\dot{q}^2 + \mu)(p_1 + p_2)$ of
Example `(E3)` (Eq. `(E3.2b)`). -/
noncomputable def exampleE3TotalHamiltonian (V : (Fin 2 → ℝ) → ℝ)
    (v2 μ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (z.2 0) ^ 2 + V z.1 + (v2 z + μ z) * exampleE2PrimaryConstraint z

/-- Evaluation formula for `exampleE3TotalHamiltonian`. -/
@[simp, grind =]
theorem exampleE3TotalHamiltonian_apply (V : (Fin 2 → ℝ) → ℝ)
    (v2 μ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    exampleE3TotalHamiltonian V v2 μ z =
      (1 / 2 : ℝ) * (z.2 0) ^ 2 + V z.1 + (v2 z + μ z) * exampleE2PrimaryConstraint z :=
  (rfl)

/-- Identification of `exampleE3TotalHamiltonian` with `Dynamics.diracTotalHamiltonian`. -/
theorem exampleE3TotalHamiltonian_eq_diracTotalHamiltonian (V : (Fin 2 → ℝ) → ℝ)
    (v2 μ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ) :
    exampleE3TotalHamiltonian V v2 μ =
      diracTotalHamiltonian (exampleE3CanonicalHamiltonian V)
        (fun _ w ↦ v2 w + μ w) (fun _ : Fin 1 ↦ exampleE2PrimaryConstraint) := by
  ext z; simp [exampleE3TotalHamiltonian_apply, diracTotalHamiltonian_apply,
    exampleE3CanonicalHamiltonian]

/-- Equivalence of `(E3.2a)` and `(E3.2b)` when $\dot{q}^1 = p_1 + \dot{q}^2$, matching
$p_1\dot{q}^1 + p_2\dot{q}^2 - L(q, \dot{q}) + \mu\psi$. -/
theorem exampleE3TotalHamiltonian_legendre_eq (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (v1 v2 μ : ℝ) (hv1 : v1 = z.2 0 + v2) :
    z.2 0 * v1 + z.2 1 * v2 - (1 / 2 : ℝ) * (z.2 0) ^ 2 + V z.1 +
        μ * exampleE2PrimaryConstraint z =
      exampleE3TotalHamiltonian V (fun _ ↦ v2) (fun _ ↦ μ) z ∧
    z.2 0 * v1 + z.2 1 * v2 - exampleE1Lagrangian V (z.1, ![v1, v2]) +
        μ * exampleE2PrimaryConstraint z =
      exampleE3TotalHamiltonian V (fun _ ↦ v2) (fun _ ↦ μ) z := by
  subst hv1; refine ⟨?_, ?_⟩
  · simp only [exampleE2PrimaryConstraint_apply, exampleE3TotalHamiltonian_apply]; ring
  · simp only [exampleE1Lagrangian_apply, exampleE2PrimaryConstraint_apply,
      exampleE3TotalHamiltonian_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

end PrimaryConstraints

/-! ### Section 3.3: Secondary Constraints, Dirac Algorithm, and Example (E4) -/

section SecondaryConstraints

/-- **Dirac consistency evolution on the primary constraint surface** (Section 3.3):
$\{\psi_r, H_T\} \approx \{\psi_r, H\} + \sum_s \{\psi_r, \psi_s\}\mu^s$. -/
theorem dirac_secondary_constraint_evolution {m k : ℕ}
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    (hH : ∀ z ∈ constraintSurface ψ, DifferentiableAt ℝ H z)
    (hμ : ∀ z ∈ constraintSurface ψ, ∀ s : Fin k, DifferentiableAt ℝ (μ s) z)
    (hψ : ∀ z ∈ constraintSurface ψ, ∀ s : Fin k, DifferentiableAt ℝ (ψ s) z) (r : Fin k) :
    WeakEqOn (constraintSurface ψ)
      (fun z ↦ phasePoissonBracket (ψ r) (diracTotalHamiltonian H μ ψ) z)
      (fun z ↦ phasePoissonBracket (ψ r) H z +
        ∑ s : Fin k, diracBracketMatrix ψ z r s * μ s z) :=
  fun z hz ↦ phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface hz
    (hH z hz) (hμ z hz) (hψ z hz) r

/-- **Dirac termination Case 1 (Second-class invertible bracket matrix)**: when
$\det(\{\psi_r, \psi_s\}(z)) \neq 0$, $\{\psi_r, H_T\}(z) = 0$ uniquely fixes
$\mu(z) = -D(z)^{-1}\{\psi_\cdot, H\}(z)$. -/
theorem dirac_secondClass_unique_multipliers {m k : ℕ}
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hz : z ∈ constraintSurface ψ)
    (hH : DifferentiableAt ℝ H z) (hμ : ∀ s : Fin k, DifferentiableAt ℝ (μ s) z)
    (hψ : ∀ s : Fin k, DifferentiableAt ℝ (ψ s) z) (hdet : (diracBracketMatrix ψ z).det ≠ 0) :
    (∀ r : Fin k, phasePoissonBracket (ψ r) (diracTotalHamiltonian H μ ψ) z = 0) ↔
      (fun s ↦ μ s z) =
        -(diracBracketMatrix ψ z)⁻¹.mulVec (fun r ↦ phasePoissonBracket (ψ r) H z) := by
  have heq : (∀ r : Fin k, phasePoissonBracket (ψ r) (diracTotalHamiltonian H μ ψ) z = 0) ↔
      (∀ r : Fin k, phasePoissonBracket (ψ r) H z +
        ∑ s : Fin k, diracBracketMatrix ψ z r s * μ s z = 0) :=
    forall_congr' fun r ↦ by
      rw [phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface hz hH hμ hψ r]
  exact heq.trans (existsUnique_multipliers_of_det_diracBracketMatrix_ne_zero hdet (fun s ↦ μ s z))

/-- **Dirac termination Case 2 (Null vector generates secondary constraint)**: any left null
vector $Y$ of $D_{rs}(z) = \{\psi_r, \psi_s\}(z)$ yields $\sum_r Y_r \{\psi_r, H\}(z) = 0$. -/
theorem dirac_nullVec_secondary_constraint {m k : ℕ}
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hz : z ∈ constraintSurface ψ)
    (hH : DifferentiableAt ℝ H z) (hμ : ∀ s : Fin k, DifferentiableAt ℝ (μ s) z)
    (hψ : ∀ s : Fin k, DifferentiableAt ℝ (ψ s) z)
    {Y : Fin k → ℝ} (hY : Matrix.vecMul Y (diracBracketMatrix ψ z) = 0)
    (hcons : ∀ r : Fin k, phasePoissonBracket (ψ r) (diracTotalHamiltonian H μ ψ) z = 0) :
    ∑ r : Fin k, Y r * phasePoissonBracket (ψ r) H z = 0 :=
  secondaryConstraint_of_vecMul_diracBracketMatrix_eq_zero hz hH hμ hψ hY hcons

/-- **Dirac termination Case 3 (Vanishing bracket matrix / gauge freedom)**: when
$\{\psi_r, \psi_s\}(z) = 0$ and $\{\psi_r, H\}(z) = 0$, $\{\psi_r, H_T\}(z) = 0$ holds for
every choice of differentiable multipliers $\mu^s$. -/
theorem dirac_firstClass_gauge_freedom {m k : ℕ}
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hz : z ∈ constraintSurface ψ)
    (hH : DifferentiableAt ℝ H z) (hψ : ∀ s : Fin k, DifferentiableAt ℝ (ψ s) z)
    (hD : diracBracketMatrix ψ z = 0)
    (hH_comm : ∀ r : Fin k, phasePoissonBracket (ψ r) H z = 0)
    (μ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (hμ : ∀ s : Fin k, DifferentiableAt ℝ (μ s) z) :
    ∀ r : Fin k, phasePoissonBracket (ψ r) (diracTotalHamiltonian H μ ψ) z = 0 := by
  intro r
  rw [phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface hz hH hμ hψ r, hH_comm r, hD]
  simp

/-- **Three-case Dirac termination theorem** (Section 3.3): on `constraintSurface ψ`, the Dirac
bracket matrix $D(z) = (\{\psi_r, \psi_s\}(z))$ is either invertible (uniquely fixing $\mu$),
singular and nonzero (yielding a secondary constraint via a left null vector), or identically zero
(reducing consistency to $\{\psi_r, H\}(z) = 0$ independently of $\mu$). -/
theorem dirac_consistency_trichotomy {m k : ℕ}
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hz : z ∈ constraintSurface ψ)
    (hH : DifferentiableAt ℝ H z) (hψ : ∀ s : Fin k, DifferentiableAt ℝ (ψ s) z) :
    let D := diracBracketMatrix ψ z
    (D.det ≠ 0 ∧ ∀ μ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ,
      (∀ s : Fin k, DifferentiableAt ℝ (μ s) z) →
      ((∀ r : Fin k, phasePoissonBracket (ψ r) (diracTotalHamiltonian H μ ψ) z = 0) ↔
        (fun s ↦ μ s z) = -D⁻¹.mulVec (fun r ↦ phasePoissonBracket (ψ r) H z))) ∨
    (D.det = 0 ∧ D ≠ 0 ∧ ∃ Y : Fin k → ℝ, Y ≠ 0 ∧ Matrix.vecMul Y D = 0 ∧
      ∀ μ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ,
        (∀ s : Fin k, DifferentiableAt ℝ (μ s) z) →
        (∀ r : Fin k, phasePoissonBracket (ψ r) (diracTotalHamiltonian H μ ψ) z = 0) →
        ∑ r : Fin k, Y r * phasePoissonBracket (ψ r) H z = 0) ∨
    (D = 0 ∧ ∀ μ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ,
      (∀ s : Fin k, DifferentiableAt ℝ (μ s) z) →
      ((∀ r : Fin k, phasePoissonBracket (ψ r) (diracTotalHamiltonian H μ ψ) z = 0) ↔
        (∀ r : Fin k, phasePoissonBracket (ψ r) H z = 0))) := by
  dsimp only
  by_cases hdet : (diracBracketMatrix ψ z).det ≠ 0
  · exact Or.inl ⟨hdet, fun μ hμ ↦ dirac_secondClass_unique_multipliers hz hH hμ hψ hdet⟩
  · push Not at hdet
    by_cases hD0 : diracBracketMatrix ψ z = 0
    · refine Or.inr (Or.inr ⟨hD0, fun μ hμ ↦ forall_congr' fun r ↦ ?_⟩)
      rw [phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface hz hH hμ hψ r, hD0]
      simp
    · have hdetT : (diracBracketMatrix ψ z)ᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet
      obtain ⟨Y, hY_ne, hYT⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
      have hY : Matrix.vecMul Y (diracBracketMatrix ψ z) = 0 := by
        simpa [Matrix.mulVec_transpose] using hYT
      exact Or.inr (Or.inl ⟨hdet, hD0, Y, hY_ne, hY,
        fun μ hμ hcons ↦ dirac_nullVec_secondary_constraint hz hH hμ hψ hY hcons⟩)

/-! #### Example (E4): Secondary Constraint and Multiplier Determination -/

/-- The secondary constraint function
$\Pi_0(q, p) = \frac{\partial V}{\partial q^1}(q) + \frac{\partial V}{\partial q^2}(q)$
of Example `(E4)` (Section 3.3). -/
noncomputable def exampleE4SecondaryConstraint (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  deriv (fun s ↦ V (Function.update z.1 0 s)) (z.1 0) +
    deriv (fun s ↦ V (Function.update z.1 1 s)) (z.1 1)

/-- Evaluation formula for `exampleE4SecondaryConstraint`. -/
@[simp, grind =]
theorem exampleE4SecondaryConstraint_apply (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    exampleE4SecondaryConstraint V z =
      deriv (fun s ↦ V (Function.update z.1 0 s)) (z.1 0) +
        deriv (fun s ↦ V (Function.update z.1 1 s)) (z.1 1) :=
  (rfl)

private lemma coordPosPartial_liftPos {V : (Fin 2 → ℝ) → ℝ}
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (i : Fin 2) :
    coordPosPartial i (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ V w.1) z =
      deriv (fun s ↦ V (Function.update z.1 i s)) (z.1 i) :=
  rfl

private lemma coordVelPartial_liftPos {V : (Fin 2 → ℝ) → ℝ}
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (i : Fin 2) :
    coordVelPartial i (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ V w.1) z = 0 := by
  simp [coordVelPartial_apply]

private lemma coordVelPartial_exampleE3TotalHamiltonian_eq {V : (Fin 2 → ℝ) → ℝ}
    {v2 μ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ} {z : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hV : DifferentiableAt ℝ V z.1) (hv2 : DifferentiableAt ℝ v2 z)
    (hμ : DifferentiableAt ℝ μ z) (i : Fin 2) :
    coordVelPartial i (exampleE3TotalHamiltonian V v2 μ) z =
      (if i = 0 then z.2 0 else 0) + (v2 z + μ z) +
        (coordVelPartial i v2 z + coordVelPartial i μ z) * exampleE2PrimaryConstraint z := by
  have hp0 := differentiableAt_coordVel 0 z
  have hp1 := differentiableAt_coordVel 1 z
  have hpsi : DifferentiableAt ℝ exampleE2PrimaryConstraint z := hp0.fun_add hp1
  have hkin : DifferentiableAt ℝ
      (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (1 / 2 : ℝ) * (w.2 0) ^ 2) z := by
    simpa only [pow_two] using (hp0.fun_mul hp0).const_mul (1 / 2 : ℝ)
  have hV' : DifferentiableAt ℝ (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ V w.1) z :=
    hV.comp z differentiableAt_fst
  have hu : DifferentiableAt ℝ (fun w ↦ v2 w + μ w) z := hv2.fun_add hμ
  have htot : exampleE3TotalHamiltonian V v2 μ =
      fun w ↦ ((1 / 2 : ℝ) * (w.2 0) ^ 2 + V w.1) +
        (v2 w + μ w) * exampleE2PrimaryConstraint w := rfl
  rw [htot, coordVelPartial_add i (hkin.fun_add hV') (hu.fun_mul hpsi),
    coordVelPartial_add i hkin hV', coordVelPartial_liftPos, add_zero,
    coordVelPartial_mul i hu hpsi, coordVelPartial_add i hv2 hμ,
    coordVelPartial_exampleE2PrimaryConstraint z i]
  have hkin_d : coordVelPartial i
      (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (1 / 2 : ℝ) * (w.2 0) ^ 2) z =
      if i = 0 then z.2 0 else 0 := by
    rcases fin2_cases i with rfl | rfl
    · rw [coordVelPartial_apply]
      rw [show (fun s : ℝ ↦ (1 / 2 : ℝ) * (Function.update z.2 0 s 0) ^ 2) =
        fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 from funext fun s ↦ by simp, deriv_half_sq]
      simp
    · rw [coordVelPartial_apply]
      rw [show (fun s : ℝ ↦ (1 / 2 : ℝ) * (Function.update z.2 1 s 0) ^ 2) =
        fun _ : ℝ ↦ (1 / 2 : ℝ) * (z.2 0) ^ 2 from funext fun s ↦ by simp, deriv_const]
      simp
  rw [hkin_d]; ring

/-- **Time evolution of the primary constraint in Example `(E4)`** (Eqs. `(E4.2a)`--`(E4.2b)`):
$\{\psi, H_T\} = -(\partial_{q^1} V + \partial_{q^2} V) + \{p_1 + p_2, \dot{q}^2 + \mu\}\psi$. -/
theorem exampleE4_primary_evolution {V : (Fin 2 → ℝ) → ℝ}
    {v2 μ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ} {z : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hV : DifferentiableAt ℝ V z.1) (hv2 : DifferentiableAt ℝ v2 z)
    (hμ : DifferentiableAt ℝ μ z) :
    phasePoissonBracket exampleE2PrimaryConstraint (exampleE3TotalHamiltonian V v2 μ) z =
      -exampleE4SecondaryConstraint V z +
        phasePoissonBracket exampleE2PrimaryConstraint (fun w ↦ v2 w + μ w) z *
          exampleE2PrimaryConstraint z := by
  have hp0 := differentiableAt_coordVel 0 z
  have hp1 := differentiableAt_coordVel 1 z
  have hpsi : DifferentiableAt ℝ exampleE2PrimaryConstraint z := hp0.fun_add hp1
  have hkin : DifferentiableAt ℝ
      (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (1 / 2 : ℝ) * (w.2 0) ^ 2) z := by
    simpa only [pow_two] using (hp0.fun_mul hp0).const_mul (1 / 2 : ℝ)
  have hV' : DifferentiableAt ℝ (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ V w.1) z :=
    hV.comp z differentiableAt_fst
  have hu : DifferentiableAt ℝ (fun w ↦ v2 w + μ w) z := hv2.fun_add hμ
  have hbr1 : phasePoissonBracket exampleE2PrimaryConstraint
      (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (1 / 2 : ℝ) * (w.2 0) ^ 2) z = 0 := by
    simp only [phasePoissonBracket_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hpos1 : coordPosPartial i exampleE2PrimaryConstraint z = 0 := by
      rw [show exampleE2PrimaryConstraint = fun w ↦ w.2 0 + w.2 1 from rfl,
        coordPosPartial_add i hp0 hp1, coordPosPartial_coordVel, coordPosPartial_coordVel, add_zero]
    rw [hpos1]; simp [coordPosPartial_apply]
  have hbr2 : phasePoissonBracket exampleE2PrimaryConstraint
      (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ V w.1) z = -exampleE4SecondaryConstraint V z := by
    simp only [phasePoissonBracket_def, Fin.sum_univ_two, coordVelPartial_liftPos, mul_zero,
      coordPosPartial_liftPos, exampleE4SecondaryConstraint_apply,
      coordVelPartial_exampleE2PrimaryConstraint]; ring
  have hbr3 : phasePoissonBracket exampleE2PrimaryConstraint
      (fun w ↦ (v2 w + μ w) * exampleE2PrimaryConstraint w) z =
      phasePoissonBracket exampleE2PrimaryConstraint (fun w ↦ v2 w + μ w) z *
        exampleE2PrimaryConstraint z := by
    rw [phasePoissonBracket_mul_right exampleE2PrimaryConstraint hu hpsi,
      phasePoissonBracket_self, mul_zero, add_zero]
  rw [show exampleE3TotalHamiltonian V v2 μ =
      fun w ↦ ((1 / 2 : ℝ) * (w.2 0) ^ 2 + V w.1) +
        (v2 w + μ w) * exampleE2PrimaryConstraint w from rfl,
    phasePoissonBracket_add_right exampleE2PrimaryConstraint (hkin.fun_add hV') (hu.fun_mul hpsi),
    phasePoissonBracket_add_right exampleE2PrimaryConstraint hkin hV', hbr1, hbr2, hbr3, zero_add]

/-- Weak equality $\{\psi, H_T\} \approx -(\partial_{q^1} V + \partial_{q^2} V)$ on the primary
constraint surface $\psi = 0$ (Eqs. `(E4.2c)`--`(E4.3)`). -/
theorem exampleE4_primary_evolution_weak {V : (Fin 2 → ℝ) → ℝ}
    {v2 μ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ}
    (hV : ∀ z ∈ constraintSurface (fun _ : Fin 1 ↦ exampleE2PrimaryConstraint),
      DifferentiableAt ℝ V z.1)
    (hv2 : ∀ z ∈ constraintSurface (fun _ : Fin 1 ↦ exampleE2PrimaryConstraint),
      DifferentiableAt ℝ v2 z)
    (hμ : ∀ z ∈ constraintSurface (fun _ : Fin 1 ↦ exampleE2PrimaryConstraint),
      DifferentiableAt ℝ μ z) :
    WeakEqOn (constraintSurface (fun _ : Fin 1 ↦ exampleE2PrimaryConstraint))
      (phasePoissonBracket exampleE2PrimaryConstraint (exampleE3TotalHamiltonian V v2 μ))
      (fun z ↦ -exampleE4SecondaryConstraint V z) := fun z hz ↦ by
  rw [exampleE4_primary_evolution (hV z hz) (hv2 z hz) (hμ z hz),
    mem_constraintSurface.mp hz 0, mul_zero, add_zero]

/-- Coefficient $\mathcal{A}(q) = -\partial_{q^2} \Pi_0(q)$ in `(E4.4)`. -/
noncomputable def exampleE4CoeffA (V : (Fin 2 → ℝ) → ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  -coordPosPartial 1 (exampleE4SecondaryConstraint V) z

/-- Coefficient $\mathcal{B}(q) = \partial_{q^1} \Pi_0(q) + \partial_{q^2} \Pi_0(q)$ in `(E4.4)`. -/
noncomputable def exampleE4CoeffB (V : (Fin 2 → ℝ) → ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  coordPosPartial 0 (exampleE4SecondaryConstraint V) z +
    coordPosPartial 1 (exampleE4SecondaryConstraint V) z

/-- Constraint-proportional remainder $\Psi = \{\Pi_0, \dot{q}^2 + \mu\}\psi$ in `(E4.4)`. -/
noncomputable def exampleE4RemainderPsi (V : (Fin 2 → ℝ) → ℝ)
    (v2 μ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  phasePoissonBracket (exampleE4SecondaryConstraint V) (fun w ↦ v2 w + μ w) z *
    exampleE2PrimaryConstraint z

/-- Expansion $\mathcal{B} = V_{11} + 2V_{12} + V_{22}$ via Clairaut--Schwarz symmetry. -/
theorem exampleE4CoeffB_eq_hessian_sum {V : (Fin 2 → ℝ) → ℝ}
    {z : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hV : ContDiffAt ℝ 2 V z.1) :
    let V_lift : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun w ↦ V w.1
    exampleE4CoeffB V z =
      coordPosPartial 0 (coordPosPartial 0 V_lift) z +
        2 * coordPosPartial 0 (coordPosPartial 1 V_lift) z +
        coordPosPartial 1 (coordPosPartial 1 V_lift) z := by
  intro V_lift
  have hVl : ContDiffAt ℝ 2 V_lift z := hV.comp z contDiff_fst.contDiffAt
  rw [exampleE4CoeffB,
    show exampleE4SecondaryConstraint V =
      fun w ↦ coordPosPartial 0 V_lift w + coordPosPartial 1 V_lift w from rfl,
    coordPosPartial_add 0 (differentiableAt_coordPosPartial hVl 0)
      (differentiableAt_coordPosPartial hVl 1),
    coordPosPartial_add 1 (differentiableAt_coordPosPartial hVl 0)
      (differentiableAt_coordPosPartial hVl 1),
    coordPosPartial_comm hVl 1 0]
  ring

/-- **Time evolution of the secondary constraint in Example `(E4)`** (Eq. `(E4.4)`):
when $\dot{q}^1 = p_1 + \dot{q}^2$,
$\dot{\Pi}_0 = \{\Pi_0, H_T\} = p_1\mathcal{A} + (\dot{q}^1 + \mu)\mathcal{B} + \Psi$. -/
theorem exampleE4_secondary_evolution {V : (Fin 2 → ℝ) → ℝ}
    {v2 μ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ} {z : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hV : ContDiffAt ℝ 2 V z.1) (hv2 : DifferentiableAt ℝ v2 z)
    (hμ : DifferentiableAt ℝ μ z) (v1 : ℝ) (hv1 : v1 = z.2 0 + v2 z) :
    phasePoissonBracket (exampleE4SecondaryConstraint V) (exampleE3TotalHamiltonian V v2 μ) z =
      z.2 0 * exampleE4CoeffA V z + (v1 + μ z) * exampleE4CoeffB V z +
        exampleE4RemainderPsi V v2 μ z := by
  have hV_diff : DifferentiableAt ℝ V z.1 := hV.differentiableAt (by norm_num)
  have hPi_vel : ∀ i : Fin 2, coordVelPartial i (exampleE4SecondaryConstraint V) z = 0 := by
    intro i; simp [coordVelPartial_apply, exampleE4SecondaryConstraint_apply]
  have hvel0 := coordVelPartial_exampleE3TotalHamiltonian_eq hV_diff hv2 hμ 0
  have hvel1 := coordVelPartial_exampleE3TotalHamiltonian_eq hV_diff hv2 hμ 1
  simp only [exampleE4RemainderPsi, phasePoissonBracket_def, Fin.sum_univ_two, hPi_vel,
    zero_mul, sub_zero, coordVelPartial_add 0 hv2 hμ, coordVelPartial_add 1 hv2 hμ,
    hvel0, hvel1, exampleE4CoeffA, exampleE4CoeffB, hv1]
  norm_num; ring

/-- **Multiplier determination in Example `(E4)`** (Section 3.3): on the primary constraint
surface $\psi = 0$, whenever $\mathcal{B} = V_{11} + 2V_{12} + V_{22} \neq 0$, the secondary
consistency condition $\{\Pi_0, H_T\} = 0$ uniquely determines the Lagrange multiplier $\mu$. -/
theorem exampleE4_fixes_multiplier_of_ne_zero {V : (Fin 2 → ℝ) → ℝ}
    {v2 μ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ} {z : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hz : z ∈ constraintSurface (fun _ : Fin 1 ↦ exampleE2PrimaryConstraint))
    (hV : ContDiffAt ℝ 2 V z.1) (hv2 : DifferentiableAt ℝ v2 z)
    (hμ : DifferentiableAt ℝ μ z) (v1 : ℝ) (hv1 : v1 = z.2 0 + v2 z)
    (hB : exampleE4CoeffB V z ≠ 0) :
    phasePoissonBracket (exampleE4SecondaryConstraint V) (exampleE3TotalHamiltonian V v2 μ) z = 0 ↔
      μ z = -(v1 + (z.2 0 * exampleE4CoeffA V z) / exampleE4CoeffB V z) := by
  rw [exampleE4_secondary_evolution hV hv2 hμ v1 hv1, exampleE4RemainderPsi,
    mem_constraintSurface.mp hz 0, mul_zero, add_zero]
  field_simp [hB]
  constructor <;> intro h <;> linarith

end SecondaryConstraints

end Papers.arxiv_2211_14319
