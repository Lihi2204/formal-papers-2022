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

public import Papers.arxiv_2211_14319.DegenerateCoupledCase3

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Concrete Ghost-Free Degenerate Coupled Benchmark Witness

Formalization under standard Lean axioms of the concrete ghost-free coupled degenerate witness
(Section 4.4, lines 803–805) of Eleonora Svanberg's thesis *Theories with higher-order time
derivatives and the Ostrogradsky ghost* (`arXiv:2211.14319v1`).

## Main declarations

- `degenerateCoupledBenchmarkLagrangian`: $L_{\mathrm{bench}}(\phi, q, \dot{q}; x, \dot{x}) =
  \frac{1}{2}(\dot{q} + \dot{x})^2 + \frac{1}{2}q^2$.
- `degenerateCoupledBenchmarkXDot`: explicit Case 2 velocity inverse $\dot{x}(p_x, \dot{q}; q, x,
  \phi) = p_x - \dot{q}$.
- `degenerateCoupledBenchmarkPcal`: explicit Case 2 reduced momentum $\mathcal{P}(p_x; q, x,
  \phi) = p_x$.
- `degenerateCoupledBenchmark_properties`: full verification of $\det \mathbf{K} = 0$,
  $\partial_{\dot{x}} p_x = 1 \neq 0$, $\chi_p = p - p_x$, $\Theta = P_\phi - q$,
  $\{\Theta, \chi_p\} = -1 \neq 0$, $\det D_4 = 1$, joint constraint surface inhabitation at
  $w_0 = ((1, 2, 2, 3), (2, 4, 0, 4))$, and non-negativity $H_{\mathrm{base}} =
  \frac{1}{2}p_x^2 + \frac{1}{2}q^2 \ge 0$ on the full constraint surface.

## Source correspondence

Corresponds to `text.tex`, Section 4.4 (`\label{sec:degcouple}`,
lines 803–805).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology
open Dynamics

namespace Papers.arxiv_2211_14319

private lemma diffAt_fst4_bm (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (i : Fin 4) :
    DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 i) w :=
  (differentiableAt_pi.mp (differentiableAt_fst (𝕜 := ℝ))) i

private lemma diffAt_snd4_bm (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (i : Fin 4) :
    DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 i) w :=
  (differentiableAt_pi.mp (differentiableAt_snd (𝕜 := ℝ))) i

private lemma coordPosPartial_const4_bm (i : Fin 4) (F : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ))
    (h : ∀ s : ℝ, F (Function.update w.1 i s, w.2) = F w) :
    coordPosPartial i F w = 0 := by
  rw [coordPosPartial_apply, funext h, deriv_const]

private lemma coordVelPartial_const4_bm (i : Fin 4) (F : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ))
    (h : ∀ s : ℝ, F (w.1, Function.update w.2 i s) = F w) :
    coordVelPartial i F w = 0 := by
  rw [coordVelPartial_apply, funext h, deriv_const]

section Benchmark

/-- Concrete degenerate coupled second-order Lagrangian
$L_{\mathrm{bench}}(\phi, q, \dot{q}; x, \dot{x}) = \frac{1}{2}(\dot{q} + \dot{x})^2 +
\frac{1}{2}q^2$ (Section 4.4, lines 803–805). Here $\det \mathbf{K} = 0$,
$\partial_{\dot{x}} p_x = 1 \neq 0$, $\chi_p = p - p_x$, and $\Theta = P_\phi - q$, eliminating
the Ostrogradsky ghost and leaving $H_{\mathrm{base}} = \frac{1}{2}p_x^2 + \frac{1}{2}q^2 \ge 0$
on the full constraint surface. -/
noncomputable def degenerateCoupledBenchmarkLagrangian (j : Fin 3 → ℝ) (y : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (j 2 + y.2) ^ 2 + (1 / 2 : ℝ) * (j 1) ^ 2

/-- Unfolding `degenerateCoupledBenchmarkLagrangian`. -/
theorem degenerateCoupledBenchmarkLagrangian_def (j : Fin 3 → ℝ) (y : ℝ × ℝ) :
    degenerateCoupledBenchmarkLagrangian j y =
      (1 / 2 : ℝ) * (j 2 + y.2) ^ 2 + (1 / 2 : ℝ) * (j 1) ^ 2 :=
  (rfl)

/-- Explicit Case 2 velocity inverse $\dot{x}(p_x, \dot{q}; q, x, \phi) = p_x - \dot{q}$ for
`degenerateCoupledBenchmarkLagrangian`. -/
def degenerateCoupledBenchmarkXDot (Q : Fin 4 → ℝ) (px : ℝ) : ℝ :=
  px - Q 2

/-- Unfolding `degenerateCoupledBenchmarkXDot`. -/
theorem degenerateCoupledBenchmarkXDot_def (Q : Fin 4 → ℝ) (px : ℝ) :
    degenerateCoupledBenchmarkXDot Q px = px - Q 2 :=
  (rfl)

/-- Explicit Case 2 reduced momentum $\mathcal{P}(p_x; q, x, \phi) = p_x$ for
`degenerateCoupledBenchmarkLagrangian`. -/
def degenerateCoupledBenchmarkPcal (px _q _x _φ : ℝ) : ℝ :=
  px

/-- Unfolding `degenerateCoupledBenchmarkPcal`. -/
theorem degenerateCoupledBenchmarkPcal_def (px q x φ : ℝ) :
    degenerateCoupledBenchmarkPcal px q x φ = px :=
  (rfl)

private lemma bench_deriv_qDot (φ q v x u : ℝ) :
    deriv (fun r : ℝ ↦ degenerateCoupledBenchmarkLagrangian ![φ, q, r] (x, u)) v = v + u := by
  have h : HasDerivAt
      (fun r : ℝ ↦ (1 / 2 : ℝ) * (r + u) ^ 2 + (1 / 2 : ℝ) * q ^ 2) (v + u) v := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r + u) 1 v := (hasDerivAt_id v).add_const u
    have h2 : HasDerivAt (fun r : ℝ ↦ (r + u) ^ 2) (2 * (v + u) ^ 1 * 1) v := h1.pow 2
    have h3 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (r + u) ^ 2 + (1 / 2 : ℝ) * q ^ 2)
        ((1 / 2 : ℝ) * (2 * (v + u) ^ 1 * 1)) v := (h2.const_mul (1 / 2 : ℝ)).add_const _
    convert h3 using 1; ring
  exact h.deriv

private lemma bench_deriv_xDot (φ q v x u : ℝ) :
    deriv (fun s : ℝ ↦ degenerateCoupledBenchmarkLagrangian ![φ, q, v] (x, s)) u = v + u := by
  have h : HasDerivAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) * (v + s) ^ 2 + (1 / 2 : ℝ) * q ^ 2) (v + u) u := by
    have h1 : HasDerivAt (fun s : ℝ ↦ v + s) 1 u := (hasDerivAt_id u).const_add v
    have h2 : HasDerivAt (fun s : ℝ ↦ (v + s) ^ 2) (2 * (v + u) ^ 1 * 1) u := h1.pow 2
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (v + s) ^ 2 + (1 / 2 : ℝ) * q ^ 2)
        ((1 / 2 : ℝ) * (2 * (v + u) ^ 1 * 1)) u := (h2.const_mul (1 / 2 : ℝ)).add_const _
    convert h3 using 1; ring
  exact h.deriv

/-- Full ghost-elimination verification for `degenerateCoupledBenchmarkLagrangian`
(Section 4.4, lines 803–805):
1. $\mathbf{K} = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$, so $\partial_{\dot{x}} p_x = 1
   \neq 0$ and $\det \mathbf{K} = 0$.
2. $\dot{x}(p_x, \dot{q}) = p_x - \dot{q}$ inverts $p_x = \dot{q} + \dot{x}$ and yields
   $\mathcal{P}(p_x; q, x, \phi) = p_x$ independent of $\dot{q}$.
3. $\chi_p = p - p_x$, $H_{\mathrm{can}} = (p - p_x)\dot{q}_0 + \frac{1}{2}p_x^2 -
   \frac{1}{2}q^2$, $\theta = q$, $\Theta = P_\phi - q$, $\{\Theta, \chi_p\} = -1 \neq 0$, and
   $\det D_4 = 1$.
4. The non-degenerate point $w_0 = ((1, 2, 2, 3), (2, 4, 0, 4))$ lies on the joint constraint
   surface of $(\Lambda, \psi, \chi_p, \Theta)$, and on the entire constraint surface the
   Hamiltonian equals $H_{\mathrm{base}} = \frac{1}{2}p_x^2 + \frac{1}{2}q^2 \ge 0$. -/
theorem degenerateCoupledBenchmark_properties :
    (∀ φ q v x u : ℝ,
      coupledKineticMatrix degenerateCoupledBenchmarkLagrangian φ q v x u = !![1, 1; 1, 1] ∧
      coupledKineticMatrix degenerateCoupledBenchmarkLagrangian φ q v x u 1 1 ≠ 0 ∧
      (coupledKineticMatrix degenerateCoupledBenchmarkLagrangian φ q v x u).det = 0) ∧
    (∀ (Q : Fin 4 → ℝ) (px : ℝ),
      deriv (fun u : ℝ ↦ degenerateCoupledBenchmarkLagrangian ![Q 0, Q 1, Q 2] (Q 3, u))
        (degenerateCoupledBenchmarkXDot Q px) = px ∧
      deriv (fun r : ℝ ↦ degenerateCoupledBenchmarkLagrangian ![Q 0, Q 1, r]
          (Q 3, degenerateCoupledBenchmarkXDot Q px)) (Q 2) =
        degenerateCoupledBenchmarkPcal px (Q 1) (Q 3) (Q 0)) ∧
    (∀ (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (v₀ : ℝ),
      case2ChiP degenerateCoupledBenchmarkPcal w = w.2 1 - w.2 3 ∧
      case2CanHamiltonian degenerateCoupledBenchmarkLagrangian
          degenerateCoupledBenchmarkXDot v₀ w =
        (w.2 1 - w.2 3) * v₀ + (1 / 2 : ℝ) * (w.2 3) ^ 2 - (1 / 2 : ℝ) * (w.1 1) ^ 2 ∧
      case2Theta degenerateCoupledBenchmarkLagrangian
          degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀ w = w.1 1 ∧
      case2SecondaryConstraint degenerateCoupledBenchmarkLagrangian
          degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀ w = w.2 0 - w.1 1 ∧
      phasePoissonBracket
        (case2SecondaryConstraint degenerateCoupledBenchmarkLagrangian
          degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀)
        (case2ChiP degenerateCoupledBenchmarkPcal) w = -1 ∧
      (diracBracketMatrix
        (case2AllConstraints degenerateCoupledBenchmarkLagrangian
          degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀) w).det = 1) ∧
    (∀ v₀ : ℝ,
      ((![(1 : ℝ), 2, 2, 3], ![(2 : ℝ), 4, 0, 4]) : (Fin 4 → ℝ) × (Fin 4 → ℝ)) ∈
        constraintSurface
          (case2AllConstraints degenerateCoupledBenchmarkLagrangian
            degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀)) ∧
    (∀ (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (v₀ : ℝ),
      w ∈ constraintSurface
          (case2AllConstraints degenerateCoupledBenchmarkLagrangian
            degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀) →
        case2BaseHamiltonian degenerateCoupledBenchmarkLagrangian
            degenerateCoupledBenchmarkXDot v₀ w =
          (1 / 2 : ℝ) * (w.2 3) ^ 2 + (1 / 2 : ℝ) * (w.1 1) ^ 2 ∧
        0 ≤ case2BaseHamiltonian degenerateCoupledBenchmarkLagrangian
          degenerateCoupledBenchmarkXDot v₀ w) := by
  have hK : ∀ φ q v x u : ℝ,
      coupledKineticMatrix degenerateCoupledBenchmarkLagrangian φ q v x u = !![1, 1; 1, 1] := by
    intro φ q v x u
    obtain ⟨hk00, hk01, hk10, hk11⟩ :=
      coupledKineticMatrix_entries degenerateCoupledBenchmarkLagrangian φ q v x u
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · rw [hk00, funext fun r ↦ bench_deriv_qDot φ q r x u]
      simp
    · rw [hk01, funext fun s ↦ bench_deriv_qDot φ q v x s]
      simp
    · rw [hk10, funext fun r ↦ bench_deriv_xDot φ q r x u]
      simp
    · rw [hk11, funext fun s ↦ bench_deriv_xDot φ q v x s]
      simp
  have hHcan_eq : ∀ (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (v₀ : ℝ),
      case2CanHamiltonian degenerateCoupledBenchmarkLagrangian
          degenerateCoupledBenchmarkXDot v₀ w =
        (w.2 1 - w.2 3) * v₀ + (1 / 2 : ℝ) * (w.2 3) ^ 2 - (1 / 2 : ℝ) * (w.1 1) ^ 2 := by
    intro w v₀
    simp only [case2CanHamiltonian_apply, degenerateCoupledBenchmarkLagrangian_def,
      degenerateCoupledBenchmarkXDot_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one]
    ring
  have hchi_fn : case2ChiP degenerateCoupledBenchmarkPcal =
      fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 1 - z.2 3 :=
    funext fun z ↦ by rw [case2ChiP_apply, degenerateCoupledBenchmarkPcal_def]
  have hTheta_eq : ∀ (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (v₀ : ℝ),
      case2Theta degenerateCoupledBenchmarkLagrangian
          degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀ w = w.1 1 := by
    intro w v₀
    rw [case2Theta_def]
    have hPφ : deriv (fun φ' : ℝ ↦
        degenerateCoupledBenchmarkPcal (w.2 3) (w.1 1) (w.1 3) φ') (w.1 0) = 0 := by
      simp [degenerateCoupledBenchmarkPcal_def]
    rw [hPφ, mul_zero, sub_zero]
    have hH_fn : case2CanHamiltonian degenerateCoupledBenchmarkLagrangian
        degenerateCoupledBenchmarkXDot v₀ =
        fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
          (z.2 1 - z.2 3) * v₀ + (1 / 2 : ℝ) * (z.2 3) ^ 2 - (1 / 2 : ℝ) * (z.1 1) ^ 2 :=
      funext fun z ↦ hHcan_eq z v₀
    rw [hchi_fn, hH_fn, phasePoissonBracket_def, Fin.sum_univ_four]
    have hc_pos : ∀ i : Fin 4,
        coordPosPartial i (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 1 - z.2 3) w = 0 := fun i ↦
      coordPosPartial_const4_bm i _ w fun _ ↦ rfl
    have hH_pos0 : coordPosPartial 0 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
        (z.2 1 - z.2 3) * v₀ + (1 / 2 : ℝ) * (z.2 3) ^ 2 - (1 / 2 : ℝ) * (z.1 1) ^ 2) w = 0 :=
      coordPosPartial_const4_bm 0 _ w fun s ↦ by simp [Function.update_of_ne]
    have hH_pos1 : coordPosPartial 1 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
        (z.2 1 - z.2 3) * v₀ + (1 / 2 : ℝ) * (z.2 3) ^ 2 - (1 / 2 : ℝ) * (z.1 1) ^ 2) w =
        -w.1 1 := by
      rw [coordPosPartial_apply]
      have heq : (fun s : ℝ ↦ ((w.2 1 - w.2 3) * v₀ + (1 / 2 : ℝ) * (w.2 3) ^ 2 -
            (1 / 2 : ℝ) * (Function.update w.1 1 s 1) ^ 2)) =
          fun s : ℝ ↦ ((w.2 1 - w.2 3) * v₀ + (1 / 2 : ℝ) * (w.2 3) ^ 2) -
            (1 / 2 : ℝ) * s ^ 2 := funext fun s ↦ by simp
      rw [heq]
      have hd : HasDerivAt (fun s : ℝ ↦ ((w.2 1 - w.2 3) * v₀ + (1 / 2 : ℝ) * (w.2 3) ^ 2) -
          (1 / 2 : ℝ) * s ^ 2) (-w.1 1) (w.1 1) := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2)
            ((1 / 2 : ℝ) * (2 * (w.1 1) ^ 1 * 1)) (w.1 1) :=
          (((hasDerivAt_id (w.1 1)).pow 2).const_mul (1 / 2 : ℝ))
        convert h1.const_sub ((w.2 1 - w.2 3) * v₀ + (1 / 2 : ℝ) * (w.2 3) ^ 2) using 1; ring
      exact hd.deriv
    have hH_pos2 : coordPosPartial 2 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
        (z.2 1 - z.2 3) * v₀ + (1 / 2 : ℝ) * (z.2 3) ^ 2 - (1 / 2 : ℝ) * (z.1 1) ^ 2) w = 0 :=
      coordPosPartial_const4_bm 2 _ w fun s ↦ by simp [Function.update_of_ne]
    have hH_pos3 : coordPosPartial 3 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
        (z.2 1 - z.2 3) * v₀ + (1 / 2 : ℝ) * (z.2 3) ^ 2 - (1 / 2 : ℝ) * (z.1 1) ^ 2) w = 0 :=
      coordPosPartial_const4_bm 3 _ w fun s ↦ by simp [Function.update_of_ne]
    have hc_vel0 : coordVelPartial 0 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 1 - z.2 3) w = 0 :=
      coordVelPartial_const4_bm 0 _ w fun s ↦ by simp [Function.update_of_ne]
    have hc_vel1 : coordVelPartial 1 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 1 - z.2 3) w = 1 := by
      rw [coordVelPartial_sub 1 (diffAt_snd4_bm w 1) (diffAt_snd4_bm w 3),
        coordVelPartial_coordVel, coordVelPartial_coordVel]
      simp
    have hc_vel2 : coordVelPartial 2 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 1 - z.2 3) w = 0 :=
      coordVelPartial_const4_bm 2 _ w fun s ↦ by simp [Function.update_of_ne]
    have hc_vel3 :
        coordVelPartial 3 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 1 - z.2 3) w = -1 := by
      rw [coordVelPartial_sub 3 (diffAt_snd4_bm w 1) (diffAt_snd4_bm w 3),
        coordVelPartial_coordVel, coordVelPartial_coordVel]
      simp
    rw [hc_pos 0, hc_pos 1, hc_pos 2, hc_pos 3, hH_pos0, hH_pos1, hH_pos2, hH_pos3,
      hc_vel0, hc_vel1, hc_vel2, hc_vel3]
    ring
  have hbr_Θ_chi : ∀ (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (v₀ : ℝ),
      phasePoissonBracket
        (case2SecondaryConstraint degenerateCoupledBenchmarkLagrangian
          degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀)
        (case2ChiP degenerateCoupledBenchmarkPcal) w = -1 := by
    intro w v₀
    have hΘ_fn : case2SecondaryConstraint degenerateCoupledBenchmarkLagrangian
        degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀ =
        fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 0 - z.1 1 := funext fun z ↦ by
      rw [case2SecondaryConstraint_apply, hTheta_eq]
    rw [hΘ_fn, hchi_fn, phasePoissonBracket_def, Fin.sum_univ_four]
    have hΘ_pos0 : coordPosPartial 0 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 0 - z.1 1) w = 0 :=
      coordPosPartial_const4_bm 0 _ w fun s ↦ by simp [Function.update_of_ne]
    have hΘ_pos1 :
        coordPosPartial 1 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 0 - z.1 1) w = -1 := by
      rw [coordPosPartial_sub 1 (diffAt_snd4_bm w 0) (diffAt_fst4_bm w 1),
        coordPosPartial_coordVel, coordPosPartial_coordPos]
      simp
    have hΘ_pos2 : coordPosPartial 2 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 0 - z.1 1) w = 0 :=
      coordPosPartial_const4_bm 2 _ w fun s ↦ by simp [Function.update_of_ne]
    have hΘ_pos3 : coordPosPartial 3 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 0 - z.1 1) w = 0 :=
      coordPosPartial_const4_bm 3 _ w fun s ↦ by simp [Function.update_of_ne]
    have hchi_vel1 :
        coordVelPartial 1 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 1 - z.2 3) w = 1 := by
      rw [coordVelPartial_sub 1 (diffAt_snd4_bm w 1) (diffAt_snd4_bm w 3),
        coordVelPartial_coordVel, coordVelPartial_coordVel]
      simp
    have hΘ_vel0 : coordVelPartial 0 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 0 - z.1 1) w = 1 := by
      rw [coordVelPartial_sub 0 (diffAt_snd4_bm w 0) (diffAt_fst4_bm w 1),
        coordVelPartial_coordVel, coordVelPartial_coordPos]
      simp
    have hΘ_vel1 : coordVelPartial 1 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 0 - z.1 1) w = 0 :=
      coordVelPartial_const4_bm 1 _ w fun s ↦ by simp [Function.update_of_ne]
    have hΘ_vel2 : coordVelPartial 2 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 0 - z.1 1) w = 0 :=
      coordVelPartial_const4_bm 2 _ w fun s ↦ by simp [Function.update_of_ne]
    have hΘ_vel3 : coordVelPartial 3 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 0 - z.1 1) w = 0 :=
      coordVelPartial_const4_bm 3 _ w fun s ↦ by simp [Function.update_of_ne]
    have hchi_pos0 : coordPosPartial 0 (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ z.2 1 - z.2 3) w = 0 :=
      coordPosPartial_const4_bm 0 _ w fun _ ↦ rfl
    rw [hΘ_pos0, hΘ_pos1, hΘ_pos2, hΘ_pos3, hchi_vel1, hΘ_vel0, hΘ_vel1, hΘ_vel2, hΘ_vel3,
      hchi_pos0]
    ring
  have hall0 : ∀ (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (v₀ : ℝ),
      case2AllConstraints degenerateCoupledBenchmarkLagrangian
        degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀ 0 w =
        w.2 2 := fun w v₀ ↦ by
    rw [case2AllConstraints_apply]; rfl
  have hall1 : ∀ (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (v₀ : ℝ),
      case2AllConstraints degenerateCoupledBenchmarkLagrangian
        degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀ 1 w =
        w.2 0 - w.1 2 := fun w v₀ ↦ by
    rw [case2AllConstraints_apply]; rfl
  have hall2 : ∀ (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (v₀ : ℝ),
      case2AllConstraints degenerateCoupledBenchmarkLagrangian
        degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀ 2 w =
        w.2 1 - w.2 3 := fun w v₀ ↦ by
    rw [case2AllConstraints_apply]
    change case2ChiP degenerateCoupledBenchmarkPcal w = w.2 1 - w.2 3
    rw [case2ChiP_apply, degenerateCoupledBenchmarkPcal_def]
  have hall3 : ∀ (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (v₀ : ℝ),
      case2AllConstraints degenerateCoupledBenchmarkLagrangian
        degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀ 3 w =
        w.2 0 - w.1 1 := fun w v₀ ↦ by
    rw [case2AllConstraints_apply]
    change case2SecondaryConstraint degenerateCoupledBenchmarkLagrangian
        degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀ w = w.2 0 - w.1 1
    rw [case2SecondaryConstraint_apply, hTheta_eq]
  refine ⟨fun φ q v x u ↦ ?_, fun Q px ↦ ?_, fun w v₀ ↦ ?_, fun v₀ ↦ ?_, fun w v₀ hw ↦ ?_⟩
  · refine ⟨hK φ q v x u, ?_, ?_⟩
    · rw [hK]; simp
    · rw [hK, Matrix.det_fin_two]; norm_num
  · refine ⟨?_, ?_⟩
    · rw [bench_deriv_xDot]; simp [degenerateCoupledBenchmarkXDot_def]
    · rw [bench_deriv_qDot]
      simp [degenerateCoupledBenchmarkXDot_def, degenerateCoupledBenchmarkPcal_def]
  · refine ⟨congrFun hchi_fn w, hHcan_eq w v₀, hTheta_eq w v₀, ?_, hbr_Θ_chi w v₀, ?_⟩
    · rw [case2SecondaryConstraint_apply, hTheta_eq]
    · rw [det_diracBracketMatrix_case2AllConstraints, phasePoissonBracket_swap, hbr_Θ_chi]
      norm_num
  · rw [mem_constraintSurface]; intro i; fin_cases i
    · change case2AllConstraints degenerateCoupledBenchmarkLagrangian
          degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀ 0
          (![(1 : ℝ), 2, 2, 3], ![(2 : ℝ), 4, 0, 4]) = 0
      rw [hall0]; simp
    · change case2AllConstraints degenerateCoupledBenchmarkLagrangian
          degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀ 1
          (![(1 : ℝ), 2, 2, 3], ![(2 : ℝ), 4, 0, 4]) = 0
      rw [hall1]; norm_num
    · change case2AllConstraints degenerateCoupledBenchmarkLagrangian
          degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀ 2
          (![(1 : ℝ), 2, 2, 3], ![(2 : ℝ), 4, 0, 4]) = 0
      rw [hall2]; norm_num
    · change case2AllConstraints degenerateCoupledBenchmarkLagrangian
          degenerateCoupledBenchmarkPcal degenerateCoupledBenchmarkXDot v₀ 3
          (![(1 : ℝ), 2, 2, 3], ![(2 : ℝ), 4, 0, 4]) = 0
      rw [hall3]; norm_num
  · have h2 : w.2 1 - w.2 3 = 0 := by
      have h := mem_constraintSurface.mp hw 2
      rwa [hall2] at h
    have h3 : w.2 0 - w.1 1 = 0 := by
      have h := mem_constraintSurface.mp hw 3
      rwa [hall3] at h
    have hp_eq : w.2 1 = w.2 3 := sub_eq_zero.mp h2
    have hPφ_eq : w.2 0 = w.1 1 := sub_eq_zero.mp h3
    have hbase : case2BaseHamiltonian degenerateCoupledBenchmarkLagrangian
        degenerateCoupledBenchmarkXDot v₀ w =
        (1 / 2 : ℝ) * (w.2 3) ^ 2 + (1 / 2 : ℝ) * (w.1 1) ^ 2 := by
      rw [case2BaseHamiltonian_apply, hHcan_eq, hp_eq, hPφ_eq]
      ring
    refine ⟨hbase, ?_⟩
    rw [hbase]
    positivity

end Benchmark

end Papers.arxiv_2211_14319
