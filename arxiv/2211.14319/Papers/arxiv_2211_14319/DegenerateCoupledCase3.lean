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

public import Papers.arxiv_2211_14319.DegenerateCoupledCases23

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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Degenerate Coupled Second-Order Lagrangians: Case 3

Formalization under standard Lean axioms of Section 4.4, Case 3 (`\label{sec:degcouple}`,
lines 732–737 and 805) of Eleonora Svanberg's thesis *Theories with higher-order time derivatives
and the Ostrogradsky ghost* (`arXiv:2211.14319v1`). Case 2 ($\partial_{\dot{x}} p_x \neq 0$) is
formalized in `Papers.arxiv-2211.14319.DegenerateCoupledCases23`, and the concrete ghost-free
coupled benchmark witness (lines 803–805) is formalized in
`Papers.arxiv-2211.14319.DegenerateCoupledBenchmark`.

The module covers:
- **Case 3 ($\partial_{\dot{q}} p \neq 0$, $\det \mathbf{K} = 0$, lines 732–737, 805)**:
  local $C^r$ inversion $\dot{q}(p, \dot{x}; q, x, \phi)$, the algebraic diagonal-ratio identity
  from $\det \mathbf{K} = 0$, Schur-complement constancy $\partial_{\dot{x}} \mathcal{X} = 0$
  and $\dot{x}$-independence of the partial Legendre transform, the primary constraint
  $\chi_x = p_x - \mathcal{X}(p; q, x, \phi) \approx 0$, the symmetric Dirac--Bergmann
  consistency chain generating $\Theta_x = (\partial_p \mathcal{X}) P_\phi + \theta_x \approx 0$
  that restricts $P_\phi$ whenever $\partial_p \mathcal{X} \neq 0$, and the $4 \times 4$ Dirac
  bracket matrix determinant $\{\chi_x, \Theta_x\}^2$.

## Main declarations

- `exists_local_case3_qDot_inverse`, `case3_diag_ratio_identity`, `case3_schur_constancy`,
  `case3_schur_constancy_on_interval`, `case3_partialLegendre_indep_xDot`, `case3ChiX`,
  `case3PrimaryConstraints`, `case3CanHamiltonian`, `case3BaseHamiltonian`,
  `case3TotalHamiltonian`, `case3TotalHamiltonian_eq_legendre`, `case3Theta`,
  `case3SecondaryConstraint`, `case3AllConstraints`, `case3Theta_indep_Pphi_lam`,
  `case3CanHamiltonian_partials`, `case3_dirac_consistency_chain`,
  `det_diracBracketMatrix_case3AllConstraints`.

## Source correspondence

Corresponds to `text.tex`, Section 4.4 (`\label{sec:degcouple}`,
lines 732–737 and 805):
- Lines 732–737: `exists_local_case3_qDot_inverse`, `case3_diag_ratio_identity`,
  `case3_schur_constancy`, `case3_schur_constancy_on_interval`, `case3_partialLegendre_indep_xDot`,
  `case3ChiX`.
- Line 805: `case3PrimaryConstraints`, `case3CanHamiltonian`, `case3BaseHamiltonian`,
  `case3TotalHamiltonian`, `case3TotalHamiltonian_eq_legendre`, `case3Theta`,
  `case3SecondaryConstraint`, `case3AllConstraints`, `case3Theta_indep_Pphi_lam`,
  `case3CanHamiltonian_partials`, `case3_dirac_consistency_chain`,
  `det_diracBracketMatrix_case3AllConstraints`.

- Note on Case 3 secondary constraints (Section 4.4): symmetrically to Case 2, the
  Poisson bracket $\{\chi_x, H_{\mathrm{can}} + P_\phi q\}$ in Case 3 carries both the
  $(\partial_p \mathcal{X}) P_\phi$ term from $\{-\mathcal{X}, q\} P_\phi$ and the
  $-q\,\partial_\phi \mathcal{X}$ contribution from $\{-\mathcal{X}, P_\phi q\}$ whenever
  $\partial_\phi \mathcal{X} \neq 0$ and $q \neq 0$; `case3Theta`, `case3SecondaryConstraint`,
  and `case3_dirac_consistency_chain` retain both terms.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology
open Dynamics

namespace Papers.arxiv_2211_14319

/-! ### Private Calculus Helpers -/

private lemma diffAt_fst4_c3 (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (i : Fin 4) :
    DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 i) w :=
  (differentiableAt_pi.mp (differentiableAt_fst (𝕜 := ℝ))) i

private lemma diffAt_snd4_c3 (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (i : Fin 4) :
    DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 i) w :=
  (differentiableAt_pi.mp (differentiableAt_snd (𝕜 := ℝ))) i

private lemma coordPosPartial_const4_c3 (i : Fin 4) (F : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ))
    (h : ∀ s : ℝ, F (Function.update w.1 i s, w.2) = F w) :
    coordPosPartial i F w = 0 := by
  rw [coordPosPartial_apply, funext h, deriv_const]

private lemma coordVelPartial_const4_c3 (i : Fin 4) (F : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ))
    (h : ∀ s : ℝ, F (w.1, Function.update w.2 i s) = F w) :
    coordVelPartial i F w = 0 := by
  rw [coordVelPartial_apply, funext h, deriv_const]

private lemma bracket_coupledLambda_c3 (G : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    phasePoissonBracket coupledLambdaConstraint G w = -coordPosPartial 2 G w := by
  rw [phasePoissonBracket_def, Fin.sum_univ_four]
  have hp : ∀ i : Fin 4, coordPosPartial i coupledLambdaConstraint w = 0 := fun i ↦
    coordPosPartial_coordVel i 2 w
  have hv0 : coordVelPartial 0 coupledLambdaConstraint w = 0 := by
    change coordVelPartial 0 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 2) w = 0
    rw [coordVelPartial_coordVel]; simp
  have hv1 : coordVelPartial 1 coupledLambdaConstraint w = 0 := by
    change coordVelPartial 1 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 2) w = 0
    rw [coordVelPartial_coordVel]; simp
  have hv2 : coordVelPartial 2 coupledLambdaConstraint w = 1 := by
    change coordVelPartial 2 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 2) w = 1
    rw [coordVelPartial_coordVel]; simp
  have hv3 : coordVelPartial 3 coupledLambdaConstraint w = 0 := by
    change coordVelPartial 3 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 2) w = 0
    rw [coordVelPartial_coordVel]; simp
  rw [hp 0, hp 1, hp 2, hp 3, hv0, hv1, hv2, hv3]
  ring

private lemma bracket_coupledPsi_c3 (G : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    phasePoissonBracket coupledPsiConstraint G w =
      -coordPosPartial 0 G w - coordVelPartial 2 G w := by
  have hd : DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0) w :=
    diffAt_snd4_c3 w 0
  have hd' : DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 2) w :=
    diffAt_fst4_c3 w 2
  have hsub : coupledPsiConstraint = fun w' ↦ w'.2 0 - w'.1 2 := rfl
  rw [hsub, phasePoissonBracket_sub_left hd hd', phasePoissonBracket_def, phasePoissonBracket_def,
    Fin.sum_univ_four, Fin.sum_univ_four]
  simp

private lemma fderiv_coupledL_c3 {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ}
    {y : Fin 3 → ℝ} {v : Fin 2 → ℝ}
    (hF : DifferentiableAt ℝ
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L ![p.1 0, p.1 1, p.2 0] (p.1 2, p.2 1)) (y, v))
    (dy : Fin 3 → ℝ) (dv : Fin 2 → ℝ) :
    fderiv ℝ (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L ![p.1 0, p.1 1, p.2 0] (p.1 2, p.2 1))
      (y, v) (dy, dv) =
      deriv (fun φ' : ℝ ↦ L ![φ', y 1, v 0] (y 2, v 1)) (y 0) * dy 0 +
      deriv (fun q' : ℝ ↦ L ![y 0, q', v 0] (y 2, v 1)) (y 1) * dy 1 +
      deriv (fun x' : ℝ ↦ L ![y 0, y 1, v 0] (x', v 1)) (y 2) * dy 2 +
      deriv (fun v' : ℝ ↦ L ![y 0, y 1, v'] (y 2, v 1)) (v 0) * dv 0 +
      deriv (fun u' : ℝ ↦ L ![y 0, y 1, v 0] (y 2, u')) (v 1) * dv 1 := by
  let F : (Fin 3 → ℝ) × (Fin 2 → ℝ) → ℝ :=
    fun p ↦ L ![p.1 0, p.1 1, p.2 0] (p.1 2, p.2 1)
  have hvec : (dy, dv) =
      dy 0 • (Pi.single 0 (1 : ℝ), (0 : Fin 2 → ℝ)) +
      dy 1 • (Pi.single 1 (1 : ℝ), (0 : Fin 2 → ℝ)) +
      dy 2 • (Pi.single 2 (1 : ℝ), (0 : Fin 2 → ℝ)) +
      dv 0 • ((0 : Fin 3 → ℝ), Pi.single 0 (1 : ℝ)) +
      dv 1 • ((0 : Fin 3 → ℝ), Pi.single 1 (1 : ℝ)) := by
    ext i
    · change dy i = _; fin_cases i <;> simp
    · change dv i = _; fin_cases i <;> simp
  have hFy : HasFDerivAt F (fderiv ℝ F (y, v)) (y, v) := hF.hasFDerivAt
  have hd_y : ∀ k : Fin 3, fderiv ℝ F (y, v) (Pi.single k 1, 0) =
      deriv (fun s : ℝ ↦ F (Function.update y k s, v)) (y k) := fun k ↦ by
    have hupd : HasDerivAt (fun s : ℝ ↦ (Function.update y k s, v)) (Pi.single k 1, 0) (y k) := by
      simpa using (hasDerivAt_update y k (y k)).prodMk (hasDerivAt_const (y k) v)
    have hFy' : HasFDerivAt F (fderiv ℝ F (y, v)) (Function.update y k (y k), v) := by
      rwa [Function.update_eq_self]
    exact (hFy'.comp_hasDerivAt (y k) hupd).deriv.symm
  have hd_v : ∀ k : Fin 2, fderiv ℝ F (y, v) (0, Pi.single k 1) =
      deriv (fun s : ℝ ↦ F (y, Function.update v k s)) (v k) := fun k ↦ by
    have hupd : HasDerivAt (fun s : ℝ ↦ (y, Function.update v k s)) (0, Pi.single k 1) (v k) := by
      simpa using (hasDerivAt_const (v k) y).prodMk (hasDerivAt_update v k (v k))
    have hFy' : HasFDerivAt F (fderiv ℝ F (y, v)) (y, Function.update v k (v k)) := by
      rwa [Function.update_eq_self]
    exact (hFy'.comp_hasDerivAt (v k) hupd).deriv.symm
  change fderiv ℝ F (y, v) (dy, dv) = _
  conv_lhs => rw [hvec]
  simp only [map_add, map_smul, smul_eq_mul, hd_y 0, hd_y 1, hd_y 2, hd_v 0, hd_v 1]
  have hy0 : (fun s : ℝ ↦ F (Function.update y 0 s, v)) =
      fun φ' : ℝ ↦ L ![φ', y 1, v 0] (y 2, v 1) := funext fun φ' ↦ by
    simp [F, Function.update_of_ne]
  have hy1 : (fun s : ℝ ↦ F (Function.update y 1 s, v)) =
      fun q' : ℝ ↦ L ![y 0, q', v 0] (y 2, v 1) := funext fun q' ↦ by
    simp [F, Function.update_of_ne]
  have hy2 : (fun s : ℝ ↦ F (Function.update y 2 s, v)) =
      fun x' : ℝ ↦ L ![y 0, y 1, v 0] (x', v 1) := funext fun x' ↦ by
    simp [F, Function.update_of_ne]
  have hv0 : (fun s : ℝ ↦ F (y, Function.update v 0 s)) =
      fun v' : ℝ ↦ L ![y 0, y 1, v'] (y 2, v 1) := funext fun v' ↦ by
    simp [F, Function.update_of_ne]
  have hv1 : (fun s : ℝ ↦ F (y, Function.update v 1 s)) =
      fun u' : ℝ ↦ L ![y 0, y 1, v 0] (y 2, u') := funext fun u' ↦ by
    simp [F, Function.update_of_ne]
  rw [hy0, hy1, hy2, hv0, hv1]; ring

/-! ### Section 4.4, Case 3: $\partial_{\dot{q}} p \neq 0$, $\det \mathbf{K} = 0$ -/

section Case3

/-- Local single-velocity inversion in Case 3 (Section 4.4, lines 732–737): when
$L \in C^{r+1}$ ($1 \le r$) near $(\phi_0, q_0, v_0, x_0, u_0)$ and
$K_{00} = \partial_{\dot{q}} p \neq 0$, there exist an open neighborhood
$W \subseteq \mathbb{R}^4 \times \mathbb{R}$ of $((\phi_0, q_0, x_0, u_0), p_0)$ and a $C^r$ map
`qDot : (Fin 4 → ℝ) → ℝ → ℝ` locally solving $\partial_{\dot{q}} L(\phi, q, \dot{q}; x, \dot{x})
= p$. -/
theorem exists_local_case3_qDot_inverse {r : ℕ} (hr : 1 ≤ r)
    {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ} {φ₀ q₀ v₀ x₀ u₀ : ℝ}
    (hL : ContDiffAt ℝ (r + 1)
      (fun j : Fin 5 → ℝ ↦ L ![j 0, j 1, j 4] (j 2, j 3)) ![φ₀, q₀, x₀, u₀, v₀])
    (hK00 : coupledKineticMatrix L φ₀ q₀ v₀ x₀ u₀ 0 0 ≠ 0) :
    ∃ (W : Set ((Fin 4 → ℝ) × ℝ)) (qDot : (Fin 4 → ℝ) → ℝ → ℝ),
      IsOpen W ∧
      (![φ₀, q₀, x₀, u₀], deriv (fun v : ℝ ↦ L ![φ₀, q₀, v] (x₀, u₀)) v₀) ∈ W ∧
      ContDiffOn ℝ r (Function.uncurry qDot) W ∧
      (∀ p ∈ W,
        deriv (fun v : ℝ ↦ L ![p.1 0, p.1 1, v] (p.1 2, p.1 3)) (qDot p.1 p.2) = p.2) ∧
      qDot ![φ₀, q₀, x₀, u₀] (deriv (fun v : ℝ ↦ L ![φ₀, q₀, v] (x₀, u₀)) v₀) = v₀ := by
  let L_q : (Fin 5 → ℝ) → ℝ := fun j ↦ L ![j 0, j 1, j 4] (j 2, j 3)
  let Q₀ : Fin 4 → ℝ := ![φ₀, q₀, x₀, u₀]
  have hsnoc : Fin.snoc Q₀ v₀ = ![φ₀, q₀, x₀, u₀, v₀] := by
    ext i; fin_cases i <;> rfl
  have hL_pt : ContDiffAt ℝ (r + 1) L_q (Fin.snoc Q₀ v₀) := by rwa [hsnoc]
  have hjet_eq : ∀ (Q : Fin 4 → ℝ) (v : ℝ),
      scalarJetPartial L_q (Fin.snoc Q v) (Fin.last 4) =
        deriv (fun s : ℝ ↦ L ![Q 0, Q 1, s] (Q 2, Q 3)) v := fun Q v ↦ by
    rw [scalarJetPartial_apply, Fin.snoc_last]
    have hfun : (fun s : ℝ ↦ L_q (Function.update (Fin.snoc Q v) (Fin.last 4) s)) =
        fun s : ℝ ↦ L ![Q 0, Q 1, s] (Q 2, Q 3) := funext fun s ↦ by
      let u5 : Fin 5 → ℝ := Function.update (Fin.snoc Q v) (Fin.last 4) s
      change L ![u5 0, u5 1, u5 4] (u5 2, u5 3) = _
      have hu0 : u5 0 = Q 0 := by
        dsimp only [u5]; rw [Function.update_of_ne (by decide)]; rfl
      have hu1 : u5 1 = Q 1 := by
        dsimp only [u5]; rw [Function.update_of_ne (by decide)]; rfl
      have hu2 : u5 2 = Q 2 := by
        dsimp only [u5]; rw [Function.update_of_ne (by decide)]; rfl
      have hu3 : u5 3 = Q 3 := by
        dsimp only [u5]; rw [Function.update_of_ne (by decide)]; rfl
      have hu4 : u5 4 = s := by
        dsimp only [u5]
        have h4 : (4 : Fin 5) = Fin.last 4 := rfl
        rw [h4, Function.update_self]
      rw [hu0, hu1, hu2, hu3, hu4]
    rw [hfun]
  have hderiv : deriv (fun v : ℝ ↦ scalarJetPartial L_q (Fin.snoc Q₀ v) (Fin.last 4)) v₀ ≠ 0 := by
    have hfun : (fun v : ℝ ↦ scalarJetPartial L_q (Fin.snoc Q₀ v) (Fin.last 4)) =
        fun v : ℝ ↦ deriv (fun s : ℝ ↦ L ![φ₀, q₀, s] (x₀, u₀)) v := funext fun v ↦ by
      rw [hjet_eq Q₀ v]; rfl
    rw [hfun, ← (coupledKineticMatrix_entries L φ₀ q₀ v₀ x₀ u₀).1]
    exact hK00
  obtain ⟨W, qDot, hW, hp₀_W, hqDot_cd, hqDot_inv, hqDot_base⟩ :=
    exists_local_scalarOstrogradskyInverse_of_deriv_ne_zero (m := 3) hr hL_pt hderiv
  refine ⟨W, qDot, hW, ?_, hqDot_cd, fun p hp ↦ ?_, ?_⟩
  · rw [hjet_eq Q₀ v₀] at hp₀_W; exact hp₀_W
  · have h := hqDot_inv p hp
    rw [show Fin.last (3 + 1) = Fin.last 4 from rfl, hjet_eq p.1 (qDot p.1 p.2)] at h
    exact h
  · rw [hjet_eq Q₀ v₀] at hqDot_base; exact hqDot_base

/-- Algebraic kinetic-matrix identity in Case 3 (Section 4.4, lines 732–737): when
$\det \mathbf{K} = 0$ and $K_{00} = \partial_{\dot{q}} p \neq 0$, the second diagonal entry
satisfies $\partial_{\dot{x}} p_x = (\partial_{\dot{x}} p)(\partial_{\dot{q}} p_x)
(\partial_{\dot{q}} p)^{-1}$. -/
theorem case3_diag_ratio_identity {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ} {φ q v x u : ℝ}
    (hdet : (coupledKineticMatrix L φ q v x u).det = 0)
    (hK00 : coupledKineticMatrix L φ q v x u 0 0 ≠ 0) :
    coupledKineticMatrix L φ q v x u 1 1 =
      coupledKineticMatrix L φ q v x u 0 1 * coupledKineticMatrix L φ q v x u 1 0 *
        (coupledKineticMatrix L φ q v x u 0 0)⁻¹ := by
  have hdet2 : (coupledKineticMatrix L φ q v x u).det =
      coupledKineticMatrix L φ q v x u 0 0 * coupledKineticMatrix L φ q v x u 1 1 -
        coupledKineticMatrix L φ q v x u 0 1 * coupledKineticMatrix L φ q v x u 1 0 :=
    Matrix.det_fin_two _
  rw [hdet] at hdet2
  field_simp [hK00]
  linarith

/-- Case 3 Schur-complement constancy (Section 4.4, lines 732–737): when $\partial_{\dot{q}} p
\neq 0$ with $C^1$ local inverse `qDot` and $\det \mathbf{K} = 0$ at
$(\phi, q, \dot{q}(p, u; q, x, \phi), x, u)$, the composite momentum
$u' \mapsto \partial_{\dot{x}} L(\phi, q, \dot{q}(p, u'; q, x, \phi); x, u')$ has vanishing
derivative in $u'$ at $u$ (without assuming $\partial_{\dot{x}} p_x = 0$). -/
theorem case3_schur_constancy {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ}
    {qDot : (Fin 4 → ℝ) → ℝ → ℝ} {W : Set ((Fin 4 → ℝ) × ℝ)}
    {φ q x u p : ℝ}
    (hW : IsOpen W) (hwW : (![φ, q, x, u], p) ∈ W)
    (hqDot : ContDiffOn ℝ 1 (Function.uncurry qDot) W)
    (hinv : ∀ z ∈ W,
      deriv (fun v : ℝ ↦ L ![z.1 0, z.1 1, v] (z.1 2, z.1 3)) (qDot z.1 z.2) = z.2)
    (hL : ContDiffAt ℝ 2 (fun w : Fin 2 → ℝ ↦ L ![φ, q, w 0] (x, w 1))
      ![qDot ![φ, q, x, u] p, u])
    (hdet : (coupledKineticMatrix L φ q (qDot ![φ, q, x, u] p) x u).det = 0)
    (hK00 : coupledKineticMatrix L φ q (qDot ![φ, q, x, u] p) x u 0 0 ≠ 0) :
    HasDerivAt
      (fun u' : ℝ ↦ deriv (fun s : ℝ ↦ L ![φ, q, qDot ![φ, q, x, u'] p] (x, s)) u') 0 u := by
  let v₀ := qDot ![φ, q, x, u] p
  let L2 : ℝ × ℝ → ℝ := fun z ↦ L ![φ, q, z.2] (x, z.1)
  let p₁ : ℝ × ℝ → ℝ := fun z ↦ deriv (fun s : ℝ ↦ L ![φ, q, z.2] (x, s)) z.1
  let p₂ : ℝ × ℝ → ℝ := fun z ↦ deriv (fun r : ℝ ↦ L ![φ, q, r] (x, z.1)) z.2
  let w : ℝ → ℝ := fun u' ↦ qDot ![φ, q, x, u'] p
  let pack2 : ℝ × ℝ → Fin 2 → ℝ := fun z ↦ ![z.2, z.1]
  have hpack_cd : ContDiff ℝ ⊤ pack2 := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_snd
    · exact contDiff_fst
  have hL2_cd : ContDiffAt ℝ 2 L2 (u, v₀) :=
    hL.comp (u, v₀) (hpack_cd.of_le le_top).contDiffAt
  have hL2_ev : ∀ᶠ z in 𝓝 (u, v₀), DifferentiableAt ℝ L2 z := by
    filter_upwards [hL2_cd.eventually (by simp)] with z hz
    have hcz : ContDiffAt ℝ 2 L2 z := hz
    exact hcz.differentiableAt (by norm_num)
  have hp₁_eq : p₁ =ᶠ[𝓝 (u, v₀)] fun z ↦ fderiv ℝ L2 z (1, 0) := by
    filter_upwards [hL2_ev] with z hz
    have hc : HasDerivAt (fun s : ℝ ↦ (s, z.2)) (1, 0) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact (hz.hasFDerivAt.comp_hasDerivAt z.1 hc).deriv
  have hp₂_eq : p₂ =ᶠ[𝓝 (u, v₀)] fun z ↦ fderiv ℝ L2 z (0, 1) := by
    filter_upwards [hL2_ev] with z hz
    have hc : HasDerivAt (fun r : ℝ ↦ (z.1, r)) (0, 1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact (hz.hasFDerivAt.comp_hasDerivAt z.2 hc).deriv
  have hfd_L2_diff : DifferentiableAt ℝ (fderiv ℝ L2) (u, v₀) :=
    (hL2_cd.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hp₁_diff : DifferentiableAt ℝ p₁ (u, v₀) :=
    (hfd_L2_diff.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hp₁_eq
  have hp₂_diff : DifferentiableAt ℝ p₂ (u, v₀) :=
    (hfd_L2_diff.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hp₂_eq
  have hslice_cd : ContDiff ℝ ⊤ (fun u' : ℝ ↦ ((![φ, q, x, u'] : Fin 4 → ℝ), p)) := by
    refine ContDiff.prodMk ?_ contDiff_const
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_id
  have hw_cd : ContDiffAt ℝ 1 w u :=
    (hqDot.contDiffAt (hW.mem_nhds hwW)).comp u (hslice_cd.of_le le_top).contDiffAt
  have hw_diff : DifferentiableAt ℝ w u := hw_cd.differentiableAt one_ne_zero
  have hc_ev : ∀ᶠ u' in 𝓝 u, p₂ (u', w u') = p := by
    have hcont : ContinuousAt (fun u' : ℝ ↦ ((![φ, q, x, u'] : Fin 4 → ℝ), p)) u :=
      hslice_cd.continuous.continuousAt
    filter_upwards [hcont.preimage_mem_nhds (hW.mem_nhds hwW)] with u' hu'
    exact hinv (![φ, q, x, u'], p) hu'
  obtain ⟨hk00, hk01, hk10, hk11⟩ := coupledKineticMatrix_entries L φ q v₀ x u
  have hdet_eq :
      deriv (fun r ↦ p₁ (r, w u)) u * deriv (fun s ↦ p₂ (u, s)) (w u) -
      deriv (fun s ↦ p₁ (u, s)) (w u) * deriv (fun r ↦ p₂ (r, w u)) u = 0 := by
    change deriv (fun s ↦ deriv (fun s' ↦ L ![φ, q, v₀] (x, s')) s) u *
        deriv (fun r ↦ deriv (fun r' ↦ L ![φ, q, r'] (x, u)) r) v₀ -
      deriv (fun r ↦ deriv (fun s' ↦ L ![φ, q, r] (x, s')) u) v₀ *
        deriv (fun s ↦ deriv (fun r' ↦ L ![φ, q, r'] (x, s)) v₀) u = 0
    have hdet' : (coupledKineticMatrix L φ q v₀ x u).det = 0 := hdet
    rw [Matrix.det_fin_two, hk00, hk01, hk10, hk11] at hdet'
    linarith
  have hne' : deriv (fun s ↦ p₂ (u, s)) (w u) ≠ 0 := by
    change deriv (fun r ↦ deriv (fun r' ↦ L ![φ, q, r'] (x, u)) r) v₀ ≠ 0
    rw [← hk00]; exact hK00
  exact schur_complement_const_of_det_zero hp₁_diff hp₂_diff hdet_eq hne' hw_diff hc_ev

/-- Interval constancy of $u' \mapsto \partial_{\dot{x}} L(\phi, q, \dot{q}(p, u'; q, x, \phi);
x, u')$ in Case 3: along any segment connecting $u_0$ and $u_1$ in the chart where $\det
\mathbf{K} = 0$ and $\partial_{\dot{q}} p \neq 0$, $p_x$ takes the constant value
$\mathcal{X}(p; q, x, \phi)$ independent of $\dot{x}$. -/
theorem case3_schur_constancy_on_interval {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ}
    {qDot : (Fin 4 → ℝ) → ℝ → ℝ} {W : Set ((Fin 4 → ℝ) × ℝ)}
    {φ q x p u₀ u₁ : ℝ}
    (hW : IsOpen W)
    (hqDot : ContDiffOn ℝ 1 (Function.uncurry qDot) W)
    (hinv : ∀ z ∈ W,
      deriv (fun v : ℝ ↦ L ![z.1 0, z.1 1, v] (z.1 2, z.1 3)) (qDot z.1 z.2) = z.2)
    (hseg : ∀ u' ∈ Set.uIcc u₀ u₁,
      (![φ, q, x, u'], p) ∈ W ∧
      ContDiffAt ℝ 2 (fun w : Fin 2 → ℝ ↦ L ![φ, q, w 0] (x, w 1))
        ![qDot ![φ, q, x, u'] p, u'] ∧
      (coupledKineticMatrix L φ q (qDot ![φ, q, x, u'] p) x u').det = 0 ∧
      coupledKineticMatrix L φ q (qDot ![φ, q, x, u'] p) x u' 0 0 ≠ 0) :
    deriv (fun s : ℝ ↦ L ![φ, q, qDot ![φ, q, x, u₁] p] (x, s)) u₁ =
      deriv (fun s : ℝ ↦ L ![φ, q, qDot ![φ, q, x, u₀] p] (x, s)) u₀ := by
  let f : ℝ → ℝ := fun u' ↦ deriv (fun s : ℝ ↦ L ![φ, q, qDot ![φ, q, x, u'] p] (x, s)) u'
  have hd : ∀ u' ∈ Set.uIcc u₀ u₁, HasDerivAt f 0 u' := fun u' hu' ↦ by
    obtain ⟨hwW, hL, hdet, hK00⟩ := hseg u' hu'
    exact case3_schur_constancy hW hwW hqDot hinv hL hdet hK00
  rcases lt_trichotomy u₀ u₁ with hlt | heq | hlt
  · have hc : ContinuousOn f (Set.Icc u₀ u₁) := fun u' hu' ↦
      (hd u' (Set.uIcc_of_le hlt.le ▸ hu')).continuousAt.continuousWithinAt
    have hd_open : DifferentiableOn ℝ f (Set.Ioo u₀ u₁) := fun u' hu' ↦
      (hd u' (Set.uIcc_of_le hlt.le ▸
        Set.Ioo_subset_Icc_self hu')).differentiableAt.differentiableWithinAt
    have hconst : ∀ y ∈ Set.Ioo u₀ u₁, deriv f y = 0 := fun u' hu' ↦
      (hd u' (Set.uIcc_of_le hlt.le ▸ Set.Ioo_subset_Icc_self hu')).deriv
    have hmid : (u₀ + u₁) / 2 ∈ Set.Ioo u₀ u₁ := ⟨by linarith, by linarith⟩
    have h_ioo : ∀ y ∈ Set.Ioo u₀ u₁, f y = f ((u₀ + u₁) / 2) := fun y hy ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd_open hconst hy hmid
    have hcl : closure (Set.Ioo u₀ u₁) = Set.Icc u₀ u₁ := closure_Ioo hlt.ne
    have : (𝓝[Set.Ioo u₀ u₁] u₀).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ Set.left_mem_Icc.mpr hlt.le)
    have : (𝓝[Set.Ioo u₀ u₁] u₁).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ Set.right_mem_Icc.mpr hlt.le)
    have hu0 : f u₀ = f ((u₀ + u₁) / 2) := tendsto_nhds_unique
      ((hc u₀ (Set.left_mem_Icc.mpr hlt.le)).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ (h_ioo y hy).symm))
    have hu1 : f u₁ = f ((u₀ + u₁) / 2) := tendsto_nhds_unique
      ((hc u₁ (Set.right_mem_Icc.mpr hlt.le)).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ (h_ioo y hy).symm))
    change f u₁ = f u₀
    rw [hu1, hu0]
  · subst heq; rfl
  · have hc : ContinuousOn f (Set.Icc u₁ u₀) := fun u' hu' ↦
      (hd u' (Set.uIcc_of_ge hlt.le ▸ hu')).continuousAt.continuousWithinAt
    have hd_open : DifferentiableOn ℝ f (Set.Ioo u₁ u₀) := fun u' hu' ↦
      (hd u' (Set.uIcc_of_ge hlt.le ▸
        Set.Ioo_subset_Icc_self hu')).differentiableAt.differentiableWithinAt
    have hconst : ∀ y ∈ Set.Ioo u₁ u₀, deriv f y = 0 := fun u' hu' ↦
      (hd u' (Set.uIcc_of_ge hlt.le ▸ Set.Ioo_subset_Icc_self hu')).deriv
    have hmid : (u₁ + u₀) / 2 ∈ Set.Ioo u₁ u₀ := ⟨by linarith, by linarith⟩
    have h_ioo : ∀ y ∈ Set.Ioo u₁ u₀, f y = f ((u₁ + u₀) / 2) := fun y hy ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd_open hconst hy hmid
    have hcl : closure (Set.Ioo u₁ u₀) = Set.Icc u₁ u₀ := closure_Ioo hlt.ne
    have : (𝓝[Set.Ioo u₁ u₀] u₁).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ Set.left_mem_Icc.mpr hlt.le)
    have : (𝓝[Set.Ioo u₁ u₀] u₀).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ Set.right_mem_Icc.mpr hlt.le)
    have hu1 : f u₁ = f ((u₁ + u₀) / 2) := tendsto_nhds_unique
      ((hc u₁ (Set.left_mem_Icc.mpr hlt.le)).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ (h_ioo y hy).symm))
    have hu0 : f u₀ = f ((u₁ + u₀) / 2) := tendsto_nhds_unique
      ((hc u₀ (Set.right_mem_Icc.mpr hlt.le)).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ (h_ioo y hy).symm))
    change f u₁ = f u₀
    rw [hu1, hu0]

/-- Velocity independence of the partial Legendre transform in Case 3: along the chart slice
$u' \mapsto p\,\dot{q}(p, u'; q, x, \phi) + \mathcal{X}(p; q, x, \phi)\,u' -
L(\phi, q, \dot{q}(p, u'; q, x, \phi); x, u')$, the derivative with respect to $u'$ vanishes
at $u$. -/
theorem case3_partialLegendre_indep_xDot {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ}
    {qDot : (Fin 4 → ℝ) → ℝ → ℝ} {W : Set ((Fin 4 → ℝ) × ℝ)}
    {φ q x u p : ℝ}
    (hW : IsOpen W) (hwW : (![φ, q, x, u], p) ∈ W)
    (hqDot : ContDiffOn ℝ 1 (Function.uncurry qDot) W)
    (hinv : ∀ z ∈ W,
      deriv (fun v : ℝ ↦ L ![z.1 0, z.1 1, v] (z.1 2, z.1 3)) (qDot z.1 z.2) = z.2)
    (hL : ContDiffAt ℝ 2 (fun w : Fin 2 → ℝ ↦ L ![φ, q, w 0] (x, w 1))
      ![qDot ![φ, q, x, u] p, u])
    (hdet : (coupledKineticMatrix L φ q (qDot ![φ, q, x, u] p) x u).det = 0)
    (hK00 : coupledKineticMatrix L φ q (qDot ![φ, q, x, u] p) x u 0 0 ≠ 0) :
    HasDerivAt (fun u' : ℝ ↦
      p * qDot ![φ, q, x, u'] p +
        deriv (fun s : ℝ ↦ L ![φ, q, qDot ![φ, q, x, u'] p] (x, s)) u' * u' -
        L ![φ, q, qDot ![φ, q, x, u'] p] (x, u')) 0 u := by
  let v₀ := qDot ![φ, q, x, u] p
  let L2 : ℝ × ℝ → ℝ := fun z ↦ L ![φ, q, z.2] (x, z.1)
  let p₁ : ℝ × ℝ → ℝ := fun z ↦ deriv (fun s : ℝ ↦ L2 (s, z.2)) z.1
  let p₂ : ℝ × ℝ → ℝ := fun z ↦ deriv (fun r : ℝ ↦ L2 (z.1, r)) z.2
  let w : ℝ → ℝ := fun u' ↦ qDot ![φ, q, x, u'] p
  let pack2 : ℝ × ℝ → Fin 2 → ℝ := fun z ↦ ![z.2, z.1]
  have hpack_cd : ContDiff ℝ ⊤ pack2 := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_snd
    · exact contDiff_fst
  have hL2_cd : ContDiffAt ℝ 2 L2 (u, v₀) :=
    hL.comp (u, v₀) (hpack_cd.of_le le_top).contDiffAt
  have hL2_diff : DifferentiableAt ℝ L2 (u, v₀) := hL2_cd.differentiableAt (by norm_num)
  have hL2_ev : ∀ᶠ z in 𝓝 (u, v₀), DifferentiableAt ℝ L2 z := by
    filter_upwards [hL2_cd.eventually (by simp)] with z hz
    have hcz : ContDiffAt ℝ 2 L2 z := hz
    exact hcz.differentiableAt (by norm_num)
  have hp₁_eq : p₁ =ᶠ[𝓝 (u, v₀)] fun z ↦ fderiv ℝ L2 z (1, 0) := by
    filter_upwards [hL2_ev] with z hz
    have hc : HasDerivAt (fun s : ℝ ↦ (s, z.2)) (1, 0) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact (hz.hasFDerivAt.comp_hasDerivAt z.1 hc).deriv
  have hp₂_eq : p₂ =ᶠ[𝓝 (u, v₀)] fun z ↦ fderiv ℝ L2 z (0, 1) := by
    filter_upwards [hL2_ev] with z hz
    have hc : HasDerivAt (fun r : ℝ ↦ (z.1, r)) (0, 1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact (hz.hasFDerivAt.comp_hasDerivAt z.2 hc).deriv
  have hfd_L2_diff : DifferentiableAt ℝ (fderiv ℝ L2) (u, v₀) :=
    (hL2_cd.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hp₁_diff : DifferentiableAt ℝ p₁ (u, v₀) :=
    (hfd_L2_diff.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hp₁_eq
  have hp₂_diff : DifferentiableAt ℝ p₂ (u, v₀) :=
    (hfd_L2_diff.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hp₂_eq
  have hslice_cd : ContDiff ℝ ⊤ (fun u' : ℝ ↦ ((![φ, q, x, u'] : Fin 4 → ℝ), p)) := by
    refine ContDiff.prodMk ?_ contDiff_const
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_id
  have hw_cd : ContDiffAt ℝ 1 w u :=
    (hqDot.contDiffAt (hW.mem_nhds hwW)).comp u (hslice_cd.of_le le_top).contDiffAt
  have hw_diff : DifferentiableAt ℝ w u := hw_cd.differentiableAt one_ne_zero
  have hc_ev : ∀ᶠ u' in 𝓝 u, deriv (fun s ↦ L2 (u', s)) (w u') = p := by
    have hcont : ContinuousAt (fun u' : ℝ ↦ ((![φ, q, x, u'] : Fin 4 → ℝ), p)) u :=
      hslice_cd.continuous.continuousAt
    filter_upwards [hcont.preimage_mem_nhds (hW.mem_nhds hwW)] with u' hu'
    exact hinv (![φ, q, x, u'], p) hu'
  obtain ⟨hk00, hk01, hk10, hk11⟩ := coupledKineticMatrix_entries L φ q v₀ x u
  have hdet_eq :
      deriv (fun r ↦ deriv (fun x' ↦ L2 (x', w u)) r) u *
        deriv (fun s ↦ deriv (fun y' ↦ L2 (u, y')) s) (w u) -
      deriv (fun s ↦ deriv (fun x' ↦ L2 (x', s)) u) (w u) *
        deriv (fun r ↦ deriv (fun y' ↦ L2 (r, y')) (w u)) u = 0 := by
    change deriv (fun s ↦ deriv (fun s' ↦ L ![φ, q, v₀] (x, s')) s) u *
        deriv (fun r ↦ deriv (fun r' ↦ L ![φ, q, r'] (x, u)) r) v₀ -
      deriv (fun r ↦ deriv (fun s' ↦ L ![φ, q, r] (x, s')) u) v₀ *
        deriv (fun s ↦ deriv (fun r' ↦ L ![φ, q, r'] (x, s)) v₀) u = 0
    have hdet' : (coupledKineticMatrix L φ q v₀ x u).det = 0 := hdet
    rw [Matrix.det_fin_two, hk00, hk01, hk10, hk11] at hdet'
    linarith
  have hne' : deriv (fun s ↦ deriv (fun y' ↦ L2 (u, y')) s) (w u) ≠ 0 := by
    change deriv (fun r ↦ deriv (fun r' ↦ L ![φ, q, r'] (x, u)) r) v₀ ≠ 0
    rw [← hk00]; exact hK00
  have hraw := hasDerivAt_partialLegendre_eq_zero_of_det_zero hL2_diff hp₁_diff hp₂_diff
    hdet_eq hne' hw_diff hc_ev
  convert hraw using 1
  ext u'; dsimp only [L2, w]; ring

/-- Case 3 primary constraint $\chi_x := p_x - \mathcal{X}(p; q, x, \phi) \approx 0$
(Section 4.4, Eq. (734), line 734) on 4-DOF coupled phase space
`(Fin 4 → ℝ) × (Fin 4 → ℝ)`. -/
def case3ChiX (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  w.2 3 - Xcal (w.2 1) (w.1 1) (w.1 3) (w.1 0)

/-- Unfolding `case3ChiX`. -/
theorem case3ChiX_def (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case3ChiX Xcal w = w.2 3 - Xcal (w.2 1) (w.1 1) (w.1 3) (w.1 0) :=
  (rfl)

/-- Evaluation formula for `case3ChiX`. -/
@[simp]
theorem case3ChiX_apply (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case3ChiX Xcal w = w.2 3 - Xcal (w.2 1) (w.1 1) (w.1 3) (w.1 0) :=
  (rfl)

/-- The three Case 3 primary constraints $(\Lambda, \psi, \chi_x)$ (lines 732–737, 805). -/
def case3PrimaryConstraints (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) :
    Fin 3 → (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ :=
  ![coupledLambdaConstraint, coupledPsiConstraint, case3ChiX Xcal]

/-- Unfolding `case3PrimaryConstraints`. -/
theorem case3PrimaryConstraints_def (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) :
    case3PrimaryConstraints Xcal =
      ![coupledLambdaConstraint, coupledPsiConstraint, case3ChiX Xcal] :=
  (rfl)

/-- Component evaluation of `case3PrimaryConstraints`. -/
@[simp]
theorem case3PrimaryConstraints_apply (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) (s : Fin 3)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case3PrimaryConstraints Xcal s w =
      ![coupledLambdaConstraint, coupledPsiConstraint, case3ChiX Xcal] s w :=
  (rfl)

/-- Canonical reduced Hamiltonian $H_{\mathrm{can}} = p\,\dot{q}(p, \dot{x}_0; q, x, \phi) +
p_x \dot{x}_0 - L(\phi, q, \dot{q}; x, \dot{x}_0)$ in Case 3 (Section 4.4, line 805). -/
noncomputable def case3CanHamiltonian (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  let v := qDot ![w.1 0, w.1 1, w.1 3, u₀] (w.2 1)
  w.2 1 * v + w.2 3 * u₀ - L ![w.1 0, w.1 1, v] (w.1 3, u₀)

/-- Unfolding `case3CanHamiltonian`. -/
theorem case3CanHamiltonian_def (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case3CanHamiltonian L qDot u₀ w =
      w.2 1 * qDot ![w.1 0, w.1 1, w.1 3, u₀] (w.2 1) + w.2 3 * u₀ -
        L ![w.1 0, w.1 1, qDot ![w.1 0, w.1 1, w.1 3, u₀] (w.2 1)] (w.1 3, u₀) :=
  (rfl)

/-- Evaluation formula for `case3CanHamiltonian`. -/
@[simp]
theorem case3CanHamiltonian_apply (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case3CanHamiltonian L qDot u₀ w =
      w.2 1 * qDot ![w.1 0, w.1 1, w.1 3, u₀] (w.2 1) + w.2 3 * u₀ -
        L ![w.1 0, w.1 1, qDot ![w.1 0, w.1 1, w.1 3, u₀] (w.2 1)] (w.1 3, u₀) :=
  (rfl)

/-- Base Hamiltonian $H_{\mathrm{base}} = H_{\mathrm{can}} + P_\phi q$ in Case 3
(Section 4.4, line 805). -/
noncomputable def case3BaseHamiltonian (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  case3CanHamiltonian L qDot u₀ w + w.2 0 * w.1 1

/-- Unfolding `case3BaseHamiltonian`. -/
theorem case3BaseHamiltonian_def (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case3BaseHamiltonian L qDot u₀ w = case3CanHamiltonian L qDot u₀ w + w.2 0 * w.1 1 :=
  (rfl)

/-- Evaluation formula for `case3BaseHamiltonian`. -/
@[simp]
theorem case3BaseHamiltonian_apply (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case3BaseHamiltonian L qDot u₀ w = case3CanHamiltonian L qDot u₀ w + w.2 0 * w.1 1 :=
  (rfl)

/-- Case 3 total Hamiltonian $H_T = H_{\mathrm{can}} + P_\phi q + (\dot{\lambda} + \mu)\Lambda
+ (\dot{\phi} - q + \nu)\psi + \sigma\chi_x$ (Section 4.4, line 805). -/
noncomputable def case3TotalHamiltonian (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ)
    (φDot lamDot μ ν σ : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  diracTotalHamiltonian (case3BaseHamiltonian L qDot u₀)
    ![fun w' ↦ lamDot w' + μ w', fun w' ↦ φDot w' - w'.1 1 + ν w', σ]
    (case3PrimaryConstraints Xcal) w

/-- Unfolding `case3TotalHamiltonian`. -/
theorem case3TotalHamiltonian_def (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ)
    (φDot lamDot μ ν σ : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case3TotalHamiltonian L Xcal qDot u₀ φDot lamDot μ ν σ w =
      diracTotalHamiltonian (case3BaseHamiltonian L qDot u₀)
        ![fun w' ↦ lamDot w' + μ w', fun w' ↦ φDot w' - w'.1 1 + ν w', σ]
        (case3PrimaryConstraints Xcal) w :=
  (rfl)

/-- Exact Legendre-to-total-Hamiltonian identity in Case 3 (Section 4.4, line 805):
$P_\phi \dot{\phi} + p\dot{q} + p_x \dot{x}_0 + P_\lambda \dot{\lambda} -
(L(\phi, q, \dot{q}; x, \dot{x}_0) + \lambda(\dot{\phi} - q)) +
\mu\Lambda + \nu\psi + \sigma\chi_x = H_T$. -/
theorem case3TotalHamiltonian_eq_legendre (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ)
    (φDot lamDot μ ν σ : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    let v := qDot ![w.1 0, w.1 1, w.1 3, u₀] (w.2 1)
    w.2 0 * φDot w + w.2 1 * v + w.2 3 * u₀ + w.2 2 * lamDot w -
      (L ![w.1 0, w.1 1, v] (w.1 3, u₀) + w.1 2 * (φDot w - w.1 1)) +
      μ w * coupledLambdaConstraint w + ν w * coupledPsiConstraint w +
      σ w * case3ChiX Xcal w =
      case3TotalHamiltonian L Xcal qDot u₀ φDot lamDot μ ν σ w := by
  simp only [case3TotalHamiltonian_def, diracTotalHamiltonian_apply, case3BaseHamiltonian_apply,
    case3CanHamiltonian_apply, case3PrimaryConstraints_apply,
    case3ChiX_apply, Fin.sum_univ_three, Fin.isValue,
    Matrix.vecTail, Matrix.vecHead, Function.comp_apply,
    Fin.succ_zero_eq_one,
    Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero]
  have h1 : coupledLambdaConstraint w = w.2 2 := rfl
  have h2 : coupledPsiConstraint w = w.2 0 - w.1 2 := rfl
  rw [h1, h2]; ring

/-- The secondary-constraint function $\theta_x = \{\chi_x, H_{\mathrm{can}}\} -
q\,\partial_\phi \mathcal{X}$ (i.e. $\{\chi_x, H_{\mathrm{base}}\} + P_\phi$) in Case 3
(Section 4.4, line 805). -/
noncomputable def case3Theta (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  phasePoissonBracket (case3ChiX Xcal) (case3CanHamiltonian L qDot u₀) w -
    w.1 1 * deriv (fun φ' : ℝ ↦ Xcal (w.2 1) (w.1 1) (w.1 3) φ') (w.1 0)

/-- Unfolding `case3Theta`. -/
theorem case3Theta_def (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case3Theta L Xcal qDot u₀ w =
      phasePoissonBracket (case3ChiX Xcal) (case3CanHamiltonian L qDot u₀) w -
        w.1 1 * deriv (fun φ' : ℝ ↦ Xcal (w.2 1) (w.1 1) (w.1 3) φ') (w.1 0) :=
  (rfl)

/-- Case 3 secondary constraint
$\Theta_x := (\partial_p \mathcal{X}) P_\phi + \theta_x \approx 0$
(Section 4.4, line 805) restricting the physical momentum $P_\phi$ whenever
$\partial_p \mathcal{X} \neq 0$. -/
noncomputable def case3SecondaryConstraint (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  deriv (fun p' : ℝ ↦ Xcal p' (w.1 1) (w.1 3) (w.1 0)) (w.2 1) * w.2 0 +
    case3Theta L Xcal qDot u₀ w

/-- Unfolding `case3SecondaryConstraint`. -/
theorem case3SecondaryConstraint_def (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case3SecondaryConstraint L Xcal qDot u₀ w =
      deriv (fun p' : ℝ ↦ Xcal p' (w.1 1) (w.1 3) (w.1 0)) (w.2 1) * w.2 0 +
        case3Theta L Xcal qDot u₀ w :=
  (rfl)

/-- Evaluation formula for `case3SecondaryConstraint`. -/
@[simp]
theorem case3SecondaryConstraint_apply (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case3SecondaryConstraint L Xcal qDot u₀ w =
      deriv (fun p' : ℝ ↦ Xcal p' (w.1 1) (w.1 3) (w.1 0)) (w.2 1) * w.2 0 +
        case3Theta L Xcal qDot u₀ w :=
  (rfl)

/-- Combined four-constraint system $(\Lambda, \psi, \chi_x, \Theta_x)$ in Case 3
(Section 4.4, line 805). -/
noncomputable def case3AllConstraints (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ) :
    Fin 4 → (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ :=
  ![coupledLambdaConstraint, coupledPsiConstraint, case3ChiX Xcal,
    case3SecondaryConstraint L Xcal qDot u₀]

private lemma coordPosPartial_eq_of_proj5_c3 (G : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (g : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (hG : ∀ z, G z = g (z.1 0, z.1 1, z.1 3, z.2 1, z.2 3))
    {w' w : (Fin 4 → ℝ) × (Fin 4 → ℝ)}
    (hq0 : w'.1 0 = w.1 0) (hq1 : w'.1 1 = w.1 1) (hq3 : w'.1 3 = w.1 3)
    (hp1 : w'.2 1 = w.2 1) (hp3 : w'.2 3 = w.2 3) (i : Fin 4) :
    coordPosPartial i G w' = coordPosPartial i G w := by
  have h0 : ∀ s, Function.update w'.1 i s 0 = Function.update w.1 i s 0 := fun s ↦ by
    by_cases h : (0 : Fin 4) = i
    · subst h; simp
    · simp [Function.update_of_ne h, hq0]
  have h1 : ∀ s, Function.update w'.1 i s 1 = Function.update w.1 i s 1 := fun s ↦ by
    by_cases h : (1 : Fin 4) = i
    · subst h; simp
    · simp [Function.update_of_ne h, hq1]
  have h3 : ∀ s, Function.update w'.1 i s 3 = Function.update w.1 i s 3 := fun s ↦ by
    by_cases h : (3 : Fin 4) = i
    · subst h; simp
    · simp [Function.update_of_ne h, hq3]
  have hf : (fun s ↦ G (Function.update w'.1 i s, w'.2)) =
      fun s ↦ G (Function.update w.1 i s, w.2) := funext fun s ↦ by
    rw [hG, hG]; dsimp only; rw [h0 s, h1 s, h3 s, hp1, hp3]
  by_cases hi : i = 2
  · subst hi
    rw [coordPosPartial_const4_c3 2 G w' fun s ↦ by simp [hG, Function.update_of_ne],
        coordPosPartial_const4_c3 2 G w fun s ↦ by simp [hG, Function.update_of_ne]]
  · have hwi : w'.1 i = w.1 i := by
      fin_cases i
      · exact hq0
      · exact hq1
      · exact absurd rfl hi
      · exact hq3
    rw [coordPosPartial_apply, coordPosPartial_apply, hf, hwi]

private lemma coordVelPartial_eq_of_proj5_c3 (G : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (g : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (hG : ∀ z, G z = g (z.1 0, z.1 1, z.1 3, z.2 1, z.2 3))
    {w' w : (Fin 4 → ℝ) × (Fin 4 → ℝ)}
    (hq0 : w'.1 0 = w.1 0) (hq1 : w'.1 1 = w.1 1) (hq3 : w'.1 3 = w.1 3)
    (hp1 : w'.2 1 = w.2 1) (hp3 : w'.2 3 = w.2 3) (i : Fin 4) :
    coordVelPartial i G w' = coordVelPartial i G w := by
  have h1 : ∀ s, Function.update w'.2 i s 1 = Function.update w.2 i s 1 := fun s ↦ by
    by_cases h : (1 : Fin 4) = i
    · subst h; simp
    · simp [Function.update_of_ne h, hp1]
  have h3 : ∀ s, Function.update w'.2 i s 3 = Function.update w.2 i s 3 := fun s ↦ by
    by_cases h : (3 : Fin 4) = i
    · subst h; simp
    · simp [Function.update_of_ne h, hp3]
  have hf : (fun s ↦ G (w'.1, Function.update w'.2 i s)) =
      fun s ↦ G (w.1, Function.update w.2 i s) := funext fun s ↦ by
    rw [hG, hG]; dsimp only; rw [hq0, hq1, hq3, h1 s, h3 s]
  by_cases hi0 : i = 0
  · subst hi0
    rw [coordVelPartial_const4_c3 0 G w' fun s ↦ by simp [hG, Function.update_of_ne],
        coordVelPartial_const4_c3 0 G w fun s ↦ by simp [hG, Function.update_of_ne]]
  · by_cases hi2 : i = 2
    · subst hi2
      rw [coordVelPartial_const4_c3 2 G w' fun s ↦ by simp [hG, Function.update_of_ne],
          coordVelPartial_const4_c3 2 G w fun s ↦ by simp [hG, Function.update_of_ne]]
    · have hwi : w'.2 i = w.2 i := by
        fin_cases i
        · exact absurd rfl hi0
        · exact hp1
        · exact absurd rfl hi2
        · exact hp3
      rw [coordVelPartial_apply, coordVelPartial_apply, hf, hwi]

/-- Independence of `case3Theta` from $(P_\phi, \lambda, P_\lambda)$: shifting $P_\phi$,
$\lambda$, or $P_\lambda$ leaves `case3Theta` invariant, so $\Theta_x = P_\phi - \theta_x = 0$
solves for $P_\phi$ in terms of $(p, p_x, q, x, \phi)$ alone without multipliers. -/
theorem case3Theta_indep_Pphi_lam (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (s₁ s₂ s₃ : ℝ) :
    case3Theta L Xcal qDot u₀
        (Function.update w.1 2 s₂, Function.update (Function.update w.2 0 s₁) 2 s₃) =
      case3Theta L Xcal qDot u₀ w := by
  let Q' : Fin 4 → ℝ := Function.update w.1 2 s₂
  let P' : Fin 4 → ℝ := Function.update (Function.update w.2 0 s₁) 2 s₃
  let w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) := (Q', P')
  have hQ0 : Q' 0 = w.1 0 := Function.update_of_ne (by decide) _ _
  have hQ1 : Q' 1 = w.1 1 := Function.update_of_ne (by decide) _ _
  have hQ3 : Q' 3 = w.1 3 := Function.update_of_ne (by decide) _ _
  have hP1 : P' 1 = w.2 1 := by
    dsimp only [P']
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have hP3 : P' 3 = w.2 3 := by
    dsimp only [P']
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have hp_chi : ∀ i : Fin 4, coordPosPartial i (case3ChiX Xcal) w' =
      coordPosPartial i (case3ChiX Xcal) w :=
    coordPosPartial_eq_of_proj5_c3 (case3ChiX Xcal)
      (fun t ↦ t.2.2.2.2 - Xcal t.2.2.2.1 t.2.1 t.2.2.1 t.1) (fun _ ↦ rfl) hQ0 hQ1 hQ3 hP1 hP3
  have hv_chi : ∀ i : Fin 4, coordVelPartial i (case3ChiX Xcal) w' =
      coordVelPartial i (case3ChiX Xcal) w :=
    coordVelPartial_eq_of_proj5_c3 (case3ChiX Xcal)
      (fun t ↦ t.2.2.2.2 - Xcal t.2.2.2.1 t.2.1 t.2.2.1 t.1) (fun _ ↦ rfl) hQ0 hQ1 hQ3 hP1 hP3
  have hp_H : ∀ i : Fin 4, coordPosPartial i (case3CanHamiltonian L qDot u₀) w' =
      coordPosPartial i (case3CanHamiltonian L qDot u₀) w :=
    coordPosPartial_eq_of_proj5_c3 (case3CanHamiltonian L qDot u₀)
      (fun t ↦ t.2.2.2.1 * qDot ![t.1, t.2.1, t.2.2.1, u₀] t.2.2.2.1 + t.2.2.2.2 * u₀ -
        L ![t.1, t.2.1, qDot ![t.1, t.2.1, t.2.2.1, u₀] t.2.2.2.1] (t.2.2.1, u₀))
      (fun _ ↦ rfl) hQ0 hQ1 hQ3 hP1 hP3
  have hv_H : ∀ i : Fin 4, coordVelPartial i (case3CanHamiltonian L qDot u₀) w' =
      coordVelPartial i (case3CanHamiltonian L qDot u₀) w :=
    coordVelPartial_eq_of_proj5_c3 (case3CanHamiltonian L qDot u₀)
      (fun t ↦ t.2.2.2.1 * qDot ![t.1, t.2.1, t.2.2.1, u₀] t.2.2.2.1 + t.2.2.2.2 * u₀ -
        L ![t.1, t.2.1, qDot ![t.1, t.2.1, t.2.2.1, u₀] t.2.2.2.1] (t.2.2.1, u₀))
      (fun _ ↦ rfl) hQ0 hQ1 hQ3 hP1 hP3
  change case3Theta L Xcal qDot u₀ w' = case3Theta L Xcal qDot u₀ w
  rw [case3Theta_def, case3Theta_def, phasePoissonBracket_def, phasePoissonBracket_def]
  simp_rw [hp_chi, hv_chi, hp_H, hv_H]
  rw [show w'.1 0 = w.1 0 from hQ0, show w'.1 1 = w.1 1 from hQ1,
    show w'.1 3 = w.1 3 from hQ3, show w'.2 1 = w.2 1 from hP1]

/-- Partial derivatives of `case3CanHamiltonian L qDot u₀` at any point inside the inversion chart
`W`: the chain-rule terms multiplying `∂ qDot` cancel identically by `hinv`. -/
theorem case3CanHamiltonian_partials {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ}
    {qDot : (Fin 4 → ℝ) → ℝ → ℝ} {W : Set ((Fin 4 → ℝ) × ℝ)} {u₀ : ℝ}
    {w : (Fin 4 → ℝ) × (Fin 4 → ℝ)}
    (hW : IsOpen W) (hwW : (![w.1 0, w.1 1, w.1 3, u₀], w.2 1) ∈ W)
    (hqDot : ContDiffOn ℝ 1 (Function.uncurry qDot) W)
    (hinv : ∀ p ∈ W,
      deriv (fun v : ℝ ↦ L ![p.1 0, p.1 1, v] (p.1 2, p.1 3)) (qDot p.1 p.2) = p.2)
    (hL : DifferentiableAt ℝ
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L ![p.1 0, p.1 1, p.2 0] (p.1 2, p.2 1))
      (![w.1 0, w.1 1, w.1 3], ![qDot ![w.1 0, w.1 1, w.1 3, u₀] (w.2 1), u₀])) :
    let v := qDot ![w.1 0, w.1 1, w.1 3, u₀] (w.2 1)
    DifferentiableAt ℝ (case3CanHamiltonian L qDot u₀) w ∧
      coordPosPartial 0 (case3CanHamiltonian L qDot u₀) w =
        -deriv (fun φ' : ℝ ↦ L ![φ', w.1 1, v] (w.1 3, u₀)) (w.1 0) ∧
      coordPosPartial 1 (case3CanHamiltonian L qDot u₀) w =
        -deriv (fun q' : ℝ ↦ L ![w.1 0, q', v] (w.1 3, u₀)) (w.1 1) ∧
      coordPosPartial 2 (case3CanHamiltonian L qDot u₀) w = 0 ∧
      coordPosPartial 3 (case3CanHamiltonian L qDot u₀) w =
        -deriv (fun x' : ℝ ↦ L ![w.1 0, w.1 1, v] (x', u₀)) (w.1 3) ∧
      coordVelPartial 0 (case3CanHamiltonian L qDot u₀) w = 0 ∧
      coordVelPartial 1 (case3CanHamiltonian L qDot u₀) w = v ∧
      coordVelPartial 2 (case3CanHamiltonian L qDot u₀) w = 0 ∧
      coordVelPartial 3 (case3CanHamiltonian L qDot u₀) w = u₀ := by
  intro v
  let arg : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) × ℝ :=
    fun w' ↦ (![w'.1 0, w'.1 1, w'.1 3, u₀], w'.2 1)
  have harg_diff : DifferentiableAt ℝ arg w := by
    refine DifferentiableAt.prodMk ?_ (diffAt_snd4_c3 w 1)
    rw [differentiableAt_pi]; intro i; fin_cases i
    · exact diffAt_fst4_c3 w 0
    · exact diffAt_fst4_c3 w 1
    · exact diffAt_fst4_c3 w 3
    · exact differentiableAt_const u₀
  let vFn : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ :=
    fun w' ↦ qDot ![w'.1 0, w'.1 1, w'.1 3, u₀] (w'.2 1)
  have hv_diff : DifferentiableAt ℝ vFn w := by
    change DifferentiableAt ℝ (Function.uncurry qDot ∘ arg) w
    exact ((hqDot.contDiffAt (hW.mem_nhds hwW)).differentiableAt one_ne_zero).comp w harg_diff
  let F : (Fin 3 → ℝ) × (Fin 2 → ℝ) → ℝ :=
    fun p ↦ L ![p.1 0, p.1 1, p.2 0] (p.1 2, p.2 1)
  let pack : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 3 → ℝ) × (Fin 2 → ℝ) :=
    fun w' ↦ (![w'.1 0, w'.1 1, w'.1 3], ![vFn w', u₀])
  have hpack_diff : DifferentiableAt ℝ pack w := by
    refine DifferentiableAt.prodMk ?_ ?_
    · rw [differentiableAt_pi]; intro i; fin_cases i
      · exact diffAt_fst4_c3 w 0
      · exact diffAt_fst4_c3 w 1
      · exact diffAt_fst4_c3 w 3
    · rw [differentiableAt_pi]; intro i; fin_cases i
      · exact hv_diff
      · exact differentiableAt_const u₀
  let f1 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ := fun w' ↦ w'.2 1 * vFn w'
  let f2 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ := fun w' ↦ w'.2 3 * u₀
  let f3 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ := fun w' ↦ F (pack w')
  have h1 : DifferentiableAt ℝ f1 w := (diffAt_snd4_c3 w 1).fun_mul hv_diff
  have h2 : DifferentiableAt ℝ f2 w := (diffAt_snd4_c3 w 3).fun_mul (differentiableAt_const u₀)
  have h3 : DifferentiableAt ℝ f3 w := by
    change DifferentiableAt ℝ (F ∘ pack) w
    exact hL.comp w hpack_diff
  have hH_diff : DifferentiableAt ℝ (case3CanHamiltonian L qDot u₀) w := (h1.fun_add h2).fun_sub h3
  have hinv_v : deriv (fun v' : ℝ ↦ L ![w.1 0, w.1 1, v'] (w.1 3, u₀)) v = w.2 1 := by
    simpa [v] using hinv (![w.1 0, w.1 1, w.1 3, u₀], w.2 1) hwW
  have hF3_pos : ∀ k : Fin 4, coordPosPartial k f3 w =
      (if k = 0 then deriv (fun φ' : ℝ ↦ L ![φ', w.1 1, v] (w.1 3, u₀)) (w.1 0)
       else if k = 1 then deriv (fun q' : ℝ ↦ L ![w.1 0, q', v] (w.1 3, u₀)) (w.1 1)
       else if k = 3 then deriv (fun x' : ℝ ↦ L ![w.1 0, w.1 1, v] (x', u₀)) (w.1 3)
       else 0) + w.2 1 * coordPosPartial k vFn w := fun k ↦ by
    have hw_upd : (Function.update w.1 k (w.1 k), w.2) = w :=
      Prod.ext (Function.update_eq_self k w.1) rfl
    have hcurve : HasDerivAt (fun s : ℝ ↦ (Function.update w.1 k s, w.2))
        (Pi.single k (1 : ℝ), (0 : Fin 4 → ℝ)) (w.1 k) :=
      (hasDerivAt_update w.1 k (w.1 k)).prodMk (hasDerivAt_const (w.1 k) w.2)
    have hdv : HasDerivAt (fun s : ℝ ↦ vFn (Function.update w.1 k s, w.2))
        (coordPosPartial k vFn w) (w.1 k) := by
      have hv_at : HasFDerivAt vFn (fderiv ℝ vFn w) (Function.update w.1 k (w.1 k), w.2) := by
        rw [hw_upd]; exact hv_diff.hasFDerivAt
      rw [coordPosPartial_eq_fderiv hv_diff k]; exact hv_at.comp_hasDerivAt (w.1 k) hcurve
    have hslice : HasDerivAt (fun s : ℝ ↦ pack (Function.update w.1 k s, w.2))
        (![if k = 0 then 1 else 0, if k = 1 then 1 else 0, if k = 3 then 1 else 0],
         ![coordPosPartial k vFn w, 0]) (w.1 k) := by
      refine HasDerivAt.prodMk ?_ ?_
      · rw [hasDerivAt_pi]; intro i; fin_cases i
        · by_cases hk : k = 0
          · subst hk; simp [hasDerivAt_id']
          · simp [hk, Function.update_of_ne (Ne.symm hk), hasDerivAt_const]
        · by_cases hk : k = 1
          · subst hk; simp [hasDerivAt_id']
          · simp [hk, Function.update_of_ne (Ne.symm hk), hasDerivAt_const]
        · by_cases hk : k = 3
          · subst hk; simp [hasDerivAt_id']
          · simp [hk, Function.update_of_ne (Ne.symm hk), hasDerivAt_const]
      · rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact hdv
        · exact hasDerivAt_const (w.1 k) u₀
    have hF' : HasFDerivAt F (fderiv ℝ F (pack w)) (pack (Function.update w.1 k (w.1 k), w.2)) := by
      rw [hw_upd]; exact hL.hasFDerivAt
    have hd := (hF'.comp_hasDerivAt (w.1 k) hslice).deriv
    change coordPosPartial k f3 w = _
    rw [coordPosPartial_apply]
    change deriv (F ∘ fun s ↦ pack (Function.update w.1 k s, w.2)) (w.1 k) = _
    rw [hd, fderiv_coupledL_c3 hL]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    change deriv (fun φ' ↦ L ![φ', w.1 1, v] (w.1 3, u₀)) (w.1 0) * (if k = 0 then 1 else 0) +
        deriv (fun q' ↦ L ![w.1 0, q', v] (w.1 3, u₀)) (w.1 1) * (if k = 1 then 1 else 0) +
        deriv (fun x' ↦ L ![w.1 0, w.1 1, v] (x', u₀)) (w.1 3) * (if k = 3 then 1 else 0) +
        deriv (fun v' ↦ L ![w.1 0, w.1 1, v'] (w.1 3, u₀)) v * coordPosPartial k vFn w +
        deriv (fun u' ↦ L ![w.1 0, w.1 1, v] (w.1 3, u')) u₀ * 0 = _
    rw [hinv_v]; fin_cases k <;> simp
  have hF3_vel : ∀ k : Fin 4, coordVelPartial k f3 w = w.2 1 * coordVelPartial k vFn w :=
    fun k ↦ by
      have hw_upd : (w.1, Function.update w.2 k (w.2 k)) = w :=
        Prod.ext rfl (Function.update_eq_self k w.2)
      have hcurve : HasDerivAt (fun s : ℝ ↦ (w.1, Function.update w.2 k s))
          ((0 : Fin 4 → ℝ), Pi.single k (1 : ℝ)) (w.2 k) :=
        (hasDerivAt_const (w.2 k) w.1).prodMk (hasDerivAt_update w.2 k (w.2 k))
      have hdv : HasDerivAt (fun s : ℝ ↦ vFn (w.1, Function.update w.2 k s))
          (coordVelPartial k vFn w) (w.2 k) := by
        have hv_at : HasFDerivAt vFn (fderiv ℝ vFn w) (w.1, Function.update w.2 k (w.2 k)) := by
          rw [hw_upd]; exact hv_diff.hasFDerivAt
        rw [coordVelPartial_eq_fderiv hv_diff k]; exact hv_at.comp_hasDerivAt (w.2 k) hcurve
      have hslice : HasDerivAt (fun s : ℝ ↦ pack (w.1, Function.update w.2 k s))
          ((0 : Fin 3 → ℝ), ![coordVelPartial k vFn w, 0]) (w.2 k) := by
        refine HasDerivAt.prodMk (hasDerivAt_const (w.2 k) ![w.1 0, w.1 1, w.1 3]) ?_
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact hdv
        · exact hasDerivAt_const (w.2 k) u₀
      have hF' :
          HasFDerivAt F (fderiv ℝ F (pack w)) (pack (w.1, Function.update w.2 k (w.2 k))) := by
        rw [hw_upd]; exact hL.hasFDerivAt
      have hd := (hF'.comp_hasDerivAt (w.2 k) hslice).deriv
      change coordVelPartial k f3 w = _
      rw [coordVelPartial_apply]
      change deriv (F ∘ fun s ↦ pack (w.1, Function.update w.2 k s)) (w.2 k) = _
      rw [hd, fderiv_coupledL_c3 hL]
      simp only [Pi.zero_apply, mul_zero, add_zero, zero_add, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      change deriv (fun v' ↦ L ![w.1 0, w.1 1, v'] (w.1 3, u₀)) v * coordVelPartial k vFn w = _
      rw [hinv_v]
  refine ⟨hH_diff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change coordPosPartial 0 (fun w' ↦ (f1 w' + f2 w') - f3 w') w = _
    rw [coordPosPartial_sub 0 (h1.fun_add h2) h3, coordPosPartial_add 0 h1 h2]
    dsimp only [f1, f2]
    rw [coordPosPartial_mul 0 (diffAt_snd4_c3 w 1) hv_diff,
      coordPosPartial_mul 0 (diffAt_snd4_c3 w 3) (differentiableAt_const u₀),
      coordPosPartial_coordVel, coordPosPartial_coordVel, coordPosPartial_const, hF3_pos 0]
    simp
  · change coordPosPartial 1 (fun w' ↦ (f1 w' + f2 w') - f3 w') w = _
    rw [coordPosPartial_sub 1 (h1.fun_add h2) h3, coordPosPartial_add 1 h1 h2]
    dsimp only [f1, f2]
    rw [coordPosPartial_mul 1 (diffAt_snd4_c3 w 1) hv_diff,
      coordPosPartial_mul 1 (diffAt_snd4_c3 w 3) (differentiableAt_const u₀),
      coordPosPartial_coordVel, coordPosPartial_coordVel, coordPosPartial_const, hF3_pos 1]
    simp
  · exact coordPosPartial_const4_c3 2 _ w fun s ↦ by
      simp [case3CanHamiltonian_apply, Function.update_of_ne]
  · change coordPosPartial 3 (fun w' ↦ (f1 w' + f2 w') - f3 w') w = _
    rw [coordPosPartial_sub 3 (h1.fun_add h2) h3, coordPosPartial_add 3 h1 h2]
    dsimp only [f1, f2]
    rw [coordPosPartial_mul 3 (diffAt_snd4_c3 w 1) hv_diff,
      coordPosPartial_mul 3 (diffAt_snd4_c3 w 3) (differentiableAt_const u₀),
      coordPosPartial_coordVel, coordPosPartial_coordVel, coordPosPartial_const, hF3_pos 3]
    simp
  · exact coordVelPartial_const4_c3 0 _ w fun s ↦ by
      simp [case3CanHamiltonian_apply, Function.update_of_ne]
  · change coordVelPartial 1 (fun w' ↦ (f1 w' + f2 w') - f3 w') w = v
    rw [coordVelPartial_sub 1 (h1.fun_add h2) h3, coordVelPartial_add 1 h1 h2]
    dsimp only [f1, f2]
    rw [coordVelPartial_mul 1 (diffAt_snd4_c3 w 1) hv_diff,
      coordVelPartial_mul 1 (diffAt_snd4_c3 w 3) (differentiableAt_const u₀),
      coordVelPartial_coordVel, coordVelPartial_coordVel, coordVelPartial_const, hF3_vel 1]
    simp; ring
  · exact coordVelPartial_const4_c3 2 _ w fun s ↦ by
      simp [case3CanHamiltonian_apply, Function.update_of_ne]
  · change coordVelPartial 3 (fun w' ↦ (f1 w' + f2 w') - f3 w') w = _
    rw [coordVelPartial_sub 3 (h1.fun_add h2) h3, coordVelPartial_add 3 h1 h2]
    dsimp only [f1, f2]
    rw [coordVelPartial_mul 3 (diffAt_snd4_c3 w 1) hv_diff,
      coordVelPartial_mul 3 (diffAt_snd4_c3 w 3) (differentiableAt_const u₀),
      coordVelPartial_coordVel, coordVelPartial_coordVel, coordVelPartial_const, hF3_vel 3]
    simp

/-- Symmetric Dirac--Bergmann consistency chain in Case 3 (Section 4.4, line 805): on the
primary constraint surface inside the chart $W$,
(1) $\{\Lambda, H_T\} = \dot{\phi} - q + \nu$ fixes $\nu = q - \dot{\phi}$;
(2) $\{\psi, H_T\} = \partial_\phi L - \dot{\lambda} - \mu - \sigma\{P_\phi, \mathcal{X}\}$
fixes $\mu$ in terms of $\sigma$;
(3) $\{\chi_x, H_T\} = \Theta_x - (\dot{\phi} - q + \nu)\partial_\phi \mathcal{X}$, which
reduces to $\Theta_x$ once $\dot{\Lambda} = 0$, generating the secondary constraint
$\Theta_x = (\partial_p \mathcal{X}) P_\phi + \theta_x \approx 0$ restricting $P_\phi$
whenever $\partial_p \mathcal{X} \neq 0$;
(4) $\{\Theta_x, H_{\mathrm{base}}\} = \{\Theta_x, H_{\mathrm{can}}\} + P_\phi\{\Theta_x, q\} +
\{\Theta_x, P_\phi\}q$, and on $\Theta_x = 0$ with $\dot{\Lambda} = 0$,
$\{\Theta_x, H_T\} = \{\Theta_x, H_{\mathrm{base}}\} + \sigma\{\Theta_x, \chi_x\}$, which
uniquely fixes $\sigma$ whenever $\{\Theta_x, \chi_x\} \neq 0$. -/
theorem case3_dirac_consistency_chain {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ}
    {Xcal : ℝ → ℝ → ℝ → ℝ → ℝ} {qDot : (Fin 4 → ℝ) → ℝ → ℝ} {u₀ : ℝ}
    {φDot lamDot μ ν σ : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ}
    {W : Set ((Fin 4 → ℝ) × ℝ)} {w : (Fin 4 → ℝ) × (Fin 4 → ℝ)}
    (hwC : w ∈ constraintSurface (case3PrimaryConstraints Xcal))
    (hW : IsOpen W) (hwW : (![w.1 0, w.1 1, w.1 3, u₀], w.2 1) ∈ W)
    (hqDot : ContDiffOn ℝ 1 (Function.uncurry qDot) W)
    (hinv : ∀ p ∈ W,
      deriv (fun v : ℝ ↦ L ![p.1 0, p.1 1, v] (p.1 2, p.1 3)) (qDot p.1 p.2) = p.2)
    (hL : DifferentiableAt ℝ
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L ![p.1 0, p.1 1, p.2 0] (p.1 2, p.2 1))
      (![w.1 0, w.1 1, w.1 3], ![qDot ![w.1 0, w.1 1, w.1 3, u₀] (w.2 1), u₀]))
    (hXcal : DifferentiableAt ℝ
      (fun p : ℝ × ℝ × ℝ × ℝ ↦ Xcal p.1 p.2.1 p.2.2.1 p.2.2.2)
      (w.2 1, w.1 1, w.1 3, w.1 0))
    (hφDot : DifferentiableAt ℝ φDot w) (hlamDot : DifferentiableAt ℝ lamDot w)
    (hμ : DifferentiableAt ℝ μ w) (hν : DifferentiableAt ℝ ν w) (hσ : DifferentiableAt ℝ σ w) :
    let v := qDot ![w.1 0, w.1 1, w.1 3, u₀] (w.2 1)
    let HT := case3TotalHamiltonian L Xcal qDot u₀ φDot lamDot μ ν σ
    let Θ := case3SecondaryConstraint L Xcal qDot u₀
    let Hcan := case3CanHamiltonian L qDot u₀
    let Hbase := case3BaseHamiltonian L qDot u₀
    phasePoissonBracket coupledLambdaConstraint HT w = φDot w - w.1 1 + ν w ∧
      phasePoissonBracket coupledPsiConstraint HT w =
        deriv (fun φ' : ℝ ↦ L ![φ', w.1 1, v] (w.1 3, u₀)) (w.1 0) - lamDot w - μ w -
          σ w * phasePoissonBracket (fun w' ↦ w'.2 0)
            (fun w' ↦ Xcal (w'.2 1) (w'.1 1) (w'.1 3) (w'.1 0)) w ∧
      phasePoissonBracket (case3ChiX Xcal) HT w =
        Θ w - (φDot w - w.1 1 + ν w) *
          deriv (fun φ' : ℝ ↦ Xcal (w.2 1) (w.1 1) (w.1 3) φ') (w.1 0) ∧
      phasePoissonBracket Θ Hbase w =
        phasePoissonBracket Θ Hcan w +
          w.2 0 * phasePoissonBracket Θ (fun w' ↦ w'.1 1) w +
          phasePoissonBracket Θ (fun w' ↦ w'.2 0) w * w.1 1 ∧
      phasePoissonBracket Θ HT w =
        phasePoissonBracket Θ Hbase w +
          (φDot w - w.1 1 + ν w) * phasePoissonBracket Θ coupledPsiConstraint w +
          σ w * phasePoissonBracket Θ (case3ChiX Xcal) w ∧
      (ν w = w.1 1 - φDot w → phasePoissonBracket Θ (case3ChiX Xcal) w ≠ 0 →
        (phasePoissonBracket Θ HT w = 0 ↔
          σ w = -phasePoissonBracket Θ Hbase w / phasePoissonBracket Θ (case3ChiX Xcal) w)) := by
  intro v HT Θ Hcan Hbase
  obtain ⟨hHcan_diff, hHcan_pos0, _, hHcan_pos2, _, hHcan_vel0, _, hHcan_vel2, _⟩ :=
    case3CanHamiltonian_partials hW hwW hqDot hinv hL
  have hPφq_diff : DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0 * w'.1 1) w :=
    (diffAt_snd4_c3 w 0).mul (diffAt_fst4_c3 w 1)
  have hHbase_diff : DifferentiableAt ℝ Hbase w := hHcan_diff.add hPφq_diff
  have hHbase_pos0 : coordPosPartial 0 Hbase w =
      -deriv (fun φ' : ℝ ↦ L ![φ', w.1 1, v] (w.1 3, u₀)) (w.1 0) := by
    change coordPosPartial 0 (fun w' ↦ Hcan w' + w'.2 0 * w'.1 1) w =
      -deriv (fun φ' : ℝ ↦ L ![φ', w.1 1,
        qDot ![w.1 0, w.1 1, w.1 3, u₀] (w.2 1)] (w.1 3, u₀)) (w.1 0)
    rw [coordPosPartial_add 0 hHcan_diff hPφq_diff, hHcan_pos0,
      coordPosPartial_mul 0 (diffAt_snd4_c3 w 0) (diffAt_fst4_c3 w 1),
      coordPosPartial_coordVel, coordPosPartial_coordPos]
    simp
  have hHbase_pos2 : coordPosPartial 2 Hbase w = 0 :=
    coordPosPartial_const4_c3 2 _ w fun s ↦ by
      simp [Hbase, case3BaseHamiltonian_apply, case3CanHamiltonian_apply, Function.update_of_ne]
  have hHbase_vel2 : coordVelPartial 2 Hbase w = 0 :=
    coordVelPartial_const4_c3 2 _ w fun s ↦ by
      simp [Hbase, case3BaseHamiltonian_apply, case3CanHamiltonian_apply, Function.update_of_ne]
  have hXcal_comp : DifferentiableAt ℝ
      (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ Xcal (w'.2 1) (w'.1 1) (w'.1 3) (w'.1 0)) w := by
    change DifferentiableAt ℝ
      ((fun p : ℝ × ℝ × ℝ × ℝ ↦ Xcal p.1 p.2.1 p.2.2.1 p.2.2.2) ∘
        fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ (w'.2 1, w'.1 1, w'.1 3, w'.1 0)) w
    exact hXcal.comp w ((diffAt_snd4_c3 w 1).prodMk
      ((diffAt_fst4_c3 w 1).prodMk ((diffAt_fst4_c3 w 3).prodMk (diffAt_fst4_c3 w 0))))
  have hχ_diff : DifferentiableAt ℝ (case3ChiX Xcal) w :=
    (diffAt_snd4_c3 w 3).sub hXcal_comp
  let mult : Fin 3 → (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ :=
    ![fun w' ↦ lamDot w' + μ w', fun w' ↦ φDot w' - w'.1 1 + ν w', σ]
  have hmult_diff : ∀ s : Fin 3, DifferentiableAt ℝ (mult s) w := fun s ↦ by
    fin_cases s
    · exact hlamDot.add hμ
    · exact (hφDot.sub (diffAt_fst4_c3 w 1)).add hν
    · exact hσ
  have hψ_diff : ∀ s : Fin 3, DifferentiableAt ℝ (case3PrimaryConstraints Xcal s) w := fun s ↦ by
    fin_cases s
    · exact diffAt_snd4_c3 w 2
    · exact (diffAt_snd4_c3 w 0).sub (diffAt_fst4_c3 w 2)
    · exact hχ_diff
  have hchi_pos2 : coordPosPartial 2 (case3ChiX Xcal) w = 0 :=
    coordPosPartial_const4_c3 2 _ w fun s ↦ by
      simp [case3ChiX_apply, Function.update_of_ne]
  have hchi_vel2 : coordVelPartial 2 (case3ChiX Xcal) w = 0 :=
    coordVelPartial_const4_c3 2 _ w fun s ↦ by
      simp [case3ChiX_apply, Function.update_of_ne]
  have hchi_pos0 : coordPosPartial 0 (case3ChiX Xcal) w =
      -deriv (fun φ' : ℝ ↦ Xcal (w.2 1) (w.1 1) (w.1 3) φ') (w.1 0) := by
    rw [coordPosPartial_apply]
    have heq : (fun s : ℝ ↦ case3ChiX Xcal (Function.update w.1 0 s, w.2)) =
        fun s ↦ w.2 3 - Xcal (w.2 1) (w.1 1) (w.1 3) s := funext fun s ↦ by
      simp [case3ChiX_apply, Function.update_of_ne]
    rw [heq, deriv_const_sub]
  have hbr_Lam_psi : phasePoissonBracket coupledLambdaConstraint coupledPsiConstraint w = 1 := by
    rw [bracket_coupledLambda_c3]
    change -coordPosPartial 2 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0 - w'.1 2) w = 1
    rw [coordPosPartial_sub 2 (diffAt_snd4_c3 w 0) (diffAt_fst4_c3 w 2),
      coordPosPartial_coordVel, coordPosPartial_coordPos]
    norm_num
  have hbr_Lam_chi : phasePoissonBracket coupledLambdaConstraint (case3ChiX Xcal) w = 0 := by
    rw [bracket_coupledLambda_c3, hchi_pos2, neg_zero]
  have hbr_psi_chi : phasePoissonBracket coupledPsiConstraint (case3ChiX Xcal) w =
      deriv (fun φ' : ℝ ↦ Xcal (w.2 1) (w.1 1) (w.1 3) φ') (w.1 0) := by
    rw [bracket_coupledPsi_c3, hchi_pos0, hchi_vel2]; ring
  have hbr_Pφ_Xcal : phasePoissonBracket (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0)
      (fun w' ↦ Xcal (w'.2 1) (w'.1 1) (w'.1 3) (w'.1 0)) w =
      -deriv (fun φ' : ℝ ↦ Xcal (w.2 1) (w.1 1) (w.1 3) φ') (w.1 0) := by
    rw [phasePoissonBracket_def, Fin.sum_univ_four]
    have h00 : coordPosPartial 0 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0) w = 0 :=
      coordPosPartial_coordVel 0 0 w
    have h01 : coordPosPartial 1 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0) w = 0 :=
      coordPosPartial_coordVel 1 0 w
    have h02 : coordPosPartial 2 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0) w = 0 :=
      coordPosPartial_coordVel 2 0 w
    have h03 : coordPosPartial 3 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0) w = 0 :=
      coordPosPartial_coordVel 3 0 w
    have hv0 : coordVelPartial 0 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0) w = 1 := by
      rw [coordVelPartial_coordVel]; simp
    have hv1 : coordVelPartial 1 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0) w = 0 := by
      rw [coordVelPartial_coordVel]; simp
    have hv2 : coordVelPartial 2 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0) w = 0 := by
      rw [coordVelPartial_coordVel]; simp
    have hv3 : coordVelPartial 3 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0) w = 0 := by
      rw [coordVelPartial_coordVel]; simp
    rw [h00, h01, h02, h03, hv0, hv1, hv2, hv3]
    have hp0 : coordPosPartial 0 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
          Xcal (w'.2 1) (w'.1 1) (w'.1 3) (w'.1 0)) w =
        deriv (fun φ' : ℝ ↦ Xcal (w.2 1) (w.1 1) (w.1 3) φ') (w.1 0) := by
      rw [coordPosPartial_apply]
      have heq : (fun s : ℝ ↦ Xcal (w.2 1) (Function.update w.1 0 s 1)
            (Function.update w.1 0 s 3) (Function.update w.1 0 s 0)) =
          fun s ↦ Xcal (w.2 1) (w.1 1) (w.1 3) s := funext fun s ↦ by
        simp [Function.update_of_ne]
      rw [heq]
    rw [hp0]; ring
  have hbr_chi_Pφq :
      phasePoissonBracket (case3ChiX Xcal)
        (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0 * w'.1 1) w =
        w.2 0 * deriv (fun p' : ℝ ↦ Xcal p' (w.1 1) (w.1 3) (w.1 0)) (w.2 1) -
          w.1 1 * deriv (fun φ' : ℝ ↦ Xcal (w.2 1) (w.1 1) (w.1 3) φ') (w.1 0) := by
    rw [phasePoissonBracket_mul_right (case3ChiX Xcal) (diffAt_snd4_c3 w 0) (diffAt_fst4_c3 w 1)]
    have h1 : phasePoissonBracket (case3ChiX Xcal) (fun w' ↦ w'.2 0) w =
        -deriv (fun φ' : ℝ ↦ Xcal (w.2 1) (w.1 1) (w.1 3) φ') (w.1 0) := by
      rw [phasePoissonBracket_swap, phasePoissonBracket_def, Fin.sum_univ_four]
      simp
    have h2 : phasePoissonBracket (case3ChiX Xcal) (fun w' ↦ w'.1 1) w =
        deriv (fun p' : ℝ ↦ Xcal p' (w.1 1) (w.1 3) (w.1 0)) (w.2 1) := by
      rw [phasePoissonBracket_swap, phasePoissonBracket_def, Fin.sum_univ_four]
      have hp0 :
          coordPosPartial (0 : Fin 4) (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 1) w = 0 := by
        rw [coordPosPartial_coordPos]; simp
      have hp1 :
          coordPosPartial (1 : Fin 4) (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 1) w = 1 := by
        rw [coordPosPartial_coordPos]; simp
      have hp2 :
          coordPosPartial (2 : Fin 4) (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 1) w = 0 := by
        rw [coordPosPartial_coordPos]; simp
      have hp3 :
          coordPosPartial (3 : Fin 4) (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 1) w = 0 := by
        rw [coordPosPartial_coordPos]; simp
      have hv0 : coordVelPartial (0 : Fin 4) (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 1) w = 0 :=
        coordVelPartial_coordPos 0 1 w
      have hv1 : coordVelPartial (1 : Fin 4) (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 1) w = 0 :=
        coordVelPartial_coordPos 1 1 w
      have hv2 : coordVelPartial (2 : Fin 4) (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 1) w = 0 :=
        coordVelPartial_coordPos 2 1 w
      have hv3 : coordVelPartial (3 : Fin 4) (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 1) w = 0 :=
        coordVelPartial_coordPos 3 1 w
      have hc_vel1 : coordVelPartial 1 (case3ChiX Xcal) w =
          -deriv (fun p' : ℝ ↦ Xcal p' (w.1 1) (w.1 3) (w.1 0)) (w.2 1) := by
        rw [coordVelPartial_apply]
        have heq : (fun s : ℝ ↦ case3ChiX Xcal (w.1, Function.update w.2 1 s)) =
            fun s ↦ w.2 3 - Xcal s (w.1 1) (w.1 3) (w.1 0) := funext fun s ↦ by
          simp [case3ChiX_apply, Function.update_of_ne]
        rw [heq, deriv_const_sub]
      rw [hp0, hp1, hp2, hp3, hv0, hv1, hv2, hv3, hc_vel1]; ring
    rw [h1, h2]; ring
  have hΘ_pos2 : coordPosPartial 2 Θ w = 0 :=
    coordPosPartial_const4_c3 2 _ w fun s ↦ by
      have hid := case3Theta_indep_Pphi_lam L Xcal qDot u₀ w (w.2 0) s (w.2 2)
      simp only [Function.update_eq_self] at hid
      dsimp only [Θ]
      rw [case3SecondaryConstraint_apply, case3SecondaryConstraint_apply, hid]
      simp only [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2)]
  have hbr_Lam : phasePoissonBracket coupledLambdaConstraint HT w = φDot w - w.1 1 + ν w := by
    change phasePoissonBracket (case3PrimaryConstraints Xcal 0)
      (diracTotalHamiltonian Hbase mult (case3PrimaryConstraints Xcal)) w = _
    rw [phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface
        hwC hHbase_diff hmult_diff hψ_diff 0, Fin.sum_univ_three]
    have h00 : diracBracketMatrix (case3PrimaryConstraints Xcal) w 0 0 = 0 := by
      rw [diracBracketMatrix_apply, phasePoissonBracket_self]
    have h01 : diracBracketMatrix (case3PrimaryConstraints Xcal) w 0 1 = 1 := hbr_Lam_psi
    have h02 : diracBracketMatrix (case3PrimaryConstraints Xcal) w 0 2 = 0 := hbr_Lam_chi
    change phasePoissonBracket coupledLambdaConstraint Hbase w +
      (diracBracketMatrix (case3PrimaryConstraints Xcal) w 0 0 * mult 0 w +
        diracBracketMatrix (case3PrimaryConstraints Xcal) w 0 1 * mult 1 w +
        diracBracketMatrix (case3PrimaryConstraints Xcal) w 0 2 * mult 2 w) = _
    rw [h00, h01, h02, bracket_coupledLambda_c3, hHbase_pos2]
    simp [mult]
  have hbr_psi : phasePoissonBracket coupledPsiConstraint HT w =
      deriv (fun φ' : ℝ ↦ L ![φ', w.1 1, v] (w.1 3, u₀)) (w.1 0) - lamDot w - μ w -
        σ w * phasePoissonBracket (fun w' ↦ w'.2 0)
          (fun w' ↦ Xcal (w'.2 1) (w'.1 1) (w'.1 3) (w'.1 0)) w := by
    change phasePoissonBracket (case3PrimaryConstraints Xcal 1)
      (diracTotalHamiltonian Hbase mult (case3PrimaryConstraints Xcal)) w = _
    rw [phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface
        hwC hHbase_diff hmult_diff hψ_diff 1, Fin.sum_univ_three]
    have h10 : diracBracketMatrix (case3PrimaryConstraints Xcal) w 1 0 = -1 := by
      rw [diracBracketMatrix_apply]
      change phasePoissonBracket coupledPsiConstraint coupledLambdaConstraint w = -1
      rw [phasePoissonBracket_swap, hbr_Lam_psi]
    have h11 : diracBracketMatrix (case3PrimaryConstraints Xcal) w 1 1 = 0 := by
      rw [diracBracketMatrix_apply, phasePoissonBracket_self]
    have h12 : diracBracketMatrix (case3PrimaryConstraints Xcal) w 1 2 =
        deriv (fun φ' : ℝ ↦ Xcal (w.2 1) (w.1 1) (w.1 3) φ') (w.1 0) := hbr_psi_chi
    change phasePoissonBracket coupledPsiConstraint Hbase w +
      (diracBracketMatrix (case3PrimaryConstraints Xcal) w 1 0 * mult 0 w +
        diracBracketMatrix (case3PrimaryConstraints Xcal) w 1 1 * mult 1 w +
        diracBracketMatrix (case3PrimaryConstraints Xcal) w 1 2 * mult 2 w) = _
    rw [h10, h11, h12, bracket_coupledPsi_c3, hHbase_pos0, hHbase_vel2, hbr_Pφ_Xcal]
    have hm2 : mult 2 w = σ w := rfl
    rw [hm2]; simp only [mult, Matrix.cons_val_zero, zero_mul, add_zero]; ring
  have hbr_chi : phasePoissonBracket (case3ChiX Xcal) HT w =
      Θ w - (φDot w - w.1 1 + ν w) *
        deriv (fun φ' : ℝ ↦ Xcal (w.2 1) (w.1 1) (w.1 3) φ') (w.1 0) := by
    change phasePoissonBracket (case3PrimaryConstraints Xcal 2)
      (diracTotalHamiltonian Hbase mult (case3PrimaryConstraints Xcal)) w = _
    rw [phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface
        hwC hHbase_diff hmult_diff hψ_diff 2, Fin.sum_univ_three]
    have h20 : diracBracketMatrix (case3PrimaryConstraints Xcal) w 2 0 = 0 := by
      rw [diracBracketMatrix_apply]
      change phasePoissonBracket (case3ChiX Xcal) coupledLambdaConstraint w = 0
      rw [phasePoissonBracket_swap, hbr_Lam_chi, neg_zero]
    have h21 : diracBracketMatrix (case3PrimaryConstraints Xcal) w 2 1 =
        -deriv (fun φ' : ℝ ↦ Xcal (w.2 1) (w.1 1) (w.1 3) φ') (w.1 0) := by
      rw [diracBracketMatrix_apply]
      change phasePoissonBracket (case3ChiX Xcal) coupledPsiConstraint w = _
      rw [phasePoissonBracket_swap, hbr_psi_chi]
    have h22 : diracBracketMatrix (case3PrimaryConstraints Xcal) w 2 2 = 0 := by
      rw [diracBracketMatrix_apply, phasePoissonBracket_self]
    have hchi_Hbase : phasePoissonBracket (case3ChiX Xcal) Hbase w = Θ w := by
      change phasePoissonBracket (case3ChiX Xcal) (fun w' ↦ Hcan w' + w'.2 0 * w'.1 1) w = _
      rw [phasePoissonBracket_add_right (case3ChiX Xcal) hHcan_diff hPφq_diff, hbr_chi_Pφq]
      dsimp only [Θ]
      rw [case3SecondaryConstraint_apply, case3Theta_def]; ring
    change phasePoissonBracket (case3ChiX Xcal) Hbase w +
      (diracBracketMatrix (case3PrimaryConstraints Xcal) w 2 0 * mult 0 w +
        diracBracketMatrix (case3PrimaryConstraints Xcal) w 2 1 * mult 1 w +
        diracBracketMatrix (case3PrimaryConstraints Xcal) w 2 2 * mult 2 w) = _
    rw [h20, h21, h22, hchi_Hbase]
    simp only [mult, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, add_zero, zero_add]; ring
  have hΘ_Hbase : phasePoissonBracket Θ Hbase w =
      phasePoissonBracket Θ Hcan w +
        w.2 0 * phasePoissonBracket Θ (fun w' ↦ w'.1 1) w +
        phasePoissonBracket Θ (fun w' ↦ w'.2 0) w * w.1 1 := by
    change phasePoissonBracket Θ (fun w' ↦ Hcan w' + w'.2 0 * w'.1 1) w = _
    rw [phasePoissonBracket_add_right Θ hHcan_diff hPφq_diff,
      phasePoissonBracket_mul_right Θ (diffAt_snd4_c3 w 0) (diffAt_fst4_c3 w 1)]
    ring
  have hΘ_HT : phasePoissonBracket Θ HT w =
      phasePoissonBracket Θ Hbase w +
        (φDot w - w.1 1 + ν w) * phasePoissonBracket Θ coupledPsiConstraint w +
        σ w * phasePoissonBracket Θ (case3ChiX Xcal) w := by
    change phasePoissonBracket Θ
      (diracTotalHamiltonian Hbase mult (case3PrimaryConstraints Xcal)) w = _
    have htot : diracTotalHamiltonian Hbase mult (case3PrimaryConstraints Xcal) =
        fun w' ↦ Hbase w' + ∑ s : Fin 3, mult s w' * case3PrimaryConstraints Xcal s w' := rfl
    rw [htot, phasePoissonBracket_add_right Θ hHbase_diff
        (DifferentiableAt.fun_sum fun s _ ↦ (hmult_diff s).fun_mul (hψ_diff s)),
      phasePoissonBracket_finset_sum_right Finset.univ Θ
        (G := fun s w' ↦ mult s w' * case3PrimaryConstraints Xcal s w')
        fun s _ ↦ (hmult_diff s).fun_mul (hψ_diff s),
      Fin.sum_univ_three]
    have hs0 := phasePoissonBracket_mul_of_weakEqOn_zero (F := Θ) hwC
      (fun w' hw' ↦ mem_constraintSurface.mp hw' 0) (hψ_diff 0) (hmult_diff 0)
    have hs1 := phasePoissonBracket_mul_of_weakEqOn_zero (F := Θ) hwC
      (fun w' hw' ↦ mem_constraintSurface.mp hw' 1) (hψ_diff 1) (hmult_diff 1)
    have hs2 := phasePoissonBracket_mul_of_weakEqOn_zero (F := Θ) hwC
      (fun w' hw' ↦ mem_constraintSurface.mp hw' 2) (hψ_diff 2) (hmult_diff 2)
    have hΘ_Lam : phasePoissonBracket Θ (case3PrimaryConstraints Xcal 0) w = 0 := by
      change phasePoissonBracket Θ coupledLambdaConstraint w = 0
      rw [phasePoissonBracket_swap, bracket_coupledLambda_c3, hΘ_pos2, neg_zero, neg_zero]
    rw [hs0, hs1, hs2, hΘ_Lam, zero_mul, zero_add]
    change phasePoissonBracket Θ Hbase w +
      (phasePoissonBracket Θ coupledPsiConstraint w * (φDot w - w.1 1 + ν w) +
        phasePoissonBracket Θ (case3ChiX Xcal) w * σ w) = _
    ring
  refine ⟨hbr_Lam, hbr_psi, hbr_chi, hΘ_Hbase, hΘ_HT, fun hν_eq hσ_ne ↦ ?_⟩
  have hzero : φDot w - w.1 1 + (w.1 1 - φDot w) = 0 := by ring
  rw [hΘ_HT, hν_eq, hzero, zero_mul, add_zero]
  field_simp [hσ_ne]
  constructor <;> intro h <;> linarith

/-- Determinant of the $4 \times 4$ Dirac bracket matrix for $(\Lambda, \psi, \chi_x, \Theta_x)$
in Case 3 (Section 4.4, line 805): $\det D_4(w) = \{\chi_x, \Theta_x\}(w)^2$, which is non-zero
whenever $\{\Theta_x, \chi_x\}(w) \neq 0$ (all four constraints second-class). -/
theorem det_diracBracketMatrix_case3AllConstraints (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Xcal : ℝ → ℝ → ℝ → ℝ → ℝ) (qDot : (Fin 4 → ℝ) → ℝ → ℝ) (u₀ : ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    (diracBracketMatrix (case3AllConstraints L Xcal qDot u₀) w).det =
      (phasePoissonBracket (case3ChiX Xcal) (case3SecondaryConstraint L Xcal qDot u₀) w) ^ 2 := by
  let ψ4 := case3AllConstraints L Xcal qDot u₀
  let D := diracBracketMatrix ψ4 w
  let Θ := case3SecondaryConstraint L Xcal qDot u₀
  have hχ_pos2 : coordPosPartial 2 (case3ChiX Xcal) w = 0 :=
    coordPosPartial_const4_c3 2 _ w fun s ↦ by simp [case3ChiX_apply, Function.update_of_ne]
  have hΘ_pos2 : coordPosPartial 2 Θ w = 0 :=
    coordPosPartial_const4_c3 2 _ w fun s ↦ by
      have hid := case3Theta_indep_Pphi_lam L Xcal qDot u₀ w (w.2 0) s (w.2 2)
      simp only [Function.update_eq_self] at hid
      dsimp only [Θ]
      rw [case3SecondaryConstraint_apply, case3SecondaryConstraint_apply, hid]
      simp only [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2)]
  have h00 : D 0 0 = 0 := by dsimp only [D]; rw [diracBracketMatrix_apply, phasePoissonBracket_self]
  have h01 : D 0 1 = 1 := by
    dsimp only [D]; rw [diracBracketMatrix_apply]
    change phasePoissonBracket coupledLambdaConstraint coupledPsiConstraint w = 1
    rw [bracket_coupledLambda_c3]
    change -coordPosPartial 2 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0 - w'.1 2) w = 1
    rw [coordPosPartial_sub 2 (diffAt_snd4_c3 w 0) (diffAt_fst4_c3 w 2),
      coordPosPartial_coordVel, coordPosPartial_coordPos]
    norm_num
  have h02 : D 0 2 = 0 := by
    dsimp only [D]; rw [diracBracketMatrix_apply]
    change phasePoissonBracket coupledLambdaConstraint (case3ChiX Xcal) w = 0
    rw [bracket_coupledLambda_c3, hχ_pos2, neg_zero]
  have h03 : D 0 3 = 0 := by
    dsimp only [D]; rw [diracBracketMatrix_apply]
    change phasePoissonBracket coupledLambdaConstraint Θ w = 0
    rw [bracket_coupledLambda_c3, hΘ_pos2, neg_zero]
  have h10 : D 1 0 = -1 := by
    dsimp only [D]; rw [diracBracketMatrix_apply, phasePoissonBracket_swap]
    change -D 0 1 = -1; rw [h01]
  have h20 : D 2 0 = 0 := by
    dsimp only [D]; rw [diracBracketMatrix_apply, phasePoissonBracket_swap]
    change -D 0 2 = 0; rw [h02, neg_zero]
  have h30 : D 3 0 = 0 := by
    dsimp only [D]; rw [diracBracketMatrix_apply, phasePoissonBracket_swap]
    change -D 0 3 = 0; rw [h03, neg_zero]
  have h22 : D 2 2 = 0 := by dsimp only [D]; rw [diracBracketMatrix_apply, phasePoissonBracket_self]
  have h33 : D 3 3 = 0 := by dsimp only [D]; rw [diracBracketMatrix_apply, phasePoissonBracket_self]
  have h32 : D 3 2 = -D 2 3 := by
    dsimp only [D]
    rw [diracBracketMatrix_apply, diracBracketMatrix_apply, phasePoissonBracket_swap]
  change D.det = (D 2 3) ^ 2
  rw [Matrix.det_succ_row_zero D, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, h00, zero_mul, Fin.val_one, pow_one, neg_mul,
    h01, mul_one, Fin.val_two, h02, show (3 : Fin 4).val = 3 from rfl, h03, zero_add]
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl]
  have s0 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have s2 : (1 : Fin 4).succAbove 2 = 3 := rfl
  rw [s0, s1, s2, h10, h20, h30, h22, h33, h32]
  ring

end Case3

end Papers.arxiv_2211_14319
