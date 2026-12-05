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

public import Papers.arxiv_2211_14319.DegenerateCoupledAnalysis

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
# Degenerate Coupled Second-Order Lagrangians: Case 2

Formalization under standard Lean axioms of Section 4.4, Case 2 (`\label{sec:degcouple}`,
lines 707–730 and 743–803, Eqs. `\eqref{eq:const}` and `\eqref{eq:lambdaconst}`) of Eleonora
Svanberg's thesis *Theories with higher-order time derivatives and the Ostrogradsky ghost*
(`arXiv:2211.14319v1`). Classification, Case 0, and Case 1 ($\mathbf{K} = 0$) are formalized in
`Papers.arxiv-2211.14319.DegenerateCoupledAnalysis`; Case 3 ($\partial_{\dot{q}} p \neq 0$) and
the concrete ghost-free coupled benchmark witness are formalized in
`Papers.arxiv-2211.14319.DegenerateCoupledCase3`.

The module covers:
1. **Local inversion & Schur-complement constancy ($\partial_{\dot{x}} p_x \neq 0$, $\det
   \mathbf{K} = 0$)**: local $C^r$ inversion $\dot{x}(p_x, \dot{q}; q, x, \phi)$, the algebraic
   diagonal-ratio identity from $\det \mathbf{K} = 0$, Schur-complement constancy
   $\partial_{\dot{q}} \mathcal{P} = 0$ and $\dot{q}$-independence of the partial Legendre
   transform, yielding the primary constraint $\chi_p = p - \mathcal{P} \approx 0$.
2. **Dirac--Bergmann consistency chain**: consistency of $(\Lambda, \psi, \chi_p)$ under
   $H_T = H_{\mathrm{can}} + P_\phi q + (\dot{\lambda} + \mu)\Lambda + (\dot{\phi} - q + \nu)\psi
   + \sigma\chi_p$, generating the secondary constraint $\Theta = P_\phi - \theta \approx 0$
   restricting $P_\phi$, fixing the multipliers $(\mu, \nu, \sigma)$, and proving that the
   $4 \times 4$ Dirac bracket matrix determinant equals $\{\chi_p, \Theta\}^2$.

## Main declarations

- `exists_local_case2_xDot_inverse`, `case2_diag_ratio_identity`, `case2_schur_constancy`,
  `case2_schur_constancy_on_interval`, `case2_partialLegendre_indep_qDot`, `case2ChiP`,
  `case2PrimaryConstraints`, `case2CanHamiltonian`, `case2BaseHamiltonian`,
  `case2TotalHamiltonian`, `case2TotalHamiltonian_eq_legendre`, `case2Theta`,
  `case2SecondaryConstraint`, `case2AllConstraints`, `case2Theta_indep_Pphi_lam`,
  `case2CanHamiltonian_partials`, `case2_dirac_consistency_chain`,
  `det_diracBracketMatrix_case2AllConstraints`.

## Source correspondence

Corresponds to `text.tex`, Section 4.4 (`\label{sec:degcouple}`,
lines 707–803):
- Lines 708–730 (`\label{eq:const}`): `exists_local_case2_xDot_inverse`,
  `case2_diag_ratio_identity`, `case2_schur_constancy`, `case2_schur_constancy_on_interval`,
  `case2_partialLegendre_indep_qDot`, `case2ChiP`.
- Lines 743–803 (`\label{eq:lambdaconst}`): `case2PrimaryConstraints`, `case2CanHamiltonian`,
  `case2BaseHamiltonian`, `case2TotalHamiltonian`, `case2TotalHamiltonian_eq_legendre`,
  `case2Theta`, `case2SecondaryConstraint`, `case2AllConstraints`, `case2Theta_indep_Pphi_lam`,
  `case2CanHamiltonian_partials`, `case2_dirac_consistency_chain`,
  `det_diracBracketMatrix_case2AllConstraints`.

- Note on Eqs. (77a)–(78): in Section 4.4, the Poisson bracket
  $\{p - \mathcal{P}, H + P_\phi q\}$ omits the term
  $-q\,\{\mathcal{P}, P_\phi\} = -q\,\partial_\phi \mathcal{P}$ coming from
  $\{-\mathcal{P}, P_\phi q\}$ whenever $\partial_\phi \mathcal{P} \neq 0$ and $q \neq 0$;
  `case2Theta` and `case2_dirac_consistency_chain` retain this exact
  $-q\,\partial_\phi \mathcal{P}$ contribution (see `README.md`).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology
open Dynamics

namespace Papers.arxiv_2211_14319

/-! ### Private Calculus Helpers -/

private lemma diffAt_fst4_c23 (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (i : Fin 4) :
    DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 i) w :=
  (differentiableAt_pi.mp (differentiableAt_fst (𝕜 := ℝ))) i

private lemma diffAt_snd4_c23 (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (i : Fin 4) :
    DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 i) w :=
  (differentiableAt_pi.mp (differentiableAt_snd (𝕜 := ℝ))) i

private lemma coordPosPartial_const4_c23 (i : Fin 4) (F : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ))
    (h : ∀ s : ℝ, F (Function.update w.1 i s, w.2) = F w) :
    coordPosPartial i F w = 0 := by
  rw [coordPosPartial_apply, funext h, deriv_const]

private lemma coordVelPartial_const4_c23 (i : Fin 4) (F : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ))
    (h : ∀ s : ℝ, F (w.1, Function.update w.2 i s) = F w) :
    coordVelPartial i F w = 0 := by
  rw [coordVelPartial_apply, funext h, deriv_const]

private lemma bracket_coupledLambda_c23 (G : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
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

private lemma bracket_coupledPsi_c23 (G : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    phasePoissonBracket coupledPsiConstraint G w =
      -coordPosPartial 0 G w - coordVelPartial 2 G w := by
  have hd : DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0) w :=
    diffAt_snd4_c23 w 0
  have hd' : DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 2) w :=
    diffAt_fst4_c23 w 2
  have hsub : coupledPsiConstraint = fun w' ↦ w'.2 0 - w'.1 2 := rfl
  rw [hsub, phasePoissonBracket_sub_left hd hd', phasePoissonBracket_def, phasePoissonBracket_def,
    Fin.sum_univ_four, Fin.sum_univ_four]
  simp

private lemma fderiv_coupledL_c23 {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ}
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

/-! ### Section 4.4, Case 2: $\partial_{\dot{x}} p_x \neq 0$, $\det \mathbf{K} = 0$ -/

section Case2

/-- Local single-velocity inversion in Case 2 (Section 4.4, lines 708–712): when
$L \in C^{r+1}$ ($1 \le r$) near $(\phi_0, q_0, v_0, x_0, u_0)$ and
$K_{11} = \partial_{\dot{x}} p_x \neq 0$, there exist an open neighborhood
$W \subseteq \mathbb{R}^4 \times \mathbb{R}$ of $((\phi_0, q_0, v_0, x_0), p_{x,0})$ and a $C^r$
map `xDot : (Fin 4 → ℝ) → ℝ → ℝ` locally solving $\partial_{\dot{x}} L(\phi, q, v; x,
\dot{x}) = p_x$. -/
theorem exists_local_case2_xDot_inverse {r : ℕ} (hr : 1 ≤ r)
    {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ} {φ₀ q₀ v₀ x₀ u₀ : ℝ}
    (hL : ContDiffAt ℝ (r + 1)
      (fun j : Fin 5 → ℝ ↦ L ![j 0, j 1, j 2] (j 3, j 4)) ![φ₀, q₀, v₀, x₀, u₀])
    (hK11 : coupledKineticMatrix L φ₀ q₀ v₀ x₀ u₀ 1 1 ≠ 0) :
    ∃ (W : Set ((Fin 4 → ℝ) × ℝ)) (xDot : (Fin 4 → ℝ) → ℝ → ℝ),
      IsOpen W ∧
      (![φ₀, q₀, v₀, x₀], deriv (fun u : ℝ ↦ L ![φ₀, q₀, v₀] (x₀, u)) u₀) ∈ W ∧
      ContDiffOn ℝ r (Function.uncurry xDot) W ∧
      (∀ p ∈ W,
        deriv (fun u : ℝ ↦ L ![p.1 0, p.1 1, p.1 2] (p.1 3, u)) (xDot p.1 p.2) = p.2) ∧
      xDot ![φ₀, q₀, v₀, x₀] (deriv (fun u : ℝ ↦ L ![φ₀, q₀, v₀] (x₀, u)) u₀) = u₀ := by
  let L_x : (Fin 5 → ℝ) → ℝ := fun j ↦ L ![j 0, j 1, j 2] (j 3, j 4)
  let Q₀ : Fin 4 → ℝ := ![φ₀, q₀, v₀, x₀]
  have hsnoc : Fin.snoc Q₀ u₀ = ![φ₀, q₀, v₀, x₀, u₀] := by
    ext i; fin_cases i <;> rfl
  have hL_pt : ContDiffAt ℝ (r + 1) L_x (Fin.snoc Q₀ u₀) := by rwa [hsnoc]
  have hjet_eq : ∀ (Q : Fin 4 → ℝ) (u : ℝ),
      scalarJetPartial L_x (Fin.snoc Q u) (Fin.last 4) =
        deriv (fun s : ℝ ↦ L ![Q 0, Q 1, Q 2] (Q 3, s)) u := fun Q u ↦ by
    rw [scalarJetPartial_apply, Fin.snoc_last]
    have hfun : (fun s : ℝ ↦ L_x (Function.update (Fin.snoc Q u) (Fin.last 4) s)) =
        fun s : ℝ ↦ L ![Q 0, Q 1, Q 2] (Q 3, s) := funext fun s ↦ by
      let u5 : Fin 5 → ℝ := Function.update (Fin.snoc Q u) (Fin.last 4) s
      change L ![u5 0, u5 1, u5 2] (u5 3, u5 4) = _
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
  have hderiv : deriv (fun u : ℝ ↦ scalarJetPartial L_x (Fin.snoc Q₀ u) (Fin.last 4)) u₀ ≠ 0 := by
    have hfun : (fun u : ℝ ↦ scalarJetPartial L_x (Fin.snoc Q₀ u) (Fin.last 4)) =
        fun u : ℝ ↦ deriv (fun s : ℝ ↦ L ![φ₀, q₀, v₀] (x₀, s)) u := funext fun u ↦ by
      rw [hjet_eq Q₀ u]; rfl
    rw [hfun, ← (coupledKineticMatrix_entries L φ₀ q₀ v₀ x₀ u₀).2.2.2]
    exact hK11
  obtain ⟨W, xDot, hW, hp₀_W, hxDot_cd, hxDot_inv, hxDot_base⟩ :=
    exists_local_scalarOstrogradskyInverse_of_deriv_ne_zero (m := 3) hr hL_pt hderiv
  refine ⟨W, xDot, hW, ?_, hxDot_cd, fun p hp ↦ ?_, ?_⟩
  · rw [hjet_eq Q₀ u₀] at hp₀_W; exact hp₀_W
  · have h := hxDot_inv p hp
    rw [show Fin.last (3 + 1) = Fin.last 4 from rfl, hjet_eq p.1 (xDot p.1 p.2)] at h
    exact h
  · rw [hjet_eq Q₀ u₀] at hxDot_base; exact hxDot_base

/-- Algebraic kinetic-matrix relation Eq. (718): when $L$ is $C^2$, $\det \mathbf{K} = 0$, and
$K_{11} = \partial_{\dot{x}} p_x \neq 0$, the first diagonal entry satisfies
$\partial_{\dot{q}} p = (\partial_{\dot{x}} p)^2 (\partial_{\dot{x}} p_x)^{-1}$. -/
theorem case2_diag_ratio_identity {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ} {φ q v x u : ℝ}
    (hL : ContDiffAt ℝ 2 (coupledVelLagrangian L φ q x) (![q, x], ![v, u]))
    (hdet : (coupledKineticMatrix L φ q v x u).det = 0)
    (hK11 : coupledKineticMatrix L φ q v x u 1 1 ≠ 0) :
    coupledKineticMatrix L φ q v x u 0 0 =
      (coupledKineticMatrix L φ q v x u 0 1) ^ 2 *
        (coupledKineticMatrix L φ q v x u 1 1)⁻¹ := by
  have heq := det_coupledKineticMatrix_eq hL
  rw [hdet] at heq
  field_simp [hK11]
  linarith

/-- Case 2 Schur-complement constancy (Section 4.4, lines 716–729, `\label{eq:const}`): when
$\partial_{\dot{x}} p_x \neq 0$ with $C^1$ local inverse `xDot` and $\det \mathbf{K} = 0$ at
$(\phi, q, v, x, \dot{x}(p_x, v; q, x, \phi))$, the composite momentum
$v' \mapsto \partial_{\dot{q}} L(\phi, q, v'; x, \dot{x}(p_x, v'; q, x, \phi))$ has vanishing
derivative in $v'$ at $v$ (without assuming $\partial_{\dot{q}} p = 0$). -/
theorem case2_schur_constancy {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ}
    {xDot : (Fin 4 → ℝ) → ℝ → ℝ} {W : Set ((Fin 4 → ℝ) × ℝ)}
    {φ q v x px : ℝ}
    (hW : IsOpen W) (hwW : (![φ, q, v, x], px) ∈ W)
    (hxDot : ContDiffOn ℝ 1 (Function.uncurry xDot) W)
    (hinv : ∀ p ∈ W,
      deriv (fun u : ℝ ↦ L ![p.1 0, p.1 1, p.1 2] (p.1 3, u)) (xDot p.1 p.2) = p.2)
    (hL : ContDiffAt ℝ 2 (fun w : Fin 2 → ℝ ↦ L ![φ, q, w 0] (x, w 1))
      ![v, xDot ![φ, q, v, x] px])
    (hdet : (coupledKineticMatrix L φ q v x (xDot ![φ, q, v, x] px)).det = 0)
    (hK11 : coupledKineticMatrix L φ q v x (xDot ![φ, q, v, x] px) 1 1 ≠ 0) :
    HasDerivAt
      (fun v' : ℝ ↦ deriv (fun r : ℝ ↦ L ![φ, q, r] (x, xDot ![φ, q, v', x] px)) v') 0 v := by
  let u₀ := xDot ![φ, q, v, x] px
  let L2 : ℝ × ℝ → ℝ := fun p ↦ L ![φ, q, p.1] (x, p.2)
  let p₁ : ℝ × ℝ → ℝ := fun z ↦ deriv (fun r : ℝ ↦ L ![φ, q, r] (x, z.2)) z.1
  let p₂ : ℝ × ℝ → ℝ := fun z ↦ deriv (fun s : ℝ ↦ L ![φ, q, z.1] (x, s)) z.2
  let w : ℝ → ℝ := fun v' ↦ xDot ![φ, q, v', x] px
  let pack2 : ℝ × ℝ → Fin 2 → ℝ := fun z ↦ ![z.1, z.2]
  have hpack_cd : ContDiff ℝ ⊤ pack2 := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd
  have hL2_cd : ContDiffAt ℝ 2 L2 (v, u₀) :=
    hL.comp (v, u₀) (hpack_cd.of_le le_top).contDiffAt
  have hL2_ev : ∀ᶠ z in 𝓝 (v, u₀), DifferentiableAt ℝ L2 z := by
    filter_upwards [hL2_cd.eventually (by simp)] with z hz
    have hcz : ContDiffAt ℝ 2 L2 z := hz
    exact hcz.differentiableAt (by norm_num)
  have hp₁_eq : p₁ =ᶠ[𝓝 (v, u₀)] fun z ↦ fderiv ℝ L2 z (1, 0) := by
    filter_upwards [hL2_ev] with z hz
    have hc : HasDerivAt (fun r : ℝ ↦ (r, z.2)) (1, 0) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact (hz.hasFDerivAt.comp_hasDerivAt z.1 hc).deriv
  have hp₂_eq : p₂ =ᶠ[𝓝 (v, u₀)] fun z ↦ fderiv ℝ L2 z (0, 1) := by
    filter_upwards [hL2_ev] with z hz
    have hc : HasDerivAt (fun s : ℝ ↦ (z.1, s)) (0, 1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact (hz.hasFDerivAt.comp_hasDerivAt z.2 hc).deriv
  have hfd_L2_diff : DifferentiableAt ℝ (fderiv ℝ L2) (v, u₀) :=
    (hL2_cd.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hp₁_diff : DifferentiableAt ℝ p₁ (v, u₀) :=
    (hfd_L2_diff.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hp₁_eq
  have hp₂_diff : DifferentiableAt ℝ p₂ (v, u₀) :=
    (hfd_L2_diff.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hp₂_eq
  have hslice_cd : ContDiff ℝ ⊤ (fun v' : ℝ ↦ ((![φ, q, v', x] : Fin 4 → ℝ), px)) := by
    refine ContDiff.prodMk ?_ contDiff_const
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_id
    · exact contDiff_const
  have hw_cd : ContDiffAt ℝ 1 w v :=
    (hxDot.contDiffAt (hW.mem_nhds hwW)).comp v (hslice_cd.of_le le_top).contDiffAt
  have hw_diff : DifferentiableAt ℝ w v := hw_cd.differentiableAt one_ne_zero
  have hc_ev : ∀ᶠ v' in 𝓝 v, p₂ (v', w v') = px := by
    have hcont : ContinuousAt (fun v' : ℝ ↦ ((![φ, q, v', x] : Fin 4 → ℝ), px)) v :=
      hslice_cd.continuous.continuousAt
    filter_upwards [hcont.preimage_mem_nhds (hW.mem_nhds hwW)] with v' hv'
    exact hinv (![φ, q, v', x], px) hv'
  obtain ⟨hk00, hk01, hk10, hk11⟩ := coupledKineticMatrix_entries L φ q v x u₀
  have hdet_eq :
      deriv (fun r ↦ p₁ (r, w v)) v * deriv (fun s ↦ p₂ (v, s)) (w v) -
      deriv (fun s ↦ p₁ (v, s)) (w v) * deriv (fun r ↦ p₂ (r, w v)) v = 0 := by
    change deriv (fun r ↦ deriv (fun r' ↦ L ![φ, q, r'] (x, u₀)) r) v *
        deriv (fun s ↦ deriv (fun s' ↦ L ![φ, q, v] (x, s')) s) u₀ -
      deriv (fun s ↦ deriv (fun r' ↦ L ![φ, q, r'] (x, s)) v) u₀ *
        deriv (fun r ↦ deriv (fun s' ↦ L ![φ, q, r] (x, s')) u₀) v = 0
    rw [← hk00, ← hk01, ← hk10, ← hk11, ← Matrix.det_fin_two]
    exact hdet
  have hne' : deriv (fun s ↦ p₂ (v, s)) (w v) ≠ 0 := by
    change deriv (fun s ↦ deriv (fun s' ↦ L ![φ, q, v] (x, s')) s) u₀ ≠ 0
    rw [← hk11]; exact hK11
  exact schur_complement_const_of_det_zero hp₁_diff hp₂_diff hdet_eq hne' hw_diff hc_ev

/-- Interval constancy of $v' \mapsto \partial_{\dot{q}} L(\phi, q, v'; x, \dot{x}(p_x, v'; q, x,
\phi))$ in Case 2: along any segment connecting $v_0$ and $v_1$ in the chart where $\det
\mathbf{K} = 0$ and $\partial_{\dot{x}} p_x \neq 0$, $p$ takes the constant value
$\mathcal{P}(p_x; q, x, \phi)$ independent of $\dot{q}$. -/
theorem case2_schur_constancy_on_interval {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ}
    {xDot : (Fin 4 → ℝ) → ℝ → ℝ} {W : Set ((Fin 4 → ℝ) × ℝ)}
    {φ q x px v₀ v₁ : ℝ}
    (hW : IsOpen W)
    (hxDot : ContDiffOn ℝ 1 (Function.uncurry xDot) W)
    (hinv : ∀ p ∈ W,
      deriv (fun u : ℝ ↦ L ![p.1 0, p.1 1, p.1 2] (p.1 3, u)) (xDot p.1 p.2) = p.2)
    (hseg : ∀ v' ∈ Set.uIcc v₀ v₁,
      (![φ, q, v', x], px) ∈ W ∧
      ContDiffAt ℝ 2 (fun w : Fin 2 → ℝ ↦ L ![φ, q, w 0] (x, w 1))
        ![v', xDot ![φ, q, v', x] px] ∧
      (coupledKineticMatrix L φ q v' x (xDot ![φ, q, v', x] px)).det = 0 ∧
      coupledKineticMatrix L φ q v' x (xDot ![φ, q, v', x] px) 1 1 ≠ 0) :
    deriv (fun r : ℝ ↦ L ![φ, q, r] (x, xDot ![φ, q, v₁, x] px)) v₁ =
      deriv (fun r : ℝ ↦ L ![φ, q, r] (x, xDot ![φ, q, v₀, x] px)) v₀ := by
  let f : ℝ → ℝ := fun v' ↦ deriv (fun r : ℝ ↦ L ![φ, q, r] (x, xDot ![φ, q, v', x] px)) v'
  have hd : ∀ v' ∈ Set.uIcc v₀ v₁, HasDerivAt f 0 v' := fun v' hv' ↦ by
    obtain ⟨hwW, hL, hdet, hK11⟩ := hseg v' hv'
    exact case2_schur_constancy hW hwW hxDot hinv hL hdet hK11
  rcases lt_trichotomy v₀ v₁ with hlt | heq | hlt
  · have hc : ContinuousOn f (Set.Icc v₀ v₁) := fun v' hv' ↦
      (hd v' (Set.uIcc_of_le hlt.le ▸ hv')).continuousAt.continuousWithinAt
    have hd_open : DifferentiableOn ℝ f (Set.Ioo v₀ v₁) := fun v' hv' ↦
      (hd v' (Set.uIcc_of_le hlt.le ▸
        Set.Ioo_subset_Icc_self hv')).differentiableAt.differentiableWithinAt
    have hconst : ∀ x ∈ Set.Ioo v₀ v₁, deriv f x = 0 := fun v' hv' ↦
      (hd v' (Set.uIcc_of_le hlt.le ▸ Set.Ioo_subset_Icc_self hv')).deriv
    have hmid : (v₀ + v₁) / 2 ∈ Set.Ioo v₀ v₁ := ⟨by linarith, by linarith⟩
    have h_ioo : ∀ y ∈ Set.Ioo v₀ v₁, f y = f ((v₀ + v₁) / 2) := fun y hy ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd_open hconst hy hmid
    have hcl : closure (Set.Ioo v₀ v₁) = Set.Icc v₀ v₁ := closure_Ioo hlt.ne
    have : (𝓝[Set.Ioo v₀ v₁] v₀).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ Set.left_mem_Icc.mpr hlt.le)
    have : (𝓝[Set.Ioo v₀ v₁] v₁).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ Set.right_mem_Icc.mpr hlt.le)
    have hv0 : f v₀ = f ((v₀ + v₁) / 2) := tendsto_nhds_unique
      ((hc v₀ (Set.left_mem_Icc.mpr hlt.le)).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ (h_ioo y hy).symm))
    have hv1 : f v₁ = f ((v₀ + v₁) / 2) := tendsto_nhds_unique
      ((hc v₁ (Set.right_mem_Icc.mpr hlt.le)).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ (h_ioo y hy).symm))
    change f v₁ = f v₀
    rw [hv1, hv0]
  · subst heq; rfl
  · have hc : ContinuousOn f (Set.Icc v₁ v₀) := fun v' hv' ↦
      (hd v' (Set.uIcc_of_ge hlt.le ▸ hv')).continuousAt.continuousWithinAt
    have hd_open : DifferentiableOn ℝ f (Set.Ioo v₁ v₀) := fun v' hv' ↦
      (hd v' (Set.uIcc_of_ge hlt.le ▸
        Set.Ioo_subset_Icc_self hv')).differentiableAt.differentiableWithinAt
    have hconst : ∀ x ∈ Set.Ioo v₁ v₀, deriv f x = 0 := fun v' hv' ↦
      (hd v' (Set.uIcc_of_ge hlt.le ▸ Set.Ioo_subset_Icc_self hv')).deriv
    have hmid : (v₁ + v₀) / 2 ∈ Set.Ioo v₁ v₀ := ⟨by linarith, by linarith⟩
    have h_ioo : ∀ y ∈ Set.Ioo v₁ v₀, f y = f ((v₁ + v₀) / 2) := fun y hy ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd_open hconst hy hmid
    have hcl : closure (Set.Ioo v₁ v₀) = Set.Icc v₁ v₀ := closure_Ioo hlt.ne
    have : (𝓝[Set.Ioo v₁ v₀] v₁).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ Set.left_mem_Icc.mpr hlt.le)
    have : (𝓝[Set.Ioo v₁ v₀] v₀).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ Set.right_mem_Icc.mpr hlt.le)
    have hv1 : f v₁ = f ((v₁ + v₀) / 2) := tendsto_nhds_unique
      ((hc v₁ (Set.left_mem_Icc.mpr hlt.le)).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ (h_ioo y hy).symm))
    have hv0 : f v₀ = f ((v₁ + v₀) / 2) := tendsto_nhds_unique
      ((hc v₀ (Set.right_mem_Icc.mpr hlt.le)).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ (h_ioo y hy).symm))
    change f v₁ = f v₀
    rw [hv1, hv0]

/-- Velocity independence of the partial Legendre transform in Case 2: along the chart slice
$v' \mapsto \mathcal{P}(p_x; q, x, \phi)\,v' + p_x \dot{x}(p_x, v'; q, x, \phi) -
L(\phi, q, v'; x, \dot{x}(p_x, v'; q, x, \phi))$, the derivative with respect to $v'$ vanishes
at $v$. -/
theorem case2_partialLegendre_indep_qDot {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ}
    {xDot : (Fin 4 → ℝ) → ℝ → ℝ} {W : Set ((Fin 4 → ℝ) × ℝ)}
    {φ q v x px : ℝ}
    (hW : IsOpen W) (hwW : (![φ, q, v, x], px) ∈ W)
    (hxDot : ContDiffOn ℝ 1 (Function.uncurry xDot) W)
    (hinv : ∀ p ∈ W,
      deriv (fun u : ℝ ↦ L ![p.1 0, p.1 1, p.1 2] (p.1 3, u)) (xDot p.1 p.2) = p.2)
    (hL : ContDiffAt ℝ 2 (fun w : Fin 2 → ℝ ↦ L ![φ, q, w 0] (x, w 1))
      ![v, xDot ![φ, q, v, x] px])
    (hdet : (coupledKineticMatrix L φ q v x (xDot ![φ, q, v, x] px)).det = 0)
    (hK11 : coupledKineticMatrix L φ q v x (xDot ![φ, q, v, x] px) 1 1 ≠ 0) :
    HasDerivAt (fun v' : ℝ ↦
      deriv (fun r : ℝ ↦ L ![φ, q, r] (x, xDot ![φ, q, v', x] px)) v' * v' +
        px * xDot ![φ, q, v', x] px - L ![φ, q, v'] (x, xDot ![φ, q, v', x] px)) 0 v := by
  let u₀ := xDot ![φ, q, v, x] px
  let L2 : ℝ × ℝ → ℝ := fun p ↦ L ![φ, q, p.1] (x, p.2)
  let p₁ : ℝ × ℝ → ℝ := fun z ↦ deriv (fun r : ℝ ↦ L2 (r, z.2)) z.1
  let p₂ : ℝ × ℝ → ℝ := fun z ↦ deriv (fun s : ℝ ↦ L2 (z.1, s)) z.2
  let w : ℝ → ℝ := fun v' ↦ xDot ![φ, q, v', x] px
  let pack2 : ℝ × ℝ → Fin 2 → ℝ := fun z ↦ ![z.1, z.2]
  have hpack_cd : ContDiff ℝ ⊤ pack2 := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd
  have hL2_cd : ContDiffAt ℝ 2 L2 (v, u₀) :=
    hL.comp (v, u₀) (hpack_cd.of_le le_top).contDiffAt
  have hL2_diff : DifferentiableAt ℝ L2 (v, u₀) := hL2_cd.differentiableAt (by norm_num)
  have hL2_ev : ∀ᶠ z in 𝓝 (v, u₀), DifferentiableAt ℝ L2 z := by
    filter_upwards [hL2_cd.eventually (by simp)] with z hz
    have hcz : ContDiffAt ℝ 2 L2 z := hz
    exact hcz.differentiableAt (by norm_num)
  have hp₁_eq : p₁ =ᶠ[𝓝 (v, u₀)] fun z ↦ fderiv ℝ L2 z (1, 0) := by
    filter_upwards [hL2_ev] with z hz
    have hc : HasDerivAt (fun r : ℝ ↦ (r, z.2)) (1, 0) z.1 :=
      (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    exact (hz.hasFDerivAt.comp_hasDerivAt z.1 hc).deriv
  have hp₂_eq : p₂ =ᶠ[𝓝 (v, u₀)] fun z ↦ fderiv ℝ L2 z (0, 1) := by
    filter_upwards [hL2_ev] with z hz
    have hc : HasDerivAt (fun s : ℝ ↦ (z.1, s)) (0, 1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact (hz.hasFDerivAt.comp_hasDerivAt z.2 hc).deriv
  have hfd_L2_diff : DifferentiableAt ℝ (fderiv ℝ L2) (v, u₀) :=
    (hL2_cd.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hp₁_diff : DifferentiableAt ℝ p₁ (v, u₀) :=
    (hfd_L2_diff.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hp₁_eq
  have hp₂_diff : DifferentiableAt ℝ p₂ (v, u₀) :=
    (hfd_L2_diff.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hp₂_eq
  have hslice_cd : ContDiff ℝ ⊤ (fun v' : ℝ ↦ ((![φ, q, v', x] : Fin 4 → ℝ), px)) := by
    refine ContDiff.prodMk ?_ contDiff_const
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_id
    · exact contDiff_const
  have hw_cd : ContDiffAt ℝ 1 w v :=
    (hxDot.contDiffAt (hW.mem_nhds hwW)).comp v (hslice_cd.of_le le_top).contDiffAt
  have hw_diff : DifferentiableAt ℝ w v := hw_cd.differentiableAt one_ne_zero
  have hc_ev : ∀ᶠ v' in 𝓝 v, deriv (fun s ↦ L2 (v', s)) (w v') = px := by
    have hcont : ContinuousAt (fun v' : ℝ ↦ ((![φ, q, v', x] : Fin 4 → ℝ), px)) v :=
      hslice_cd.continuous.continuousAt
    filter_upwards [hcont.preimage_mem_nhds (hW.mem_nhds hwW)] with v' hv'
    exact hinv (![φ, q, v', x], px) hv'
  obtain ⟨hk00, hk01, hk10, hk11⟩ := coupledKineticMatrix_entries L φ q v x u₀
  have hdet_eq :
      deriv (fun r ↦ deriv (fun x' ↦ L2 (x', w v)) r) v *
        deriv (fun s ↦ deriv (fun y' ↦ L2 (v, y')) s) (w v) -
      deriv (fun s ↦ deriv (fun x' ↦ L2 (x', s)) v) (w v) *
        deriv (fun r ↦ deriv (fun y' ↦ L2 (r, y')) (w v)) v = 0 := by
    change deriv (fun r ↦ deriv (fun r' ↦ L ![φ, q, r'] (x, u₀)) r) v *
        deriv (fun s ↦ deriv (fun s' ↦ L ![φ, q, v] (x, s')) s) u₀ -
      deriv (fun s ↦ deriv (fun r' ↦ L ![φ, q, r'] (x, s)) v) u₀ *
        deriv (fun r ↦ deriv (fun s' ↦ L ![φ, q, r] (x, s')) u₀) v = 0
    rw [← hk00, ← hk01, ← hk10, ← hk11, ← Matrix.det_fin_two]
    exact hdet
  have hne' : deriv (fun s ↦ deriv (fun y' ↦ L2 (v, y')) s) (w v) ≠ 0 := by
    change deriv (fun s ↦ deriv (fun s' ↦ L ![φ, q, v] (x, s')) s) u₀ ≠ 0
    rw [← hk11]; exact hK11
  exact hasDerivAt_partialLegendre_eq_zero_of_det_zero hL2_diff hp₁_diff hp₂_diff hdet_eq hne'
    hw_diff hc_ev

/-- Case 2 primary constraint $\chi_p := p - \mathcal{P}(p_x; q, x, \phi) \approx 0$
(Section 4.4, `\eqref{eq:const}`, line 723) on 4-DOF coupled phase space
`(Fin 4 → ℝ) × (Fin 4 → ℝ)`. -/
def case2ChiP (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  w.2 1 - Pcal (w.2 3) (w.1 1) (w.1 3) (w.1 0)

/-- Unfolding `case2ChiP`. -/
theorem case2ChiP_def (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case2ChiP Pcal w = w.2 1 - Pcal (w.2 3) (w.1 1) (w.1 3) (w.1 0) :=
  (rfl)

/-- Evaluation formula for `case2ChiP`. -/
@[simp]
theorem case2ChiP_apply (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case2ChiP Pcal w = w.2 1 - Pcal (w.2 3) (w.1 1) (w.1 3) (w.1 0) :=
  (rfl)

/-- The three Case 2 primary constraints $(\Lambda, \psi, \chi_p)$ (lines 785–791). -/
def case2PrimaryConstraints (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) :
    Fin 3 → (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ :=
  ![coupledLambdaConstraint, coupledPsiConstraint, case2ChiP Pcal]

/-- Unfolding `case2PrimaryConstraints`. -/
theorem case2PrimaryConstraints_def (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) :
    case2PrimaryConstraints Pcal =
      ![coupledLambdaConstraint, coupledPsiConstraint, case2ChiP Pcal] :=
  (rfl)

/-- Component evaluation of `case2PrimaryConstraints`. -/
@[simp]
theorem case2PrimaryConstraints_apply (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (s : Fin 3)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case2PrimaryConstraints Pcal s w =
      ![coupledLambdaConstraint, coupledPsiConstraint, case2ChiP Pcal] s w :=
  (rfl)

/-- Canonical reduced Hamiltonian $H_{\mathrm{can}} = p\,\dot{q}_0 + p_x \dot{x}(p_x, \dot{q}_0;
q, x, \phi) - L(\phi, q, \dot{q}_0; x, \dot{x})$ in Case 2 (Section 4.4, lines 746–751). -/
noncomputable def case2CanHamiltonian (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  let u := xDot ![w.1 0, w.1 1, v₀, w.1 3] (w.2 3)
  w.2 1 * v₀ + w.2 3 * u - L ![w.1 0, w.1 1, v₀] (w.1 3, u)

/-- Unfolding `case2CanHamiltonian`. -/
theorem case2CanHamiltonian_def (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case2CanHamiltonian L xDot v₀ w =
      w.2 1 * v₀ + w.2 3 * xDot ![w.1 0, w.1 1, v₀, w.1 3] (w.2 3) -
        L ![w.1 0, w.1 1, v₀] (w.1 3, xDot ![w.1 0, w.1 1, v₀, w.1 3] (w.2 3)) :=
  (rfl)

/-- Evaluation formula for `case2CanHamiltonian`. -/
@[simp]
theorem case2CanHamiltonian_apply (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case2CanHamiltonian L xDot v₀ w =
      w.2 1 * v₀ + w.2 3 * xDot ![w.1 0, w.1 1, v₀, w.1 3] (w.2 3) -
        L ![w.1 0, w.1 1, v₀] (w.1 3, xDot ![w.1 0, w.1 1, v₀, w.1 3] (w.2 3)) :=
  (rfl)

/-- Base Hamiltonian $H_{\mathrm{base}} = H_{\mathrm{can}} + P_\phi q$ in Case 2
(Eq. (748)). -/
noncomputable def case2BaseHamiltonian (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  case2CanHamiltonian L xDot v₀ w + w.2 0 * w.1 1

/-- Unfolding `case2BaseHamiltonian`. -/
theorem case2BaseHamiltonian_def (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case2BaseHamiltonian L xDot v₀ w = case2CanHamiltonian L xDot v₀ w + w.2 0 * w.1 1 :=
  (rfl)

/-- Evaluation formula for `case2BaseHamiltonian`. -/
@[simp]
theorem case2BaseHamiltonian_apply (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ) (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case2BaseHamiltonian L xDot v₀ w = case2CanHamiltonian L xDot v₀ w + w.2 0 * w.1 1 :=
  (rfl)

/-- Case 2 total Hamiltonian $H_T = H_{\mathrm{can}} + P_\phi q + (\dot{\lambda} + \mu)\Lambda
+ (\dot{\phi} - q + \nu)\psi + \sigma\chi_p$ (Section 4.4, Eqs. (746)–(748)). -/
noncomputable def case2TotalHamiltonian (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ)
    (φDot lamDot μ ν σ : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  diracTotalHamiltonian (case2BaseHamiltonian L xDot v₀)
    ![fun w' ↦ lamDot w' + μ w', fun w' ↦ φDot w' - w'.1 1 + ν w', σ]
    (case2PrimaryConstraints Pcal) w

/-- Unfolding `case2TotalHamiltonian`. -/
theorem case2TotalHamiltonian_def (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ)
    (φDot lamDot μ ν σ : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case2TotalHamiltonian L Pcal xDot v₀ φDot lamDot μ ν σ w =
      diracTotalHamiltonian (case2BaseHamiltonian L xDot v₀)
        ![fun w' ↦ lamDot w' + μ w', fun w' ↦ φDot w' - w'.1 1 + ν w', σ]
        (case2PrimaryConstraints Pcal) w :=
  (rfl)

/-- Exact Legendre-to-total-Hamiltonian identity in Case 2 (Section 4.4, Eqs. (746)–(748)):
$P_\phi \dot{\phi} + p\dot{q}_0 + p_x \dot{x} + P_\lambda \dot{\lambda} -
(L(\phi, q, \dot{q}_0; x, \dot{x}) + \lambda(\dot{\phi} - q)) +
\mu\Lambda + \nu\psi + \sigma\chi_p = H_T$. -/
theorem case2TotalHamiltonian_eq_legendre (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ)
    (φDot lamDot μ ν σ : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    let u := xDot ![w.1 0, w.1 1, v₀, w.1 3] (w.2 3)
    w.2 0 * φDot w + w.2 1 * v₀ + w.2 3 * u + w.2 2 * lamDot w -
      (L ![w.1 0, w.1 1, v₀] (w.1 3, u) + w.1 2 * (φDot w - w.1 1)) +
      μ w * coupledLambdaConstraint w + ν w * coupledPsiConstraint w +
      σ w * case2ChiP Pcal w =
      case2TotalHamiltonian L Pcal xDot v₀ φDot lamDot μ ν σ w := by
  simp only [case2TotalHamiltonian_def, diracTotalHamiltonian_apply, case2BaseHamiltonian_apply,
    case2CanHamiltonian_apply, case2PrimaryConstraints_apply,
    case2ChiP_apply, Fin.sum_univ_three, Fin.isValue,
    Matrix.vecTail, Matrix.vecHead, Function.comp_apply,
    Fin.succ_zero_eq_one,
    Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero]
  have h1 : coupledLambdaConstraint w = w.2 2 := rfl
  have h2 : coupledPsiConstraint w = w.2 0 - w.1 2 := rfl
  rw [h1, h2]; ring

/-- The secondary-constraint function $\theta = \{\chi_p, H_{\mathrm{can}}\} -
q\,\partial_\phi \mathcal{P}$ (i.e. $\{\chi_p, H_{\mathrm{base}}\} + P_\phi$) in Case 2
(Section 4.4, Eqs. (763)–(772)). -/
noncomputable def case2Theta (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  phasePoissonBracket (case2ChiP Pcal) (case2CanHamiltonian L xDot v₀) w -
    w.1 1 * deriv (fun φ' : ℝ ↦ Pcal (w.2 3) (w.1 1) (w.1 3) φ') (w.1 0)

/-- Unfolding `case2Theta`. -/
theorem case2Theta_def (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case2Theta L Pcal xDot v₀ w =
      phasePoissonBracket (case2ChiP Pcal) (case2CanHamiltonian L xDot v₀) w -
        w.1 1 * deriv (fun φ' : ℝ ↦ Pcal (w.2 3) (w.1 1) (w.1 3) φ') (w.1 0) :=
  (rfl)

/-- Case 2 secondary constraint $\Theta := P_\phi - \theta \approx 0$ (`\eqref{eq:lambdaconst}`,
Eq. (772)) restricting the physical momentum $P_\phi$. -/
noncomputable def case2SecondaryConstraint (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  w.2 0 - case2Theta L Pcal xDot v₀ w

/-- Unfolding `case2SecondaryConstraint`. -/
theorem case2SecondaryConstraint_def (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case2SecondaryConstraint L Pcal xDot v₀ w = w.2 0 - case2Theta L Pcal xDot v₀ w :=
  (rfl)

/-- Evaluation formula for `case2SecondaryConstraint`. -/
@[simp]
theorem case2SecondaryConstraint_apply (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case2SecondaryConstraint L Pcal xDot v₀ w = w.2 0 - case2Theta L Pcal xDot v₀ w :=
  (rfl)

/-- Combined four-constraint system $(\Lambda, \psi, \chi_p, \Theta)$ in Case 2
(Section 4.4, lines 785–803). -/
noncomputable def case2AllConstraints (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ) :
    Fin 4 → (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ :=
  ![coupledLambdaConstraint, coupledPsiConstraint, case2ChiP Pcal,
    case2SecondaryConstraint L Pcal xDot v₀]

/-- Unfolding `case2AllConstraints`. -/
theorem case2AllConstraints_def (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ) :
    case2AllConstraints L Pcal xDot v₀ =
      ![coupledLambdaConstraint, coupledPsiConstraint, case2ChiP Pcal,
        case2SecondaryConstraint L Pcal xDot v₀] :=
  (rfl)

/-- Component evaluation of `case2AllConstraints`. -/
@[simp]
theorem case2AllConstraints_apply (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ) (i : Fin 4)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    case2AllConstraints L Pcal xDot v₀ i w =
      ![coupledLambdaConstraint, coupledPsiConstraint, case2ChiP Pcal,
        case2SecondaryConstraint L Pcal xDot v₀] i w :=
  (rfl)

private lemma coordPosPartial_eq_of_proj5 (G : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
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
    rw [coordPosPartial_const4_c23 2 G w' fun s ↦ by simp [hG, Function.update_of_ne],
        coordPosPartial_const4_c23 2 G w fun s ↦ by simp [hG, Function.update_of_ne]]
  · have hwi : w'.1 i = w.1 i := by
      fin_cases i
      · exact hq0
      · exact hq1
      · exact absurd rfl hi
      · exact hq3
    rw [coordPosPartial_apply, coordPosPartial_apply, hf, hwi]

private lemma coordVelPartial_eq_of_proj5 (G : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ)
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
    rw [coordVelPartial_const4_c23 0 G w' fun s ↦ by simp [hG, Function.update_of_ne],
        coordVelPartial_const4_c23 0 G w fun s ↦ by simp [hG, Function.update_of_ne]]
  · by_cases hi2 : i = 2
    · subst hi2
      rw [coordVelPartial_const4_c23 2 G w' fun s ↦ by simp [hG, Function.update_of_ne],
          coordVelPartial_const4_c23 2 G w fun s ↦ by simp [hG, Function.update_of_ne]]
    · have hwi : w'.2 i = w.2 i := by
        fin_cases i
        · exact absurd rfl hi0
        · exact hp1
        · exact absurd rfl hi2
        · exact hp3
      rw [coordVelPartial_apply, coordVelPartial_apply, hf, hwi]

/-- Independence of `case2Theta` from $(P_\phi, \lambda, P_\lambda)$: shifting $P_\phi$,
$\lambda$, or $P_\lambda$ leaves `case2Theta` invariant, so $\Theta = P_\phi - \theta = 0$ solves
for $P_\phi$ in terms of $(p, p_x, q, x, \phi)$ alone without multipliers. -/
theorem case2Theta_indep_Pphi_lam (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (s₁ s₂ s₃ : ℝ) :
    case2Theta L Pcal xDot v₀
        (Function.update w.1 2 s₂, Function.update (Function.update w.2 0 s₁) 2 s₃) =
      case2Theta L Pcal xDot v₀ w := by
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
  have hp_chi : ∀ i : Fin 4, coordPosPartial i (case2ChiP Pcal) w' =
      coordPosPartial i (case2ChiP Pcal) w :=
    coordPosPartial_eq_of_proj5 (case2ChiP Pcal)
      (fun t ↦ t.2.2.2.1 - Pcal t.2.2.2.2 t.2.1 t.2.2.1 t.1) (fun _ ↦ rfl) hQ0 hQ1 hQ3 hP1 hP3
  have hv_chi : ∀ i : Fin 4, coordVelPartial i (case2ChiP Pcal) w' =
      coordVelPartial i (case2ChiP Pcal) w :=
    coordVelPartial_eq_of_proj5 (case2ChiP Pcal)
      (fun t ↦ t.2.2.2.1 - Pcal t.2.2.2.2 t.2.1 t.2.2.1 t.1) (fun _ ↦ rfl) hQ0 hQ1 hQ3 hP1 hP3
  have hp_H : ∀ i : Fin 4, coordPosPartial i (case2CanHamiltonian L xDot v₀) w' =
      coordPosPartial i (case2CanHamiltonian L xDot v₀) w :=
    coordPosPartial_eq_of_proj5 (case2CanHamiltonian L xDot v₀)
      (fun t ↦ t.2.2.2.1 * v₀ + t.2.2.2.2 * xDot ![t.1, t.2.1, v₀, t.2.2.1] t.2.2.2.2 -
        L ![t.1, t.2.1, v₀] (t.2.2.1, xDot ![t.1, t.2.1, v₀, t.2.2.1] t.2.2.2.2))
      (fun _ ↦ rfl) hQ0 hQ1 hQ3 hP1 hP3
  have hv_H : ∀ i : Fin 4, coordVelPartial i (case2CanHamiltonian L xDot v₀) w' =
      coordVelPartial i (case2CanHamiltonian L xDot v₀) w :=
    coordVelPartial_eq_of_proj5 (case2CanHamiltonian L xDot v₀)
      (fun t ↦ t.2.2.2.1 * v₀ + t.2.2.2.2 * xDot ![t.1, t.2.1, v₀, t.2.2.1] t.2.2.2.2 -
        L ![t.1, t.2.1, v₀] (t.2.2.1, xDot ![t.1, t.2.1, v₀, t.2.2.1] t.2.2.2.2))
      (fun _ ↦ rfl) hQ0 hQ1 hQ3 hP1 hP3
  change case2Theta L Pcal xDot v₀ w' = case2Theta L Pcal xDot v₀ w
  rw [case2Theta_def, case2Theta_def, phasePoissonBracket_def, phasePoissonBracket_def]
  simp_rw [hp_chi, hv_chi, hp_H, hv_H]
  rw [show w'.1 0 = w.1 0 from hQ0, show w'.1 1 = w.1 1 from hQ1,
    show w'.1 3 = w.1 3 from hQ3, show w'.2 3 = w.2 3 from hP3]

/-- Partial derivatives of `case2CanHamiltonian L xDot v₀` at any point inside the inversion chart
`W`: the chain-rule terms multiplying `∂ xDot` cancel identically by `hinv`. -/
theorem case2CanHamiltonian_partials {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ}
    {xDot : (Fin 4 → ℝ) → ℝ → ℝ} {W : Set ((Fin 4 → ℝ) × ℝ)} {v₀ : ℝ}
    {w : (Fin 4 → ℝ) × (Fin 4 → ℝ)}
    (hW : IsOpen W) (hwW : (![w.1 0, w.1 1, v₀, w.1 3], w.2 3) ∈ W)
    (hxDot : ContDiffOn ℝ 1 (Function.uncurry xDot) W)
    (hinv : ∀ p ∈ W,
      deriv (fun u : ℝ ↦ L ![p.1 0, p.1 1, p.1 2] (p.1 3, u)) (xDot p.1 p.2) = p.2)
    (hL : DifferentiableAt ℝ
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L ![p.1 0, p.1 1, p.2 0] (p.1 2, p.2 1))
      (![w.1 0, w.1 1, w.1 3], ![v₀, xDot ![w.1 0, w.1 1, v₀, w.1 3] (w.2 3)])) :
    let u := xDot ![w.1 0, w.1 1, v₀, w.1 3] (w.2 3)
    DifferentiableAt ℝ (case2CanHamiltonian L xDot v₀) w ∧
      coordPosPartial 0 (case2CanHamiltonian L xDot v₀) w =
        -deriv (fun φ' : ℝ ↦ L ![φ', w.1 1, v₀] (w.1 3, u)) (w.1 0) ∧
      coordPosPartial 1 (case2CanHamiltonian L xDot v₀) w =
        -deriv (fun q' : ℝ ↦ L ![w.1 0, q', v₀] (w.1 3, u)) (w.1 1) ∧
      coordPosPartial 2 (case2CanHamiltonian L xDot v₀) w = 0 ∧
      coordPosPartial 3 (case2CanHamiltonian L xDot v₀) w =
        -deriv (fun x' : ℝ ↦ L ![w.1 0, w.1 1, v₀] (x', u)) (w.1 3) ∧
      coordVelPartial 0 (case2CanHamiltonian L xDot v₀) w = 0 ∧
      coordVelPartial 1 (case2CanHamiltonian L xDot v₀) w = v₀ ∧
      coordVelPartial 2 (case2CanHamiltonian L xDot v₀) w = 0 ∧
      coordVelPartial 3 (case2CanHamiltonian L xDot v₀) w = u := by
  intro u
  let arg : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) × ℝ :=
    fun w' ↦ (![w'.1 0, w'.1 1, v₀, w'.1 3], w'.2 3)
  have harg_diff : DifferentiableAt ℝ arg w := by
    refine DifferentiableAt.prodMk ?_ (diffAt_snd4_c23 w 3)
    rw [differentiableAt_pi]; intro i; fin_cases i
    · exact diffAt_fst4_c23 w 0
    · exact diffAt_fst4_c23 w 1
    · exact differentiableAt_const v₀
    · exact diffAt_fst4_c23 w 3
  let uFn : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ :=
    fun w' ↦ xDot ![w'.1 0, w'.1 1, v₀, w'.1 3] (w'.2 3)
  have hu_diff : DifferentiableAt ℝ uFn w := by
    change DifferentiableAt ℝ (Function.uncurry xDot ∘ arg) w
    exact ((hxDot.contDiffAt (hW.mem_nhds hwW)).differentiableAt one_ne_zero).comp w harg_diff
  let F : (Fin 3 → ℝ) × (Fin 2 → ℝ) → ℝ :=
    fun p ↦ L ![p.1 0, p.1 1, p.2 0] (p.1 2, p.2 1)
  let pack : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 3 → ℝ) × (Fin 2 → ℝ) :=
    fun w' ↦ (![w'.1 0, w'.1 1, w'.1 3], ![v₀, uFn w'])
  have hpack_diff : DifferentiableAt ℝ pack w := by
    refine DifferentiableAt.prodMk ?_ ?_
    · rw [differentiableAt_pi]; intro i; fin_cases i
      · exact diffAt_fst4_c23 w 0
      · exact diffAt_fst4_c23 w 1
      · exact diffAt_fst4_c23 w 3
    · rw [differentiableAt_pi]; intro i; fin_cases i
      · exact differentiableAt_const v₀
      · exact hu_diff
  let f1 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ := fun w' ↦ w'.2 1 * v₀
  let f2 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ := fun w' ↦ w'.2 3 * uFn w'
  let f3 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ := fun w' ↦ F (pack w')
  have h1 : DifferentiableAt ℝ f1 w := (diffAt_snd4_c23 w 1).fun_mul (differentiableAt_const v₀)
  have h2 : DifferentiableAt ℝ f2 w := (diffAt_snd4_c23 w 3).fun_mul hu_diff
  have h3 : DifferentiableAt ℝ f3 w := by
    change DifferentiableAt ℝ (F ∘ pack) w
    exact hL.comp w hpack_diff
  have hH_diff : DifferentiableAt ℝ (case2CanHamiltonian L xDot v₀) w := (h1.fun_add h2).fun_sub h3
  have hinv_u : deriv (fun u' : ℝ ↦ L ![w.1 0, w.1 1, v₀] (w.1 3, u')) u = w.2 3 := by
    simpa [u] using hinv (![w.1 0, w.1 1, v₀, w.1 3], w.2 3) hwW
  have hF3_pos : ∀ k : Fin 4, coordPosPartial k f3 w =
      (if k = 0 then deriv (fun φ' : ℝ ↦ L ![φ', w.1 1, v₀] (w.1 3, u)) (w.1 0)
       else if k = 1 then deriv (fun q' : ℝ ↦ L ![w.1 0, q', v₀] (w.1 3, u)) (w.1 1)
       else if k = 3 then deriv (fun x' : ℝ ↦ L ![w.1 0, w.1 1, v₀] (x', u)) (w.1 3)
       else 0) + w.2 3 * coordPosPartial k uFn w := fun k ↦ by
    have hw_upd : (Function.update w.1 k (w.1 k), w.2) = w :=
      Prod.ext (Function.update_eq_self k w.1) rfl
    have hcurve : HasDerivAt (fun s : ℝ ↦ (Function.update w.1 k s, w.2))
        (Pi.single k (1 : ℝ), (0 : Fin 4 → ℝ)) (w.1 k) :=
      (hasDerivAt_update w.1 k (w.1 k)).prodMk (hasDerivAt_const (w.1 k) w.2)
    have hdu : HasDerivAt (fun s : ℝ ↦ uFn (Function.update w.1 k s, w.2))
        (coordPosPartial k uFn w) (w.1 k) := by
      have hu_at : HasFDerivAt uFn (fderiv ℝ uFn w) (Function.update w.1 k (w.1 k), w.2) := by
        rw [hw_upd]; exact hu_diff.hasFDerivAt
      rw [coordPosPartial_eq_fderiv hu_diff k]; exact hu_at.comp_hasDerivAt (w.1 k) hcurve
    have hslice : HasDerivAt (fun s : ℝ ↦ pack (Function.update w.1 k s, w.2))
        (![if k = 0 then 1 else 0, if k = 1 then 1 else 0, if k = 3 then 1 else 0],
         ![0, coordPosPartial k uFn w]) (w.1 k) := by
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
        · exact hasDerivAt_const (w.1 k) v₀
        · exact hdu
    have hF' : HasFDerivAt F (fderiv ℝ F (pack w)) (pack (Function.update w.1 k (w.1 k), w.2)) := by
      rw [hw_upd]; exact hL.hasFDerivAt
    have hd := (hF'.comp_hasDerivAt (w.1 k) hslice).deriv
    change coordPosPartial k f3 w = _
    rw [coordPosPartial_apply]
    change deriv (F ∘ fun s ↦ pack (Function.update w.1 k s, w.2)) (w.1 k) = _
    rw [hd, fderiv_coupledL_c23 hL]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    change deriv (fun φ' ↦ L ![φ', w.1 1, v₀] (w.1 3, u)) (w.1 0) * (if k = 0 then 1 else 0) +
        deriv (fun q' ↦ L ![w.1 0, q', v₀] (w.1 3, u)) (w.1 1) * (if k = 1 then 1 else 0) +
        deriv (fun x' ↦ L ![w.1 0, w.1 1, v₀] (x', u)) (w.1 3) * (if k = 3 then 1 else 0) +
        deriv (fun v' ↦ L ![w.1 0, w.1 1, v'] (w.1 3, u)) v₀ * 0 +
        deriv (fun u' ↦ L ![w.1 0, w.1 1, v₀] (w.1 3, u')) u * coordPosPartial k uFn w = _
    rw [hinv_u]; fin_cases k <;> simp
  have hF3_vel : ∀ k : Fin 4, coordVelPartial k f3 w = w.2 3 * coordVelPartial k uFn w :=
    fun k ↦ by
      have hw_upd : (w.1, Function.update w.2 k (w.2 k)) = w :=
        Prod.ext rfl (Function.update_eq_self k w.2)
      have hcurve : HasDerivAt (fun s : ℝ ↦ (w.1, Function.update w.2 k s))
          ((0 : Fin 4 → ℝ), Pi.single k (1 : ℝ)) (w.2 k) :=
        (hasDerivAt_const (w.2 k) w.1).prodMk (hasDerivAt_update w.2 k (w.2 k))
      have hdu : HasDerivAt (fun s : ℝ ↦ uFn (w.1, Function.update w.2 k s))
          (coordVelPartial k uFn w) (w.2 k) := by
        have hu_at : HasFDerivAt uFn (fderiv ℝ uFn w) (w.1, Function.update w.2 k (w.2 k)) := by
          rw [hw_upd]; exact hu_diff.hasFDerivAt
        rw [coordVelPartial_eq_fderiv hu_diff k]; exact hu_at.comp_hasDerivAt (w.2 k) hcurve
      have hslice : HasDerivAt (fun s : ℝ ↦ pack (w.1, Function.update w.2 k s))
          ((0 : Fin 3 → ℝ), ![0, coordVelPartial k uFn w]) (w.2 k) := by
        refine HasDerivAt.prodMk (hasDerivAt_const (w.2 k) ![w.1 0, w.1 1, w.1 3]) ?_
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact hasDerivAt_const (w.2 k) v₀
        · exact hdu
      have hF' :
          HasFDerivAt F (fderiv ℝ F (pack w)) (pack (w.1, Function.update w.2 k (w.2 k))) := by
        rw [hw_upd]; exact hL.hasFDerivAt
      have hd := (hF'.comp_hasDerivAt (w.2 k) hslice).deriv
      change coordVelPartial k f3 w = _
      rw [coordVelPartial_apply]
      change deriv (F ∘ fun s ↦ pack (w.1, Function.update w.2 k s)) (w.2 k) = _
      rw [hd, fderiv_coupledL_c23 hL]
      simp only [Pi.zero_apply, mul_zero, add_zero, zero_add, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      change deriv (fun u' ↦ L ![w.1 0, w.1 1, v₀] (w.1 3, u')) u * coordVelPartial k uFn w = _
      rw [hinv_u]
  refine ⟨hH_diff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change coordPosPartial 0 (fun w' ↦ (f1 w' + f2 w') - f3 w') w = _
    rw [coordPosPartial_sub 0 (h1.fun_add h2) h3, coordPosPartial_add 0 h1 h2]
    dsimp only [f1, f2]
    rw [coordPosPartial_mul 0 (diffAt_snd4_c23 w 1) (differentiableAt_const v₀),
      coordPosPartial_mul 0 (diffAt_snd4_c23 w 3) hu_diff,
      coordPosPartial_coordVel, coordPosPartial_coordVel, coordPosPartial_const, hF3_pos 0]
    simp
  · change coordPosPartial 1 (fun w' ↦ (f1 w' + f2 w') - f3 w') w = _
    rw [coordPosPartial_sub 1 (h1.fun_add h2) h3, coordPosPartial_add 1 h1 h2]
    dsimp only [f1, f2]
    rw [coordPosPartial_mul 1 (diffAt_snd4_c23 w 1) (differentiableAt_const v₀),
      coordPosPartial_mul 1 (diffAt_snd4_c23 w 3) hu_diff,
      coordPosPartial_coordVel, coordPosPartial_coordVel, coordPosPartial_const, hF3_pos 1]
    simp
  · exact coordPosPartial_const4_c23 2 _ w fun s ↦ by
      simp [case2CanHamiltonian_apply, Function.update_of_ne]
  · change coordPosPartial 3 (fun w' ↦ (f1 w' + f2 w') - f3 w') w = _
    rw [coordPosPartial_sub 3 (h1.fun_add h2) h3, coordPosPartial_add 3 h1 h2]
    dsimp only [f1, f2]
    rw [coordPosPartial_mul 3 (diffAt_snd4_c23 w 1) (differentiableAt_const v₀),
      coordPosPartial_mul 3 (diffAt_snd4_c23 w 3) hu_diff,
      coordPosPartial_coordVel, coordPosPartial_coordVel, coordPosPartial_const, hF3_pos 3]
    simp
  · exact coordVelPartial_const4_c23 0 _ w fun s ↦ by
      simp [case2CanHamiltonian_apply, Function.update_of_ne]
  · change coordVelPartial 1 (fun w' ↦ (f1 w' + f2 w') - f3 w') w = _
    rw [coordVelPartial_sub 1 (h1.fun_add h2) h3, coordVelPartial_add 1 h1 h2]
    dsimp only [f1, f2]
    rw [coordVelPartial_mul 1 (diffAt_snd4_c23 w 1) (differentiableAt_const v₀),
      coordVelPartial_mul 1 (diffAt_snd4_c23 w 3) hu_diff,
      coordVelPartial_coordVel, coordVelPartial_coordVel, coordVelPartial_const, hF3_vel 1]
    simp
  · exact coordVelPartial_const4_c23 2 _ w fun s ↦ by
      simp [case2CanHamiltonian_apply, Function.update_of_ne]
  · change coordVelPartial 3 (fun w' ↦ (f1 w' + f2 w') - f3 w') w = u
    rw [coordVelPartial_sub 3 (h1.fun_add h2) h3, coordVelPartial_add 3 h1 h2]
    dsimp only [f1, f2]
    rw [coordVelPartial_mul 3 (diffAt_snd4_c23 w 1) (differentiableAt_const v₀),
      coordVelPartial_mul 3 (diffAt_snd4_c23 w 3) hu_diff,
      coordVelPartial_coordVel, coordVelPartial_coordVel, coordVelPartial_const, hF3_vel 3]
    simp; ring

/-- Full Dirac--Bergmann consistency chain in Case 2 (Section 4.4, lines 752–803,
`\label{eq:lambdaconst}`): on the primary constraint surface inside the chart $W$,
(1) $\{\Lambda, H_T\} = \dot{\phi} - q + \nu$ fixes $\nu = q - \dot{\phi}$;
(2) $\{\psi, H_T\} = \partial_\phi L - \dot{\lambda} - \mu - \sigma\{P_\phi, \mathcal{P}\}$
fixes $\mu$ in terms of $\sigma$;
(3) $\{\chi_p, H_T\} = -\Theta - (\dot{\phi} - q + \nu)\partial_\phi \mathcal{P}$, which reduces
to $-\Theta$ once $\dot{\Lambda} = 0$, generating the secondary constraint
$\Theta = P_\phi - \theta \approx 0$ restricting $P_\phi$;
(4) $\{\Theta, H_{\mathrm{base}}\} = \{\Theta, H_{\mathrm{can}}\} + P_\phi\{\Theta, q\} +
\{\Theta, P_\phi\}q$ (Eq. (779)), and on $\Theta = 0$ with $\dot{\Lambda} = 0$,
$\{\Theta, H_T\} = \{\Theta, H_{\mathrm{base}}\} + \sigma\{\Theta, \chi_p\}$, which uniquely
fixes $\sigma$ whenever $\{\Theta, \chi_p\} \neq 0$. -/
theorem case2_dirac_consistency_chain {L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ}
    {Pcal : ℝ → ℝ → ℝ → ℝ → ℝ} {xDot : (Fin 4 → ℝ) → ℝ → ℝ} {v₀ : ℝ}
    {φDot lamDot μ ν σ : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ}
    {W : Set ((Fin 4 → ℝ) × ℝ)} {w : (Fin 4 → ℝ) × (Fin 4 → ℝ)}
    (hwC : w ∈ constraintSurface (case2PrimaryConstraints Pcal))
    (hW : IsOpen W) (hwW : (![w.1 0, w.1 1, v₀, w.1 3], w.2 3) ∈ W)
    (hxDot : ContDiffOn ℝ 1 (Function.uncurry xDot) W)
    (hinv : ∀ p ∈ W,
      deriv (fun u : ℝ ↦ L ![p.1 0, p.1 1, p.1 2] (p.1 3, u)) (xDot p.1 p.2) = p.2)
    (hL : DifferentiableAt ℝ
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L ![p.1 0, p.1 1, p.2 0] (p.1 2, p.2 1))
      (![w.1 0, w.1 1, w.1 3], ![v₀, xDot ![w.1 0, w.1 1, v₀, w.1 3] (w.2 3)]))
    (hPcal : DifferentiableAt ℝ
      (fun p : ℝ × ℝ × ℝ × ℝ ↦ Pcal p.1 p.2.1 p.2.2.1 p.2.2.2)
      (w.2 3, w.1 1, w.1 3, w.1 0))
    (hφDot : DifferentiableAt ℝ φDot w) (hlamDot : DifferentiableAt ℝ lamDot w)
    (hμ : DifferentiableAt ℝ μ w) (hν : DifferentiableAt ℝ ν w) (hσ : DifferentiableAt ℝ σ w) :
    let u := xDot ![w.1 0, w.1 1, v₀, w.1 3] (w.2 3)
    let HT := case2TotalHamiltonian L Pcal xDot v₀ φDot lamDot μ ν σ
    let Θ := case2SecondaryConstraint L Pcal xDot v₀
    let Hcan := case2CanHamiltonian L xDot v₀
    let Hbase := case2BaseHamiltonian L xDot v₀
    phasePoissonBracket coupledLambdaConstraint HT w = φDot w - w.1 1 + ν w ∧
      phasePoissonBracket coupledPsiConstraint HT w =
        deriv (fun φ' : ℝ ↦ L ![φ', w.1 1, v₀] (w.1 3, u)) (w.1 0) - lamDot w - μ w -
          σ w * phasePoissonBracket (fun w' ↦ w'.2 0)
            (fun w' ↦ Pcal (w'.2 3) (w'.1 1) (w'.1 3) (w'.1 0)) w ∧
      phasePoissonBracket (case2ChiP Pcal) HT w =
        -Θ w - (φDot w - w.1 1 + ν w) *
          deriv (fun φ' : ℝ ↦ Pcal (w.2 3) (w.1 1) (w.1 3) φ') (w.1 0) ∧
      phasePoissonBracket Θ Hbase w =
        phasePoissonBracket Θ Hcan w +
          w.2 0 * phasePoissonBracket Θ (fun w' ↦ w'.1 1) w +
          phasePoissonBracket Θ (fun w' ↦ w'.2 0) w * w.1 1 ∧
      phasePoissonBracket Θ HT w =
        phasePoissonBracket Θ Hbase w +
          (φDot w - w.1 1 + ν w) * phasePoissonBracket Θ coupledPsiConstraint w +
          σ w * phasePoissonBracket Θ (case2ChiP Pcal) w ∧
      (ν w = w.1 1 - φDot w → phasePoissonBracket Θ (case2ChiP Pcal) w ≠ 0 →
        (phasePoissonBracket Θ HT w = 0 ↔
          σ w = -phasePoissonBracket Θ Hbase w / phasePoissonBracket Θ (case2ChiP Pcal) w)) := by
  intro u HT Θ Hcan Hbase
  obtain ⟨hHcan_diff, hHcan_pos0, _, hHcan_pos2, _, hHcan_vel0, _, hHcan_vel2, _⟩ :=
    case2CanHamiltonian_partials hW hwW hxDot hinv hL
  have hPφq_diff : DifferentiableAt ℝ (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0 * w'.1 1) w :=
    (diffAt_snd4_c23 w 0).mul (diffAt_fst4_c23 w 1)
  have hHbase_diff : DifferentiableAt ℝ Hbase w := hHcan_diff.add hPφq_diff
  have hHbase_pos0 : coordPosPartial 0 Hbase w =
      -deriv (fun φ' : ℝ ↦ L ![φ', w.1 1, v₀] (w.1 3, u)) (w.1 0) := by
    change coordPosPartial 0 (fun w' ↦ Hcan w' + w'.2 0 * w'.1 1) w =
      -deriv (fun φ' : ℝ ↦ L ![φ', w.1 1, v₀]
        (w.1 3, xDot ![w.1 0, w.1 1, v₀, w.1 3] (w.2 3))) (w.1 0)
    rw [coordPosPartial_add 0 hHcan_diff hPφq_diff, hHcan_pos0,
      coordPosPartial_mul 0 (diffAt_snd4_c23 w 0) (diffAt_fst4_c23 w 1),
      coordPosPartial_coordVel, coordPosPartial_coordPos]
    simp
  have hHbase_pos2 : coordPosPartial 2 Hbase w = 0 :=
    coordPosPartial_const4_c23 2 _ w fun s ↦ by
      simp [Hbase, case2BaseHamiltonian_apply, case2CanHamiltonian_apply, Function.update_of_ne]
  have hHbase_vel2 : coordVelPartial 2 Hbase w = 0 :=
    coordVelPartial_const4_c23 2 _ w fun s ↦ by
      simp [Hbase, case2BaseHamiltonian_apply, case2CanHamiltonian_apply, Function.update_of_ne]
  have hPcal_comp : DifferentiableAt ℝ
      (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ Pcal (w'.2 3) (w'.1 1) (w'.1 3) (w'.1 0)) w := by
    change DifferentiableAt ℝ
      ((fun p : ℝ × ℝ × ℝ × ℝ ↦ Pcal p.1 p.2.1 p.2.2.1 p.2.2.2) ∘
        fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ (w'.2 3, w'.1 1, w'.1 3, w'.1 0)) w
    exact hPcal.comp w ((diffAt_snd4_c23 w 3).prodMk
      ((diffAt_fst4_c23 w 1).prodMk ((diffAt_fst4_c23 w 3).prodMk (diffAt_fst4_c23 w 0))))
  have hχ_diff : DifferentiableAt ℝ (case2ChiP Pcal) w :=
    (diffAt_snd4_c23 w 1).sub hPcal_comp
  let mult : Fin 3 → (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ :=
    ![fun w' ↦ lamDot w' + μ w', fun w' ↦ φDot w' - w'.1 1 + ν w', σ]
  have hmult_diff : ∀ s : Fin 3, DifferentiableAt ℝ (mult s) w := fun s ↦ by
    fin_cases s
    · exact hlamDot.add hμ
    · exact (hφDot.sub (diffAt_fst4_c23 w 1)).add hν
    · exact hσ
  have hψ_diff : ∀ s : Fin 3, DifferentiableAt ℝ (case2PrimaryConstraints Pcal s) w := fun s ↦ by
    fin_cases s
    · exact diffAt_snd4_c23 w 2
    · exact (diffAt_snd4_c23 w 0).sub (diffAt_fst4_c23 w 2)
    · exact hχ_diff
  have hchi_pos2 : coordPosPartial 2 (case2ChiP Pcal) w = 0 :=
    coordPosPartial_const4_c23 2 _ w fun s ↦ by
      simp [case2ChiP_apply, Function.update_of_ne]
  have hchi_vel2 : coordVelPartial 2 (case2ChiP Pcal) w = 0 :=
    coordVelPartial_const4_c23 2 _ w fun s ↦ by
      simp [case2ChiP_apply, Function.update_of_ne]
  have hchi_pos0 : coordPosPartial 0 (case2ChiP Pcal) w =
      -deriv (fun φ' : ℝ ↦ Pcal (w.2 3) (w.1 1) (w.1 3) φ') (w.1 0) := by
    rw [coordPosPartial_apply]
    have heq : (fun s : ℝ ↦ case2ChiP Pcal (Function.update w.1 0 s, w.2)) =
        fun s ↦ w.2 1 - Pcal (w.2 3) (w.1 1) (w.1 3) s := funext fun s ↦ by
      simp [case2ChiP_apply, Function.update_of_ne]
    rw [heq, deriv_const_sub]
  have hbr_Lam_psi : phasePoissonBracket coupledLambdaConstraint coupledPsiConstraint w = 1 := by
    rw [bracket_coupledLambda_c23]
    change -coordPosPartial 2 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0 - w'.1 2) w = 1
    rw [coordPosPartial_sub 2 (diffAt_snd4_c23 w 0) (diffAt_fst4_c23 w 2),
      coordPosPartial_coordVel, coordPosPartial_coordPos]
    norm_num
  have hbr_Lam_chi : phasePoissonBracket coupledLambdaConstraint (case2ChiP Pcal) w = 0 := by
    rw [bracket_coupledLambda_c23, hchi_pos2, neg_zero]
  have hbr_psi_chi : phasePoissonBracket coupledPsiConstraint (case2ChiP Pcal) w =
      deriv (fun φ' : ℝ ↦ Pcal (w.2 3) (w.1 1) (w.1 3) φ') (w.1 0) := by
    rw [bracket_coupledPsi_c23, hchi_pos0, hchi_vel2]; ring
  have hbr_Pφ_Pcal : phasePoissonBracket (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0)
      (fun w' ↦ Pcal (w'.2 3) (w'.1 1) (w'.1 3) (w'.1 0)) w =
      -deriv (fun φ' : ℝ ↦ Pcal (w.2 3) (w.1 1) (w.1 3) φ') (w.1 0) := by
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
          Pcal (w'.2 3) (w'.1 1) (w'.1 3) (w'.1 0)) w =
        deriv (fun φ' : ℝ ↦ Pcal (w.2 3) (w.1 1) (w.1 3) φ') (w.1 0) := by
      rw [coordPosPartial_apply]
      have heq : (fun s : ℝ ↦ Pcal (w.2 3) (Function.update w.1 0 s 1)
            (Function.update w.1 0 s 3) (Function.update w.1 0 s 0)) =
          fun s ↦ Pcal (w.2 3) (w.1 1) (w.1 3) s := funext fun s ↦ by
        simp [Function.update_of_ne]
      rw [heq]
    rw [hp0]; ring
  have hbr_chi_Pφq :
      phasePoissonBracket (case2ChiP Pcal)
        (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0 * w'.1 1) w =
        -w.2 0 - w.1 1 * deriv (fun φ' : ℝ ↦ Pcal (w.2 3) (w.1 1) (w.1 3) φ') (w.1 0) := by
    rw [phasePoissonBracket_mul_right (case2ChiP Pcal) (diffAt_snd4_c23 w 0) (diffAt_fst4_c23 w 1)]
    have h1 : phasePoissonBracket (case2ChiP Pcal) (fun w' ↦ w'.2 0) w =
        -deriv (fun φ' : ℝ ↦ Pcal (w.2 3) (w.1 1) (w.1 3) φ') (w.1 0) := by
      rw [phasePoissonBracket_swap, phasePoissonBracket_def, Fin.sum_univ_four]
      simp
    have h2 : phasePoissonBracket (case2ChiP Pcal) (fun w' ↦ w'.1 1) w = -1 := by
      rw [phasePoissonBracket_swap, phasePoissonBracket_def, Fin.sum_univ_four]
      simp only [coordVelPartial_coordPos]
      have h0' :
          coordPosPartial (0 : Fin 4) (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 1) w = 0 := by
        rw [coordPosPartial_coordPos]; simp
      have h1' :
          coordPosPartial (1 : Fin 4) (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 1) w = 1 := by
        rw [coordPosPartial_coordPos]; simp
      have h2' :
          coordPosPartial (2 : Fin 4) (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 1) w = 0 := by
        rw [coordPosPartial_coordPos]; simp
      have h3' :
          coordPosPartial (3 : Fin 4) (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.1 1) w = 0 := by
        rw [coordPosPartial_coordPos]; simp
      have hv1 : coordVelPartial 1 (case2ChiP Pcal) w = 1 := by
        rw [coordVelPartial_apply]
        have heq : (fun s : ℝ ↦ case2ChiP Pcal (w.1, Function.update w.2 1 s)) =
            fun s ↦ s - Pcal (w.2 3) (w.1 1) (w.1 3) (w.1 0) := funext fun s ↦ by
          simp [case2ChiP_apply, Function.update_of_ne]
        rw [heq, deriv_sub_const, deriv_id'']
      rw [h0', h1', h2', h3', hv1]; ring
    rw [h1, h2]; ring
  have hΘ_pos2 : coordPosPartial 2 Θ w = 0 :=
    coordPosPartial_const4_c23 2 _ w fun s ↦ by
      change (w.2 0 - case2Theta L Pcal xDot v₀ (Function.update w.1 2 s, w.2)) = _
      have heq : (w.1, w.2) = (w.1, Function.update (Function.update w.2 0 (w.2 0)) 2 (w.2 2)) := by
        simp [Function.update_eq_self]
      have hid := case2Theta_indep_Pphi_lam L Pcal xDot v₀ w (w.2 0) s (w.2 2)
      simp only [Function.update_eq_self] at hid
      rw [hid]; rfl
  have hbr_Lam : phasePoissonBracket coupledLambdaConstraint HT w = φDot w - w.1 1 + ν w := by
    change phasePoissonBracket (case2PrimaryConstraints Pcal 0)
      (diracTotalHamiltonian Hbase mult (case2PrimaryConstraints Pcal)) w = _
    rw [phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface
        hwC hHbase_diff hmult_diff hψ_diff 0, Fin.sum_univ_three]
    have h00 : diracBracketMatrix (case2PrimaryConstraints Pcal) w 0 0 = 0 := by
      rw [diracBracketMatrix_apply, phasePoissonBracket_self]
    have h01 : diracBracketMatrix (case2PrimaryConstraints Pcal) w 0 1 = 1 := hbr_Lam_psi
    have h02 : diracBracketMatrix (case2PrimaryConstraints Pcal) w 0 2 = 0 := hbr_Lam_chi
    change phasePoissonBracket coupledLambdaConstraint Hbase w +
      (diracBracketMatrix (case2PrimaryConstraints Pcal) w 0 0 * mult 0 w +
        diracBracketMatrix (case2PrimaryConstraints Pcal) w 0 1 * mult 1 w +
        diracBracketMatrix (case2PrimaryConstraints Pcal) w 0 2 * mult 2 w) = _
    rw [h00, h01, h02, bracket_coupledLambda_c23, hHbase_pos2]
    simp [mult]
  have hbr_psi : phasePoissonBracket coupledPsiConstraint HT w =
      deriv (fun φ' : ℝ ↦ L ![φ', w.1 1, v₀] (w.1 3, u)) (w.1 0) - lamDot w - μ w -
        σ w * phasePoissonBracket (fun w' ↦ w'.2 0)
          (fun w' ↦ Pcal (w'.2 3) (w'.1 1) (w'.1 3) (w'.1 0)) w := by
    change phasePoissonBracket (case2PrimaryConstraints Pcal 1)
      (diracTotalHamiltonian Hbase mult (case2PrimaryConstraints Pcal)) w = _
    rw [phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface
        hwC hHbase_diff hmult_diff hψ_diff 1, Fin.sum_univ_three]
    have h10 : diracBracketMatrix (case2PrimaryConstraints Pcal) w 1 0 = -1 := by
      rw [diracBracketMatrix_apply]
      change phasePoissonBracket coupledPsiConstraint coupledLambdaConstraint w = -1
      rw [phasePoissonBracket_swap, hbr_Lam_psi]
    have h11 : diracBracketMatrix (case2PrimaryConstraints Pcal) w 1 1 = 0 := by
      rw [diracBracketMatrix_apply, phasePoissonBracket_self]
    have h12 : diracBracketMatrix (case2PrimaryConstraints Pcal) w 1 2 =
        deriv (fun φ' : ℝ ↦ Pcal (w.2 3) (w.1 1) (w.1 3) φ') (w.1 0) := hbr_psi_chi
    change phasePoissonBracket coupledPsiConstraint Hbase w +
      (diracBracketMatrix (case2PrimaryConstraints Pcal) w 1 0 * mult 0 w +
        diracBracketMatrix (case2PrimaryConstraints Pcal) w 1 1 * mult 1 w +
        diracBracketMatrix (case2PrimaryConstraints Pcal) w 1 2 * mult 2 w) = _
    rw [h10, h11, h12, bracket_coupledPsi_c23, hHbase_pos0, hHbase_vel2, hbr_Pφ_Pcal]
    have hm2 : mult 2 w = σ w := rfl
    rw [hm2]; simp only [mult, Matrix.cons_val_zero, zero_mul, add_zero]; ring
  have hbr_chi : phasePoissonBracket (case2ChiP Pcal) HT w =
      -Θ w - (φDot w - w.1 1 + ν w) *
        deriv (fun φ' : ℝ ↦ Pcal (w.2 3) (w.1 1) (w.1 3) φ') (w.1 0) := by
    change phasePoissonBracket (case2PrimaryConstraints Pcal 2)
      (diracTotalHamiltonian Hbase mult (case2PrimaryConstraints Pcal)) w = _
    rw [phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface
        hwC hHbase_diff hmult_diff hψ_diff 2, Fin.sum_univ_three]
    have h20 : diracBracketMatrix (case2PrimaryConstraints Pcal) w 2 0 = 0 := by
      rw [diracBracketMatrix_apply]
      change phasePoissonBracket (case2ChiP Pcal) coupledLambdaConstraint w = 0
      rw [phasePoissonBracket_swap, hbr_Lam_chi, neg_zero]
    have h21 : diracBracketMatrix (case2PrimaryConstraints Pcal) w 2 1 =
        -deriv (fun φ' : ℝ ↦ Pcal (w.2 3) (w.1 1) (w.1 3) φ') (w.1 0) := by
      rw [diracBracketMatrix_apply]
      change phasePoissonBracket (case2ChiP Pcal) coupledPsiConstraint w = _
      rw [phasePoissonBracket_swap, hbr_psi_chi]
    have h22 : diracBracketMatrix (case2PrimaryConstraints Pcal) w 2 2 = 0 := by
      rw [diracBracketMatrix_apply, phasePoissonBracket_self]
    have hchi_Hbase : phasePoissonBracket (case2ChiP Pcal) Hbase w = -Θ w := by
      change phasePoissonBracket (case2ChiP Pcal) (fun w' ↦ Hcan w' + w'.2 0 * w'.1 1) w = _
      rw [phasePoissonBracket_add_right (case2ChiP Pcal) hHcan_diff hPφq_diff, hbr_chi_Pφq]
      dsimp only [Θ, case2SecondaryConstraint, case2Theta]; ring
    change phasePoissonBracket (case2ChiP Pcal) Hbase w +
      (diracBracketMatrix (case2PrimaryConstraints Pcal) w 2 0 * mult 0 w +
        diracBracketMatrix (case2PrimaryConstraints Pcal) w 2 1 * mult 1 w +
        diracBracketMatrix (case2PrimaryConstraints Pcal) w 2 2 * mult 2 w) = _
    rw [h20, h21, h22, hchi_Hbase]
    simp only [mult, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, add_zero, zero_add]; ring
  have hΘ_Hbase : phasePoissonBracket Θ Hbase w =
      phasePoissonBracket Θ Hcan w +
        w.2 0 * phasePoissonBracket Θ (fun w' ↦ w'.1 1) w +
        phasePoissonBracket Θ (fun w' ↦ w'.2 0) w * w.1 1 := by
    change phasePoissonBracket Θ (fun w' ↦ Hcan w' + w'.2 0 * w'.1 1) w = _
    rw [phasePoissonBracket_add_right Θ hHcan_diff hPφq_diff,
      phasePoissonBracket_mul_right Θ (diffAt_snd4_c23 w 0) (diffAt_fst4_c23 w 1)]
    ring
  have hΘ_HT : phasePoissonBracket Θ HT w =
      phasePoissonBracket Θ Hbase w +
        (φDot w - w.1 1 + ν w) * phasePoissonBracket Θ coupledPsiConstraint w +
        σ w * phasePoissonBracket Θ (case2ChiP Pcal) w := by
    change phasePoissonBracket Θ
      (diracTotalHamiltonian Hbase mult (case2PrimaryConstraints Pcal)) w = _
    have htot : diracTotalHamiltonian Hbase mult (case2PrimaryConstraints Pcal) =
        fun w' ↦ Hbase w' + ∑ s : Fin 3, mult s w' * case2PrimaryConstraints Pcal s w' := rfl
    rw [htot, phasePoissonBracket_add_right Θ hHbase_diff
        (DifferentiableAt.fun_sum fun s _ ↦ (hmult_diff s).fun_mul (hψ_diff s)),
      phasePoissonBracket_finset_sum_right Finset.univ Θ
        (G := fun s w' ↦ mult s w' * case2PrimaryConstraints Pcal s w')
        fun s _ ↦ (hmult_diff s).fun_mul (hψ_diff s),
      Fin.sum_univ_three]
    have hs0 := phasePoissonBracket_mul_of_weakEqOn_zero (F := Θ) hwC
      (fun w' hw' ↦ mem_constraintSurface.mp hw' 0) (hψ_diff 0) (hmult_diff 0)
    have hs1 := phasePoissonBracket_mul_of_weakEqOn_zero (F := Θ) hwC
      (fun w' hw' ↦ mem_constraintSurface.mp hw' 1) (hψ_diff 1) (hmult_diff 1)
    have hs2 := phasePoissonBracket_mul_of_weakEqOn_zero (F := Θ) hwC
      (fun w' hw' ↦ mem_constraintSurface.mp hw' 2) (hψ_diff 2) (hmult_diff 2)
    have hΘ_Lam : phasePoissonBracket Θ (case2PrimaryConstraints Pcal 0) w = 0 := by
      change phasePoissonBracket Θ coupledLambdaConstraint w = 0
      rw [phasePoissonBracket_swap, bracket_coupledLambda_c23, hΘ_pos2, neg_zero, neg_zero]
    rw [hs0, hs1, hs2, hΘ_Lam, zero_mul, zero_add]
    change phasePoissonBracket Θ Hbase w +
      (phasePoissonBracket Θ coupledPsiConstraint w * (φDot w - w.1 1 + ν w) +
        phasePoissonBracket Θ (case2ChiP Pcal) w * σ w) = _
    ring
  refine ⟨hbr_Lam, hbr_psi, hbr_chi, hΘ_Hbase, hΘ_HT, fun hν_eq hσ_ne ↦ ?_⟩
  have hzero : φDot w - w.1 1 + (w.1 1 - φDot w) = 0 := by ring
  rw [hΘ_HT, hν_eq, hzero, zero_mul, add_zero]
  field_simp [hσ_ne]
  constructor <;> intro h <;> linarith

/-- Determinant of the $4 \times 4$ Dirac bracket matrix for $(\Lambda, \psi, \chi_p, \Theta)$ in
Case 2 (Section 4.4, lines 782–803): whenever $\mathcal{P}$ and $\theta$ are independent of
$(\lambda, P_\lambda)$, $\det D_4(w) = \{\chi_p, \Theta\}(w)^2$, which is non-zero whenever
$\{\Theta, \chi_p\}(w) \neq 0$ (all four constraints second-class). -/
theorem det_diracBracketMatrix_case2AllConstraints (L : (Fin 3 → ℝ) → ℝ × ℝ → ℝ)
    (Pcal : ℝ → ℝ → ℝ → ℝ → ℝ) (xDot : (Fin 4 → ℝ) → ℝ → ℝ) (v₀ : ℝ)
    (w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    (diracBracketMatrix (case2AllConstraints L Pcal xDot v₀) w).det =
      (phasePoissonBracket (case2ChiP Pcal) (case2SecondaryConstraint L Pcal xDot v₀) w) ^ 2 := by
  let ψ4 := case2AllConstraints L Pcal xDot v₀
  let D := diracBracketMatrix ψ4 w
  let Θ := case2SecondaryConstraint L Pcal xDot v₀
  have hχ_pos2 : coordPosPartial 2 (case2ChiP Pcal) w = 0 :=
    coordPosPartial_const4_c23 2 _ w fun s ↦ by simp [case2ChiP_apply, Function.update_of_ne]
  have hΘ_pos2 : coordPosPartial 2 Θ w = 0 :=
    coordPosPartial_const4_c23 2 _ w fun s ↦ by
      change (w.2 0 - case2Theta L Pcal xDot v₀ (Function.update w.1 2 s, w.2)) = _
      have hid := case2Theta_indep_Pphi_lam L Pcal xDot v₀ w (w.2 0) s (w.2 2)
      simp only [Function.update_eq_self] at hid
      rw [hid]; rfl
  have h00 : D 0 0 = 0 := by dsimp only [D]; rw [diracBracketMatrix_apply, phasePoissonBracket_self]
  have h01 : D 0 1 = 1 := by
    dsimp only [D]; rw [diracBracketMatrix_apply]
    change phasePoissonBracket coupledLambdaConstraint coupledPsiConstraint w = 1
    rw [bracket_coupledLambda_c23]
    change -coordPosPartial 2 (fun w' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ w'.2 0 - w'.1 2) w = 1
    rw [coordPosPartial_sub 2 (diffAt_snd4_c23 w 0) (diffAt_fst4_c23 w 2),
      coordPosPartial_coordVel, coordPosPartial_coordPos]
    norm_num
  have h02 : D 0 2 = 0 := by
    dsimp only [D]; rw [diracBracketMatrix_apply]
    change phasePoissonBracket coupledLambdaConstraint (case2ChiP Pcal) w = 0
    rw [bracket_coupledLambda_c23, hχ_pos2, neg_zero]
  have h03 : D 0 3 = 0 := by
    dsimp only [D]; rw [diracBracketMatrix_apply]
    change phasePoissonBracket coupledLambdaConstraint Θ w = 0
    rw [bracket_coupledLambda_c23, hΘ_pos2, neg_zero]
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

end Case2

end Papers.arxiv_2211_14319
