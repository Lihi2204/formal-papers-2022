module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amit Acharya, "A dual variational principle for nonlinear dislocation dynamics",
arXiv:2211.00079 (2022-10-27), https://arxiv.org/abs/2211.00079. Original paper copyright
(c) 2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_00079.VariationalCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Dual Variational Principle for Initial-Boundary Value PDE Systems: Setup and Legendre Transform

This module formalizes the first half of Section 5 (`\label{sec:nonlin_bc}`, lines 281–352) of
Amit Acharya, *A dual variational principle for nonlinear dislocation dynamics*: the first-order
PDE system, the prescribed initial and boundary conditions, the pre-action functional
$\widehat{S}[u, B, C, \lambda, \gamma, \rho]$, the
dual arrays $(P, L, F)$, the modified potential $M(U, L, x, t)$, its Legendre transform
$M^*(P, L, x, t)$ together with its partial derivative identities, and the interior dual action
$S[\lambda, \gamma, \rho]$.

## Main declarations

* **First-order PDE system and IBVP conditions**:
  `ibvpEvolutionResidual`, `ibvpGradResidual`, `ibvpHessResidual`, `IsIbvpInteriorSolution`,
  `ibvpTractionFlux`, `IsIbvpInitialCondition`, `IsIbvpTractionCondition`,
  `IsIbvpDirichletCondition`, `IsIbvpGradCondition`, `IsIbvpSolution`.
* **Pre-action, dual operators, and Legendre transform**:
  `IbvpPrimalSpace`, `IbvpDualMultiplierSpace`, `ibvpPairingUP`, `ibvpPairingLF`,
  `ibvpPairingUPLeftCLM`, `ibvpPairingUPRightCLM`, `ibvpPairingLFLeftCLM`,
  `ibvpPairingLFRightCLM`, `ibvpPreActionIntegrand`, `ibvpPreAction`, `ibvpDualL`,
  `ibvpDualL_variation`, `ibvpDualP`, `ibvpDualP_variation`, `ibvpNonlinearFlux`,
  `ibvpPotentialM`, `ibvpPreActionIntegrand_eq_neg_pairing_add_potentialM`,
  `IsIbvpStationaryPrimal`, `ibvpLegendreM`, `hasFDerivAt_ibvpLegendreM`,
  `hasFDerivAt_ibvpLegendreM_left`, `hasFDerivAt_ibvpLegendreM_right`, `ibvpInteriorDualAction`,
  `ibvpPreAction_eq_ibvpInteriorDualAction`.

## Source correspondence

* `Dislocations_dual.tex` (`arXiv:2211.00079v1`), Section 5
  (`\label{sec:nonlin_bc}`, lines 281–352):
  - First-order PDE system `\label{eq:H-J_ibc}` (lines 284–290): `ibvpEvolutionResidual`,
    `ibvpGradResidual`, `ibvpHessResidual`, `IsIbvpInteriorSolution`.
  - Initial and boundary conditions `\label{eq:ibc}` (lines 296–304): `ibvpTractionFlux`,
    `IsIbvpInitialCondition`, `IsIbvpTractionCondition`, `IsIbvpDirichletCondition`,
    `IsIbvpGradCondition`, `IsIbvpSolution`.
  - Pre-action $\widehat{S}[u, B, C, \lambda, \gamma, \rho]$ (lines 311–316):
    `ibvpPreActionIntegrand`, `ibvpPreAction`.
  - Dual variables $L, P, F$, potential $M(U, L, x, t)$, primal stationarity
    $\partial_U M(U_H, L, x, t) = P$, Legendre transform $M^*(P, L, x, t)$, partial derivative
    identities $\partial_P M^* = U_H$, $\partial_L M^* = F(U_H)$, and interior dual functional
    $S[\lambda, \gamma, \rho]$ (lines 321–352): `ibvpDualL`, `ibvpDualP`, `ibvpNonlinearFlux`,
    `ibvpPotentialM`, `IsIbvpStationaryPrimal`, `ibvpLegendreM`, `hasFDerivAt_ibvpLegendreM`,
    `hasFDerivAt_ibvpLegendreM_left`, `hasFDerivAt_ibvpLegendreM_right`, `ibvpInteriorDualAction`.

## Formalization Notes

* Display typo note on `Dislocations_dual.tex`
  (`arXiv:2211.00079v1`, Section 5, line 368): the collected boundary integral for $\delta\lambda_I$
  writes $(\mathbb{M}_{jk} \mathfrak{A}_{Ij}(U_H) + u^H_J \mathbb{B}_{IJk} +
  \mathbb{C}_{IJik} B^H_{JI}) n_k$, whereas integration by parts of line 359
  ($\mathfrak{A}_{Ik}(U_H) \partial_k \delta\lambda_I$) and line 358
  ($B^H_{Ii} \mathbb{C}_{JIil} \partial_l \delta\lambda_J$) yields
  $(\mathfrak{A}_{Ik}(U_H) + \mathbb{B}_{IJk} u^H_J + \mathbb{C}_{IJik} B^H_{Ji}) n_k$, matching
  the traction boundary condition `\label{eq:ibc}` (lines 299–300) and canceling the
  $\partial\Omega_\tau$ boundary term in `\label{eq:S_ibvp}` (line 379).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2211_00079

/-! ### First-Order PDE System and IBVP Conditions -/

section IbvpEquations

/-- Pointwise array space $(u_I, B_{Ii}, C_{Iij})$ for the first-order IBVP system. -/
abbrev IbvpPrimalSpace (d n : ℕ) :=
  (Fin n → ℝ) × (Fin n → Fin d → ℝ) × (Fin n → Fin d → Fin d → ℝ)

/-- Pointwise multiplier/flux space $(\lambda_I, -\partial_k \lambda_I)$ or
$(\mathfrak{f}_I, \mathfrak{A}_{Ik})$ for the first-order IBVP system. -/
abbrev IbvpDualMultiplierSpace (d n : ℕ) :=
  (Fin n → ℝ) × (Fin n → Fin d → ℝ)

variable {d n : ℕ}
  (A_const : Fin n → Fin n → ℝ) (B_const : Fin n → Fin n → Fin d → ℝ)
  (C_const : Fin n → Fin n → Fin d → Fin d → ℝ)
  (f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ)
  (A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
    Fin n → Fin d → ℝ)
  (Ω Γ_τ Γ_u Γ_grad : Set (EuclideanSpace ℝ (Fin d)))
  (D : MeasureTheory.GaussGreenBundle d) (T : ℝ)
  (u_init : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
  (τ_bar u_bdry : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
  (B_bdry : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
  (u : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
  (B : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
  (C : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ)

/-- Evolution equation residual at spacetime point `p` and component `I` in `\label{eq:H-J_ibc}`:
$\partial_t u_I - \bigl(\mathbb{A}_{IJ} u_J + \mathbb{B}_{IJk} \partial_k u_J +
\mathbb{C}_{IJkl} \partial_l B_{Jk} + \mathfrak{f}_I(u, B, C) +
\partial_k (\mathfrak{A}_{Ik}(u, B, C))\bigr)$. -/
def ibvpEvolutionResidual (p : EuclideanSpace ℝ (Fin d) × ℝ) (I : Fin n) : ℝ :=
  timePartial (fun q ↦ u q I) p -
    ((∑ J : Fin n, A_const I J * u p J) +
      (∑ J : Fin n, ∑ k : Fin d, B_const I J k * spacePartial k (fun q ↦ u q J) p) +
      (∑ J : Fin n, ∑ k : Fin d, ∑ l : Fin d,
        C_const I J k l * spacePartial l (fun q ↦ B q J k) p) +
      f_nl (u p) (B p) (C p) I +
      ∑ k : Fin d, spacePartial k (fun q ↦ A_nl (u q) (B q) (C q) I k) p)

@[simp, grind =] theorem ibvpEvolutionResidual_apply
    (p : EuclideanSpace ℝ (Fin d) × ℝ) (I : Fin n) :
    ibvpEvolutionResidual A_const B_const C_const f_nl A_nl u B C p I =
      timePartial (fun q ↦ u q I) p -
        ((∑ J : Fin n, A_const I J * u p J) +
          (∑ J : Fin n, ∑ k : Fin d, B_const I J k * spacePartial k (fun q ↦ u q J) p) +
          (∑ J : Fin n, ∑ k : Fin d, ∑ l : Fin d,
            C_const I J k l * spacePartial l (fun q ↦ B q J k) p) +
          f_nl (u p) (B p) (C p) I +
          ∑ k : Fin d, spacePartial k (fun q ↦ A_nl (u q) (B q) (C q) I k) p) := by rfl

/-- Gradient compatibility residual $\partial_i u_I(p) - B_{Ii}(p)$ in `\label{eq:H-J_ibc}`. -/
def ibvpGradResidual (p : EuclideanSpace ℝ (Fin d) × ℝ) (I : Fin n) (i : Fin d) : ℝ :=
  spacePartial i (fun q ↦ u q I) p - B p I i

@[simp, grind =] theorem ibvpGradResidual_apply
    (p : EuclideanSpace ℝ (Fin d) × ℝ) (I : Fin n) (i : Fin d) :
    ibvpGradResidual u B p I i = spacePartial i (fun q ↦ u q I) p - B p I i := by rfl

/-- Second-gradient compatibility residual $\partial_j B_{Ii}(p) - C_{Iij}(p)$ in
`\label{eq:H-J_ibc}`. -/
def ibvpHessResidual (p : EuclideanSpace ℝ (Fin d) × ℝ) (I : Fin n) (i j : Fin d) : ℝ :=
  spacePartial j (fun q ↦ B q I i) p - C p I i j

@[simp, grind =] theorem ibvpHessResidual_apply
    (p : EuclideanSpace ℝ (Fin d) × ℝ) (I : Fin n) (i j : Fin d) :
    ibvpHessResidual B C p I i j = spacePartial j (fun q ↦ B q I i) p - C p I i j := by rfl

/-- Predicate asserting that `(u, B, C)` satisfies all three first-order PDE equations
`\label{eq:H-J_ibc}` everywhere on the open space-time cylinder `Ω ×ˢ Ioo 0 T`. -/
def IsIbvpInteriorSolution : Prop :=
  (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ I : Fin n,
    ibvpEvolutionResidual A_const B_const C_const f_nl A_nl u B C (x, t) I = 0) ∧
  (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ (I : Fin n) (i : Fin d),
    ibvpGradResidual u B (x, t) I i = 0) ∧
  (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ (I : Fin n) (i j : Fin d),
    ibvpHessResidual B C (x, t) I i j = 0)

@[simp, grind =] theorem isIbvpInteriorSolution_iff :
    IsIbvpInteriorSolution A_const B_const C_const f_nl A_nl Ω T u B C ↔
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ I : Fin n,
        ibvpEvolutionResidual A_const B_const C_const f_nl A_nl u B C (x, t) I = 0) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ (I : Fin n) (i : Fin d),
        ibvpGradResidual u B (x, t) I i = 0) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ (I : Fin n) (i j : Fin d),
        ibvpHessResidual B C (x, t) I i j = 0) := by rfl

/-- Boundary normal flux tensor $\mathfrak{A}_{Ik}(u, B, C) + \mathbb{B}_{IJk} u_J +
\mathbb{C}_{IJik} B_{Ji}$ appearing in `\label{eq:ibc}`. -/
def ibvpTractionFlux (u₀ : Fin n → ℝ) (B₀ : Fin n → Fin d → ℝ)
    (C₀ : Fin n → Fin d → Fin d → ℝ) (I : Fin n) (k : Fin d) : ℝ :=
  A_nl u₀ B₀ C₀ I k + (∑ J : Fin n, B_const I J k * u₀ J) +
    (∑ J : Fin n, ∑ i : Fin d, C_const I J i k * B₀ J i)

@[simp, grind =] theorem ibvpTractionFlux_apply (u₀ : Fin n → ℝ) (B₀ : Fin n → Fin d → ℝ)
    (C₀ : Fin n → Fin d → Fin d → ℝ) (I : Fin n) (k : Fin d) :
    ibvpTractionFlux B_const C_const A_nl u₀ B₀ C₀ I k =
      A_nl u₀ B₀ C₀ I k + (∑ J : Fin n, B_const I J k * u₀ J) +
        (∑ J : Fin n, ∑ i : Fin d, C_const I J i k * B₀ J i) := by rfl

/-- Initial condition $u_I(x, 0) = \overline{u}^{(i)}_I(x)$ for $x \in \Omega$ in
`\label{eq:ibc}`. -/
def IsIbvpInitialCondition : Prop :=
  ∀ x ∈ Ω, ∀ I : Fin n, u (x, 0) I = u_init x I

@[simp, grind =] theorem isIbvpInitialCondition_iff :
    IsIbvpInitialCondition Ω u_init u ↔ ∀ x ∈ Ω, ∀ I : Fin n, u (x, 0) I = u_init x I := by rfl

/-- Traction/flux boundary condition $\sum_k \mathrm{flux}_{Ik} n_k = \overline{\tau}_I$ on
$(\partial\Omega \cap \Gamma_\tau) \times (0, T)$ in `\label{eq:ibc}`. -/
def IsIbvpTractionCondition : Prop :=
  ∀ y ∈ frontier Ω ∩ Γ_τ, ∀ t ∈ Ioo 0 T, ∀ I : Fin n,
    ∑ k : Fin d, ibvpTractionFlux B_const C_const A_nl (u (y, t)) (B (y, t)) (C (y, t)) I k *
      D.outwardNormal y k = τ_bar (y, t) I

@[simp, grind =] theorem isIbvpTractionCondition_iff :
    IsIbvpTractionCondition B_const C_const A_nl Ω Γ_τ D T τ_bar u B C ↔
      ∀ y ∈ frontier Ω ∩ Γ_τ, ∀ t ∈ Ioo 0 T, ∀ I : Fin n,
        ∑ k : Fin d, ibvpTractionFlux B_const C_const A_nl (u (y, t)) (B (y, t)) (C (y, t)) I k *
          D.outwardNormal y k = τ_bar (y, t) I := by rfl

/-- Dirichlet boundary condition $u_I(y, t) = \overline{u}^{(b)}_I(y, t)$ on
$(\partial\Omega \cap \Gamma_u) \times (0, T)$ in `\label{eq:ibc}`. -/
def IsIbvpDirichletCondition : Prop :=
  ∀ y ∈ frontier Ω ∩ Γ_u, ∀ t ∈ Ioo 0 T, ∀ I : Fin n, u (y, t) I = u_bdry (y, t) I

@[simp, grind =] theorem isIbvpDirichletCondition_iff :
    IsIbvpDirichletCondition Ω Γ_u T u_bdry u ↔
      ∀ y ∈ frontier Ω ∩ Γ_u, ∀ t ∈ Ioo 0 T, ∀ I : Fin n, u (y, t) I = u_bdry (y, t) I := by rfl

/-- Gradient boundary condition $B_{Ii}(y, t) = \overline{B}_{Ii}(y, t)$ on
$(\partial\Omega \cap \Gamma_{\nabla u}) \times (0, T)$ in `\label{eq:ibc}`. -/
def IsIbvpGradCondition : Prop :=
  ∀ y ∈ frontier Ω ∩ Γ_grad, ∀ t ∈ Ioo 0 T, ∀ (I : Fin n) (i : Fin d),
    B (y, t) I i = B_bdry (y, t) I i

@[simp, grind =] theorem isIbvpGradCondition_iff :
    IsIbvpGradCondition Ω Γ_grad T B_bdry B ↔
      ∀ y ∈ frontier Ω ∩ Γ_grad, ∀ t ∈ Ioo 0 T, ∀ (I : Fin n) (i : Fin d),
        B (y, t) I i = B_bdry (y, t) I i := by rfl

/-- Complete initial-boundary value problem solution predicate combining `\label{eq:H-J_ibc}`
and all four initial/boundary conditions in `\label{eq:ibc}`. -/
def IsIbvpSolution : Prop :=
  IsIbvpInteriorSolution A_const B_const C_const f_nl A_nl Ω T u B C ∧
  IsIbvpInitialCondition Ω u_init u ∧
  IsIbvpTractionCondition B_const C_const A_nl Ω Γ_τ D T τ_bar u B C ∧
  IsIbvpDirichletCondition Ω Γ_u T u_bdry u ∧
  IsIbvpGradCondition Ω Γ_grad T B_bdry B

@[simp, grind =] theorem isIbvpSolution_iff :
    IsIbvpSolution A_const B_const C_const f_nl A_nl Ω Γ_τ Γ_u Γ_grad D T
        u_init τ_bar u_bdry B_bdry u B C ↔
      IsIbvpInteriorSolution A_const B_const C_const f_nl A_nl Ω T u B C ∧
      IsIbvpInitialCondition Ω u_init u ∧
      IsIbvpTractionCondition B_const C_const A_nl Ω Γ_τ D T τ_bar u B C ∧
      IsIbvpDirichletCondition Ω Γ_u T u_bdry u ∧
      IsIbvpGradCondition Ω Γ_grad T B_bdry B := by rfl

end IbvpEquations

/-! ### Pairings, Pre-Action `\widehat{S}`, Dual Operators `(P, L, F)`, and Legendre Transform
`M^*` -/

section LegendreAndPreAction

variable {d n : ℕ}

/-- Canonical Euclidean pairing $U \cdot P = u_I P^{(u)}_I + B_{Ii} P^{(B)}_{Ii} +
C_{Iij} P^{(C)}_{Iij}$ on `IbvpPrimalSpace d n`. -/
def ibvpPairingUP (U P : IbvpPrimalSpace d n) : ℝ :=
  (∑ I : Fin n, U.1 I * P.1 I) +
    (∑ I : Fin n, ∑ i : Fin d, U.2.1 I i * P.2.1 I i) +
    (∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d, U.2.2 I i j * P.2.2 I i j)

@[simp, grind =] theorem ibvpPairingUP_apply (U P : IbvpPrimalSpace d n) :
    ibvpPairingUP U P =
      (∑ I : Fin n, U.1 I * P.1 I) +
        (∑ I : Fin n, ∑ i : Fin d, U.2.1 I i * P.2.1 I i) +
        (∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d, U.2.2 I i j * P.2.2 I i j) := by rfl

theorem ibvpPairingUP_comm (U P : IbvpPrimalSpace d n) :
    ibvpPairingUP U P = ibvpPairingUP P U := by
  simp only [ibvpPairingUP_apply, mul_comm]

theorem ibvpPairingUP_add_right (U P₁ P₂ : IbvpPrimalSpace d n) :
    ibvpPairingUP U (P₁ + P₂) = ibvpPairingUP U P₁ + ibvpPairingUP U P₂ := by
  simp only [ibvpPairingUP_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
  ring

theorem ibvpPairingUP_add_left (U₁ U₂ P : IbvpPrimalSpace d n) :
    ibvpPairingUP (U₁ + U₂) P = ibvpPairingUP U₁ P + ibvpPairingUP U₂ P := by
  rw [ibvpPairingUP_comm, ibvpPairingUP_add_right, ibvpPairingUP_comm P U₁, ibvpPairingUP_comm P U₂]

theorem ibvpPairingUP_smul_right (c : ℝ) (U P : IbvpPrimalSpace d n) :
    ibvpPairingUP U (c • P) = c * ibvpPairingUP U P := by
  simp only [ibvpPairingUP_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_add]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun I _ ↦ by ring
    · refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring

theorem ibvpPairingUP_smul_left (c : ℝ) (U P : IbvpPrimalSpace d n) :
    ibvpPairingUP (c • U) P = c * ibvpPairingUP U P := by
  rw [ibvpPairingUP_comm, ibvpPairingUP_smul_right, ibvpPairingUP_comm]

/-- Continuous linear functional $P \mapsto \mathrm{ibvpPairingUP}\,U\,P$ on
`IbvpPrimalSpace d n`. -/
def ibvpPairingUPLeftCLM (U : IbvpPrimalSpace d n) : IbvpPrimalSpace d n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P ↦ ibvpPairingUP U P
      map_add' := ibvpPairingUP_add_right U
      map_smul' := fun c P ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ibvpPairingUP_smul_right] }

@[simp, grind =] theorem ibvpPairingUPLeftCLM_apply (U P : IbvpPrimalSpace d n) :
    ibvpPairingUPLeftCLM U P = ibvpPairingUP U P := by rfl

/-- Continuous linear functional $U \mapsto \mathrm{ibvpPairingUP}\,U\,P$ on
`IbvpPrimalSpace d n`. -/
def ibvpPairingUPRightCLM (P : IbvpPrimalSpace d n) : IbvpPrimalSpace d n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U ↦ ibvpPairingUP U P
      map_add' := fun U₁ U₂ ↦ ibvpPairingUP_add_left U₁ U₂ P
      map_smul' := fun c U ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ibvpPairingUP_smul_left] }

@[simp, grind =] theorem ibvpPairingUPRightCLM_apply (P U : IbvpPrimalSpace d n) :
    ibvpPairingUPRightCLM P U = ibvpPairingUP U P := by rfl

private lemma hasFDerivAt_ibvpPairingUP_bilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → IbvpPrimalSpace d n} {f' g' : E →L[ℝ] IbvpPrimalSpace d n}
    {x : E} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ ibvpPairingUP (f y) (g y))
      (((ibvpPairingUPRightCLM (g x)).comp f') + ((ibvpPairingUPLeftCLM (f x)).comp g')) x := by
  have h1 : ∀ I : Fin n, HasFDerivAt (fun y ↦ (f y).1 I * (g y).1 I)
      (((f x).1 I) • ((ContinuousLinearMap.proj I).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp g')) +
        ((g x).1 I) • ((ContinuousLinearMap.proj I).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp f'))) x := by
    intro I
    have hf1 : HasFDerivAt (fun y ↦ (f y).1 I) _ x :=
      ((ContinuousLinearMap.proj I).hasFDerivAt.comp x
        ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp x hf)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp [ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst'])
    have hg1 : HasFDerivAt (fun y ↦ (g y).1 I) _ x :=
      ((ContinuousLinearMap.proj I).hasFDerivAt.comp x
        ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp x hg)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp [ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst'])
    exact HasFDerivAt.mul hf1 hg1
  have h2 : ∀ (I : Fin n) (i : Fin d), HasFDerivAt (fun y ↦ (f y).2.1 I i * (g y).2.1 I i)
      (((f x).2.1 I i) • ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.proj I).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp g')))) +
        ((g x).2.1 I i) • ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.proj I).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp f'))))) x := by
    intro I i
    have hf2 : HasFDerivAt (fun y ↦ (f y).2.1 I i) _ x :=
      ((ContinuousLinearMap.proj i).hasFDerivAt.comp x
        ((ContinuousLinearMap.proj I).hasFDerivAt.comp x
          ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp x
            ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp x hf)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp [ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd'])
    have hg2 : HasFDerivAt (fun y ↦ (g y).2.1 I i) _ x :=
      ((ContinuousLinearMap.proj i).hasFDerivAt.comp x
        ((ContinuousLinearMap.proj I).hasFDerivAt.comp x
          ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp x
            ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp x hg)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp [ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd'])
    exact HasFDerivAt.mul hf2 hg2
  have h3 : ∀ (I : Fin n) (i j : Fin d), HasFDerivAt (fun y ↦ (f y).2.2 I i j * (g y).2.2 I i j)
      (((f x).2.2 I i j) • ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp
          ((ContinuousLinearMap.proj I).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp g'))))) +
        ((g x).2.2 I i j) • ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp
          ((ContinuousLinearMap.proj I).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp
              ((ContinuousLinearMap.snd ℝ _ _).comp f')))))) x := by
    intro I i j
    have hf3 : HasFDerivAt (fun y ↦ (f y).2.2 I i j) _ x :=
      ((ContinuousLinearMap.proj j).hasFDerivAt.comp x
        ((ContinuousLinearMap.proj i).hasFDerivAt.comp x
          ((ContinuousLinearMap.proj I).hasFDerivAt.comp x
            ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp x
              ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp x hf))))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp [ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd'])
    have hg3 : HasFDerivAt (fun y ↦ (g y).2.2 I i j) _ x :=
      ((ContinuousLinearMap.proj j).hasFDerivAt.comp x
        ((ContinuousLinearMap.proj i).hasFDerivAt.comp x
          ((ContinuousLinearMap.proj I).hasFDerivAt.comp x
            ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp x
              ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp x hg))))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp [ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd'])
    exact HasFDerivAt.mul hf3 hg3
  have hs1 : HasFDerivAt (fun y ↦ ∑ I : Fin n, (f y).1 I * (g y).1 I) _ x :=
    HasFDerivAt.fun_sum fun I _ ↦ h1 I
  have hs2 : HasFDerivAt (fun y ↦ ∑ I : Fin n, ∑ i : Fin d, (f y).2.1 I i * (g y).2.1 I i) _ x :=
    HasFDerivAt.fun_sum fun I _ ↦ HasFDerivAt.fun_sum fun i _ ↦ h2 I i
  have hs3 : HasFDerivAt
      (fun y ↦ ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d, (f y).2.2 I i j * (g y).2.2 I i j) _ x :=
    HasFDerivAt.fun_sum fun I _ ↦
      HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ h3 I i j
  refine ((hs1.add hs2).add hs3).congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_comm, Finset.sum_add_distrib, ibvpPairingUPLeftCLM_apply,
    ibvpPairingUPRightCLM_apply, ibvpPairingUP_apply]
  ring

/-- Canonical Euclidean pairing $L \cdot F = L^{(1)}_I F^{(1)}_I + L^{(2)}_{Ik} F^{(2)}_{Ik}$ on
`IbvpDualMultiplierSpace d n`. -/
def ibvpPairingLF (L F : IbvpDualMultiplierSpace d n) : ℝ :=
  (∑ I : Fin n, L.1 I * F.1 I) + (∑ I : Fin n, ∑ k : Fin d, L.2 I k * F.2 I k)

@[simp, grind =] theorem ibvpPairingLF_apply (L F : IbvpDualMultiplierSpace d n) :
    ibvpPairingLF L F =
      (∑ I : Fin n, L.1 I * F.1 I) + (∑ I : Fin n, ∑ k : Fin d, L.2 I k * F.2 I k) := by rfl

theorem ibvpPairingLF_comm (L F : IbvpDualMultiplierSpace d n) :
    ibvpPairingLF L F = ibvpPairingLF F L := by
  simp only [ibvpPairingLF_apply, mul_comm]

theorem ibvpPairingLF_add_right (L F₁ F₂ : IbvpDualMultiplierSpace d n) :
    ibvpPairingLF L (F₁ + F₂) = ibvpPairingLF L F₁ + ibvpPairingLF L F₂ := by
  simp only [ibvpPairingLF_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
  ring

theorem ibvpPairingLF_add_left (L₁ L₂ F : IbvpDualMultiplierSpace d n) :
    ibvpPairingLF (L₁ + L₂) F = ibvpPairingLF L₁ F + ibvpPairingLF L₂ F := by
  rw [ibvpPairingLF_comm, ibvpPairingLF_add_right, ibvpPairingLF_comm F L₁, ibvpPairingLF_comm F L₂]

theorem ibvpPairingLF_smul_right (c : ℝ) (L F : IbvpDualMultiplierSpace d n) :
    ibvpPairingLF L (c • F) = c * ibvpPairingLF L F := by
  simp only [ibvpPairingLF_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_add]
  congr 1
  · refine Finset.sum_congr rfl fun I _ ↦ by ring
  · refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

theorem ibvpPairingLF_smul_left (c : ℝ) (L F : IbvpDualMultiplierSpace d n) :
    ibvpPairingLF (c • L) F = c * ibvpPairingLF L F := by
  rw [ibvpPairingLF_comm, ibvpPairingLF_smul_right, ibvpPairingLF_comm]

/-- Continuous linear functional $F \mapsto \mathrm{ibvpPairingLF}\,L\,F$ on
`IbvpDualMultiplierSpace d n`. -/
def ibvpPairingLFLeftCLM (L : IbvpDualMultiplierSpace d n) : IbvpDualMultiplierSpace d n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun F ↦ ibvpPairingLF L F
      map_add' := ibvpPairingLF_add_right L
      map_smul' := fun c F ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ibvpPairingLF_smul_right] }

@[simp, grind =] theorem ibvpPairingLFLeftCLM_apply (L F : IbvpDualMultiplierSpace d n) :
    ibvpPairingLFLeftCLM L F = ibvpPairingLF L F := by rfl

/-- Continuous linear functional $L \mapsto \mathrm{ibvpPairingLF}\,L\,F$ on
`IbvpDualMultiplierSpace d n`. -/
def ibvpPairingLFRightCLM (F : IbvpDualMultiplierSpace d n) :
    IbvpDualMultiplierSpace d n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L ↦ ibvpPairingLF L F
      map_add' := fun L₁ L₂ ↦ ibvpPairingLF_add_left L₁ L₂ F
      map_smul' := fun c L ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ibvpPairingLF_smul_left] }

@[simp, grind =] theorem ibvpPairingLFRightCLM_apply (F L : IbvpDualMultiplierSpace d n) :
    ibvpPairingLFRightCLM F L = ibvpPairingLF L F := by rfl

section LegendreAndPreActionFields

variable {d n : ℕ}
  (A_const : Fin n → Fin n → ℝ) (B_const : Fin n → Fin n → Fin d → ℝ)
  (C_const : Fin n → Fin n → Fin d → Fin d → ℝ)
  (f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ)
  (A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
    Fin n → Fin d → ℝ)
  (H : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
    EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
  (UH : IbvpPrimalSpace d n → IbvpDualMultiplierSpace d n →
    EuclideanSpace ℝ (Fin d) → ℝ → IbvpPrimalSpace d n)
  (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
  (u : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
  (B : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
  (C : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ)
  (lam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
  (γ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
  (ρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ)

/-- Integrand of the pre-action functional $\widehat{S}[u, B, C, \lambda, \gamma, \rho]$
(lines 312–315 of `Dislocations_dual.tex`). -/
def ibvpPreActionIntegrand (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  -(∑ I : Fin n, timePartial (fun q ↦ lam q I) p * u p I) -
    (∑ I : Fin n, lam p I * f_nl (u p) (B p) (C p) I) +
    (∑ I : Fin n, ∑ k : Fin d, A_nl (u p) (B p) (C p) I k * spacePartial k (fun q ↦ lam q I) p) -
    (∑ I : Fin n, ∑ J : Fin n, u p I * A_const J I * lam p J) +
    (∑ I : Fin n, ∑ J : Fin n, ∑ k : Fin d,
      u p I * B_const J I k * spacePartial k (fun q ↦ lam q J) p) +
    (∑ I : Fin n, ∑ J : Fin n, ∑ i : Fin d, ∑ l : Fin d,
      B p I i * C_const J I i l * spacePartial l (fun q ↦ lam q J) p) -
    (∑ I : Fin n, ∑ i : Fin d, u p I * spacePartial i (fun q ↦ γ q I i) p) -
    (∑ I : Fin n, ∑ i : Fin d, γ p I i * B p I i) -
    (∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d, B p I i * spacePartial j (fun q ↦ ρ q I i j) p) -
    (∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d, ρ p I i j * C p I i j) +
    H (u p) (B p) (C p) p.1 p.2

@[simp, grind =] theorem ibvpPreActionIntegrand_apply (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    ibvpPreActionIntegrand A_const B_const C_const f_nl A_nl H u B C lam γ ρ p =
      -(∑ I : Fin n, timePartial (fun q ↦ lam q I) p * u p I) -
        (∑ I : Fin n, lam p I * f_nl (u p) (B p) (C p) I) +
        (∑ I : Fin n, ∑ k : Fin d,
          A_nl (u p) (B p) (C p) I k * spacePartial k (fun q ↦ lam q I) p) -
        (∑ I : Fin n, ∑ J : Fin n, u p I * A_const J I * lam p J) +
        (∑ I : Fin n, ∑ J : Fin n, ∑ k : Fin d,
          u p I * B_const J I k * spacePartial k (fun q ↦ lam q J) p) +
        (∑ I : Fin n, ∑ J : Fin n, ∑ i : Fin d, ∑ l : Fin d,
          B p I i * C_const J I i l * spacePartial l (fun q ↦ lam q J) p) -
        (∑ I : Fin n, ∑ i : Fin d, u p I * spacePartial i (fun q ↦ γ q I i) p) -
        (∑ I : Fin n, ∑ i : Fin d, γ p I i * B p I i) -
        (∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d, B p I i * spacePartial j (fun q ↦ ρ q I i j) p) -
        (∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d, ρ p I i j * C p I i j) +
        H (u p) (B p) (C p) p.1 p.2 := by rfl

/-- Pre-action functional $\widehat{S}[u, B, C, \lambda, \gamma, \rho]$ on $\Omega \times (0, T)$
(lines 311–316 of `Dislocations_dual.tex`). -/
def ibvpPreAction : ℝ :=
  ∫ p in Ω ×ˢ Ioo 0 T,
    ibvpPreActionIntegrand A_const B_const C_const f_nl A_nl H u B C lam γ ρ p

@[simp, grind =] theorem ibvpPreAction_apply :
    ibvpPreAction A_const B_const C_const f_nl A_nl H Ω T u B C lam γ ρ =
      ∫ p in Ω ×ˢ Ioo 0 T,
        ibvpPreActionIntegrand A_const B_const C_const f_nl A_nl H u B C lam γ ρ p := by rfl

/-- Dual multiplier array $L[\lambda](p) = (\lambda_I(p), -\partial_k \lambda_I(p))$
(line 323 of `Dislocations_dual.tex`). -/
def ibvpDualL (p : EuclideanSpace ℝ (Fin d) × ℝ) : IbvpDualMultiplierSpace d n :=
  (fun I ↦ lam p I, fun I k ↦ -spacePartial k (fun q ↦ lam q I) p)

@[simp, grind =] theorem ibvpDualL_apply (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    ibvpDualL lam p = (fun I ↦ lam p I, fun I k ↦ -spacePartial k (fun q ↦ lam q I) p) := by rfl

/-- Affine variation expansion $L[\lambda + \varepsilon \delta\lambda](p) = L[\lambda](p) +
\varepsilon L[\delta\lambda](p)$ on an open set `W` where $\lambda$ and $\delta\lambda$ are `C¹`. -/
theorem ibvpDualL_variation {W : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hW : IsOpen W)
    {lam δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ}
    (hlam : ContDiffOn ℝ 1 lam W) (hδlam : ContDiffOn ℝ 1 δlam W)
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hp : p ∈ W) (ε : ℝ) :
    ibvpDualL (fun q ↦ lam q + ε • δlam q) p = ibvpDualL lam p + ε • ibvpDualL δlam p := by
  ext <;> simp only [ibvpDualL_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rename_i I k
  have hd1 : DifferentiableAt ℝ (fun x ↦ lam (x, p.2) I) p.1 :=
    differentiableAt_spaceSlice
      (((Iff.mp contDiffOn_pi hlam I).contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero)
  have hd2 : DifferentiableAt ℝ (fun x ↦ δlam (x, p.2) I) p.1 :=
    differentiableAt_spaceSlice
      (((Iff.mp contDiffOn_pi hδlam I).contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero)
  have hsp :=
    spacePartial_variation (f := fun q ↦ lam q I) (δf := fun q ↦ δlam q I) k ε hd1 hd2
  simp only [smul_eq_mul] at hsp
  rw [hsp]; ring

/-- Dual stress-like array $P[\lambda, \gamma, \rho](p) = (P^{(u)}_I, P^{(B)}_{Ii}, P^{(C)}_{Iij})$
(line 324 of `Dislocations_dual.tex`). -/
def ibvpDualP (p : EuclideanSpace ℝ (Fin d) × ℝ) : IbvpPrimalSpace d n :=
  (fun I ↦ timePartial (fun q ↦ lam q I) p + (∑ i : Fin d, spacePartial i (fun q ↦ γ q I i) p) +
      (∑ J : Fin n, A_const J I * lam p J) -
      (∑ J : Fin n, ∑ k : Fin d, B_const J I k * spacePartial k (fun q ↦ lam q J) p),
   fun I i ↦ γ p I i + (∑ j : Fin d, spacePartial j (fun q ↦ ρ q I i j) p) -
      (∑ J : Fin n, ∑ l : Fin d, C_const J I i l * spacePartial l (fun q ↦ lam q J) p),
   fun I i j ↦ ρ p I i j)

@[simp, grind =] theorem ibvpDualP_apply (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    ibvpDualP A_const B_const C_const lam γ ρ p =
      (fun I ↦ timePartial (fun q ↦ lam q I) p +
          (∑ i : Fin d, spacePartial i (fun q ↦ γ q I i) p) +
          (∑ J : Fin n, A_const J I * lam p J) -
          (∑ J : Fin n, ∑ k : Fin d, B_const J I k * spacePartial k (fun q ↦ lam q J) p),
       fun I i ↦ γ p I i + (∑ j : Fin d, spacePartial j (fun q ↦ ρ q I i j) p) -
          (∑ J : Fin n, ∑ l : Fin d, C_const J I i l * spacePartial l (fun q ↦ lam q J) p),
       fun I i j ↦ ρ p I i j) := by rfl

/-- Affine variation expansion of `ibvpDualP` along $(\lambda + \varepsilon \delta\lambda,
\gamma + \varepsilon \delta\gamma, \rho + \varepsilon \delta\rho)$. -/
theorem ibvpDualP_variation
    {W : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hW : IsOpen W)
    {lam δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ}
    {γ δγ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ}
    {ρ δρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ}
    (hlam : ContDiffOn ℝ 1 lam W) (hδlam : ContDiffOn ℝ 1 δlam W)
    (hγ : ContDiffOn ℝ 1 γ W) (hδγ : ContDiffOn ℝ 1 δγ W)
    (hρ : ContDiffOn ℝ 1 ρ W) (hδρ : ContDiffOn ℝ 1 δρ W)
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hp : p ∈ W) (ε : ℝ) :
    ibvpDualP A_const B_const C_const
        (fun q ↦ lam q + ε • δlam q) (fun q ↦ γ q + ε • δγ q) (fun q ↦ ρ q + ε • δρ q) p =
      ibvpDualP A_const B_const C_const lam γ ρ p +
        ε • ibvpDualP A_const B_const C_const δlam δγ δρ p := by
  have hlamt : ∀ I, DifferentiableAt ℝ (fun t ↦ lam (p.1, t) I) p.2 := fun I ↦
    differentiableAt_timeSlice
      (((Iff.mp contDiffOn_pi hlam I).contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero)
  have hδlamt : ∀ I, DifferentiableAt ℝ (fun t ↦ δlam (p.1, t) I) p.2 := fun I ↦
    differentiableAt_timeSlice
      (((Iff.mp contDiffOn_pi hδlam I).contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero)
  have hlams : ∀ I, DifferentiableAt ℝ (fun x ↦ lam (x, p.2) I) p.1 := fun I ↦
    differentiableAt_spaceSlice
      (((Iff.mp contDiffOn_pi hlam I).contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero)
  have hδlams : ∀ I, DifferentiableAt ℝ (fun x ↦ δlam (x, p.2) I) p.1 := fun I ↦
    differentiableAt_spaceSlice
      (((Iff.mp contDiffOn_pi hδlam I).contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero)
  have hγs : ∀ I i, DifferentiableAt ℝ (fun x ↦ γ (x, p.2) I i) p.1 := fun I i ↦
    differentiableAt_spaceSlice
      (((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hγ I) i).contDiffAt
        (hW.mem_nhds hp)).differentiableAt one_ne_zero)
  have hδγs : ∀ I i, DifferentiableAt ℝ (fun x ↦ δγ (x, p.2) I i) p.1 := fun I i ↦
    differentiableAt_spaceSlice
      (((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hδγ I) i).contDiffAt
        (hW.mem_nhds hp)).differentiableAt one_ne_zero)
  have hρs : ∀ I i j, DifferentiableAt ℝ (fun x ↦ ρ (x, p.2) I i j) p.1 := fun I i j ↦
    differentiableAt_spaceSlice
      (((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hρ I) i) j).contDiffAt
        (hW.mem_nhds hp)).differentiableAt one_ne_zero)
  have hδρs : ∀ I i j, DifferentiableAt ℝ (fun x ↦ δρ (x, p.2) I i j) p.1 := fun I i j ↦
    differentiableAt_spaceSlice
      (((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hδρ I) i) j).contDiffAt
        (hW.mem_nhds hp)).differentiableAt one_ne_zero)
  ext
  · rename_i I
    simp only [ibvpDualP_apply, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
    simp_rw [timePartial_variation (f := fun q ↦ lam q I) (δf := fun q ↦ δlam q I) ε (hlamt I)
        (hδlamt I),
      spacePartial_variation (f := fun q ↦ γ q I _) (δf := fun q ↦ δγ q I _) _ ε (hγs I _)
        (hδγs I _),
      spacePartial_variation (f := fun q ↦ lam q _) (δf := fun q ↦ δlam q _) _ ε (hlams _)
        (hδlams _)]
    simp only [smul_eq_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.mul_sum]
    have ha1' : (∑ x : Fin n, A_const x I * (ε * δlam p x)) =
        ∑ x : Fin n, ε * (A_const x I * δlam p x) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have ha2' : (∑ x : Fin n, ∑ x_1 : Fin d,
          B_const x I x_1 * (ε * spacePartial x_1 (fun q ↦ δlam q x) p)) =
        ∑ x : Fin n, ∑ x_1 : Fin d,
          ε * (B_const x I x_1 * spacePartial x_1 (fun q ↦ δlam q x) p) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [ha1', ha2']
    ring
  · rename_i I i
    simp only [ibvpDualP_apply, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply]
    simp_rw [spacePartial_variation (f := fun q ↦ ρ q I i _) (δf := fun q ↦ δρ q I i _) _ ε
        (hρs I i _) (hδρs I i _),
      spacePartial_variation (f := fun q ↦ lam q _) (δf := fun q ↦ δlam q _) _ ε (hlams _)
        (hδlams _)]
    simp only [smul_eq_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.mul_sum]
    have hc1' : (∑ x : Fin n, ∑ x_1 : Fin d,
          C_const x I i x_1 * (ε * spacePartial x_1 (fun q ↦ δlam q x) p)) =
        ∑ x : Fin n, ∑ x_1 : Fin d,
          ε * (C_const x I i x_1 * spacePartial x_1 (fun q ↦ δlam q x) p) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hc1']
    ring
  · rename_i I i j
    simp only [ibvpDualP_apply, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]

/-- Combined nonlinear array $F(U) = (\mathfrak{f}_I(U), \mathfrak{A}_{Ik}(U))$ (line 324). -/
def ibvpNonlinearFlux (U : IbvpPrimalSpace d n) : IbvpDualMultiplierSpace d n :=
  (f_nl U.1 U.2.1 U.2.2, A_nl U.1 U.2.1 U.2.2)

@[simp, grind =] theorem ibvpNonlinearFlux_apply (U : IbvpPrimalSpace d n) :
    ibvpNonlinearFlux f_nl A_nl U = (f_nl U.1 U.2.1 U.2.2, A_nl U.1 U.2.1 U.2.2) := by rfl

/-- Modified primal potential $M(U, L, x, t) := H(U, x, t) - L \cdot F(U)$ (line 325). -/
def ibvpPotentialM (U : IbvpPrimalSpace d n) (L : IbvpDualMultiplierSpace d n)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  H U.1 U.2.1 U.2.2 x t - ibvpPairingLF L (ibvpNonlinearFlux f_nl A_nl U)

@[simp, grind =] theorem ibvpPotentialM_apply
    (U : IbvpPrimalSpace d n) (L : IbvpDualMultiplierSpace d n)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ibvpPotentialM f_nl A_nl H U L x t =
      H U.1 U.2.1 U.2.2 x t - ibvpPairingLF L (ibvpNonlinearFlux f_nl A_nl U) := by rfl

/-- Exact algebraic identity expressing the pre-action integrand in terms of `(P, L, M)`:
$\widehat{\mathcal{L}}(u, B, C, \lambda, \gamma, \rho)(p) = - U(p) \cdot P[\lambda, \gamma, \rho](p)
+ M(U(p), L[\lambda](p), p_1, p_2)$ (lines 312–325, 341). -/
theorem ibvpPreActionIntegrand_eq_neg_pairing_add_potentialM
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    ibvpPreActionIntegrand A_const B_const C_const f_nl A_nl H u B C lam γ ρ p =
      -ibvpPairingUP (u p, B p, C p) (ibvpDualP A_const B_const C_const lam γ ρ p) +
        ibvpPotentialM f_nl A_nl H (u p, B p, C p) (ibvpDualL lam p) p.1 p.2 := by
  have h1 : (∑ I : Fin n, timePartial (fun q ↦ lam q I) p * u p I) =
      ∑ I : Fin n, u p I * timePartial (fun q ↦ lam q I) p :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : (∑ I : Fin n, ∑ k : Fin d,
        A_nl (u p) (B p) (C p) I k * spacePartial k (fun q ↦ lam q I) p) =
      ∑ I : Fin n, ∑ k : Fin d,
        spacePartial k (fun q ↦ lam q I) p * A_nl (u p) (B p) (C p) I k :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h3 : (∑ I : Fin n, ∑ J : Fin n, u p I * A_const J I * lam p J) =
      ∑ I : Fin n, ∑ J : Fin n, u p I * (A_const J I * lam p J) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have h4 : (∑ I : Fin n, ∑ J : Fin n, ∑ k : Fin d,
        u p I * B_const J I k * spacePartial k (fun q ↦ lam q J) p) =
      ∑ I : Fin n, ∑ J : Fin n, ∑ k : Fin d,
        u p I * (B_const J I k * spacePartial k (fun q ↦ lam q J) p) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have h5 : (∑ I : Fin n, ∑ J : Fin n, ∑ i : Fin d, ∑ l : Fin d,
        B p I i * C_const J I i l * spacePartial l (fun q ↦ lam q J) p) =
      ∑ I : Fin n, ∑ i : Fin d, ∑ J : Fin n, ∑ l : Fin d,
        B p I i * (C_const J I i l * spacePartial l (fun q ↦ lam q J) p) := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have h6 : (∑ I : Fin n, ∑ i : Fin d, γ p I i * B p I i) =
      ∑ I : Fin n, ∑ i : Fin d, B p I i * γ p I i :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h7 : (∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d, ρ p I i j * C p I i j) =
      ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d, C p I i j * ρ p I i j :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hneg : (∑ I : Fin n, ∑ k : Fin d,
        (-spacePartial k (fun q ↦ lam q I) p) * A_nl (u p) (B p) (C p) I k) =
      -∑ I : Fin n, ∑ k : Fin d,
        spacePartial k (fun q ↦ lam q I) p * A_nl (u p) (B p) (C p) I k := by
    simp only [neg_mul, Finset.sum_neg_distrib]
  simp only [ibvpPreActionIntegrand_apply, ibvpPairingUP_apply, ibvpDualP_apply,
    ibvpPotentialM_apply, ibvpPairingLF_apply, ibvpNonlinearFlux_apply, ibvpDualL_apply,
    h1, h2, h3, h4, h5, h6, h7, hneg,
    mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Primal stationarity relation $\partial_U M(U_H(P, L, x, t), L, x, t) = P$ (line 332):
at $U = U_H(P, L, x, t)$, the Fréchet derivative of $U \mapsto M(U, L, x, t)$ equals the linear
functional $\delta U \mapsto \delta U \cdot P$. -/
def IsIbvpStationaryPrimal (P : IbvpPrimalSpace d n) (L : IbvpDualMultiplierSpace d n)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  ∀ dU : IbvpPrimalSpace d n,
    fderiv ℝ (fun U ↦ ibvpPotentialM f_nl A_nl H U L x t) (UH P L x t) dU =
      ibvpPairingUP dU P

@[simp, grind =] theorem isIbvpStationaryPrimal_iff
    (P : IbvpPrimalSpace d n) (L : IbvpDualMultiplierSpace d n)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsIbvpStationaryPrimal f_nl A_nl H UH P L x t ↔
      ∀ dU, fderiv ℝ (fun U ↦ ibvpPotentialM f_nl A_nl H U L x t) (UH P L x t) dU =
        ibvpPairingUP dU P := by rfl

/-- Legendre transform $M^*(P, L, x, t) := U_H(P, L, x, t) \cdot P - M(U_H(P, L, x, t), L, x, t)$
(line 336 of `Dislocations_dual.tex`). -/
def ibvpLegendreM (P : IbvpPrimalSpace d n) (L : IbvpDualMultiplierSpace d n)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ibvpPairingUP (UH P L x t) P - ibvpPotentialM f_nl A_nl H (UH P L x t) L x t

@[simp, grind =] theorem ibvpLegendreM_apply
    (P : IbvpPrimalSpace d n) (L : IbvpDualMultiplierSpace d n)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ibvpLegendreM f_nl A_nl H UH P L x t =
      ibvpPairingUP (UH P L x t) P - ibvpPotentialM f_nl A_nl H (UH P L x t) L x t := by rfl

end LegendreAndPreActionFields

end LegendreAndPreAction

section LegendreDerivatives

variable {d n : ℕ}

private lemma hasFDerivAt_ibvpPairingLF_bilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → IbvpDualMultiplierSpace d n} {f' g' : E →L[ℝ] IbvpDualMultiplierSpace d n}
    {x : E} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ ibvpPairingLF (f y) (g y))
      (((ibvpPairingLFRightCLM (g x)).comp f') + ((ibvpPairingLFLeftCLM (f x)).comp g')) x := by
  have h1 : ∀ I : Fin n, HasFDerivAt (fun y ↦ (f y).1 I * (g y).1 I)
      (((f x).1 I) • ((ContinuousLinearMap.proj I).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp g')) +
        ((g x).1 I) • ((ContinuousLinearMap.proj I).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp f'))) x := by
    intro I
    have hf1 : HasFDerivAt (fun y ↦ (f y).1 I) _ x :=
      ((ContinuousLinearMap.proj I).hasFDerivAt.comp x
        ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp x hf)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp [ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst'])
    have hg1 : HasFDerivAt (fun y ↦ (g y).1 I) _ x :=
      ((ContinuousLinearMap.proj I).hasFDerivAt.comp x
        ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp x hg)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp [ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst'])
    exact HasFDerivAt.mul hf1 hg1
  have h2 : ∀ (I : Fin n) (k : Fin d), HasFDerivAt (fun y ↦ (f y).2 I k * (g y).2 I k)
      (((f x).2 I k) • ((ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.proj I).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp g'))) +
        ((g x).2 I k) • ((ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.proj I).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp f')))) x := by
    intro I k
    have hf2 : HasFDerivAt (fun y ↦ (f y).2 I k) _ x :=
      ((ContinuousLinearMap.proj k).hasFDerivAt.comp x
        ((ContinuousLinearMap.proj I).hasFDerivAt.comp x
          ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp x hf))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp [ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd'])
    have hg2 : HasFDerivAt (fun y ↦ (g y).2 I k) _ x :=
      ((ContinuousLinearMap.proj k).hasFDerivAt.comp x
        ((ContinuousLinearMap.proj I).hasFDerivAt.comp x
          ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp x hg))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp [ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd'])
    exact HasFDerivAt.mul hf2 hg2
  have hs1 : HasFDerivAt (fun y ↦ ∑ I : Fin n, (f y).1 I * (g y).1 I) _ x :=
    HasFDerivAt.fun_sum fun I _ ↦ h1 I
  have hs2 : HasFDerivAt (fun y ↦ ∑ I : Fin n, ∑ k : Fin d, (f y).2 I k * (g y).2 I k) _ x :=
    HasFDerivAt.fun_sum fun I _ ↦ HasFDerivAt.fun_sum fun k _ ↦ h2 I k
  refine (hs1.add hs2).congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_comm, Finset.sum_add_distrib, ibvpPairingLFLeftCLM_apply,
    ibvpPairingLFRightCLM_apply, ibvpPairingLF_apply]
  ring

private lemma hasFDerivAt_legendre_abstract
    {U_sp L_sp : Type*} [NormedAddCommGroup U_sp] [NormedSpace ℝ U_sp]
    [NormedAddCommGroup L_sp] [NormedSpace ℝ L_sp]
    (pairUP : U_sp → U_sp → ℝ)
    (pairUPLeft pairUPRight : U_sp → U_sp →L[ℝ] ℝ)
    (hUP_bilin : ∀ {f g : U_sp × L_sp → U_sp} {f' g' : U_sp × L_sp →L[ℝ] U_sp} {x : U_sp × L_sp},
      HasFDerivAt f f' x → HasFDerivAt g g' x →
      HasFDerivAt (fun y ↦ pairUP (f y) (g y))
        (((pairUPRight (g x)).comp f') + ((pairUPLeft (f x)).comp g')) x)
    (hUP_r : ∀ a b, pairUPRight a b = pairUP b a)
    (pairLF : L_sp → L_sp → ℝ)
    (pairLFLeft pairLFRight : L_sp → L_sp →L[ℝ] ℝ)
    (hLF_bilin : ∀ {f g : U_sp × L_sp → L_sp} {f' g' : U_sp × L_sp →L[ℝ] L_sp} {x : U_sp × L_sp},
      HasFDerivAt f f' x → HasFDerivAt g g' x →
      HasFDerivAt (fun y ↦ pairLF (f y) (g y))
        (((pairLFRight (g x)).comp f') + ((pairLFLeft (f x)).comp g')) x)
    (hLF_l : ∀ a b, pairLFLeft a b = pairLF a b)
    (H : U_sp → ℝ) (F : U_sp → L_sp) (UH : U_sp × L_sp → U_sp)
    {P : U_sp} {L : L_sp}
    (hstat : ∀ dU : U_sp, fderiv ℝ (fun U ↦ H U - pairLF L (F U)) (UH (P, L)) dU = pairUP dU P)
    (hUH_diff : DifferentiableAt ℝ UH (P, L))
    (hH_diff : DifferentiableAt ℝ H (UH (P, L)))
    (hF_diff : DifferentiableAt ℝ F (UH (P, L))) :
    HasFDerivAt (fun q : U_sp × L_sp ↦ pairUP (UH q) q.1 - (H (UH q) - pairLF q.2 (F (UH q))))
      (((pairUPLeft (UH (P, L))).comp (ContinuousLinearMap.fst ℝ U_sp L_sp)) +
        ((pairLFRight (F (UH (P, L)))).comp (ContinuousLinearMap.snd ℝ U_sp L_sp))) (P, L) := by
  have hUH' := hUH_diff.hasFDerivAt
  have hH' := hH_diff.hasFDerivAt
  have hF' := hF_diff.hasFDerivAt
  set D_UH := fderiv ℝ UH (P, L)
  set D_H := fderiv ℝ H (UH (P, L))
  set D_F := fderiv ℝ F (UH (P, L))
  have hpair_prod := hUP_bilin hUH' (ContinuousLinearMap.fst ℝ U_sp L_sp).hasFDerivAt
  have hH_comp := hH'.comp (P, L) hUH'
  have hLF_comp := hLF_bilin (ContinuousLinearMap.snd ℝ U_sp L_sp).hasFDerivAt
    (hF'.comp (P, L) hUH')
  have hM_sub : HasFDerivAt (fun U ↦ H U - pairLF L (F U))
      (D_H - ((pairLFLeft L).comp D_F)) (UH (P, L)) :=
    (hH'.sub ((pairLFLeft L).hasFDerivAt.comp (UH (P, L)) hF')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [hLF_l])
  refine (hpair_prod.sub (hH_comp.sub hLF_comp)).congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
  have hcancel : pairUPRight P (D_UH dq) = D_H (D_UH dq) - pairLFLeft L (D_F (D_UH dq)) := by
    have hs := (hstat (D_UH dq)).symm
    rw [hM_sub.fderiv] at hs
    simpa [hUP_r, hLF_l] using hs
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Function.comp_apply]
  rw [hcancel]; ring

/-- **Envelope / Legendre partial derivative theorem** (line 351 of `Dislocations_dual.tex`):
under primal stationarity $\partial_U M(U_H(P, L, x, t), L, x, t) = P$, the joint Fréchet
derivative of $(P, L) \mapsto M^*(P, L, x, t)$ equals $(\delta P, \delta L) \mapsto
U_H(P, L, x, t) \cdot \delta P + F(U_H(P, L, x, t)) \cdot \delta L$. -/
theorem hasFDerivAt_ibvpLegendreM
    {f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ}
    {A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      Fin n → Fin d → ℝ}
    {H : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {UH : IbvpPrimalSpace d n → IbvpDualMultiplierSpace d n →
      EuclideanSpace ℝ (Fin d) → ℝ → IbvpPrimalSpace d n}
    {P : IbvpPrimalSpace d n} {L : IbvpDualMultiplierSpace d n}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hstat : IsIbvpStationaryPrimal f_nl A_nl H UH P L x t)
    (hUH_diff : DifferentiableAt ℝ
      (fun q : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦ UH q.1 q.2 x t) (P, L))
    (hH_diff : DifferentiableAt ℝ
      (fun U : IbvpPrimalSpace d n ↦ H U.1 U.2.1 U.2.2 x t) (UH P L x t))
    (hF_diff : DifferentiableAt ℝ (ibvpNonlinearFlux f_nl A_nl) (UH P L x t)) :
    HasFDerivAt
      (fun q : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
        ibvpLegendreM f_nl A_nl H UH q.1 q.2 x t)
      (((ibvpPairingUPLeftCLM (UH P L x t)).comp (ContinuousLinearMap.fst ℝ _ _)) +
        ((ibvpPairingLFRightCLM (ibvpNonlinearFlux f_nl A_nl (UH P L x t))).comp
          (ContinuousLinearMap.snd ℝ _ _))) (P, L) :=
  hasFDerivAt_legendre_abstract
    ibvpPairingUP ibvpPairingUPLeftCLM ibvpPairingUPRightCLM
    hasFDerivAt_ibvpPairingUP_bilin ibvpPairingUPRightCLM_apply
    ibvpPairingLF ibvpPairingLFLeftCLM ibvpPairingLFRightCLM
    hasFDerivAt_ibvpPairingLF_bilin ibvpPairingLFLeftCLM_apply
    (fun U : IbvpPrimalSpace d n ↦ H U.1 U.2.1 U.2.2 x t)
    (ibvpNonlinearFlux f_nl A_nl)
    (fun q : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦ UH q.1 q.2 x t)
    hstat hUH_diff hH_diff hF_diff

/-- Partial derivative identity $\partial_P M^*(P, L, x, t) = U_H(P, L, x, t)$ (line 351). -/
theorem hasFDerivAt_ibvpLegendreM_left
    {f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ}
    {A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      Fin n → Fin d → ℝ}
    {H : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {UH : IbvpPrimalSpace d n → IbvpDualMultiplierSpace d n →
      EuclideanSpace ℝ (Fin d) → ℝ → IbvpPrimalSpace d n}
    {P : IbvpPrimalSpace d n} {L : IbvpDualMultiplierSpace d n}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hstat : IsIbvpStationaryPrimal f_nl A_nl H UH P L x t)
    (hUH_diff : DifferentiableAt ℝ
      (fun q : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦ UH q.1 q.2 x t) (P, L))
    (hH_diff : DifferentiableAt ℝ
      (fun U : IbvpPrimalSpace d n ↦ H U.1 U.2.1 U.2.2 x t) (UH P L x t))
    (hF_diff : DifferentiableAt ℝ (ibvpNonlinearFlux f_nl A_nl) (UH P L x t)) :
    HasFDerivAt (fun P' ↦ ibvpLegendreM f_nl A_nl H UH P' L x t)
      (ibvpPairingUPLeftCLM (UH P L x t)) P := by
  have hid : HasFDerivAt (fun P' : IbvpPrimalSpace d n ↦ P')
      (ContinuousLinearMap.id ℝ (IbvpPrimalSpace d n)) P := hasFDerivAt_id P
  have hcomp := (hasFDerivAt_ibvpLegendreM hstat hUH_diff hH_diff hF_diff).comp P
    (hid.prodMk (hasFDerivAt_const L P))
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun dP ↦ ?_)
  simp [ibvpPairingUPLeftCLM_apply]

/-- Partial derivative identity $\partial_L M^*(P, L, x, t) = F(U_H(P, L, x, t))$ (line 351). -/
theorem hasFDerivAt_ibvpLegendreM_right
    {f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ}
    {A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      Fin n → Fin d → ℝ}
    {H : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {UH : IbvpPrimalSpace d n → IbvpDualMultiplierSpace d n →
      EuclideanSpace ℝ (Fin d) → ℝ → IbvpPrimalSpace d n}
    {P : IbvpPrimalSpace d n} {L : IbvpDualMultiplierSpace d n}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hstat : IsIbvpStationaryPrimal f_nl A_nl H UH P L x t)
    (hUH_diff : DifferentiableAt ℝ
      (fun q : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦ UH q.1 q.2 x t) (P, L))
    (hH_diff : DifferentiableAt ℝ
      (fun U : IbvpPrimalSpace d n ↦ H U.1 U.2.1 U.2.2 x t) (UH P L x t))
    (hF_diff : DifferentiableAt ℝ (ibvpNonlinearFlux f_nl A_nl) (UH P L x t)) :
    HasFDerivAt (fun L' ↦ ibvpLegendreM f_nl A_nl H UH P L' x t)
      (ibvpPairingLFRightCLM (ibvpNonlinearFlux f_nl A_nl (UH P L x t))) L := by
  have hid : HasFDerivAt (fun L' : IbvpDualMultiplierSpace d n ↦ L')
      (ContinuousLinearMap.id ℝ (IbvpDualMultiplierSpace d n)) L := hasFDerivAt_id L
  have hcomp := (hasFDerivAt_ibvpLegendreM hstat hUH_diff hH_diff hF_diff).comp L
    ((hasFDerivAt_const P L).prodMk hid)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun dL ↦ ?_)
  simp [ibvpPairingLFRightCLM_apply]

/-- Interior dual functional $S[\lambda, \gamma, \rho] = -\int_{\Omega \times (0, T)}
M^*(P(x, t), L(x, t), x, t)$ (lines 341–342 of `Dislocations_dual.tex`). -/
def ibvpInteriorDualAction
    (A_const : Fin n → Fin n → ℝ) (B_const : Fin n → Fin n → Fin d → ℝ)
    (C_const : Fin n → Fin n → Fin d → Fin d → ℝ)
    (f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ)
    (A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      Fin n → Fin d → ℝ)
    (H : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (UH : IbvpPrimalSpace d n → IbvpDualMultiplierSpace d n →
      EuclideanSpace ℝ (Fin d) → ℝ → IbvpPrimalSpace d n)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (lam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
    (γ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ) : ℝ :=
  -∫ p in Ω ×ˢ Ioo 0 T,
    ibvpLegendreM f_nl A_nl H UH
      (ibvpDualP A_const B_const C_const lam γ ρ p) (ibvpDualL lam p) p.1 p.2

@[simp, grind =] theorem ibvpInteriorDualAction_apply
    (A_const : Fin n → Fin n → ℝ) (B_const : Fin n → Fin n → Fin d → ℝ)
    (C_const : Fin n → Fin n → Fin d → Fin d → ℝ)
    (f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ)
    (A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      Fin n → Fin d → ℝ)
    (H : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (UH : IbvpPrimalSpace d n → IbvpDualMultiplierSpace d n →
      EuclideanSpace ℝ (Fin d) → ℝ → IbvpPrimalSpace d n)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (lam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
    (γ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ) :
    ibvpInteriorDualAction A_const B_const C_const f_nl A_nl H UH Ω T lam γ ρ =
      -∫ p in Ω ×ˢ Ioo 0 T,
        ibvpLegendreM f_nl A_nl H UH
          (ibvpDualP A_const B_const C_const lam γ ρ p) (ibvpDualL lam p) p.1 p.2 := by rfl

/-- Evaluating $\widehat{S}$ at $U_H(P, L, x, t)$ recovers the interior dual functional
$S[\lambda, \gamma, \rho]$ (lines 338–343). -/
theorem ibvpPreAction_eq_ibvpInteriorDualAction
    (A_const : Fin n → Fin n → ℝ) (B_const : Fin n → Fin n → Fin d → ℝ)
    (C_const : Fin n → Fin n → Fin d → Fin d → ℝ)
    (f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ)
    (A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      Fin n → Fin d → ℝ)
    (H : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (UH : IbvpPrimalSpace d n → IbvpDualMultiplierSpace d n →
      EuclideanSpace ℝ (Fin d) → ℝ → IbvpPrimalSpace d n)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (lam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
    (γ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ) :
    ibvpPreAction A_const B_const C_const f_nl A_nl H Ω T
        (fun p ↦ (UH (ibvpDualP A_const B_const C_const lam γ ρ p) (ibvpDualL lam p) p.1 p.2).1)
        (fun p ↦ (UH (ibvpDualP A_const B_const C_const lam γ ρ p) (ibvpDualL lam p) p.1 p.2).2.1)
        (fun p ↦ (UH (ibvpDualP A_const B_const C_const lam γ ρ p) (ibvpDualL lam p) p.1 p.2).2.2)
        lam γ ρ =
      ibvpInteriorDualAction A_const B_const C_const f_nl A_nl H UH Ω T lam γ ρ := by
  simp only [ibvpPreAction_apply, ibvpInteriorDualAction_apply, ← integral_neg]
  congr 1 with p
  rw [ibvpPreActionIntegrand_eq_neg_pairing_add_potentialM, ibvpLegendreM_apply]
  ring

end LegendreDerivatives

end Papers.arxiv_2211_00079

end
