module

/- Source paper attribution (adapted work):
   Creators: Jean Pierre Allamaa, Panagiotis Patrinos, Herman Van der Auweraer, Tong Duy Son.
   Title: Safety Envelope for Orthogonal Collocation Methods in Embedded Optimal Control.
   Source: arXiv:2211.14853 (v2) (https://arxiv.org/abs/2211.14853).
   Copyright: Copyright (c) 2022 Jean Pierre Allamaa, Panagiotis Patrinos,
     Herman Van der Auweraer, Tong Duy Son.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
     legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Warranty disclaimer: The source is provided as-is without warranties (CC BY 4.0 Section 5).
   Modifications: This Lean 4 module is an AI-generated formalization adapted from the source.
   Non-endorsement: No endorsement by the original authors or arXiv is implied. -/

public import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import PaperLib.Optimization.Control.StateRollout

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Optimal Control Formulations, Shooting Equivalence, and LGL Quadrature

Formalization of Sections 2 and 3.1 (including the Section 3.1 LGL weight discrepancy) of Allamaa,
Patrinos, Van der Auweraer, and Son, *Safety Envelope for Orthogonal Collocation Methods in
Embedded Optimal Control* (`arXiv:2211.14853v2`): continuous Bolza and discrete-time OCPs, single
vs. multiple shooting equivalence, Lagrange nodal basis expansions, affine time rescaling, and
Legendre–Gauss–Lobatto (LGL) quadrature.

## Main declarations

- **Section 2**: `IsContinuousBolzaFeasible`, `bolzaObjective`, `IsDiscreteOCPFeasible`,
  `discreteOCPCost`, `isDiscreteDynamics_iff_eq_stateRollout`,
  `isDiscreteOCPFeasible_iff_singleShooting`, `basisExpansion`, `hasDerivAt_basisExpansion`,
  `lagrange_basisExpansion_eval_node`, `eval_eq_lagrange_basisExpansion_of_natDegree_le`.
- **Section 3.1**: `affineTime`, `invAffineTime`, `bijOn_affineTime`, `integral_affineTime_eq`,
  `integral_affineTime_zero_left`, `hasDerivAt_comp_affineTime`, `lglQuadrature`,
  `eval_derivative_legendre_gllRefNodes_interior`, `gllRefWeights_zero`, `gllRefWeights_last`,
  `gllRefWeights_two_one`, `lglQuadrature_eq_endpoints_add_interior`, `lglQuadrature_exact_poly`,
  `lglQuadrature_affineTime_exact_poly`.
- **Section 3.1 Formalization Note**: `printedLGLWeight`, `printedLGLWeight_three_interior_eq`,
  `printedLGLWeight_three_sum_ne_two`.
-/

public section

namespace Papers.arxiv_2211_14853

open scoped Polynomial
open NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts

/-! ### Section 2: Continuous Bolza OCP, Discrete-Time NLP, Shooting, and Basis Expansions -/

section OptimalControlProblem

variable {N Nx Nu Ng Ngf : ℕ}

/-- Feasibility predicate for the continuous-time nonlinear Bolza OCP on $[t_0, t_f]$:
$x(t_0) = \bar{x}$, $\dot{x}(t) = f(x(t), u(t))$ and $g(x(t), u(t)) \le 0$ on $[t_0, t_f]$,
and $g_f(x(t_f)) \le 0$. -/
def IsContinuousBolzaFeasible (f : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ))
    (g : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Ng → ℝ)) (g_f : (Fin Nx → ℝ) → (Fin Ngf → ℝ))
    (t₀ t_f : ℝ) (x_bar : Fin Nx → ℝ) (x : ℝ → Fin Nx → ℝ) (u : ℝ → Fin Nu → ℝ) : Prop :=
  x t₀ = x_bar ∧ (∀ t ∈ Set.Icc t₀ t_f, HasDerivAt x (f (x t) (u t)) t) ∧
    (∀ t ∈ Set.Icc t₀ t_f, ∀ j : Fin Ng, g (x t) (u t) j ≤ 0) ∧ (∀ j : Fin Ngf, g_f (x t_f) j ≤ 0)

lemma isContinuousBolzaFeasible_def (f : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ))
    (g : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Ng → ℝ)) (g_f : (Fin Nx → ℝ) → (Fin Ngf → ℝ))
    (t₀ t_f : ℝ) (x_bar : Fin Nx → ℝ) (x : ℝ → Fin Nx → ℝ) (u : ℝ → Fin Nu → ℝ) :
    IsContinuousBolzaFeasible f g g_f t₀ t_f x_bar x u =
      (x t₀ = x_bar ∧ (∀ t ∈ Set.Icc t₀ t_f, HasDerivAt x (f (x t) (u t)) t) ∧
        (∀ t ∈ Set.Icc t₀ t_f, ∀ j : Fin Ng, g (x t) (u t) j ≤ 0) ∧
        (∀ j : Fin Ngf, g_f (x t_f) j ≤ 0)) := by rfl

@[simp, grind =] lemma isContinuousBolzaFeasible_iff
    (f : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ))
    (g : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Ng → ℝ)) (g_f : (Fin Nx → ℝ) → (Fin Ngf → ℝ))
    (t₀ t_f : ℝ) (x_bar : Fin Nx → ℝ) (x : ℝ → Fin Nx → ℝ) (u : ℝ → Fin Nu → ℝ) :
    IsContinuousBolzaFeasible f g g_f t₀ t_f x_bar x u ↔
      x t₀ = x_bar ∧ (∀ t ∈ Set.Icc t₀ t_f, HasDerivAt x (f (x t) (u t)) t) ∧
        (∀ t ∈ Set.Icc t₀ t_f, ∀ j : Fin Ng, g (x t) (u t) j ≤ 0) ∧
        (∀ j : Fin Ngf, g_f (x t_f) j ≤ 0) := Iff.rfl

/-- Continuous-time Bolza objective
$J(x, u) = \phi(x(t_f)) + \int_{t_0}^{t_f} l(x(t), u(t))\,\mathrm{d}t$, defined via
`Dynamics.bolzaCost`. -/
noncomputable def bolzaObjective (φ : (Fin Nx → ℝ) → ℝ) (l : (Fin Nx → ℝ) → (Fin Nu → ℝ) → ℝ)
    (t₀ t_f : ℝ) (x : ℝ → Fin Nx → ℝ) (u : ℝ → Fin Nu → ℝ) : ℝ :=
  Dynamics.bolzaCost (fun _ s v ↦ l s v) φ t₀ t_f x u

lemma bolzaObjective_def (φ : (Fin Nx → ℝ) → ℝ) (l : (Fin Nx → ℝ) → (Fin Nu → ℝ) → ℝ)
    (t₀ t_f : ℝ) (x : ℝ → Fin Nx → ℝ) (u : ℝ → Fin Nu → ℝ) :
    bolzaObjective φ l t₀ t_f x u =
      Dynamics.bolzaCost (fun _ s v ↦ l s v) φ t₀ t_f x u := by rfl

@[simp, grind =] lemma bolzaObjective_apply (φ : (Fin Nx → ℝ) → ℝ)
    (l : (Fin Nx → ℝ) → (Fin Nu → ℝ) → ℝ) (t₀ t_f : ℝ) (x : ℝ → Fin Nx → ℝ)
    (u : ℝ → Fin Nu → ℝ) :
    bolzaObjective φ l t₀ t_f x u = φ (x t_f) + ∫ t in t₀..t_f, l (x t) (u t) := by
  rw [bolzaObjective_def, Dynamics.bolzaCost_apply, add_comm]

/-- Feasibility predicate for the discrete-time NLP transcription on $N$ steps:
$x_0 = \bar{x}$, $x_{k+1} = f_d(x_k, u_k)$, $g(x_k, u_k) \le 0$, and $g_f(x_N) \le 0$. -/
def IsDiscreteOCPFeasible (f_d : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ))
    (g : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Ng → ℝ)) (g_f : (Fin Nx → ℝ) → (Fin Ngf → ℝ))
    (x_bar : Fin Nx → ℝ) (x : Fin (N + 1) → Fin Nx → ℝ) (u : Fin N → Fin Nu → ℝ) : Prop :=
  x 0 = x_bar ∧ (∀ k : Fin N, x k.succ = f_d (x k.castSucc) (u k)) ∧
    (∀ k : Fin N, ∀ j : Fin Ng, g (x k.castSucc) (u k) j ≤ 0) ∧
    (∀ j : Fin Ngf, g_f (x (Fin.last N)) j ≤ 0)

lemma isDiscreteOCPFeasible_def (f_d : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ))
    (g : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Ng → ℝ)) (g_f : (Fin Nx → ℝ) → (Fin Ngf → ℝ))
    (x_bar : Fin Nx → ℝ) (x : Fin (N + 1) → Fin Nx → ℝ) (u : Fin N → Fin Nu → ℝ) :
    IsDiscreteOCPFeasible f_d g g_f x_bar x u =
      (x 0 = x_bar ∧ (∀ k : Fin N, x k.succ = f_d (x k.castSucc) (u k)) ∧
        (∀ k : Fin N, ∀ j : Fin Ng, g (x k.castSucc) (u k) j ≤ 0) ∧
        (∀ j : Fin Ngf, g_f (x (Fin.last N)) j ≤ 0)) := by rfl

@[simp, grind =] lemma isDiscreteOCPFeasible_iff
    (f_d : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ))
    (g : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Ng → ℝ)) (g_f : (Fin Nx → ℝ) → (Fin Ngf → ℝ))
    (x_bar : Fin Nx → ℝ) (x : Fin (N + 1) → Fin Nx → ℝ) (u : Fin N → Fin Nu → ℝ) :
    IsDiscreteOCPFeasible f_d g g_f x_bar x u ↔
      x 0 = x_bar ∧ (∀ k : Fin N, x k.succ = f_d (x k.castSucc) (u k)) ∧
        (∀ k : Fin N, ∀ j : Fin Ng, g (x k.castSucc) (u k) j ≤ 0) ∧
        (∀ j : Fin Ngf, g_f (x (Fin.last N)) j ≤ 0) := Iff.rfl

/-- Discrete-time Bolza cost $J(x, u) = \phi(x_N) + \sum_{k=0}^{N-1} l_k(x_k, u_k)$. -/
def discreteOCPCost (φ : (Fin Nx → ℝ) → ℝ) (l : Fin N → (Fin Nx → ℝ) → (Fin Nu → ℝ) → ℝ)
    (x : Fin (N + 1) → Fin Nx → ℝ) (u : Fin N → Fin Nu → ℝ) : ℝ :=
  φ (x (Fin.last N)) + ∑ k : Fin N, l k (x k.castSucc) (u k)

lemma discreteOCPCost_def (φ : (Fin Nx → ℝ) → ℝ) (l : Fin N → (Fin Nx → ℝ) → (Fin Nu → ℝ) → ℝ)
    (x : Fin (N + 1) → Fin Nx → ℝ) (u : Fin N → Fin Nu → ℝ) :
    discreteOCPCost φ l x u = φ (x (Fin.last N)) + ∑ k : Fin N, l k (x k.castSucc) (u k) := by rfl

@[simp, grind =] lemma discreteOCPCost_apply (φ : (Fin Nx → ℝ) → ℝ)
    (l : Fin N → (Fin Nx → ℝ) → (Fin Nu → ℝ) → ℝ)
    (x : Fin (N + 1) → Fin Nx → ℝ) (u : Fin N → Fin Nu → ℝ) :
    discreteOCPCost φ l x u = φ (x (Fin.last N)) + ∑ k : Fin N, l k (x k.castSucc) (u k) := by rfl

/-- **Single shooting vs. multiple shooting dynamics equivalence**: a discrete state sequence
$x : \mathrm{Fin}(N + 1) \to \mathbb{R}^{N_x}$ satisfies $x_0 = \bar{x}$ and
$x_{k+1} = f_d(x_k, u_k)$ if and only if $x$ agrees identically with `Dynamics.stateRollout`. -/
theorem isDiscreteDynamics_iff_eq_stateRollout
    (f_d : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ))
    (x_bar : Fin Nx → ℝ) (x : Fin (N + 1) → Fin Nx → ℝ) (u : Fin N → Fin Nu → ℝ) :
    (x 0 = x_bar ∧ ∀ k : Fin N, x k.succ = f_d (x k.castSucc) (u k)) ↔
      ∀ k : Fin (N + 1), x k = PaperLib.Dynamics.stateRollout (fun _ s v ↦ f_d s v) x_bar
        (fun m ↦ if h : m < N then u ⟨m, h⟩ else 0) k := by
  constructor
  · rintro ⟨hx0, hstep⟩ k
    refine Fin.induction
      (by simpa [PaperLib.Dynamics.stateRollout_zero] using hx0) (fun i ih ↦ ?_) k
    rw [hstep i, ih, Fin.val_succ, PaperLib.Dynamics.stateRollout_succ, Fin.val_castSucc]
    simp only [i.isLt, ↓reduceDIte, Fin.eta]
  · intro h
    refine ⟨by simpa [PaperLib.Dynamics.stateRollout_zero] using h 0, fun k ↦ ?_⟩
    rw [h k.succ, h k.castSucc, Fin.val_succ, PaperLib.Dynamics.stateRollout_succ,
      Fin.val_castSucc]
    simp only [k.isLt, ↓reduceDIte, Fin.eta]

/-- **Equivalence of multiple-shooting and single-shooting feasible sets**: `(x, u)` is feasible
for the multiple-shooting discrete-time OCP if and only if `x` is the rolled-out trajectory of `u`
and satisfies the path and terminal inequality constraints along the rollout. -/
theorem isDiscreteOCPFeasible_iff_singleShooting
    (f_d : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ))
    (g : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Ng → ℝ)) (g_f : (Fin Nx → ℝ) → (Fin Ngf → ℝ))
    (x_bar : Fin Nx → ℝ) (x : Fin (N + 1) → Fin Nx → ℝ) (u : Fin N → Fin Nu → ℝ) :
    let roll := PaperLib.Dynamics.stateRollout (fun _ s v ↦ f_d s v) x_bar
      (fun m ↦ if h : m < N then u ⟨m, h⟩ else 0)
    IsDiscreteOCPFeasible f_d g g_f x_bar x u ↔
      (∀ k : Fin (N + 1), x k = roll k) ∧ (∀ k : Fin N, ∀ j : Fin Ng, g (roll k) (u k) j ≤ 0) ∧
        (∀ j : Fin Ngf, g_f (roll N) j ≤ 0) := by
  intro roll; rw [isDiscreteOCPFeasible_iff]; constructor
  · rintro ⟨hx0, hstep, hpath, hterm⟩
    have hroll := (isDiscreteDynamics_iff_eq_stateRollout f_d x_bar x u).mp ⟨hx0, hstep⟩
    exact ⟨hroll, fun k j ↦ by simpa [hroll k.castSucc, Fin.val_castSucc] using hpath k j,
      fun j ↦ by simpa [hroll (Fin.last N), Fin.val_last] using hterm j⟩
  · rintro ⟨hroll, hpath, hterm⟩
    have ⟨hx0, hstep⟩ := (isDiscreteDynamics_iff_eq_stateRollout f_d x_bar x u).mpr hroll
    exact ⟨hx0, hstep, fun k j ↦ by simpa [hroll k.castSucc, Fin.val_castSucc] using hpath k j,
      fun j ↦ by simpa [hroll (Fin.last N), Fin.val_last] using hterm j⟩

/-- Generic finite basis expansion $x(t) = \sum_{k=0}^K \alpha_k \phi_k(t)$ in a real module $E$. -/
def basisExpansion {K : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (α : Fin (K + 1) → ℝ) (φ : Fin (K + 1) → ℝ → E) (t : ℝ) : E :=
  ∑ k : Fin (K + 1), α k • φ k t

lemma basisExpansion_def {K : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (α : Fin (K + 1) → ℝ) (φ : Fin (K + 1) → ℝ → E) :
    basisExpansion α φ = fun t ↦ ∑ k : Fin (K + 1), α k • φ k t := by rfl

@[simp, grind =] lemma basisExpansion_apply {K : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (α : Fin (K + 1) → ℝ) (φ : Fin (K + 1) → ℝ → E) (t : ℝ) :
    basisExpansion α φ t = ∑ k : Fin (K + 1), α k • φ k t := by rfl

/-- Termwise differentiation of a finite basis expansion `basisExpansion α φ` at `t`. -/
theorem hasDerivAt_basisExpansion {K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Fin (K + 1) → ℝ} {φ : Fin (K + 1) → ℝ → E} {φ' : Fin (K + 1) → E} {t : ℝ}
    (hφ : ∀ k : Fin (K + 1), HasDerivAt (φ k) (φ' k) t) :
    HasDerivAt (basisExpansion α φ) (∑ k : Fin (K + 1), α k • φ' k) t := by
  rw [basisExpansion_def]
  exact HasDerivAt.fun_sum fun k _ ↦ (hφ k).const_smul (α k)

/-- **Lagrange collocation interpolation property**: for `K + 1` pairwise distinct nodes
`τ_nod : Fin (K + 1) → ℝ`, the basis expansion with coefficients `α k = x (τ_nod k)` and Lagrange
basis functions `ϕ k t = (Lagrange.basis Finset.univ τ_nod k).eval t` reproduces `x (τ_nod i)` at
every collocation node `τ_nod i`. -/
theorem lagrange_basisExpansion_eval_node {K : ℕ} {τ_nod : Fin (K + 1) → ℝ}
    (hτ : Function.Injective τ_nod) (x : ℝ → ℝ) (i : Fin (K + 1)) :
    basisExpansion (fun k ↦ x (τ_nod k))
      (fun k t ↦ (Lagrange.basis Finset.univ τ_nod k).eval t) (τ_nod i) = x (τ_nod i) := by
  simp only [basisExpansion_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Lagrange.eval_basis_self hτ.injOn (Finset.mem_univ i), mul_one]
  rw [Finset.sum_eq_zero fun k hk ↦ by
    rw [Lagrange.eval_basis_of_ne (Finset.mem_erase.mp hk).1 (Finset.mem_univ i), mul_zero],
    add_zero]

/-- **Exact polynomial reproduction in the Lagrange collocation basis**: every polynomial `p : ℝ[X]`
of degree at most `K` equals its `basisExpansion` over the Lagrange basis at any `K + 1` pairwise
distinct nodes `τ_nod`. -/
theorem eval_eq_lagrange_basisExpansion_of_natDegree_le {K : ℕ} {τ_nod : Fin (K + 1) → ℝ}
    (hτ : Function.Injective τ_nod) {p : ℝ[X]} (hp : p.natDegree ≤ K) (t : ℝ) :
    p.eval t = basisExpansion (fun k ↦ p.eval (τ_nod k))
      (fun k s ↦ (Lagrange.basis Finset.univ τ_nod k).eval s) t := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (K + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have hinterp := Lagrange.eq_interpolate hτ.injOn hdeg
  have hev := congrArg (Polynomial.eval t) hinterp
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hev
  simpa only [basisExpansion_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C,
    mul_comm] using hev

end OptimalControlProblem

/-! ### Section 3.1: Affine Time Transformation, LGL Nodes, Weights, and Quadrature -/

section AffineTimeAndLGLQuadrature

/-- Affine time map $t(\tau) = \frac{t_f - t_0}{2}\tau + \frac{t_f + t_0}{2}$ from $[-1, 1]$ to
$[t_0, t_f]$. -/
noncomputable def affineTime (t₀ t_f τ : ℝ) : ℝ := ((t_f - t₀) / 2) * τ + (t_f + t₀) / 2

lemma affineTime_def (t₀ t_f : ℝ) :
    affineTime t₀ t_f = fun τ ↦ ((t_f - t₀) / 2) * τ + (t_f + t₀) / 2 := by rfl

@[simp, grind =] lemma affineTime_apply (t₀ t_f τ : ℝ) :
    affineTime t₀ t_f τ = ((t_f - t₀) / 2) * τ + (t_f + t₀) / 2 := by rfl

lemma affineTime_neg_one (t₀ t_f : ℝ) : affineTime t₀ t_f (-1) = t₀ := by
  rw [affineTime_apply]; ring

lemma affineTime_one (t₀ t_f : ℝ) : affineTime t₀ t_f 1 = t_f := by rw [affineTime_apply]; ring

lemma affineTime_zero_left (t_f τ : ℝ) : affineTime 0 t_f τ = (t_f / 2) * (τ + 1) := by
  rw [affineTime_apply]; ring

/-- For `t₀ ≤ t_f` and `τ ∈ [-1, 1]`, `affineTime t₀ t_f τ` lies in `[t₀, t_f]`. -/
theorem affineTime_mem_Icc {t₀ t_f τ : ℝ} (ht : t₀ ≤ t_f) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) :
    affineTime t₀ t_f τ ∈ Set.Icc t₀ t_f := by
  simp only [affineTime_apply, Set.mem_Icc]; exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩

/-- For `t₀ < t_f`, `affineTime t₀ t_f` is strictly increasing on `ℝ`. -/
theorem strictMono_affineTime {t₀ t_f : ℝ} (ht : t₀ < t_f) : StrictMono (affineTime t₀ t_f) :=
  fun _ _ h ↦ by simp only [affineTime_apply]; nlinarith

/-- Derivative of `affineTime t₀ t_f` at every `τ : ℝ` equals `(t_f - t_0) / 2`. -/
theorem hasDerivAt_affineTime (t₀ t_f τ : ℝ) :
    HasDerivAt (affineTime t₀ t_f) ((t_f - t₀) / 2) τ := by
  simpa [affineTime_def] using
    ((hasDerivAt_id τ).const_mul ((t_f - t₀) / 2)).add_const ((t_f + t₀) / 2)

/-- Inverse affine time map $\tau(t) = (2t - (t_f + t_0)) / (t_f - t_0)$ from $[t_0, t_f]$ to
$[-1, 1]$ when $t_0 \ne t_f$. -/
noncomputable def invAffineTime (t₀ t_f t : ℝ) : ℝ := (2 * t - (t_f + t₀)) / (t_f - t₀)

lemma invAffineTime_def (t₀ t_f : ℝ) :
    invAffineTime t₀ t_f = fun t ↦ (2 * t - (t_f + t₀)) / (t_f - t₀) := by rfl

@[simp, grind =] lemma invAffineTime_apply (t₀ t_f t : ℝ) :
    invAffineTime t₀ t_f t = (2 * t - (t_f + t₀)) / (t_f - t₀) := by rfl

/-- Left-inverse identity `invAffineTime t₀ t_f (affineTime t₀ t_f τ) = τ` for `t₀ ≠ t_f`. -/
theorem invAffineTime_affineTime {t₀ t_f : ℝ} (hne : t₀ ≠ t_f) (τ : ℝ) :
    invAffineTime t₀ t_f (affineTime t₀ t_f τ) = τ := by
  have hsub : t_f - t₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [invAffineTime_apply, affineTime_apply]; field_simp [hsub]; ring

/-- Right-inverse identity `affineTime t₀ t_f (invAffineTime t₀ t_f t) = t` for `t₀ ≠ t_f`. -/
theorem affineTime_invAffineTime {t₀ t_f : ℝ} (hne : t₀ ≠ t_f) (t : ℝ) :
    affineTime t₀ t_f (invAffineTime t₀ t_f t) = t := by
  have hsub : t_f - t₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [affineTime_apply, invAffineTime_apply]; field_simp [hsub]; ring

/-- For `t₀ < t_f` and `t ∈ [t₀, t_f]`, `invAffineTime t₀ t_f t` lies in `[-1, 1]`. -/
theorem invAffineTime_mem_Icc {t₀ t_f t : ℝ} (ht : t₀ < t_f) (hm : t ∈ Set.Icc t₀ t_f) :
    invAffineTime t₀ t_f t ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpos : 0 < t_f - t₀ := sub_pos.mpr ht
  simp only [invAffineTime_apply, Set.mem_Icc]
  exact ⟨(le_div_iff₀ hpos).mpr (by linarith [hm.1]), (div_le_iff₀ hpos).mpr (by linarith [hm.2])⟩

/-- Derivative of `invAffineTime t₀ t_f` at every `t : ℝ` equals `2 / (t_f - t₀)`. -/
theorem hasDerivAt_invAffineTime (t₀ t_f t : ℝ) :
    HasDerivAt (invAffineTime t₀ t_f) (2 / (t_f - t₀)) t := by
  simpa [invAffineTime_def] using
    (((hasDerivAt_id t).const_mul 2).sub_const (t_f + t₀)).div_const (t_f - t₀)

/-- For `t₀ < t_f`, `affineTime t₀ t_f` is a bijection from `[-1, 1]` onto `[t₀, t_f]`. -/
theorem bijOn_affineTime {t₀ t_f : ℝ} (ht : t₀ < t_f) :
    Set.BijOn (affineTime t₀ t_f) (Set.Icc (-1 : ℝ) 1) (Set.Icc t₀ t_f) :=
  ⟨fun _ hτ ↦ affineTime_mem_Icc ht.le hτ, (strictMono_affineTime ht).injective.injOn,
    fun t hm ↦ ⟨invAffineTime t₀ t_f t, invAffineTime_mem_Icc ht hm,
      affineTime_invAffineTime ht.ne t⟩⟩

/-- **Integral scaling under the affine time map**:
$\int_{t_0}^{t_f} h(t)\,\mathrm{d}t = \frac{t_f - t_0}{2} \int_{-1}^{1} h(t(\tau))\,\mathrm{d}\tau$
for arbitrary endpoints $t_0, t_f \in \mathbb{R}$ and any $h : \mathbb{R} \to \mathbb{R}$. -/
theorem integral_affineTime_eq (t₀ t_f : ℝ) (h : ℝ → ℝ) :
    ∫ t in t₀..t_f, h t = ((t_f - t₀) / 2) * ∫ τ in (-1 : ℝ)..1, h (affineTime t₀ t_f τ) := by
  by_cases hEq : t₀ = t_f
  · subst hEq; simp
  · have ha : (t_f - t₀) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hEq)) two_ne_zero
    have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1) (f := h)
      ha ((t_f + t₀) / 2)
    rw [show (t_f - t₀) / 2 * (-1) + (t_f + t₀) / 2 = t₀ by ring,
      show (t_f - t₀) / 2 * 1 + (t_f + t₀) / 2 = t_f by ring, smul_eq_mul] at hsub
    have hmul := congrArg (((t_f - t₀) / 2) * ·) hsub
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul] at hmul
    simpa only [affineTime_apply] using hmul.symm

/-- Integral scaling on $[0, t_f]$:
$\int_0^{t_f} h(t)\,\mathrm{d}t =
\frac{t_f}{2} \int_{-1}^{1} h\!\left(\frac{t_f}{2}(\tau + 1)\right)\mathrm{d}\tau$. -/
theorem integral_affineTime_zero_left (t_f : ℝ) (h : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..t_f, h t = (t_f / 2) * ∫ τ in (-1 : ℝ)..1, h ((t_f / 2) * (τ + 1)) := by
  simpa only [sub_zero, affineTime_zero_left] using integral_affineTime_eq 0 t_f h

/-- **Chain-rule derivative scaling under `affineTime`**: if $x : \mathbb{R} \to E$ has derivative
$x'$ at $t(\tau)$, then $\tau \mapsto x(t(\tau))$ has derivative $\frac{t_f - t_0}{2} \cdot x'$ at
$\tau$. -/
theorem hasDerivAt_comp_affineTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ → E} {x' : E} {t₀ t_f τ : ℝ} (hx : HasDerivAt x x' (affineTime t₀ t_f τ)) :
    HasDerivAt (fun s ↦ x (affineTime t₀ t_f s)) (((t_f - t₀) / 2) • x') τ :=
  hx.scomp τ (hasDerivAt_affineTime t₀ t_f τ)

/-- Reference `(P + 1)`-point Legendre–Gauss–Lobatto (LGL) quadrature on `[-1, 1]`. -/
noncomputable def lglQuadrature (P : ℕ) (h : ℝ → ℝ) : ℝ :=
  ∑ i : Fin (P + 1), gllRefWeights P i * h (gllRefNodes P i)

lemma lglQuadrature_def (P : ℕ) :
    lglQuadrature P =
      fun h ↦ ∑ i : Fin (P + 1), gllRefWeights P i * h (gllRefNodes P i) := by rfl

@[simp, grind =] lemma lglQuadrature_apply (P : ℕ) (h : ℝ → ℝ) :
    lglQuadrature P h = ∑ i : Fin (P + 1), gllRefWeights P i * h (gllRefNodes P i) := by rfl

/-- **Interior LGL node characterization**: for `1 ≤ P`, every interior reference LGL node
`gllRefNodes P i` (`i ≠ 0`, `i ≠ Fin.last P`) is a root of `(Polynomial.legendre P).derivative`. -/
theorem eval_derivative_legendre_gllRefNodes_interior {P : ℕ} (hP : 1 ≤ P)
    {i : Fin (P + 1)} (hi0 : i ≠ 0) (hiL : i ≠ Fin.last P) :
    (Polynomial.legendre P).derivative.eval (gllRefNodes P i) = 0 := by
  have hmono := strictMono_gllRefNodes hP
  have hgt : (-1 : ℝ) < gllRefNodes P i := gllRefNodes_zero P ▸ hmono (Fin.pos_of_ne_zero hi0)
  have hlt : gllRefNodes P i < 1 :=
    gllRefNodes_last hP ▸ hmono (lt_of_le_of_ne (Fin.le_last i) hiL)
  have hlob := eval_lobattoPoly_gllRefNodes hP i
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X] at hlob
  exact (mul_eq_zero.mp hlob).resolve_left (by nlinarith)

/-- Left-endpoint LGL weight formula: for `1 ≤ P` ($N = P + 1$ nodes),
$w_0 = 2 / (N(N - 1)) = 2 / ((P + 1) P)$. -/
theorem gllRefWeights_zero {P : ℕ} (hP : 1 ≤ P) :
    gllRefWeights P 0 = 2 / (((P + 1 : ℕ) : ℝ) * (P : ℝ)) := by
  rw [gllRefWeights_eq_legendre_sq hP 0, gllRefNodes_zero, Polynomial.legendre_eval_neg_one]
  have hsq : ((-1 : ℝ) ^ P) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hsq, mul_one]; push_cast; ring

/-- Right-endpoint LGL weight formula: for `1 ≤ P` ($N = P + 1$ nodes),
$w_P = 2 / (N(N - 1)) = 2 / ((P + 1) P)$. -/
theorem gllRefWeights_last {P : ℕ} (hP : 1 ≤ P) :
    gllRefWeights P (Fin.last P) = 2 / (((P + 1 : ℕ) : ℝ) * (P : ℝ)) := by
  rw [gllRefWeights_eq_legendre_sq hP (Fin.last P), gllRefNodes_last hP,
    Polynomial.legendre_eval_one, one_pow, mul_one]; push_cast; ring

/-- Concrete interior-weight witness at $P = 2$ ($N = 3$ LGL nodes): the midpoint weight equals
$4 / 3$, matching the squared-denominator formula $2 / (N(N-1) P_2(0)^2)$ rather than $-2 / 3$. -/
theorem gllRefWeights_two_one : gllRefWeights 2 1 = 4 / 3 := by
  rw [gllRefWeights_eq_legendre_sq (by omega) 1, gllRefNodes_two_one, Polynomial.legendre_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]; norm_num

/-- **Endpoint-plus-interior decomposition of LGL quadrature**: for `1 ≤ P`, `lglQuadrature P h`
splits into the boundary terms at `-1` and `1` plus the sum over interior nodes. -/
theorem lglQuadrature_eq_endpoints_add_interior {P : ℕ} (hP : 1 ≤ P) (h : ℝ → ℝ) :
    lglQuadrature P h =
      gllRefWeights P 0 * h (-1) + gllRefWeights P (Fin.last P) * h 1 +
        ∑ i ∈ (Finset.univ.erase (0 : Fin (P + 1))).erase (Fin.last P),
          gllRefWeights P i * h (gllRefNodes P i) := by
  rw [lglQuadrature_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (P + 1)))]
  have hlast_ne : (Fin.last P : Fin (P + 1)) ≠ 0 := fun h0 ↦ by
    have := congrArg Fin.val h0; simp at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hlast_ne, Finset.mem_univ _⟩),
    gllRefNodes_zero, gllRefNodes_last hP, ← add_assoc]

/-- **Polynomial exactness of LGL quadrature on `[-1, 1]`**: for `1 ≤ P` ($N = P + 1$ nodes) and
every polynomial `p : ℝ[X]` of degree at most `2 * P - 1` ($2N - 3$), `lglQuadrature P` reproduces
`∫ τ in (-1)..1, p.eval τ` exactly. -/
theorem lglQuadrature_exact_poly {P : ℕ} (hP : 1 ≤ P) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * P - 1) :
    lglQuadrature P (fun τ ↦ p.eval τ) = ∫ τ in (-1 : ℝ)..1, p.eval τ := by
  rw [lglQuadrature_apply]
  exact gllRefWeights_exact hP hp

/-- **Polynomial exactness of mapped LGL quadrature on `[t₀, t_f]`**: for `1 ≤ P` and every
polynomial `p : ℝ[X]` of degree at most `2 * P - 1`, scaling `lglQuadrature P` by `(t_f - t₀) / 2`
integrates `p` exactly over `t₀..t_f`. -/
theorem lglQuadrature_affineTime_exact_poly {P : ℕ} (hP : 1 ≤ P) (t₀ t_f : ℝ)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2 * P - 1) :
    ((t_f - t₀) / 2) * lglQuadrature P (fun τ ↦ p.eval (affineTime t₀ t_f τ)) =
      ∫ t in t₀..t_f, p.eval t := by
  let a : ℝ[X] := Polynomial.C ((t_f - t₀) / 2) * Polynomial.X + Polynomial.C ((t_f + t₀) / 2)
  have ha_deg : a.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
  have hcomp_deg : (p.comp a).natDegree ≤ 2 * P - 1 := (Polynomial.natDegree_comp_le.trans
    (by simpa using Nat.mul_le_mul_left p.natDegree ha_deg)).trans hp
  have heval : ∀ τ : ℝ, (p.comp a).eval τ = p.eval (affineTime t₀ t_f τ) := fun τ ↦ by
    simp [a, Polynomial.eval_comp, affineTime_apply]
  rw [integral_affineTime_eq t₀ t_f (fun t ↦ p.eval t)]
  congr 1; simpa only [heval] using lglQuadrature_exact_poly hP hcomp_deg

end AffineTimeAndLGLQuadrature

/-! ### Section 3.1 Formalization Note Counterexamples -/

section FormalizationNoteCounterexamples

/-- Literal interior LGL weight formula printed in Section 3.1, Eq. (4)
(`ecc23_safetyenvelopecollocation.tex:172-176`) without squaring $\mathcal{L}_{N - 1}(\tau_i)$:
$w_i^{\mathrm{prt}} = 2 / (N (N - 1) \mathcal{L}_{N - 1}(\tau_i))$. -/
noncomputable def printedLGLWeight (N : ℕ) (τ : ℝ) : ℝ :=
  2 / (((N : ℝ) * ((N : ℝ) - 1)) * (Polynomial.legendre (N - 1)).eval τ)

lemma printedLGLWeight_def (N : ℕ) (τ : ℝ) :
    printedLGLWeight N τ =
      2 / (((N : ℝ) * ((N : ℝ) - 1)) * (Polynomial.legendre (N - 1)).eval τ) := by rfl

@[simp, grind =] lemma printedLGLWeight_apply (N : ℕ) (τ : ℝ) :
    printedLGLWeight N τ =
      2 / (((N : ℝ) * ((N : ℝ) - 1)) * (Polynomial.legendre (N - 1)).eval τ) := by rfl

/-- **Counterexample to the unsquared interior LGL weight formula**: at $N = 3$ ($P = 2$) and
interior node $\tau_1 = 0$, the printed formula evaluates to $-2 / 3 < 0$, whereas the true LGL
weight `gllRefWeights 2 1` equals $4 / 3 > 0$. -/
theorem printedLGLWeight_three_interior_eq :
    printedLGLWeight 3 (gllRefNodes 2 1) = -2 / 3 ∧
      printedLGLWeight 3 (gllRefNodes 2 1) < 0 ∧
      printedLGLWeight 3 (gllRefNodes 2 1) ≠ gllRefWeights 2 1 := by
  have hw : printedLGLWeight 3 (gllRefNodes 2 1) = -2 / 3 := by
    rw [printedLGLWeight_apply, gllRefNodes_two_one, show (3 : ℕ) - 1 = 2 by rfl,
      Polynomial.legendre_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    norm_num
  refine ⟨hw, by linarith, ?_⟩
  rw [hw, gllRefWeights_two_one]
  norm_num

/-- **Quadrature failure of the unsquared interior LGL weight**: at $N = 3$, summing the two
endpoint weights $2 / (3 \cdot 2) = 1 / 3$ and the printed interior weight $-2 / 3$ gives $0$,
failing to integrate the constant polynomial $1$ over $[-1, 1]$
($\int_{-1}^1 1\,\mathrm{d}\tau = 2$). -/
theorem printedLGLWeight_three_sum_ne_two :
    2 / ((3 : ℝ) * ((3 : ℝ) - 1)) + printedLGLWeight 3 (gllRefNodes 2 1) +
        2 / ((3 : ℝ) * ((3 : ℝ) - 1)) = 0 ∧
      (0 : ℝ) ≠ ∫ _ in (-1 : ℝ)..1, (1 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [printedLGLWeight_three_interior_eq.1]; norm_num
  · simp; norm_num

end FormalizationNoteCounterexamples

end Papers.arxiv_2211_14853
