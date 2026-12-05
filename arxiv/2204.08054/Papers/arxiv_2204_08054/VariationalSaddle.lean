module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Aragon, Julian Fernandez Bonder,
   Diana Rubio, "Effective numerical computation of $p(x)-$Laplace equations in 2D",
   arXiv:2204.08054v1, https://arxiv.org/abs/2204.08054. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.VariableLebesgue.Sobolev
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.EReal.Operations
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts

/-!
# Variational Formulation, Augmented Lagrangian, and Saddle Points

This module formalizes Section 4.1 (lines 267–302) of Adriana Aragón, Julián Fernández Bonder, and
Diana Rubio, *Effective numerical computation of $p(x)$-Laplace equations in 2D*
(`arXiv:2204.08054v1`, dated `2022-04-17`), under standard Lean axioms:

- **Primal minimization problem**: functionals `primalF`, `primalG`, and `primalObj`, global
  minimizer predicate `IsPrimalMin`, and Euler–Lagrange equivalence `isPrimalMin_iff_weakEq`.
- **Augmented Lagrangian and saddle points**: `EReal`-valued $L^2$ penalty `l2Penalty`, augmented
  Lagrangian `augLagrangian`, and saddle-point predicate `IsSaddlePoint`.
- **Saddle-point characterization and first-order optimality**: `isSaddlePoint_forward`, repaired
  `isSaddlePoint_backward`, `isSaddlePoint_iff`, `exists_isSaddlePoint_iff`,
  `IsSaddlePoint.primal_weak_eq`, `IsSaddlePoint.dual_var_ineq`, and
  `IsSaddlePoint.varEnergy_subgrad_le`.
- **Witness and erratum counterexample**: nonzero smooth bump solution on the unit disk with
  variable exponent `witnessExp` (`witness_exists_nonzero_saddle`) and counterexample to the
  unconditioned backward direction (`erratum_saddleBackward_counterexample`).

## Main declarations

* `Papers.arxiv_2204_08054.primalF`, `Papers.arxiv_2204_08054.primalG`,
  `Papers.arxiv_2204_08054.primalObj`, `Papers.arxiv_2204_08054.IsPrimalMin`,
  `Papers.arxiv_2204_08054.isPrimalMin_iff_weakEq`.
* `Papers.arxiv_2204_08054.l2Penalty`, `Papers.arxiv_2204_08054.augLagrangian`,
  `Papers.arxiv_2204_08054.IsSaddlePoint`.
* `Papers.arxiv_2204_08054.isSaddlePoint_forward`,
  `Papers.arxiv_2204_08054.isSaddlePoint_backward`,
  `Papers.arxiv_2204_08054.isSaddlePoint_iff`,
  `Papers.arxiv_2204_08054.exists_isSaddlePoint_iff`,
  `Papers.arxiv_2204_08054.IsSaddlePoint.primal_weak_eq`,
  `Papers.arxiv_2204_08054.IsSaddlePoint.dual_var_ineq`,
  `Papers.arxiv_2204_08054.IsSaddlePoint.varEnergy_subgrad_le`.
* `Papers.arxiv_2204_08054.witness_exists_nonzero_saddle`,
  `Papers.arxiv_2204_08054.witness_exists_nonzero_saddle_memLp_two`,
  `Papers.arxiv_2204_08054.erratum_saddleBackward_counterexample`.

## Source correspondence

* Section 4.1 (`\eqref{P}`, lines 272–280): `primalF`, `primalG`, `primalObj`, `IsPrimalMin`.
* Section 4.1 (lines 282–296): `l2Penalty`, `augLagrangian`, `IsSaddlePoint`.
* Section 4.1, Theorem 4.2 (lines 299–301): `isSaddlePoint_forward`, `isSaddlePoint_backward`,
  `exists_isSaddlePoint_iff`.

## Formalization Notes

* Section 4, Theorem 4.2 (lines 299–301 of `aragon-bonder-rubio.tex`, `arXiv:2204.08054v1`):
  the theorem claims $(u^*, \nu^*, \eta^*)$ is a saddle point of $\mathcal{L}_r$ iff $u^*$ solves
  (P) and $\nabla u^* = \nu^*$. The backward direction fails unless $\eta^* =
  |\nabla u^*|^{p(x)-2}\nabla u^*$ a.e. on $\Omega$ (equivalently, existence of such $\eta^*$
  characterizes solutions of (P)). Taking $u^* = 0$, $\nu^* = 0$, $f = 0$, and $\eta^* = (1, 0)$
  on the unit disk in $\mathbb{R}^2$ with `witnessExp` refutes the unconditioned converse for
  every $r \ge 0$ (`erratum_saddleBackward_counterexample`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory MeasureTheory.VariableLebesgue Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2204_08054

/-! ### Helper lemmas for `W1px0` and `VarLpVec` -/

section Helpers

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} [Fact (MemP1 p)]
  {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤}

private lemma w1px0_value_zero_ae : W1px0.value (0 : W1px0 p Ω hΩ) =ᵐ[volume.restrict Ω] 0 :=
  (W1px.coeFn_valueL (0 : W1px p Ω)).symm.trans (by rw [map_zero]; exact VarLpVec.coeFn_zero)

private lemma w1px0_value_add_ae (u v : W1px0 p Ω hΩ) :
    W1px0.value (u + v) =ᵐ[volume.restrict Ω] fun x ↦ W1px0.value u x + W1px0.value v x :=
  TauCeti.W1p.value_add_ae u.1.1 v.1.1

private lemma w1px0_value_neg_ae (u : W1px0 p Ω hΩ) :
    W1px0.value (-u) =ᵐ[volume.restrict Ω] fun x ↦ -W1px0.value u x :=
  TauCeti.W1p.value_neg_ae u.1.1

private lemma w1px0_value_sub_ae (u v : W1px0 p Ω hΩ) :
    W1px0.value (u - v) =ᵐ[volume.restrict Ω] fun x ↦ W1px0.value u x - W1px0.value v x := by
  rw [sub_eq_add_neg]
  filter_upwards [w1px0_value_add_ae u (-v), w1px0_value_neg_ae v] with x h1 h2
  rw [h1, h2, sub_eq_add_neg]

private lemma w1px0_value_smul_ae (c : ℝ) (u : W1px0 p Ω hΩ) :
    W1px0.value (c • u) =ᵐ[volume.restrict Ω] fun x ↦ c * W1px0.value u x :=
  TauCeti.W1p.value_smul_ae c u.1.1

private lemma w1px0_gradient_zero_ae :
    W1px0.gradient (0 : W1px0 p Ω hΩ) =ᵐ[volume.restrict Ω] 0 :=
  (W1px.coeFn_gradientL (0 : W1px p Ω)).symm.trans (by rw [map_zero]; exact VarLpVec.coeFn_zero)

private lemma w1px0_gradient_add_ae (u v : W1px0 p Ω hΩ) :
    W1px0.gradient (u + v) =ᵐ[volume.restrict Ω]
      fun x ↦ W1px0.gradient u x + W1px0.gradient v x := by
  rw [W1px0.gradient_def, W1px0.gradient_def]
  change (TauCeti.W1p.gradient (u.1.1 + v.1.1) : _ → _) =ᵐ[volume.restrict Ω] _
  rw [TauCeti.W1p.gradient_add]; exact Lp.coeFn_add _ _

private lemma w1px0_gradient_neg_ae (u : W1px0 p Ω hΩ) :
    W1px0.gradient (-u) =ᵐ[volume.restrict Ω] fun x ↦ -W1px0.gradient u x := by
  rw [W1px0.gradient_def]
  change (TauCeti.W1p.gradient (-u.1.1) : _ → _) =ᵐ[volume.restrict Ω] _
  rw [TauCeti.W1p.gradient_neg]; exact Lp.coeFn_neg _

private lemma w1px0_gradient_sub_ae (u v : W1px0 p Ω hΩ) :
    W1px0.gradient (u - v) =ᵐ[volume.restrict Ω]
      fun x ↦ W1px0.gradient u x - W1px0.gradient v x := by
  rw [sub_eq_add_neg]
  filter_upwards [w1px0_gradient_add_ae u (-v), w1px0_gradient_neg_ae v] with x h1 h2
  rw [h1, h2, sub_eq_add_neg]

private lemma w1px0_gradient_smul_ae (c : ℝ) (u : W1px0 p Ω hΩ) :
    W1px0.gradient (c • u) =ᵐ[volume.restrict Ω] fun x ↦ c • W1px0.gradient u x := by
  rw [W1px0.gradient_def]
  change (TauCeti.W1p.gradient (c • u.1.1) : _ → _) =ᵐ[volume.restrict Ω] _
  rw [← TauCeti.W1p.gradientL_apply (c • u.1.1), map_smul, TauCeti.W1p.gradientL_apply u.1.1]
  exact Lp.coeFn_smul c _

private lemma memVarLpVec_add_fun {q : EuclideanSpace ℝ (Fin n) → ℝ} [Fact (MemP1 q)]
    {S : Set (EuclideanSpace ℝ (Fin n))} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : EuclideanSpace ℝ (Fin n) → F} (hu : MemVarLpVec q S u) (hv : MemVarLpVec q S v) :
    MemVarLpVec q S (fun x ↦ u x + v x) :=
  (VarLpVec.mk u hu + VarLpVec.mk v hv).memVarLpVec.congr_ae
    ((VarLpVec.coeFn_add _ _).trans ((VarLpVec.coeFn_mk _ _).add (VarLpVec.coeFn_mk _ _)))

private lemma memVarLpVec_smul_fun {q : EuclideanSpace ℝ (Fin n) → ℝ} [Fact (MemP1 q)]
    {S : Set (EuclideanSpace ℝ (Fin n))} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) {u : EuclideanSpace ℝ (Fin n) → F} (hu : MemVarLpVec q S u) :
    MemVarLpVec q S (fun x ↦ c • u x) :=
  (c • VarLpVec.mk u hu).memVarLpVec.congr_ae
    ((VarLpVec.coeFn_smul c _).trans ((VarLpVec.coeFn_mk _ _).const_smul c))

private lemma memVarLpVec_sub_fun {q : EuclideanSpace ℝ (Fin n) → ℝ} [Fact (MemP1 q)]
    {S : Set (EuclideanSpace ℝ (Fin n))} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : EuclideanSpace ℝ (Fin n) → F} (hu : MemVarLpVec q S u) (hv : MemVarLpVec q S v) :
    MemVarLpVec q S (fun x ↦ u x - v x) :=
  (VarLpVec.mk u hu - VarLpVec.mk v hv).memVarLpVec.congr_ae
    ((VarLpVec.coeFn_sub _ _).trans ((VarLpVec.coeFn_mk _ _).sub (VarLpVec.coeFn_mk _ _)))

omit [Fact (MemP1 p)] in
private lemma integrable_mul_of_memVarLpVec (hp : MemP p)
    {S : Set (EuclideanSpace ℝ (Fin n))} {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : MemVarLpVec (conjExponent p) S g) (hh : MemVarLpVec p S h) :
    Integrable (fun x ↦ g x * h x) (volume.restrict S) :=
  (integrable_inner_of_memVarLpVec hp hg hh).congr
    (Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])

end Helpers

/-! ### Minimization problem `\eqref{P}` and Euler–Lagrange equivalence -/

section PrimalProblem

variable {n : ℕ}

/-- Modular energy functional `F(ν) = ∫_Ω ‖ν(x)‖^{p(x)} / p(x) dx` in the minimization problem.
-/
def primalF (p : EuclideanSpace ℝ (Fin n) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  varEnergy p Ω ν

/-- Definitional unfolding of `primalF`. -/
lemma primalF_def (p : EuclideanSpace ℝ (Fin n) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    primalF p Ω ν = varEnergy p Ω ν := rfl

/-- Almost-everywhere congruence of `primalF`. -/
lemma primalF_congr_ae {p : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ν₁ ν₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : ν₁ =ᵐ[volume.restrict Ω] ν₂) : primalF p Ω ν₁ = primalF p Ω ν₂ :=
  integral_congr_ae (h.mono fun _ hx ↦ by simp [hx])

/-- Nonnegativity of `primalF` when `p ≥ 0` everywhere. -/
lemma primalF_nonneg {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : 0 ≤ primalF p Ω ν :=
  varEnergy_nonneg hp ν

section PrimalGOps

variable {p : EuclideanSpace ℝ (Fin n) → ℝ}
  (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) [Fact (MemP1 p)]
  {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤}
  (f : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ)

/-- Linear forcing functional `G(v) = - ∫_Ω f(x) v(x) dx` on `W_0^{1,p(·)}(Ω)`. -/
def primalG (v : W1px0 p Ω hΩ) : ℝ := - ∫ x in Ω, f x * W1px0.value v x

/-- Definitional unfolding of `primalG`. -/
lemma primalG_def (v : W1px0 p Ω hΩ) : primalG Ω f v = - ∫ x in Ω, f x * W1px0.value v x := rfl

/-- `primalG` vanishes at `0`. -/
@[simp] lemma primalG_zero : primalG Ω f (0 : W1px0 p Ω hΩ) = 0 := by
  have hae : (fun x ↦ f x * W1px0.value (0 : W1px0 p Ω hΩ) x) =ᵐ[volume.restrict Ω] 0 :=
    w1px0_value_zero_ae.mono fun x hx ↦ by dsimp at hx ⊢; rw [hx, mul_zero]
  rw [primalG_def, integral_congr_ae hae]; simp

/-- Additivity of `primalG` when `p ∈ 𝒫(ℝ^n)`. -/
lemma primalG_add (hp : MemP p) (u v : W1px0 p Ω hΩ) :
    primalG Ω f (u + v) = primalG Ω f u + primalG Ω f v := by
  have hae : (fun x ↦ f x * W1px0.value (u + v) x) =ᵐ[volume.restrict Ω]
      fun x ↦ f x * W1px0.value u x + f x * W1px0.value v x :=
    (w1px0_value_add_ae u v).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, mul_add]
  simp only [primalG_def]
  rw [integral_congr_ae hae, integral_add
    (integrable_mul_of_memVarLpVec hp f.memVarLpVec (W1px0.memVarLpVec_value u))
    (integrable_mul_of_memVarLpVec hp f.memVarLpVec (W1px0.memVarLpVec_value v)), neg_add]

/-- Negation property of `primalG`. -/
lemma primalG_neg (u : W1px0 p Ω hΩ) : primalG Ω f (-u) = -primalG Ω f u := by
  have hae : (fun x ↦ f x * W1px0.value (-u) x) =ᵐ[volume.restrict Ω]
      fun x ↦ -(f x * W1px0.value u x) :=
    (w1px0_value_neg_ae u).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, mul_neg]
  simp only [primalG_def]; rw [integral_congr_ae hae, integral_neg]

/-- Subtractivity of `primalG` when `p ∈ 𝒫(ℝ^n)`. -/
lemma primalG_sub (hp : MemP p) (u v : W1px0 p Ω hΩ) :
    primalG Ω f (u - v) = primalG Ω f u - primalG Ω f v := by
  rw [sub_eq_add_neg, primalG_add Ω f hp, primalG_neg, sub_eq_add_neg]

/-- Scalar homogeneity of `primalG`. -/
lemma primalG_smul (c : ℝ) (u : W1px0 p Ω hΩ) : primalG Ω f (c • u) = c * primalG Ω f u := by
  have hae : (fun x ↦ f x * W1px0.value (c • u) x) =ᵐ[volume.restrict Ω]
      fun x ↦ c * (f x * W1px0.value u x) :=
    (w1px0_value_smul_ae c u).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx]; ring
  simp only [primalG_def]; rw [integral_congr_ae hae, integral_const_mul, mul_neg]

end PrimalGOps

section PrimalMinDefs

variable (p : EuclideanSpace ℝ (Fin n) → ℝ)
  (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) [Fact (MemP1 p)]
  (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
  (f : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ)

/-- Objective functional `F(∇v) + G(v)` of the primal variational problem on `W_0^{1,p(·)}(Ω)`.
-/
def primalObj {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤}
    (f : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ)
    (v : W1px0 p Ω hΩ) : ℝ :=
  primalF p Ω (W1px0.gradient v) + primalG Ω f v

/-- Definitional unfolding of `primalObj`. -/
lemma primalObj_def {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤}
    (f : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ)
    (v : W1px0 p Ω hΩ) :
    primalObj p Ω f v = primalF p Ω (W1px0.gradient v) + primalG Ω f v := rfl

/-- Predicate expressing that `uStar` is a global minimizer of `primalObj` on `W_0^{1,p(·)}(Ω)`.
-/
def IsPrimalMin (uStar : W1px0 p Ω hΩ) : Prop :=
  ∀ v : W1px0 p Ω hΩ, primalObj p Ω f uStar ≤ primalObj p Ω f v

/-- Definitional unfolding of `IsPrimalMin`. -/
lemma isPrimalMin_def (uStar : W1px0 p Ω hΩ) :
    IsPrimalMin p Ω hΩ f uStar =
      (∀ v : W1px0 p Ω hΩ, primalObj p Ω f uStar ≤ primalObj p Ω f v) := rfl

end PrimalMinDefs

variable {p : EuclideanSpace ℝ (Fin n) → ℝ}
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} [Fact (MemP1 p)]
  {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤}
  {f : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ}
  {uStar : W1px0 p Ω hΩ}

/-- Characterization of `IsPrimalMin`. -/
@[simp, grind =]
lemma isPrimalMin_iff :
    IsPrimalMin p Ω hΩ f uStar ↔
      ∀ v : W1px0 p Ω hΩ, primalObj p Ω f uStar ≤ primalObj p Ω f v := Iff.rfl

private lemma isPrimalMin_dir_ineq (hp : MemP p) (hmin : IsPrimalMin p Ω hΩ f uStar)
    (v : W1px0 p Ω hΩ) :
    ∫ x in Ω, f x * W1px0.value v x ≤
      ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
        W1px0.gradient v x⟫_ℝ := by
  have htend := tendsto_varEnergy_sub_div_pos hp (W1px0.memVarLpVec_gradient uStar)
    (W1px0.memVarLpVec_gradient v)
  refine ge_of_tendsto htend (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
  have hObj := hmin (uStar + t • v)
  have hgrad : W1px0.gradient (uStar + t • v) =ᵐ[volume.restrict Ω]
      fun x ↦ W1px0.gradient uStar x + t • W1px0.gradient v x :=
    (w1px0_gradient_add_ae uStar (t • v)).trans <|
      (w1px0_gradient_smul_ae t v).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx]
  have hE_eq : varEnergy p ↑Ω (W1px0.gradient (uStar + t • v)) =
      varEnergy p ↑Ω (fun x ↦ W1px0.gradient uStar x + t • W1px0.gradient v x) :=
    integral_congr_ae (hgrad.mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx])
  rw [primalObj_def, primalObj_def, primalF_def, primalF_def, hE_eq, primalG_add Ω f hp,
    primalG_smul, primalG_def, primalG_def] at hObj
  rw [le_div_iff₀ ht]; linarith

/-- Euler–Lagrange characterization of primal minimizers: `uStar` minimizes `primalObj` on
`W_0^{1,p(·)}(Ω)` if and only if it satisfies the weak `p(·)`-Laplace equation
`∫_Ω ⟪J_{p(x)}(∇u*), ∇v⟫ = ∫_Ω f v` for every `v ∈ W_0^{1,p(·)}(Ω)`. -/
theorem isPrimalMin_iff_weakEq (hp : MemP p) :
    IsPrimalMin p Ω hΩ f uStar ↔
      ∀ v : W1px0 p Ω hΩ,
        ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
          W1px0.gradient v x⟫_ℝ = ∫ x in Ω, f x * W1px0.value v x := by
  constructor
  · intro hmin v
    have h1 := isPrimalMin_dir_ineq hp hmin v; have h2 := isPrimalMin_dir_ineq hp hmin (-v)
    have hae1 : (fun x ↦ f x * W1px0.value (-v) x) =ᵐ[volume.restrict Ω]
        fun x ↦ -(f x * W1px0.value v x) :=
      (w1px0_value_neg_ae v).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, mul_neg]
    have hae2 : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
        W1px0.gradient (-v) x⟫_ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ -⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
          W1px0.gradient v x⟫_ℝ :=
      (w1px0_gradient_neg_ae v).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, inner_neg_right]
    rw [integral_congr_ae hae1, integral_neg, integral_congr_ae hae2, integral_neg] at h2
    linarith
  · intro hweak v
    have hconv := varEnergy_convex_ineq hp (W1px0.memVarLpVec_gradient uStar)
      (W1px0.memVarLpVec_gradient v)
    have hae_grad : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
        W1px0.gradient v x - W1px0.gradient uStar x⟫_ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
          W1px0.gradient (v - uStar) x⟫_ℝ :=
      (w1px0_gradient_sub_ae v uStar).symm.mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx]
    have hpair : ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
          W1px0.gradient v x - W1px0.gradient uStar x⟫_ℝ = -primalG Ω f v + primalG Ω f uStar := by
      rw [integral_congr_ae hae_grad, hweak (v - uStar)]
      have hf1 := integrable_mul_of_memVarLpVec hp f.memVarLpVec (W1px0.memVarLpVec_value v)
      have hf2 := integrable_mul_of_memVarLpVec hp f.memVarLpVec (W1px0.memVarLpVec_value uStar)
      have hae_val : (fun x ↦ f x * W1px0.value (v - uStar) x) =ᵐ[volume.restrict Ω]
          fun x ↦ f x * W1px0.value v x - f x * W1px0.value uStar x :=
        (w1px0_value_sub_ae v uStar).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, mul_sub]
      rw [integral_congr_ae hae_val, integral_sub hf1 hf2, primalG_def, primalG_def]; ring
    rw [hpair] at hconv; simp only [primalObj_def, primalF_def]; linarith

end PrimalProblem

/-! ### Augmented Lagrangian and saddle points -/

section AugmentedLagrangian

variable {n : ℕ}

section L2PenaltySection

variable (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ)
  (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

/-- Extended-real quadratic penalty `(r / 2) ∫_Ω ‖ξ(x)‖^2 dx`, taking `⊤` when `r > 0` and
`ξ ∉ L^2(Ω)`. -/
def l2Penalty : EReal := ((r / 2 : ℝ) : EReal) * (∫⁻ x in Ω, ENNReal.ofReal (‖ξ x‖ ^ 2)).toEReal

/-- Definitional unfolding of `l2Penalty`. -/
lemma l2Penalty_def :
    l2Penalty Ω r ξ = ((r / 2 : ℝ) : EReal) * (∫⁻ x in Ω, ENNReal.ofReal (‖ξ x‖ ^ 2)).toEReal :=
  rfl

/-- At `r = 0`, `l2Penalty` vanishes identically. -/
@[simp] lemma l2Penalty_zero_r : l2Penalty Ω 0 ξ = 0 := by simp [l2Penalty_def]

end L2PenaltySection

/-- Nonnegativity of `l2Penalty` when `0 ≤ r`. -/
lemma l2Penalty_nonneg {r : ℝ} (hr : 0 ≤ r) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} : 0 ≤ l2Penalty Ω r ξ :=
  EReal.mul_nonneg (EReal.coe_nonneg.mpr (by positivity)) (EReal.coe_ennreal_nonneg _)

/-- Almost-everywhere congruence of `l2Penalty`. -/
lemma l2Penalty_congr_ae {Ω : Set (EuclideanSpace ℝ (Fin n))} (r : ℝ)
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : ξ₁ =ᵐ[volume.restrict Ω] ξ₂) : l2Penalty Ω r ξ₁ = l2Penalty Ω r ξ₂ := by
  have hlin : ∫⁻ x in Ω, ENNReal.ofReal (‖ξ₁ x‖ ^ 2) = ∫⁻ x in Ω, ENNReal.ofReal (‖ξ₂ x‖ ^ 2) :=
    lintegral_congr_ae (h.mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx])
  rw [l2Penalty_def, l2Penalty_def, hlin]

/-- Vanishing of `l2Penalty` when `ξ = 0` almost everywhere on `Ω`. -/
lemma l2Penalty_zero_ae {Ω : Set (EuclideanSpace ℝ (Fin n))} (r : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : ξ =ᵐ[volume.restrict Ω] 0) : l2Penalty Ω r ξ = 0 :=
  (l2Penalty_congr_ae r h).trans (by simp [l2Penalty_def])

/-- Identification of `l2Penalty` with the real Bochner integral when `‖ξ‖^2` is integrable on
`Ω`. -/
lemma l2Penalty_eq_coe_integral {Ω : Set (EuclideanSpace ℝ (Fin n))} (r : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hξ : Integrable (fun x ↦ ‖ξ x‖ ^ 2) (volume.restrict Ω)) :
    l2Penalty Ω r ξ = (((r / 2) * ∫ x in Ω, ‖ξ x‖ ^ 2 : ℝ) : EReal) := by
  have hfin : (∫⁻ x in Ω, ENNReal.ofReal (‖ξ x‖ ^ 2)) ≠ ⊤ := by
    have heq : (fun x ↦ ‖‖ξ x‖ ^ 2‖ₑ) = fun x ↦ ENNReal.ofReal (‖ξ x‖ ^ 2) := funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    have hlt := hξ.hasFiniteIntegral; rw [HasFiniteIntegral, heq] at hlt; exact hlt.ne
  have hint : ∫ x in Ω, ‖ξ x‖ ^ 2 = (∫⁻ x in Ω, ENNReal.ofReal (‖ξ x‖ ^ 2)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hξ.aestronglyMeasurable
  rw [l2Penalty_def, EReal.coe_mul, hint, EReal.coe_ennreal_toReal hfin]

/-- Identification of `l2Penalty` with the real Bochner integral when `ξ ∈ L^2(Ω)`. -/
lemma l2Penalty_eq_coe_integral_of_memLp {Ω : Set (EuclideanSpace ℝ (Fin n))} (r : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hξ : MemLp ξ 2 (volume.restrict Ω)) :
    l2Penalty Ω r ξ = (((r / 2) * ∫ x in Ω, ‖ξ x‖ ^ 2 : ℝ) : EReal) :=
  l2Penalty_eq_coe_integral r (by
    simpa using hξ.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)

section LagrangianDefs

variable (p : EuclideanSpace ℝ (Fin n) → ℝ)
  (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) [Fact (MemP1 p)]
  (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
  (f : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ) (r : ℝ)

/-- Augmented Lagrangian
`ℒ_r(v, ν, η) = F(ν) + G(v) + ∫_Ω ⟪η, ∇v - ν⟫ dx + (r / 2) ∫_Ω ‖∇v - ν‖^2 dx`
on `W_0^{1,p(·)}(Ω) × L^{p(·)}(Ω; ℝ^n) × L^{p'(·)}(Ω; ℝ^n)`. -/
def augLagrangian (v : W1px0 p Ω hΩ)
    (ν : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n)))
    (η : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace ℝ (Fin n))) : EReal :=
  ((primalF p Ω ν + primalG Ω f v +
      ∫ x in Ω, ⟪η x, W1px0.gradient v x - ν x⟫_ℝ : ℝ) : EReal) +
    l2Penalty Ω r (fun x ↦ W1px0.gradient v x - ν x)

/-- Definitional unfolding of `augLagrangian`. -/
lemma augLagrangian_def (v : W1px0 p Ω hΩ)
    (ν : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n)))
    (η : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace ℝ (Fin n))) :
    augLagrangian p Ω hΩ f r v ν η =
      ((primalF p Ω ν + primalG Ω f v +
          ∫ x in Ω, ⟪η x, W1px0.gradient v x - ν x⟫_ℝ : ℝ) : EReal) +
        l2Penalty Ω r (fun x ↦ W1px0.gradient v x - ν x) := rfl

/-- Saddle-point predicate for `augLagrangian p Ω hΩ f r`:
`ℒ_r(u*, ν*, η) ≤ ℒ_r(u*, ν*, η*) ≤ ℒ_r(v, ν, η*)` for all `η` and all `(v, ν)`. -/
def IsSaddlePoint (uStar : W1px0 p Ω hΩ)
    (νStar : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n)))
    (ηStar : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ η : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace ℝ (Fin n)),
    augLagrangian p Ω hΩ f r uStar νStar η ≤ augLagrangian p Ω hΩ f r uStar νStar ηStar) ∧
  (∀ (v : W1px0 p Ω hΩ)
      (ν : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n))),
    augLagrangian p Ω hΩ f r uStar νStar ηStar ≤ augLagrangian p Ω hΩ f r v ν ηStar)

/-- Definitional unfolding of `IsSaddlePoint`. -/
lemma isSaddlePoint_def (uStar : W1px0 p Ω hΩ)
    (νStar : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n)))
    (ηStar : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace ℝ (Fin n))) :
    IsSaddlePoint p Ω hΩ f r uStar νStar ηStar =
      ((∀ η : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n)))
          (EuclideanSpace ℝ (Fin n)),
        augLagrangian p Ω hΩ f r uStar νStar η ≤ augLagrangian p Ω hΩ f r uStar νStar ηStar) ∧
      (∀ (v : W1px0 p Ω hΩ)
          (ν : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n))),
        augLagrangian p Ω hΩ f r uStar νStar ηStar ≤ augLagrangian p Ω hΩ f r v ν ηStar)) := rfl

end LagrangianDefs

/-- When `∇v = ν` almost everywhere on `Ω`, `augLagrangian p Ω hΩ f r v ν η` collapses to
`((primalObj p Ω f v : ℝ) : EReal)` for every multiplier `η` and penalty `r`. -/
lemma augLagrangian_eq_primalObj {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} [Fact (MemP1 p)]
    {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤}
    {f : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ} (r : ℝ)
    {v : W1px0 p Ω hΩ}
    {ν : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n))}
    (η : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace ℝ (Fin n)))
    (hgrad : W1px0.gradient v =ᵐ[volume.restrict Ω] ν) :
    augLagrangian p Ω hΩ f r v ν η = ((primalObj p Ω f v : ℝ) : EReal) := by
  have hdiff : (fun x ↦ W1px0.gradient v x - ν x) =ᵐ[volume.restrict Ω] 0 :=
    hgrad.mono fun _ hx ↦ sub_eq_zero.mpr hx
  have hint_ae : (fun x ↦ ⟪η x, W1px0.gradient v x - ν x⟫_ℝ) =ᵐ[volume.restrict Ω] 0 :=
    hdiff.mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, inner_zero_right]
  have hint : ∫ x in Ω, ⟪η x, W1px0.gradient v x - ν x⟫_ℝ = 0 := by
    rw [integral_congr_ae hint_ae]; simp only [Pi.zero_apply, integral_zero]
  rw [augLagrangian_def, primalF_congr_ae hgrad.symm, hint, add_zero, l2Penalty_zero_ae r hdiff,
    add_zero, primalObj_def]

/-- Characterization of `IsSaddlePoint` in terms of the two saddle inequalities. -/
@[simp, grind =]
lemma isSaddlePoint_iff_ineq {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} [Fact (MemP1 p)]
    {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤}
    {f : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ} {r : ℝ}
    {uStar : W1px0 p Ω hΩ}
    {νStar : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n))}
    {ηStar : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace ℝ (Fin n))} :
    IsSaddlePoint p Ω hΩ f r uStar νStar ηStar ↔
      (∀ η : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n)))
          (EuclideanSpace ℝ (Fin n)),
        augLagrangian p Ω hΩ f r uStar νStar η ≤ augLagrangian p Ω hΩ f r uStar νStar ηStar) ∧
      (∀ (v : W1px0 p Ω hΩ)
          (ν : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n))),
        augLagrangian p Ω hΩ f r uStar νStar ηStar ≤ augLagrangian p Ω hΩ f r v ν ηStar) :=
  Iff.rfl

end AugmentedLagrangian

/-! ### Repaired saddle-point characterization and first-order optimality -/

section SaddlePointCharacterization

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} [Fact (MemP1 p)]
  {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤}
  {f : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n))) ℝ} {r : ℝ}
  {uStar : W1px0 p Ω hΩ}
  {νStar : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n))}
  {ηStar : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (EuclideanSpace ℝ (Fin n))}

private lemma saddle_penalty_ne_top
    (hmin_primal : ∀ (v : W1px0 p Ω hΩ)
      (ν : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n))),
      augLagrangian p Ω hΩ f r uStar νStar ηStar ≤ augLagrangian p Ω hΩ f r v ν ηStar) :
    l2Penalty Ω r (fun x ↦ W1px0.gradient uStar x - νStar x) ≠ ⊤ := by
  let ν₀ : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n)) :=
    VarLpVec.mk (W1px0.gradient uStar) (W1px0.memVarLpVec_gradient uStar)
  have hle := hmin_primal uStar ν₀
  rw [augLagrangian_eq_primalObj r ηStar (VarLpVec.coeFn_mk _ _).symm, augLagrangian_def] at hle
  intro htop; rw [htop, EReal.coe_add_top] at hle
  exact (lt_of_le_of_lt hle (EReal.coe_lt_top _)).false

private lemma saddle_grad_eq_nu_ae (hp : MemP p) (hr : 0 ≤ r)
    (hsaddle : IsSaddlePoint p Ω hΩ f r uStar νStar ηStar) :
    W1px0.gradient uStar =ᵐ[volume.restrict Ω] νStar := by
  have hpen_ne := saddle_penalty_ne_top hsaddle.2
  have hpen_bot : l2Penalty Ω r (fun x ↦ W1px0.gradient uStar x - νStar x) ≠ ⊥ :=
    (EReal.bot_lt_zero.trans_le (l2Penalty_nonneg hr)).ne'
  set P := l2Penalty Ω r (fun x ↦ W1px0.gradient uStar x - νStar x)
  have hP_coe : P = (P.toReal : EReal) := (EReal.coe_toReal hpen_ne hpen_bot).symm
  have hdual : ∀ η : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace ℝ (Fin n)),
      ∫ x in Ω, ⟪η x, W1px0.gradient uStar x - νStar x⟫_ℝ ≤
        ∫ x in Ω, ⟪ηStar x, W1px0.gradient uStar x - νStar x⟫_ℝ := fun η ↦ by
    have h := hsaddle.1 η
    rw [augLagrangian_def, augLagrangian_def] at h
    change ((primalF p ↑Ω νStar + primalG Ω f uStar +
        ∫ x in Ω, ⟪η x, W1px0.gradient uStar x - νStar x⟫_ℝ : ℝ) : EReal) + P ≤
      ((primalF p ↑Ω νStar + primalG Ω f uStar +
        ∫ x in Ω, ⟪ηStar x, W1px0.gradient uStar x - νStar x⟫_ℝ : ℝ) : EReal) + P at h
    rw [hP_coe, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h; linarith
  have hFactConj : Fact (MemP1 (conjExponent p)) := ⟨hp.conjExponent.memP1⟩
  have hξ_mem : MemVarLpVec p ↑Ω (fun x ↦ W1px0.gradient uStar x - νStar x) :=
    memVarLpVec_sub_fun (W1px0.memVarLpVec_gradient uStar) νStar.memVarLpVec
  let ζ : VarLpVec (conjExponent p) ↑Ω (EuclideanSpace ℝ (Fin n)) :=
    VarLpVec.mk (fun x ↦ TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x - νStar x))
      (memVarLpVec_conjExponent_pLaplaceVec hp hξ_mem)
  have hpos := hdual (ηStar + ζ); have hneg := hdual (ηStar - ζ)
  have hI1 := integrable_inner_of_memVarLpVec hp ηStar.memVarLpVec hξ_mem
  have hI2 := integrable_inner_of_memVarLpVec hp ζ.memVarLpVec hξ_mem
  have hae_pos : (fun x ↦ ⟪(ηStar + ζ : _ → _) x, W1px0.gradient uStar x - νStar x⟫_ℝ) =ᵐ[
      volume.restrict Ω] fun x ↦ ⟪ηStar x, W1px0.gradient uStar x - νStar x⟫_ℝ +
        ⟪ζ x, W1px0.gradient uStar x - νStar x⟫_ℝ :=
    (VarLpVec.coeFn_add ηStar ζ).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, inner_add_left]
  have hae_neg : (fun x ↦ ⟪(ηStar - ζ : _ → _) x, W1px0.gradient uStar x - νStar x⟫_ℝ) =ᵐ[
      volume.restrict Ω] fun x ↦ ⟪ηStar x, W1px0.gradient uStar x - νStar x⟫_ℝ -
        ⟪ζ x, W1px0.gradient uStar x - νStar x⟫_ℝ :=
    (VarLpVec.coeFn_sub ηStar ζ).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, inner_sub_left]
  rw [integral_congr_ae hae_pos, integral_add hI1 hI2] at hpos
  rw [integral_congr_ae hae_neg, integral_sub hI1 hI2] at hneg
  have hζ_zero : ∫ x in Ω, ⟪ζ x, W1px0.gradient uStar x - νStar x⟫_ℝ = 0 := by linarith
  have hrpow_zero : ∫ x in Ω, ‖W1px0.gradient uStar x - νStar x‖ ^ p x = 0 := by
    have hae : (fun x ↦ ‖W1px0.gradient uStar x - νStar x‖ ^ p x) =ᵐ[volume.restrict Ω]
        fun x ↦ ⟪ζ x, W1px0.gradient uStar x - νStar x⟫_ℝ :=
      (VarLpVec.coeFn_mk _ _).symm.mono fun x hx ↦ by
        change ‖W1px0.gradient uStar x - νStar x‖ ^ p x =
          ⟪(ζ : _ → _) x, W1px0.gradient uStar x - νStar x⟫_ℝ
        rw [← hx, TauCeti.PDE.inner_pLaplaceVec_self (hp.one_lt x)]
    rw [integral_congr_ae hae, hζ_zero]
  refine ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦
    Real.rpow_nonneg (norm_nonneg _) _) (integrable_norm_rpow_of_memVarLpVec hp hξ_mem)).mp
      hrpow_zero).mono fun x hx ↦ ?_
  dsimp at hx; by_contra hne
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (p x)).ne' hx

private lemma saddle_eta_dir_ineq (hp : MemP p)
    (hsaddle : IsSaddlePoint p Ω hΩ f r uStar νStar ηStar)
    (hgrad : W1px0.gradient uStar =ᵐ[volume.restrict Ω] νStar)
    {μ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hμ_top : MemLp μ ⊤ (volume.restrict Ω)) :
    ∫ x in Ω, ⟪ηStar x, μ x⟫_ℝ ≤
      ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x), μ x⟫_ℝ := by
  have hμ_p : MemVarLpVec p ↑Ω μ := memVarLpVec_of_memLp_top hp.memP1.memP0 hΩ hμ_top
  have hμ_sq_int : Integrable (fun x ↦ ‖μ x‖ ^ 2) (volume.restrict Ω) := by
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      ⟨by simpa using hΩ⟩
    simpa using (hμ_top.mono_exponent (by simp) :
      MemLp μ 2 (volume.restrict Ω)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have htend1 := tendsto_varEnergy_sub_div_pos hp (W1px0.memVarLpVec_gradient uStar) hμ_p
  have htend2 : Tendsto (fun t : ℝ ↦ (r / 2) * t * ∫ x in Ω, ‖μ x‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).mul continuous_const |>.continuousAt
      (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds |>.trans (by simp)
  have htend := htend1.add htend2; rw [add_zero] at htend
  refine ge_of_tendsto htend (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
  let νt : VarLpVec p ↑Ω (EuclideanSpace ℝ (Fin n)) :=
    VarLpVec.mk (fun x ↦ W1px0.gradient uStar x + t • μ x)
      (memVarLpVec_add_fun (W1px0.memVarLpVec_gradient uStar) (memVarLpVec_smul_fun t hμ_p))
  have hmin := hsaddle.2 uStar νt
  rw [augLagrangian_eq_primalObj r ηStar hgrad, primalObj_def, augLagrangian_def] at hmin
  have hνt_ae : (νt : _ → _) =ᵐ[volume.restrict Ω]
      fun x ↦ W1px0.gradient uStar x + t • μ x := VarLpVec.coeFn_mk _ _
  have hdiff_ae : (fun x ↦ W1px0.gradient uStar x - νt x) =ᵐ[volume.restrict Ω]
      fun x ↦ (-t) • μ x :=
    hνt_ae.mono fun x hx ↦ by dsimp at hx ⊢; rw [hx, sub_add_cancel_left, neg_smul]
  have hae_pair : (fun x ↦ ⟪ηStar x, W1px0.gradient uStar x - νt x⟫_ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ (-t) * ⟪ηStar x, μ x⟫_ℝ :=
    hdiff_ae.mono fun x hx ↦ by dsimp at hx ⊢; rw [hx, inner_smul_right]
  have hpair_eq : ∫ x in Ω, ⟪ηStar x, W1px0.gradient uStar x - νt x⟫_ℝ =
      -t * ∫ x in Ω, ⟪ηStar x, μ x⟫_ℝ := by
    rw [integral_congr_ae hae_pair, integral_const_mul]
  have hfun : (fun x ↦ ‖(-t) • μ x‖ ^ 2) = fun x ↦ t ^ 2 * ‖μ x‖ ^ 2 := funext fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  have hsq_int : Integrable (fun x ↦ ‖(-t) • μ x‖ ^ 2) (volume.restrict Ω) := by
    rw [hfun]; exact hμ_sq_int.const_mul (t ^ 2)
  have hpen_eq : l2Penalty Ω r (fun x ↦ W1px0.gradient uStar x - νt x) =
      (((r / 2) * t ^ 2 * ∫ x in Ω, ‖μ x‖ ^ 2 : ℝ) : EReal) := by
    rw [l2Penalty_congr_ae r hdiff_ae, l2Penalty_eq_coe_integral r hsq_int, hfun,
      integral_const_mul, ← mul_assoc]
  rw [primalF_congr_ae hνt_ae, hpair_eq, hpen_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
  simp only [primalF_def] at hmin
  have hsub : t * ∫ x in Ω, ⟪ηStar x, μ x⟫_ℝ ≤
      (varEnergy p ↑Ω (fun x ↦ W1px0.gradient uStar x + t • μ x) -
        varEnergy p ↑Ω (W1px0.gradient uStar)) +
      (r / 2) * t ^ 2 * ∫ x in Ω, ‖μ x‖ ^ 2 := by linarith
  calc ∫ x in Ω, ⟪ηStar x, μ x⟫_ℝ
      = (t * ∫ x in Ω, ⟪ηStar x, μ x⟫_ℝ) / t := by field_simp [ht.ne']
    _ ≤ ((varEnergy p ↑Ω (fun x ↦ W1px0.gradient uStar x + t • μ x) -
          varEnergy p ↑Ω (W1px0.gradient uStar)) +
        (r / 2) * t ^ 2 * ∫ x in Ω, ‖μ x‖ ^ 2) / t := div_le_div_of_nonneg_right hsub ht.le
    _ = (varEnergy p ↑Ω (fun x ↦ W1px0.gradient uStar x + t • μ x) -
          varEnergy p ↑Ω (W1px0.gradient uStar)) / t +
        (r / 2) * t * ∫ x in Ω, ‖μ x‖ ^ 2 := by field_simp [ht.ne']

private lemma saddle_eta_eq_pLaplaceVec_ae (hp : MemP p)
    (hsaddle : IsSaddlePoint p Ω hΩ f r uStar νStar ηStar)
    (hgrad : W1px0.gradient uStar =ᵐ[volume.restrict Ω] νStar) :
    (ηStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x) := by
  have hFactConj : Fact (MemP1 (conjExponent p)) := ⟨hp.conjExponent.memP1⟩
  let g := fun x ↦ TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x)
  have hg_mem := memVarLpVec_conjExponent_pLaplaceVec hp (W1px0.memVarLpVec_gradient uStar)
  let d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ ηStar x - g x
  have hd_mem := memVarLpVec_sub_fun ηStar.memVarLpVec hg_mem
  let cap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ (max (1 : ℝ) ‖y‖)⁻¹ • y
  have hcap_cont : Continuous cap := Continuous.smul (Continuous.inv₀
    (continuous_const.max continuous_norm) fun y ↦
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖y‖)).ne') continuous_id
  let μ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ cap (d x)
  have hμ_top : MemLp μ ⊤ (volume.restrict Ω) :=
    memLp_top_of_bound (hcap_cont.comp_aestronglyMeasurable hd_mem.1) 1
      (Eventually.of_forall fun x ↦ by
        dsimp [μ, cap]
        have hpos : 0 < max (1 : ℝ) ‖d x‖ := zero_lt_one.trans_le (le_max_left _ _)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div,
          div_le_one hpos]
        exact le_max_right _ _)
  have hpos_ineq := saddle_eta_dir_ineq hp hsaddle hgrad hμ_top
  have hneg_ineq := saddle_eta_dir_ineq hp hsaddle hgrad hμ_top.neg
  have heq1 : ∫ x in Ω, ⟪ηStar x, -μ x⟫_ℝ = - ∫ x in Ω, ⟪ηStar x, μ x⟫_ℝ := by
    simp_rw [inner_neg_right, integral_neg]
  have heq2 : ∫ x in Ω, ⟪g x, -μ x⟫_ℝ = - ∫ x in Ω, ⟪g x, μ x⟫_ℝ := by
    simp_rw [inner_neg_right, integral_neg]
  change ∫ x in Ω, ⟪ηStar x, -μ x⟫_ℝ ≤ ∫ x in Ω, ⟪g x, -μ x⟫_ℝ at hneg_ineq
  rw [heq1, heq2] at hneg_ineq
  have hμ_p := memVarLpVec_of_memLp_top hp.memP1.memP0 hΩ hμ_top
  have hInt_eta := integrable_inner_of_memVarLpVec hp ηStar.memVarLpVec hμ_p
  have hInt_g := integrable_inner_of_memVarLpVec hp hg_mem hμ_p
  have hfun : (fun x ↦ ⟪d x, μ x⟫_ℝ) = fun x ↦ ⟪ηStar x, μ x⟫_ℝ - ⟪g x, μ x⟫_ℝ :=
    funext fun x ↦ inner_sub_left _ _ _
  have hInt_d : Integrable (fun x ↦ ⟪d x, μ x⟫_ℝ) (volume.restrict Ω) := by
    rw [hfun]; exact hInt_eta.sub hInt_g
  have hint_zero : ∫ x in Ω, ⟪d x, μ x⟫_ℝ = 0 := by
    rw [hfun, integral_sub hInt_eta hInt_g]; linarith
  have hnonneg : ∀ x, 0 ≤ ⟪d x, μ x⟫_ℝ := fun x ↦ by
    dsimp [μ, cap]; rw [inner_smul_right, real_inner_self_eq_norm_sq]; positivity
  refine ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnonneg) hInt_d).mp
    hint_zero).mono fun x hx ↦ ?_
  dsimp [μ, cap] at hx; rw [inner_smul_right, real_inner_self_eq_norm_sq] at hx
  rcases mul_eq_zero.mp hx with hinv | hsq
  · exact absurd hinv (inv_ne_zero (zero_lt_one.trans_le (le_max_left 1 ‖d x‖)).ne')
  · exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hsq))

/-- Forward direction of the repaired saddle-point characterization: if `(u*, ν*, η*)` is a
saddle point of `ℒ_r` for `r ≥ 0` and `p ∈ 𝒫(ℝ^n)`, then `u*` minimizes `primalObj`,
`∇u* = ν*` a.e., and `η* = J_{p(·)}(∇u*)` a.e. on `Ω`. -/
theorem isSaddlePoint_forward (hp : MemP p) (hr : 0 ≤ r)
    (hsaddle : IsSaddlePoint p Ω hΩ f r uStar νStar ηStar) :
    IsPrimalMin p Ω hΩ f uStar ∧
      W1px0.gradient uStar =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] νStar ∧
      (ηStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict
        (Ω : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x) := by
  have hgrad := saddle_grad_eq_nu_ae hp hr hsaddle
  have heta := saddle_eta_eq_pLaplaceVec_ae hp hsaddle hgrad
  refine ⟨fun v ↦ ?_, hgrad, heta⟩
  have hle := hsaddle.2 v (VarLpVec.mk (W1px0.gradient v) (W1px0.memVarLpVec_gradient v))
  rw [augLagrangian_eq_primalObj r ηStar hgrad,
    augLagrangian_eq_primalObj r ηStar (VarLpVec.coeFn_mk _ _).symm,
    EReal.coe_le_coe_iff] at hle
  exact hle

/-- Repaired backward direction of the saddle-point characterization: if `r ≥ 0`, `p ∈ 𝒫(ℝ^n)`,
`u*` minimizes `primalObj`, `∇u* = ν*` a.e., and `η* = J_{p(·)}(∇u*)` a.e., then
`(u*, ν*, η*)` is a saddle point of `ℒ_r`. -/
theorem isSaddlePoint_backward (hp : MemP p) (hr : 0 ≤ r)
    (hmin : IsPrimalMin p Ω hΩ f uStar)
    (hnu : W1px0.gradient uStar =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] νStar)
    (heta : (ηStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x)) :
    IsSaddlePoint p Ω hΩ f r uStar νStar ηStar := by
  refine ⟨fun η ↦ ?_, fun v ν ↦ ?_⟩
  · rw [augLagrangian_eq_primalObj r η hnu, augLagrangian_eq_primalObj r ηStar hnu]
  · rw [augLagrangian_eq_primalObj r ηStar hnu, augLagrangian_def]
    refine le_trans ?_ (le_add_of_nonneg_right (l2Penalty_nonneg hr))
    rw [EReal.coe_le_coe_iff]
    have hweak := (isPrimalMin_iff_weakEq hp).mp hmin (v - uStar)
    have hconv := varEnergy_convex_ineq hp (W1px0.memVarLpVec_gradient uStar) ν.memVarLpVec
    have hInt1 := integrable_inner_pLaplaceVec_of_memVarLpVec hp (W1px0.memVarLpVec_gradient uStar)
      (memVarLpVec_sub_fun (W1px0.memVarLpVec_gradient v) (W1px0.memVarLpVec_gradient uStar))
    have hInt2 := integrable_inner_pLaplaceVec_of_memVarLpVec hp (W1px0.memVarLpVec_gradient uStar)
      (memVarLpVec_sub_fun ν.memVarLpVec (W1px0.memVarLpVec_gradient uStar))
    have hsub_grad : ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
        W1px0.gradient v x - W1px0.gradient uStar x⟫_ℝ = -primalG Ω f v + primalG Ω f uStar := by
      have hae : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
          W1px0.gradient v x - W1px0.gradient uStar x⟫_ℝ) =ᵐ[volume.restrict Ω]
          fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
            W1px0.gradient (v - uStar) x⟫_ℝ :=
        (w1px0_gradient_sub_ae v uStar).symm.mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx]
      rw [integral_congr_ae hae, hweak]
      have hf1 := integrable_mul_of_memVarLpVec hp f.memVarLpVec (W1px0.memVarLpVec_value v)
      have hf2 := integrable_mul_of_memVarLpVec hp f.memVarLpVec (W1px0.memVarLpVec_value uStar)
      have hae_v : (fun x ↦ f x * W1px0.value (v - uStar) x) =ᵐ[volume.restrict Ω]
          fun x ↦ f x * W1px0.value v x - f x * W1px0.value uStar x :=
        (w1px0_value_sub_ae v uStar).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, mul_sub]
      rw [integral_congr_ae hae_v, integral_sub hf1 hf2, primalG_def, primalG_def]; ring
    have hpair_eq : ∫ x in Ω, ⟪ηStar x, W1px0.gradient v x - ν x⟫_ℝ =
        (∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
          W1px0.gradient v x - W1px0.gradient uStar x⟫_ℝ) -
        ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
          ν x - W1px0.gradient uStar x⟫_ℝ := by
      have hae : (fun x ↦ ⟪ηStar x, W1px0.gradient v x - ν x⟫_ℝ) =ᵐ[volume.restrict Ω]
          fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
            W1px0.gradient v x - W1px0.gradient uStar x⟫_ℝ -
          ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x),
            ν x - W1px0.gradient uStar x⟫_ℝ :=
        heta.mono fun x hx ↦ by dsimp at hx ⊢; rw [hx, ← inner_sub_right]; congr 1; abel
      rw [integral_congr_ae hae, integral_sub hInt1 hInt2]
    rw [primalObj_def, primalF_def, primalF_def, hpair_eq, hsub_grad]; linarith

/-- Full characterization of saddle points of `ℒ_r` for `r ≥ 0` and `p ∈ 𝒫(ℝ^n)`. -/
theorem isSaddlePoint_iff (hp : MemP p) (hr : 0 ≤ r) :
    IsSaddlePoint p Ω hΩ f r uStar νStar ηStar ↔
      IsPrimalMin p Ω hΩ f uStar ∧
        W1px0.gradient uStar =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] νStar ∧
        (ηStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x) :=
  ⟨isSaddlePoint_forward hp hr, fun ⟨h1, h2, h3⟩ ↦ isSaddlePoint_backward hp hr h1 h2 h3⟩

/-- Existential saddle-point characterization of primal minimizers: `uStar` solves the primal
minimization problem iff some `ηStar ∈ L^{p'(·)}(Ω; ℝ^n)` makes `(uStar, ∇uStar, ηStar)` a
saddle point of `ℒ_r`. -/
theorem exists_isSaddlePoint_iff (hp : MemP p) (hr : 0 ≤ r) :
    IsPrimalMin p Ω hΩ f uStar ↔
      ∃ ηStar : VarLpVec (conjExponent p) (Ω : Set (EuclideanSpace ℝ (Fin n)))
          (EuclideanSpace ℝ (Fin n)),
        IsSaddlePoint p Ω hΩ f r uStar
          (VarLpVec.mk (W1px0.gradient uStar) (W1px0.memVarLpVec_gradient uStar)) ηStar := by
  constructor
  · intro hmin
    refine ⟨VarLpVec.mk (fun x ↦ TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x))
      (memVarLpVec_conjExponent_pLaplaceVec hp (W1px0.memVarLpVec_gradient uStar)), ?_⟩
    exact isSaddlePoint_backward hp hr hmin (VarLpVec.coeFn_mk _ _).symm (VarLpVec.coeFn_mk _ _)
  · rintro ⟨ηStar, hsaddle⟩; exact (isSaddlePoint_forward hp hr hsaddle).1

/-! ### First-order optimality corollaries of `IsSaddlePoint` -/

/-- A saddle point `(u*, ν*, η*)` solves the primal minimization problem. -/
theorem IsSaddlePoint.isPrimalMin (hsaddle : IsSaddlePoint p Ω hΩ f r uStar νStar ηStar)
    (hp : MemP p) (hr : 0 ≤ r) : IsPrimalMin p Ω hΩ f uStar :=
  (isSaddlePoint_forward hp hr hsaddle).1

/-- At a saddle point `(u*, ν*, η*)`, `∇u* = ν*` almost everywhere on `Ω`. -/
theorem IsSaddlePoint.nu_ae_eq_gradient
    (hsaddle : IsSaddlePoint p Ω hΩ f r uStar νStar ηStar) (hp : MemP p) (hr : 0 ≤ r) :
    W1px0.gradient uStar =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] νStar :=
  (isSaddlePoint_forward hp hr hsaddle).2.1

/-- At a saddle point `(u*, ν*, η*)`, `η* = J_{p(·)}(∇u*)` almost everywhere on `Ω`. -/
theorem IsSaddlePoint.eta_ae_eq_pLaplaceVec
    (hsaddle : IsSaddlePoint p Ω hΩ f r uStar νStar ηStar) (hp : MemP p) (hr : 0 ≤ r) :
    (ηStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x) :=
  (isSaddlePoint_forward hp hr hsaddle).2.2

/-- At a saddle point `(u*, ν*, η*)`, `η* = J_{p(·)}(ν*)` almost everywhere on `Ω`. -/
theorem IsSaddlePoint.eta_ae_eq_pLaplaceVec_nu
    (hsaddle : IsSaddlePoint p Ω hΩ f r uStar νStar ηStar) (hp : MemP p) (hr : 0 ≤ r) :
    (ηStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ TauCeti.PDE.pLaplaceVec (p x) (νStar x) := by
  filter_upwards [hsaddle.eta_ae_eq_pLaplaceVec hp hr, hsaddle.nu_ae_eq_gradient hp hr]
    with x h1 h2; rw [h1, h2]

/-- Primal weak equation at a saddle point `(u*, ν*, η*)`:
`∫_Ω ⟪η*, ∇v⟫ dx = ∫_Ω f v dx` for every `v ∈ W_0^{1,p(·)}(Ω)`. -/
theorem IsSaddlePoint.primal_weak_eq
    (hsaddle : IsSaddlePoint p Ω hΩ f r uStar νStar ηStar) (hp : MemP p) (hr : 0 ≤ r)
    (v : W1px0 p Ω hΩ) :
    ∫ x in Ω, ⟪(ηStar : _ → _) x, W1px0.gradient v x⟫_ℝ = ∫ x in Ω, f x * W1px0.value v x := by
  have hae : (fun x ↦ ⟪(ηStar : _ → _) x, W1px0.gradient v x⟫_ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (W1px0.gradient uStar x), W1px0.gradient v x⟫_ℝ :=
    (hsaddle.eta_ae_eq_pLaplaceVec hp hr).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx]
  rw [integral_congr_ae hae, (isPrimalMin_iff_weakEq hp).mp (hsaddle.isPrimalMin hp hr) v]

/-- Variational inequality for the split flux variable at a saddle point `(u*, ν*, η*)`:
`0 ≤ ∫_Ω ⟪J_{p(x)}(ν*) - η*, ν - ν*⟫ dx` for every `ν ∈ L^{p(·)}(Ω; ℝ^n)`. -/
theorem IsSaddlePoint.dual_var_ineq
    (hsaddle : IsSaddlePoint p Ω hΩ f r uStar νStar ηStar) (hp : MemP p) (hr : 0 ≤ r)
    (ν : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n))) :
    0 ≤ ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (νStar x) - ηStar x, ν x - νStar x⟫_ℝ := by
  have hae : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (νStar x) - ηStar x,
      ν x - νStar x⟫_ℝ) =ᵐ[volume.restrict Ω] 0 :=
    (hsaddle.eta_ae_eq_pLaplaceVec_nu hp hr).mono fun _ hx ↦ by
      dsimp at hx ⊢; rw [← hx, sub_self, inner_zero_left]
  rw [integral_congr_ae hae]; simp only [Pi.zero_apply, integral_zero, le_refl]

/-- Subgradient variational inequality for `varEnergy` at a saddle point `(u*, ν*, η*)`:
`varEnergy p Ω ν* + ∫_Ω ⟪η*, ν - ν*⟫ dx ≤ varEnergy p Ω ν` for every `ν ∈ L^{p(·)}(Ω; ℝ^n)`. -/
theorem IsSaddlePoint.varEnergy_subgrad_le
    (hsaddle : IsSaddlePoint p Ω hΩ f r uStar νStar ηStar) (hp : MemP p) (hr : 0 ≤ r)
    (ν : VarLpVec p (Ω : Set (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n))) :
    varEnergy p ↑Ω νStar + ∫ x in Ω, ⟪(ηStar : _ → _) x, ν x - νStar x⟫_ℝ ≤
      varEnergy p ↑Ω ν := by
  have hae : (fun x ↦ ⟪(ηStar : _ → _) x, ν x - νStar x⟫_ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (νStar x), ν x - νStar x⟫_ℝ :=
    (hsaddle.eta_ae_eq_pLaplaceVec_nu hp hr).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx]
  rw [integral_congr_ae hae]
  exact varEnergy_convex_ineq hp νStar.memVarLpVec ν.memVarLpVec

end SaddlePointCharacterization

/-! ### Non-vacuity witness and Theorem 4.2 erratum counterexample -/

section NonVacuityAndErratum

private lemma witnessBall_lt_top : volume (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ := by
  simpa [witnessBall] using
    (measure_ball_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) < ⊤)

private abbrev e2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ i

private def witnessGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  _root_.gradient (witnessTestFunction : EuclideanSpace ℝ (Fin 2) → ℝ) x

private def witnessExpSub (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 + ‖x‖ ^ 2)⁻¹

private def witnessF (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  TauCeti.PDE.pLaplaceVec (witnessExp x) (witnessGrad x)

private lemma witnessGrad_contDiff : ContDiff ℝ 1 witnessGrad :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp
    (witnessTestFunction.contDiff.fderiv_right (by simp))

private lemma witnessExpSub_contDiff : ContDiff ℝ 1 witnessExpSub :=
  ContDiff.inv (contDiff_const.add (contDiff_norm_sq ℝ)) fun x ↦ by positivity

private lemma witnessGrad_supp_sub :
    Function.support witnessGrad ⊆
      tsupport (witnessTestFunction : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  intro x hx; by_contra hnot
  have hzero : ∀ᶠ y in 𝓝 x, (witnessTestFunction : EuclideanSpace ℝ (Fin 2) → ℝ) y = 0 :=
    Filter.Eventually.mono ((isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hnot)
      fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
  exact hx (by
    simp [witnessGrad, _root_.gradient,
      (Filter.EventuallyEq.fderiv_eq hzero).trans (fderiv_const_apply 0)])

private lemma witnessF_supp_sub :
    Function.support witnessF ⊆ tsupport (witnessTestFunction : EuclideanSpace ℝ (Fin 2) → ℝ) :=
  fun _ hx ↦ witnessGrad_supp_sub fun hg0 ↦ hx (by simp [witnessF, hg0])

private lemma witnessF_eq_exp_on_ne {y : EuclideanSpace ℝ (Fin 2)} (hy : witnessGrad y ≠ 0) :
    witnessF y = Real.exp ((witnessExpSub y / 2) * Real.log (‖witnessGrad y‖ ^ 2)) •
      witnessGrad y := by
  rw [witnessF, TauCeti.PDE.pLaplaceVec_def, show witnessExp y - 2 = witnessExpSub y by
    rw [witnessExp_def, witnessExpSub]; ring]
  congr 1; rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hy), Real.log_pow, Nat.cast_ofNat]; ring_nf

private lemma witnessF_hasFDerivAt_of_eq_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : witnessGrad x = 0) :
    HasFDerivAt witnessF (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x := by
  rw [hasFDerivAt_iff_tendsto]
  have hxF : witnessF x = 0 := by simp [witnessF, hx]
  simp only [hxF, zero_apply, sub_zero]
  let s₀ : ℝ := (1 + (‖x‖ + 1) ^ 2)⁻¹
  have hs₀ : 0 < s₀ := by dsimp [s₀]; positivity
  obtain ⟨C, _, hC⟩ :=
    ((witnessGrad_contDiff.differentiable one_ne_zero x).hasFDerivAt.isBigO_sub).exists_pos
  have hsmall : ∀ᶠ y in 𝓝 x, ‖witnessGrad y‖ ≤ 1 :=
    (witnessGrad_contDiff.continuous.continuousAt.tendsto.norm).eventually
      (Iic_mem_nhds (by rw [hx, norm_zero]; exact zero_lt_one))
  have hbound : ∀ᶠ y in 𝓝 x, ‖y - x‖⁻¹ * ‖witnessF y‖ ≤ C * ‖witnessGrad y‖ ^ s₀ := by
    filter_upwards [hC.bound, Metric.ball_mem_nhds x zero_lt_one, hsmall] with y hyC hyb hy1
    have hyC' : ‖witnessGrad y‖ ≤ C * ‖y - x‖ := by simpa [hx] using hyC
    have hdist : ‖y - x‖ ≤ 1 := (dist_eq_norm y x ▸ Metric.mem_ball.mp hyb).le
    have hnorm_y : ‖y‖ ≤ ‖x‖ + 1 := by
      calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ ‖x‖ + 1 := by linarith
    have hs_ge : s₀ ≤ witnessExpSub y := inv_anti₀ (by positivity) (by gcongr)
    have hp1 : 1 < witnessExp y := witnessExp_memP.1.one_lt y
    have hexp_eq : witnessExp y - 1 = 1 + witnessExpSub y := by
      rw [witnessExp_def, witnessExpSub]; ring
    have hrpow_le : ‖witnessGrad y‖ ^ (witnessExp y - 1) ≤
        ‖witnessGrad y‖ * ‖witnessGrad y‖ ^ s₀ := by
      rcases eq_or_lt_of_le (norm_nonneg (witnessGrad y)) with h0 | hpos
      · rw [← h0, Real.zero_rpow (sub_pos.mpr hp1).ne']; simp
      · rw [hexp_eq, Real.rpow_add hpos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hpos hy1 hs_ge) hpos.le
    calc ‖y - x‖⁻¹ * ‖witnessF y‖
        = ‖y - x‖⁻¹ * ‖witnessGrad y‖ ^ (witnessExp y - 1) := by
          rw [witnessF, TauCeti.PDE.norm_pLaplaceVec hp1]
      _ ≤ ‖y - x‖⁻¹ * ((C * ‖y - x‖) * ‖witnessGrad y‖ ^ s₀) := by
          gcongr; exact hrpow_le.trans (mul_le_mul_of_nonneg_right hyC' (by positivity))
      _ ≤ C * ‖witnessGrad y‖ ^ s₀ := by
          by_cases hyx : y = x
          · subst hyx; simp [hx, Real.zero_rpow hs₀.ne']
          · have hpos_yx : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
            rw [show ‖y - x‖⁻¹ * ((C * ‖y - x‖) * ‖witnessGrad y‖ ^ s₀) =
              C * ‖witnessGrad y‖ ^ s₀ by field_simp [hpos_yx.ne']]
  have htend_rhs : Tendsto (fun y ↦ C * ‖witnessGrad y‖ ^ s₀) (𝓝 x) (𝓝 0) :=
    ((continuous_const.mul (witnessGrad_contDiff.continuous.norm.rpow_const fun _ ↦
      Or.inr hs₀.le)).continuousAt (x := x)).tendsto.trans (by
      simp [hx, Real.zero_rpow hs₀.ne'])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Eventually.of_forall fun _ ↦ by positivity) hbound

private lemma witnessF_hasFDerivAt_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : witnessGrad x ≠ 0) :
    HasFDerivAt witnessF
      (‖witnessGrad x‖ ^ witnessExpSub x • fderiv ℝ witnessGrad x +
        (‖witnessGrad x‖ ^ witnessExpSub x •
          (Real.log ‖witnessGrad x‖ • fderiv ℝ witnessExpSub x +
            (witnessExpSub x / ‖witnessGrad x‖ ^ 2) •
              ((innerSL ℝ (witnessGrad x)).comp (fderiv ℝ witnessGrad x)))).smulRight
          (witnessGrad x))
      x := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | witnessGrad y ≠ 0} :=
    isOpen_ne.preimage witnessGrad_contDiff.continuous
  have hev : (fun y ↦ Real.exp ((witnessExpSub y / 2) * Real.log (‖witnessGrad y‖ ^ 2)) •
      witnessGrad y) =ᶠ[𝓝 x] witnessF :=
    Filter.Eventually.mono (hopen.mem_nhds hx) fun y hy ↦ (witnessF_eq_exp_on_ne hy).symm
  have hg := (witnessGrad_contDiff.differentiable one_ne_zero x).hasFDerivAt
  have hs := (witnessExpSub_contDiff.differentiable one_ne_zero x).hasFDerivAt
  have hs2 : HasFDerivAt (fun y ↦ witnessExpSub y / 2) ((2⁻¹ : ℝ) • fderiv ℝ witnessExpSub x) x :=
    (hs.const_mul (2⁻¹ : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (div_eq_inv_mul _ _).symm)
  have hlog := hg.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hφ : HasFDerivAt (fun y ↦ (witnessExpSub y / 2) * Real.log (‖witnessGrad y‖ ^ 2))
      (Real.log ‖witnessGrad x‖ • fderiv ℝ witnessExpSub x +
        (witnessExpSub x / ‖witnessGrad x‖ ^ 2) •
          ((innerSL ℝ (witnessGrad x)).comp (fderiv ℝ witnessGrad x))) x := by
    refine (hs2.mul hlog).congr_fderiv ?_
    ext h; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, Real.log_pow, Nat.cast_ofNat]; ring
  have hexp_val : Real.exp (witnessExpSub x / 2 * Real.log (‖witnessGrad x‖ ^ 2)) =
      ‖witnessGrad x‖ ^ witnessExpSub x := by
    rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hx), Real.log_pow, Nat.cast_ofNat]; congr 1; ring
  have hexp := hφ.exp
  rw [hexp_val] at hexp
  have hsmul := hexp.smul hg
  rw [hexp_val] at hsmul
  exact hsmul.congr_of_eventuallyEq hev.symm

private lemma witnessF_differentiable : Differentiable ℝ witnessF := fun x ↦ by
  by_cases hx : witnessGrad x = 0
  · exact (witnessF_hasFDerivAt_of_eq_zero hx).differentiableAt
  · exact (witnessF_hasFDerivAt_of_ne_zero hx).differentiableAt

private lemma witnessF_norm_fderiv_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ witnessF x‖ ≤ C := by
  have hc : IsCompact (tsupport (witnessTestFunction : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
    witnessTestFunction.hasCompactSupport
  obtain ⟨M₁, hM₁⟩ := hc.exists_bound_of_continuousOn witnessGrad_contDiff.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hc.exists_bound_of_continuousOn
    (witnessGrad_contDiff.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨M₃, hM₃⟩ := hc.exists_bound_of_continuousOn
    (witnessExpSub_contDiff.continuous_fderiv one_ne_zero).continuousOn
  set A₁ := max (1 : ℝ) M₁; set A₂ := max (0 : ℝ) M₂; set A₃ := max (0 : ℝ) M₃
  set C := 2 * A₁ * A₂ + max (1 : ℝ) (A₁ ^ 3) * A₃
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  by_cases hx : witnessGrad x = 0
  · rw [(witnessF_hasFDerivAt_of_eq_zero hx).fderiv, norm_zero]; positivity
  · have hx_supp : x ∈ tsupport (witnessTestFunction : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      witnessGrad_supp_sub hx
    have h1 : ‖witnessGrad x‖ ≤ A₁ := (hM₁ x hx_supp).trans (le_max_right _ _)
    have h2 : ‖fderiv ℝ witnessGrad x‖ ≤ A₂ := (hM₂ x hx_supp).trans (le_max_right _ _)
    have h3 : ‖fderiv ℝ witnessExpSub x‖ ≤ A₃ := (hM₃ x hx_supp).trans (le_max_right _ _)
    have hs_pos : 0 < witnessExpSub x := by dsimp [witnessExpSub]; positivity
    have hs_le : witnessExpSub x ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
    have hA₁ : 1 ≤ A₁ := le_max_left _ _
    have hnorm_pos : 0 < ‖witnessGrad x‖ := norm_pos_iff.mpr hx
    have hpow_le : ‖witnessGrad x‖ ^ witnessExpSub x ≤ A₁ :=
      (Real.rpow_le_rpow (norm_nonneg _) h1 hs_pos.le).trans
        ((Real.rpow_le_rpow_of_exponent_le hA₁ hs_le).trans_eq (Real.rpow_one A₁))
    have hlog_bound : ‖witnessGrad x‖ ^ (witnessExpSub x + 1) * |Real.log ‖witnessGrad x‖| ≤
        max (1 : ℝ) (A₁ ^ 3) := by
      rcases le_or_gt ‖witnessGrad x‖ 1 with hle1 | hgt1
      · have hlog_le : Real.log (‖witnessGrad x‖⁻¹) ≤ ‖witnessGrad x‖⁻¹ :=
          (Real.log_le_sub_one_of_pos (inv_pos.mpr hnorm_pos)).trans (by linarith)
        have hpow_le1 : ‖witnessGrad x‖ ^ (witnessExpSub x + 1) ≤ ‖witnessGrad x‖ :=
          (Real.rpow_le_rpow_of_exponent_ge hnorm_pos hle1 (by linarith)).trans_eq (Real.rpow_one _)
        rw [abs_of_nonpos (Real.log_nonpos hnorm_pos.le hle1), ← Real.log_inv]
        calc ‖witnessGrad x‖ ^ (witnessExpSub x + 1) * Real.log (‖witnessGrad x‖⁻¹)
            ≤ ‖witnessGrad x‖ * ‖witnessGrad x‖⁻¹ := mul_le_mul hpow_le1 hlog_le
              (Real.log_nonneg ((one_le_inv₀ hnorm_pos).mpr hle1)) hnorm_pos.le
          _ = 1 := mul_inv_cancel₀ hnorm_pos.ne'
          _ ≤ max (1 : ℝ) (A₁ ^ 3) := le_max_left _ _
      · have hlog_le : Real.log ‖witnessGrad x‖ ≤ A₁ :=
          (Real.log_le_sub_one_of_pos hnorm_pos).trans (by linarith)
        have hpow_le2 : ‖witnessGrad x‖ ^ (witnessExpSub x + 1) ≤ A₁ ^ 2 :=
          (Real.rpow_le_rpow hnorm_pos.le h1 (by positivity)).trans
            ((Real.rpow_le_rpow_of_exponent_le hA₁ (by linarith)).trans_eq (Real.rpow_two A₁))
        rw [abs_of_nonneg (Real.log_nonneg hgt1.le)]
        calc ‖witnessGrad x‖ ^ (witnessExpSub x + 1) * Real.log ‖witnessGrad x‖
            ≤ A₁ ^ 2 * A₁ := mul_le_mul hpow_le2 hlog_le (Real.log_nonneg hgt1.le) (by positivity)
          _ = A₁ ^ 3 := by ring
          _ ≤ max (1 : ℝ) (A₁ ^ 3) := le_max_right _ _
    rw [(witnessF_hasFDerivAt_of_ne_zero hx).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    set v := witnessGrad x; set Dv := fderiv ℝ witnessGrad x
    set Ds := fderiv ℝ witnessExpSub x; set s := witnessExpSub x
    have hDv : ‖Dv h‖ ≤ A₂ * ‖h‖ :=
      (Dv.le_opNorm h).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hDs0 : |Ds h| ≤ ‖Ds‖ * ‖h‖ := by simpa [Real.norm_eq_abs] using Ds.le_opNorm h
    have hDs : |Ds h| ≤ A₃ * ‖h‖ := hDs0.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    have ht1 : ‖‖v‖ ^ s • Dv h‖ ≤ A₁ * A₂ * ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact (mul_le_mul hpow_le hDv (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : ‖(‖v‖ ^ s * (Real.log ‖v‖ * Ds h)) • v‖ ≤ max (1 : ℝ) (A₁ ^ 3) * A₃ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        show ‖v‖ ^ s * (|Real.log ‖v‖| * |Ds h|) * ‖v‖ =
          (‖v‖ ^ (s + 1) * |Real.log ‖v‖|) * |Ds h| by
            rw [Real.rpow_add hnorm_pos, Real.rpow_one]; ring]
      exact (mul_le_mul hlog_bound hDs (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht3 : ‖(‖v‖ ^ s * (s / ‖v‖ ^ 2 * ⟪v, Dv h⟫_ℝ)) • v‖ ≤ A₁ * A₂ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_div,
        abs_of_nonneg hs_pos.le, abs_of_nonneg (sq_nonneg ‖v‖)]
      have hcs : |⟪v, Dv h⟫_ℝ| / ‖v‖ ^ 2 * ‖v‖ ≤ ‖Dv h‖ := by
        calc |⟪v, Dv h⟫_ℝ| / ‖v‖ ^ 2 * ‖v‖ = |⟪v, Dv h⟫_ℝ| / ‖v‖ := by field_simp [hnorm_pos.ne']
          _ ≤ (‖v‖ * ‖Dv h‖) / ‖v‖ :=
              div_le_div_of_nonneg_right (abs_real_inner_le_norm v (Dv h)) (norm_nonneg _)
          _ = ‖Dv h‖ := by field_simp [hnorm_pos.ne']
      calc ‖v‖ ^ s * (s / ‖v‖ ^ 2 * |⟪v, Dv h⟫_ℝ|) * ‖v‖
          = (‖v‖ ^ s * s) * (|⟪v, Dv h⟫_ℝ| / ‖v‖ ^ 2 * ‖v‖) := by ring
        _ ≤ (A₁ * 1) * ‖Dv h‖ := mul_le_mul (mul_le_mul hpow_le hs_le hs_pos.le (by positivity))
            hcs (by positivity) (by positivity)
        _ ≤ A₁ * A₂ * ‖h‖ := by rw [mul_one]; nlinarith
    rw [show ‖v‖ ^ s • Dv h +
        (‖v‖ ^ s * (Real.log ‖v‖ * Ds h + s / ‖v‖ ^ 2 * ⟪v, Dv h⟫_ℝ)) • v =
        (‖v‖ ^ s • Dv h + (‖v‖ ^ s * (Real.log ‖v‖ * Ds h)) • v) +
        (‖v‖ ^ s * (s / ‖v‖ ^ 2 * ⟪v, Dv h⟫_ℝ)) • v by simp only [mul_add, add_smul]; abel]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (by linarith [ht1, ht2, ht3])

private lemma witnessFComp_eq (i : Fin 2) :
    (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) = innerSL ℝ (e2 i) ∘ witnessF :=
  funext fun y ↦ by simp [real_inner_comm]

private lemma witnessComp_lipschitz (i : Fin 2) :
    ∃ L : NNReal, LipschitzWith L (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) := by
  obtain ⟨C, hC_nonneg, hC⟩ := witnessF_norm_fderiv_bounded
  have hcomp_diff : Differentiable ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) := by
    rw [witnessFComp_eq i]; exact (innerSL ℝ (e2 i)).differentiable.comp witnessF_differentiable
  refine ⟨⟨C, hC_nonneg⟩, lipschitzWith_of_nnNorm_fderiv_le hcomp_diff fun x ↦ ?_⟩
  have hfd : fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x =
      (innerSL ℝ (e2 i)).comp (fderiv ℝ witnessF x) := by
    rw [witnessFComp_eq i]
    exact ((innerSL ℝ (e2 i)).hasFDerivAt.comp x (witnessF_differentiable x).hasFDerivAt).fderiv
  change ‖fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x‖ ≤ C; rw [hfd]
  have he : ‖e2 i‖ = 1 := Orthonormal.norm_eq_one
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal i
  have hin : ‖innerSL ℝ (e2 i)‖ ≤ 1 := (innerSL ℝ (e2 i)).opNorm_le_bound zero_le_one fun v ↦
    (abs_real_inner_le_norm (e2 i) v).trans_eq (by rw [he, one_mul])
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul hin (hC x) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)

private lemma witnessComp_hasCompactSupport (i : Fin 2) :
    HasCompactSupport (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) :=
  HasCompactSupport.of_support_subset_isCompact witnessTestFunction.hasCompactSupport
    fun _ hx ↦ witnessF_supp_sub fun h0 ↦ hx (by simp [h0])

private lemma witnessComp_supp_sub (i : Fin 2) :
    Function.support (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) ⊆
      tsupport (witnessTestFunction : EuclideanSpace ℝ (Fin 2) → ℝ) :=
  fun _ hx ↦ witnessF_supp_sub fun h0 ↦ hx (by simp [h0])

private def witnessDivF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  - ∑ i : Fin 2, fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i)

private lemma witnessDivF_memLp_top :
    MemLp witnessDivF ⊤ (volume.restrict (witnessBall : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | witnessGrad x ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage witnessGrad_contDiff.continuous
  have hF_contDiffOn : ContDiffOn ℝ 1 witnessF U := fun x hx ↦ by
    have hev : (fun y ↦ Real.exp ((witnessExpSub y / 2) * Real.log (‖witnessGrad y‖ ^ 2)) •
        witnessGrad y) =ᶠ[𝓝 x] witnessF :=
      Filter.Eventually.mono (hU_open.mem_nhds hx) fun y hy ↦ (witnessF_eq_exp_on_ne hy).symm
    exact (((((witnessExpSub_contDiff.contDiffAt.div_const 2).mul
      ((witnessGrad_contDiff.contDiffAt.norm_sq ℝ).log
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))).exp.smul
          witnessGrad_contDiff.contDiffAt).congr_of_eventuallyEq hev.symm).contDiffWithinAt)
  have hF_deriv_cont : ContinuousOn (fderiv ℝ witnessF) U :=
    (hF_contDiffOn.continuousOn_fderivWithin hU_open.uniqueDiffOn le_rfl).congr fun x hx ↦
      ((witnessF_differentiable x).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (hU_open.uniqueDiffWithinAt hx)).symm
  have hcomp_deriv : ∀ (i : Fin 2) x, fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x =
      (innerSL ℝ (e2 i)).comp (fderiv ℝ witnessF x) := fun i x ↦ by
    rw [witnessFComp_eq i]
    exact ((innerSL ℝ (e2 i)).hasFDerivAt.comp x (witnessF_differentiable x).hasFDerivAt).fderiv
  have hdiv_cont : ContinuousOn witnessDivF U := by
    have hfun : witnessDivF = fun x ↦ -(⟪fderiv ℝ witnessF x (e2 0), e2 0⟫_ℝ +
        ⟪fderiv ℝ witnessF x (e2 1), e2 1⟫_ℝ) := funext fun x ↦ by
      dsimp [witnessDivF]; rw [Fin.sum_univ_two, hcomp_deriv 0 x, hcomp_deriv 1 x]
      simp [real_inner_comm]
    rw [hfun]
    have hc0 : ContinuousOn (fun x ↦ ⟪fderiv ℝ witnessF x (e2 0), e2 0⟫_ℝ) U :=
      (hF_deriv_cont.clm_apply continuousOn_const).inner continuousOn_const
    have hc1 : ContinuousOn (fun x ↦ ⟪fderiv ℝ witnessF x (e2 1), e2 1⟫_ℝ) U :=
      (hF_deriv_cont.clm_apply continuousOn_const).inner continuousOn_const
    exact (hc0.add hc1).neg
  have hdiv_ind : witnessDivF = U.indicator witnessDivF := by
    ext x; by_cases hx : x ∈ U
    · simp [Set.indicator_of_mem hx]
    · have hxg : witnessGrad x = 0 := by simpa [U] using hx
      have hfd0 : fderiv ℝ witnessF x = 0 := (witnessF_hasFDerivAt_of_eq_zero hxg).fderiv
      dsimp [witnessDivF]; rw [Set.indicator_of_notMem hx, Fin.sum_univ_two, hcomp_deriv 0 x,
        hcomp_deriv 1 x, hfd0]; simp
  have hmeas : AEStronglyMeasurable witnessDivF (volume.restrict witnessBall) := by
    rw [hdiv_ind]
    exact ((aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
      (hdiv_cont.aestronglyMeasurable hU_open.measurableSet)).restrict
  obtain ⟨C, _, hC⟩ := witnessF_norm_fderiv_bounded
  refine memLp_top_of_bound hmeas (2 * C) (Eventually.of_forall fun x ↦ ?_)
  dsimp [witnessDivF]; rw [abs_neg]
  calc |∑ i : Fin 2, fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i)|
      ≤ ∑ i : Fin 2, |fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 2, C := Finset.sum_le_sum fun i _ ↦ by
        rw [hcomp_deriv i x]
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        have he : ‖e2 i‖ = 1 := Orthonormal.norm_eq_one
          (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal i
        have hstep1 : |⟪e2 i, fderiv ℝ witnessF x (e2 i)⟫_ℝ| ≤ ‖fderiv ℝ witnessF x (e2 i)‖ := by
          simpa [he] using abs_real_inner_le_norm (e2 i) (fderiv ℝ witnessF x (e2 i))
        have hstep2 : ‖fderiv ℝ witnessF x (e2 i)‖ ≤ C := by
          simpa [he] using
            ((fderiv ℝ witnessF x).le_opNorm (e2 i)).trans (by rw [he, mul_one]; exact hC x)
        exact hstep1.trans hstep2
    _ = 2 * C := by simp [mul_comm]

private lemma witness_ibp_pair {hΩ : volume (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) < ⊤}
    (hF1 : Fact (MemP1 witnessExp)) (v : W1px0 witnessExp witnessBall hΩ) :
    ∫ x in witnessBall, ⟪witnessF x, W1px0.gradient v x⟫_ℝ ∂volume =
      ∫ x in witnessBall, witnessDivF x * W1px0.value v x ∂volume := by
  let _ := hF1
  have hsum_F : (fun x ↦ ⟪witnessF x, W1px0.gradient v x⟫_ℝ) =
      fun x ↦ ∑ i : Fin 2, ⟪witnessF x, e2 i⟫_ℝ * ⟪W1px0.gradient v x, e2 i⟫_ℝ := by
    ext x; rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_inner_mul_inner (witnessF x)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [e2, real_inner_comm]
  have hsum_f : (fun x ↦ witnessDivF x * W1px0.value v x) =
      fun x ↦ ∑ i : Fin 2, -(fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i)) *
        W1px0.value v x := by
    ext x; dsimp [witnessDivF]; rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcomp_cont : ∀ i : Fin 2, Continuous (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) := fun i ↦ by
    rw [witnessFComp_eq i]
    exact (innerSL ℝ (e2 i)).continuous.comp witnessF_differentiable.continuous
  have hint1 : ∀ i : Fin 2, Integrable
      (fun x ↦ ⟪witnessF x, e2 i⟫_ℝ * ⟪W1px0.gradient v x, e2 i⟫_ℝ)
      (volume.restrict witnessBall) := fun i ↦
    TauCeti.W1p.integrable_mul_inner_gradient v.1.1 (hcomp_cont i)
      (witnessComp_hasCompactSupport i) (e2 i)
  have hint2 : ∀ i : Fin 2, Integrable
      (fun x ↦ -(fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i)) * W1px0.value v x)
      (volume.restrict witnessBall) := fun i ↦ by
    obtain ⟨L, hlip⟩ := witnessComp_lipschitz i
    have hcomp_diff : Differentiable ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) := by
      rw [witnessFComp_eq i]; exact (innerSL ℝ (e2 i)).differentiable.comp witnessF_differentiable
    have hld : (fun x ↦ -(fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i)) * W1px0.value v x) =
        fun x ↦ -(lineDeriv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i) * W1px0.value v x) := by
      ext x; rw [(hcomp_diff x).lineDeriv_eq_fderiv, neg_mul]
    rw [hld]
    exact (TauCeti.W1p.integrable_lineDeriv_mul_value v.1.1 hlip
      (witnessComp_hasCompactSupport i) (e2 i)).neg
  rw [hsum_F, hsum_f, integral_finsetSum _ fun i _ ↦ hint1 i,
    integral_finsetSum _ fun i _ ↦ hint2 i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨L, hlip⟩ := witnessComp_lipschitz i
  have hts : tsupport (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) ⊆ witnessBall :=
    (closure_minimal (witnessComp_supp_sub i) (isClosed_tsupport _)).trans
      witnessTestFunction.tsupport_subset
  have hibp := TauCeti.W1p.setIntegral_lineDeriv_mul_value_eq_neg (ENNReal.one_ne_top)
    v.1.1 hlip (witnessComp_hasCompactSupport i) hts (e2 i)
  have hcomp_diff : Differentiable ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) := by
    rw [witnessFComp_eq i]; exact (innerSL ℝ (e2 i)).differentiable.comp witnessF_differentiable
  have hld : ∀ x, lineDeriv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i) =
      fderiv ℝ (fun y ↦ ⟪witnessF y, e2 i⟫_ℝ) x (e2 i) := fun x ↦
    (hcomp_diff x).lineDeriv_eq_fderiv
  simp_rw [hld] at hibp
  have hibp2 := congrArg Neg.neg hibp; rw [neg_neg] at hibp2
  simp_rw [W1px0.gradient_def, W1px0.value_def]
  rw [← hibp2, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [Pi.neg_apply]; ring)

private lemma witnessTestFunction_grad_ne_zero :
    ¬ ∀ᵐ x ∂volume.restrict (witnessBall : Set (EuclideanSpace ℝ (Fin 2))), witnessGrad x = 0 := by
  intro hae
  have hconst_grad : ∀ x ∈ (witnessBall : Set (EuclideanSpace ℝ (Fin 2))), witnessGrad x = 0 := by
    intro x hx; by_contra hne
    have hopen : IsOpen {y ∈ (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) | witnessGrad y ≠ 0} :=
      witnessBall.isOpen.inter (isOpen_ne.preimage witnessGrad_contDiff.continuous)
    have hpos_m : volume.restrict (witnessBall : Set (EuclideanSpace ℝ (Fin 2)))
        {y ∈ (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) | witnessGrad y ≠ 0} ≠ 0 := by
      rw [Measure.restrict_apply hopen.measurableSet, Set.inter_eq_left.mpr (Set.sep_subset _ _)]
      exact (hopen.measure_pos volume ⟨x, hx, hne⟩).ne'
    exact hpos_m (measure_mono_null (fun _ ⟨_, hy⟩ ↦ hy) (ae_iff.mp hae))
  have hfd0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (witnessTestFunction : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := fun x ↦ by
    by_cases hx : x ∈ (witnessBall : Set (EuclideanSpace ℝ (Fin 2)))
    · have hg0 := hconst_grad x hx; rw [witnessGrad, _root_.gradient] at hg0
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.injective
        (by simpa using hg0)
    · have hzero_nhds : ∀ᶠ y in 𝓝 x, (witnessTestFunction : EuclideanSpace ℝ (Fin 2) → ℝ) y = 0 :=
        Filter.Eventually.mono ((isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds
          fun ht ↦ hx (witnessTestFunction.tsupport_subset ht))
          fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
      exact (Filter.EventuallyEq.fderiv_eq hzero_nhds).trans (fderiv_const_apply 0)
  have hcontra := is_const_of_fderiv_eq_zero (witnessTestFunction.contDiff.differentiable (by simp))
    hfd0 0 (!₂[1, 0])
  have hval0 : (witnessTestFunction : EuclideanSpace ℝ (Fin 2) → ℝ) 0 = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by norm_num))
  have hval1 : (witnessTestFunction : EuclideanSpace ℝ (Fin 2) → ℝ) (!₂[1, 0]) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun ht ↦ ?_
    have hmem : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 1 :=
      witnessTestFunction.tsupport_subset ht
    have hnorm1 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    rw [mem_ball_zero_iff, hnorm1] at hmem; exact (lt_irrefl (1 : ℝ) hmem).elim
  rw [hval0, hval1] at hcontra; exact one_ne_zero hcontra

private lemma ae_const_ne_zero_contra {c₀ : EuclideanSpace ℝ (Fin 2)} (hc₀ : c₀ ≠ 0)
    (hae : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀) =ᵐ[volume.restrict witnessBall] 0) : False := by
  have hae' : (volume.restrict (witnessBall : Set (EuclideanSpace ℝ (Fin 2))))
      {x | c₀ ≠ 0} = 0 := ae_iff.mp hae
  have huniv : {x : EuclideanSpace ℝ (Fin 2) | c₀ ≠ 0} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ ↦ hc₀
  rw [huniv, Measure.restrict_apply_univ] at hae'
  exact (witnessBall.isOpen.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne' hae'

/-- Concrete nonzero intended-domain witness on the unit disk in `ℝ²` with non-constant exponent
`witnessExp` whose dual multiplier `ηStar` lies in `L²(witnessBall; ℝ²)`. -/
theorem witness_exists_nonzero_saddle_memLp_two :
    ∃ (hΩ : volume (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) < ⊤)
      (_ : Fact (MemP1 witnessExp)) (_ : Fact (MemP1 (conjExponent witnessExp)))
      (f : VarLpVec (conjExponent witnessExp) (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) ℝ)
      (uStar : W1px0 witnessExp witnessBall hΩ)
      (νStar : VarLpVec witnessExp
        (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 2)))
      (ηStar : VarLpVec (conjExponent witnessExp)
        (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 2))),
      f ≠ 0 ∧ uStar ≠ 0 ∧ νStar ≠ 0 ∧ ηStar ≠ 0 ∧
      IsPrimalMin witnessExp witnessBall hΩ f uStar ∧
      (∀ r : ℝ, 0 ≤ r → IsSaddlePoint witnessExp witnessBall hΩ f r uStar νStar ηStar) ∧
      ¬ IsPrimalMin witnessExp witnessBall hΩ f 0 ∧
      MemLp (ηStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict witnessBall) := by
  have hp := witnessExp_memP.1; have hΩ := witnessBall_lt_top
  have hF1 : Fact (MemP1 witnessExp) := ⟨hp.memP1⟩
  have hF2 : Fact (MemP1 (conjExponent witnessExp)) := ⟨hp.conjExponent.memP1⟩
  let uStar := W1px0.ofTestFunctionₗ witnessExp witnessBall hΩ witnessTestFunction
  let f := VarLpVec.ofMemLpTop hp.conjExponent.memP1.memP0 hΩ witnessDivF witnessDivF_memLp_top
  let νStar := VarLpVec.mk (W1px0.gradient uStar) (W1px0.memVarLpVec_gradient uStar)
  let ηStar := VarLpVec.mk (fun x ↦ TauCeti.PDE.pLaplaceVec (witnessExp x) (W1px0.gradient uStar x))
    (memVarLpVec_conjExponent_pLaplaceVec hp (W1px0.memVarLpVec_gradient uStar))
  have hgrad_ae : W1px0.gradient uStar =ᵐ[volume.restrict witnessBall] witnessGrad :=
    W1px0.gradient_ofTestFunctionₗ_ae (p := witnessExp) (hΩ := hΩ) witnessTestFunction
  have hweak : ∀ v : W1px0 witnessExp witnessBall hΩ,
      ∫ x in witnessBall, ⟪TauCeti.PDE.pLaplaceVec (witnessExp x) (W1px0.gradient uStar x),
        W1px0.gradient v x⟫_ℝ = ∫ x in witnessBall, f x * W1px0.value v x := fun v ↦ by
    have hae_lhs : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (witnessExp x) (W1px0.gradient uStar x),
        W1px0.gradient v x⟫_ℝ) =ᵐ[volume.restrict witnessBall]
        fun x ↦ ⟪witnessF x, W1px0.gradient v x⟫_ℝ :=
      hgrad_ae.mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, witnessF]
    have hae_rhs : (fun x ↦ f x * W1px0.value v x) =ᵐ[volume.restrict witnessBall]
        fun x ↦ witnessDivF x * W1px0.value v x :=
      (VarLpVec.coeFn_ofMemLpTop hp.conjExponent.memP1.memP0 hΩ witnessDivF
        witnessDivF_memLp_top).mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx]
    rw [integral_congr_ae hae_lhs, integral_congr_ae hae_rhs, witness_ibp_pair hF1 v]
  have hmin : IsPrimalMin witnessExp witnessBall hΩ f uStar :=
    (isPrimalMin_iff_weakEq hp).mpr hweak
  have hsaddle : ∀ r : ℝ, 0 ≤ r →
      IsSaddlePoint witnessExp witnessBall hΩ f r uStar νStar ηStar :=
    fun r hr ↦ isSaddlePoint_backward hp hr hmin (VarLpVec.coeFn_mk _ _).symm
      (VarLpVec.coeFn_mk _ _)
  have hint_pos : 0 < ∫ x in witnessBall, f x * W1px0.value uStar x := by
    rw [← hweak uStar]
    have hae_norm : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (witnessExp x) (W1px0.gradient uStar x),
        W1px0.gradient uStar x⟫_ℝ) =ᵐ[volume.restrict witnessBall]
        fun x ↦ ‖witnessGrad x‖ ^ witnessExp x :=
      hgrad_ae.mono fun x hx ↦ by
        dsimp at hx ⊢; rw [hx, TauCeti.PDE.inner_pLaplaceVec_self (hp.one_lt x)]
    have hInt := integrable_norm_rpow_of_memVarLpVec hp
      ((W1px0.memVarLpVec_gradient uStar).congr_ae hgrad_ae)
    rw [integral_congr_ae hae_norm]
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
    intro hzero
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) hInt).mp hzero.symm
    refine witnessTestFunction_grad_ne_zero (hae0.mono fun x hx ↦ ?_)
    dsimp at hx; by_contra hne
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) (witnessExp x)).ne' hx
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    have hae0 : (fun x ↦ f x * W1px0.value uStar x) =ᵐ[volume.restrict witnessBall] 0 :=
      (hf0 ▸ VarLpVec.coeFn_zero (q := conjExponent witnessExp)
        (Ω := (witnessBall : Set (EuclideanSpace ℝ (Fin 2)))) (F := ℝ)).mono
        fun _ hx ↦ by dsimp at hx ⊢; rw [hx, zero_mul]
    rw [integral_congr_ae hae0] at hint_pos
    simp only [Pi.zero_apply, integral_zero, lt_self_iff_false] at hint_pos
  have hu_ne : uStar ≠ 0 := by
    obtain ⟨_, _, hu_pos, _⟩ := witness_w1px0_nonvacuous; exact norm_pos_iff.mp hu_pos
  have hν_ne : νStar ≠ 0 := fun hν0 ↦ witnessTestFunction_grad_ne_zero (by
    filter_upwards [hgrad_ae, VarLpVec.coeFn_mk (W1px0.gradient uStar)
      (W1px0.memVarLpVec_gradient uStar), hν0 ▸ VarLpVec.coeFn_zero (q := witnessExp)
      (Ω := (witnessBall : Set (EuclideanSpace ℝ (Fin 2))))
      (F := EuclideanSpace ℝ (Fin 2))] with x h1 h2 h3; rw [← h1, ← h2, h3]; rfl)
  have hη_ne : ηStar ≠ 0 := fun hη0 ↦ by
    have hae0 : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (witnessExp x) (W1px0.gradient uStar x),
        W1px0.gradient uStar x⟫_ℝ) =ᵐ[volume.restrict witnessBall] 0 := by
      filter_upwards [VarLpVec.coeFn_mk (fun x ↦ TauCeti.PDE.pLaplaceVec (witnessExp x)
        (W1px0.gradient uStar x)) (memVarLpVec_conjExponent_pLaplaceVec hp
        (W1px0.memVarLpVec_gradient uStar)), hη0 ▸ VarLpVec.coeFn_zero
        (q := conjExponent witnessExp) (Ω := (witnessBall : Set (EuclideanSpace ℝ (Fin 2))))
        (F := EuclideanSpace ℝ (Fin 2))] with x h1 h2
      have hx0 : TauCeti.PDE.pLaplaceVec (witnessExp x) (W1px0.gradient uStar x) = 0 := by
        rw [← h1, h2]; rfl
      dsimp; rw [hx0, inner_zero_left]
    rw [← hweak uStar, integral_congr_ae hae0] at hint_pos
    simp only [Pi.zero_apply, integral_zero, lt_self_iff_false] at hint_pos
  have hnot0 : ¬ IsPrimalMin witnessExp witnessBall hΩ f 0 := fun h0 ↦ by
    have hw := (isPrimalMin_iff_weakEq hp).mp h0 uStar
    have hae0 : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (witnessExp x)
        (W1px0.gradient (0 : W1px0 witnessExp witnessBall hΩ) x),
        W1px0.gradient uStar x⟫_ℝ) =ᵐ[volume.restrict witnessBall] 0 :=
      (w1px0_gradient_zero_ae (p := witnessExp) (Ω := witnessBall) (hΩ := hΩ)).mono
        fun _ hx ↦ by dsimp at hx ⊢; rw [hx, TauCeti.PDE.pLaplaceVec_zero, inner_zero_left]
    rw [integral_congr_ae hae0] at hw; simp only [Pi.zero_apply, integral_zero] at hw; linarith
  have hη_mem2 : MemLp (ηStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict witnessBall) :=
    ((witnessF_differentiable.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact witnessTestFunction.hasCompactSupport
        witnessF_supp_sub) : MemLp witnessF 2 volume).restrict _).ae_eq (by
      filter_upwards [VarLpVec.coeFn_mk (fun x ↦ TauCeti.PDE.pLaplaceVec (witnessExp x)
        (W1px0.gradient uStar x)) (memVarLpVec_conjExponent_pLaplaceVec hp
        (W1px0.memVarLpVec_gradient uStar)), hgrad_ae] with x h1 h2
      change ηStar x = _ at h1; rw [h1, h2, witnessF])
  exact ⟨hΩ, hF1, hF2, f, uStar, νStar, ηStar, hf_ne, hu_ne, hν_ne, hη_ne,
    hmin, hsaddle, hnot0, hη_mem2⟩

/-- Concrete nonzero intended-domain witness on the unit disk in `ℝ²` with non-constant exponent
`witnessExp`: there exist nonzero `f`, `uStar`, `νStar`, and `ηStar` such that `uStar` minimizes
`primalObj`, `(uStar, νStar, ηStar)` is a saddle point of `augLagrangian` for every `r ≥ 0`, and
`0` is not a primal minimizer for `f`. -/
theorem witness_exists_nonzero_saddle :
    ∃ (hΩ : volume (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) < ⊤)
      (_ : Fact (MemP1 witnessExp)) (_ : Fact (MemP1 (conjExponent witnessExp)))
      (f : VarLpVec (conjExponent witnessExp) (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) ℝ)
      (uStar : W1px0 witnessExp witnessBall hΩ)
      (νStar : VarLpVec witnessExp
        (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 2)))
      (ηStar : VarLpVec (conjExponent witnessExp)
        (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 2))),
      f ≠ 0 ∧ uStar ≠ 0 ∧ νStar ≠ 0 ∧ ηStar ≠ 0 ∧
      IsPrimalMin witnessExp witnessBall hΩ f uStar ∧
      (∀ r : ℝ, 0 ≤ r → IsSaddlePoint witnessExp witnessBall hΩ f r uStar νStar ηStar) ∧
      ¬ IsPrimalMin witnessExp witnessBall hΩ f 0 := by
  obtain ⟨hΩ, hF1, hF2, f, uStar, νStar, ηStar, hf, hu, hν, hη, hmin, hsaddle, hnot0, _⟩ :=
    witness_exists_nonzero_saddle_memLp_two
  exact ⟨hΩ, hF1, hF2, f, uStar, νStar, ηStar, hf, hu, hν, hη, hmin, hsaddle, hnot0⟩

/-- Explicit counterexample to the unconditioned backward direction of the saddle-point
characterization: for `f = 0`, `u* = 0`, `ν* = 0`, and `η* = (1, 0)` on the unit disk in `ℝ²`
with `witnessExp`, `u*` minimizes `primalObj` and `∇u* = ν*`, yet `(u*, ν*, η*)` is not a
saddle point of `ℒ_r` for any `r ≥ 0`. -/
theorem erratum_saddleBackward_counterexample :
    ∃ (hΩ : volume (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) < ⊤)
      (_ : Fact (MemP1 witnessExp)) (_ : Fact (MemP1 (conjExponent witnessExp)))
      (ηStar : VarLpVec (conjExponent witnessExp)
        (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 2))),
      ηStar ≠ 0 ∧
      IsPrimalMin witnessExp witnessBall hΩ 0 (0 : W1px0 witnessExp witnessBall hΩ) ∧
      W1px0.gradient (0 : W1px0 witnessExp witnessBall hΩ) =ᵐ[
        volume.restrict (witnessBall : Set (EuclideanSpace ℝ (Fin 2)))]
        (0 : VarLpVec witnessExp
          (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ r : ℝ, 0 ≤ r →
        ¬ IsSaddlePoint witnessExp witnessBall hΩ 0 r
          (0 : W1px0 witnessExp witnessBall hΩ) 0 ηStar := by
  have hp := witnessExp_memP.1; have hΩ := witnessBall_lt_top
  have hF1 : Fact (MemP1 witnessExp) := ⟨hp.memP1⟩
  have hF2 : Fact (MemP1 (conjExponent witnessExp)) := ⟨hp.conjExponent.memP1⟩
  let c₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have hc₀ : c₀ ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [c₀] at h00
  let ηStar := VarLpVec.ofMemLpTop hp.conjExponent.memP1.memP0 hΩ (fun _ ↦ c₀)
    (memLp_top_const c₀)
  refine ⟨hΩ, hF1, hF2, ηStar, ?_, ?_, ?_, ?_⟩
  · intro h0; refine ae_const_ne_zero_contra hc₀ ?_
    filter_upwards [VarLpVec.coeFn_ofMemLpTop hp.conjExponent.memP1.memP0 hΩ
      (fun _ ↦ c₀) (memLp_top_const c₀), h0 ▸ VarLpVec.coeFn_zero (q := conjExponent witnessExp)
      (Ω := (witnessBall : Set (EuclideanSpace ℝ (Fin 2))))
      (F := EuclideanSpace ℝ (Fin 2))] with x h1 h2; rw [← h1, h2]
  · refine (isPrimalMin_iff_weakEq hp).mpr fun v ↦ ?_
    have hae1 : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (witnessExp x)
        (W1px0.gradient (0 : W1px0 witnessExp witnessBall hΩ) x),
        W1px0.gradient v x⟫_ℝ) =ᵐ[volume.restrict witnessBall] 0 :=
      (w1px0_gradient_zero_ae (p := witnessExp) (Ω := witnessBall) (hΩ := hΩ)).mono
        fun _ hx ↦ by dsimp at hx ⊢; rw [hx, TauCeti.PDE.pLaplaceVec_zero, inner_zero_left]
    have hae2 : (fun x ↦ (0 : VarLpVec (conjExponent witnessExp)
        (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) ℝ) x * W1px0.value v x) =ᵐ[
        volume.restrict witnessBall] 0 :=
      VarLpVec.coeFn_zero.mono fun _ hx ↦ by dsimp at hx ⊢; rw [hx, zero_mul]
    rw [integral_congr_ae hae1, integral_congr_ae hae2]
  · filter_upwards [w1px0_gradient_zero_ae (p := witnessExp) (Ω := witnessBall) (hΩ := hΩ),
      VarLpVec.coeFn_zero (q := witnessExp) (Ω := (witnessBall : Set (EuclideanSpace ℝ (Fin 2))))
        (F := EuclideanSpace ℝ (Fin 2))] with x h1 h2; rw [h1, h2]
  · intro r hr hsaddle; refine ae_const_ne_zero_contra hc₀ ?_
    filter_upwards [VarLpVec.coeFn_ofMemLpTop hp.conjExponent.memP1.memP0 hΩ
      (fun _ ↦ c₀) (memLp_top_const c₀), (isSaddlePoint_forward hp hr hsaddle).2.2,
      w1px0_gradient_zero_ae (p := witnessExp) (Ω := witnessBall) (hΩ := hΩ)] with x h1 h2 h3
    have h3' : W1px0.gradient (0 : W1px0 witnessExp witnessBall hΩ) x = 0 := h3
    rw [← h1, h2, h3', TauCeti.PDE.pLaplaceVec_zero]; rfl

end NonVacuityAndErratum

end Papers.arxiv_2204_08054
