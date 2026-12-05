module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfan Abedi, Salman Beigi, Leila Taghavi,
   "Quantum Lazy Training", arXiv:2202.08232, https://arxiv.org/abs/2202.08232, DOI:
   https://doi.org/10.22331/q-2023-04-27-989. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.GradientFlow

/-!
# Core Definitions and Geometric Light-Cone Theory for Quantum Lazy Training

This module formalizes the foundational objects from Sections 2 and 3 of Abedi, Beigi, and
Taghavi, *Quantum Lazy Training* (`arXiv:2202.08232`):

* Mean squared error loss `mseLoss`, tangent kernel `tangentKernel`, linearized model
  `linearizedModel`, gradient-flow dynamics, and training discrepancy `trainingDiscrepancy`
  (`sec:NTK`, Equations `eq:losss-func`, `eq:f-der-kernel`, `eq:lin-approx`).
* Genuine qubit operator support `SupportedOn`, bounded-degree graph neighborhoods
  `stepNhd`/`iterNhd`, commuting graph-local parameterized quantum circuit layers `LocalLayer`,
  and geometrically local parameterized quantum circuits `GeometricallyLocalPQC` on
  `Cslib.Quantum.Qubits m` (`sec:QNN`, Equations `eq:Q-model-Func`, `eq:bound-derivative-gate`,
  `eq:observable-local`, `eq:observable-local-MF`, `eq:fkx`).
* Complete first-principles proofs of disjoint-support operator commutation, backward light-cone
  reduction, graph-theoretic cardinality bounds on the light cones `lightCone` and active triples
  `activeTriples`, and first/second partial derivative bounds for local observables.
-/

public section

namespace Papers.arxiv_2202_08232

open Matrix Finset
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Coordinate partial derivatives on Euclidean parameter space -/

section PartialDerivs

variable {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Update the `j`-th coordinate of a parameter vector `Θ ∈ ℝ^p` to `s`. -/
noncomputable def updateCoord (Θ : EuclideanSpace ℝ (Fin p)) (j : Fin p) (s : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (Function.update Θ.ofLp j s)

/-- `updateCoord Θ j s` equals `Θ + (s - Θ_j) • e_j`. -/
theorem updateCoord_eq_add_smul (Θ : EuclideanSpace ℝ (Fin p)) (j : Fin p) (s : ℝ) :
    updateCoord Θ j s = Θ + (s - Θ.ofLp j) • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp [updateCoord]
  · simp [updateCoord, hij]

@[simp]
theorem updateCoord_self (Θ : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    updateCoord Θ j (Θ.ofLp j) = Θ := by
  rw [updateCoord_eq_add_smul, sub_self, zero_smul, add_zero]

@[simp]
theorem updateCoord_ofLp_same (Θ : EuclideanSpace ℝ (Fin p)) (j : Fin p) (s : ℝ) :
    (updateCoord Θ j s).ofLp j = s := by
  simp [updateCoord]

theorem updateCoord_ofLp_ne (Θ : EuclideanSpace ℝ (Fin p)) {i j : Fin p} (hij : i ≠ j) (s : ℝ) :
    (updateCoord Θ j s).ofLp i = Θ.ofLp i := by
  simp [updateCoord, Function.update_of_ne hij]

/-- The curve `s ↦ updateCoord Θ j s` has derivative `e_j` at every point `s`. -/
theorem hasDerivAt_updateCoord (Θ : EuclideanSpace ℝ (Fin p)) (j : Fin p) (s : ℝ) :
    HasDerivAt (fun t : ℝ => updateCoord Θ j t) (EuclideanSpace.single j (1 : ℝ)) s := by
  have h1 : HasDerivAt (fun t : ℝ => t - Θ.ofLp j) (1 : ℝ) s :=
    (hasDerivAt_id s).sub_const (Θ.ofLp j)
  have h2 : HasDerivAt (fun t : ℝ => Θ + (t - Θ.ofLp j) • EuclideanSpace.single j (1 : ℝ))
      ((1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) s :=
    (h1.smul_const (EuclideanSpace.single j (1 : ℝ))).const_add Θ
  simpa only [one_smul, ← updateCoord_eq_add_smul] using h2

/-- The curve `s ↦ updateCoord Θ j s` is smooth. -/
theorem contDiff_updateCoord (Θ : EuclideanSpace ℝ (Fin p)) (j : Fin p) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t : ℝ => updateCoord Θ j t) := by
  have heq : (fun t : ℝ => updateCoord Θ j t) =
      fun t => Θ + (t - Θ.ofLp j) • EuclideanSpace.single j (1 : ℝ) :=
    funext (updateCoord_eq_add_smul Θ j)
  rw [heq]
  fun_prop

/-- First partial derivative `∂_j F(Θ)` of a map `F : ℝ^p → E` along coordinate `j`. -/
noncomputable def partialDeriv (j : Fin p) (F : EuclideanSpace ℝ (Fin p) → E)
    (Θ : EuclideanSpace ℝ (Fin p)) : E :=
  deriv (fun s : ℝ => F (updateCoord Θ j s)) (Θ.ofLp j)

/-- Second iterated partial derivative `∂_i ∂_j F(Θ)` of `F : ℝ^p → E`. -/
noncomputable def partialDeriv₂ (i j : Fin p) (F : EuclideanSpace ℝ (Fin p) → E)
    (Θ : EuclideanSpace ℝ (Fin p)) : E :=
  partialDeriv i (partialDeriv j F) Θ

/-- Iterated characterization `∂_i ∂_j F = ∂_i (∂_j F)`. -/
theorem partialDeriv₂_eq (i j : Fin p) (F : EuclideanSpace ℝ (Fin p) → E)
    (Θ : EuclideanSpace ℝ (Fin p)) :
    partialDeriv₂ i j F Θ = partialDeriv i (partialDeriv j F) Θ := by
  rfl

/-- Evaluating `partialDeriv` from a `HasDerivAt` along the `j`-th coordinate line. -/
theorem partialDeriv_eq_of_hasDerivAt {F : EuclideanSpace ℝ (Fin p) → E} {v : E} {j : Fin p}
    {Θ : EuclideanSpace ℝ (Fin p)}
    (h : HasDerivAt (fun s : ℝ => F (updateCoord Θ j s)) v (Θ.ofLp j)) :
    partialDeriv j F Θ = v :=
  h.deriv

/-- Congruence for `partialDeriv` along coordinate lines. -/
theorem partialDeriv_congr_updateCoord {F G : EuclideanSpace ℝ (Fin p) → E} {j : Fin p}
    {Θ₁ Θ₂ : EuclideanSpace ℝ (Fin p)} (hcoord : Θ₁.ofLp j = Θ₂.ofLp j)
    (hfun : ∀ s : ℝ, F (updateCoord Θ₁ j s) = G (updateCoord Θ₂ j s)) :
    partialDeriv j F Θ₁ = partialDeriv j G Θ₂ := by
  unfold partialDeriv
  rw [hcoord, funext hfun]

/-- For a differentiable map `F : ℝ^p → E`, `s ↦ F (updateCoord Θ j s)` has derivative
`fderiv ℝ F Θ (e_j)` at `Θ_j`. -/
theorem hasDerivAt_comp_updateCoord {F : EuclideanSpace ℝ (Fin p) → E}
    {Θ : EuclideanSpace ℝ (Fin p)} (hF : DifferentiableAt ℝ F Θ) (j : Fin p) :
    HasDerivAt (fun s : ℝ => F (updateCoord Θ j s))
      (fderiv ℝ F Θ (EuclideanSpace.single j (1 : ℝ))) (Θ.ofLp j) := by
  have h0 : HasFDerivAt F (fderiv ℝ F Θ) (updateCoord Θ j (Θ.ofLp j)) := by
    rw [updateCoord_self]
    exact hF.hasFDerivAt
  exact h0.comp_hasDerivAt (Θ.ofLp j) (hasDerivAt_updateCoord Θ j (Θ.ofLp j))

/-- For a differentiable map `F : ℝ^p → E`, `partialDeriv j F Θ = fderiv ℝ F Θ (e_j)`. -/
theorem partialDeriv_eq_fderiv_single {F : EuclideanSpace ℝ (Fin p) → E}
    {Θ : EuclideanSpace ℝ (Fin p)} (hF : DifferentiableAt ℝ F Θ) (j : Fin p) :
    partialDeriv j F Θ = fderiv ℝ F Θ (EuclideanSpace.single j (1 : ℝ)) :=
  (hasDerivAt_comp_updateCoord hF j).deriv

/-- For a differentiable map `F`, `s ↦ F (updateCoord Θ j s)` has derivative `partialDeriv j F Θ`
at `Θ_j`. -/
theorem hasDerivAt_updateCoord_partialDeriv {F : EuclideanSpace ℝ (Fin p) → E}
    {Θ : EuclideanSpace ℝ (Fin p)} (hF : DifferentiableAt ℝ F Θ) (j : Fin p) :
    HasDerivAt (fun s : ℝ => F (updateCoord Θ j s)) (partialDeriv j F Θ) (Θ.ofLp j) := by
  rw [partialDeriv_eq_fderiv_single hF j]
  exact hasDerivAt_comp_updateCoord hF j

/-- If `F` is `C^k` (`k ≥ 1`), then `partialDeriv j F` is `C^(k - 1)`. -/
theorem contDiff_partialDeriv {F : EuclideanSpace ℝ (Fin p) → E} {k m : WithTop ℕ∞}
    (hF : ContDiff ℝ k F) (hmk : m + 1 ≤ k) (j : Fin p) :
    ContDiff ℝ m (partialDeriv j F) := by
  have h1 : (1 : WithTop ℕ∞) ≤ k := le_trans le_add_self hmk
  have hdiff : Differentiable ℝ F := hF.differentiable (by
    intro hk
    rw [hk] at h1
    exact not_lt_of_ge h1 (by decide))
  have heq : partialDeriv j F = fun Θ => fderiv ℝ F Θ (EuclideanSpace.single j (1 : ℝ)) :=
    funext fun Θ => partialDeriv_eq_fderiv_single (hdiff Θ) j
  rw [heq]
  exact (hF.fderiv_right hmk).clm_apply contDiff_const

/-- The `j`-th coordinate of `gradient g Θ` equals `partialDeriv j g Θ` for differentiable
`g : ℝ^p → ℝ`. -/
theorem gradient_ofLp_eq_partialDeriv {g : EuclideanSpace ℝ (Fin p) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin p)} (hg : DifferentiableAt ℝ g Θ) (j : Fin p) :
    (gradient g Θ).ofLp j = partialDeriv j g Θ := by
  rw [partialDeriv_eq_fderiv_single hg j, ← inner_gradient_left]
  rw [EuclideanSpace.inner_single_right]
  simp

/-- If `F` does not depend on coordinate `j`, then `partialDeriv j F Θ = 0`. -/
theorem partialDeriv_eq_zero_of_const_coord {F : EuclideanSpace ℝ (Fin p) → E} {j : Fin p}
    (Θ : EuclideanSpace ℝ (Fin p))
    (hconst : ∀ s : ℝ, F (updateCoord Θ j s) = F Θ) :
    partialDeriv j F Θ = 0 := by
  unfold partialDeriv
  have heq : (fun s : ℝ => F (updateCoord Θ j s)) = fun _ => F Θ := funext hconst
  rw [heq]
  exact deriv_const (Θ.ofLp j) (F Θ)

/-- Coordinate expansion of the Fréchet derivative on `EuclideanSpace ℝ (Fin p)`. -/
theorem fderiv_apply_eq_sum_partialDeriv {F : EuclideanSpace ℝ (Fin p) → E}
    {Θ : EuclideanSpace ℝ (Fin p)} (hF : DifferentiableAt ℝ F Θ)
    (v : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ F Θ v = ∑ j : Fin p, v.ofLp j • partialDeriv j F Θ := by
  have hv : v = ∑ j : Fin p, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [PiLp.ofLp_single, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, partialDeriv_eq_fderiv_single hF j]

/-- Chain rule along a differentiable curve `γ : ℝ → ℝ^p`. -/
theorem hasDerivAt_comp_curve {F : EuclideanSpace ℝ (Fin p) → E}
    {γ : ℝ → EuclideanSpace ℝ (Fin p)} {v : EuclideanSpace ℝ (Fin p)} {t : ℝ}
    (hF : DifferentiableAt ℝ F (γ t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => F (γ s)) (∑ j : Fin p, v.ofLp j • partialDeriv j F (γ t)) t := by
  rw [← fderiv_apply_eq_sum_partialDeriv hF v]
  exact hF.hasFDerivAt.comp_hasDerivAt t hγ

/-- Linearity of `partialDeriv` on finite sums of differentiable functions. -/
theorem partialDeriv_sum {ι : Type*} (s : Finset ι) (F : ι → EuclideanSpace ℝ (Fin p) → E)
    {Θ : EuclideanSpace ℝ (Fin p)} (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) Θ) (j : Fin p) :
    partialDeriv j (fun θ => ∑ a ∈ s, F a θ) Θ = ∑ a ∈ s, partialDeriv j (F a) Θ := by
  have hsum : DifferentiableAt ℝ (fun θ => ∑ a ∈ s, F a θ) Θ :=
    DifferentiableAt.fun_sum hF
  have h1 : HasDerivAt (fun t : ℝ => ∑ a ∈ s, F a (updateCoord Θ j t))
      (∑ a ∈ s, partialDeriv j (F a) Θ) (Θ.ofLp j) :=
    HasDerivAt.fun_sum fun a ha => hasDerivAt_updateCoord_partialDeriv (hF a ha) j
  exact h1.deriv

/-- Scalar multiplication rule for `partialDeriv`. -/
theorem partialDeriv_const_smul (c : ℝ) {F : EuclideanSpace ℝ (Fin p) → E}
    {Θ : EuclideanSpace ℝ (Fin p)} (hF : DifferentiableAt ℝ F Θ) (j : Fin p) :
    partialDeriv j (fun θ => c • F θ) Θ = c • partialDeriv j F Θ :=
  ((hasDerivAt_updateCoord_partialDeriv hF j).const_smul c).deriv

/-- Product rule for `partialDeriv` on real-valued functions. -/
theorem partialDeriv_mul {f g : EuclideanSpace ℝ (Fin p) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin p)} (hf : DifferentiableAt ℝ f Θ) (hg : DifferentiableAt ℝ g Θ)
    (j : Fin p) :
    partialDeriv j (fun θ => f θ * g θ) Θ =
      partialDeriv j f Θ * g Θ + f Θ * partialDeriv j g Θ := by
  have h1 := (hasDerivAt_updateCoord_partialDeriv hf j).fun_mul
    (hasDerivAt_updateCoord_partialDeriv hg j)
  simpa only [partialDeriv, updateCoord_self] using h1.deriv

end PartialDerivs

/-! ### Loss function, tangent kernel, linearized model, and gradient flow (`sec:NTK`) -/

section TangentKernel

variable {p n : ℕ} {X : Type*}

/-- Mean squared error loss function (`eq:losss-func`, `eq:losss-func-Q`):
`L(Θ) = (1 / n) ∑_{i=1}^n (1 / 2) (f(Θ, x^{(i)}) - y^{(i)})^2`. -/
noncomputable def mseLoss (f : EuclideanSpace ℝ (Fin p) → X → ℝ) (D : Fin n → X × ℝ)
    (Θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (1 / 2 : ℝ) * (f Θ (D i).1 - (D i).2) ^ 2

/-- Evaluation formula for `mseLoss`. -/
theorem mseLoss_eq (f : EuclideanSpace ℝ (Fin p) → X → ℝ) (D : Fin n → X × ℝ)
    (Θ : EuclideanSpace ℝ (Fin p)) :
    mseLoss f D Θ =
      (1 / (n : ℝ)) * ∑ i : Fin n, (1 / 2 : ℝ) * (f Θ (D i).1 - (D i).2) ^ 2 := by
  rfl

/-- Nonnegativity of the mean squared error loss. -/
theorem mseLoss_nonneg (f : EuclideanSpace ℝ (Fin p) → X → ℝ) (D : Fin n → X × ℝ)
    (Θ : EuclideanSpace ℝ (Fin p)) : 0 ≤ mseLoss f D Θ := by
  unfold mseLoss
  positivity

/-- The tangent kernel (`sec:NTK`):
`K_Θ(x, x') = ⟪∇_Θ f(Θ, x), ∇_Θ f(Θ, x')⟫`. -/
noncomputable def tangentKernel (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (Θ : EuclideanSpace ℝ (Fin p)) (x x' : X) : ℝ :=
  ⟪gradient (fun θ => f θ x) Θ, gradient (fun θ => f θ x') Θ⟫

/-- Inner-product formula for `tangentKernel`. -/
theorem tangentKernel_eq_inner_gradient (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (Θ : EuclideanSpace ℝ (Fin p)) (x x' : X) :
    tangentKernel f Θ x x' =
      ⟪gradient (fun θ => f θ x) Θ, gradient (fun θ => f θ x') Θ⟫ := by
  rfl

/-- Coordinate-sum formula for `tangentKernel`. -/
theorem tangentKernel_eq_sum_partialDeriv {f : EuclideanSpace ℝ (Fin p) → X → ℝ}
    {Θ : EuclideanSpace ℝ (Fin p)} {x x' : X}
    (hx : DifferentiableAt ℝ (fun θ => f θ x) Θ)
    (hx' : DifferentiableAt ℝ (fun θ => f θ x') Θ) :
    tangentKernel f Θ x x' =
      ∑ j : Fin p, partialDeriv j (fun θ => f θ x) Θ * partialDeriv j (fun θ => f θ x') Θ := by
  unfold tangentKernel
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply, conj_trivial, gradient_ofLp_eq_partialDeriv hx j,
    gradient_ofLp_eq_partialDeriv hx' j, mul_comm]

/-- Symmetry of the tangent kernel `K_Θ(x, x') = K_Θ(x', x)`. -/
theorem tangentKernel_symm (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (Θ : EuclideanSpace ℝ (Fin p)) (x x' : X) :
    tangentKernel f Θ x x' = tangentKernel f Θ x' x :=
  real_inner_comm _ _

/-- Positive semidefiniteness of the tangent kernel Gram matrix on any finite family of inputs. -/
theorem tangentKernel_psd (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (Θ : EuclideanSpace ℝ (Fin p)) (xs : Fin n → X) (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * tangentKernel f Θ (xs i) (xs j) * v j := by
  have hnorm :
      ∑ i : Fin n, ∑ j : Fin n, v i * tangentKernel f Θ (xs i) (xs j) * v j =
        ‖∑ i : Fin n, v i • gradient (fun θ => f θ (xs i)) Θ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    unfold tangentKernel
    ring
  rw [hnorm]
  exact sq_nonneg _

/-- First-order linear approximation of `f` around initialization `Θ₀` (`eq:lin-approx`,
Theorem 2(iii)):
`f̄(Θ̄, x) = f(Θ₀, x) + ⟪∇_Θ f(Θ₀, x), Θ̄ - Θ₀⟫`. -/
noncomputable def linearizedModel (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (Θ₀ Θbar : EuclideanSpace ℝ (Fin p)) (x : X) : ℝ :=
  f Θ₀ x + ⟪gradient (fun θ => f θ x) Θ₀, Θbar - Θ₀⟫

/-- Affine Taylor-expansion formula for `linearizedModel`. -/
theorem linearizedModel_eq (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (Θ₀ Θbar : EuclideanSpace ℝ (Fin p)) (x : X) :
    linearizedModel f Θ₀ Θbar x =
      f Θ₀ x + ⟪gradient (fun θ => f θ x) Θ₀, Θbar - Θ₀⟫ := by
  rfl

@[simp]
theorem linearizedModel_self (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (Θ₀ : EuclideanSpace ℝ (Fin p)) (x : X) :
    linearizedModel f Θ₀ Θ₀ x = f Θ₀ x := by
  simp [linearizedModel]

/-- The gradient of `linearizedModel f Θ₀ · x` is constant and equals `∇_Θ f(Θ₀, x)`. -/
theorem hasGradientAt_linearizedModel (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (Θ₀ Θbar : EuclideanSpace ℝ (Fin p)) (x : X) :
    HasGradientAt (fun θ => linearizedModel f Θ₀ θ x)
      (gradient (fun θ => f θ x) Θ₀) Θbar := by
  have heq : (fun θ => linearizedModel f Θ₀ θ x) =
      fun θ => ⟪gradient (fun θ' => f θ' x) Θ₀, θ⟫ +
        (f Θ₀ x - ⟪gradient (fun θ' => f θ' x) Θ₀, Θ₀⟫) := by
    ext θ
    unfold linearizedModel
    rw [inner_sub_right]
    ring
  rw [heq]
  have h1 : HasGradientAt (fun θ => ⟪gradient (fun θ' => f θ' x) Θ₀, θ⟫)
      (gradient (fun θ' => f θ' x) Θ₀) Θbar :=
    TauCeti.hasGradientAt_inner_const_left _ _
  have h2 : HasFDerivAt
      (fun θ => ⟪gradient (fun θ' => f θ' x) Θ₀, θ⟫ +
        (f Θ₀ x - ⟪gradient (fun θ' => f θ' x) Θ₀, Θ₀⟫))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (gradient (fun θ' => f θ' x) Θ₀)) Θbar :=
    (hasGradientAt_iff_hasFDerivAt.mp h1).add_const _
  exact hasGradientAt_iff_hasFDerivAt.mpr h2

/-- The gradient of `linearizedModel f Θ₀ · x` equals `∇_Θ f(Θ₀, x)` everywhere. -/
theorem gradient_linearizedModel (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (Θ₀ Θbar : EuclideanSpace ℝ (Fin p)) (x : X) :
    gradient (fun θ => linearizedModel f Θ₀ θ x) Θbar = gradient (fun θ => f θ x) Θ₀ :=
  (hasGradientAt_linearizedModel f Θ₀ Θbar x).gradient

/-- The tangent kernel of the linearized model is constant in `Θbar` and equals
`K_{Θ₀}(x, x')`. -/
theorem tangentKernel_linearizedModel (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (Θ₀ Θbar : EuclideanSpace ℝ (Fin p)) (x x' : X) :
    tangentKernel (linearizedModel f Θ₀) Θbar x x' = tangentKernel f Θ₀ x x' := by
  simp only [tangentKernel, gradient_linearizedModel]

/-- Explicit gradient formula for the MSE loss `L(Θ)`. -/
theorem hasGradientAt_mseLoss {f : EuclideanSpace ℝ (Fin p) → X → ℝ} (D : Fin n → X × ℝ)
    {Θ : EuclideanSpace ℝ (Fin p)} (hf : ∀ i : Fin n, DifferentiableAt ℝ (fun θ => f θ (D i).1) Θ) :
    HasGradientAt (mseLoss f D)
      ((1 / (n : ℝ)) • ∑ i : Fin n, (f Θ (D i).1 - (D i).2) •
        gradient (fun θ => f θ (D i).1) Θ) Θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm (i : Fin n) :
      HasFDerivAt (fun θ => (1 / 2 : ℝ) * (f θ (D i).1 - (D i).2) ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
          ((f Θ (D i).1 - (D i).2) • gradient (fun θ => f θ (D i).1) Θ)) Θ := by
    have hg : HasGradientAt (fun θ => f θ (D i).1 - (D i).2)
        (gradient (fun θ => f θ (D i).1) Θ) Θ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (hasGradientAt_iff_hasFDerivAt.mp (hf i).hasGradientAt).sub_const (D i).2
    have hsq : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * u ^ 2) (f Θ (D i).1 - (D i).2)
        (f Θ (D i).1 - (D i).2) := by
      convert (hasDerivAt_pow 2 (f Θ (D i).1 - (D i).2)).const_mul (1 / 2 : ℝ) using 1
      ring
    exact hasGradientAt_iff_hasFDerivAt.mp
      (hsq.comp_hasGradientAt (g := fun θ => f θ (D i).1 - (D i).2) hg)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
  have hsmul := hsum.const_mul (1 / (n : ℝ))
  have hmap : (1 / (n : ℝ)) • ∑ i : Fin n,
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
          ((f Θ (D i).1 - (D i).2) • gradient (fun θ => f θ (D i).1) Θ) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        ((1 / (n : ℝ)) • ∑ i : Fin n,
          (f Θ (D i).1 - (D i).2) • gradient (fun θ => f θ (D i).1) Θ) := by
    rw [map_smul, map_sum]
  rw [hmap] at hsmul
  exact hsmul

/-- Exact gradient of the MSE loss `L(Θ)`. -/
theorem gradient_mseLoss {f : EuclideanSpace ℝ (Fin p) → X → ℝ} (D : Fin n → X × ℝ)
    {Θ : EuclideanSpace ℝ (Fin p)} (hf : ∀ i : Fin n, DifferentiableAt ℝ (fun θ => f θ (D i).1) Θ) :
    gradient (mseLoss f D) Θ =
      (1 / (n : ℝ)) • ∑ i : Fin n, (f Θ (D i).1 - (D i).2) •
        gradient (fun θ => f θ (D i).1) Θ :=
  (hasGradientAt_mseLoss D hf).gradient

/-- Gradient flow ODE for a loss function `L`: `∂_t Θ^{(t)} = -∇ L(Θ^{(t)})`. -/
def IsGradientFlow (L : EuclideanSpace ℝ (Fin p) → ℝ)
    (Θ : ℝ → EuclideanSpace ℝ (Fin p)) : Prop :=
  IsIntegralCurve Θ (fun _ θ => -gradient L θ)

/-- Bridge from `IsIntegralCurve` of `-gradient L` to `IsGradientFlow L`. -/
theorem isGradientFlow_of_isIntegralCurve {L : EuclideanSpace ℝ (Fin p) → ℝ}
    {Θ : ℝ → EuclideanSpace ℝ (Fin p)}
    (h : IsIntegralCurve Θ (fun _ θ => -gradient L θ)) :
    IsGradientFlow L Θ :=
  h

/-- Equivalent pointwise `HasDerivAt` characterization of `IsGradientFlow`. -/
theorem isGradientFlow_iff {L : EuclideanSpace ℝ (Fin p) → ℝ}
    {Θ : ℝ → EuclideanSpace ℝ (Fin p)} :
    IsGradientFlow L Θ ↔ ∀ t : ℝ, HasDerivAt Θ (-gradient L (Θ t)) t := by
  rfl

/-- Along a gradient flow of `mseLoss f D`, the loss is non-increasing (`L(Θ^{(t)}) ≤ L(Θ^{(0)})`
for `t ≥ 0`). -/
theorem mseLoss_antitone_along_gradientFlow {f : EuclideanSpace ℝ (Fin p) → X → ℝ}
    {D : Fin n → X × ℝ} {Θ : ℝ → EuclideanSpace ℝ (Fin p)}
    (hflow : IsGradientFlow (mseLoss f D) Θ)
    (hf : ∀ t i, DifferentiableAt ℝ (fun θ => f θ (D i).1) (Θ t)) :
    Antitone (fun t => mseLoss f D (Θ t)) :=
  hflow.antitone_comp_neg_gradient fun t => (hasGradientAt_mseLoss D (hf t)).differentiableAt

/-- Evolution equation of `f(Θ^{(t)}, x)` under gradient flow (`eq:f-der-kernel`):
`∂_t f(Θ^{(t)}, x) = -(1 / n) ∑_{i=1}^n (f(Θ^{(t)}, x^{(i)}) - y^{(i)}) K_{Θ^{(t)}}(x^{(i)}, x)`.
-/
theorem hasDerivAt_model_along_gradientFlow {f : EuclideanSpace ℝ (Fin p) → X → ℝ}
    {D : Fin n → X × ℝ} {Θ : ℝ → EuclideanSpace ℝ (Fin p)}
    (hflow : IsGradientFlow (mseLoss f D) Θ) (t : ℝ) (x : X)
    (hfx : DifferentiableAt ℝ (fun θ => f θ x) (Θ t))
    (hfD : ∀ i : Fin n, DifferentiableAt ℝ (fun θ => f θ (D i).1) (Θ t)) :
    HasDerivAt (fun s => f (Θ s) x)
      (-(1 / (n : ℝ)) * ∑ i : Fin n,
        (f (Θ t) (D i).1 - (D i).2) * tangentKernel f (Θ t) (D i).1 x) t := by
  have hΘ : HasDerivAt Θ (-gradient (mseLoss f D) (Θ t)) t :=
    (isGradientFlow_iff.mp hflow) t
  have hcomp : HasDerivAt (fun s => f (Θ s) x)
      (fderiv ℝ (fun θ => f θ x) (Θ t) (-gradient (mseLoss f D) (Θ t))) t :=
    hfx.hasFDerivAt.comp_hasDerivAt t hΘ
  convert hcomp using 1
  rw [← inner_gradient_left, gradient_mseLoss D hfD, inner_neg_right, inner_smul_right,
    inner_sum]
  have hterm :
      ∑ i : Fin n, ⟪gradient (fun θ => f θ x) (Θ t),
          (f (Θ t) (D i).1 - (D i).2) • gradient (fun θ => f θ (D i).1) (Θ t)⟫ =
        ∑ i : Fin n, (f (Θ t) (D i).1 - (D i).2) * tangentKernel f (Θ t) (D i).1 x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, real_inner_comm]
    rfl
  rw [hterm]
  ring

/-- Evolution equation of the linearized model `f̄(Θ̄^{(t)}, x)` under its gradient flow
(Theorem 2(iii)). -/
theorem hasDerivAt_linearizedModel_along_gradientFlow {f : EuclideanSpace ℝ (Fin p) → X → ℝ}
    {D : Fin n → X × ℝ} {Θ₀ : EuclideanSpace ℝ (Fin p)}
    {Θbar : ℝ → EuclideanSpace ℝ (Fin p)}
    (hflow : IsGradientFlow (mseLoss (linearizedModel f Θ₀) D) Θbar) (t : ℝ) (x : X) :
    HasDerivAt (fun s => linearizedModel f Θ₀ (Θbar s) x)
      (-(1 / (n : ℝ)) * ∑ i : Fin n,
        (linearizedModel f Θ₀ (Θbar t) (D i).1 - (D i).2) * tangentKernel f Θ₀ (D i).1 x) t := by
  have h := hasDerivAt_model_along_gradientFlow hflow t x
    (hasGradientAt_linearizedModel f Θ₀ (Θbar t) x).differentiableAt
    (fun i => (hasGradientAt_linearizedModel f Θ₀ (Θbar t) (D i).1).differentiableAt)
  simpa only [tangentKernel_linearizedModel] using h

/-- Root-mean-square discrepancy `Δ(t)` between the model and its linear approximation on dataset
`D` (Theorem 2(iii)):
`Δ(t) = ((1 / n) ∑_{i=1}^n (f(Θ^{(t)}, x^{(i)}) - f̄(Θ̄^{(t)}, x^{(i)}))^2)^{1/2}`. -/
noncomputable def trainingDiscrepancy (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (Θ Θbar : ℝ → EuclideanSpace ℝ (Fin p)) (D : Fin n → X × ℝ) (t : ℝ) : ℝ :=
  Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n,
    (f (Θ t) (D i).1 - linearizedModel f (Θ 0) (Θbar t) (D i).1) ^ 2)

/-- Explicit root-mean-square formula for `trainingDiscrepancy`. -/
theorem trainingDiscrepancy_eq (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (Θ Θbar : ℝ → EuclideanSpace ℝ (Fin p)) (D : Fin n → X × ℝ) (t : ℝ) :
    trainingDiscrepancy f Θ Θbar D t =
      Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n,
        (f (Θ t) (D i).1 - linearizedModel f (Θ 0) (Θbar t) (D i).1) ^ 2) := by
  rfl

/-- Nonnegativity of `trainingDiscrepancy`. -/
theorem trainingDiscrepancy_nonneg (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (Θ Θbar : ℝ → EuclideanSpace ℝ (Fin p)) (D : Fin n → X × ℝ) (t : ℝ) :
    0 ≤ trainingDiscrepancy f Θ Θbar D t :=
  Real.sqrt_nonneg _

/-- Squared formula for `trainingDiscrepancy`. -/
theorem trainingDiscrepancy_sq (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (Θ Θbar : ℝ → EuclideanSpace ℝ (Fin p)) (D : Fin n → X × ℝ) (t : ℝ) :
    trainingDiscrepancy f Θ Θbar D t ^ 2 =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        (f (Θ t) (D i).1 - linearizedModel f (Θ 0) (Θbar t) (D i).1) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- When `Θbar 0 = Θ 0`, the initial discrepancy `Δ(0)` vanishes. -/
theorem trainingDiscrepancy_zero {f : EuclideanSpace ℝ (Fin p) → X → ℝ}
    {Θ Θbar : ℝ → EuclideanSpace ℝ (Fin p)} {D : Fin n → X × ℝ} (h0 : Θbar 0 = Θ 0) :
    trainingDiscrepancy f Θ Θbar D 0 = 0 := by
  simp [trainingDiscrepancy, h0]

end TangentKernel

/-! ### Bounded-degree graph neighborhoods -/

section GraphNeighborhood

variable {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]

/-- Closed 1-step neighborhood of a vertex subset `S` in a simple graph `G`. -/
def stepNhd (S : Finset (Fin m)) : Finset (Fin m) :=
  S ∪ S.biUnion (fun v => G.neighborFinset v)

/-- Closed `r`-step neighborhood of a vertex subset `S` in `G`. -/
def iterNhd : ℕ → Finset (Fin m) → Finset (Fin m)
  | 0, S => S
  | r + 1, S => stepNhd G (iterNhd r S)

theorem mem_stepNhd {S : Finset (Fin m)} {v : Fin m} :
    v ∈ stepNhd G S ↔ v ∈ S ∨ ∃ u ∈ S, G.Adj u v := by
  simp [stepNhd, SimpleGraph.mem_neighborFinset]

theorem subset_stepNhd (S : Finset (Fin m)) : S ⊆ stepNhd G S :=
  Finset.subset_union_left

theorem stepNhd_mono {S T : Finset (Fin m)} (h : S ⊆ T) : stepNhd G S ⊆ stepNhd G T := by
  intro v hv
  rw [mem_stepNhd] at hv ⊢
  rcases hv with hv | ⟨u, hu, hadj⟩
  · exact Or.inl (h hv)
  · exact Or.inr ⟨u, h hu, hadj⟩

theorem iterNhd_zero (S : Finset (Fin m)) : iterNhd G 0 S = S := by rfl

theorem iterNhd_succ (r : ℕ) (S : Finset (Fin m)) :
    iterNhd G (r + 1) S = stepNhd G (iterNhd G r S) := by rfl

theorem iterNhd_mono (r : ℕ) {S T : Finset (Fin m)} (h : S ⊆ T) :
    iterNhd G r S ⊆ iterNhd G r T := by
  induction r with
  | zero => exact h
  | succ r ih => exact stepNhd_mono G ih

theorem subset_iterNhd_succ (r : ℕ) (S : Finset (Fin m)) :
    iterNhd G r S ⊆ iterNhd G (r + 1) S :=
  subset_stepNhd G _

theorem subset_iterNhd (r : ℕ) (S : Finset (Fin m)) : S ⊆ iterNhd G r S := by
  induction r with
  | zero => exact Subset.refl S
  | succ r ih => exact ih.trans (subset_iterNhd_succ G r S)

theorem iterNhd_add (r s : ℕ) (S : Finset (Fin m)) :
    iterNhd G (r + s) S = iterNhd G s (iterNhd G r S) := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [← Nat.add_assoc, iterNhd_succ, ih]

/-- Symmetry of graph-ball membership: `v ∈ iterNhd G r {u} ↔ u ∈ iterNhd G r {v}`. -/
theorem mem_iterNhd_singleton_comm (r : ℕ) (u v : Fin m) :
    v ∈ iterNhd G r {u} ↔ u ∈ iterNhd G r {v} := by
  suffices h : ∀ (r : ℕ) (a b : Fin m), b ∈ iterNhd G r {a} → a ∈ iterNhd G r {b} from
    ⟨h r u v, h r v u⟩
  intro r
  induction r with
  | zero =>
    intro a b hab
    rw [iterNhd_zero, Finset.mem_singleton] at hab ⊢
    exact hab.symm
  | succ r ih =>
    intro a b hab
    rw [iterNhd_succ, mem_stepNhd] at hab
    rcases hab with hmem | ⟨w, hw, hadj⟩
    · exact subset_iterNhd_succ G r {b} (ih a b hmem)
    · have ha_in_w : a ∈ iterNhd G r {w} := ih a w hw
      have hw_in_step : ({w} : Finset (Fin m)) ⊆ stepNhd G {b} := by
        intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        rw [mem_stepNhd]
        exact Or.inr ⟨b, Finset.mem_singleton_self b, hadj.symm⟩
      have hcomm : iterNhd G (r + 1) {b} = iterNhd G r (stepNhd G {b}) := by
        rw [Nat.add_comm, iterNhd_add G 1 r {b}, iterNhd_succ, iterNhd_zero]
      rw [hcomm]
      exact iterNhd_mono G r hw_in_step ha_in_w

/-- One-step cardinality bound: `(stepNhd G S).card ≤ (D + 1) * S.card` when max degree is `≤ D`. -/
theorem card_stepNhd_le {D : ℕ} (hdeg : ∀ v : Fin m, G.degree v ≤ D) (S : Finset (Fin m)) :
    (stepNhd G S).card ≤ (D + 1) * S.card := by
  unfold stepNhd
  calc
    (S ∪ S.biUnion fun v => G.neighborFinset v).card
      ≤ S.card + (S.biUnion fun v => G.neighborFinset v).card := Finset.card_union_le _ _
    _ ≤ S.card + ∑ v ∈ S, (G.neighborFinset v).card := by
      gcongr
      exact Finset.card_biUnion_le
    _ ≤ S.card + ∑ _v ∈ S, D := by
      gcongr with v _
      exact hdeg v
    _ = (D + 1) * S.card := by
      simp [Finset.sum_const]
      ring

/-- Cardinality bound on `r`-step graph balls: `(iterNhd G r {k}).card ≤ (D + 1) ^ r`. -/
theorem card_iterNhd_singleton_le {D : ℕ} (hdeg : ∀ v : Fin m, G.degree v ≤ D)
    (r : ℕ) (k : Fin m) :
    (iterNhd G r {k}).card ≤ (D + 1) ^ r := by
  induction r with
  | zero => simp [iterNhd_zero]
  | succ r ih =>
    rw [iterNhd_succ, pow_succ']
    exact (card_stepNhd_le G hdeg _).trans (Nat.mul_le_mul_left (D + 1) ih)

end GraphNeighborhood

/-! ### Qubit operator support and disjoint-support commutation -/

section OperatorSupport

variable {m : ℕ}

/-- An `m`-qubit operator `A` is supported on a subset of qubits `S` if it vanishes whenever row
and column basis strings disagree outside `S`, and its entries depend only on the bits inside `S`
when row and column agree outside `S`. -/
structure SupportedOn (S : Finset (Fin m))
    (A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) : Prop where
  /-- Matrix entries vanish whenever `y` and `x` disagree off `S`. -/
  eq_zero_of_ne_off : ∀ (y x : Fin m → Bool) (q : Fin m), q ∉ S → y q ≠ x q → A y x = 0
  /-- Matrix entries depend only on the restriction to `S` when `y` and `x` agree off `S`. -/
  congr_on : ∀ (y₁ x₁ y₂ x₂ : Fin m → Bool),
    (∀ q, q ∉ S → y₁ q = x₁ q) →
    (∀ q, q ∉ S → y₂ q = x₂ q) →
    (∀ q, q ∈ S → y₁ q = y₂ q) →
    (∀ q, q ∈ S → x₁ q = x₂ q) →
    A y₁ x₁ = A y₂ x₂

theorem supportedOn_one (S : Finset (Fin m)) :
    SupportedOn S (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) where
  eq_zero_of_ne_off y x q _ hne := by
    rw [Matrix.one_apply]
    exact ite_eq_right fun h => absurd (congrFun h q) hne
  congr_on y₁ x₁ y₂ x₂ h₁ h₂ hy hx := by
    have hiff : y₁ = x₁ ↔ y₂ = x₂ := by
      constructor <;> intro h <;> funext q
      · by_cases hq : q ∈ S
        · rw [← hy q hq, ← hx q hq, h]
        · exact h₂ q hq
      · by_cases hq : q ∈ S
        · rw [hy q hq, hx q hq, h]
        · exact h₁ q hq
    simp only [Matrix.one_apply, hiff]

theorem SupportedOn.mono {S T : Finset (Fin m)} {A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (hA : SupportedOn S A) (hST : S ⊆ T) : SupportedOn T A where
  eq_zero_of_ne_off y x q hq hne :=
    hA.eq_zero_of_ne_off y x q (fun h => hq (hST h)) hne
  congr_on y₁ x₁ y₂ x₂ h₁ h₂ hy hx := by
    by_cases hS : ∀ q, q ∉ S → y₁ q = x₁ q
    · have hS₂ : ∀ q, q ∉ S → y₂ q = x₂ q := by
        intro q hqS
        by_cases hqT : q ∈ T
        · rw [← hy q hqT, ← hx q hqT, hS q hqS]
        · exact h₂ q hqT
      exact hA.congr_on y₁ x₁ y₂ x₂ hS hS₂ (fun q hq => hy q (hST hq)) (fun q hq => hx q (hST hq))
    · push Not at hS
      obtain ⟨q₀, hq₀S, hne₁⟩ := hS
      have hq₀T : q₀ ∈ T := by
        by_contra hnotT
        exact hne₁ (h₁ q₀ hnotT)
      have hne₂ : y₂ q₀ ≠ x₂ q₀ := by
        rw [← hy q₀ hq₀T, ← hx q₀ hq₀T]
        exact hne₁
      rw [hA.eq_zero_of_ne_off y₁ x₁ q₀ hq₀S hne₁, hA.eq_zero_of_ne_off y₂ x₂ q₀ hq₀S hne₂]

theorem SupportedOn.conjTranspose {S : Finset (Fin m)}
    {A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (hA : SupportedOn S A) :
    SupportedOn S Aᴴ where
  eq_zero_of_ne_off y x q hq hne := by
    simp only [Matrix.conjTranspose_apply, hA.eq_zero_of_ne_off x y q hq hne.symm, star_zero]
  congr_on y₁ x₁ y₂ x₂ h₁ h₂ hy hx := by
    simp only [Matrix.conjTranspose_apply]
    congr 1
    exact hA.congr_on x₁ y₁ x₂ y₂ (fun q hq => (h₁ q hq).symm)
      (fun q hq => (h₂ q hq).symm) hx hy

theorem SupportedOn.mul {S : Finset (Fin m)}
    {A B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (hA : SupportedOn S A) (hB : SupportedOn S B) :
    SupportedOn S (A * B) where
  eq_zero_of_ne_off y x q hq hne := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hyz : y q = z q
    · have hzx : z q ≠ x q := fun h => hne (hyz.trans h)
      rw [hB.eq_zero_of_ne_off z x q hq hzx, mul_zero]
    · rw [hA.eq_zero_of_ne_off y z q hq hyz, zero_mul]
  congr_on y₁ x₁ y₂ x₂ h₁ h₂ hy hx := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let swap : (Fin m → Bool) → (Fin m → Bool) := fun z q => if q ∈ S then z q else x₂ q
    let invSwap : (Fin m → Bool) → (Fin m → Bool) := fun z q => if q ∈ S then z q else x₁ q
    have hsum1 :
        ∑ z : Fin m → Bool, A y₁ z * B z x₁ =
          ∑ z ∈ Finset.univ.filter (fun z : Fin m → Bool => ∀ q, q ∉ S → z q = x₁ q),
            A y₁ z * B z x₁ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs with hz
      · rfl
      · push Not at hz
        obtain ⟨q, hq, hne⟩ := hz
        rw [hB.eq_zero_of_ne_off z x₁ q hq hne, mul_zero]
    have hsum2 :
        ∑ z : Fin m → Bool, A y₂ z * B z x₂ =
          ∑ z ∈ Finset.univ.filter (fun z : Fin m → Bool => ∀ q, q ∉ S → z q = x₂ q),
            A y₂ z * B z x₂ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs with hz
      · rfl
      · push Not at hz
        obtain ⟨q, hq, hne⟩ := hz
        rw [hB.eq_zero_of_ne_off z x₂ q hq hne, mul_zero]
    rw [hsum1, hsum2]
    refine Finset.sum_nbij' swap invSwap ?_ ?_ ?_ ?_ ?_
    · intro z _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, swap]
      intro q hq
      simp [hq]
    · intro z _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, invSwap]
      intro q hq
      simp [hq]
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      funext q
      by_cases hq : q ∈ S
      · simp [swap, invSwap, hq]
      · simp [invSwap, hq, hz q hq]
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      funext q
      by_cases hq : q ∈ S
      · simp [swap, invSwap, hq]
      · simp [swap, hq, hz q hq]
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hAeq : A y₁ z = A y₂ (swap z) :=
        hA.congr_on y₁ z y₂ (swap z)
          (fun q hq => (h₁ q hq).trans (hz q hq).symm)
          (fun q hq => by simp [swap, hq, h₂ q hq])
          hy (fun q hq => by simp [swap, hq])
      have hBeq : B z x₁ = B (swap z) x₂ :=
        hB.congr_on z x₁ (swap z) x₂ hz
          (fun q hq => by simp [swap, hq])
          (fun q hq => by simp [swap, hq]) hx
      rw [hAeq, hBeq]

/-- **Disjoint-support commutation**: operators supported on disjoint sets of qubits commute. -/
theorem SupportedOn.commute_of_disjoint {S T : Finset (Fin m)}
    {A B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (hST : Disjoint S T) (hA : SupportedOn S A) (hB : SupportedOn T B) :
    A * B = B * A := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hoff : ∀ q, q ∉ S → q ∉ T → y q = x q
  · let z₁ : Fin m → Bool := fun q => if q ∈ S then x q else y q
    let z₂ : Fin m → Bool := fun q => if q ∈ T then x q else y q
    have hL : ∑ z : Fin m → Bool, A y z * B z x = A y z₁ * B z₁ x := by
      refine Finset.sum_eq_single z₁ (fun z _ hz => ?_) (fun h => absurd (Finset.mem_univ _) h)
      by_cases h1 : ∀ q, q ∉ S → y q = z q
      · by_cases h2 : ∀ q, q ∉ T → z q = x q
        · exfalso
          apply hz
          funext q
          by_cases hqS : q ∈ S
          · have hqT : q ∉ T := Finset.disjoint_left.mp hST hqS
            simp [z₁, hqS, h2 q hqT]
          · simp [z₁, hqS, (h1 q hqS).symm]
        · push Not at h2
          obtain ⟨q, hqT, hne⟩ := h2
          rw [hB.eq_zero_of_ne_off z x q hqT hne, mul_zero]
      · push Not at h1
        obtain ⟨q, hqS, hne⟩ := h1
        rw [hA.eq_zero_of_ne_off y z q hqS hne, zero_mul]
    have hR : ∑ z : Fin m → Bool, B y z * A z x = B y z₂ * A z₂ x := by
      refine Finset.sum_eq_single z₂ (fun z _ hz => ?_) (fun h => absurd (Finset.mem_univ _) h)
      by_cases h1 : ∀ q, q ∉ T → y q = z q
      · by_cases h2 : ∀ q, q ∉ S → z q = x q
        · exfalso
          apply hz
          funext q
          by_cases hqT : q ∈ T
          · have hqS : q ∉ S := Finset.disjoint_right.mp hST hqT
            simp [z₂, hqT, h2 q hqS]
          · simp [z₂, hqT, (h1 q hqT).symm]
        · push Not at h2
          obtain ⟨q, hqS, hne⟩ := h2
          rw [hA.eq_zero_of_ne_off z x q hqS hne, mul_zero]
      · push Not at h1
        obtain ⟨q, hqT, hne⟩ := h1
        rw [hB.eq_zero_of_ne_off y z q hqT hne, zero_mul]
    rw [hL, hR]
    have hAeq : A y z₁ = A z₂ x :=
      hA.congr_on y z₁ z₂ x
        (fun q hqS => by simp [z₁, hqS])
        (fun q hqS => by
          by_cases hqT : q ∈ T
          · simp [z₂, hqT]
          · simp [z₂, hqT, hoff q hqS hqT])
        (fun q hqS => by
          have hqT : q ∉ T := Finset.disjoint_left.mp hST hqS
          simp [z₂, hqT])
        (fun q hqS => by simp [z₁, hqS])
    have hBeq : B z₁ x = B y z₂ :=
      hB.congr_on z₁ x y z₂
        (fun q hqT => by
          by_cases hqS : q ∈ S
          · simp [z₁, hqS]
          · simp [z₁, hqS, hoff q hqS hqT])
        (fun q hqT => by simp [z₂, hqT])
        (fun q hqT => by
          have hqS : q ∉ S := Finset.disjoint_right.mp hST hqT
          simp [z₁, hqS])
        (fun q hqT => by simp [z₂, hqT])
    rw [hAeq, hBeq, mul_comm]
  · push Not at hoff
    obtain ⟨q, hqS, hqT, hne⟩ := hoff
    have hL : ∑ z : Fin m → Bool, A y z * B z x = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hyz : y q = z q
      · rw [hB.eq_zero_of_ne_off z x q hqT (fun h => hne (hyz.trans h)), mul_zero]
      · rw [hA.eq_zero_of_ne_off y z q hqS hyz, zero_mul]
    have hR : ∑ z : Fin m → Bool, B y z * A z x = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hyz : y q = z q
      · rw [hA.eq_zero_of_ne_off z x q hqS (fun h => hne (hyz.trans h)), mul_zero]
      · rw [hB.eq_zero_of_ne_off y z q hqT hyz, zero_mul]
    rw [hL, hR]

end OperatorSupport

end Papers.arxiv_2202_08232
