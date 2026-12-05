module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Sarti, Mattia Galeotti, and
   Giovanna Citti, "The cortical V1 transform as a heterogeneous Poisson problem",
   arXiv:2206.06895 (v2), https://arxiv.org/abs/2206.06895. Original paper copyright (c) 2022-2023
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Homogenization.DifferenceOperators
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.Tactic.FinCases

/-!
# Discrete Difference Operators, Reversible Random Walks, and Uniform Dirichlet Estimates

Continuum stencil divergence operators, discrete Sobolev/dual spaces, reversible random walks,
uniform discrete Dirichlet solvability, and Kozlov's weak-derivative convergence under standard
Lean axioms from Sections 5.1--5.2 (up to Proposition 5.6) of Sarti, Galeotti, and Citti,
*The cortical V1 transform as a heterogeneous Poisson problem* (`arXiv:2206.06895v2`).

## Main declarations & source correspondence (`M155595.tex`, lines 625--859)
* Continuum stencil problem (`\label{contD}`, lines 628--635): `stencilWeakDeriv`,
  `effectiveContinuumMatrix`, `IsWeakSolutionStencilDirichlet`,
  `isWeakSolutionStencilDirichlet_iff_isWeakSolutionDirichlet`.
* Discrete Sobolev spaces & ellipticity (`\label{dir}`, lines 670--716): `discreteStencilGrad`,
  `DiscreteW12Zero`, `DiscreteHMinus1`, `discreteL2ToHMinus1`, `IsLiteralVectorElliptic`,
  `IsUniformlyEllipticDiscrete`.
* Reversible walks, uniform bounds & Kozlov convergence (`\label{prop1}`, lines
  767--842): `IsReversibleEllipticWalk`, `randomWalkMatrix`, `discreteDivOp_randomWalkMatrix_eq`,
  `isUniformlyEllipticDiscrete_randomWalkMatrix`,
  `existsUnique_and_uniformBound_of_isUniformlyEllipticDiscrete`, `WeaklyConvergesMeshL2`,
  `kozlov_weak_partialDeriv_distributional`, `kozlov_weak_partialDeriv_L2`.

## Formalization Notes
* **Vector-representation vs. operator-level ellipticity (`arXiv:2206.06895v2`, lines 681--691,
  lines 826--832)**: On $d = 2$ with $\pm(1,1) \in \Lambda$, the $4$-neighbor walk
  satisfies `\label{prop1}` yet fails `IsLiteralVectorElliptic`
  (`not_isLiteralVectorElliptic_moore_fourNeighborWalk`); on $d = 1$ with $\Lambda = \{\pm 1\}$,
  `leapfrogMatrix1D` satisfies `IsLiteralVectorElliptic` yet violates uniform $W^{1,2}_0$ bounds
  (`literalVectorElliptic_not_uniformH10_bound_leapfrog`).
* **Halved diagonal walk conductivity (`arXiv:2206.06895v2`, lines 782--785)**: Symmetric stencils
  require $a_{ii}^\varepsilon = \frac{1}{2} p_{z_i}^\varepsilon$ (`randomWalkMatrix`) rather than
  $p_{z_i}^\varepsilon$ (`unhalvedRandomWalkMatrix_ne_randomWalk_dim_one`).
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2206_06895
open EllipticHomogenization Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped Distributions ENNReal RealInnerProductSpace Topology

/-! ### 1. Continuum Stencil Divergence Operator and Weak-Form Equivalence -/
section ContinuumStencil
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℤᵈ" => Fin d → ℤ
local notation "μΩ" => fun U : Opens (EuclideanSpace ℝ (Fin d)) ↦
  volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))

/-- Continuum weak directional derivative $\sum_{r=1}^d z_r \partial_r u(x)$ along $z$. -/
def stencilWeakDeriv (z : ℤᵈ) (u : W1p volume Ω 2) (x : ℝᵈ) : ℝ :=
  ∑ r : Fin d, (z r : ℝ) * W1p.gradient u x r
theorem stencilWeakDeriv_def (z : ℤᵈ) (u : W1p volume Ω 2) (x : ℝᵈ) :
    stencilWeakDeriv z u x = ∑ r : Fin d, (z r : ℝ) * W1p.gradient u x r := rfl
@[simp, grind =] theorem stencilWeakDeriv_zero_step (u : W1p volume Ω 2) (x : ℝᵈ) :
    stencilWeakDeriv (0 : ℤᵈ) u x = 0 := by simp [stencilWeakDeriv]
@[simp, grind =] theorem stencilWeakDeriv_neg_step (z : ℤᵈ) (u : W1p volume Ω 2) (x : ℝᵈ) :
    stencilWeakDeriv (-z) u x = -stencilWeakDeriv z u x := by
  simp [stencilWeakDeriv, Finset.sum_neg_distrib]
@[simp, grind =] theorem stencilWeakDeriv_single (r : Fin d) (u : W1p volume Ω 2) (x : ℝᵈ) :
    stencilWeakDeriv (Pi.single r (1 : ℤ)) u x = W1p.gradient u x r := by
  rw [stencilWeakDeriv_def, Finset.sum_eq_single r]; · simp
  · exact fun s _ hsr ↦ by simp [Pi.single_eq_of_ne hsr]
  · exact fun hr ↦ absurd (Finset.mem_univ r) hr
/-- Effective $d \times d$ continuum conductivity matrix induced by `A_st` on stencil `Λ`. -/
def effectiveContinuumMatrix (Λ : Finset ℤᵈ) (A_st : ℝᵈ → Matrix Λ Λ ℝ) (x : ℝᵈ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r s ↦ ∑ i : Λ, ∑ j : Λ, (i.1 r : ℝ) * A_st x i j * (j.1 s : ℝ)
theorem effectiveContinuumMatrix_def (Λ : Finset ℤᵈ) (A_st : ℝᵈ → Matrix Λ Λ ℝ) (x : ℝᵈ) :
    effectiveContinuumMatrix Λ A_st x =
      Matrix.of fun r s ↦ ∑ i : Λ, ∑ j : Λ, (i.1 r : ℝ) * A_st x i j * (j.1 s : ℝ) := rfl
@[simp, grind =] theorem effectiveContinuumMatrix_apply (Λ : Finset ℤᵈ) (A_st : ℝᵈ → Matrix Λ Λ ℝ)
    (x : ℝᵈ) (r s : Fin d) : effectiveContinuumMatrix Λ A_st x r s =
      ∑ i : Λ, ∑ j : Λ, (i.1 r : ℝ) * A_st x i j * (j.1 s : ℝ) := rfl
/-- Pointwise symmetry of `A_st x` implies symmetry of `effectiveContinuumMatrix Λ A_st x`. -/
theorem isSymm_effectiveContinuumMatrix {Λ : Finset ℤᵈ} {A_st : ℝᵈ → Matrix Λ Λ ℝ} {x : ℝᵈ}
    (hSymm : (A_st x).IsSymm) : (effectiveContinuumMatrix Λ A_st x).IsSymm := by
  ext r s; simp only [Matrix.transpose_apply, effectiveContinuumMatrix_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hSymm.apply j i]; ring
/-- Pointwise identity equating the stencil bilinear integrand with `energyIntegrand`. -/
theorem stencilBilinearIntegrand_eq_energyIntegrand (Λ : Finset ℤᵈ) (A_st : ℝᵈ → Matrix Λ Λ ℝ)
    (u v : W1p volume Ω 2) (x : ℝᵈ) :
    (∑ i : Λ, ∑ j : Λ, A_st x i j * stencilWeakDeriv j.1 u x * stencilWeakDeriv i.1 v x) =
      TauCeti.PDE.energyIntegrand (effectiveContinuumMatrix Λ A_st x) 0 0
        (TauCeti.PDE.jetField u x) (TauCeti.PDE.jetField v x) := by
  rw [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply, TauCeti.PDE.jetField_apply,
    TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply]
  simp only [inner_zero_left, zero_mul, add_zero, dotProduct, Matrix.mulVec,
    effectiveContinuumMatrix_apply, stencilWeakDeriv_def]
  have hlhs : (∑ i : Λ, ∑ j : Λ, A_st x i j * (∑ s : Fin d, (j.1 s : ℝ) * W1p.gradient u x s) *
      ∑ r : Fin d, (i.1 r : ℝ) * W1p.gradient v x r) = ∑ i : Λ, ∑ j : Λ, ∑ r : Fin d, ∑ s : Fin d,
      W1p.gradient v x r * (((i.1 r : ℝ) * A_st x i j * (j.1 s : ℝ)) * W1p.gradient u x s) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : (∑ r : Fin d, W1p.gradient v x r * ∑ s : Fin d,
      (∑ i : Λ, ∑ j : Λ, (i.1 r : ℝ) * A_st x i j * (j.1 s : ℝ)) * W1p.gradient u x s) =
      ∑ r : Fin d, ∑ s : Fin d, ∑ i : Λ, ∑ j : Λ,
      W1p.gradient v x r * (((i.1 r : ℝ) * A_st x i j * (j.1 s : ℝ)) * W1p.gradient u x s) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul, Finset.mul_sum]
  exact hlhs.trans <| (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans <|
    Finset.sum_comm.trans <| (Finset.sum_congr rfl fun _ _ ↦
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans hrhs.symm
/-- Weak Dirichlet solution predicate on $W^{1,2}_0(\Omega)$ for the continuum stencil problem. -/
def IsWeakSolutionStencilDirichlet (Λ : Finset ℤᵈ) (A_st : ℝᵈ → Matrix Λ Λ ℝ) (f : Lp ℝ 2 (μΩ Ω))
    (u : W1p0 volume Ω 2) : Prop :=
  ∀ v : W1p0 volume Ω 2, ∫ x in (Ω : Set ℝᵈ), (∑ i : Λ, ∑ j : Λ, A_st x i j *
    stencilWeakDeriv j.1 (u : W1p volume Ω 2) x * stencilWeakDeriv i.1 (v : W1p volume Ω 2) x) =
      ∫ x in (Ω : Set ℝᵈ), f x * W1p.value (v : W1p volume Ω 2) x
@[simp, grind =] theorem isWeakSolutionStencilDirichlet_iff (Λ : Finset ℤᵈ)
    (A_st : ℝᵈ → Matrix Λ Λ ℝ) (f : Lp ℝ 2 (μΩ Ω)) (u : W1p0 volume Ω 2) :
    IsWeakSolutionStencilDirichlet Λ A_st f u ↔ ∀ v : W1p0 volume Ω 2, ∫ x in (Ω : Set ℝᵈ),
      (∑ i : Λ, ∑ j : Λ, A_st x i j * stencilWeakDeriv j.1 (u : W1p volume Ω 2) x *
        stencilWeakDeriv i.1 (v : W1p volume Ω 2) x) =
      ∫ x in (Ω : Set ℝᵈ), f x * W1p.value (v : W1p volume Ω 2) x := Iff.rfl
/-- Weak solutions of the stencil problem coincide with `TauCeti.PDE.IsWeakSolutionDirichlet`. -/
theorem isWeakSolutionStencilDirichlet_iff_isWeakSolutionDirichlet (Λ : Finset ℤᵈ)
    (A_st : ℝᵈ → Matrix Λ Λ ℝ) (f : Lp ℝ 2 (μΩ Ω)) (u : W1p0 volume Ω 2) :
    IsWeakSolutionStencilDirichlet Λ A_st f u ↔
      TauCeti.PDE.IsWeakSolutionDirichlet (effectiveContinuumMatrix Λ A_st) 0 0 f u := by
  rw [isWeakSolutionStencilDirichlet_iff, TauCeti.PDE.isWeakSolutionDirichlet_iff]
  refine forall_congr' fun v ↦ ?_; rw [TauCeti.PDE.energyFormH1_def]
  simp_rw [Pi.zero_apply, stencilBilinearIntegrand_eq_energyIntegrand]
private lemma memLp_top_energyIntegrand_effectiveContinuumMatrix (Λ : Finset ℤᵈ)
    {A_st : ℝᵈ → Matrix Λ Λ ℝ} {C : ℝ} (hC : 0 ≤ C) (hA_meas : AEStronglyMeasurable A_st (μΩ Ω))
    (hA_bdd : ∀ x ∈ (Ω : Set ℝᵈ), ∀ i j : Λ, |A_st x i j| ≤ C) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (effectiveContinuumMatrix Λ A_st x) 0 0) ⊤
      (μΩ Ω) := by
  let Lam : ℝ := ∑ r : Fin d, ∑ s : Fin d, ∑ i : Λ, ∑ j : Λ, |(i.1 r : ℝ)| * C * |(j.1 s : ℝ)|
  have hLam_nn : 0 ≤ Lam := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hcont : Continuous (fun M : Matrix Λ Λ ℝ ↦
      (Matrix.of fun r s : Fin d ↦ ∑ i : Λ, ∑ j : Λ, (i.1 r : ℝ) * M i j * (j.1 s : ℝ))) :=
    continuous_matrix fun _ _ ↦ by fun_prop
  refine TauCeti.PDE.memLp_energyIntegrand_of_bounds (Lam := Lam) (beta := 0) (gamma := 0) hLam_nn
    (hcont.comp_aestronglyMeasurable hA_meas) aestronglyMeasurable_const aestronglyMeasurable_const
    (fun x hx _ _ ↦ ?_) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hop : ‖TauCeti.PDE.matrixBilinearForm (effectiveContinuumMatrix Λ A_st x)‖ ≤ Lam :=
    (TauCeti.PDE.norm_matrixBilinearForm_le_sum_abs _).trans <|
      Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ by
        rw [effectiveContinuumMatrix_apply]; refine (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ ?_))
        rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hA_bdd x hx i j) (abs_nonneg _)) (abs_nonneg _)
  simpa [Real.norm_eq_abs] using
    (TauCeti.PDE.matrixBilinearForm (effectiveContinuumMatrix Λ A_st x)).le_of_opNorm₂_le_of_le
      hop le_rfl le_rfl
/-- Smooth test-function characterization of `IsWeakSolutionStencilDirichlet` for bounded `A_st`. -/
theorem isWeakSolutionStencilDirichlet_iff_forall_testFunction (Λ : Finset ℤᵈ)
    {A_st : ℝᵈ → Matrix Λ Λ ℝ} {C : ℝ} (hC : 0 ≤ C) (hA_meas : AEStronglyMeasurable A_st (μΩ Ω))
    (hA_bdd : ∀ x ∈ (Ω : Set ℝᵈ), ∀ i j : Λ, |A_st x i j| ≤ C) (f : Lp ℝ 2 (μΩ Ω))
    (u : W1p0 volume Ω 2) : IsWeakSolutionStencilDirichlet Λ A_st f u ↔ ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set ℝᵈ), (∑ i : Λ, ∑ j : Λ, A_st x i j *
        stencilWeakDeriv j.1 (u : W1p volume Ω 2) x *
        stencilWeakDeriv i.1 (W1p.ofTestFunctionₗ volume Ω 2 φ) x) =
        ∫ x in (Ω : Set ℝᵈ), f x * φ x := by
  have hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (effectiveContinuumMatrix Λ A_st x)
      ((0 : ℝᵈ → ℝᵈ) x) ((0 : ℝᵈ → ℝ) x)) ⊤ (μΩ Ω) :=
    memLp_top_energyIntegrand_effectiveContinuumMatrix Λ hC hA_meas hA_bdd
  rw [isWeakSolutionStencilDirichlet_iff_isWeakSolutionDirichlet,
    TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction hcoeff]
  refine forall_congr' fun φ ↦ ?_; rw [TauCeti.PDE.energyFormH1_def]
  simp_rw [Pi.zero_apply, stencilBilinearIntegrand_eq_energyIntegrand]
end ContinuumStencil
/-! ### 2. Discrete Sobolev Spaces, Ellipticity, Reversible Walks, and Convergence -/
section DiscreteDirichletTheory
variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℤᵈ" => Fin d → ℤ
local notation "hBdd" => Bornology.IsBounded
/-- Discrete stencil gradient $\nabla_\Lambda^\varepsilon v(k) \in \mathbb{R}^\Lambda$. -/
def discreteStencilGrad (ε : ℝ) (Λ : Finset ℤᵈ) (v : ℤᵈ → ℝ) (k : ℤᵈ) : EuclideanSpace ℝ Λ :=
  WithLp.toLp 2 fun j : Λ ↦ latticeDiffOp ε j.1 v k
theorem discreteStencilGrad_def (ε : ℝ) (Λ : Finset ℤᵈ) (v : ℤᵈ → ℝ) (k : ℤᵈ) :
    discreteStencilGrad ε Λ v k = WithLp.toLp 2 fun j : Λ ↦ latticeDiffOp ε j.1 v k := rfl
@[simp, grind =] theorem discreteStencilGrad_apply (ε : ℝ) (Λ : Finset ℤᵈ) (v : ℤᵈ → ℝ) (k : ℤᵈ)
    (j : Λ) : discreteStencilGrad ε Λ v k j = latticeDiffOp ε j.1 v k := rfl
/-- `discreteH10NormSq` as the scaled sum of squared norms of `discreteStencilGrad`. -/
theorem discreteH10NormSq_eq_sum_norm_discreteStencilGrad_sq (Q : Set ℝᵈ) (Λ : Finset ℤᵈ)
    (hQ : hBdd Q) (ε : ℝ) (hε : 0 < ε) (v : ℤᵈ → ℝ) : discreteH10NormSq Q Λ hQ ε hε v =
      ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQ hε, ‖discreteStencilGrad ε Λ v k‖ ^ 2 := by
  rw [discreteH10NormSq_def]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
/-- Finite-dimensional zero-boundary discrete Sobolev space $W^{1,2}_0(Q_\varepsilon)$. -/
abbrev DiscreteW12Zero (Q : Set ℝᵈ) (hQ : hBdd Q) (ε : ℝ) (hε : 0 < ε) : Type :=
  discreteGridFinset Q hQ hε → ℝ
/-- Dual discrete Sobolev space $W^{-1,2}(Q_\varepsilon) = (W^{1,2}_0(Q_\varepsilon))^*$. -/
abbrev DiscreteHMinus1 (Q : Set ℝᵈ) (hQ : hBdd Q) (ε : ℝ) (hε : 0 < ε) : Type :=
  StrongDual ℝ (DiscreteW12Zero Q hQ ε hε)
/-- Zero-extension linear map from `DiscreteW12Zero` into lattice functions on $\mathbb{Z}^d$. -/
def extendDiscreteW12Zero (Q : Set ℝᵈ) (hQ : hBdd Q) (ε : ℝ) (hε : 0 < ε) :
    DiscreteW12Zero Q hQ ε hε →ₗ[ℝ] (ℤᵈ → ℝ) where
  toFun w k := if hk : k ∈ discreteGridFinset Q hQ hε then w ⟨k, hk⟩ else 0
  map_add' _ _ := by ext k; by_cases hk : k ∈ discreteGridFinset Q hQ hε <;> simp [hk]
  map_smul' _ _ := by ext k; by_cases hk : k ∈ discreteGridFinset Q hQ hε <;> simp [hk]
@[simp, grind =] theorem extendDiscreteW12Zero_apply_mem {Q : Set ℝᵈ} {hQ : hBdd Q} {ε : ℝ}
    {hε : 0 < ε} (w : DiscreteW12Zero Q hQ ε hε) {k : ℤᵈ} (hk : k ∈ discreteGridFinset Q hQ hε) :
    extendDiscreteW12Zero Q hQ ε hε w k = w ⟨k, hk⟩ := by simp [extendDiscreteW12Zero, hk]
@[simp, grind =] theorem extendDiscreteW12Zero_apply_notMem {Q : Set ℝᵈ} {hQ : hBdd Q} {ε : ℝ}
    {hε : 0 < ε} (w : DiscreteW12Zero Q hQ ε hε) {k : ℤᵈ} (hk : k ∉ discreteGridFinset Q hQ hε) :
    extendDiscreteW12Zero Q hQ ε hε w k = 0 := by simp [extendDiscreteW12Zero, hk]
/-- Every zero-extended element of `DiscreteW12Zero Q hQ ε hε` satisfies `IsSupportedOnGrid`. -/
theorem isSupportedOnGrid_extendDiscreteW12Zero (Q : Set ℝᵈ) (hQ : hBdd Q) (ε : ℝ) (hε : 0 < ε)
    (w : DiscreteW12Zero Q hQ ε hε) : IsSupportedOnGrid Q ε (extendDiscreteW12Zero Q hQ ε hε w) :=
  fun _ hk ↦ extendDiscreteW12Zero_apply_notMem w fun hmem ↦ hk (mem_discreteGridFinset.mp hmem)
/-- Scaled $L^2(Q_\varepsilon)$ pairing embedding lattice forcing into `DiscreteHMinus1`. -/
def discreteL2ToHMinus1 (Q : Set ℝᵈ) (hQ : hBdd Q) (ε : ℝ) (hε : 0 < ε) (f : ℤᵈ → ℝ) :
    DiscreteHMinus1 Q hQ ε hε := LinearMap.toContinuousLinearMap
  { toFun := fun v ↦ ε ^ d * ∑ k : discreteGridFinset Q hQ hε, f k.1 * v k
    map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
@[simp, grind =] theorem discreteL2ToHMinus1_apply (Q : Set ℝᵈ) (hQ : hBdd Q) (ε : ℝ) (hε : 0 < ε)
    (f : ℤᵈ → ℝ) (v : DiscreteW12Zero Q hQ ε hε) :
    discreteL2ToHMinus1 Q hQ ε hε f v = ε ^ d * ∑ k : discreteGridFinset Q hQ hε, f k.1 * v k := rfl
/-- `discreteL2ToHMinus1` equals the scaled interior grid sum against `extendDiscreteW12Zero`. -/
theorem discreteL2ToHMinus1_eq_sum_extend (Q : Set ℝᵈ) (hQ : hBdd Q) (ε : ℝ) (hε : 0 < ε)
    (f : ℤᵈ → ℝ) (v : DiscreteW12Zero Q hQ ε hε) : discreteL2ToHMinus1 Q hQ ε hε f v =
      ε ^ d * ∑ k ∈ discreteGridFinset Q hQ hε, f k * extendDiscreteW12Zero Q hQ ε hε v k := by
  rw [discreteL2ToHMinus1_apply, ← Finset.sum_coe_sort (discreteGridFinset Q hQ hε)]
  exact congr_arg (ε ^ d * ·) (Finset.sum_congr rfl fun k _ ↦ by simp [k.2])
/-- Literal vector-representation ellipticity from Section 5.1 (lines 681--691). -/
def IsLiteralVectorElliptic (Q : Set ℝᵈ) (Λ : Finset ℤᵈ) (A_fam : ℝ → ℤᵈ → Matrix Λ Λ ℝ) : Prop :=
  ∃ c₁ > 0, ∃ c₂ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ k ∈ discreteClosure Q Λ ε,
    (∀ i j : Λ, |A_fam ε k i j| ≤ c₁) ∧ ∀ η_coeff : Λ → ℝ,
      c₂ * ‖WithLp.toLp 2 fun r : Fin d ↦ ∑ i : Λ, η_coeff i * (i.1 r : ℝ)‖ ^ 2 ≤
        ∑ i : Λ, ∑ j : Λ, A_fam ε k i j * η_coeff i * η_coeff j
@[simp, grind =] theorem isLiteralVectorElliptic_iff {Q : Set ℝᵈ} {Λ : Finset ℤᵈ}
    {A_fam : ℝ → ℤᵈ → Matrix Λ Λ ℝ} : IsLiteralVectorElliptic Q Λ A_fam ↔ ∃ c₁ > 0, ∃ c₂ > 0,
      ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ k ∈ discreteClosure Q Λ ε,
        (∀ i j : Λ, |A_fam ε k i j| ≤ c₁) ∧ ∀ η_coeff : Λ → ℝ,
          c₂ * ‖WithLp.toLp 2 fun r : Fin d ↦ ∑ i : Λ, η_coeff i * (i.1 r : ℝ)‖ ^ 2 ≤
            ∑ i : Λ, ∑ j : Λ, A_fam ε k i j * η_coeff i * η_coeff j := Iff.rfl
/-- Operator-level discrete uniform ellipticity (Kozlov 1987; Piatnitski--Remy 2001, Def. 1.2). -/
def IsUniformlyEllipticDiscrete (Q : Set ℝᵈ) (hQ : hBdd Q) (Λ : Finset ℤᵈ)
    (A_fam : ℝ → ℤᵈ → Matrix Λ Λ ℝ) : Prop :=
  ∃ c₁ > 0, ∃ c₂ > 0, ∃ ε₀ > 0, ∀ ε : ℝ, ∀ (hε : 0 < ε), ε < ε₀ → ε ≤ 1 →
    (∀ k ∈ discreteClosure Q Λ ε, ∀ i j : Λ, |A_fam ε k i j| ≤ c₁) ∧
      ∀ v : ℤᵈ → ℝ, IsSupportedOnGrid Q ε v → c₂ * discreteH10NormSq Q Λ hQ ε hε v ≤
        ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQ hε,
          ∑ i : Λ, ∑ j : Λ, A_fam ε k i j * latticeDiffOp ε j.1 v k * latticeDiffOp ε i.1 v k
@[simp, grind =] theorem isUniformlyEllipticDiscrete_iff {Q : Set ℝᵈ} {hQ : hBdd Q}
    {Λ : Finset ℤᵈ} {A_fam : ℝ → ℤᵈ → Matrix Λ Λ ℝ} : IsUniformlyEllipticDiscrete Q hQ Λ A_fam ↔
      ∃ c₁ > 0, ∃ c₂ > 0, ∃ ε₀ > 0, ∀ ε : ℝ, ∀ (hε : 0 < ε), ε < ε₀ → ε ≤ 1 →
        (∀ k ∈ discreteClosure Q Λ ε, ∀ i j : Λ, |A_fam ε k i j| ≤ c₁) ∧ ∀ v : ℤᵈ → ℝ,
          IsSupportedOnGrid Q ε v → c₂ * discreteH10NormSq Q Λ hQ ε hε v ≤
            ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQ hε,
              ∑ i : Λ, ∑ j : Λ, A_fam ε k i j * latticeDiffOp ε j.1 v k *
                latticeDiffOp ε i.1 v k := Iff.rfl
/-- Reversible nearest-neighbor-elliptic random-walk transition kernel on $\mathbb{Z}^d$. -/
def IsReversibleEllipticWalk (Λ : Finset ℤᵈ) (hΛ_basis : ContainsCoordBasis Λ) (δ : ℝ)
    (p : ℤᵈ → Λ → ℝ) : Prop := ((∀ k (i : Λ), 0 ≤ p k i) ∧ ∀ k, ∑ i : Λ, p k i = 1) ∧
  (0 < δ ∧ ∀ k (r : Fin d),
    δ ≤ p k ⟨Pi.single r 1, (hΛ_basis r).1⟩ ∧ δ ≤ p k ⟨Pi.single r (-1), (hΛ_basis r).2⟩) ∧
  ∀ k (i : Λ) (hi : -i.1 ∈ Λ), p k i = p (k + i.1) ⟨-i.1, hi⟩
@[simp, grind =] theorem isReversibleEllipticWalk_iff {Λ : Finset ℤᵈ}
    {hΛ_basis : ContainsCoordBasis Λ} {δ : ℝ} {p : ℤᵈ → Λ → ℝ} :
    IsReversibleEllipticWalk Λ hΛ_basis δ p ↔
      ((∀ k (i : Λ), 0 ≤ p k i) ∧ ∀ k, ∑ i : Λ, p k i = 1) ∧ (0 < δ ∧ ∀ k (r : Fin d),
        δ ≤ p k ⟨Pi.single r 1, (hΛ_basis r).1⟩ ∧ δ ≤ p k ⟨Pi.single r (-1), (hΛ_basis r).2⟩) ∧
      ∀ k (i : Λ) (hi : -i.1 ∈ Λ), p k i = p (k + i.1) ⟨-i.1, hi⟩ := Iff.rfl
/-- Halved diagonal walk conductivity matrix $a_{ij}(y) = \frac{1}{2} p_y(z_i) \delta_{ij}$. -/
def randomWalkMatrix (Λ : Finset ℤᵈ) (p : ℤᵈ → Λ → ℝ) (y : ℤᵈ) : Matrix Λ Λ ℝ :=
  Matrix.of fun i j : Λ ↦ if i = j ∧ i.1 ≠ 0 then (1 / 2 : ℝ) * p y i else 0
theorem randomWalkMatrix_def (Λ : Finset ℤᵈ) (p : ℤᵈ → Λ → ℝ) (y : ℤᵈ) : randomWalkMatrix Λ p y =
    Matrix.of fun i j : Λ ↦ if i = j ∧ i.1 ≠ 0 then (1 / 2 : ℝ) * p y i else 0 := rfl
@[simp, grind =] theorem randomWalkMatrix_apply (Λ : Finset ℤᵈ) (p : ℤᵈ → Λ → ℝ) (y : ℤᵈ)
    (i j : Λ) : randomWalkMatrix Λ p y i j =
      if i = j ∧ i.1 ≠ 0 then (1 / 2 : ℝ) * p y i else 0 := rfl
/-- Unhalved diagonal walk matrix $a_{ij}(y) = p_y(z_i) \delta_{ij}$ (lines 783--784). -/
def unhalvedRandomWalkMatrix (Λ : Finset ℤᵈ) (p : ℤᵈ → Λ → ℝ) (y : ℤᵈ) : Matrix Λ Λ ℝ :=
  Matrix.of fun i j : Λ ↦ if i = j ∧ i.1 ≠ 0 then p y i else 0
theorem unhalvedRandomWalkMatrix_def (Λ : Finset ℤᵈ) (p : ℤᵈ → Λ → ℝ) (y : ℤᵈ) :
    unhalvedRandomWalkMatrix Λ p y =
      Matrix.of fun i j : Λ ↦ if i = j ∧ i.1 ≠ 0 then p y i else 0 := rfl
@[simp, grind =] theorem unhalvedRandomWalkMatrix_apply (Λ : Finset ℤᵈ) (p : ℤᵈ → Λ → ℝ) (y : ℤᵈ)
    (i j : Λ) : unhalvedRandomWalkMatrix Λ p y i j = if i = j ∧ i.1 ≠ 0 then p y i else 0 := rfl
/-- Reversible random-walk identity for `discreteDivOp` with `randomWalkMatrix`. -/
theorem discreteDivOp_randomWalkMatrix_eq {ε : ℝ} (hε : ε ≠ 0) {Λ : Finset ℤᵈ}
    (hΛ : IsSymmetricStencil Λ) (p : ℤᵈ → Λ → ℝ) (hp_sum : ∀ k, ∑ i : Λ, p k i = 1)
    (hp_symm : ∀ (k : ℤᵈ) (i : Λ) (hi : -i.1 ∈ Λ), p k i = p (k + i.1) ⟨-i.1, hi⟩) (u : ℤᵈ → ℝ)
    (k : ℤᵈ) : discreteDivOp ε Λ (randomWalkMatrix Λ p) u k =
      (u k - ∑ i : Λ, p k i * u (k + i.1)) / ε ^ 2 :=
  EllipticHomogenization.discreteDivOp_eq_randomWalk hε hΛ p hp_sum hp_symm u k
/-- Equivalence between `\label{eq_pe}` and `discreteDivOp ε Λ (randomWalkMatrix Λ p) u k = f k`. -/
theorem randomWalkMeanValue_eq_iff_discreteDivOp {ε : ℝ} (hε : ε ≠ 0) {Λ : Finset ℤᵈ}
    (hΛ : IsSymmetricStencil Λ) (p : ℤᵈ → Λ → ℝ) (hp_sum : ∀ k, ∑ i : Λ, p k i = 1)
    (hp_symm : ∀ (k : ℤᵈ) (i : Λ) (hi : -i.1 ∈ Λ), p k i = p (k + i.1) ⟨-i.1, hi⟩) (u f : ℤᵈ → ℝ)
    (k : ℤᵈ) : u k - ∑ i : Λ, p k i * u (k + i.1) = ε ^ 2 * f k ↔
      discreteDivOp ε Λ (randomWalkMatrix Λ p) u k = f k := by
  rw [discreteDivOp_randomWalkMatrix_eq hε hΛ p hp_sum hp_symm u k,
    div_eq_iff (pow_ne_zero 2 hε), mul_comm]
/-- Scale-uniform reversible walks induce `IsUniformlyEllipticDiscrete` via `randomWalkMatrix`. -/
theorem isUniformlyEllipticDiscrete_randomWalkMatrix (Q : Set ℝᵈ) (hQ : hBdd Q) {Λ : Finset ℤᵈ}
    (hΛ_symm : IsSymmetricStencil Λ) (hΛ_basis : ContainsCoordBasis Λ) {δ : ℝ}
    {p_fam : ℝ → ℤᵈ → Λ → ℝ} (hp : ∀ ε > 0, IsReversibleEllipticWalk Λ hΛ_basis δ (p_fam ε)) :
    IsUniformlyEllipticDiscrete Q hQ Λ (fun ε ↦ randomWalkMatrix Λ (p_fam ε)) := by
  have hδ : 0 < δ := (hp 1 one_pos).2.1.1
  let M : ℝ := 1 + ∑ i : Λ, ((∑ r : Fin d, (i.1 r).natAbs : ℕ) : ℝ) ^ 2
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨1 / 2, by norm_num, (δ / 2) / M, div_pos (half_pos hδ) hM_pos, 1, one_pos,
    fun ε hε _ _ ↦ ⟨fun k _ i j ↦ ?_, ?_⟩⟩
  · have hpε := hp ε hε; dsimp only; rw [randomWalkMatrix_apply]; split_ifs with hij
    · have hle1 := (Finset.single_le_sum (fun l _ ↦ hpε.1.1 k l) (Finset.mem_univ i)).trans_eq
        (hpε.1.2 k)
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (hpε.1.1 k i))]; linarith
    · norm_num
  · have hpε := hp ε hε
    refine (EllipticHomogenization.discreteEnergy_coercive_of_nearestNeighbor hQ hΛ_symm hΛ_basis hε
      (c₂' := δ / 2) (half_pos hδ) fun k η ↦ ?_).2
    have hdiag (i : Λ) : (∑ j : Λ, randomWalkMatrix Λ (p_fam ε) k i j * η j * η i) =
        (if i.1 ≠ 0 then (1 / 2 : ℝ) * p_fam ε k i else 0) * (η i) ^ 2 := by
      rw [Finset.sum_eq_single i]
      · by_cases hi0 : i.1 = 0 <;> simp [randomWalkMatrix_apply, hi0, sq]; ring
      · exact fun _ _ hji ↦ by simp [randomWalkMatrix_apply, hji.symm]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    simp_rw [hdiag]; let emb : (Fin d ⊕ Fin d) ↪ Λ :=
      ⟨Sum.elim (fun r ↦ ⟨Pi.single r 1, (hΛ_basis r).1⟩)
        (fun r ↦ ⟨Pi.single r (-1), (hΛ_basis r).2⟩), by
        rintro (r | r) (s | s) h <;> dsimp only [Sum.elim_inl, Sum.elim_inr] at h
        · congr; by_contra hrs
          simpa [Pi.single_eq_of_ne hrs] using congr_fun (congr_arg Subtype.val h) r
        · exfalso; have hc := congr_fun (congr_arg Subtype.val h) r
          by_cases hrs : r = s
          · subst hrs; simp at hc
          · simp [hrs] at hc
        · exfalso; have hc := congr_fun (congr_arg Subtype.val h) r
          by_cases hrs : r = s
          · subst hrs; simp at hc
          · simp [hrs] at hc
        · congr; by_contra hrs
          simpa [Pi.single_eq_of_ne hrs] using congr_fun (congr_arg Subtype.val h) r⟩
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i : Λ ↦ (if i.1 ≠ 0 then (1 / 2 : ℝ) * p_fam ε k i else 0) * (η i) ^ 2)
      (Finset.subset_univ (Finset.univ.map emb)) fun i _ _ ↦ mul_nonneg
        (by split_ifs <;> [exact mul_nonneg (by norm_num) (hpε.1.1 k i); norm_num]) (sq_nonneg _)
    rw [Finset.sum_map, Fintype.sum_sum_type] at hsub
    refine le_trans ?_ hsub; rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hemb_inl (r : Fin d) : emb (Sum.inl r) = ⟨Pi.single r 1, (hΛ_basis r).1⟩ := rfl
    have hemb_inr (r : Fin d) : emb (Sum.inr r) = ⟨Pi.single r (-1), (hΛ_basis r).2⟩ := rfl
    refine add_le_add (Finset.sum_le_sum fun r _ ↦ ?_) (Finset.sum_le_sum fun r _ ↦ ?_)
    · have hne : (Pi.single r (1 : ℤ) : ℤᵈ) ≠ 0 := fun h ↦ by simpa using congr_fun h r
      rw [hemb_inl r]; dsimp only; split_ifs
      exact mul_le_mul_of_nonneg_right (by linarith [(hpε.2.1.2 k r).1]) (sq_nonneg _)
    · have hne : (Pi.single r (-1 : ℤ) : ℤᵈ) ≠ 0 := fun h ↦ by simpa using congr_fun h r
      rw [hemb_inr r]; dsimp only; split_ifs
      exact mul_le_mul_of_nonneg_right (by linarith [(hpε.2.1.2 k r).2]) (sq_nonneg _)
/-- Scale-uniform discrete Dirichlet solvability and $W^{1,2}_0 \le C \, L^2$ estimates. -/
theorem existsUnique_and_uniformBound_of_isUniformlyEllipticDiscrete [NeZero d] {Q : Set ℝᵈ}
    {R : ℝ} (hR : 0 < R) (hQ_ball : Q ⊆ Metric.ball 0 R) (hQ : hBdd Q) {Λ : Finset ℤᵈ}
    (hΛ_symm : IsSymmetricStencil Λ) (hΛ_basis : ContainsCoordBasis Λ)
    {A_fam : ℝ → ℤᵈ → Matrix Λ Λ ℝ} (hEll : IsUniformlyEllipticDiscrete Q hQ Λ A_fam) :
    ∃ ε₁ > 0, ∃ C > 0, ∀ ε : ℝ, ∀ (hε : 0 < ε), ε < ε₁ → ∀ f : ℤᵈ → ℝ,
      (∃! u : ℤᵈ → ℝ, IsSupportedOnGrid Q ε u ∧
        ∀ k ∈ discreteGrid Q ε, discreteDivOp ε Λ (A_fam ε) u k = f k) ∧
      ∀ u : ℤᵈ → ℝ, IsSupportedOnGrid Q ε u →
        (∀ k ∈ discreteGrid Q ε, discreteDivOp ε Λ (A_fam ε) u k = f k) →
        discreteH10NormSq Q Λ hQ ε hε u ≤ C ^ 2 * discreteL2NormSq Q hQ ε hε f ∧
          Real.sqrt (discreteH10NormSq Q Λ hQ ε hε u) ≤
            C * Real.sqrt (discreteL2NormSq Q hQ ε hε f) := by
  obtain ⟨c₁, _, c₂, hc₂, ε₀, hε₀, hell⟩ := hEll
  let C : ℝ := (2 * R + 1) / c₂; have hC : 0 < C := div_pos (by positivity) hc₂
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, C, hC, fun ε hε hε_lt f ↦ ?_⟩
  have hε1 : ε ≤ 1 := (hε_lt.trans_le (min_le_right _ _)).le
  have hcoerc := (hell ε hε (hε_lt.trans_le (min_le_left _ _)) hε1).2
  obtain ⟨_, _, hdir⟩ := existsUnique_discreteDirichlet hR hQ_ball hQ hΛ_symm hΛ_basis hε hε1 hc₂
    hcoerc; refine ⟨(hdir f).1, fun u hu heq ↦ ?_⟩
  let H := discreteH10NormSq Q Λ hQ ε hε u; let F := discreteL2NormSq Q hQ ε hε f
  have hH_nn : 0 ≤ H := mul_nonneg (pow_nonneg hε.le d)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hF_nn : 0 ≤ F := mul_nonneg (pow_nonneg hε.le d) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq_bound : H ≤ C ^ 2 * F := by
    by_cases hH0 : H = 0; · rw [hH0]; exact mul_nonneg (sq_nonneg C) hF_nn
    have hH_pos : 0 < H := lt_of_le_of_ne hH_nn (Ne.symm hH0)
    have hpair : c₂ * H ≤ ε ^ d * ∑ k ∈ discreteGridFinset Q hQ hε, f k * u k :=
      (hcoerc u hu).trans <| by
        rw [← sum_discreteDivOp_mul_eq hΛ_symm hQ hε (A_fam ε) u hu]
        exact le_of_eq (congr_arg (ε ^ d * ·) (Finset.sum_congr rfl fun k hk ↦ by
          rw [heq k (mem_discreteGridFinset.mp hk)]))
    have hcs : (ε ^ d * ∑ k ∈ discreteGridFinset Q hQ hε, f k * u k) ^ 2 ≤
        F * discreteL2NormSq Q hQ ε hε u := by
      dsimp only [F]; rw [discreteL2NormSq_def, discreteL2NormSq_def, mul_pow]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ f u)
        (sq_nonneg _)).trans_eq (by ring)
    have hsq := (pow_le_pow_left₀ (mul_nonneg hc₂.le hH_nn) hpair 2).trans <| hcs.trans <|
      mul_le_mul_of_nonneg_left
        (discreteL2NormSq_le_mul_discreteH10NormSq hR hQ_ball hQ hΛ_symm hΛ_basis hε hε1 hu) hF_nn
    have hcancel : c₂ ^ 2 * H ≤ (2 * R + 1) ^ 2 * F :=
      le_of_mul_le_mul_right (by linarith [show c₂ ^ 2 * H * H = (c₂ * H) ^ 2 by ring]) hH_pos
    dsimp only [C]; rw [div_pow, div_mul_eq_mul_div]
    exact (le_div_iff₀ (pow_pos hc₂ 2)).mpr (by linarith)
  refine ⟨hsq_bound, (Real.sqrt_le_sqrt hsq_bound).trans_eq ?_⟩
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le]
/-- Weak $L^2(Q)$ convergence of `meshExtend ε (u_fam ε)` to `u₀` as $\varepsilon \to 0^+$. -/
def WeaklyConvergesMeshL2 (Q : Set ℝᵈ) (u_fam : ℝ → ℤᵈ → ℝ) (u₀ : ℝᵈ → ℝ) : Prop :=
  ∀ g : ℝᵈ → ℝ, MemLp g 2 (volume.restrict Q) →
    Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (u_fam ε) x * g x) (𝓝[>] 0) (𝓝 (∫ x in Q, u₀ x * g x))
@[simp, grind =] theorem weaklyConvergesMeshL2_iff {Q : Set ℝᵈ} {u_fam : ℝ → ℤᵈ → ℝ}
    {u₀ : ℝᵈ → ℝ} : WeaklyConvergesMeshL2 Q u_fam u₀ ↔ ∀ g : ℝᵈ → ℝ,
      MemLp g 2 (volume.restrict Q) → Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (u_fam ε) x * g x)
        (𝓝[>] 0) (𝓝 (∫ x in Q, u₀ x * g x)) := Iff.rfl
/-- Kozlov's distributional / $W^{-1,2}(Q)$ weak partial-derivative convergence (Kozlov 1987). -/
theorem kozlov_weak_partialDeriv_distributional {Q : Set ℝᵈ} (hQ : IsOpen Q)
    {u_fam : ℝ → ℤᵈ → ℝ} (u₀ : Lp ℝ 2 (volume.restrict Q))
    (hweak : WeaklyConvergesMeshL2 Q u_fam u₀) (φ : 𝓓(⟨Q, hQ⟩, ℝ)) (r : Fin d) :
    Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε)) x * φ x)
      (𝓝[>] 0) (𝓝 (-∫ x in Q, u₀ x * fderiv ℝ (φ : ℝᵈ → ℝ) x (EuclideanSpace.single r 1))) :=
  EllipticHomogenization.tendsto_integral_meshExtend_latticeDiffOp_testFunction hQ hweak φ r
/-- Kozlov's weak-$L^2(Q)$ partial-derivative convergence theorem (Kozlov 1987, p. 355). -/
theorem kozlov_weak_partialDeriv_L2 {Q : Set ℝᵈ} (hQ_open : IsOpen Q) (hQ_bdd : hBdd Q)
    {Λ : Finset ℤᵈ} (hΛ_symm : IsSymmetricStencil Λ) (hΛ_basis : ContainsCoordBasis Λ)
    {u_fam : ℝ → ℤᵈ → ℝ} (hu_supp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSupportedOnGrid Q ε (u_fam ε))
    (hu_bdd : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε),
      discreteH10NormSq Q Λ hQ_bdd ε hε (u_fam ε) ≤ M) (u₀ : W1p0 volume ⟨Q, hQ_open⟩ 2)
    (hweak : WeaklyConvergesMeshL2 Q u_fam (W1p.value (u₀ : W1p volume ⟨Q, hQ_open⟩ 2)))
    (r : Fin d) : WeaklyConvergesMeshL2 Q (fun ε ↦ latticeDiffOp ε (Pi.single r 1) (u_fam ε))
      (fun x ↦ W1p.gradient (u₀ : W1p volume ⟨Q, hQ_open⟩ 2) x r) := by
  intro g hg; obtain ⟨M, hM_ev⟩ := hu_bdd
  refine EllipticHomogenization.tendsto_integral_meshExtend_latticeDiffOp_w1p0 hQ_open u₀ hweak r
    ⟨Real.sqrt M, ?_⟩ hg
  filter_upwards [self_mem_nhdsWithin, hu_supp, hM_ev] with ε hε hsupp hle
  exact (EllipticHomogenization.eLpNorm_meshExtend_latticeDiffOp_le hQ_bdd hΛ_symm hε hsupp
    (hΛ_basis r).1).trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hle hε)))
end DiscreteDirichletTheory
/-! ### 3. Counterexamples and Planar Domain Witness -/
section CounterexamplesAndWitness
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Λ₁" => nearestNeighborStencil 1
local notation "Λ₂" => nearestNeighborStencil 2
private def posStep1D : Λ₁ := ⟨Pi.single 0 1, (containsCoordBasis_nearestNeighborStencil 1 0).1⟩
private def negStep1D : Λ₁ := ⟨Pi.single 0 (-1), (containsCoordBasis_nearestNeighborStencil 1 0).2⟩
private lemma posStep1D_ne_negStep1D : posStep1D ≠ negStep1D := fun h ↦ by
  simpa [posStep1D, negStep1D] using congr_fun (congr_arg Subtype.val h) 0
private lemma sum_nearestNeighborStencil_one (F : Λ₁ → ℝ) :
    (∑ i : Λ₁, F i) = F posStep1D + F negStep1D := by
  have huniv : (Finset.univ : Finset Λ₁) = {posStep1D, negStep1D} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases mem_nearestNeighborStencil.mp i.2 with ⟨r, hr | hr⟩ <;> rw [Subsingleton.elim r 0] at hr
      <;> [exact Or.inl (Subtype.ext hr); exact Or.inr (Subtype.ext hr)]
  rw [huniv, Finset.sum_pair posStep1D_ne_negStep1D]
/-- On $d = 1$, `unhalvedRandomWalkMatrix` doubles the walk Laplacian and fails `\label{eq_pe}`. -/
theorem unhalvedRandomWalkMatrix_ne_randomWalk_dim_one :
    let p : (Fin 1 → ℤ) → Λ₁ → ℝ := fun _ _ ↦ 1 / 2; let u : (Fin 1 → ℤ) → ℝ := Set.indicator {0} 1
    IsReversibleEllipticWalk Λ₁ (containsCoordBasis_nearestNeighborStencil 1) (1 / 2) p ∧
      discreteDivOp (1 / 2) Λ₁ (unhalvedRandomWalkMatrix Λ₁ p) u 0 =
        2 * ((u 0 - ∑ i : Λ₁, p 0 i * u (0 + i.1)) / (1 / 2 : ℝ) ^ 2) ∧
      discreteDivOp (1 / 2) Λ₁ (unhalvedRandomWalkMatrix Λ₁ p) u 0 ≠
        (u 0 - ∑ i : Λ₁, p 0 i * u (0 + i.1)) / (1 / 2 : ℝ) ^ 2 := by
  intro p u
  have hrev : IsReversibleEllipticWalk Λ₁ (containsCoordBasis_nearestNeighborStencil 1) (1 / 2) p :=
    ⟨⟨fun _ _ ↦ by norm_num [p], fun _ ↦ by rw [sum_nearestNeighborStencil_one]; norm_num [p]⟩,
      ⟨by norm_num, fun _ _ ↦ ⟨by norm_num [p], by norm_num [p]⟩⟩, fun _ _ _ ↦ rfl⟩
  have hdouble : discreteDivOp (1 / 2) Λ₁ (unhalvedRandomWalkMatrix Λ₁ p) u 0 =
      2 * discreteDivOp (1 / 2) Λ₁ (randomWalkMatrix Λ₁ p) u 0 := by
    simp only [discreteDivOp_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfun : (fun y ↦ ∑ j : Λ₁, unhalvedRandomWalkMatrix Λ₁ p y i j *
        latticeDiffOp (1 / 2) j.1 u y) = (2 : ℝ) • fun y ↦
          ∑ j : Λ₁, randomWalkMatrix Λ₁ p y i j * latticeDiffOp (1 / 2) j.1 u y := by
      ext y; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, unhalvedRandomWalkMatrix_apply,
        randomWalkMatrix_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hfun, latticeDiffOp_smul]
  rw [hdouble, discreteDivOp_randomWalkMatrix_eq (by norm_num)
    (isSymmetricStencil_nearestNeighborStencil 1) p hrev.1.2 hrev.2.2 u 0]
  have hrhs : (u 0 - ∑ i : Λ₁, p 0 i * u (0 + i.1)) / (1 / 2 : ℝ) ^ 2 = 4 := by
    have hup : u (0 + posStep1D.1) = 0 := Set.indicator_of_notMem (by
      rw [Set.mem_singleton_iff]; intro h; simpa [posStep1D] using congr_fun h 0) _
    have hun : u (0 + negStep1D.1) = 0 := Set.indicator_of_notMem (by
      rw [Set.mem_singleton_iff]; intro h; simpa [negStep1D] using congr_fun h 0) _
    rw [sum_nearestNeighborStencil_one, show u 0 = 1 by simp [u], hup, hun]; norm_num [p]
  refine ⟨hrev, rfl, ?_⟩; rw [hrhs]; norm_num
/-- Six-point symmetric planar stencil $\{\pm e_0, \pm e_1, (1, 1), (-1, -1)\}$. -/
def mooreDiagStencil2D : Finset (Fin 2 → ℤ) := Λ₂ ∪ {![(1 : ℤ), 1], ![(-1 : ℤ), -1]}
theorem mooreDiagStencil2D_def : mooreDiagStencil2D = Λ₂ ∪ {![(1 : ℤ), 1], ![(-1 : ℤ), -1]} := rfl
/-- `mooreDiagStencil2D` is symmetric under negation. -/
theorem isSymmetricStencil_mooreDiagStencil2D : IsSymmetricStencil mooreDiagStencil2D := fun z hz ↦
  (Finset.mem_union.mp hz).elim
    (fun hnn ↦ Finset.mem_union_left _ (isSymmetricStencil_nearestNeighborStencil 2 z hnn))
    fun hdiag ↦ Finset.mem_union_right _ <| by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdiag ⊢
      rcases hdiag with rfl | rfl <;> [right; left] <;> { ext r; fin_cases r <;> rfl }
/-- `mooreDiagStencil2D` contains all signed planar coordinate basis vectors. -/
theorem containsCoordBasis_mooreDiagStencil2D : ContainsCoordBasis mooreDiagStencil2D := fun r ↦
  ⟨Finset.mem_union_left _ (containsCoordBasis_nearestNeighborStencil 2 r).1,
    Finset.mem_union_left _ (containsCoordBasis_nearestNeighborStencil 2 r).2⟩
/-- Standard planar $4$-neighbor walk on `mooreDiagStencil2D` with $0$ weight on $\pm(1, 1)$. -/
def fourNeighborWalkWeights (_k : Fin 2 → ℤ) (i : mooreDiagStencil2D) : ℝ :=
  if i.1 ∈ Λ₂ then 1 / 4 else 0
theorem fourNeighborWalkWeights_def (k : Fin 2 → ℤ) (i : mooreDiagStencil2D) :
    fourNeighborWalkWeights k i = if i.1 ∈ Λ₂ then 1 / 4 else 0 := rfl
/-- On $d = 2$ and $Q = B(0, 1)$, `fourNeighborWalkWeights` on `mooreDiagStencil2D` satisfies
`\label{prop1}` and `IsUniformlyEllipticDiscrete`, yet fails `IsLiteralVectorElliptic`. -/
theorem not_isLiteralVectorElliptic_moore_fourNeighborWalk :
    let Q := Metric.ball (0 : E2) 1; let hQ := Metric.isBounded_ball (x := (0 : E2)) (r := 1)
    let M2 := mooreDiagStencil2D; let w4 := fourNeighborWalkWeights
    IsSymmetricStencil M2 ∧ ContainsCoordBasis M2 ∧ (0 : Fin 2 → ℤ) ∉ M2 ∧
      IsReversibleEllipticWalk M2 containsCoordBasis_mooreDiagStencil2D (1 / 4) w4 ∧
      IsUniformlyEllipticDiscrete Q hQ M2 (fun _ ↦ randomWalkMatrix M2 w4) ∧
      ¬ IsLiteralVectorElliptic Q M2 (fun _ ↦ randomWalkMatrix M2 w4) ∧
      ¬ IsLiteralVectorElliptic Q M2 (fun _ ↦ unhalvedRandomWalkMatrix M2 w4) := by
  intro Q hQ M2 w4; have hcard : (Λ₂).card = 4 := by
    have heq : Λ₂ = {Pi.single 0 1, Pi.single 0 (-1), Pi.single 1 1, Pi.single 1 (-1)} := by
      ext z; simp only [mem_nearestNeighborStencil, Fin.exists_fin_two, Finset.mem_insert,
        Finset.mem_singleton]; tauto
    rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · intro h; rw [Finset.mem_singleton] at h; simpa using congr_fun h 1
    · intro h; rcases Finset.mem_insert.mp h with h | h <;>
        [skip; rw [Finset.mem_singleton] at h] <;> simpa using congr_fun h 0
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h <;> simpa using congr_fun h 0
  have h0_not : (0 : Fin 2 → ℤ) ∉ M2 := fun hmem ↦ (Finset.mem_union.mp hmem).elim
    (fun hnn ↦ by rcases mem_nearestNeighborStencil.mp hnn with ⟨r, h | h⟩ <;>
      simpa using congr_fun h r)
    (fun hd ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with h | h <;>
      simpa using congr_fun h 0)
  have hrev : IsReversibleEllipticWalk M2 containsCoordBasis_mooreDiagStencil2D (1 / 4) w4 := by
    refine ⟨⟨fun _ _ ↦ by dsimp only [w4, fourNeighborWalkWeights]; split_ifs <;> norm_num,
      fun _ ↦ ?_⟩, ⟨by norm_num, fun _ r ↦ ⟨by simp [w4, fourNeighborWalkWeights,
        (containsCoordBasis_nearestNeighborStencil 2 r).1], by simp [w4, fourNeighborWalkWeights,
        (containsCoordBasis_nearestNeighborStencil 2 r).2]⟩⟩, fun _ i _ ↦ ?_⟩
    · dsimp only [w4, fourNeighborWalkWeights]
      rw [Finset.sum_coe_sort M2 (fun z ↦ if z ∈ Λ₂ then (1 / 4 : ℝ) else 0), ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, show M2 ∩ Λ₂ = Λ₂ from Finset.inter_eq_right.mpr
          (by rw [show M2 = _ from mooreDiagStencil2D_def]; exact Finset.subset_union_left),
        Finset.sum_const, hcard]; norm_num
    · dsimp only [w4, fourNeighborWalkWeights]
      have hiff : i.1 ∈ Λ₂ ↔ -i.1 ∈ Λ₂ := ⟨isSymmetricStencil_nearestNeighborStencil 2 i.1,
        fun h ↦ by simpa using isSymmetricStencil_nearestNeighborStencil 2 (-i.1) h⟩
      by_cases h1 : i.1 ∈ Λ₂ <;> [simp [h1, hiff.mp h1]; simp [h1, mt hiff.mpr h1]]
  have hunif := isUniformlyEllipticDiscrete_randomWalkMatrix Q hQ
    isSymmetricStencil_mooreDiagStencil2D containsCoordBasis_mooreDiagStencil2D (fun _ _ ↦ hrev)
  have hnot_lit (α : ℝ) : ¬ IsLiteralVectorElliptic Q M2 (fun _ y ↦
      Matrix.of fun i j : M2 ↦ if i = j ∧ i.1 ≠ 0 then α * w4 y i else 0) := by
    rintro ⟨_, _, c₂, hc₂, ε₀, hε₀, hlit⟩; let ε := min (ε₀ / 2) (1 / 2)
    have hε_mem : ε ∈ Set.Ioo 0 ε₀ :=
      ⟨lt_min (half_pos hε₀) (by norm_num), (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩
    let idiag : M2 := ⟨![(1 : ℤ), 1], Finset.mem_union_right _ (by simp)⟩
    have hidiag_not_nn : idiag.1 ∉ Λ₂ := fun hnn ↦ by
      rcases mem_nearestNeighborStencil.mp hnn with ⟨r, h | h⟩ <;> fin_cases r <;>
        [have := congr_fun h 1; have := congr_fun h 0; have := congr_fun h 1;
          have := congr_fun h 0] <;> simp [idiag] at this
    let η : M2 → ℝ := fun i ↦ if i = idiag then 1 else 0
    have hineq := (hlit ε hε_mem 0 (Or.inl (by simp [Q]))).2 η
    have hs (r : Fin 2) : (∑ i : M2, η i * (i.1 r : ℝ)) = 1 := by
      rw [Finset.sum_eq_single idiag]; · fin_cases r <;> simp [η, idiag]
      · exact fun _ _ hi ↦ by simp [η, hi]
      · exact fun h ↦ absurd (Finset.mem_univ idiag) h
    have hlhs : ‖WithLp.toLp 2 fun r : Fin 2 ↦ ∑ i : M2, η i * (i.1 r : ℝ)‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.toLp_apply, PiLp.toLp_apply, hs 0, hs 1]
      norm_num
    have hrhs : (∑ i : M2, ∑ j : M2, (Matrix.of fun i' j' : M2 ↦
        if i' = j' ∧ i'.1 ≠ 0 then α * w4 0 i' else 0) i j * η i * η j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [Matrix.of_apply]; by_cases hi : i = idiag
        · subst hi; simp [η, w4, fourNeighborWalkWeights, hidiag_not_nn]
        · simp [η, hi]
    rw [hlhs, hrhs] at hineq; linarith
  refine ⟨isSymmetricStencil_mooreDiagStencil2D, containsCoordBasis_mooreDiagStencil2D, h0_not,
    hrev, hunif, hnot_lit (1 / 2), ?_⟩
  simpa [unhalvedRandomWalkMatrix_def, one_mul] using hnot_lit 1
/-- Constant symmetric $1$D leapfrog matrix on `nearestNeighborStencil 1` coupling $k \pm 2$. -/
def leapfrogMatrix1D : Matrix Λ₁ Λ₁ ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
theorem leapfrogMatrix1D_def :
    leapfrogMatrix1D = Matrix.of fun i j ↦ if i = j then (1 : ℝ) else -1 := rfl
@[simp, grind =] theorem leapfrogMatrix1D_apply (i j : Λ₁) :
    leapfrogMatrix1D i j = if i = j then 1 else -1 := rfl
private def leapfrogMode (M : ℕ) (k : Fin 1 → ℤ) : ℝ :=
  if k 0 % 2 = 0 ∧ |k 0| < 2 * (M : ℤ) then 1 - (k 0 : ℝ) ^ 2 / (2 * (M : ℝ)) ^ 2 else 0
private lemma discreteDivOp_leapfrogMatrix1D_eq {ε : ℝ} (hε : ε ≠ 0) (u : (Fin 1 → ℤ) → ℝ)
    (k : Fin 1 → ℤ) : discreteDivOp ε Λ₁ (fun _ ↦ leapfrogMatrix1D) u k =
      (2 * u k - u (k + Pi.single 0 2) - u (k - Pi.single 0 2)) / ε ^ 2 := by
  rw [discreteDivOp_def, sum_nearestNeighborStencil_one]
  simp only [sum_nearestNeighborStencil_one, leapfrogMatrix1D_apply, posStep1D_ne_negStep1D,
    posStep1D_ne_negStep1D.symm, ↓reduceIte, one_mul, neg_one_mul, latticeDiffOp_def]
  have hp : -posStep1D.1 = Pi.single 0 (-1 : ℤ) := by ext r; simp [posStep1D, Subsingleton.elim r 0]
  have hn : -negStep1D.1 = Pi.single 0 (1 : ℤ) := by ext r; simp [negStep1D, Subsingleton.elim r 0]
  have h1 (y : Fin 1 → ℤ) : y + Pi.single 0 (-1) + posStep1D.1 = y := by
    ext r; simp [posStep1D, Subsingleton.elim r 0]
  have h2 (y : Fin 1 → ℤ) : y + Pi.single 0 (-1) + negStep1D.1 = y - Pi.single 0 2 := by
    ext r; simp [negStep1D, Subsingleton.elim r 0]; omega
  have h3 (y : Fin 1 → ℤ) : y + Pi.single 0 1 + posStep1D.1 = y + Pi.single 0 2 := by
    ext r; simp [posStep1D, Subsingleton.elim r 0]; omega
  have h4 (y : Fin 1 → ℤ) : y + Pi.single 0 1 + negStep1D.1 = y := by
    ext r; simp [negStep1D, Subsingleton.elim r 0]
  rw [hp, hn, h1, h2, h3, h4]; field_simp [hε]; ring
private lemma leapfrogMode_bounds {M : ℕ} (hM : 1 ≤ M) :
    let Q := Metric.ball (0 : E1) 1; let hQ := Metric.isBounded_ball (x := (0 : E1)) (r := 1)
    let ε : ℝ := 1 / (2 * (M : ℝ)); have hε : 0 < ε := one_div_pos.mpr (by positivity)
    IsSupportedOnGrid Q ε (leapfrogMode M) ∧
      discreteL2NormSq Q hQ ε hε (discreteDivOp ε Λ₁ (fun _ ↦ leapfrogMatrix1D)
        (leapfrogMode M)) ≤ 192 ∧
      (M : ℝ) ≤ discreteH10NormSq Q Λ₁ hQ ε hε (leapfrogMode M) := by
  intro Q hQ ε hε; have hM1_r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have hgrid_iff (k : Fin 1 → ℤ) : k ∈ discreteGrid Q ε ↔ |k 0| < 2 * (M : ℤ) := by
    rw [mem_discreteGrid, Metric.mem_ball, dist_zero_right]
    have hsq : ‖gridPoint ε k‖ ^ 2 = (ε * |(k 0 : ℝ)|) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, gridPoint_apply, Real.norm_eq_abs, abs_mul,
        abs_of_pos hε]
    have hnorm : ‖gridPoint ε k‖ = ε * |(k 0 : ℝ)| := by
      nlinarith [norm_nonneg (gridPoint ε k), mul_nonneg hε.le (abs_nonneg (k 0 : ℝ))]
    have hc : (2 : ℝ) * (M : ℝ) = ((2 * (M : ℤ) : ℤ) : ℝ) := by push_cast; rfl
    rw [hnorm, show ε * |(k 0 : ℝ)| = |(k 0 : ℝ)| / (2 * (M : ℝ)) by dsimp only [ε]; ring,
      div_lt_one h2M_pos, ← Int.cast_abs, hc, Int.cast_lt]
  have hsupp : IsSupportedOnGrid Q ε (leapfrogMode M) := fun k hk ↦ by
    dsimp only [leapfrogMode]; split_ifs with h
    · exact absurd ((hgrid_iff k).mpr h.2) hk
    · rfl
  have heven (k : Fin 1 → ℤ) (he : k 0 % 2 = 0) (hle : |k 0| ≤ 2 * (M : ℤ)) :
      leapfrogMode M k = 1 - (k 0 : ℝ) ^ 2 / (2 * (M : ℝ)) ^ 2 := by
    dsimp only [leapfrogMode]; split_ifs with h
    · rfl
    · have h1 : |(k 0 : ℝ)| = 2 * (M : ℝ) := by
        rw [← Int.cast_abs, le_antisymm hle (not_lt.mp fun hlt ↦ h ⟨he, hlt⟩)]; push_cast; rfl
      rw [← sq_abs, h1, div_self (pow_ne_zero 2 h2M_pos.ne'), sub_self]
  have hf_pt (k : Fin 1 → ℤ) (hk : k ∈ discreteGrid Q ε) :
      |discreteDivOp ε Λ₁ (fun _ ↦ leapfrogMatrix1D) (leapfrogMode M) k| ≤ 8 := by
    have hk_lt : |k 0| < 2 * (M : ℤ) := (hgrid_iff k).mp hk
    rw [discreteDivOp_leapfrogMatrix1D_eq hε.ne']
    have hp0 : (k + (Pi.single 0 2 : Fin 1 → ℤ)) 0 = k 0 + 2 := by simp
    have hm0 : (k - (Pi.single 0 2 : Fin 1 → ℤ)) 0 = k 0 - 2 := by simp
    by_cases he : k 0 % 2 = 0
    · have hp : leapfrogMode M (k + Pi.single 0 2) =
          1 - ((k 0 : ℝ) + 2) ^ 2 / (2 * (M : ℝ)) ^ 2 := by
        rw [heven _ (by rw [hp0]; omega) (by rw [hp0, abs_le]; rw [abs_lt] at hk_lt; omega), hp0]
        push_cast; rfl
      have hm : leapfrogMode M (k - Pi.single 0 2) =
          1 - ((k 0 : ℝ) - 2) ^ 2 / (2 * (M : ℝ)) ^ 2 := by
        rw [heven _ (by rw [hm0]; omega) (by rw [hm0, abs_le]; rw [abs_lt] at hk_lt; omega), hm0]
        push_cast; rfl
      rw [heven k he hk_lt.le, hp, hm, show (2 * (1 - (k 0 : ℝ) ^ 2 / (2 * (M : ℝ)) ^ 2) -
          (1 - ((k 0 : ℝ) + 2) ^ 2 / (2 * (M : ℝ)) ^ 2) -
          (1 - ((k 0 : ℝ) - 2) ^ 2 / (2 * (M : ℝ)) ^ 2)) / ε ^ 2 = 8 by
          dsimp only [ε]; field_simp [h2M_pos.ne']; ring]; norm_num
    · have hodd (y : Fin 1 → ℤ) (hy : y 0 % 2 ≠ 0) : leapfrogMode M y = 0 := by
        dsimp only [leapfrogMode]; split_ifs with h
        · exact absurd h.1 hy
        · rfl
      rw [hodd k he, hodd _ (by rw [hp0]; omega), hodd _ (by rw [hm0]; omega)]; norm_num
  have hcard : (discreteGridFinset Q hQ hε).card ≤ 4 * M + 1 := by
    let emb : (Fin 1 → ℤ) ↪ ℤ :=
      ⟨fun k ↦ k 0, fun _ _ h ↦ by ext r; rw [Subsingleton.elim r 0]; exact h⟩
    have hsub : (discreteGridFinset Q hQ hε).map emb ⊆
        Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ)) := fun m hm ↦ by
      rcases Finset.mem_map.mp hm with ⟨k, hk, rfl⟩
      exact Finset.mem_Icc.mpr (abs_le.mp ((hgrid_iff k).mp (mem_discreteGridFinset.mp hk)).le)
    calc (discreteGridFinset Q hQ hε).card = ((discreteGridFinset Q hQ hε).map emb).card :=
          (Finset.card_map emb).symm
      _ ≤ (Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ))).card := Finset.card_le_card hsub
      _ = 4 * M + 1 := by simp [Int.card_Icc]; omega
  have hL2 : discreteL2NormSq Q hQ ε hε (discreteDivOp ε Λ₁ (fun _ ↦ leapfrogMatrix1D)
      (leapfrogMode M)) ≤ 192 := by
    rw [discreteL2NormSq_def, pow_one]
    have hsum_le : ∑ k ∈ discreteGridFinset Q hQ hε, (discreteDivOp ε Λ₁ (fun _ ↦ leapfrogMatrix1D)
        (leapfrogMode M) k) ^ 2 ≤ (6 * (M : ℝ)) * 8 ^ 2 :=
      (Finset.sum_le_sum fun k hk ↦ (sq_abs _).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) (hf_pt k (mem_discreteGridFinset.mp hk)) 2)).trans <| by
          rw [Finset.sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (Nat.cast_le.mpr hcard).trans (by push_cast; linarith)
    calc ε * ∑ k ∈ discreteGridFinset Q hQ hε, _ ≤ (1 / (2 * (M : ℝ))) * ((6 * (M : ℝ)) * 8 ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le hε.le
      _ = 192 := by field_simp [h2M_pos.ne']; ring
  have hH10 : (M : ℝ) ≤ discreteH10NormSq Q Λ₁ hQ ε hε (leapfrogMode M) := by
    rw [discreteH10NormSq_def, pow_one]
    have h0_mem : (0 : Fin 1 → ℤ) ∈ discreteClosureFinset Q Λ₁ hQ hε :=
      mem_discreteClosureFinset.mpr (Or.inl (by simp [Q]))
    have hv0 : leapfrogMode M 0 = 1 := by
      dsimp only [leapfrogMode]; split_ifs with h
      · simp
      · exfalso; apply h; refine ⟨by simp, ?_⟩; change |(0 : ℤ)| < _; norm_num; omega
    have hv1 : leapfrogMode M (0 + posStep1D.1) = 0 := by
      dsimp only [leapfrogMode]; split_ifs with h
      · have h10 : ((0 : Fin 1 → ℤ) + posStep1D.1) 0 = 1 := by simp [posStep1D]
        rw [h10] at h; omega
      · rfl
    have hdiff_sq : (2 * (M : ℝ)) ^ 2 ≤ (latticeDiffOp ε posStep1D.1 (leapfrogMode M) 0) ^ 2 :=
      le_of_eq <| by
        rw [latticeDiffOp_def, hv0, hv1]; dsimp only [ε]; field_simp [h2M_pos.ne']; ring
    have h1 := Finset.single_le_sum (f := fun i : Λ₁ ↦ (latticeDiffOp ε i.1 (leapfrogMode M) 0) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ posStep1D)
    have h2 := Finset.single_le_sum
      (f := fun k ↦ ∑ i : Λ₁, (latticeDiffOp ε i.1 (leapfrogMode M) k) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h0_mem
    calc (M : ℝ) ≤ (1 / (2 * (M : ℝ))) * (2 * (M : ℝ)) ^ 2 := by field_simp [h2M_pos.ne']; linarith
      _ ≤ ε * ∑ k ∈ discreteClosureFinset Q Λ₁ hQ hε,
            ∑ i : Λ₁, (latticeDiffOp ε i.1 (leapfrogMode M) k) ^ 2 :=
        mul_le_mul_of_nonneg_left (hdiff_sq.trans (h1.trans h2)) hε.le
  exact ⟨hsupp, hL2, hH10⟩
/-- On $d = 1$ with $Q = B(0, 1)$ and $\Lambda = \{\pm 1\}$, `leapfrogMatrix1D` satisfies
`IsLiteralVectorElliptic`, yet fails `IsUniformlyEllipticDiscrete` and uniform Dirichlet bounds. -/
theorem literalVectorElliptic_not_uniformH10_bound_leapfrog :
    let Q := Metric.ball (0 : E1) 1; let hQ := Metric.isBounded_ball (x := (0 : E1)) (r := 1)
    IsLiteralVectorElliptic Q Λ₁ (fun _ _ ↦ leapfrogMatrix1D) ∧
      ¬ IsUniformlyEllipticDiscrete Q hQ Λ₁ (fun _ _ ↦ leapfrogMatrix1D) ∧
      ¬ ∃ ε₁ > 0, ∃ C > 0, ∀ ε : ℝ, ∀ (hε : 0 < ε), ε < ε₁ → ∀ u : (Fin 1 → ℤ) → ℝ,
          IsSupportedOnGrid Q ε u → discreteH10NormSq Q Λ₁ hQ ε hε u ≤
            C * discreteL2NormSq Q hQ ε hε (discreteDivOp ε Λ₁ (fun _ ↦ leapfrogMatrix1D) u) := by
  intro Q hQ; have hLit : IsLiteralVectorElliptic Q Λ₁ (fun _ _ ↦ leapfrogMatrix1D) := by
    refine ⟨1, one_pos, 1, one_pos, 1, one_pos, fun _ _ _ _ ↦ ⟨fun _ _ ↦ ?_, fun η ↦ ?_⟩⟩
    · dsimp only [leapfrogMatrix1D_apply]; split_ifs <;> norm_num
    · rw [one_mul, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, PiLp.toLp_apply, Real.norm_eq_abs,
        sq_abs, sum_nearestNeighborStencil_one, sum_nearestNeighborStencil_one,
        sum_nearestNeighborStencil_one, sum_nearestNeighborStencil_one]
      have hp0 : (posStep1D.1 0 : ℝ) = 1 := by simp [posStep1D]
      have hn0 : (negStep1D.1 0 : ℝ) = -1 := by simp [negStep1D]
      simp only [leapfrogMatrix1D_apply, posStep1D_ne_negStep1D, posStep1D_ne_negStep1D.symm,
        ↓reduceIte, hp0, hn0]; exact le_of_eq (by ring)
  have hNoBound : ¬ ∃ ε₁ > 0, ∃ C > 0, ∀ ε : ℝ, ∀ (hε : 0 < ε), ε < ε₁ →
      ∀ u : (Fin 1 → ℤ) → ℝ, IsSupportedOnGrid Q ε u → discreteH10NormSq Q Λ₁ hQ ε hε u ≤
        C * discreteL2NormSq Q hQ ε hε (discreteDivOp ε Λ₁ (fun _ ↦ leapfrogMatrix1D) u) := by
    rintro ⟨ε₁, hε₁, C, hC, hbound⟩
    let M : ℕ := max 1 (max (⌊1 / ε₁⌋₊ + 1) (⌊192 * C⌋₊ + 1)); have hM1 : 1 ≤ M := le_max_left _ _
    have hM_gt_ε : 1 / ε₁ < (M : ℝ) := (Nat.lt_floor_add_one (1 / ε₁)).trans_le
      (by exact_mod_cast (le_max_left _ _).trans (le_max_right 1 _))
    have hM_gt_C : 192 * C < (M : ℝ) := (Nat.lt_floor_add_one (192 * C)).trans_le
      (by exact_mod_cast (le_max_right _ _).trans (le_max_right 1 _))
    have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    have hε_lt : 1 / (2 * (M : ℝ)) < ε₁ := (div_lt_iff₀ h2M_pos).mpr
      (by have := (div_lt_iff₀ hε₁).mp hM_gt_ε; linarith)
    obtain ⟨hsupp, hL2, hH10⟩ := leapfrogMode_bounds hM1
    linarith [(hH10.trans (hbound (1 / (2 * (M : ℝ))) (one_div_pos.mpr h2M_pos) hε_lt
      (leapfrogMode M) hsupp)).trans (mul_le_mul_of_nonneg_left hL2 hC.le)]
  refine ⟨hLit, fun hUnif ↦ ?_, hNoBound⟩
  obtain ⟨ε₁, hε₁, C, hC, hsol⟩ := existsUnique_and_uniformBound_of_isUniformlyEllipticDiscrete
    (d := 1) one_pos Subset.rfl hQ (isSymmetricStencil_nearestNeighborStencil 1)
    (containsCoordBasis_nearestNeighborStencil 1) hUnif
  exact hNoBound ⟨ε₁, hε₁, C ^ 2, pow_pos hC 2, fun ε hε hlt u hu ↦
    ((hsol ε hε hlt (discreteDivOp ε Λ₁ (fun _ ↦ leapfrogMatrix1D) u)).2 u hu fun _ _ ↦ rfl).1⟩
/-- Planar domain witness on $Q = B(0, 1) \subseteq \mathbb{R}^2$ for `mooreDiagStencil2D`. -/
theorem planarBall_fourNeighborWalk_dirichlet_witness :
    let Q := Metric.ball (0 : E2) 1; let hQ := Metric.isBounded_ball (x := (0 : E2)) (r := 1)
    let M2 := mooreDiagStencil2D; let w4 := fourNeighborWalkWeights
    ∃ ε₁ > 0, ∃ C > 0, ∀ ε : ℝ, ∀ (hε : 0 < ε), ε < ε₁ → ∀ f : (Fin 2 → ℤ) → ℝ,
      (∃! u : (Fin 2 → ℤ) → ℝ, IsSupportedOnGrid Q ε u ∧
        ∀ k ∈ discreteGrid Q ε, discreteDivOp ε M2 (randomWalkMatrix M2 w4) u k = f k) ∧
      ∀ u : (Fin 2 → ℤ) → ℝ, IsSupportedOnGrid Q ε u →
        (∀ k ∈ discreteGrid Q ε, discreteDivOp ε M2 (randomWalkMatrix M2 w4) u k = f k) →
        discreteH10NormSq Q M2 hQ ε hε u ≤ C ^ 2 * discreteL2NormSq Q hQ ε hε f ∧
          Real.sqrt (discreteH10NormSq Q M2 hQ ε hε u) ≤
            C * Real.sqrt (discreteL2NormSq Q hQ ε hε f) :=
  existsUnique_and_uniformBound_of_isUniformlyEllipticDiscrete (d := 2) one_pos Subset.rfl
    Metric.isBounded_ball isSymmetricStencil_mooreDiagStencil2D
    containsCoordBasis_mooreDiagStencil2D
    not_isLiteralVectorElliptic_moore_fourNeighborWalk.2.2.2.2.1
end CounterexamplesAndWitness
end Papers.arxiv_2206_06895
end
