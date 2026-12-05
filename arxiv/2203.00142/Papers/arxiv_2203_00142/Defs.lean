module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Hansol Park, "Mean field
   Kuramoto models on graphs", arXiv:2203.00142v1, https://arxiv.org/abs/2203.00142. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Core Definitions and Discrete Hamiltonian Structure for Kuramoto Models on Graphs

Core carriers, edge probability weight classes, regular simplex potentials, and discrete
optimal-transport gradient and Hamiltonian ODE systems for `arXiv:2203.00142v1` (*Mean field
Kuramoto models on graphs* by Wuchen Li and Hansol Park).

## Main declarations

* `Papers.arxiv_2203_00142.partialDeriv`, `Papers.arxiv_2203_00142.partialDeriv2`,
  `Papers.arxiv_2203_00142.partialTheta1`, `Papers.arxiv_2203_00142.partialTheta2`:
  coordinate partial derivatives on `V → ℝ` and `ℝ²`.
* `Papers.arxiv_2203_00142.IsRegularSimplexOnSphere`,
  `Papers.arxiv_2203_00142.simplexRawPotential`,
  `Papers.arxiv_2203_00142.kuramotoGraphPotential`: regular `n`-simplex configuration on
  `𝕊^{n-2}` and quadratic Kuramoto graph potentials (`\eqref{F-3}`).
* `Papers.arxiv_2203_00142.IsEdgeWeight`, `Papers.arxiv_2203_00142.IsMinIncreasingWeight`,
  `Papers.arxiv_2203_00142.minPowWeight`: edge probability weight assumptions and power-of-min
  weights `min(ρ_i, ρ_j)^α`.
* `Papers.arxiv_2203_00142.SolvesGraphFirstOrder`,
  `Papers.arxiv_2203_00142.SolvesCompleteFirstOrder`,
  `Papers.arxiv_2203_00142.equilibriumSetCard`,
  `Papers.arxiv_2203_00142.completeEquilibriumSet`,
  `Papers.arxiv_2203_00142.graphEquilibriumSet`: first-order Kuramoto dynamics (`\eqref{F-4-1}`,
  `\eqref{F-12}`) and equilibrium sets.
* `Papers.arxiv_2203_00142.discreteHamiltonian`,
  `Papers.arxiv_2203_00142.SolvesDiscreteHamiltonian`,
  `Papers.arxiv_2203_00142.SolvesCompleteSecondOrder`: discrete Wasserstein Hamiltonian system
  (`\eqref{D-10}`, `\eqref{D-11-1}`, `\eqref{F-4}`) and conservation of energy.

## Source correspondence

- Source file: `perturbation_220301_.tex` (`arXiv:2203.00142v1`).
- Section 3.1 (, `\eqref{F-2-2}`, `\eqref{F-3}`, `\eqref{F-4}`,
  `\eqref{F-4-1-0-0-0}`): regular `n`-simplex embedding, potentials, and complete-graph reduction.
- Section 3.2 (, `\eqref{F-4-1}`, `\eqref{F-12-0}`, `\eqref{F-12}`): edge-weight
  hypotheses, first-order dynamics, and equilibrium sets `\mathcal{E}_m`, `\mathcal{E}`.
- Section 3.4 (, `\eqref{D-10}`, `\eqref{D-11}`, `\eqref{D-11-1}`): discrete
  Hamiltonian formulation and energy conservation.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream statement notes.
-/

public section

namespace Papers.arxiv_2203_00142

open Set Filter Topology ProbabilityTheory
open scoped BigOperators

section CalculusHelpers

/-- Coordinate partial derivative `∂_j F(ρ)` of a functional `F : (V → ℝ) → ℝ` on a finite
vertex set `V`. -/
noncomputable def partialDeriv {V : Type*} [DecidableEq V] (F : (V → ℝ) → ℝ)
    (ρ : V → ℝ) (j : V) : ℝ :=
  fderiv ℝ F ρ (Pi.single j (1 : ℝ))

lemma partialDeriv_def {V : Type*} [DecidableEq V] (F : (V → ℝ) → ℝ) (ρ : V → ℝ) (j : V) :
    partialDeriv F ρ j = fderiv ℝ F ρ (Pi.single j (1 : ℝ)) := by
  unfold partialDeriv; rfl

/-- Second-order coordinate partial derivative `∂²_{j,k} F(ρ) = ∂_j (∂_k F)(ρ)`. -/
noncomputable def partialDeriv2 {V : Type*} [DecidableEq V] (F : (V → ℝ) → ℝ)
    (ρ : V → ℝ) (j k : V) : ℝ :=
  partialDeriv (fun η ↦ partialDeriv F η k) ρ j

lemma partialDeriv2_def {V : Type*} [DecidableEq V] (F : (V → ℝ) → ℝ)
    (ρ : V → ℝ) (j k : V) :
    partialDeriv2 F ρ j k = partialDeriv (fun η ↦ partialDeriv F η k) ρ j := by
  unfold partialDeriv2; rfl

/-- Partial derivative `∂_1 θ(x, y)` of an edge weight function `θ : ℝ → ℝ → ℝ` with respect to
its first argument. -/
noncomputable def partialTheta1 (θ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun u ↦ θ u y) x

lemma partialTheta1_def (θ : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialTheta1 θ x y = deriv (fun u ↦ θ u y) x := by
  unfold partialTheta1; rfl

/-- Partial derivative `∂_2 θ(x, y)` of an edge weight function `θ : ℝ → ℝ → ℝ` with respect to
its second argument. -/
noncomputable def partialTheta2 (θ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun v ↦ θ x v) y

lemma partialTheta2_def (θ : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialTheta2 θ x y = deriv (fun v ↦ θ x v) y := by
  unfold partialTheta2; rfl

/-- Symmetry of mixed second partial derivatives `∂²_{j,k} F = ∂²_{k,j} F` for `C²`
functionals `F : (V → ℝ) → ℝ`. -/
theorem partialDeriv2_symm {V : Type*} [Fintype V] [DecidableEq V] {F : (V → ℝ) → ℝ}
    {ρ : V → ℝ} (hF : ContDiffAt ℝ 2 F ρ) (j k : V) :
    partialDeriv2 F ρ j k = partialDeriv2 F ρ k j := by
  rw [partialDeriv2_def, partialDeriv2_def,
    partialDeriv_def (fun η ↦ partialDeriv F η k) ρ j,
    partialDeriv_def (fun η ↦ partialDeriv F η j) ρ k]
  have hm : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
  have hf : DifferentiableAt ℝ (fderiv ℝ F) ρ :=
    (hF.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hfnk : (fun η ↦ partialDeriv F η k) = fun η ↦ fderiv ℝ F η (Pi.single k 1) := by
    ext η; exact partialDeriv_def F η k
  have hfnj : (fun η ↦ partialDeriv F η j) = fun η ↦ fderiv ℝ F η (Pi.single j 1) := by
    ext η; exact partialDeriv_def F η j
  rw [hfnk, hfnj]
  have h1 : HasFDerivAt (fun η ↦ (fderiv ℝ F η) (Pi.single k (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ) : V → ℝ)).comp
        (fderiv ℝ (fderiv ℝ F) ρ)) ρ :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ) : V → ℝ)).hasFDerivAt.comp
      ρ hf.hasFDerivAt
  have h2 : HasFDerivAt (fun η ↦ (fderiv ℝ F η) (Pi.single j (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : V → ℝ)).comp
        (fderiv ℝ (fderiv ℝ F) ρ)) ρ :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : V → ℝ)).hasFDerivAt.comp
      ρ hf.hasFDerivAt
  change (fderiv ℝ (fun η ↦ (fderiv ℝ F η) (Pi.single k 1)) ρ) (Pi.single j 1) =
    (fderiv ℝ (fun η ↦ (fderiv ℝ F η) (Pi.single j 1)) ρ) (Pi.single k 1)
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.apply_apply]
  exact (hF.isSymmSndFDerivAt hm).eq (Pi.single j 1) (Pi.single k 1)

/-- If `θ` is symmetric (`θ x y = θ y x`), then `∂_2 θ(x, y) = ∂_1 θ(y, x)`. -/
theorem partialTheta2_eq_partialTheta1_swap {θ : ℝ → ℝ → ℝ}
    (hsym : ∀ x y, θ x y = θ y x) (x y : ℝ) :
    partialTheta2 θ x y = partialTheta1 θ y x := by
  rw [partialTheta2_def, partialTheta1_def]
  congr 1
  ext u
  exact hsym x u

/-- Directional expansion of `fderiv ℝ F ρ` in the standard coordinate basis `{Pi.single j 1}`
for a finite vertex type `V`. -/
theorem fderiv_apply_eq_sum_partialDeriv {V : Type*} [Fintype V] [DecidableEq V]
    (F : (V → ℝ) → ℝ) (ρ v : V → ℝ) :
    fderiv ℝ F ρ v = ∑ j : V, v j * partialDeriv F ρ j := by
  have hv : v = ∑ j : V, v j • (Pi.single j (1 : ℝ) : V → ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, partialDeriv_def]

/-- Chain rule for `t ↦ F (ρ t)` along a differentiable path `ρ : ℝ → V → ℝ`. -/
theorem hasDerivAt_comp_pi {V : Type*} [Fintype V] [DecidableEq V]
    {F : (V → ℝ) → ℝ} {ρ ρ' : ℝ → V → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (ρ t))
    (hρ : ∀ j : V, HasDerivAt (fun s ↦ ρ s j) (ρ' t j) t) :
    HasDerivAt (fun s ↦ F (ρ s)) (∑ j : V, partialDeriv F (ρ t) j * ρ' t j) t := by
  have hpath : HasDerivAt ρ (ρ' t) t := hasDerivAt_pi.mpr hρ
  have hcomp := hF.hasFDerivAt.comp_hasDerivAt t hpath
  change HasDerivAt (fun s ↦ F (ρ s)) _ t
  refine hcomp.congr_deriv ?_
  change fderiv ℝ F (ρ t) (ρ' t) = _
  rw [fderiv_apply_eq_sum_partialDeriv]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Chain rule for `t ↦ θ (x t) (y t)` when `θ : ℝ → ℝ → ℝ` is differentiable on `ℝ²`. -/
theorem hasDerivAt_theta_comp {θ : ℝ → ℝ → ℝ} {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hθ : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2) (x t, y t))
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ θ (x s) (y s))
      (partialTheta1 θ (x t) (y t) * x' + partialTheta2 θ (x t) (y t) * y') t := by
  have hpair : HasDerivAt (fun s ↦ (x s, y s)) (x', y') t := hx.prodMk hy
  have hcomp := hθ.hasFDerivAt.comp_hasDerivAt t hpair
  have hx1 : HasDerivAt (fun u ↦ θ u (y t))
      (fderiv ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2) (x t, y t) (1, 0)) (x t) := by
    have hp : HasDerivAt (fun u ↦ (u, y t)) (1, 0) (x t) :=
      (hasDerivAt_id (x t)).prodMk (hasDerivAt_const (x t) (y t))
    exact hθ.hasFDerivAt.comp_hasDerivAt (x t) hp
  have hy2 : HasDerivAt (fun v ↦ θ (x t) v)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2) (x t, y t) (0, 1)) (y t) := by
    have hp : HasDerivAt (fun v ↦ (x t, v)) (0, 1) (y t) :=
      (hasDerivAt_const (y t) (x t)).prodMk (hasDerivAt_id (y t))
    exact hθ.hasFDerivAt.comp_hasDerivAt (y t) hp
  rw [partialTheta1_def, partialTheta2_def, hx1.deriv, hy2.deriv]
  change HasDerivAt (fun s ↦ θ (x s) (y s)) _ t
  refine hcomp.congr_deriv ?_
  have hdecomp : (x', y') = x' • ((1 : ℝ), (0 : ℝ)) + y' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  change fderiv ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2) (x t, y t) (x', y') = _
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

end CalculusHelpers

section SimplexAndPotentials

/-- Regular `n`-simplex configuration `{x_1, ..., x_n} ⊂ 𝕊^{n-2} ⊂ ℝ^{n-1}` with constant
pairwise Euclidean distance `L > 0` (`\eqref{sec:3.1}`). -/
def IsRegularSimplexOnSphere (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin (n - 1)))
    (L : ℝ) : Prop :=
  0 < L ∧ (∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → ‖x i - x j‖ = L

lemma isRegularSimplexOnSphere_def (n : ℕ)
    (x : Fin n → EuclideanSpace ℝ (Fin (n - 1))) (L : ℝ) :
    IsRegularSimplexOnSphere n x L =
      (0 < L ∧ (∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → ‖x i - x j‖ = L) := by
  unfold IsRegularSimplexOnSphere; rfl

/-- Non-vacuity witness for `IsRegularSimplexOnSphere` (`n = 3`, `L = √3`, equilateral triangle
on `𝕊¹ ⊂ ℝ²`; Section 3.1). -/
theorem isRegularSimplexOnSphere_three :
    ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 2), IsRegularSimplexOnSphere 3 x (Real.sqrt 3) := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0],
      WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2],
      WithLp.toLp 2 ![-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)]]
  refine ⟨x, ?_⟩
  rw [isRegularSimplexOnSphere_def]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = Real.sqrt (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) := by
    intro v
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  refine ⟨Real.sqrt_pos.mpr (by norm_num), fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · rw [hnorm, ← Real.sqrt_one]; congr 1
      norm_num [x]
    · rw [hnorm, ← Real.sqrt_one]; congr 1
      change (-(1 / 2 : ℝ)) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1
      nlinarith [hsq3]
    · rw [hnorm, ← Real.sqrt_one]; congr 1
      change (-(1 / 2 : ℝ)) ^ 2 + (-(Real.sqrt 3 / 2)) ^ 2 = 1
      nlinarith [hsq3]
  · rw [hnorm]
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    all_goals congr 1; dsimp only [PiLp.sub_apply]; norm_num [x]
    all_goals nlinarith [hsq3]

/-- Unshifted discrete swarm-sphere interaction potential
`\tilde{ℱ}_n(ρ) = (κ / 2) ∑_{i,j} ‖x_i - x_j‖² ρ_i ρ_j` from Section 3.1. -/
noncomputable def simplexRawPotential {n : ℕ} (κ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin (n - 1))) (ρ : Fin n → ℝ) : ℝ :=
  (κ / 2) * ∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2 * (ρ i * ρ j)

lemma simplexRawPotential_def {n : ℕ} (κ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin (n - 1))) (ρ : Fin n → ℝ) :
    simplexRawPotential κ x ρ =
      (κ / 2) * ∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2 * (ρ i * ρ j) := by
  unfold simplexRawPotential; rfl

/-- Shifted Kuramoto graph potential `ℱ_n(ρ) = -(κ L² / 2) ∑_{i=1}^n ρ_i²` (`\eqref{F-3}`). -/
noncomputable def kuramotoGraphPotential {V : Type*} [Fintype V] (κ L : ℝ) (ρ : V → ℝ) : ℝ :=
  -(κ * L ^ 2 / 2) * ∑ i : V, ρ i ^ 2

lemma kuramotoGraphPotential_def {V : Type*} [Fintype V] (κ L : ℝ) (ρ : V → ℝ) :
    kuramotoGraphPotential κ L ρ = -(κ * L ^ 2 / 2) * ∑ i : V, ρ i ^ 2 := by
  unfold kuramotoGraphPotential; rfl

/-- Algebraic identity relating the regular-simplex potential `\tilde{ℱ}_n(ρ)` and
`ℱ_n(ρ) = -(κ L² / 2) ∑ ρ_i²` on the probability simplex `∑ ρ_i = 1` (`\eqref{F-3}`). -/
theorem simplexRawPotential_sub_const_eq_kuramotoGraphPotential {n : ℕ} (κ L : ℝ)
    {x : Fin n → EuclideanSpace ℝ (Fin (n - 1))}
    (hx : IsRegularSimplexOnSphere n x L) {ρ : Fin n → ℝ} (hsum : ∑ i : Fin n, ρ i = 1) :
    simplexRawPotential κ x ρ - (κ / 2) * L ^ 2 = kuramotoGraphPotential κ L ρ := by
  rw [simplexRawPotential_def, kuramotoGraphPotential_def]
  have hterm : ∀ i j : Fin n, ‖x i - x j‖ ^ 2 * (ρ i * ρ j) =
      L ^ 2 * (ρ i * ρ j) - if i = j then L ^ 2 * (ρ i * ρ j) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [hx.2.2 i j hij, ite_eq_right_iff.mpr (fun h ↦ absurd h hij), sub_zero]
  have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2 * (ρ i * ρ j) =
      L ^ 2 * (∑ i : Fin n, ρ i) * (∑ j : Fin n, ρ j) - L ^ 2 * ∑ i : Fin n, ρ i ^ 2 := by
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hsq : ∑ i : Fin n, ∑ j : Fin n, (if i = j then L ^ 2 * (ρ i * ρ j) else 0) =
        L ^ 2 * ∑ i : Fin n, ρ i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
      ring
    have hprod : ∑ i : Fin n, ∑ j : Fin n, L ^ 2 * (ρ i * ρ j) =
        L ^ 2 * (∑ i : Fin n, ρ i) * (∑ j : Fin n, ρ j) := by
      calc ∑ i : Fin n, ∑ j : Fin n, L ^ 2 * (ρ i * ρ j)
          = ∑ i : Fin n, (L ^ 2 * ρ i) * ∑ j : Fin n, ρ j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i : Fin n, L ^ 2 * ρ i) * ∑ j : Fin n, ρ j := (Finset.sum_mul _ _ _).symm
        _ = L ^ 2 * (∑ i : Fin n, ρ i) * ∑ j : Fin n, ρ j := by rw [← Finset.mul_sum]
    rw [hprod, hsq]
  rw [hsum_eq, hsum, mul_one, mul_one]
  ring

/-- `kuramotoGraphPotential κ L` is `C^∞` on `V → ℝ`. -/
theorem contDiff_kuramotoGraphPotential {V : Type*} [Fintype V] (κ L : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kuramotoGraphPotential (V := V) κ L) := by
  have heq : kuramotoGraphPotential (V := V) κ L =
      fun ρ : V → ℝ ↦ -(κ * L ^ 2 / 2) * ∑ i : V, ρ i ^ 2 := by
    ext ρ; exact kuramotoGraphPotential_def κ L ρ
  rw [heq]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ : V ↦ ℝ) i).pow 2)

/-- First partial derivative `∂_j ℱ_n(ρ) = -κ L² ρ_j` of the Kuramoto potential. -/
@[simp]
theorem partialDeriv_kuramotoGraphPotential {V : Type*} [Fintype V] [DecidableEq V]
    (κ L : ℝ) (ρ : V → ℝ) (j : V) :
    partialDeriv (kuramotoGraphPotential κ L) ρ j = -(κ * L ^ 2) * ρ j := by
  rw [partialDeriv_def]
  have hderiv : HasFDerivAt (fun η : V → ℝ ↦ ∑ i : V, η i ^ 2)
      (∑ i : V, (2 * ρ i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) ρ := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hi : HasFDerivAt (fun η : V → ℝ ↦ η i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) ρ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt
    convert hi.pow 2 using 1
    ext v
    simp [smul_eq_mul, mul_assoc]
  have hF : HasFDerivAt (kuramotoGraphPotential (V := V) κ L)
      ((-(κ * L ^ 2 / 2)) •
        ∑ i : V, (2 * ρ i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) ρ := by
    have hmul := hderiv.const_mul (-(κ * L ^ 2 / 2))
    convert hmul using 1
    ext η
    exact (kuramotoGraphPotential_def κ L η).symm
  rw [hF.fderiv]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, smul_eq_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

/-- Second partial derivative `∂²_{j,k} ℱ_n(ρ) = -κ L² δ_{jk}` of the Kuramoto potential. -/
@[simp]
theorem partialDeriv2_kuramotoGraphPotential {V : Type*} [Fintype V] [DecidableEq V]
    (κ L : ℝ) (ρ : V → ℝ) (j k : V) :
    partialDeriv2 (kuramotoGraphPotential κ L) ρ j k =
      if j = k then -(κ * L ^ 2) else 0 := by
  rw [partialDeriv2_def]
  have heq : (fun η : V → ℝ ↦ partialDeriv (kuramotoGraphPotential κ L) η k) =
      fun η ↦ -(κ * L ^ 2) * η k := by
    ext η; exact partialDeriv_kuramotoGraphPotential κ L η k
  rw [heq, partialDeriv_def]
  have hk : HasFDerivAt (fun η : V → ℝ ↦ -(κ * L ^ 2) * η k)
      ((-(κ * L ^ 2)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) k) ρ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) k).hasFDerivAt).const_mul
      (-(κ * L ^ 2))
  rw [hk.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, ne_comm.mp hjk]

end SimplexAndPotentials

section EdgeWeights

/-- Standing assumptions on the edge probability weight `θ : ℝ → ℝ → ℝ` in Section 3.2:
symmetry `θ(x, y) = θ(y, x)`, Lipschitz continuity on the probability domain `[0, 1]²`, and
strict positivity away from the boundary `x = 0` or `y = 0` (, lines 401–405). -/
structure IsEdgeWeight (θ : ℝ → ℝ → ℝ) : Prop where
  symm : ∀ x y, θ x y = θ y x
  lipschitz : ∃ K : NNReal,
    LipschitzOnWith K (fun p : ℝ × ℝ ↦ θ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  nonneg : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ θ x y
  eq_zero_iff : ∀ x y, 0 ≤ x → 0 ≤ y → (θ x y = 0 ↔ x = 0 ∨ y = 0)

theorem IsEdgeWeight.pos {θ : ℝ → ℝ → ℝ} (hθ : IsEdgeWeight θ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) : 0 < θ x y := by
  have hnn := hθ.nonneg x y hx.le hy.le
  have hne : θ x y ≠ 0 := by
    intro h0
    rw [hθ.eq_zero_iff x y hx.le hy.le] at h0
    rcases h0 with rfl | rfl <;> linarith
  exact lt_of_le_of_ne hnn hne.symm

theorem IsEdgeWeight.continuous {θ : ℝ → ℝ → ℝ} (hθ : IsEdgeWeight θ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ θ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rcases hθ.lipschitz with ⟨K, hK⟩
  exact hK.continuousOn

/-- Additional monotonicity assumption from Section 3.2 (lines 435–438): `θ(x, y) = θ̃(min(x, y))`
for a monotone increasing function `θ̃ : ℝ → ℝ` on `[0, ∞)`. -/
def IsMinIncreasingWeight (θ : ℝ → ℝ → ℝ) : Prop :=
  IsEdgeWeight θ ∧ ∃ θtilde : ℝ → ℝ,
    (∀ x y, 0 ≤ x → 0 ≤ y → θ x y = θtilde (min x y)) ∧ MonotoneOn θtilde (Ici (0 : ℝ))

lemma isMinIncreasingWeight_def (θ : ℝ → ℝ → ℝ) :
    IsMinIncreasingWeight θ =
      (IsEdgeWeight θ ∧ ∃ θtilde : ℝ → ℝ,
        (∀ x y, 0 ≤ x → 0 ≤ y → θ x y = θtilde (min x y)) ∧ MonotoneOn θtilde (Ici (0 : ℝ))) := by
  unfold IsMinIncreasingWeight; rfl

lemma IsMinIncreasingWeight.toIsEdgeWeight {θ : ℝ → ℝ → ℝ} (hθ : IsMinIncreasingWeight θ) :
    IsEdgeWeight θ := hθ.1

lemma IsMinIncreasingWeight.min_le_min_imp {θ : ℝ → ℝ → ℝ} (hθ : IsMinIncreasingWeight θ)
    {x₁ y₁ x₂ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂)
    (hmin : min x₁ y₁ ≤ min x₂ y₂) : θ x₁ y₁ ≤ θ x₂ y₂ := by
  rcases hθ.2 with ⟨θtilde, hprof, hmono⟩
  rw [hprof x₁ y₁ hx₁ hy₁, hprof x₂ y₂ hx₂ hy₂]
  exact hmono (le_min hx₁ hy₁) (le_min hx₂ hy₂) hmin

/-- Standard power-of-minimum weight `θ(x, y) = min(x, y)^α` (for `α ≥ 1`) used throughout
Sections 3.2 and 5.1–5.3. -/
noncomputable def minPowWeight (α x y : ℝ) : ℝ :=
  (min (max x 0) (max y 0)) ^ α

lemma minPowWeight_def (α x y : ℝ) :
    minPowWeight α x y = (min (max x 0) (max y 0)) ^ α := by
  unfold minPowWeight; rfl

@[simp]
lemma minPowWeight_of_nonneg (α : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    minPowWeight α x y = (min x y) ^ α := by
  rw [minPowWeight_def, max_eq_left hx, max_eq_left hy]

lemma minPowWeight_one_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    minPowWeight 1 x y = min x y := by
  rw [minPowWeight_of_nonneg 1 hx hy, Real.rpow_one]

/-- Every power-of-minimum weight `min(x, y)^α` with `α ≥ 1` satisfies `IsMinIncreasingWeight`
(Section 3.2, line 538), with Lipschitz constant `α` on `[0, 1]²`. -/
theorem isMinIncreasingWeight_minPowWeight {α : ℝ} (hα : 1 ≤ α) :
    IsMinIncreasingWeight (minPowWeight α) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun u ↦ u ^ α,
    fun x y hx hy ↦ minPowWeight_of_nonneg α hx hy,
    fun a ha b hb hab ↦ Real.rpow_le_rpow ha hab hα_pos.le⟩
  · intro x y; rw [minPowWeight_def, minPowWeight_def, min_comm]
  · refine ⟨Real.toNNReal α, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro p hp q hq
    have hu : min p.1 p.2 ∈ Icc (0 : ℝ) 1 := ⟨le_min hp.1.1 hp.2.1, (min_le_left _ _).trans hp.1.2⟩
    have hv : min q.1 q.2 ∈ Icc (0 : ℝ) 1 := ⟨le_min hq.1.1 hq.2.1, (min_le_left _ _).trans hq.1.2⟩
    rw [minPowWeight_of_nonneg α hp.1.1 hp.2.1, minPowWeight_of_nonneg α hq.1.1 hq.2.1,
      Real.dist_eq, Real.coe_toNNReal α hα_pos.le]
    have hrpow_lip : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
        |a ^ α - b ^ α| ≤ α * |a - b| := by
      intro a b ha hb
      wlog hab : a ≤ b generalizing a b
      · rw [abs_sub_comm (a ^ α), abs_sub_comm a]
        exact this b a hb ha (le_of_not_ge hab)
      rcases hab.eq_or_lt with rfl | hlt
      · simp
      · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ α)
          (fun x : ℝ ↦ α * x ^ (α - 1)) hlt
          (fun _ _ ↦ (Real.continuous_rpow_const hα_pos.le).continuousAt.continuousWithinAt)
          (fun x hx ↦ ((hasDerivAt_id x).rpow_const (p := α)
            (Or.inl (ha.1.trans_lt hx.1).ne')).congr_deriv (by simp))
        have hc_pos : 0 ≤ c := ha.1.trans hc.1.le
        have hc_rpow : c ^ (α - 1) ≤ 1 :=
          Real.rpow_le_one hc_pos (hc.2.le.trans hb.2) (sub_nonneg.mpr hα)
        have hc_nn : 0 ≤ c ^ (α - 1) := Real.rpow_nonneg hc_pos _
        have hsub_pos : 0 < b - a := sub_pos.mpr hlt
        have hdiff_eq : b ^ α - a ^ α = (α * c ^ (α - 1)) * (b - a) := by
          have h := hceq.symm; rw [div_eq_iff hsub_pos.ne'] at h; exact h
        rw [abs_sub_comm, abs_of_nonneg (by rw [hdiff_eq]; positivity), hdiff_eq,
          abs_sub_comm a b, abs_of_pos hsub_pos]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hc_rpow hα_pos.le).trans_eq (mul_one α)) hsub_pos.le
    have hmin_le : |min p.1 p.2 - min q.1 q.2| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have haux : ∀ a₁ a₂ b₁ b₂ : ℝ, min a₁ b₁ - min a₂ b₂ ≤ max |a₁ - a₂| |b₁ - b₂| :=
        fun a₁ a₂ b₁ b₂ ↦ by
          have hm1 : min a₁ b₁ ≤ a₂ + max |a₁ - a₂| |b₁ - b₂| :=
            (min_le_left _ _).trans
              ((by linarith [le_abs_self (a₁ - a₂)] : a₁ ≤ a₂ + |a₁ - a₂|).trans
                (add_le_add_right (le_max_left _ _) _))
          have hm2 : min a₁ b₁ ≤ b₂ + max |a₁ - a₂| |b₁ - b₂| :=
            (min_le_right _ _).trans
              ((by linarith [le_abs_self (b₁ - b₂)] : b₁ ≤ b₂ + |b₁ - b₂|).trans
                (add_le_add_right (le_max_right _ _) _))
          rcases le_total a₂ b₂ with h | h <;> simp only [min_eq_left, min_eq_right, h] <;> linarith
      rw [abs_sub_le_iff]
      exact ⟨haux p.1 q.1 p.2 q.2, by simpa only [abs_sub_comm] using haux q.1 p.1 q.2 p.2⟩
    exact (hrpow_lip _ _ hu hv).trans (mul_le_mul_of_nonneg_left hmin_le hα_pos.le)
  · intro x y hx hy
    rw [minPowWeight_of_nonneg α hx hy]
    exact Real.rpow_nonneg (le_min hx hy) α
  · intro x y hx hy
    rw [minPowWeight_of_nonneg α hx hy, Real.rpow_eq_zero (le_min hx hy) hα_pos.ne']
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy]
      exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun hy0 ↦ by linarith⟩
    · rw [min_eq_right hyx]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun hx0 ↦ by linarith) id⟩

/-- `min(x, y)` satisfies `IsMinIncreasingWeight` (with `K = 1` Lipschitz constant on `[0, 1]²`). -/
theorem isMinIncreasingWeight_min : IsMinIncreasingWeight (minPowWeight 1) :=
  isMinIncreasingWeight_minPowWeight le_rfl

end EdgeWeights

section FirstOrderDynamics

/-- First-order Kuramoto ODE system (`\eqref{F-12}`) on a finite simple graph `G` for `t ≥ 0`:
`dρ_j/dt = κ ∑_{l ∈ N_j} θ(ρ_j, ρ_l) (ρ_j - ρ_l)`, with probability invariant `IsProbDist`. -/
structure SolvesGraphFirstOrder {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ : ℝ) (θ : ℝ → ℝ → ℝ) (ρ : ℝ → V → ℝ) : Prop where
  prob : ∀ t ≥ 0, IsProbDist (ρ t)
  deriv : ∀ t ≥ 0, ∀ j : V,
    HasDerivAt (fun s ↦ ρ s j)
      (κ * ∑ l ∈ G.neighborFinset j, θ (ρ t j) (ρ t l) * (ρ t j - ρ t l)) t

/-- First-order Kuramoto ODE system on the complete graph `⊤ : SimpleGraph V` (`\eqref{F-4-1}`):
`dρ_j/dt = κ ∑_{k} θ(ρ_j, ρ_k) (ρ_j - ρ_k)` (note the diagonal term `k = j` vanishes). -/
structure SolvesCompleteFirstOrder {V : Type*} [Fintype V] (κ : ℝ) (θ : ℝ → ℝ → ℝ)
    (ρ : ℝ → V → ℝ) : Prop where
  prob : ∀ t ≥ 0, IsProbDist (ρ t)
  deriv : ∀ t ≥ 0, ∀ j : V,
    HasDerivAt (fun s ↦ ρ s j) (κ * ∑ k : V, θ (ρ t j) (ρ t k) * (ρ t j - ρ t k)) t

/-- Equivalence between `SolvesGraphFirstOrder (⊤ : SimpleGraph V)` and
`SolvesCompleteFirstOrder`: on the complete graph `G = ⊤`, the neighborhood sum equals the full
vertex sum because `(ρ_j - ρ_j) = 0`. -/
theorem solvesGraphFirstOrder_top_iff {V : Type*} [Fintype V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] {κ : ℝ} {θ : ℝ → ℝ → ℝ} {ρ : ℝ → V → ℝ} :
    SolvesGraphFirstOrder (⊤ : SimpleGraph V) κ θ ρ ↔ SolvesCompleteFirstOrder κ θ ρ := by
  have hsum : ∀ t j, (∑ l ∈ (⊤ : SimpleGraph V).neighborFinset j,
      θ (ρ t j) (ρ t l) * (ρ t j - ρ t l)) =
      ∑ k : V, θ (ρ t j) (ρ t k) * (ρ t j - ρ t k) := by
    intro t j
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj] at hl
    have hlj : l = j := by tauto
    subst hlj; simp
  constructor
  · intro h
    refine ⟨h.prob, fun t ht j ↦ ?_⟩
    rw [← hsum t j]
    exact h.deriv t ht j
  · intro h
    refine ⟨h.prob, fun t ht j ↦ ?_⟩
    rw [hsum t j]
    exact h.deriv t ht j

/-- Equilibrium stratum `ℰ_m` on `V` (, line 427): probability distributions taking
value `1/m` on a subset of cardinality `m` and `0` elsewhere. -/
def equilibriumSetCard {V : Type*} [Fintype V] (m : ℕ) : Set (V → ℝ) :=
  {ρ | IsProbDist ρ ∧ ∃ s : Finset V, s.card = m ∧
    ∀ i, ρ i = @ite ℝ (i ∈ s) (Classical.propDecidable _) ((1 : ℝ) / m) 0}

lemma equilibriumSetCard_def {V : Type*} [Fintype V] (m : ℕ) :
    equilibriumSetCard (V := V) m =
      {ρ | IsProbDist ρ ∧ ∃ s : Finset V, s.card = m ∧
        ∀ i, ρ i = @ite ℝ (i ∈ s) (Classical.propDecidable _) ((1 : ℝ) / m) 0} := by
  unfold equilibriumSetCard; rfl

/-- Complete-graph equilibrium set `ℰ = ⋃_{m=1}^n ℰ_m` (, line 425). -/
def completeEquilibriumSet (V : Type*) [Fintype V] : Set (V → ℝ) :=
  ⋃ m ∈ Icc 1 (Fintype.card V), equilibriumSetCard (V := V) m

lemma completeEquilibriumSet_def (V : Type*) [Fintype V] :
    completeEquilibriumSet V =
      ⋃ m ∈ Icc 1 (Fintype.card V), equilibriumSetCard (V := V) m := by
  unfold completeEquilibriumSet; rfl

/-- General-graph equilibrium set: probability distributions `ρ` such that every edge `(j, l)` of
`G` has `ρ_j = ρ_l` or `min(ρ_j, ρ_l) = 0` (`\eqref{F-14}`). -/
def graphEquilibriumSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set (V → ℝ) :=
  {ρ | IsProbDist ρ ∧ ∀ j l, G.Adj j l → ρ j = ρ l ∨ min (ρ j) (ρ l) = 0}

lemma graphEquilibriumSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphEquilibriumSet G =
      {ρ | IsProbDist ρ ∧ ∀ j l, G.Adj j l → ρ j = ρ l ∨ min (ρ j) (ρ l) = 0} := by
  unfold graphEquilibriumSet; rfl

/-- On the complete graph `G = ⊤`, `graphEquilibriumSet (⊤ : SimpleGraph V)` equals
`completeEquilibriumSet V = ⋃_{m=1}^n ℰ_m`. -/
theorem graphEquilibriumSet_top_eq_completeEquilibriumSet (V : Type*) [Fintype V] :
    graphEquilibriumSet (⊤ : SimpleGraph V) = completeEquilibriumSet V := by
  classical
  ext ρ
  rw [graphEquilibriumSet_def, completeEquilibriumSet_def]
  simp only [mem_ofPred_eq, mem_iUnion, mem_Icc, exists_prop]
  constructor
  · rintro ⟨hρ, hadj⟩
    set s : Finset V := Finset.univ.filter fun j ↦ ρ j ≠ 0
    have hs_ne : s.Nonempty := by
      rcases hρ.exists_pos with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.ne'⟩⟩
    have hm1 : 1 ≤ s.card := Finset.one_le_card.mpr hs_ne
    have hm2 : s.card ≤ Fintype.card V := Finset.card_le_univ s
    have hconst : ∀ j ∈ s, ∀ k ∈ s, ρ j = ρ k := by
      intro j hj k hk
      by_cases hjk : j = k
      · rw [hjk]
      · have hne_j : ρ j ≠ 0 := (Finset.mem_filter.mp hj).2
        have hne_k : ρ k ≠ 0 := (Finset.mem_filter.mp hk).2
        rcases hadj j k hjk with heq | hmin
        · exact heq
        · exfalso
          have hpos_min : 0 < min (ρ j) (ρ k) :=
            lt_min (lt_of_le_of_ne (hρ.nonneg j) hne_j.symm)
              (lt_of_le_of_ne (hρ.nonneg k) hne_k.symm)
          linarith
    have hval : ∀ j ∈ s, ρ j = (1 : ℝ) / s.card := by
      intro j hj
      have hsum_s : ∑ k ∈ s, ρ k = 1 := by
        rw [← hρ.sum_eq_one]
        refine Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ ?_
        by_contra hne
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have hsum_const : ∑ k ∈ s, ρ k = (s.card : ℝ) * ρ j := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun k hk ↦ hconst k hk j hj
      have hcard_pos : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hsum_const] at hsum_s
      field_simp [hcard_pos]
      linarith
    refine ⟨s.card, ⟨hm1, hm2⟩, hρ, s, rfl, fun i ↦ ?_⟩
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, hval i hi]
    · rw [ite_eq_right hi]
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  · rintro ⟨m, ⟨_, _⟩, hρ, s, _, hval⟩
    refine ⟨hρ, fun j l _ ↦ ?_⟩
    by_cases hj : j ∈ s <;> by_cases hl : l ∈ s
    · left; rw [hval j, ite_eq_left hj, hval l, ite_eq_left hl]
    · right
      have h0 : ρ l = 0 := by rw [hval l, ite_eq_right hl]
      rw [h0, min_eq_right (hρ.nonneg j)]
    · right
      have h0 : ρ j = 0 := by rw [hval j, ite_eq_right hj]
      rw [h0, min_eq_left (hρ.nonneg l)]
    · left
      rw [hval j, hval l, ite_eq_right hj, ite_eq_right hl]

end FirstOrderDynamics

section HamiltonianSystem

/-- Discrete Wasserstein Hamiltonian (, line 822):
`ℋ(ρ, S) = (1/4) ∑_{(i,j) ∈ E} ω_{ij} θ(ρ_i, ρ_j) ((S_i - S_j)² - (∂_i ℱ(ρ) - ∂_j ℱ(ρ))²)`,
where `(i, j) ∈ E` ranges over ordered adjacent pairs `G.Adj i j`. -/
noncomputable def discreteHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : V → V → ℝ) (θ : ℝ → ℝ → ℝ)
    (F : (V → ℝ) → ℝ) (ρ S : V → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : V, ∑ j ∈ G.neighborFinset i,
    ω i j * θ (ρ i) (ρ j) * ((S i - S j) ^ 2 - (partialDeriv F ρ i - partialDeriv F ρ j) ^ 2)

lemma discreteHamiltonian_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : V → V → ℝ) (θ : ℝ → ℝ → ℝ)
    (F : (V → ℝ) → ℝ) (ρ S : V → ℝ) :
    discreteHamiltonian G ω θ F ρ S =
      (1 / 4 : ℝ) * ∑ i : V, ∑ j ∈ G.neighborFinset i,
        ω i j * θ (ρ i) (ρ j) *
          ((S i - S j) ^ 2 - (partialDeriv F ρ i - partialDeriv F ρ j) ^ 2) := by
  unfold discreteHamiltonian; rfl

/-- Discrete Wasserstein Hamiltonian ODE system (`\eqref{D-10}`) on a finite simple graph `G`:
`dρ_j/dt = ∑_{l ∈ N_j} ω_{jl} (S_j - S_l) θ_{jl}` and
`dS_j/dt + (1/2) ∑_{l ∈ N_j} ω_{jl} (S_j - S_l)² ∂_1 θ_{jl} =`
`  ∂_j ((1/2) ∑_{(k,l) ∈ E} (ω_{kl}/2) (∂_k ℱ - ∂_l ℱ)² θ_{kl})`. -/
structure SolvesDiscreteHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : V → V → ℝ) (θ : ℝ → ℝ → ℝ)
    (F : (V → ℝ) → ℝ) (ρ S : ℝ → V → ℝ) : Prop where
  deriv_rho : ∀ t ≥ 0, ∀ j : V,
    HasDerivAt (fun s ↦ ρ s j)
      (∑ l ∈ G.neighborFinset j, ω j l * (S t j - S t l) * θ (ρ t j) (ρ t l)) t
  deriv_S : ∀ t ≥ 0, ∀ j : V,
    HasDerivAt (fun s ↦ S s j)
      (-(1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset j,
          ω j l * (S t j - S t l) ^ 2 * partialTheta1 θ (ρ t j) (ρ t l) +
        partialDeriv (fun η ↦
          (1 / 2 : ℝ) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
            (ω k l / 2) * (partialDeriv F η k - partialDeriv F η l) ^ 2 * θ (η k) (η l))
          (ρ t) j) t

/-- Complete-graph unit-weight second-order Kuramoto ODE system (`\eqref{F-4}`) with potential
`ℱ_n(ρ) = -(κ/2) ∑ ρ_i²` (`L_n = 1`), where `θ_{ii} = ρ_i` gives zero diagonal contribution. -/
structure SolvesCompleteSecondOrder {V : Type*} [Fintype V] [DecidableEq V]
    (κ : ℝ) (θ : ℝ → ℝ → ℝ) (ρ S : ℝ → V → ℝ) : Prop where
  deriv_rho : ∀ t ≥ 0, ∀ j : V,
    HasDerivAt (fun s ↦ ρ s j)
      (∑ l : V, (S t j - S t l) * θ (ρ t j) (ρ t l)) t
  deriv_S : ∀ t ≥ 0, ∀ j : V,
    HasDerivAt (fun s ↦ S s j)
      (-(1 / 2 : ℝ) * ∑ l : V, (S t j - S t l) ^ 2 * partialTheta1 θ (ρ t j) (ρ t l) +
        partialDeriv (fun η ↦
          (κ ^ 2 / 4) * ∑ k : V, ∑ l : V, (η k - η l) ^ 2 * θ (η k) (η l)) (ρ t) j) t

/-- On the complete graph `G = ⊤` with unit edge weights `ω ≡ 1` and
`ℱ = kuramotoGraphPotential κ 1`, the general Hamiltonian system `\eqref{D-10}` reduces to
`\eqref{F-4}`. -/
theorem solvesDiscreteHamiltonian_top_iff_completeSecondOrder {V : Type*} [Fintype V]
    [DecidableEq V] [DecidableRel (⊤ : SimpleGraph V).Adj] {κ : ℝ} {θ : ℝ → ℝ → ℝ}
    {ρ S : ℝ → V → ℝ} :
    SolvesDiscreteHamiltonian (⊤ : SimpleGraph V) (fun _ _ ↦ 1) θ
        (kuramotoGraphPotential κ 1) ρ S ↔
      SolvesCompleteSecondOrder κ θ ρ S := by
  have hrho_sum : ∀ t j, (∑ l ∈ (⊤ : SimpleGraph V).neighborFinset j,
      (1 : ℝ) * (S t j - S t l) * θ (ρ t j) (ρ t l)) =
      ∑ l : V, (S t j - S t l) * θ (ρ t j) (ρ t l) := by
    intro t j
    simp only [one_mul]
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj] at hl
    have hlj : l = j := by tauto
    subst hlj; simp
  have hS_sum1 : ∀ t j, (∑ l ∈ (⊤ : SimpleGraph V).neighborFinset j,
      (1 : ℝ) * (S t j - S t l) ^ 2 * partialTheta1 θ (ρ t j) (ρ t l)) =
      ∑ l : V, (S t j - S t l) ^ 2 * partialTheta1 θ (ρ t j) (ρ t l) := by
    intro t j
    simp only [one_mul]
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj] at hl
    have hlj : l = j := by tauto
    subst hlj; simp
  have hpot_eq : (fun η : V → ℝ ↦
      (1 / 2 : ℝ) * ∑ k : V, ∑ l ∈ (⊤ : SimpleGraph V).neighborFinset k,
        ((1 : ℝ) / 2) * (partialDeriv (kuramotoGraphPotential κ 1) η k -
          partialDeriv (kuramotoGraphPotential κ 1) η l) ^ 2 * θ (η k) (η l)) =
      (fun η : V → ℝ ↦ (κ ^ 2 / 4) * ∑ k : V, ∑ l : V, (η k - η l) ^ 2 * θ (η k) (η l)) := by
    ext η
    have hinner : ∀ k : V, (∑ l ∈ (⊤ : SimpleGraph V).neighborFinset k,
        ((1 : ℝ) / 2) * (partialDeriv (kuramotoGraphPotential κ 1) η k -
          partialDeriv (kuramotoGraphPotential κ 1) η l) ^ 2 * θ (η k) (η l)) =
        (κ ^ 2 / 2) * ∑ l : V, (η k - η l) ^ 2 * θ (η k) (η l) := by
      intro k
      have hterm : ∀ l : V,
          ((1 : ℝ) / 2) * (partialDeriv (kuramotoGraphPotential κ 1) η k -
            partialDeriv (kuramotoGraphPotential κ 1) η l) ^ 2 * θ (η k) (η l) =
          (κ ^ 2 / 2) * ((η k - η l) ^ 2 * θ (η k) (η l)) := by
        intro l
        simp only [partialDeriv_kuramotoGraphPotential, one_pow, mul_one]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj] at hl
      have hlk : l = k := by tauto
      subst hlk; simp
    simp_rw [hinner, ← Finset.mul_sum]
    ring
  constructor
  · intro h
    refine ⟨fun t ht j ↦ ?_, fun t ht j ↦ ?_⟩
    · rw [← hrho_sum t j]; exact h.deriv_rho t ht j
    · rw [← hS_sum1 t j, ← hpot_eq]; exact h.deriv_S t ht j
  · intro h
    refine ⟨fun t ht j ↦ ?_, fun t ht j ↦ ?_⟩
    · rw [hrho_sum t j]; exact h.deriv_rho t ht j
    · rw [hS_sum1 t j, hpot_eq]; exact h.deriv_S t ht j

/-- For a symmetric edge weight `θ` (`C¹`) and symmetric graph weights `ω`, the discrete
Hamiltonian `ℋ(ρ, S)` is conserved along any solution of `\eqref{D-10}`:
`ℋ(ρ(t), S(t)) = ℋ(ρ(0), S(0))` for all `t ≥ 0`. (The canonical Hamilton partial-derivative
equations `\eqref{D-11-1}` are proved in `solvesDiscreteHamiltonian_canonical_eqs` below.) -/
theorem discreteHamiltonian_eq_const {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ω : V → V → ℝ} {θ : ℝ → ℝ → ℝ}
    {F : (V → ℝ) → ℝ} {ρ S : ℝ → V → ℝ} (hω : ∀ i j, ω i j = ω j i)
    (hθsym : ∀ x y, θ x y = θ y x) (hθdiff : Differentiable ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2))
    (hF : ContDiff ℝ 2 F) (hsol : SolvesDiscreteHamiltonian G ω θ F ρ S) {t : ℝ}
    (ht : 0 ≤ t) :
    discreteHamiltonian G ω θ F (ρ t) (S t) = discreteHamiltonian G ω θ F (ρ 0) (S 0) := by
  have hFpart : ∀ i : V, Differentiable ℝ (fun η : V → ℝ ↦ partialDeriv F η i) := by
    intro i
    have hf : Differentiable ℝ (fderiv ℝ F) :=
      (hF.fderiv_right (m := 1) (by decide)).differentiable (by decide)
    have happ : (fun η : V → ℝ ↦ partialDeriv F η i) =
        fun η ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : V → ℝ)) (fderiv ℝ F η) := by
      ext η
      rw [partialDeriv_def, ContinuousLinearMap.apply_apply]
    rw [happ]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : V → ℝ)).differentiable.comp hf
  have hθcomp : ∀ i j : V, Differentiable ℝ (fun η : V → ℝ ↦ θ (η i) (η j)) := by
    intro i j
    exact hθdiff.comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).differentiable).prodMk
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).differentiable))
  have hderiv_zero : ∀ s ≥ 0,
      HasDerivAt (fun u ↦ discreteHamiltonian G ω θ F (ρ u) (S u)) 0 s := by
    intro s hs
    have h_theta : ∀ i j : V,
        HasDerivAt (fun u ↦ θ (ρ u i) (ρ u j))
          (partialTheta1 θ (ρ s i) (ρ s j) *
              (∑ l ∈ G.neighborFinset i, ω i l * (S s i - S s l) * θ (ρ s i) (ρ s l)) +
           partialTheta2 θ (ρ s i) (ρ s j) *
              (∑ l ∈ G.neighborFinset j, ω j l * (S s j - S s l) * θ (ρ s j) (ρ s l))) s :=
      fun i j ↦ hasDerivAt_theta_comp (hθdiff (ρ s i, ρ s j))
        (hsol.deriv_rho s hs i) (hsol.deriv_rho s hs j)
    let VF : (V → ℝ) → ℝ := fun η ↦ (1 / 2 : ℝ) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
      (ω k l / 2) * (partialDeriv F η k - partialDeriv F η l) ^ 2 * θ (η k) (η l)
    have h_S_sq : ∀ i j : V,
        HasDerivAt (fun u ↦ (S u i - S u j) ^ 2)
          (2 * (S s i - S s j) *
            ((-(1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset i,
                ω i l * (S s i - S s l) ^ 2 * partialTheta1 θ (ρ s i) (ρ s l) +
              partialDeriv VF (ρ s) i) -
             (-(1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset j,
                ω j l * (S s j - S s l) ^ 2 * partialTheta1 θ (ρ s j) (ρ s l) +
              partialDeriv VF (ρ s) j))) s := by
      intro i j
      have hsub : HasDerivAt (fun u ↦ S u i - S u j)
          ((-(1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset i,
              ω i l * (S s i - S s l) ^ 2 * partialTheta1 θ (ρ s i) (ρ s l) +
            partialDeriv VF (ρ s) i) -
           (-(1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset j,
              ω j l * (S s j - S s l) ^ 2 * partialTheta1 θ (ρ s j) (ρ s l) +
            partialDeriv VF (ρ s) j)) s :=
        (hsol.deriv_S s hs i).sub (hsol.deriv_S s hs j)
      have hp : HasDerivAt (fun u ↦ (S u i - S u j) ^ 2) _ s := hsub.pow 2
      exact hp.congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    let KS : ℝ → ℝ := fun u ↦ (1 / 4 : ℝ) * ∑ i : V, ∑ j ∈ G.neighborFinset i,
      ω i j * θ (ρ u i) (ρ u j) * (S u i - S u j) ^ 2
    have hVF_diff : DifferentiableAt ℝ VF (ρ s) := by
      refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun k _ ↦
        DifferentiableAt.fun_sum fun l _ ↦ ?_) _
      exact (DifferentiableAt.const_mul (((hFpart k (ρ s)).sub (hFpart l (ρ s))).pow 2) _).mul
        (hθcomp k l (ρ s))
    have hVF_deriv : HasDerivAt (fun u ↦ VF (ρ u))
        (∑ k : V, partialDeriv VF (ρ s) k *
          (∑ l ∈ G.neighborFinset k, ω k l * (S s k - S s l) * θ (ρ s k) (ρ s l))) s :=
      hasDerivAt_comp_pi (F := VF) (ρ := ρ)
        (ρ' := fun t j ↦ ∑ l ∈ G.neighborFinset j, ω j l * (S t j - S t l) * θ (ρ t j) (ρ t l))
        hVF_diff (hsol.deriv_rho s hs)
    have hKS_deriv : HasDerivAt KS
        ((1 / 4 : ℝ) * ∑ i : V, ∑ j ∈ G.neighborFinset i, ω i j *
          ((partialTheta1 θ (ρ s i) (ρ s j) *
              (∑ l ∈ G.neighborFinset i, ω i l * (S s i - S s l) * θ (ρ s i) (ρ s l)) +
            partialTheta2 θ (ρ s i) (ρ s j) *
              (∑ l ∈ G.neighborFinset j, ω j l * (S s j - S s l) * θ (ρ s j) (ρ s l))) *
            (S s i - S s j) ^ 2 +
           θ (ρ s i) (ρ s j) * (2 * (S s i - S s j) *
            ((-(1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset i,
                ω i l * (S s i - S s l) ^ 2 * partialTheta1 θ (ρ s i) (ρ s l) +
              partialDeriv VF (ρ s) i) -
             (-(1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset j,
                ω j l * (S s j - S s l) ^ 2 * partialTheta1 θ (ρ s j) (ρ s l) +
              partialDeriv VF (ρ s) j))))) s := by
      have hterm_d : ∀ i j : V,
          HasDerivAt (fun u ↦ ω i j * θ (ρ u i) (ρ u j) * (S u i - S u j) ^ 2)
            ((ω i j * (partialTheta1 θ (ρ s i) (ρ s j) *
                (∑ l ∈ G.neighborFinset i, ω i l * (S s i - S s l) * θ (ρ s i) (ρ s l)) +
              partialTheta2 θ (ρ s i) (ρ s j) *
                (∑ l ∈ G.neighborFinset j, ω j l * (S s j - S s l) * θ (ρ s j) (ρ s l)))) *
              (S s i - S s j) ^ 2 +
             ω i j * θ (ρ s i) (ρ s j) * (2 * (S s i - S s j) *
              ((-(1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset i,
                  ω i l * (S s i - S s l) ^ 2 * partialTheta1 θ (ρ s i) (ρ s l) +
                partialDeriv VF (ρ s) i) -
               (-(1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset j,
                  ω j l * (S s j - S s l) ^ 2 * partialTheta1 θ (ρ s j) (ρ s l) +
                partialDeriv VF (ρ s) j)))) s :=
        fun i j ↦ ((h_theta i j).const_mul (ω i j)).mul (h_S_sq i j)
      have hsum_d : HasDerivAt (fun u ↦ ∑ i : V, ∑ j ∈ G.neighborFinset i,
          ω i j * θ (ρ u i) (ρ u j) * (S u i - S u j) ^ 2) _ s :=
        HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hterm_d i j
      refine (hsum_d.const_mul (1 / 4 : ℝ)).congr_deriv ?_
      change (1 / 4 : ℝ) * ∑ i : V, ∑ j ∈ G.neighborFinset i, _ =
        (1 / 4 : ℝ) * ∑ i : V, ∑ j ∈ G.neighborFinset i, _
      refine congrArg ((1 / 4 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring)
    have hH_split : (fun u ↦ discreteHamiltonian G ω θ F (ρ u) (S u)) =
        fun u ↦ KS u - VF (ρ u) := by
      ext u
      simp only [discreteHamiltonian_def, KS, VF]
      have hinner_split : ∀ i : V,
          (∑ j ∈ G.neighborFinset i, ω i j * θ (ρ u i) (ρ u j) *
            ((S u i - S u j) ^ 2 - (partialDeriv F (ρ u) i - partialDeriv F (ρ u) j) ^ 2)) =
          (∑ j ∈ G.neighborFinset i, ω i j * θ (ρ u i) (ρ u j) * (S u i - S u j) ^ 2) -
          (∑ j ∈ G.neighborFinset i, ω i j * θ (ρ u i) (ρ u j) *
            (partialDeriv F (ρ u) i - partialDeriv F (ρ u) j) ^ 2) := by
        intro i
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hinner_split, Finset.sum_sub_distrib, mul_sub]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hH_split]
    refine (hKS_deriv.sub hVF_deriv).congr_deriv ?_
    let r' : V → ℝ := fun k ↦
      ∑ l ∈ G.neighborFinset k, ω k l * (S s k - S s l) * θ (ρ s k) (ρ s l)
    let p : V → ℝ := fun k ↦
      ∑ l ∈ G.neighborFinset k, ω k l * (S s k - S s l) ^ 2 * partialTheta1 θ (ρ s k) (ρ s l)
    let v : V → ℝ := fun k ↦ partialDeriv VF (ρ s) k
    have hsym_pair : ∀ (f : V → V → ℝ),
        (∑ i : V, ∑ j ∈ G.neighborFinset i, f i j) =
        ∑ j : V, ∑ i ∈ G.neighborFinset j, f i j := by
      intro f
      simp only [Finset.sum_sigma']
      refine Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1⟩) (fun x ↦ ⟨x.2, x.1⟩)
        (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_sigma, Finset.mem_univ, SimpleGraph.mem_neighborFinset,
          true_and] at hx ⊢
        exact hx.symm
      · simp only [Finset.mem_sigma, Finset.mem_univ, SimpleGraph.mem_neighborFinset,
          true_and] at hx ⊢
        exact hx.symm
    have h1 : (∑ i : V, ∑ j ∈ G.neighborFinset i,
        ω i j * partialTheta1 θ (ρ s i) (ρ s j) * r' i * (S s i - S s j) ^ 2) =
        ∑ i : V, r' i * p i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [p, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ i : V, ∑ j ∈ G.neighborFinset i,
        ω i j * partialTheta2 θ (ρ s i) (ρ s j) * r' j * (S s i - S s j) ^ 2) =
        ∑ j : V, r' j * p j := by
      rw [hsym_pair]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [p, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hω i j, partialTheta2_eq_partialTheta1_swap hθsym (ρ s i) (ρ s j)]
      ring
    have h3 : (∑ i : V, ∑ j ∈ G.neighborFinset i,
        ω i j * θ (ρ s i) (ρ s j) * (S s i - S s j) *
          (-(1 / 2 : ℝ) * p i + v i)) =
        ∑ i : V, r' i * (-(1 / 2 : ℝ) * p i + v i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [r', Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h4 : (∑ i : V, ∑ j ∈ G.neighborFinset i,
        ω i j * θ (ρ s i) (ρ s j) * (S s i - S s j) *
          (-(1 / 2 : ℝ) * p j + v j)) =
        -∑ j : V, r' j * (-(1 / 2 : ℝ) * p j + v j) := by
      rw [hsym_pair, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [r', Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hω i j, hθsym (ρ s i) (ρ s j)]
      ring
    have hexpand : (1 / 4 : ℝ) * (∑ i : V, ∑ j ∈ G.neighborFinset i, ω i j *
        ((partialTheta1 θ (ρ s i) (ρ s j) * r' i +
          partialTheta2 θ (ρ s i) (ρ s j) * r' j) * (S s i - S s j) ^ 2 +
         θ (ρ s i) (ρ s j) * (2 * (S s i - S s j) *
          ((-(1 / 2 : ℝ) * p i + v i) - (-(1 / 2 : ℝ) * p j + v j))))) =
        ∑ k : V, v k * r' k := by
      have hid : (∑ i : V, ∑ j ∈ G.neighborFinset i, ω i j *
          ((partialTheta1 θ (ρ s i) (ρ s j) * r' i +
            partialTheta2 θ (ρ s i) (ρ s j) * r' j) * (S s i - S s j) ^ 2 +
           θ (ρ s i) (ρ s j) * (2 * (S s i - S s j) *
            ((-(1 / 2 : ℝ) * p i + v i) - (-(1 / 2 : ℝ) * p j + v j))))) =
          (∑ i : V, ∑ j ∈ G.neighborFinset i,
            ω i j * partialTheta1 θ (ρ s i) (ρ s j) * r' i * (S s i - S s j) ^ 2) +
          (∑ i : V, ∑ j ∈ G.neighborFinset i,
            ω i j * partialTheta2 θ (ρ s i) (ρ s j) * r' j * (S s i - S s j) ^ 2) +
          2 * ((∑ i : V, ∑ j ∈ G.neighborFinset i,
            ω i j * θ (ρ s i) (ρ s j) * (S s i - S s j) * (-(1 / 2 : ℝ) * p i + v i)) -
          (∑ i : V, ∑ j ∈ G.neighborFinset i,
            ω i j * θ (ρ s i) (ρ s j) * (S s i - S s j) * (-(1 / 2 : ℝ) * p j + v j))) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hid, h1, h2, h3, h4, sub_neg_eq_add]
      have hterm_eq : (∑ i : V, r' i * p i) + (∑ j : V, r' j * p j) +
          2 * (∑ i : V, r' i * (-(1 / 2 : ℝ) * p i + v i) +
            ∑ j : V, r' j * (-(1 / 2 : ℝ) * p j + v j)) =
          ∑ k : V, 4 * (v k * r' k) := by
        simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      calc (1 / 4 : ℝ) * (∑ i : V, r' i * p i + ∑ j : V, r' j * p j +
            2 * (∑ i : V, r' i * (-(1 / 2 : ℝ) * p i + v i) +
              ∑ j : V, r' j * (-(1 / 2 : ℝ) * p j + v j)))
          = (1 / 4 : ℝ) * ∑ k : V, 4 * (v k * r' k) := by rw [hterm_eq]
        _ = ∑ k : V, v k * r' k := by rw [← Finset.mul_sum]; ring
    have hrhs_eq : (1 / 4 : ℝ) * ∑ i : V, ∑ j ∈ G.neighborFinset i, ω i j *
        ((partialTheta1 θ (ρ s i) (ρ s j) *
            (∑ l ∈ G.neighborFinset i, ω i l * (S s i - S s l) * θ (ρ s i) (ρ s l)) +
          partialTheta2 θ (ρ s i) (ρ s j) *
            (∑ l ∈ G.neighborFinset j, ω j l * (S s j - S s l) * θ (ρ s j) (ρ s l))) *
          (S s i - S s j) ^ 2 +
         θ (ρ s i) (ρ s j) * (2 * (S s i - S s j) *
          ((-(1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset i,
              ω i l * (S s i - S s l) ^ 2 * partialTheta1 θ (ρ s i) (ρ s l) +
            partialDeriv VF (ρ s) i) -
           (-(1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset j,
              ω j l * (S s j - S s l) ^ 2 * partialTheta1 θ (ρ s j) (ρ s l) +
            partialDeriv VF (ρ s) j)))) -
        ∑ k : V, partialDeriv VF (ρ s) k *
          (∑ l ∈ G.neighborFinset k, ω k l * (S s k - S s l) * θ (ρ s k) (ρ s l)) = 0 := by
      change _ - ∑ k : V, v k * r' k = 0
      rw [hexpand, sub_self]
    exact hrhs_eq
  have h_const_Ici : ∀ s ∈ Ici (0 : ℝ),
      discreteHamiltonian G ω θ F (ρ s) (S s) = discreteHamiltonian G ω θ F (ρ 0) (S 0) := by
    intro s hs
    have hcont : ContinuousOn (fun u ↦ discreteHamiltonian G ω θ F (ρ u) (S u)) (Icc 0 s) := by
      intro u hu
      exact ((hderiv_zero u hu.1).continuousAt).continuousWithinAt
    rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hpos
    · rfl
    · obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope
        (fun u ↦ discreteHamiltonian G ω θ F (ρ u) (S u)) (fun _ ↦ (0 : ℝ)) hpos hcont
        (fun u hu ↦ hderiv_zero u hu.1.le)
      have hne : s - 0 ≠ 0 := sub_ne_zero.mpr hpos.ne'
      have hdiv0 : (discreteHamiltonian G ω θ F (ρ s) (S s) -
          discreteHamiltonian G ω θ F (ρ 0) (S 0)) / (s - 0) = 0 := hc_eq.symm
      rw [div_eq_zero_iff] at hdiv0
      rcases hdiv0 with hsub | h0
      · exact sub_eq_zero.mp hsub
      · exact absurd h0 hne
  exact h_const_Ici t ht

/-- Partial derivative of the discrete Hamiltonian `ℋ(ρ, S)` with respect to `S_j`
(first equation of `\eqref{D-11-1}`):
`∂_{S_j} ℋ(ρ, S) = ∑_{l ∈ N(j)} ω_{jl} (S_j - S_l) θ(ρ_j, ρ_l)`. -/
theorem partialDeriv_discreteHamiltonian_S {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ω : V → V → ℝ} {θ : ℝ → ℝ → ℝ}
    (F : (V → ℝ) → ℝ) (hω : ∀ i j, ω i j = ω j i) (hθsym : ∀ x y, θ x y = θ y x)
    (ρ S : V → ℝ) (j : V) :
    partialDeriv (fun ζ ↦ discreteHamiltonian G ω θ F ρ ζ) S j =
      ∑ l ∈ G.neighborFinset j, ω j l * (S j - S l) * θ (ρ j) (ρ l) := by
  let g : (V → ℝ) → ℝ := fun ζ ↦ discreteHamiltonian G ω θ F ρ ζ
  have hg_diff : DifferentiableAt ℝ g S := by
    have hkin : DifferentiableAt ℝ
        (fun ζ : V → ℝ ↦ (1 / 4 : ℝ) * ∑ i : V, ∑ l ∈ G.neighborFinset i,
          ω i l * θ (ρ i) (ρ l) * (ζ i - ζ l) ^ 2) S := by
      refine DifferentiableAt.const_mul ?_ _
      refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun l _ ↦ ?_
      refine DifferentiableAt.const_mul ?_ _
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).differentiableAt.sub
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) l).differentiableAt).pow 2
    have hEq : g = fun ζ ↦
        (1 / 4 : ℝ) * ∑ i : V, ∑ l ∈ G.neighborFinset i,
          ω i l * θ (ρ i) (ρ l) * (ζ i - ζ l) ^ 2 -
        (1 / 4 : ℝ) * ∑ i : V, ∑ l ∈ G.neighborFinset i,
          ω i l * (partialDeriv F ρ i - partialDeriv F ρ l) ^ 2 * θ (ρ i) (ρ l) := by
      ext ζ; dsimp only [g]; rw [discreteHamiltonian_def]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hEq]
    exact hkin.sub (differentiableAt_const _)
  have hpath : HasDerivAt (fun ε : ℝ ↦ S + ε • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add S
  have hgf : HasFDerivAt g (fderiv ℝ g S) (S + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
    simpa using hg_diff.hasFDerivAt
  have hcomp : HasDerivAt (fun ε : ℝ ↦ g (S + ε • Pi.single j (1 : ℝ)))
      ((fderiv ℝ g S) (Pi.single j (1 : ℝ))) 0 := by
    simpa only [Function.comp_def] using hgf.comp_hasDerivAt 0 hpath
  have hdirect : HasDerivAt (fun ε : ℝ ↦ g (S + ε • Pi.single j (1 : ℝ)))
      ((1 / 4 : ℝ) * ∑ i : V, ∑ l ∈ G.neighborFinset i,
        ω i l * θ (ρ i) (ρ l) *
          (2 * (S i - S l) *
            ((Pi.single j (1 : ℝ) : V → ℝ) i - (Pi.single j (1 : ℝ) : V → ℝ) l))) 0 := by
    have hsum : HasDerivAt
        (fun ε : ℝ ↦ ∑ i : V, ∑ l ∈ G.neighborFinset i,
          ω i l * (S i + ε * (Pi.single j (1 : ℝ) : V → ℝ) i -
            (S l + ε * (Pi.single j (1 : ℝ) : V → ℝ) l)) ^ 2 * θ (ρ i) (ρ l))
        (∑ i : V, ∑ l ∈ G.neighborFinset i,
          ω i l * θ (ρ i) (ρ l) *
            (2 * (S i - S l) *
              ((Pi.single j (1 : ℝ) : V → ℝ) i - (Pi.single j (1 : ℝ) : V → ℝ) l))) 0 := by
      refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
      have hci : HasDerivAt (fun ε : ℝ ↦ S i + ε * (Pi.single j (1 : ℝ) : V → ℝ) i)
          ((Pi.single j (1 : ℝ) : V → ℝ) i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          ((Pi.single j (1 : ℝ) : V → ℝ) i)).const_add (S i)
      have hcl : HasDerivAt (fun ε : ℝ ↦ S l + ε * (Pi.single j (1 : ℝ) : V → ℝ) l)
          ((Pi.single j (1 : ℝ) : V → ℝ) l) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          ((Pi.single j (1 : ℝ) : V → ℝ) l)).const_add (S l)
      have hsq := ((hci.fun_sub hcl).pow 2).const_mul (ω i l) |>.mul_const (θ (ρ i) (ρ l))
      convert hsq using 1
      simp only [zero_mul, add_zero, Nat.cast_ofNat]
      ring
    have hfull := (hsum.const_mul (1 / 4 : ℝ)).sub_const
      ((1 / 4 : ℝ) * ∑ i : V, ∑ l ∈ G.neighborFinset i,
        ω i l * (partialDeriv F ρ i - partialDeriv F ρ l) ^ 2 * θ (ρ i) (ρ l))
    convert hfull using 1
    ext ε
    dsimp only [g]; rw [discreteHamiltonian_def]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have heq : fderiv ℝ g S (Pi.single j (1 : ℝ)) =
      (1 / 4 : ℝ) * ∑ i : V, ∑ l ∈ G.neighborFinset i,
        ω i l * θ (ρ i) (ρ l) *
          (2 * (S i - S l) *
            ((Pi.single j (1 : ℝ) : V → ℝ) i - (Pi.single j (1 : ℝ) : V → ℝ) l)) :=
    hcomp.unique hdirect
  rw [partialDeriv_def, heq]
  have hsplit : ∑ i : V, ∑ l ∈ G.neighborFinset i,
      ω i l * θ (ρ i) (ρ l) *
        (2 * (S i - S l) *
          ((Pi.single j (1 : ℝ) : V → ℝ) i - (Pi.single j (1 : ℝ) : V → ℝ) l)) =
      ∑ i : V, ∑ l ∈ G.neighborFinset i,
        (2 * ω i l * θ (ρ i) (ρ l) * (S i - S l) * (Pi.single j (1 : ℝ) : V → ℝ) i) -
      ∑ i : V, ∑ l ∈ G.neighborFinset i,
        (2 * ω i l * θ (ρ i) (ρ l) * (S i - S l) * (Pi.single j (1 : ℝ) : V → ℝ) l) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hswap : ∑ i : V, ∑ l ∈ G.neighborFinset i,
      (2 * ω i l * θ (ρ i) (ρ l) * (S i - S l) * (Pi.single j (1 : ℝ) : V → ℝ) l) =
      -(∑ i : V, ∑ l ∈ G.neighborFinset i,
        (2 * ω i l * θ (ρ i) (ρ l) * (S i - S l) * (Pi.single j (1 : ℝ) : V → ℝ) i)) := by
    have h1 : ∀ a : V, ∑ b ∈ G.neighborFinset a,
        (2 * ω a b * θ (ρ a) (ρ b) * (S a - S b) * (Pi.single j (1 : ℝ) : V → ℝ) b) =
        ∑ b : V, if G.Adj a b then
          2 * ω a b * θ (ρ a) (ρ b) * (S a - S b) * (Pi.single j (1 : ℝ) : V → ℝ) b else 0 := by
      intro a; rw [← Finset.sum_filter]; congr 1
      ext b; simp [SimpleGraph.mem_neighborFinset]
    have h2 : ∀ a : V, ∑ b ∈ G.neighborFinset a,
        (2 * ω a b * θ (ρ a) (ρ b) * (S a - S b) * (Pi.single j (1 : ℝ) : V → ℝ) a) =
        ∑ b : V, if G.Adj a b then
          2 * ω a b * θ (ρ a) (ρ b) * (S a - S b) * (Pi.single j (1 : ℝ) : V → ℝ) a else 0 := by
      intro a; rw [← Finset.sum_filter]; congr 1
      ext b; simp [SimpleGraph.mem_neighborFinset]
    simp_rw [h1, h2]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hadj : G.Adj l i
    · have hadj' : G.Adj i l := G.adj_symm hadj
      simp only [hadj, hadj', ↓reduceIte, hω l i, hθsym (ρ l) (ρ i)]
      ring
    · have hadj' : ¬G.Adj i l := fun h ↦ hadj (G.adj_symm h)
      simp only [hadj, hadj', ↓reduceIte, neg_zero]
  have hsingle : ∑ i : V, ∑ l ∈ G.neighborFinset i,
      (2 * ω i l * θ (ρ i) (ρ l) * (S i - S l) * (Pi.single j (1 : ℝ) : V → ℝ) i) =
      ∑ l ∈ G.neighborFinset j, (2 * ω j l * θ (ρ j) (ρ l) * (S j - S l)) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsplit, hswap, sub_neg_eq_add, hsingle, ← two_mul]
  calc (1 / 4 : ℝ) * (2 * ∑ l ∈ G.neighborFinset j, 2 * ω j l * θ (ρ j) (ρ l) * (S j - S l))
      = ∑ l ∈ G.neighborFinset j, (1 / 2 : ℝ) * (2 * ω j l * θ (ρ j) (ρ l) * (S j - S l)) := by
        rw [← Finset.mul_sum]; ring
    _ = ∑ l ∈ G.neighborFinset j, ω j l * (S j - S l) * θ (ρ j) (ρ l) := by
        refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Partial derivative of the discrete Hamiltonian `ℋ(ρ, S)` with respect to `ρ_j`
(second equation of `\eqref{D-11-1}`):
`-∂_{ρ_j} ℋ(ρ, S) = -(1/2) ∑_{l ∈ N(j)} ω_{jl} (S_j - S_l)² ∂_1 θ(ρ_j, ρ_l) + ∂_j V_F(ρ)`. -/
theorem partialDeriv_discreteHamiltonian_rho {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ω : V → V → ℝ} {θ : ℝ → ℝ → ℝ}
    {F : (V → ℝ) → ℝ} (hω : ∀ i j, ω i j = ω j i) (hθsym : ∀ x y, θ x y = θ y x)
    (hθdiff : Differentiable ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2)) (hF : ContDiff ℝ 2 F)
    (ρ S : V → ℝ) (j : V) :
    -partialDeriv (fun η ↦ discreteHamiltonian G ω θ F η S) ρ j =
      -(1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset j,
          ω j l * (S j - S l) ^ 2 * partialTheta1 θ (ρ j) (ρ l) +
        partialDeriv (fun η ↦
          (1 / 4 : ℝ) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
            ω k l * (partialDeriv F η k - partialDeriv F η l) ^ 2 * θ (η k) (η l)) ρ j := by
  let T : (V → ℝ) → ℝ := fun η ↦
    (1 / 4 : ℝ) * ∑ i : V, ∑ l ∈ G.neighborFinset i,
      ω i l * (S i - S l) ^ 2 * θ (η i) (η l)
  let VF : (V → ℝ) → ℝ := fun η ↦
    (1 / 4 : ℝ) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
      ω k l * (partialDeriv F η k - partialDeriv F η l) ^ 2 * θ (η k) (η l)
  have hθcomp : ∀ i l : V, Differentiable ℝ (fun η : V → ℝ ↦ θ (η i) (η l)) := fun i l ↦
    hθdiff.comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).differentiable).prodMk
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) l).differentiable))
  have hFpart : ∀ i : V, Differentiable ℝ (fun η : V → ℝ ↦ partialDeriv F η i) := by
    intro i
    have hf : Differentiable ℝ (fderiv ℝ F) :=
      (hF.fderiv_right (m := 1) (by decide)).differentiable (by decide)
    have happ : (fun η : V → ℝ ↦ partialDeriv F η i) =
        fun η ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : V → ℝ)) (fderiv ℝ F η) := by
      ext η; rw [partialDeriv_def, ContinuousLinearMap.apply_apply]
    rw [happ]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : V → ℝ)).differentiable.comp hf
  have hT_diff : DifferentiableAt ℝ T ρ := by
    refine DifferentiableAt.const_mul ?_ _
    refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun l _ ↦ ?_
    exact (hθcomp i l ρ).const_mul _
  have hVF_diff : DifferentiableAt ℝ VF ρ := by
    refine DifferentiableAt.const_mul ?_ _
    refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦ ?_
    exact ((((hFpart k ρ).sub (hFpart l ρ)).pow 2).const_mul _).mul (hθcomp k l ρ)
  have hEq : (fun η ↦ discreteHamiltonian G ω θ F η S) = fun η ↦ T η - VF η := by
    ext η; rw [discreteHamiltonian_def]
    dsimp only [T, VF]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hsub : partialDeriv (fun η ↦ discreteHamiltonian G ω θ F η S) ρ j =
      partialDeriv T ρ j - partialDeriv VF ρ j := by
    rw [hEq, partialDeriv_def, partialDeriv_def, partialDeriv_def,
      fderiv_fun_sub hT_diff hVF_diff, sub_apply]
  rw [hsub]
  have hT_part : partialDeriv T ρ j =
      (1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset j,
        ω j l * (S j - S l) ^ 2 * partialTheta1 θ (ρ j) (ρ l) := by
    have hpath : HasDerivAt (fun ε : ℝ ↦ ρ + ε • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add ρ
    have hTf : HasFDerivAt T (fderiv ℝ T ρ) (ρ + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
      simpa using hT_diff.hasFDerivAt
    have hcomp : HasDerivAt (fun ε : ℝ ↦ T (ρ + ε • Pi.single j (1 : ℝ)))
        ((fderiv ℝ T ρ) (Pi.single j (1 : ℝ))) 0 := by
      simpa only [Function.comp_def] using hTf.comp_hasDerivAt 0 hpath
    have hdirect : HasDerivAt (fun ε : ℝ ↦ T (ρ + ε • Pi.single j (1 : ℝ)))
        ((1 / 4 : ℝ) * ∑ i : V, ∑ l ∈ G.neighborFinset i,
          ω i l * (S i - S l) ^ 2 *
            (partialTheta1 θ (ρ i) (ρ l) * (Pi.single j (1 : ℝ) : V → ℝ) i +
              partialTheta2 θ (ρ i) (ρ l) * (Pi.single j (1 : ℝ) : V → ℝ) l)) 0 := by
      have hsum : HasDerivAt
          (fun ε : ℝ ↦ ∑ i : V, ∑ l ∈ G.neighborFinset i,
            ω i l * (S i - S l) ^ 2 *
              θ (ρ i + ε * (Pi.single j (1 : ℝ) : V → ℝ) i)
                (ρ l + ε * (Pi.single j (1 : ℝ) : V → ℝ) l))
          (∑ i : V, ∑ l ∈ G.neighborFinset i,
            ω i l * (S i - S l) ^ 2 *
              (partialTheta1 θ (ρ i) (ρ l) * (Pi.single j (1 : ℝ) : V → ℝ) i +
                partialTheta2 θ (ρ i) (ρ l) * (Pi.single j (1 : ℝ) : V → ℝ) l)) 0 := by
        refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
        have hci : HasDerivAt (fun ε : ℝ ↦ ρ i + ε * (Pi.single j (1 : ℝ) : V → ℝ) i)
            ((Pi.single j (1 : ℝ) : V → ℝ) i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
            ((Pi.single j (1 : ℝ) : V → ℝ) i)).const_add (ρ i)
        have hcl : HasDerivAt (fun ε : ℝ ↦ ρ l + ε * (Pi.single j (1 : ℝ) : V → ℝ) l)
            ((Pi.single j (1 : ℝ) : V → ℝ) l) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
            ((Pi.single j (1 : ℝ) : V → ℝ) l)).const_add (ρ l)
        have hth := hasDerivAt_theta_comp (by simpa using hθdiff (ρ i, ρ l)) hci hcl
        simpa only [zero_mul, add_zero] using hth.const_mul (ω i l * (S i - S l) ^ 2)
      have hscaled := hsum.const_mul (1 / 4 : ℝ)
      convert hscaled using 1
    have heq : fderiv ℝ T ρ (Pi.single j (1 : ℝ)) =
        (1 / 4 : ℝ) * ∑ i : V, ∑ l ∈ G.neighborFinset i,
          ω i l * (S i - S l) ^ 2 *
            (partialTheta1 θ (ρ i) (ρ l) * (Pi.single j (1 : ℝ) : V → ℝ) i +
              partialTheta2 θ (ρ i) (ρ l) * (Pi.single j (1 : ℝ) : V → ℝ) l) :=
      hcomp.unique hdirect
    rw [partialDeriv_def, heq]
    have hsplit : ∑ i : V, ∑ l ∈ G.neighborFinset i,
        ω i l * (S i - S l) ^ 2 *
          (partialTheta1 θ (ρ i) (ρ l) * (Pi.single j (1 : ℝ) : V → ℝ) i +
            partialTheta2 θ (ρ i) (ρ l) * (Pi.single j (1 : ℝ) : V → ℝ) l) =
        ∑ i : V, ∑ l ∈ G.neighborFinset i,
          (ω i l * (S i - S l) ^ 2 * partialTheta1 θ (ρ i) (ρ l) *
            (Pi.single j (1 : ℝ) : V → ℝ) i) +
        ∑ i : V, ∑ l ∈ G.neighborFinset i,
          (ω i l * (S i - S l) ^ 2 * partialTheta2 θ (ρ i) (ρ l) *
            (Pi.single j (1 : ℝ) : V → ℝ) l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hswap : ∑ i : V, ∑ l ∈ G.neighborFinset i,
        (ω i l * (S i - S l) ^ 2 * partialTheta2 θ (ρ i) (ρ l) *
          (Pi.single j (1 : ℝ) : V → ℝ) l) =
        ∑ i : V, ∑ l ∈ G.neighborFinset i,
          (ω i l * (S i - S l) ^ 2 * partialTheta1 θ (ρ i) (ρ l) *
            (Pi.single j (1 : ℝ) : V → ℝ) i) := by
      have h1 : ∀ a : V, ∑ b ∈ G.neighborFinset a,
          (ω a b * (S a - S b) ^ 2 * partialTheta2 θ (ρ a) (ρ b) *
            (Pi.single j (1 : ℝ) : V → ℝ) b) =
          ∑ b : V, if G.Adj a b then
            ω a b * (S a - S b) ^ 2 * partialTheta2 θ (ρ a) (ρ b) *
              (Pi.single j (1 : ℝ) : V → ℝ) b
          else 0 := by
        intro a; rw [← Finset.sum_filter]; congr 1
        ext b; simp [SimpleGraph.mem_neighborFinset]
      have h2 : ∀ a : V, ∑ b ∈ G.neighborFinset a,
          (ω a b * (S a - S b) ^ 2 * partialTheta1 θ (ρ a) (ρ b) *
            (Pi.single j (1 : ℝ) : V → ℝ) a) =
          ∑ b : V, if G.Adj a b then
            ω a b * (S a - S b) ^ 2 * partialTheta1 θ (ρ a) (ρ b) *
              (Pi.single j (1 : ℝ) : V → ℝ) a
          else 0 := by
        intro a; rw [← Finset.sum_filter]; congr 1
        ext b; simp [SimpleGraph.mem_neighborFinset]
      simp_rw [h1, h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hadj : G.Adj l i
      · have hadj' : G.Adj i l := G.adj_symm hadj
        simp only [hadj, hadj', ↓reduceIte, hω l i, partialTheta2_eq_partialTheta1_swap hθsym]
        ring
      · have hadj' : ¬G.Adj i l := fun h ↦ hadj (G.adj_symm h)
        simp only [hadj, hadj', ↓reduceIte]
    have hsingle : ∑ i : V, ∑ l ∈ G.neighborFinset i,
        (ω i l * (S i - S l) ^ 2 * partialTheta1 θ (ρ i) (ρ l) *
          (Pi.single j (1 : ℝ) : V → ℝ) i) =
        ∑ l ∈ G.neighborFinset j, ω j l * (S j - S l) ^ 2 * partialTheta1 θ (ρ j) (ρ l) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsplit, hswap, hsingle]
    ring
  rw [hT_part]
  ring

/-- Canonical Hamilton equations (`\eqref{D-11-1}`): any solution `(ρ, S)` of `\eqref{D-10}` with
symmetric `ω`, symmetric `C¹` weight `θ`, and `C²` potential `F` satisfies
`dρ_j/dt = ∂_{S_j} ℋ(ρ, S)` and `dS_j/dt = -∂_{ρ_j} ℋ(ρ, S)` for all `t ≥ 0` and `j : V`. -/
theorem solvesDiscreteHamiltonian_canonical_eqs {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ω : V → V → ℝ} {θ : ℝ → ℝ → ℝ}
    {F : (V → ℝ) → ℝ} {ρ S : ℝ → V → ℝ} (hω : ∀ i j, ω i j = ω j i)
    (hθsym : ∀ x y, θ x y = θ y x) (hθdiff : Differentiable ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2))
    (hF : ContDiff ℝ 2 F) (hsol : SolvesDiscreteHamiltonian G ω θ F ρ S) {t : ℝ}
    (ht : 0 ≤ t) (j : V) :
    HasDerivAt (fun s ↦ ρ s j)
        (partialDeriv (fun ζ ↦ discreteHamiltonian G ω θ F (ρ t) ζ) (S t) j) t ∧
      HasDerivAt (fun s ↦ S s j)
        (-partialDeriv (fun η ↦ discreteHamiltonian G ω θ F η (S t)) (ρ t) j) t := by
  refine ⟨?_, ?_⟩
  · rw [partialDeriv_discreteHamiltonian_S G F hω hθsym]
    exact hsol.deriv_rho t ht j
  · rw [partialDeriv_discreteHamiltonian_rho G hω hθsym hθdiff hF]
    have hpot_eq :
        (fun η : V → ℝ ↦ (1 / 4 : ℝ) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
          ω k l * (partialDeriv F η k - partialDeriv F η l) ^ 2 * θ (η k) (η l)) =
        fun η : V → ℝ ↦ (1 / 2 : ℝ) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
          (ω k l / 2) * (partialDeriv F η k - partialDeriv F η l) ^ 2 * θ (η k) (η l) := by
      ext η
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hpot_eq]
    exact hsol.deriv_S t ht j

end HamiltonianSystem

end Papers.arxiv_2203_00142
