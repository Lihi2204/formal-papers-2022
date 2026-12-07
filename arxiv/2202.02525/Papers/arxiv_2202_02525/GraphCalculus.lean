module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to a
   generalized self-dual Chern-Simons equation on finite graphs", arXiv:2202.02525v3,
   https://arxiv.org/abs/2202.02525v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Discrete Graph Calculus, Poincaré Inequality, and Maximum Principle

This module develops the discrete analysis on connected finite weighted graphs needed for the
generalized self-dual Chern–Simons equation of Yuanyang Hu (`arXiv:2202.02525v3`, Section 2):

- **Operators on weighted graphs**: positive weighted connected graphs `IsPositiveWeightedGraph`,
  vertex measure integration `graphIntegral`, graph volume `graphVol`, negative-semidefinite
  discrete Laplacian `graphLaplacian`, carré du champ `carreDuChamp`, gradient norm `gradNorm`,
  $L^p$ norm `lpNorm`, $W^{1,2}(V)$ norm `sobolevNorm`, and normalized Dirac mass `diracMass`.
- **Integration by parts & Section 2 inequalities**: discrete Green identity
  $\int_V \Gamma(u, v)\,d\mu = -\int_V (\Delta u)v\,d\mu$, Poincaré inequality
  (`poincare_inequality`), strictly positive-shift maximum principle (`maxPrinciple_of_pos`,
  requiring the sharp condition $0 < K$ rather than $K \ge 0$, together with an explicit
  counterexample `maxPrinciple_zero_counterexample` for $K = 0$; see
  `README.md#formalization-notes`), and $L^p$ Sobolev embedding (`lpNorm_le_gradNorm`).

## Main declarations

- `IsPositiveWeightedGraph`, `graphIntegral`, `graphVol`, `graphLaplacian`, `carreDuChamp`,
  `gradNorm`, `lpNorm`, `sobolevNorm`, `diracMass`, `criticalLowerBound`
- `IsChernSimonsSolution`, `IsReducedChernSimonsSolution`, `IsReducedSubsolution`
- `poincare_inequality`, `maxPrinciple_of_pos`, `maxPrinciple_zero_counterexample`,
  `lpNorm_le_gradNorm`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02525v3`):
- Section 1, `\eqref{E1}`: `IsChernSimonsSolution`, `criticalLowerBound`
- Section 2, `\eqref{1}`, `\label{2.2}`, `\label{22}`, `\label{24}`:
  `graphLaplacian`, `carreDuChamp`, `gradNorm`, `graphIntegral`, `graphVol`, `lpNorm`,
  `sobolevNorm`, `poincare_inequality`, `maxPrinciple_of_pos`, `lpNorm_le_gradNorm`
- Section 3, `\eqref{6}`, `\label{s}`:
  `IsReducedChernSimonsSolution`, `IsReducedSubsolution`,
  `isReducedChernSimonsSolution_iff_isChernSimonsSolution`
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2202_02525

/-! ### 1. Positive Weighted Graphs and Discrete Operators -/

section Definitions

/-- A connected finite simple graph `G` equipped with symmetric strictly positive edge weights
`w` along edges of `G` and a strictly positive vertex measure `μ`. -/
def IsPositiveWeightedGraph {V : Type*} (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) : Prop :=
  G.Connected ∧
    (∀ x y : V, G.Adj x y → w x y = w y x) ∧
    (∀ x y : V, G.Adj x y → 0 < w x y) ∧
    (∀ x : V, 0 < μ x)

/-- Definitional equality for `IsPositiveWeightedGraph`. -/
theorem isPositiveWeightedGraph_def {V : Type*} (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) :
    IsPositiveWeightedGraph G w μ =
      (G.Connected ∧
        (∀ x y : V, G.Adj x y → w x y = w y x) ∧
        (∀ x y : V, G.Adj x y → 0 < w x y) ∧
        (∀ x : V, 0 < μ x)) := rfl

/-- Discrete integral $\int_V u\,d\mu = \sum_{x \in V} \mu(x) u(x)$. -/
def graphIntegral {V : Type*} [Fintype V] (μ : V → ℝ) (u : V → ℝ) : ℝ :=
  ∑ x : V, μ x * u x

/-- Definitional equality for `graphIntegral`. -/
theorem graphIntegral_def {V : Type*} [Fintype V] (μ : V → ℝ) (u : V → ℝ) :
    graphIntegral μ u = ∑ x : V, μ x * u x := rfl

/-- Total volume $\mathrm{Vol}(V) = \sum_{x \in V} \mu(x)$. -/
def graphVol {V : Type*} [Fintype V] (μ : V → ℝ) : ℝ :=
  ∑ x : V, μ x

/-- Definitional equality for `graphVol`. -/
theorem graphVol_def {V : Type*} [Fintype V] (μ : V → ℝ) :
    graphVol μ = ∑ x : V, μ x := rfl

/-- Discrete Laplacian $\Delta u(x) = \frac{1}{\mu(x)} \sum_{y \sim x} w_{yx}(u(y) - u(x))$. -/
noncomputable def graphLaplacian {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ) (x : V) : ℝ := by
  classical
  exact (μ x)⁻¹ * ∑ y : V with G.Adj x y, w y x * (u y - u x)

/-- Definitional equality for `graphLaplacian`. -/
theorem graphLaplacian_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ) (x : V) :
    graphLaplacian G w μ u x =
      @Finset.sum V ℝ _ (Finset.univ.filter (fun y ↦ @Decidable.decide (G.Adj x y)
        (Classical.propDecidable _))) (fun y ↦ w y x * (u y - u x)) * (μ x)⁻¹ := by
  classical
  simp only [graphLaplacian, mul_comm]
  congr 1

/-- Discrete gradient form (carré du champ)
$\Gamma(u, v)(x) = \frac{1}{2\mu(x)} \sum_{y \sim x} w_{xy}(u(y) - u(x))(v(y) - v(x))$. -/
noncomputable def carreDuChamp {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) (u v : V → ℝ) (x : V) : ℝ := by
  classical
  exact (2 * μ x)⁻¹ * ∑ y : V with G.Adj x y, w x y * (u y - u x) * (v y - v x)

/-- Definitional equality for `carreDuChamp`. -/
theorem carreDuChamp_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) (u v : V → ℝ) (x : V) :
    carreDuChamp G w μ u v x =
      (2 * μ x)⁻¹ * @Finset.sum V ℝ _ (Finset.univ.filter (fun y ↦ @Decidable.decide (G.Adj x y)
        (Classical.propDecidable _))) (fun y ↦ w x y * (u y - u x) * (v y - v x)) := by
  classical
  rfl

/-- Length of the discrete gradient $|\nabla u|(x) = \sqrt{\Gamma(u)(x)}$. -/
noncomputable def gradNorm {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ) (x : V) : ℝ :=
  Real.sqrt (carreDuChamp G w μ u u x)

/-- Definitional equality for `gradNorm`. -/
theorem gradNorm_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ) (x : V) :
    gradNorm G w μ u x = Real.sqrt (carreDuChamp G w μ u u x) := rfl

/-- Discrete $L^p(V, \mu)$ norm $\|u\|_p = \left(\int_V |u|^p\,d\mu\right)^{1/p}$. -/
noncomputable def lpNorm {V : Type*} [Fintype V] (μ : V → ℝ) (p : ℝ) (u : V → ℝ) : ℝ :=
  (graphIntegral μ (fun x ↦ |u x| ^ p)) ^ (1 / p)

/-- Definitional equality for `lpNorm`. -/
theorem lpNorm_def {V : Type*} [Fintype V] (μ : V → ℝ) (p : ℝ) (u : V → ℝ) :
    lpNorm μ p u = (graphIntegral μ (fun x ↦ |u x| ^ p)) ^ (1 / p) := rfl

/-- Discrete $W^{1,2}(V)$ Sobolev norm
$\|u\|_{W^{1,2}(V)} = \left(\int_V (|\nabla u|^2 + u^2)\,d\mu\right)^{1/2}$. -/
noncomputable def sobolevNorm {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ) : ℝ :=
  Real.sqrt (graphIntegral μ (fun x ↦ gradNorm G w μ u x ^ 2 + u x ^ 2))

/-- Definitional equality for `sobolevNorm`. -/
theorem sobolevNorm_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ) :
    sobolevNorm G w μ u =
      Real.sqrt (graphIntegral μ (fun x ↦ gradNorm G w μ u x ^ 2 + u x ^ 2)) := rfl

/-- Normalized Dirac mass $\delta_p(x) = \mu(p)^{-1} \mathbf{1}_{\{x = p\}}$ satisfying
$\int_V \delta_p\,d\mu = 1$. -/
noncomputable def diracMass {V : Type*} (μ : V → ℝ) (p x : V) : ℝ := by
  classical
  exact if x = p then (μ p)⁻¹ else 0

/-- Definitional equality for `diracMass`. -/
theorem diracMass_def {V : Type*} [DecidableEq V] (μ : V → ℝ) (p x : V) :
    diracMass μ p x = if x = p then (μ p)⁻¹ else 0 := by
  classical
  simp [diracMass]

/-- Nonnegativity of `diracMass μ p x` when `0 < μ p`. -/
theorem diracMass_nonneg {V : Type*} {μ : V → ℝ} {p : V} (hμ : 0 < μ p) (x : V) :
    0 ≤ diracMass μ p x := by
  classical
  rw [diracMass_def]
  split_ifs
  · exact inv_nonneg.mpr hμ.le
  · exact le_rfl

/-- Diagonal evaluation `diracMass μ p p = (μ p)⁻¹`. -/
@[simp] theorem diracMass_self {V : Type*} (μ : V → ℝ) (p : V) :
    diracMass μ p p = (μ p)⁻¹ := by
  classical
  simp [diracMass_def]

/-- Critical lower bound $\frac{6^6}{5^5} \frac{4\pi N}{\mathrm{Vol}(V)}$ in Theorem 1.1. -/
noncomputable def criticalLowerBound {V : Type*} [Fintype V] (μ : V → ℝ) (N : ℕ) : ℝ :=
  (6 ^ 6 / 5 ^ 5 : ℝ) * (4 * Real.pi * N / graphVol μ)

/-- Definitional equality for `criticalLowerBound`. -/
theorem criticalLowerBound_def {V : Type*} [Fintype V] (μ : V → ℝ) (N : ℕ) :
    criticalLowerBound μ N = (6 ^ 6 / 5 ^ 5 : ℝ) * (4 * Real.pi * N / graphVol μ) := rfl

/-- Predicate asserting that `u : V → ℝ` solves the generalized self-dual Chern–Simons equation
$\Delta u = \lambda e^u (e^u - 1)^5 + 4\pi \sum_{s=1}^N \delta_{p_s}$ on `V`. -/
def IsChernSimonsSolution {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) {N : ℕ} (p : Fin N → V) (lam : ℝ) (u : V → ℝ) : Prop :=
  ∀ x : V, graphLaplacian G w μ u x =
    lam * Real.exp (u x) * (Real.exp (u x) - 1) ^ 5 +
      4 * Real.pi * ∑ s : Fin N, diracMass μ (p s) x

/-- Definitional equality for `IsChernSimonsSolution`. -/
theorem isChernSimonsSolution_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) {N : ℕ} (p : Fin N → V) (lam : ℝ) (u : V → ℝ) :
    IsChernSimonsSolution G w μ p lam u =
      (∀ x : V, graphLaplacian G w μ u x =
        lam * Real.exp (u x) * (Real.exp (u x) - 1) ^ 5 +
          4 * Real.pi * ∑ s : Fin N, diracMass μ (p s) x) := rfl

/-- Predicate asserting that `v : V → ℝ` solves the reduced equation
$\Delta v = \lambda e^{u_0 + v} (e^{u_0 + v} - 1)^5 + \frac{4\pi N}{\mathrm{Vol}(V)}$ on `V`. -/
def IsReducedChernSimonsSolution {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) (u₀ : V → ℝ) (N : ℕ) (lam : ℝ) (v : V → ℝ) : Prop :=
  ∀ x : V, graphLaplacian G w μ v x =
    lam * Real.exp (u₀ x + v x) * (Real.exp (u₀ x + v x) - 1) ^ 5 +
      4 * Real.pi * N / graphVol μ

/-- Definitional equality for `IsReducedChernSimonsSolution`. -/
theorem isReducedChernSimonsSolution_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) (u₀ : V → ℝ) (N : ℕ) (lam : ℝ) (v : V → ℝ) :
    IsReducedChernSimonsSolution G w μ u₀ N lam v =
      (∀ x : V, graphLaplacian G w μ v x =
        lam * Real.exp (u₀ x + v x) * (Real.exp (u₀ x + v x) - 1) ^ 5 +
          4 * Real.pi * N / graphVol μ) := rfl

/-- Predicate asserting that `v : V → ℝ` is a subsolution of the reduced equation:
$\Delta v \ge \lambda e^{u_0 + v} (e^{u_0 + v} - 1)^5 + \frac{4\pi N}{\mathrm{Vol}(V)}$ on `V`. -/
def IsReducedSubsolution {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) (u₀ : V → ℝ) (N : ℕ) (lam : ℝ) (v : V → ℝ) : Prop :=
  ∀ x : V, lam * Real.exp (u₀ x + v x) * (Real.exp (u₀ x + v x) - 1) ^ 5 +
      4 * Real.pi * N / graphVol μ ≤ graphLaplacian G w μ v x

/-- Definitional equality for `IsReducedSubsolution`. -/
theorem isReducedSubsolution_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) (u₀ : V → ℝ) (N : ℕ) (lam : ℝ) (v : V → ℝ) :
    IsReducedSubsolution G w μ u₀ N lam v =
      (∀ x : V, lam * Real.exp (u₀ x + v x) * (Real.exp (u₀ x + v x) - 1) ^ 5 +
        4 * Real.pi * N / graphVol μ ≤ graphLaplacian G w μ v x) := rfl

end Definitions

/-! ### 2. Basic Properties of Integrals, Laplacian, and Carré du Champ -/

section BasicProperties

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}

/-- Graph volume is strictly positive on a positive weighted connected graph. -/
theorem graphVol_pos (hG : IsPositiveWeightedGraph G w μ) : 0 < graphVol μ := by
  have : Nonempty V := hG.1.nonempty
  exact Finset.sum_pos (fun x _ ↦ hG.2.2.2 x) Finset.univ_nonempty

/-- `graphIntegral` is additive in the integrand. -/
theorem graphIntegral_add (μ u v : V → ℝ) :
    graphIntegral μ (u + v) = graphIntegral μ u + graphIntegral μ v := by
  simp [graphIntegral, mul_add, Finset.sum_add_distrib]

/-- `graphIntegral` is subtractive in the integrand. -/
theorem graphIntegral_sub (μ u v : V → ℝ) :
    graphIntegral μ (u - v) = graphIntegral μ u - graphIntegral μ v := by
  simp [graphIntegral, mul_sub, Finset.sum_sub_distrib]

/-- `graphIntegral` commutes with scalar multiplication. -/
theorem graphIntegral_smul (μ : V → ℝ) (c : ℝ) (u : V → ℝ) :
    graphIntegral μ (c • u) = c * graphIntegral μ u := by
  simp only [graphIntegral, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Integral of a constant function equals `c * graphVol μ`. -/
@[simp] theorem graphIntegral_const (μ : V → ℝ) (c : ℝ) :
    graphIntegral μ (fun _ ↦ c) = c * graphVol μ := by
  simp [graphIntegral, graphVol, mul_comm, Finset.mul_sum]

/-- Nonnegativity of `graphIntegral` for nonnegative integrands and positive measure. -/
theorem graphIntegral_nonneg (hG : IsPositiveWeightedGraph G w μ) {u : V → ℝ}
    (hu : ∀ x : V, 0 ≤ u x) : 0 ≤ graphIntegral μ u :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hG.2.2.2 x).le (hu x)

/-- Integral of `diracMass μ p` equals `1` when `μ p ≠ 0`. -/
@[simp] theorem graphIntegral_diracMass {μ : V → ℝ} {p : V} (hμ : μ p ≠ 0) :
    graphIntegral μ (diracMass μ p) = 1 := by
  classical
  simp [graphIntegral, diracMass, mul_inv_cancel₀ hμ]

/-- Integral of the sum of `N` Dirac masses equals `N`. -/
theorem graphIntegral_sum_diracMass (hG : IsPositiveWeightedGraph G w μ) {N : ℕ} (p : Fin N → V) :
    graphIntegral μ (fun x ↦ ∑ s : Fin N, diracMass μ (p s) x) = N := by
  simp only [graphIntegral, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ s : Fin N, ∑ x : V, μ x * diracMass μ (p s) x = 1 :=
    fun s ↦ graphIntegral_diracMass (hG.2.2.2 (p s)).ne'
  simp [hterm]

/-- `graphLaplacian` annihilates constants. -/
@[simp] theorem graphLaplacian_const (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) (c : ℝ) :
    graphLaplacian G w μ (fun _ ↦ c) = 0 := by
  ext x
  simp [graphLaplacian]

/-- `graphLaplacian` is additive. -/
theorem graphLaplacian_add (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) (u v : V → ℝ) :
    graphLaplacian G w μ (u + v) = graphLaplacian G w μ u + graphLaplacian G w μ v := by
  classical
  ext x
  simp only [graphLaplacian, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- `graphLaplacian` is subtractive. -/
theorem graphLaplacian_sub (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) (u v : V → ℝ) :
    graphLaplacian G w μ (u - v) = graphLaplacian G w μ u - graphLaplacian G w μ v := by
  classical
  ext x
  simp only [graphLaplacian, Pi.sub_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- `graphLaplacian` commutes with scalar multiplication. -/
theorem graphLaplacian_smul (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) (c : ℝ) (u : V → ℝ) :
    graphLaplacian G w μ (c • u) = c • graphLaplacian G w μ u := by
  classical
  ext x
  simp only [graphLaplacian, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Symmetry of `carreDuChamp`. -/
theorem carreDuChamp_symm (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) (u v : V → ℝ) :
    carreDuChamp G w μ u v = carreDuChamp G w μ v u := by
  classical
  ext x
  simp only [carreDuChamp]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Nonnegativity of `carreDuChamp G w μ u u`. -/
theorem carreDuChamp_nonneg (hG : IsPositiveWeightedGraph G w μ) (u : V → ℝ) (x : V) :
    0 ≤ carreDuChamp G w μ u u x := by
  classical
  simp only [carreDuChamp]
  refine mul_nonneg (inv_nonneg.mpr (by linarith [hG.2.2.2 x])) ?_
  refine Finset.sum_nonneg fun y hy ↦ ?_
  have hadj : G.Adj x y := (Finset.mem_filter.mp hy).2
  have hw := (hG.2.2.1 x y hadj).le
  nlinarith [sq_nonneg (u y - u x)]

/-- `gradNorm u x ^ 2 = carreDuChamp G w μ u u x`. -/
theorem gradNorm_sq (hG : IsPositiveWeightedGraph G w μ) (u : V → ℝ) (x : V) :
    gradNorm G w μ u x ^ 2 = carreDuChamp G w μ u u x :=
  Real.sq_sqrt (carreDuChamp_nonneg hG u x)

/-- Left additivity of `carreDuChamp`. -/
theorem carreDuChamp_add_left (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ)
    (u₁ u₂ v : V → ℝ) :
    carreDuChamp G w μ (u₁ + u₂) v = carreDuChamp G w μ u₁ v + carreDuChamp G w μ u₂ v := by
  classical
  ext x
  simp only [carreDuChamp, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Left scalar homogeneity of `carreDuChamp`. -/
theorem carreDuChamp_smul_left (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ)
    (c : ℝ) (u v : V → ℝ) :
    carreDuChamp G w μ (c • u) v = c • carreDuChamp G w μ u v := by
  classical
  ext x
  simp only [carreDuChamp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Discrete integration by parts (Green's identity):
$\int_V \Gamma(u, v)\,d\mu = -\int_V (\Delta u) v\,d\mu$. -/
theorem graphIntegral_carreDuChamp_eq_neg_graphIntegral_laplacian_mul
    (hG : IsPositiveWeightedGraph G w μ) (u v : V → ℝ) :
    graphIntegral μ (carreDuChamp G w μ u v) =
      -graphIntegral μ (fun x ↦ graphLaplacian G w μ u x * v x) := by
  classical
  have h1 : ∀ x : V, μ x * carreDuChamp G w μ u v x =
      (1 / 2 : ℝ) * ∑ y : V, if G.Adj x y then w x y * (u y - u x) * (v y - v x) else 0 := by
    intro x
    have hμx : μ x ≠ 0 := (hG.2.2.2 x).ne'
    simp only [carreDuChamp, Finset.sum_filter]
    have hinv : μ x * (2 * μ x)⁻¹ = (1 / 2 : ℝ) := by field_simp
    calc μ x * ((2 * μ x)⁻¹ *
          ∑ y : V, if G.Adj x y then w x y * (u y - u x) * (v y - v x) else 0)
        = (μ x * (2 * μ x)⁻¹) *
            ∑ y : V, if G.Adj x y then w x y * (u y - u x) * (v y - v x) else 0 := by
          ring
      _ = (1 / 2 : ℝ) * ∑ y : V, if G.Adj x y then w x y * (u y - u x) * (v y - v x) else 0 := by
          rw [hinv]
  have h2 : ∀ x : V, μ x * (graphLaplacian G w μ u x * v x) =
      ∑ y : V, if G.Adj x y then w y x * (u y - u x) * v x else 0 := by
    intro x
    have hμx : μ x ≠ 0 := (hG.2.2.2 x).ne'
    simp only [graphLaplacian, Finset.sum_filter]
    calc μ x * (((μ x)⁻¹ * ∑ y : V, if G.Adj x y then w y x * (u y - u x) else 0) * v x)
        = (μ x * (μ x)⁻¹) * ((∑ y : V, if G.Adj x y then w y x * (u y - u x) else 0) * v x) := by
          ring
      _ = ∑ y : V, if G.Adj x y then w y x * (u y - u x) * v x else 0 := by
          rw [mul_inv_cancel₀ hμx, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> ring
  simp only [graphIntegral, h1, h2, ← Finset.mul_sum]
  have hsplit : (∑ x : V, ∑ y : V, if G.Adj x y then w x y * (u y - u x) * (v y - v x) else 0) =
      (∑ x : V, ∑ y : V, if G.Adj x y then w x y * (u y - u x) * v y else 0) -
        (∑ x : V, ∑ y : V, if G.Adj x y then w x y * (u y - u x) * v x else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> ring
  have hswap : (∑ x : V, ∑ y : V, if G.Adj x y then w x y * (u y - u x) * v y else 0) =
      -(∑ x : V, ∑ y : V, if G.Adj x y then w y x * (u y - u x) * v x else 0) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hadj : G.Adj x y
    · have hadj' : G.Adj y x := hadj.symm
      simp only [hadj, hadj', ↓reduceIte, hG.2.1 x y hadj]
      ring
    · have hadj' : ¬ G.Adj y x := fun h ↦ hadj h.symm
      simp [hadj, hadj']
  have hdiag : (∑ x : V, ∑ y : V, if G.Adj x y then w x y * (u y - u x) * v x else 0) =
      (∑ x : V, ∑ y : V, if G.Adj x y then w y x * (u y - u x) * v x else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hadj : G.Adj x y
    · simp only [hadj, ↓reduceIte, hG.2.1 x y hadj]
    · simp [hadj]
  rw [hsplit, hswap, hdiag]
  ring

/-- The integral of the discrete Laplacian vanishes: $\int_V \Delta u\,d\mu = 0$. -/
theorem graphIntegral_graphLaplacian_eq_zero (hG : IsPositiveWeightedGraph G w μ) (u : V → ℝ) :
    graphIntegral μ (graphLaplacian G w μ u) = 0 := by
  have h := graphIntegral_carreDuChamp_eq_neg_graphIntegral_laplacian_mul hG u (fun _ ↦ 1)
  have h0 : carreDuChamp G w μ u (fun _ ↦ 1) = 0 := by
    ext x
    simp [carreDuChamp]
  rw [h0] at h
  simp only [graphIntegral, Pi.zero_apply, mul_zero, Finset.sum_const_zero, mul_one] at h
  simpa [graphIntegral] using h.symm

/-- Relation between `IsReducedChernSimonsSolution` and `IsChernSimonsSolution`. -/
theorem isReducedChernSimonsSolution_iff_isChernSimonsSolution
    {N : ℕ} {p : Fin N → V} {u₀ : V → ℝ}
    (hu₀ : ∀ x : V, graphLaplacian G w μ u₀ x =
      -(4 * Real.pi * N / graphVol μ) + 4 * Real.pi * ∑ s : Fin N, diracMass μ (p s) x)
    (lam : ℝ) (v : V → ℝ) :
    IsReducedChernSimonsSolution G w μ u₀ N lam v ↔
      IsChernSimonsSolution G w μ p lam (u₀ + v) := by
  constructor
  · intro hv x
    rw [graphLaplacian_add, Pi.add_apply, hu₀ x, hv x]
    simp only [Pi.add_apply]
    ring
  · intro hu x
    have hx := hu x
    rw [graphLaplacian_add, Pi.add_apply, hu₀ x] at hx
    simp only [Pi.add_apply] at hx
    linarith

end BasicProperties

/-! ### 3. Section 2 Inequalities: Poincaré, Maximum Principle, and Sobolev $L^p$ -/

section Inequalities

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}

private noncomputable def walkConst (w : V → V → ℝ) : {x y : V} → G.Walk x y → ℝ
  | _, _, .nil => 0
  | x, _, .cons (v := z) _ q => 4 * (w x z)⁻¹ + 2 * walkConst w q

omit [Fintype V] in
private lemma walkConst_nonneg (hG : IsPositiveWeightedGraph G w μ) :
    ∀ {x y : V} (p : G.Walk x y), 0 ≤ walkConst w p
  | _, _, .nil => le_rfl
  | x, _, .cons (v := z) hadj q => by
    have hw := (hG.2.2.1 x z hadj).le
    have hq := walkConst_nonneg hG q
    simp only [walkConst]
    positivity

private lemma walk_diff_sq_le (hG : IsPositiveWeightedGraph G w μ) (u : V → ℝ) :
    ∀ {x y : V} (p : G.Walk x y),
      (u y - u x) ^ 2 ≤ walkConst w p * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2)
  | _, _, .nil => by simp [walkConst]
  | a, c, .cons (v := b) hadj q => by
    have hwpos : 0 < w a b := hG.2.2.1 a b hadj
    have hstep : (u b - u a) ^ 2 ≤
        (2 * (w a b)⁻¹) * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2) := by
      classical
      have hterm : w a b * (u b - u a) ^ 2 ≤ 2 * μ a * carreDuChamp G w μ u u a := by
        have hμa : μ a ≠ 0 := (hG.2.2.2 a).ne'
        simp only [carreDuChamp]
        have hcancel : 2 * μ a * ((2 * μ a)⁻¹ *
            ∑ z : V with G.Adj a z, w a z * (u z - u a) * (u z - u a)) =
            ∑ z : V with G.Adj a z, w a z * (u z - u a) * (u z - u a) := by
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        rw [hcancel]
        have hmem : b ∈ Finset.univ.filter (G.Adj a) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, hadj⟩
        have hle := Finset.single_le_sum (f := fun z ↦ w a z * (u z - u a) * (u z - u a))
          (fun z hz ↦ by
            nlinarith [(hG.2.2.1 a z (Finset.mem_filter.mp hz).2).le, sq_nonneg (u z - u a)])
          hmem
        nlinarith
      have hsum : μ a * carreDuChamp G w μ u u a ≤
          graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2) := by
        simp only [graphIntegral, gradNorm_sq hG]
        exact Finset.single_le_sum (fun z _ ↦ mul_nonneg (hG.2.2.2 z).le
          (carreDuChamp_nonneg hG u z)) (Finset.mem_univ a)
      have hdiv : (u b - u a) ^ 2 ≤ (w a b)⁻¹ * (w a b * (u b - u a) ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hwpos.ne', one_mul]
      calc (u b - u a) ^ 2 ≤ (w a b)⁻¹ * (w a b * (u b - u a) ^ 2) := hdiv
        _ ≤ (w a b)⁻¹ * (2 * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2)) :=
            mul_le_mul_of_nonneg_left (hterm.trans (by linarith)) (inv_nonneg.mpr hwpos.le)
        _ = (2 * (w a b)⁻¹) * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2) := by ring
    have htri : (u c - u a) ^ 2 ≤ 2 * (u b - u a) ^ 2 + 2 * (u c - u b) ^ 2 := by
      nlinarith [sq_nonneg ((u b - u a) - (u c - u b))]
    have hq := walk_diff_sq_le hG u q
    simp only [walkConst]
    calc (u c - u a) ^ 2 ≤ 2 * (u b - u a) ^ 2 + 2 * (u c - u b) ^ 2 := htri
      _ ≤ 2 * ((2 * (w a b)⁻¹) * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2)) +
            2 * (walkConst w q * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2)) := by
          gcongr
      _ = (4 * (w a b)⁻¹ + 2 * walkConst w q) *
            graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2) := by
          ring

/-- **Lemma 2.2 (`\label{2.2}`) — Discrete Poincaré Inequality.**
On a connected positive-weighted finite graph, there exists `C > 0` depending only on `(G, w, μ)`
such that every zero-mean function `u : V → ℝ` satisfies
$\int_V u^2\,d\mu \le C \int_V |\nabla u|^2\,d\mu$. -/
theorem poincare_inequality (hG : IsPositiveWeightedGraph G w μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : V → ℝ, graphIntegral μ u = 0 →
      graphIntegral μ (fun x ↦ u x ^ 2) ≤ C * graphIntegral μ (fun x ↦ gradNorm G w μ u x ^ 2) := by
  have hpair : ∀ p : V × V, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : V → ℝ,
      (u p.2 - u p.1) ^ 2 ≤ C * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2) := by
    rintro ⟨x, y⟩
    obtain ⟨walk⟩ := hG.1 x y
    exact ⟨walkConst w walk, walkConst_nonneg hG walk, fun u ↦ walk_diff_sq_le hG u walk⟩
  choose Cpair hCpair0 hCpair using hpair
  let Cmax : ℝ := ∑ p : V × V, Cpair p
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun p _ ↦ hCpair0 p
  have hvol : 0 < graphVol μ := graphVol_pos hG
  refine ⟨(Cmax + 1) * graphVol μ, by positivity, fun u hu0 ↦ ?_⟩
  have hgrad0 : 0 ≤ graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2) :=
    graphIntegral_nonneg hG fun z ↦ sq_nonneg _
  have hpt : ∀ x : V, u x ^ 2 ≤ (Cmax + 1) * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2) := by
    intro x
    have hmean : graphVol μ * u x = ∑ y : V, μ y * (u x - u y) := by
      simp only [graphVol, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
      have hsum : ∑ y : V, μ y * u y = 0 := hu0
      linarith
    have hcs : (∑ y : V, μ y * (u x - u y)) ^ 2 ≤
        (∑ y : V, μ y) * (∑ y : V, μ y * (u x - u y) ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun y : V ↦ Real.sqrt (μ y)) (fun y : V ↦ Real.sqrt (μ y) * (u x - u y))
      have hleft : (∑ y : V, Real.sqrt (μ y) * (Real.sqrt (μ y) * (u x - u y))) ^ 2 =
          (∑ y : V, μ y * (u x - u y)) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hG.2.2.2 y).le]
      have hr1 : ∑ y : V, Real.sqrt (μ y) ^ 2 = ∑ y : V, μ y :=
        Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (hG.2.2.2 y).le
      have hr2 : ∑ y : V, (Real.sqrt (μ y) * (u x - u y)) ^ 2 =
          ∑ y : V, μ y * (u x - u y) ^ 2 := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (hG.2.2.2 y).le]
      rw [hleft, hr1, hr2] at h1
      exact h1
    have hdiff_y : ∀ y : V, (u x - u y) ^ 2 ≤
        Cmax * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2) := by
      intro y
      have hle : Cpair (y, x) ≤ Cmax :=
        Finset.single_le_sum (fun p _ ↦ hCpair0 p) (Finset.mem_univ (y, x))
      exact (hCpair (y, x) u).trans (mul_le_mul_of_nonneg_right hle hgrad0)
    have hsum_y : ∑ y : V, μ y * (u x - u y) ^ 2 ≤
        graphVol μ * (Cmax * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2)) := by
      calc ∑ y : V, μ y * (u x - u y) ^ 2
          ≤ ∑ y : V, μ y * (Cmax * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2)) :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hdiff_y y) (hG.2.2.2 y).le
        _ = graphVol μ * (Cmax * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2)) := by
            simp [graphVol, Finset.sum_mul]
    have hsq : graphVol μ ^ 2 * u x ^ 2 ≤
        graphVol μ ^ 2 * (Cmax * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2)) := by
      calc graphVol μ ^ 2 * u x ^ 2 = (graphVol μ * u x) ^ 2 := by ring
        _ = (∑ y : V, μ y * (u x - u y)) ^ 2 := by rw [hmean]
        _ ≤ graphVol μ * (∑ y : V, μ y * (u x - u y) ^ 2) := hcs
        _ ≤ graphVol μ * (graphVol μ * (Cmax * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2))) :=
            mul_le_mul_of_nonneg_left hsum_y hvol.le
        _ = graphVol μ ^ 2 * (Cmax * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2)) := by ring
    have hux : u x ^ 2 ≤ Cmax * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2) :=
      le_of_mul_le_mul_left hsq (sq_pos_of_pos hvol)
    nlinarith
  have hbd : graphIntegral μ (fun x ↦ u x ^ 2) ≤
      graphIntegral μ (fun _ ↦ (Cmax + 1) * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2)) :=
    Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) (hG.2.2.2 x).le
  calc graphIntegral μ (fun x ↦ u x ^ 2)
      ≤ graphIntegral μ (fun _ ↦ (Cmax + 1) * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2)) :=
        hbd
    _ = ((Cmax + 1) * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2)) * graphVol μ :=
        graphIntegral_const μ _
    _ = ((Cmax + 1) * graphVol μ) * graphIntegral μ (fun z ↦ gradNorm G w μ u z ^ 2) := by ring

/-- At a vertex `x₀` maximizing `u` on `V`, `Δ u(x₀) ≤ 0`. -/
theorem graphLaplacian_nonpos_of_isMax (hG : IsPositiveWeightedGraph G w μ) {u : V → ℝ}
    {x₀ : V} (hmax : ∀ x : V, u x ≤ u x₀) :
    graphLaplacian G w μ u x₀ ≤ 0 := by
  classical
  simp only [graphLaplacian]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hG.2.2.2 x₀).le) ?_
  refine Finset.sum_nonpos fun y hy ↦ ?_
  have hadj : G.Adj x₀ y := (Finset.mem_filter.mp hy).2
  have hw : 0 < w y x₀ := hG.2.2.1 y x₀ hadj.symm
  exact mul_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr (hmax y))

/-- **Lemma 2.3 (`\label{22}`) — Discrete Maximum Principle.**
For `K > 0` on a positive-weighted finite graph, if `(\Delta - K)u(x) ≥ 0` for all `x ∈ V`,
then `u(x) ≤ 0` for all `x ∈ V`. -/
theorem maxPrinciple_of_pos (hG : IsPositiveWeightedGraph G w μ) {K : ℝ} (hK : 0 < K)
    {u : V → ℝ} (hu : ∀ x : V, 0 ≤ graphLaplacian G w μ u x - K * u x) :
    ∀ x : V, u x ≤ 0 := by
  have : Nonempty V := hG.1.nonempty
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have hlap : graphLaplacian G w μ u x₀ ≤ 0 :=
    graphLaplacian_nonpos_of_isMax hG fun x ↦ hx₀ x (Finset.mem_univ x)
  have hsub := hu x₀
  have hx₀_nonpos : u x₀ ≤ 0 := by nlinarith
  exact fun x ↦ (hx₀ x (Finset.mem_univ x)).trans hx₀_nonpos

/-- **Counterexample to Lemma 2.3 (`\label{22}`) at $K = 0$.**
On the connected positive-weighted complete graph on `Fin 2` with unit weights and unit vertex
measure, `K = 0` satisfies `0 ≤ K` and the constant function `u ≡ 1` satisfies
`(\Delta - K) u(x) = 0 ≥ 0` everywhere, yet `u(0) = 1 > 0`. -/
theorem maxPrinciple_zero_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (w : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ)
      (K : ℝ) (u : Fin 2 → ℝ),
      IsPositiveWeightedGraph G w μ ∧
        0 ≤ K ∧
        (∀ x : Fin 2, 0 ≤ graphLaplacian G w μ u x - K * u x) ∧
        ∃ x : Fin 2, 0 < u x := by
  refine ⟨⊤, fun _ _ ↦ 1, fun _ ↦ 1, 0, fun _ ↦ 1, ?_, le_rfl, ?_, ⟨0, by norm_num⟩⟩
  · refine ⟨SimpleGraph.connected_top, fun _ _ _ ↦ rfl, fun _ _ _ ↦ zero_lt_one,
      fun _ ↦ zero_lt_one⟩
  · intro x
    simp [graphLaplacian_const]

/-- **Lemma 2.4 (`\label{24}`) — Discrete Sobolev $L^p$ Embedding.**
For `p ≥ 1`, there exists `C > 0` depending only on `(G, w, μ, p)` such that every zero-mean
function `u : V → ℝ` satisfies $\|u\|_p \le C \|\nabla u\|_2$. -/
theorem lpNorm_le_gradNorm (hG : IsPositiveWeightedGraph G w μ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : V → ℝ, graphIntegral μ u = 0 →
      lpNorm μ p u ≤ C * Real.sqrt (graphIntegral μ (fun x ↦ gradNorm G w μ u x ^ 2)) := by
  have : Nonempty V := hG.1.nonempty
  obtain ⟨Cp, hCp, hpoin⟩ := poincare_inequality hG
  obtain ⟨x_min, _, hμ_min⟩ := Finset.exists_min_image Finset.univ μ Finset.univ_nonempty
  have hμ_min_pos : 0 < μ x_min := hG.2.2.2 x_min
  have hvol_pos : 0 < graphVol μ := graphVol_pos hG
  have hp_pos : 0 < p := by linarith
  let Mconst : ℝ := Real.sqrt (Cp / μ x_min)
  let C : ℝ := graphVol μ ^ (1 / p) * Mconst + 1
  refine ⟨C, by positivity, fun u hu0 ↦ ?_⟩
  set Gnorm : ℝ := Real.sqrt (graphIntegral μ (fun x ↦ gradNorm G w μ u x ^ 2))
  have hGint0 : 0 ≤ graphIntegral μ (fun x ↦ gradNorm G w μ u x ^ 2) :=
    graphIntegral_nonneg hG fun x ↦ sq_nonneg _
  have hGnorm0 : 0 ≤ Gnorm := Real.sqrt_nonneg _
  have hGnorm_sq : Gnorm ^ 2 = graphIntegral μ (fun x ↦ gradNorm G w μ u x ^ 2) :=
    Real.sq_sqrt hGint0
  have hpt : ∀ x : V, |u x| ≤ Mconst * Gnorm := by
    intro x
    have hx_le : μ x_min * u x ^ 2 ≤ μ x * u x ^ 2 :=
      mul_le_mul_of_nonneg_right (hμ_min x (Finset.mem_univ x)) (sq_nonneg _)
    have hsum_le : μ x * u x ^ 2 ≤ graphIntegral μ (fun z ↦ u z ^ 2) :=
      Finset.single_le_sum (fun z _ ↦ mul_nonneg (hG.2.2.2 z).le (sq_nonneg _)) (Finset.mem_univ x)
    have h1 : u x ^ 2 ≤ (Cp / μ x_min) * Gnorm ^ 2 := by
      rw [hGnorm_sq, div_mul_eq_mul_div, le_div_iff₀' hμ_min_pos]
      exact (hx_le.trans hsum_le).trans (hpoin u hu0)
    have h2 : |u x| ^ 2 ≤ (Mconst * Gnorm) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (div_nonneg hCp.le hμ_min_pos.le)]
      exact h1
    nlinarith [abs_nonneg (u x), mul_nonneg (Real.sqrt_nonneg (Cp / μ x_min)) hGnorm0]
  have hint_le : graphIntegral μ (fun x ↦ |u x| ^ p) ≤
      (graphVol μ ^ (1 / p) * (Mconst * Gnorm)) ^ p := by
    calc graphIntegral μ (fun x ↦ |u x| ^ p)
        ≤ graphIntegral μ (fun _ ↦ (Mconst * Gnorm) ^ p) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) (hpt x) hp_pos.le) (hG.2.2.2 x).le
      _ = (Mconst * Gnorm) ^ p * graphVol μ := graphIntegral_const μ _
      _ = graphVol μ * (Mconst * Gnorm) ^ p := by ring
      _ = (graphVol μ ^ (1 / p)) ^ p * (Mconst * Gnorm) ^ p := by
          rw [← Real.rpow_mul hvol_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      _ = (graphVol μ ^ (1 / p) * (Mconst * Gnorm)) ^ p := by
          rw [← Real.mul_rpow (Real.rpow_nonneg hvol_pos.le _)
            (mul_nonneg (Real.sqrt_nonneg _) hGnorm0)]
  have hlp : lpNorm μ p u ≤ graphVol μ ^ (1 / p) * (Mconst * Gnorm) := by
    calc lpNorm μ p u = (graphIntegral μ (fun x ↦ |u x| ^ p)) ^ (1 / p) := rfl
      _ ≤ ((graphVol μ ^ (1 / p) * (Mconst * Gnorm)) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (graphIntegral_nonneg hG fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
            hint_le (one_div_nonneg.mpr hp_pos.le)
      _ = graphVol μ ^ (1 / p) * (Mconst * Gnorm) := by
          rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hvol_pos.le _)
            (mul_nonneg (Real.sqrt_nonneg _) hGnorm0)),
            mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  calc lpNorm μ p u ≤ graphVol μ ^ (1 / p) * (Mconst * Gnorm) := hlp
    _ = (graphVol μ ^ (1 / p) * Mconst) * Gnorm := by ring
    _ ≤ C * Gnorm := mul_le_mul_of_nonneg_right (by simp [C]) hGnorm0

end Inequalities

end Papers.arxiv_2202_02525
