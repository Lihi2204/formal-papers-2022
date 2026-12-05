module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Qian, "Internal Energy, Fundamental
   Thermodynamic Relation, and Gibbs' Ensemble Theory as Laws of Statistical Counting",
   arXiv:2209.14337 (v1), https://arxiv.org/abs/2209.14337, DOI:
   https://doi.org/10.3390/e26121091. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2209_14337.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Constructions

/-!
# Legendre–Fenchel Transform, Holographic Coordinates, and Contraction

This module establishes the variational Legendre–Fenchel duality between the degree-1
homogeneous neg-entropy $\Phi(\nu)$ and the free energy $\Psi(\mu)$, the first-order
stationarity condition recovering the internal energy $\mu_i = -\partial\Phi/\partial\nu_i$,
the holographic linear coordinate transformation $\hat{\nu} \mapsto \hat{\nu}\mathbf{G}_n$,
and the contraction principle for partial observable information ($J \le n$).

## Main declarations

* `freeEnergy_variational_eq`, `freeEnergy_le_linear_add_simplexNegEntropy`,
  `linear_add_simplexNegEntropy_eq_freeEnergy_iff`, `isLeast_freeEnergy_objective`,
  `freeEnergy_eq_sInf_simplex`, `simplexNegEntropyExt_fenchelConjugate`,
  `freeEnergy_eq_neg_fenchelConjugate`: exact Kullback–Leibler variational identity, Gibbs'
  variational principle, uniqueness of the Boltzmann–Gibbs minimizer $\hat{\nu}^*(\mu)$, and the
  `TauCeti.fenchelConjugate` duality $\Psi(\mu) = -\Phi_{\mathscr{M}_n}^*(-\mu)$.
* `hasPartialDeriv_negEntropy`, `neg_partialDeriv_negEntropy_gibbsOptimizer`,
  `hasPartialDeriv_neg_negEntropy_gibbsOptimizer`: coordinate partial derivative
  $\partial\Phi(\nu)/\partial\nu_i = \ln(\nu_i / (N p_i))$ on the positive orthant and
  stationarity at the Boltzmann–Gibbs optimizer up to the additive gauge constant.
* `vecMul_observableMatrix_eq_cons`, `simplexCoords_eq_vecMul_inv`,
  `simplexNegEntropy_eq_holographicNegEntropy`, `holographic_simplex_iff`,
  `isUnit_det_observableMatrix_iff_linearIndependent`, `existsUnique_simplexCoords_of_vecMul_eq`,
  `holographicFreeEnergy_eq_sInf_simplex`, `holographicFreeEnergy_eq_freeEnergy_mulVec`,
  `holographicFreeEnergy_eq_sInf_x`: representation of observable expectations as
  $\hat{\nu}\mathbf{G}_J = (1, x_1, \dots, x_J)$, column linear independence and unique
  inversion under invertible $\mathbf{G}_n$, and $\Psi_{\mathbf{y}}(\mathbf{y}) =
  \Psi(\mathbf{G}_n \mathbf{y})$.
* `contractedNegEntropy_attained`, `contractedNegEntropy_eq_holographic_sInf`,
  `contractedFreeEnergy_eq_neg_log_ensemblePartitionFn`,
  `contractedFreeEnergy_eq_freeEnergy_mulVec`, `contractedFreeEnergy_eq_holographic_proj`,
  `contractedFreeEnergy_eq_sInf_feasibleMeans`, `contractedNegEntropyExt_fenchelConjugate`:
  unique compactness attainment of $\varphi(x')$, holographic projection, ensemble partition
  function identity $\psi(y') = -\ln Z(y')$, linear projection
  $\psi(y') = \Psi_{\mathbf{y}}(y'_1, \dots, y'_J, 0, \dots, 0) = \Psi(\mathbf{G}_J y')$, and
  `TauCeti.fenchelConjugate` duality $\varphi^*(w') = -\psi(-w')$.

## Source correspondence

* `main.tex`: Eq. `\label{fe-func}`(a)–(b) (lines 95–110),
  Eq. `\label{nu2X}` (lines 115–128), Eq. `\label{projection}` (lines 131–137),
  Eq. `\label{eq7}` (lines 141–154), Eq. `\label{eq8}` (lines 157–160),
  Eq. `\label{phi2psi}` (lines 162–165), Eq. `\label{eq10}` (lines 168–171), and
  Eq. `\label{eq11}`(a)–(b) (lines 173–183).

## Formalization notes

None.
-/

public section

open Finset InformationTheory Real
open scoped BigOperators

namespace Papers.arxiv_2209_14337

/-! ### Legendre–Fenchel transform of $\Phi$ on the probability simplex -/

/-- Exact Kullback–Leibler variational decomposition for the Legendre–Fenchel objective:
$\sum_i \hat{\nu}_i \mu_i + \Phi(\hat{\nu}) = \Psi(\mu) + D_{\mathrm{KL}}(\hat{\nu} \parallel
\hat{\nu}^*(\mu))$ for every interior prior $p$ and $\hat{\nu} \in \mathscr{M}_n$. -/
theorem freeEnergy_variational_eq {n : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    (μ : Fin (n + 1) → ℝ) (ν : ProbSimplex n) :
    (∑ i : Fin (n + 1), ν.weights i * μ i) + simplexNegEntropy p ν =
      freeEnergy p μ +
        ∑ i : Fin (n + 1), (gibbsOptimizer hp μ).weights i *
          klFun (ν.weights i / (gibbsOptimizer hp μ).weights i) := by
  have hopt_pos : IsInteriorPrior (gibbsOptimizer hp μ) := gibbsOptimizer_weights_pos hp μ
  rw [← simplexNegEntropy_eq_sum_klFun hopt_pos ν, simplexNegEntropy_eq_sum_log,
    simplexNegEntropy_eq_sum_log]
  have hZ_pos : 0 < partitionFn p μ := partitionFn_pos hp μ
  have hterm : ∀ i : Fin (n + 1),
      ν.weights i * Real.log (ν.weights i / (gibbsOptimizer hp μ).weights i) =
        ν.weights i * Real.log (ν.weights i / p.weights i) +
          ν.weights i * μ i + ν.weights i * Real.log (partitionFn p μ) := by
    intro i
    by_cases hνi : ν.weights i = 0
    · simp [hνi]
    · have hpi : 0 < p.weights i := hp i
      have hdiv : ν.weights i / (gibbsOptimizer hp μ).weights i =
          (ν.weights i / p.weights i) * (partitionFn p μ * Real.exp (μ i)) := by
        rw [gibbsOptimizer_weights, Real.exp_neg]
        field_simp [hpi.ne', hZ_pos.ne', (Real.exp_pos (μ i)).ne']
      rw [hdiv, Real.log_mul (div_ne_zero hνi hpi.ne')
        (mul_ne_zero hZ_pos.ne' (Real.exp_pos (μ i)).ne'),
        Real.log_mul hZ_pos.ne' (Real.exp_pos (μ i)).ne', Real.log_exp]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ν.total_of_fintype, one_mul,
    freeEnergy_def]
  ring

/-- Gibbs' variational lower bound on the probability simplex:
$\Psi(\mu) \le \sum_{i=0}^n \hat{\nu}_i \mu_i + \Phi(\hat{\nu})$. -/
theorem freeEnergy_le_linear_add_simplexNegEntropy {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (μ : Fin (n + 1) → ℝ) (ν : ProbSimplex n) :
    freeEnergy p μ ≤ (∑ i : Fin (n + 1), ν.weights i * μ i) + simplexNegEntropy p ν := by
  rw [freeEnergy_variational_eq hp μ ν]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg ((gibbsOptimizer hp μ).weights_nonneg i)
    (klFun_nonneg (div_nonneg (ν.weights_nonneg i) (gibbsOptimizer_weights_pos hp μ i).le))

/-- Uniqueness of the Boltzmann–Gibbs minimizer: equality holds in Gibbs' variational bound if
and only if $\hat{\nu} = \hat{\nu}^*(\mu)$. -/
theorem linear_add_simplexNegEntropy_eq_freeEnergy_iff {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (μ : Fin (n + 1) → ℝ) (ν : ProbSimplex n) :
    (∑ i : Fin (n + 1), ν.weights i * μ i) + simplexNegEntropy p ν = freeEnergy p μ ↔
      ν = gibbsOptimizer hp μ := by
  have hopt_pos : IsInteriorPrior (gibbsOptimizer hp μ) := gibbsOptimizer_weights_pos hp μ
  rw [freeEnergy_variational_eq hp μ ν, ← simplexNegEntropy_eq_sum_klFun hopt_pos ν,
    add_eq_left, simplexNegEntropy_eq_zero_iff hopt_pos ν]

/-- The free energy $\Psi(\mu)$ is the least value of $\hat{\nu} \mapsto \sum_i \hat{\nu}_i \mu_i
+ \Phi(\hat{\nu})$ over the probability simplex $\mathscr{M}_n$. -/
theorem isLeast_freeEnergy_objective {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (μ : Fin (n + 1) → ℝ) :
    IsLeast
      (Set.range fun ν : ProbSimplex n ↦
        (∑ i : Fin (n + 1), ν.weights i * μ i) + simplexNegEntropy p ν)
      (freeEnergy p μ) := by
  refine ⟨⟨gibbsOptimizer hp μ,
    (linear_add_simplexNegEntropy_eq_freeEnergy_iff hp μ (gibbsOptimizer hp μ)).mpr rfl⟩, ?_⟩
  rintro _ ⟨ν, rfl⟩
  exact freeEnergy_le_linear_add_simplexNegEntropy hp μ ν

/-- Legendre–Fenchel representation of the free energy on the probability simplex:
$\Psi(\mu) = \inf_{\hat{\nu} \in \mathscr{M}_n} \{\sum_{i=0}^n \hat{\nu}_i \mu_i +
\Phi(\hat{\nu})\}$. -/
theorem freeEnergy_eq_sInf_simplex {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (μ : Fin (n + 1) → ℝ) :
    freeEnergy p μ =
      sInf (Set.range fun ν : ProbSimplex n ↦
        (∑ i : Fin (n + 1), ν.weights i * μ i) + simplexNegEntropy p ν) :=
  (isLeast_freeEnergy_objective hp μ).csInf_eq.symm

/-- Fenchel conjugate of the extended-real simplex neg-entropy $\Phi_{\mathscr{M}_n}$ under the
canonical Euclidean dot pairing: $\Phi_{\mathscr{M}_n}^*(\mu) = -\Psi(-\mu)$. -/
theorem simplexNegEntropyExt_fenchelConjugate {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (μ : Fin (n + 1) → ℝ) :
    TauCeti.fenchelConjugate (dotPairing (n + 1)) (simplexNegEntropyExt p) μ =
      (-freeEnergy p (-μ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (dotPairing (n + 1)) fun ν ↦ ?_) ?_
  · by_cases hν : (∀ i : Fin (n + 1), 0 ≤ ν i) ∧ ∑ i : Fin (n + 1), ν i = 1
    · let νhat : ProbSimplex n := mkProbSimplex ν hν.1 hν.2
      have hcoords : simplexCoords νhat = ν := simplexCoords_mkProbSimplex ν hν.1 hν.2
      have hext : simplexNegEntropyExt p ν = (simplexNegEntropy p νhat : EReal) := by
        simpa [hcoords] using simplexNegEntropyExt_of_simplex p νhat
      have hdot : dotPairing (n + 1) ν μ = -∑ i : Fin (n + 1), νhat.weights i * (-μ i) := by
        simp only [dotPairing_apply, ← hcoords, simplexCoords_apply, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hle := freeEnergy_le_linear_add_simplexNegEntropy hp (-μ) νhat
      simp only [Pi.neg_apply] at hle
      rw [hext, ← EReal.coe_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff]
      linarith
    · rw [simplexNegEntropyExt_of_not_simplex p hν]
      simp
  · let νStar := gibbsOptimizer hp (-μ)
    have hdot : dotPairing (n + 1) (simplexCoords νStar) μ =
        -∑ i : Fin (n + 1), νStar.weights i * (-μ i) := by
      simp only [dotPairing_apply, simplexCoords_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have heq := (linear_add_simplexNegEntropy_eq_freeEnergy_iff hp (-μ) νStar).mpr rfl
    simp only [Pi.neg_apply] at heq
    have hval : (dotPairing (n + 1) (simplexCoords νStar) μ : EReal) -
        simplexNegEntropyExt p (simplexCoords νStar) = (-freeEnergy p (-μ) : EReal) := by
      rw [simplexNegEntropyExt_of_simplex p νStar, ← EReal.coe_sub]
      congr 1; linarith
    exact hval ▸ TauCeti.sub_le_fenchelConjugate (dotPairing (n + 1)) (simplexNegEntropyExt p)
      (simplexCoords νStar) μ

/-- Free energy expressed as the negated Fenchel conjugate of `simplexNegEntropyExt`:
$\Psi(\mu) = -\Phi_{\mathscr{M}_n}^*(-\mu)$. -/
theorem freeEnergy_eq_neg_fenchelConjugate {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (μ : Fin (n + 1) → ℝ) :
    (freeEnergy p μ : EReal) =
      -TauCeti.fenchelConjugate (dotPairing (n + 1)) (simplexNegEntropyExt p) (-μ) := by
  simp only [simplexNegEntropyExt_fenchelConjugate hp (-μ), ← EReal.coe_neg, neg_neg]

/-! ### First-order stationarity and partial derivatives of $\Phi(\nu)$ -/

private lemma hasDerivAt_update_apply {n : ℕ} (ν : Fin (n + 1) → ℝ) (i k : Fin (n + 1)) :
    HasDerivAt (fun t : ℝ ↦ Function.update ν i t k) (if k = i then 1 else 0) (ν i) := by
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte, Function.update_self]; exact hasDerivAt_id (ν k)
  · simp only [hki, ↓reduceIte, Function.update_of_ne hki]; exact hasDerivAt_const (ν i) (ν k)

/-- Coordinate partial derivative of the homogeneous neg-entropy $\Phi(\nu)$ on the positive
orthant: $\frac{\partial \Phi(\nu)}{\partial \nu_i} = \ln\big(\frac{\nu_i}{N p_i}\big)$ with
$N = \sum_{k=0}^n \nu_k$. -/
theorem hasPartialDeriv_negEntropy {n : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    {ν : Fin (n + 1) → ℝ} (hpos : ∀ k : Fin (n + 1), 0 < ν k) (i : Fin (n + 1)) :
    HasDerivAt (fun t : ℝ ↦ negEntropy p (Function.update ν i t))
      (Real.log (ν i / ((∑ k : Fin (n + 1), ν k) * p.weights i))) (ν i) := by
  let S : ℝ := ∑ k : Fin (n + 1), ν k
  have hS_pos : 0 < S := Finset.sum_pos (fun k _ ↦ hpos k) Finset.univ_nonempty
  have hS_deriv : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin (n + 1), Function.update ν i t k) 1 (ν i) := by
    have h1 : (∑ k : Fin (n + 1), if k = i then (1 : ℝ) else 0) = 1 := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hasDerivAt_update_apply ν i k
    rw [h1] at hsum
    convert hsum using 1; ext t; simp only [Finset.sum_apply]
  have hterm_deriv : ∀ k : Fin (n + 1),
      HasDerivAt
        (fun t : ℝ ↦ Function.update ν i t k *
          Real.log (Function.update ν i t k /
            ((∑ m : Fin (n + 1), Function.update ν i t m) * p.weights k)))
        ((if k = i then (1 : ℝ) else 0) * Real.log (ν k / (S * p.weights k)) +
          ((if k = i then (1 : ℝ) else 0) - ν k / S))
        (ν i) := by
    intro k
    have hf := hasDerivAt_update_apply ν i k
    have hden := hS_deriv.mul_const (p.weights k)
    have hden_ne : (∑ m : Fin (n + 1), Function.update ν i (ν i) m) * p.weights k ≠ 0 := by
      rw [Function.update_eq_self]; exact mul_ne_zero hS_pos.ne' (hp k).ne'
    have hquo : HasDerivAt
        (fun t : ℝ ↦ Function.update ν i t k /
          ((∑ m : Fin (n + 1), Function.update ν i t m) * p.weights k))
        (((if k = i then 1 else 0) * (S * p.weights k) - ν k * (1 * p.weights k)) /
          (S * p.weights k) ^ 2)
        (ν i) := by
      convert hf.div hden hden_ne using 1; rw [Function.update_eq_self]
    have hquo_ne : Function.update ν i (ν i) k /
        ((∑ m : Fin (n + 1), Function.update ν i (ν i) m) * p.weights k) ≠ 0 := by
      rw [Function.update_eq_self]
      exact div_ne_zero (hpos k).ne' (mul_ne_zero hS_pos.ne' (hp k).ne')
    have hmul := hf.mul (hquo.log hquo_ne)
    convert hmul using 1
    rw [Function.update_eq_self]
    have hpk : p.weights k ≠ 0 := (hp k).ne'
    have hνk : ν k ≠ 0 := (hpos k).ne'
    have hS : ∑ m : Fin (n + 1), ν m ≠ 0 := hS_pos.ne'
    dsimp only [S]; field_simp [hpk, hνk, hS]
  have htotal : HasDerivAt (fun t : ℝ ↦ negEntropy p (Function.update ν i t))
      (∑ k : Fin (n + 1),
        ((if k = i then (1 : ℝ) else 0) * Real.log (ν k / (S * p.weights k)) +
          ((if k = i then (1 : ℝ) else 0) - ν k / S)))
      (ν i) := by
    convert HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm_deriv k using 1
    ext t; simp only [negEntropy_def, Finset.sum_apply]
  have hsum_val :
      (∑ k : Fin (n + 1),
        ((if k = i then (1 : ℝ) else 0) * Real.log (ν k / (S * p.weights k)) +
          ((if k = i then (1 : ℝ) else 0) - ν k / S))) =
        Real.log (ν i / (S * p.weights i)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_div]
    have hSS : S / S = 1 := div_self hS_pos.ne'
    linarith
  rwa [hsum_val] at htotal

/-- Stationarity relation at the Boltzmann–Gibbs optimizer $\hat{\nu}^*(\mu)$:
$-\frac{\partial \Phi}{\partial \nu_i}\big|_{\hat{\nu}^*(\mu)} = \mu_i - \Psi(\mu)$,
matching $\mu_i$ up to the additive gauge constant $\Psi(\mu)$. -/
theorem neg_partialDeriv_negEntropy_gibbsOptimizer {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    -Real.log
      ((gibbsOptimizer hp μ).weights i /
        ((∑ k : Fin (n + 1), (gibbsOptimizer hp μ).weights k) * p.weights i)) =
      μ i - freeEnergy p μ := by
  have hsum : ∑ k : Fin (n + 1), (gibbsOptimizer hp μ).weights k = 1 :=
    (gibbsOptimizer hp μ).total_of_fintype
  have hZ : 0 < partitionFn p μ := partitionFn_pos hp μ
  have hpi : p.weights i ≠ 0 := (hp i).ne'
  rw [hsum, one_mul, gibbsOptimizer_weights]
  have hdiv : (p.weights i * Real.exp (-μ i) / partitionFn p μ) / p.weights i =
      Real.exp (-μ i) / partitionFn p μ := by
    field_simp [hpi, hZ.ne']
  rw [hdiv, Real.log_div (Real.exp_pos (-μ i)).ne' hZ.ne', Real.log_exp, freeEnergy_def]
  ring

/-- Under the additive gauge normalization $\Psi(\mu) = 0$, the negative coordinate partial
derivative of $\Phi$ at $\hat{\nu}^*(\mu)$ equals $\mu_i$ verbatim. -/
theorem neg_partialDeriv_negEntropy_gibbsOptimizer_of_freeEnergy_eq_zero {n : ℕ}
    {p : ProbSimplex n} (hp : IsInteriorPrior p) {μ : Fin (n + 1) → ℝ}
    (h0 : freeEnergy p μ = 0) (i : Fin (n + 1)) :
    -Real.log
      ((gibbsOptimizer hp μ).weights i /
        ((∑ k : Fin (n + 1), (gibbsOptimizer hp μ).weights k) * p.weights i)) =
      μ i := by
  rw [neg_partialDeriv_negEntropy_gibbsOptimizer hp μ i, h0, sub_zero]

/-- Coordinate partial derivative of $-\Phi(\nu)$ at the Boltzmann–Gibbs optimizer
$\hat{\nu}^*(\mu)$:
$-\frac{\partial \Phi}{\partial \nu_i}\big|_{\hat{\nu}^*(\mu)} = \mu_i - \Psi(\mu)$. -/
theorem hasPartialDeriv_neg_negEntropy_gibbsOptimizer {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    HasDerivAt
      (fun t : ℝ ↦ -negEntropy p (Function.update (simplexCoords (gibbsOptimizer hp μ)) i t))
      (μ i - freeEnergy p μ) ((gibbsOptimizer hp μ).weights i) := by
  have hderiv :
      HasDerivAt
        (fun t : ℝ ↦ -negEntropy p (Function.update (simplexCoords (gibbsOptimizer hp μ)) i t))
        (-Real.log ((gibbsOptimizer hp μ).weights i /
          ((∑ k : Fin (n + 1), (gibbsOptimizer hp μ).weights k) * p.weights i)))
        ((gibbsOptimizer hp μ).weights i) :=
    (hasPartialDeriv_negEntropy hp (gibbsOptimizer_weights_pos hp μ) i).neg
  rwa [neg_partialDeriv_negEntropy_gibbsOptimizer hp μ i] at hderiv

/-- Under the gauge normalization $\Psi(\mu) = 0$, the negative coordinate partial derivative
of $\Phi$ at $\hat{\nu}^*(\mu)$ equals $\mu_i$ verbatim. -/
theorem hasPartialDeriv_neg_negEntropy_gibbsOptimizer_of_freeEnergy_eq_zero {n : ℕ}
    {p : ProbSimplex n} (hp : IsInteriorPrior p) {μ : Fin (n + 1) → ℝ}
    (h0 : freeEnergy p μ = 0) (i : Fin (n + 1)) :
    HasDerivAt
      (fun t : ℝ ↦ -negEntropy p (Function.update (simplexCoords (gibbsOptimizer hp μ)) i t))
      (μ i) ((gibbsOptimizer hp μ).weights i) := by
  simpa [h0] using hasPartialDeriv_neg_negEntropy_gibbsOptimizer hp μ i

/-! ### Linear observables and holographic change of variables -/

/-- Matrix representation of observable expectations: for every $\hat{\nu} \in \mathscr{M}_n$,
$\hat{\nu} \mathbf{G}_J = (1, x_1, \dots, x_J)$ with $x_j = \sum_{i=0}^n \hat{\nu}_i g_j(i)$. -/
theorem vecMul_observableMatrix_eq_cons {n J : ℕ} (g : Fin J → Fin (n + 1) → ℝ)
    (ν : ProbSimplex n) :
    Matrix.vecMul (simplexCoords ν) (observableMatrix g) =
      Fin.cons 1 (observableExpectation g ν) := by
  ext j; refine Fin.cases (by simp [Matrix.vecMul, dotProduct])
    (fun k ↦ by simp [Matrix.vecMul, dotProduct]) j

/-- Recovery of simplex coordinates $\hat{\nu} = \mathbf{x}\mathbf{G}_n^{-1}$ from holographic
observables $\mathbf{x} = \hat{\nu}\mathbf{G}_n$ when $\mathbf{G}_n$ is invertible. -/
theorem simplexCoords_eq_vecMul_inv {n : ℕ} {g : Fin n → Fin (n + 1) → ℝ}
    (hG : IsUnit (observableMatrix g).det) {ν : ProbSimplex n} {x : Fin (n + 1) → ℝ}
    (hx : Matrix.vecMul (simplexCoords ν) (observableMatrix g) = x) :
    simplexCoords ν = Matrix.vecMul x (observableMatrix g)⁻¹ := by
  rw [← hx, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hG, Matrix.vecMul_one]

/-- Equality of simplex neg-entropy $\Phi(\hat{\nu})$ and holographic neg-entropy
$\Phi_{\mathbf{x}}(\mathbf{x}) = \Phi(\mathbf{x}\mathbf{G}_n^{-1})$ under $\mathbf{x} =
\hat{\nu}\mathbf{G}_n$. -/
theorem simplexNegEntropy_eq_holographicNegEntropy {n : ℕ} (p : ProbSimplex n)
    {g : Fin n → Fin (n + 1) → ℝ} (hG : IsUnit (observableMatrix g).det)
    {ν : ProbSimplex n} {x : Fin (n + 1) → ℝ}
    (hx : Matrix.vecMul (simplexCoords ν) (observableMatrix g) = x) :
    simplexNegEntropy p ν = holographicNegEntropy p g x := by
  rw [simplexNegEntropy_def, holographicNegEntropy_def, simplexCoords_eq_vecMul_inv hG hx]

/-- Invertibility of the $(n + 1) \times (n + 1)$ observable matrix $\mathbf{G}_n$ is equivalent
to linear independence of its columns $(g_0, g_1, \dots, g_n)$ over $\mathbb{R}$. -/
theorem isUnit_det_observableMatrix_iff_linearIndependent {n : ℕ}
    (g : Fin n → Fin (n + 1) → ℝ) :
    IsUnit (observableMatrix g).det ↔
      LinearIndependent ℝ
        (fun j : Fin (n + 1) ↦ fun i : Fin (n + 1) ↦ observableMatrix g i j) := by
  rw [isUnit_iff_ne_zero, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff,
    Fintype.linearIndependent_iff]
  push Not
  refine ⟨fun h v hv ↦ by_contra fun hv0 ↦
      h v (fun hveq ↦ hv0 (fun i ↦ congr_fun hveq i)) (funext fun i ↦ ?_),
      fun h v hv0 hv ↦ hv0 (funext fun j ↦ h v (funext fun i ↦ ?_) j)⟩
  · simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hv i
  · simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hv i

/-- Unique recovery of $\hat{\nu} \in \mathscr{M}_n$ solving $\hat{\nu}\mathbf{G}_n = \mathbf{x}$
when $\mathbf{G}_n$ is invertible. -/
theorem existsUnique_simplexCoords_of_vecMul_eq {n : ℕ} {g : Fin n → Fin (n + 1) → ℝ}
    (hG : IsUnit (observableMatrix g).det) {ν₀ : ProbSimplex n} {x : Fin (n + 1) → ℝ}
    (hx : Matrix.vecMul (simplexCoords ν₀) (observableMatrix g) = x) :
    ∃! ν : ProbSimplex n, Matrix.vecMul (simplexCoords ν) (observableMatrix g) = x := by
  refine ⟨ν₀, hx, fun ν hν ↦ ?_⟩
  ext i
  simpa [simplexCoords_apply] using
    (congr_fun (simplexCoords_eq_vecMul_inv hG hν) i).trans
      (congr_fun (simplexCoords_eq_vecMul_inv hG hx) i).symm

/-- Characterization of the holographic image of the probability simplex $\mathscr{M}_n$ under an
invertible $(n + 1) \times (n + 1)$ observable matrix $\mathbf{G}_n$. -/
theorem holographic_simplex_iff {n : ℕ} {g : Fin n → Fin (n + 1) → ℝ}
    (hG : IsUnit (observableMatrix g).det) (x : Fin (n + 1) → ℝ) :
    (∃ ν : ProbSimplex n, Matrix.vecMul (simplexCoords ν) (observableMatrix g) = x) ↔
      x 0 = 1 ∧ ∀ i : Fin (n + 1), 0 ≤ Matrix.vecMul x (observableMatrix g)⁻¹ i := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ν, rfl⟩
    refine ⟨by rw [vecMul_observableMatrix_eq_cons]; rfl, fun i ↦ ?_⟩
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hG, Matrix.vecMul_one]
    exact simplexCoords_nonneg ν i
  · rintro ⟨hx0, hnonneg⟩
    have hmul :
        Matrix.vecMul (Matrix.vecMul x (observableMatrix g)⁻¹) (observableMatrix g) = x := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hG, Matrix.vecMul_one]
    have hsum : ∑ i : Fin (n + 1), Matrix.vecMul x (observableMatrix g)⁻¹ i = 1 := by
      simpa [Matrix.vecMul, dotProduct] using (show
        Matrix.vecMul (Matrix.vecMul x (observableMatrix g)⁻¹) (observableMatrix g) 0 = 1 by
          rw [hmul, hx0])
    refine ⟨mkProbSimplex (Matrix.vecMul x (observableMatrix g)⁻¹) hnonneg hsum, ?_⟩
    simpa [simplexCoords_mkProbSimplex] using hmul

/-- Unique preimage in $\mathscr{M}_n$ for every point $\mathbf{x}$ in the holographic simplex
when $\mathbf{G}_n$ is invertible. -/
theorem existsUnique_of_mem_holographicSimplex {n : ℕ} {g : Fin n → Fin (n + 1) → ℝ}
    (hG : IsUnit (observableMatrix g).det) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ holographicSimplex g) :
    ∃! ν : ProbSimplex n, Matrix.vecMul (simplexCoords ν) (observableMatrix g) = x := by
  obtain ⟨ν₀, hν₀⟩ := (holographic_simplex_iff hG x).mpr hx
  exact existsUnique_simplexCoords_of_vecMul_eq hG hν₀

private lemma mulVec_observableMatrix_cons_zero {n J : ℕ} (g : Fin J → Fin (n + 1) → ℝ)
    (y : Fin J → ℝ) (i : Fin (n + 1)) :
    Matrix.mulVec (observableMatrix g) (Fin.cons 0 y) i = ∑ j : Fin J, g j i * y j := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma sum_weights_mul_mulVec_observableMatrix {n J : ℕ} (g : Fin J → Fin (n + 1) → ℝ)
    (y : Fin J → ℝ) (ν : ProbSimplex n) :
    (∑ i : Fin (n + 1), ν.weights i * Matrix.mulVec (observableMatrix g) (Fin.cons 0 y) i) =
      ∑ j : Fin J, observableExpectation g ν j * y j := by
  simp_rw [mulVec_observableMatrix_cons_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [observableExpectation_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Equivalence between the holographic free energy $\Psi_{\mathbf{y}}(\mathbf{y})$ and the
simplex infimum over $\hat{\nu} \in \mathscr{M}_n$ when $\mathbf{G}_n$ is invertible. -/
theorem holographicFreeEnergy_eq_sInf_simplex {n : ℕ} (p : ProbSimplex n)
    {g : Fin n → Fin (n + 1) → ℝ} (hG : IsUnit (observableMatrix g).det) (y : Fin n → ℝ) :
    holographicFreeEnergy p g y =
      sInf (Set.range fun ν : ProbSimplex n ↦
        (∑ j : Fin n, observableExpectation g ν j * y j) + simplexNegEntropy p ν) := by
  rw [holographicFreeEnergy_def]; congr 1; ext r
  simp only [Set.mem_image, mem_holographicSimplex_iff, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx_mem, rfl⟩
    obtain ⟨ν, hν⟩ := (holographic_simplex_iff hG x).mpr hx_mem
    refine ⟨ν, ?_⟩
    have hx_succ : ∀ j : Fin n, observableExpectation g ν j = x j.succ := fun j ↦ by
      simpa [vecMul_observableMatrix_eq_cons] using congr_fun hν j.succ
    simp_rw [hx_succ, simplexNegEntropy_eq_holographicNegEntropy p hG hν]
  · rintro ⟨ν, rfl⟩
    let x := Matrix.vecMul (simplexCoords ν) (observableMatrix g)
    refine ⟨x, (holographic_simplex_iff hG x).mp ⟨ν, rfl⟩, ?_⟩
    have hx_succ : ∀ j : Fin n, x j.succ = observableExpectation g ν j := fun j ↦ by
      simp [x, vecMul_observableMatrix_eq_cons]
    simp_rw [hx_succ, simplexNegEntropy_eq_holographicNegEntropy p hG (rfl : x = x)]

/-- Linear transformation identity for the holographic free energy:
$\Psi_{\mathbf{y}}(\mathbf{y}) = \Psi(\mathbf{G}_n (0, y_1, \dots, y_n)^{\mathsf{T}})$. -/
theorem holographicFreeEnergy_eq_freeEnergy_mulVec {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {g : Fin n → Fin (n + 1) → ℝ}
    (hG : IsUnit (observableMatrix g).det) (y : Fin n → ℝ) :
    holographicFreeEnergy p g y =
      freeEnergy p (Matrix.mulVec (observableMatrix g) (Fin.cons 0 y)) := by
  rw [holographicFreeEnergy_eq_sInf_simplex p hG y,
    freeEnergy_eq_sInf_simplex hp (Matrix.mulVec (observableMatrix g) (Fin.cons 0 y))]
  congr 1
  ext r
  simp only [Set.mem_range, sum_weights_mul_mulVec_observableMatrix]

/-- Holographic $\mathbf{x}$-space variational formulation of $\Psi_{\mathbf{y}}(\mathbf{y})$:
$\Psi_{\mathbf{y}}(\mathbf{y}) = \inf_{\mathbf{x}} \{\sum_{j=1}^n x_j y_j +
\Phi_{\mathbf{x}}(\mathbf{x})\}$ over realizable $\mathbf{x} = (1, x_1, \dots, x_n)$. -/
theorem holographicFreeEnergy_eq_sInf_x {n : ℕ} (p : ProbSimplex n)
    (g : Fin n → Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    holographicFreeEnergy p g y =
      sInf ((fun x : Fin (n + 1) → ℝ ↦
        (∑ j : Fin n, x j.succ * y j) + holographicNegEntropy p g x) ''
        {x : Fin (n + 1) → ℝ |
          x 0 = 1 ∧ ∀ i : Fin (n + 1), 0 ≤ Matrix.vecMul x (observableMatrix g)⁻¹ i}) :=
  holographicFreeEnergy_def p g y

/-! ### Contraction principle and projection under partial information -/

private def simplexLeafCoords {n J : ℕ} (g : Fin J → Fin (n + 1) → ℝ) (x' : Fin J → ℝ) :
    Set (Fin (n + 1) → ℝ) :=
  {w : Fin (n + 1) → ℝ |
    (∀ i : Fin (n + 1), w i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ i : Fin (n + 1), w i = 1) ∧
      ∀ j : Fin J, ∑ i : Fin (n + 1), w i * g j i = x' j}

private lemma isCompact_simplexLeafCoords {n J : ℕ} (g : Fin J → Fin (n + 1) → ℝ)
    (x' : Fin J → ℝ) : IsCompact (simplexLeafCoords g x') := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsum : IsClosed {w : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), w i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hobs :
      IsClosed (⋂ j : Fin J, {w : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), w i * g j i = x' j}) :=
    isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) continuous_const
  have heq : simplexLeafCoords g x' =
      (Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1) ∩
        ({w : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), w i = 1} ∩
          ⋂ j : Fin J, {w : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), w i * g j i = x' j}) := by
    ext w
    simp only [simplexLeafCoords, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact hbox.inter_right (hsum.inter hobs)

/-- Unique attainment of the contracted neg-entropy $\varphi(x') = \inf\{\Phi(\hat{\nu}) \mid
\hat{\nu} \in \mathscr{M}_n,\, \mathbb{E}_{\hat{\nu}}[g] = x'\}$ on every nonempty affine leaf
$x' \in \mathrm{feasibleMeans}(g)$ for an interior prior $p$. -/
theorem contractedNegEntropy_attained {n J : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    {g : Fin J → Fin (n + 1) → ℝ} {x' : Fin J → ℝ} (hx' : x' ∈ feasibleMeans g) :
    ∃! ν : ProbSimplex n, ν ∈ feasibleLeaf g x' ∧
      IsMinOn (fun w : ProbSimplex n ↦ simplexNegEntropy p w) (feasibleLeaf g x') ν ∧
      contractedNegEntropy p g x' = simplexNegEntropy p ν := by
  let f : (Fin (n + 1) → ℝ) → ℝ :=
    fun w ↦ ∑ i : Fin (n + 1), p.weights i * klFun (w i / p.weights i)
  have hf_cont : Continuous f := by unfold f; fun_prop
  obtain ⟨ν₀, hν₀⟩ := hx'
  have hL_ne : (simplexLeafCoords g x').Nonempty :=
    ⟨simplexCoords ν₀, fun i ↦ ⟨ν₀.weights_nonneg i, ν₀.weights_apply_le_one i⟩,
      sum_simplexCoords ν₀, fun j ↦ by simpa [observableExpectation_apply] using congr_fun hν₀ j⟩
  obtain ⟨wStar, hwStar, hwStar_min⟩ :=
    (isCompact_simplexLeafCoords g x').exists_isMinOn hL_ne hf_cont.continuousOn
  let νStar : ProbSimplex n := mkProbSimplex wStar (fun i ↦ (hwStar.1 i).1) hwStar.2.1
  have hνStar_mem : νStar ∈ feasibleLeaf g x' := by
    rw [mem_feasibleLeaf_iff]; ext j
    simpa [νStar, observableExpectation_apply] using hwStar.2.2 j
  have hνStar_eq : simplexNegEntropy p νStar = f wStar := by
    rw [simplexNegEntropy_eq_sum_klFun hp]; simp [νStar, f]
  have hνStar_min :
      IsMinOn (fun w : ProbSimplex n ↦ simplexNegEntropy p w) (feasibleLeaf g x') νStar := by
    intro w hw; dsimp only [Set.mem_ofPred_eq]
    rw [hνStar_eq, simplexNegEntropy_eq_sum_klFun hp w]
    exact hwStar_min ⟨fun i ↦ ⟨w.weights_nonneg i, w.weights_apply_le_one i⟩,
      sum_simplexCoords w, fun j ↦ by simpa [observableExpectation_apply] using congr_fun hw j⟩
  have hνStar_inf : contractedNegEntropy p g x' = simplexNegEntropy p νStar := by
    rw [contractedNegEntropy_def]
    refine le_antisymm
      (csInf_le ⟨simplexNegEntropy p νStar, by rintro _ ⟨w, hw, rfl⟩; exact hνStar_min hw⟩
        ⟨νStar, hνStar_mem, rfl⟩)
      (le_csInf ⟨simplexNegEntropy p νStar, νStar, hνStar_mem, rfl⟩
        (by rintro _ ⟨w, hw, rfl⟩; exact hνStar_min hw))
  refine ⟨νStar, ⟨hνStar_mem, hνStar_min, hνStar_inf⟩, fun ν ⟨hν_mem, _, hν_inf⟩ ↦ ?_⟩
  by_contra hne
  have hcoords_ne : simplexCoords ν ≠ simplexCoords νStar :=
    fun h ↦ hne (by ext i; exact congr_fun h i)
  let wMid : Fin (n + 1) → ℝ := (1 / 2 : ℝ) • simplexCoords ν + (1 / 2 : ℝ) • simplexCoords νStar
  have hwMid_nonneg : ∀ i : Fin (n + 1), 0 ≤ wMid i := fun i ↦
    add_nonneg (mul_nonneg (by norm_num) (ν.weights_nonneg i))
      (mul_nonneg (by norm_num) (νStar.weights_nonneg i))
  have hwMid_sum : ∑ i : Fin (n + 1), wMid i = 1 := by
    simp only [wMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, simplexCoords_apply, ν.total_of_fintype, νStar.total_of_fintype]
    norm_num
  let νMid : ProbSimplex n := mkProbSimplex wMid hwMid_nonneg hwMid_sum
  have hνMid_mem : νMid ∈ feasibleLeaf g x' := by
    rw [mem_feasibleLeaf_iff]; ext j
    have h1 : (∑ i : Fin (n + 1), ν.weights i * g j i) = x' j := by
      simpa [observableExpectation_apply] using congr_fun hν_mem j
    have h2 : (∑ i : Fin (n + 1), νStar.weights i * g j i) = x' j := by
      simpa [observableExpectation_apply] using congr_fun hνStar_mem j
    simp only [observableExpectation_apply, νMid, mkProbSimplex_weights, wMid, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, simplexCoords_apply, add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [h1, h2]; ring
  have hstrict := (strictConvexOn_negEntropy_simplex hp).2
    ⟨simplexCoords_nonneg ν, sum_simplexCoords ν⟩
    ⟨simplexCoords_nonneg νStar, sum_simplexCoords νStar⟩
    hcoords_ne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid_eq : simplexNegEntropy p νMid = negEntropy p wMid := by
    rw [simplexNegEntropy_def, simplexCoords_mkProbSimplex]
  rw [← simplexNegEntropy_def p ν, ← simplexNegEntropy_def p νStar, ← hν_inf, ← hνStar_inf,
    smul_eq_mul, ← hmid_eq] at hstrict
  have hle : simplexNegEntropy p νStar ≤ simplexNegEntropy p νMid := hνStar_min hνMid_mem
  linarith

/-- Existence projection of `contractedNegEntropy_attained`: on every nonempty affine leaf
$x' \in \mathrm{feasibleMeans}(g)$ for an interior prior $p$, there exists a minimizer
$\hat{\nu} \in \mathscr{M}_n$ attaining $\varphi(x') = \Phi(\hat{\nu})$. -/
theorem contractedNegEntropy_exists_isMinOn {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {g : Fin J → Fin (n + 1) → ℝ} {x' : Fin J → ℝ}
    (hx' : x' ∈ feasibleMeans g) :
    ∃ ν ∈ feasibleLeaf g x',
      IsMinOn (fun w : ProbSimplex n ↦ simplexNegEntropy p w) (feasibleLeaf g x') ν ∧
        contractedNegEntropy p g x' = simplexNegEntropy p ν :=
  (contractedNegEntropy_attained hp hx').exists

/-- Contraction of the holographic neg-entropy $\Phi_{\mathbf{x}}$ onto the first $J \le n$
observables: $\varphi(x'_1, \dots, x'_J) = \inf_{x_{J+1}, \dots, x_n}
\{\Phi_{\mathbf{x}}(1, x'_1, \dots, x'_J, x_{J+1}, \dots, x_n)\}$. -/
theorem contractedNegEntropy_eq_holographic_sInf {n J : ℕ} (p : ProbSimplex n) (hJn : J ≤ n)
    {g : Fin J → Fin (n + 1) → ℝ} {gFull : Fin n → Fin (n + 1) → ℝ}
    (hgFull : ∀ (j : Fin J) (h : (j : ℕ) < n), gFull ⟨j, h⟩ = g j)
    (hG : IsUnit (observableMatrix gFull).det) (x' : Fin J → ℝ) :
    contractedNegEntropy p g x' =
      sInf ((fun x : Fin (n + 1) → ℝ ↦ holographicNegEntropy p gFull x) ''
        {x : Fin (n + 1) → ℝ |
          x 0 = 1 ∧
            (∀ (j : Fin J) (h : (j : ℕ) < n), x (Fin.succ ⟨j, h⟩) = x' j) ∧
            ∀ i : Fin (n + 1), 0 ≤ Matrix.vecMul x (observableMatrix gFull)⁻¹ i}) := by
  rw [contractedNegEntropy_def]; congr 1; ext r
  simp only [Set.mem_image, mem_feasibleLeaf_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨ν, hν, rfl⟩
    let x := Matrix.vecMul (simplexCoords ν) (observableMatrix gFull)
    obtain ⟨hx0, hnonneg⟩ := (holographic_simplex_iff hG x).mp ⟨ν, rfl⟩
    refine ⟨x, ⟨hx0, fun j h ↦ ?_, hnonneg⟩,
      (simplexNegEntropy_eq_holographicNegEntropy p hG (rfl : x = x)).symm⟩
    have hxj : x (Fin.succ ⟨j, h⟩) = observableExpectation gFull ν ⟨j, h⟩ := by
      dsimp only [x]; rw [vecMul_observableMatrix_eq_cons, Fin.cons_succ]
    rw [hxj, observableExpectation_apply]; simp_rw [hgFull j h]
    simpa [observableExpectation_apply] using congr_fun hν j
  · rintro ⟨x, ⟨hx0, hx_proj, hnonneg⟩, rfl⟩
    obtain ⟨ν, hν⟩ := (holographic_simplex_iff hG x).mpr ⟨hx0, hnonneg⟩
    refine ⟨ν, ?_, simplexNegEntropy_eq_holographicNegEntropy p hG hν⟩
    ext j
    have hj_lt : (j : ℕ) < n := Nat.lt_of_lt_of_le j.isLt hJn
    have hxj : observableExpectation gFull ν ⟨j, hj_lt⟩ = x (Fin.succ ⟨j, hj_lt⟩) := by
      have h := congr_fun hν (Fin.succ ⟨j, hj_lt⟩)
      rw [vecMul_observableMatrix_eq_cons, Fin.cons_succ] at h; exact h
    rw [observableExpectation_apply]; simp_rw [← hgFull j hj_lt]
    rw [← observableExpectation_apply, hxj, hx_proj j hj_lt]

private lemma freeEnergy_mulVec_le_contractedFreeEnergy_obj {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) :
    ∀ r ∈ ((fun x' : Fin J → ℝ ↦
        (∑ j : Fin J, x' j * y' j) + contractedNegEntropy p g x') '' feasibleMeans g),
      freeEnergy p (Matrix.mulVec (observableMatrix g) (Fin.cons 0 y')) ≤ r := by
  let μ := Matrix.mulVec (observableMatrix g) (Fin.cons 0 y')
  rintro _ ⟨x', hx', rfl⟩
  obtain ⟨ν, hν_leaf, _, hφ_eq⟩ := (contractedNegEntropy_attained hp hx').exists
  have hν_exp : observableExpectation g ν = x' := (mem_feasibleLeaf_iff g x' ν).mp hν_leaf
  calc
    freeEnergy p μ ≤ (∑ i : Fin (n + 1), ν.weights i * μ i) + simplexNegEntropy p ν :=
      freeEnergy_le_linear_add_simplexNegEntropy hp μ ν
    _ = (∑ j : Fin J, observableExpectation g ν j * y' j) + simplexNegEntropy p ν := by
      rw [sum_weights_mul_mulVec_observableMatrix]
    _ = (∑ j : Fin J, x' j * y' j) + contractedNegEntropy p g x' := by rw [hν_exp, hφ_eq]

private lemma contractedFreeEnergy_obj_gibbsOptimizer_le {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) :
    (∑ j : Fin J, observableExpectation g
        (gibbsOptimizer hp (Matrix.mulVec (observableMatrix g) (Fin.cons 0 y'))) j * y' j) +
      contractedNegEntropy p g (observableExpectation g
        (gibbsOptimizer hp (Matrix.mulVec (observableMatrix g) (Fin.cons 0 y')))) ≤
      freeEnergy p (Matrix.mulVec (observableMatrix g) (Fin.cons 0 y')) := by
  let μ := Matrix.mulVec (observableMatrix g) (Fin.cons 0 y')
  let νStar := gibbsOptimizer hp μ
  let x'Star := observableExpectation g νStar
  have hφ_le : contractedNegEntropy p g x'Star ≤ simplexNegEntropy p νStar := by
    rw [contractedNegEntropy_def]
    exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact simplexNegEntropy_nonneg hp w⟩
      ⟨νStar, rfl, rfl⟩
  calc
    (∑ j : Fin J, x'Star j * y' j) + contractedNegEntropy p g x'Star
      ≤ (∑ j : Fin J, x'Star j * y' j) + simplexNegEntropy p νStar := add_le_add_right hφ_le _
    _ = (∑ i : Fin (n + 1), νStar.weights i * μ i) + simplexNegEntropy p νStar := by
        rw [sum_weights_mul_mulVec_observableMatrix]
    _ = freeEnergy p μ := (linear_add_simplexNegEntropy_eq_freeEnergy_iff hp μ νStar).mpr rfl

/-- Linear representation of the contracted free energy:
$\psi(y') = \Psi(\mathbf{G}_J (0, y'_1, \dots, y'_J)^{\mathsf{T}})$. -/
theorem contractedFreeEnergy_eq_freeEnergy_mulVec {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) :
    contractedFreeEnergy p g y' =
      freeEnergy p (Matrix.mulVec (observableMatrix g) (Fin.cons 0 y')) := by
  let μ := Matrix.mulVec (observableMatrix g) (Fin.cons 0 y')
  have hlb := freeEnergy_mulVec_le_contractedFreeEnergy_obj hp g y'
  rw [contractedFreeEnergy_def]
  refine le_antisymm ?_ ?_
  · let x'Star := observableExpectation g (gibbsOptimizer hp μ)
    exact (csInf_le ⟨freeEnergy p μ, hlb⟩ ⟨x'Star, ⟨gibbsOptimizer hp μ, rfl⟩, rfl⟩).trans
      (contractedFreeEnergy_obj_gibbsOptimizer_le hp g y')
  · let x'₀ := observableExpectation g p
    exact le_csInf
      ⟨(∑ j : Fin J, x'₀ j * y' j) + contractedNegEntropy p g x'₀, x'₀, ⟨p, rfl⟩, rfl⟩ hlb

/-- Ensemble partition function formula for the contracted free energy:
$\psi(y') = -\ln Z(y') = -\ln \sum_{i=0}^n p_i \exp(-\sum_{j=0}^{J-1} g_j(i) y'_j)$
from Eq. `\label{eq11}`(b). -/
theorem contractedFreeEnergy_eq_neg_log_ensemblePartitionFn {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) :
    contractedFreeEnergy p g y' = -Real.log (ensemblePartitionFn p g y') := by
  rw [contractedFreeEnergy_eq_freeEnergy_mulVec hp g y', freeEnergy_def,
    ensemblePartitionFn_def, partitionFn_def]
  simp_rw [mulVec_observableMatrix_cons_zero]

/-- Projection of the holographic free energy under missing information:
$\psi(y'_1, \dots, y'_J) = \Psi_{\mathbf{y}}(y'_1, \dots, y'_J, 0, \dots, 0)$. -/
theorem contractedFreeEnergy_eq_holographic_proj {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (hJn : J ≤ n)
    {g : Fin J → Fin (n + 1) → ℝ} {gFull : Fin n → Fin (n + 1) → ℝ}
    (hgFull : ∀ (j : Fin J) (h : (j : ℕ) < n), gFull ⟨j, h⟩ = g j)
    (hGFull : IsUnit (observableMatrix gFull).det)
    (y' : Fin J → ℝ) :
    contractedFreeEnergy p g y' =
      holographicFreeEnergy p gFull
        (fun k : Fin n ↦ if hk : (k : ℕ) < J then y' ⟨k, hk⟩ else 0) := by
  rw [contractedFreeEnergy_eq_freeEnergy_mulVec hp g y',
    holographicFreeEnergy_eq_freeEnergy_mulVec hp hGFull]
  congr 1; ext i
  rw [mulVec_observableMatrix_cons_zero, mulVec_observableMatrix_cons_zero]
  let embed : Fin J → Fin n := fun j ↦ ⟨j, Nat.lt_of_lt_of_le j.isLt hJn⟩
  have hembed_inj : Function.Injective embed := fun j₁ j₂ h ↦
    Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  have hsum_img : (∑ j : Fin J, g j i * y' j) =
      ∑ k ∈ Finset.univ.image embed,
        gFull k i * (if hk : (k : ℕ) < J then y' ⟨k, hk⟩ else 0) := by
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hembed_inj h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [embed, j.isLt, ↓reduceDIte, hgFull j (Nat.lt_of_lt_of_le j.isLt hJn)]
  rw [hsum_img]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not ↦ ?_
  have hk_ge : ¬ ((k : ℕ) < J) := fun hk ↦
    hk_not (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  simp [hk_ge]

/-- Legendre–Fenchel transform of the contracted neg-entropy $\varphi(x')$:
$\psi(y') = \inf_{x' \in \mathrm{feasibleMeans}(g)} \{\sum_{j=1}^J x'_j y'_j + \varphi(x')\}$. -/
theorem contractedFreeEnergy_eq_sInf_feasibleMeans {n J : ℕ} (p : ProbSimplex n)
    (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) :
    contractedFreeEnergy p g y' =
      sInf ((fun x' : Fin J → ℝ ↦ (∑ j : Fin J, x' j * y' j) + contractedNegEntropy p g x') ''
        feasibleMeans g) :=
  contractedFreeEnergy_def p g y'

/-- Fenchel conjugate of the extended-real contracted neg-entropy $\varphi$ under the
canonical Euclidean dot pairing: $\varphi^*(w') = -\psi(-w')$. -/
theorem contractedNegEntropyExt_fenchelConjugate {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (w' : Fin J → ℝ) :
    TauCeti.fenchelConjugate (dotPairing J) (contractedNegEntropyExt p g) w' =
      (-contractedFreeEnergy p g (-w') : EReal) := by
  let μ := Matrix.mulVec (observableMatrix g) (Fin.cons 0 (-w'))
  have hlb := freeEnergy_mulVec_le_contractedFreeEnergy_obj hp g (-w')
  have hdot : ∀ u : Fin J → ℝ, dotPairing J u w' = -∑ j : Fin J, u j * (-w' j) := fun u ↦ by
    simp only [dotPairing_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine le_antisymm (TauCeti.fenchelConjugate_le (dotPairing J) fun x' ↦ ?_) ?_
  · by_cases hx' : x' ∈ feasibleMeans g
    · rw [contractedNegEntropyExt_of_mem p hx', ← EReal.coe_sub, ← EReal.coe_neg,
        EReal.coe_le_coe_iff]
      have hcsInf : contractedFreeEnergy p g (-w') ≤
          (∑ j : Fin J, x' j * (-w' j)) + contractedNegEntropy p g x' := by
        rw [contractedFreeEnergy_def]; exact csInf_le ⟨freeEnergy p μ, hlb⟩ ⟨x', hx', rfl⟩
      linarith [hdot x']
    · rw [contractedNegEntropyExt_of_not_mem p hx']; simp
  · let νStar := gibbsOptimizer hp μ
    let x'Star := observableExpectation g νStar
    have hx'Star : x'Star ∈ feasibleMeans g := ⟨νStar, rfl⟩
    have hcsInf : contractedFreeEnergy p g (-w') ≤
        (∑ j : Fin J, x'Star j * (-w' j)) + contractedNegEntropy p g x'Star := by
      rw [contractedFreeEnergy_def]; exact csInf_le ⟨freeEnergy p μ, hlb⟩ ⟨x'Star, hx'Star, rfl⟩
    have hopt : (∑ j : Fin J, x'Star j * (-w' j)) + contractedNegEntropy p g x'Star ≤
        contractedFreeEnergy p g (-w') := by
      rw [contractedFreeEnergy_eq_freeEnergy_mulVec hp g (-w')]
      exact contractedFreeEnergy_obj_gibbsOptimizer_le hp g (-w')
    have hval : (dotPairing J x'Star w' : EReal) - contractedNegEntropyExt p g x'Star =
        (-contractedFreeEnergy p g (-w') : EReal) := by
      rw [contractedNegEntropyExt_of_mem p hx'Star, ← EReal.coe_sub]
      congr 1; linarith [hdot x'Star]
    exact hval ▸
      TauCeti.sub_le_fenchelConjugate (dotPairing J) (contractedNegEntropyExt p g) x'Star w'

/-- Contracted free energy expressed as the negated Fenchel conjugate of
`contractedNegEntropyExt`: $\psi(y') = -\varphi^*(-y')$. -/
theorem contractedFreeEnergy_eq_neg_fenchelConjugate {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) :
    (contractedFreeEnergy p g y' : EReal) =
      -TauCeti.fenchelConjugate (dotPairing J) (contractedNegEntropyExt p g) (-y') := by
  simp only [contractedNegEntropyExt_fenchelConjugate hp g (-y'), ← EReal.coe_neg, neg_neg]

end Papers.arxiv_2209_14337
