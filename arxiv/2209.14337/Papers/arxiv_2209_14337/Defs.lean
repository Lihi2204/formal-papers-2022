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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Definitions for Statistical Counting and Gibbs Ensemble Theory

This module defines the fundamental objects of Qian's statistical-counting formulation of
thermodynamics (`arXiv:2209.14337v1`) on a finite state space $\mathcal{S} = \{0, 1, \dots, n\}$
represented by `Fin (n + 1)`:

* `ProbSimplex n`: the probability simplex $\mathscr{M}_n$, instantiated as the canonical Mathlib
  type `Convexity.StdSimplex ℝ (Fin (n + 1))`, together with interior positivity `IsInteriorPrior`.
* `negEntropy`, `simplexNegEntropy`: the homogeneous degree-1 neg-entropy function $\Phi(\nu)$
  with respect to a prior probability distribution $p$, together with its `InformationTheory.klFun`
  decomposition, nonnegativity (Gibbs' inequality), positive homogeneity, and strict convexity.
* `partitionFn`, `freeEnergy`, `gibbsOptimizer`: the partition function, free energy $\Psi(\mu)$,
  and Boltzmann–Gibbs minimizer $\hat{\nu}^*(\mu)$ from the Legendre–Fenchel transform of $\Phi$.
* `observableMatrix`, `observableExpectation`, `feasibleLeaf`, `feasibleMeans`: the $(n + 1) \times
  (J + 1)$ observable matrix $\mathbf{G}_J$ with zeroth column $g_0(i) = 1$, linear expectation
  map $\hat{\nu} \mapsto \hat{\nu}\mathbf{G}_J$, and constant-expectation affine leaves.
* `holographicSimplex`, `holographicNegEntropy`, `holographicFreeEnergy`, `contractedNegEntropy`,
  `contractedFreeEnergy`, `ensemblePartitionFn`, `gibbsEnsemble`, `internalEnergyMap`: the
  holographic and contracted entropies/free energies (defined via their Legendre–Fenchel
  variational formulas in Eqs. `\label{eq8}` and `\label{phi2psi}`), Gibbs ensemble distribution,
  and internal energy gradient map.
* `dotPairing`, `simplexNegEntropyExt`, `contractedNegEntropyExt`: canonical extended-real
  couplings to `TauCeti.fenchelConjugate`.
* `countingSimplex`, `multinomialProb`, `countingGeneratingFn`: the counting simplex $\Delta_N$,
  multinomial sampling distribution $P^{(N)}(\nu)$, and generating function $W^{(N)}(\mu)$.

## Source correspondence

* `main.tex`: Eq. `\label{ent-func}` (lines 87–90), Eq.
  `\label{fe-func}` (lines 96–109), Eq. `\label{nu2X}` (lines 116–127), Eq.
  `\label{projection}` (lines 132–137), Eq. `\label{eq7}` (lines 142–153), Eqs.
  `\label{eq8}`–`\label{eq11}` (lines 157–183), Eqs. (14a)–(14b), Eq. `\label{g-GDE}` (line 269),
  and the unnumbered display after Appendix Eq. (A1) (`\label{e1}`) and Eq. `\label{gf}` (lines
  335–339).

## Formalization notes

None in this definitions module; see `Papers/arxiv-2209.14337/README.md` (`## Formalization Notes`)
for three minor typographical notes in downstream equations of `arXiv:2209.14337v1`.
-/

@[expose] public section

open Finset InformationTheory Real
open scoped BigOperators

namespace Papers.arxiv_2209_14337

/-! ### Probability simplex and interior priors -/

/-- The probability simplex $\mathscr{M}_n$ on the finite state space $\{0, 1, \dots, n\}$,
represented by `Convexity.StdSimplex ℝ (Fin (n + 1))`. -/
abbrev ProbSimplex (n : ℕ) : Type := Convexity.StdSimplex ℝ (Fin (n + 1))

/-- A distribution $p \in \mathscr{M}_n$ is an interior prior if every state has strictly positive
probability $p_i > 0$. -/
def IsInteriorPrior {n : ℕ} (p : ProbSimplex n) : Prop :=
  ∀ i : Fin (n + 1), 0 < p.weights i

lemma isInteriorPrior_def {n : ℕ} (p : ProbSimplex n) :
    IsInteriorPrior p ↔ ∀ i : Fin (n + 1), 0 < p.weights i :=
  Iff.rfl

/-- View a probability distribution $p \in \mathscr{M}_n$ as a coordinate function
`Fin (n + 1) → ℝ`. -/
noncomputable def simplexCoords {n : ℕ} (p : ProbSimplex n) : Fin (n + 1) → ℝ :=
  fun i ↦ p.weights i

@[simp]
lemma simplexCoords_apply {n : ℕ} (p : ProbSimplex n) (i : Fin (n + 1)) :
    simplexCoords p i = p.weights i :=
  rfl

lemma simplexCoords_nonneg {n : ℕ} (p : ProbSimplex n) (i : Fin (n + 1)) :
    0 ≤ simplexCoords p i :=
  p.weights_nonneg i

lemma sum_simplexCoords {n : ℕ} (p : ProbSimplex n) :
    ∑ i : Fin (n + 1), simplexCoords p i = 1 :=
  p.total_of_fintype

/-- Construct a point in `ProbSimplex n` from nonnegative coordinates summing to `1`. -/
noncomputable def mkProbSimplex {n : ℕ} (ν : Fin (n + 1) → ℝ)
    (hnonneg : ∀ i, 0 ≤ ν i) (hsum : ∑ i, ν i = 1) : ProbSimplex n where
  weights := Finsupp.equivFunOnFinite.symm ν
  nonneg := fun i ↦ by simpa using hnonneg i
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa using hsum

@[simp]
lemma mkProbSimplex_weights {n : ℕ} (ν : Fin (n + 1) → ℝ)
    (hnonneg : ∀ i, 0 ≤ ν i) (hsum : ∑ i, ν i = 1) (i : Fin (n + 1)) :
    (mkProbSimplex ν hnonneg hsum).weights i = ν i := by
  simp [mkProbSimplex]

@[simp]
lemma simplexCoords_mkProbSimplex {n : ℕ} (ν : Fin (n + 1) → ℝ)
    (hnonneg : ∀ i, 0 ≤ ν i) (hsum : ∑ i, ν i = 1) :
    simplexCoords (mkProbSimplex ν hnonneg hsum) = ν := by
  ext i
  simp

@[simp]
lemma mkProbSimplex_simplexCoords {n : ℕ} (p : ProbSimplex n) :
    mkProbSimplex (simplexCoords p) (simplexCoords_nonneg p) (sum_simplexCoords p) = p := by
  ext i
  simp

/-! ### Homogeneous degree-1 neg-entropy function $\Phi(\nu)$ -/

/-- The homogeneous degree-1 neg-entropy function
$\Phi(\nu) = \sum_{i=0}^n \nu_i \ln(\nu_i / (N p_i))$ with $N = \sum_{k=0}^n \nu_k$,
corresponding to Eq. `\label{ent-func}` in `arXiv:2209.14337v1`. -/
noncomputable def negEntropy {n : ℕ} (p : ProbSimplex n) (ν : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), ν i * Real.log (ν i / ((∑ k : Fin (n + 1), ν k) * p.weights i))

lemma negEntropy_def {n : ℕ} (p : ProbSimplex n) (ν : Fin (n + 1) → ℝ) :
    negEntropy p ν =
      ∑ i : Fin (n + 1), ν i * Real.log (ν i / ((∑ k : Fin (n + 1), ν k) * p.weights i)) :=
  rfl

/-- Neg-entropy evaluated on a normalized frequency vector $\hat{\nu} \in \mathscr{M}_n$. -/
noncomputable def simplexNegEntropy {n : ℕ} (p ν : ProbSimplex n) : ℝ :=
  negEntropy p (simplexCoords ν)

lemma simplexNegEntropy_def {n : ℕ} (p ν : ProbSimplex n) :
    simplexNegEntropy p ν = negEntropy p (simplexCoords ν) :=
  rfl

lemma simplexNegEntropy_eq_sum_log {n : ℕ} (p ν : ProbSimplex n) :
    simplexNegEntropy p ν =
      ∑ i : Fin (n + 1), ν.weights i * Real.log (ν.weights i / p.weights i) := by
  simp [simplexNegEntropy, negEntropy]

/-- Decomposition of simplex neg-entropy in terms of Mathlib's `InformationTheory.klFun`:
$\Phi(\hat{\nu}) = \sum_{i=0}^n p_i \, \mathrm{klFun}(\hat{\nu}_i / p_i)$ for an interior prior. -/
theorem simplexNegEntropy_eq_sum_klFun {n : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    (ν : ProbSimplex n) :
    simplexNegEntropy p ν =
      ∑ i : Fin (n + 1), p.weights i * klFun (ν.weights i / p.weights i) := by
  rw [simplexNegEntropy_eq_sum_log]
  have h1 : ∀ i : Fin (n + 1),
      p.weights i * klFun (ν.weights i / p.weights i) =
        ν.weights i * Real.log (ν.weights i / p.weights i) + (p.weights i - ν.weights i) := by
    intro i
    have hpi : p.weights i ≠ 0 := (hp i).ne'
    rw [klFun_apply]
    field_simp [hpi]
    ring
  simp_rw [h1, sum_add_distrib, sum_sub_distrib, p.total_of_fintype, ν.total_of_fintype]
  ring

/-- Gibbs' inequality on the probability simplex: $\Phi(\hat{\nu}) \ge 0$. -/
theorem simplexNegEntropy_nonneg {n : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    (ν : ProbSimplex n) : 0 ≤ simplexNegEntropy p ν := by
  rw [simplexNegEntropy_eq_sum_klFun hp]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (p.weights_nonneg i) (klFun_nonneg ?_)
  exact div_nonneg (ν.weights_nonneg i) (hp i).le

/-- Zero-surprise identity at the prior: $\Phi(p; p) = 0$. -/
@[simp]
theorem simplexNegEntropy_self {n : ℕ} (p : ProbSimplex n) :
    simplexNegEntropy p p = 0 := by
  rw [simplexNegEntropy_eq_sum_log]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hpi : p.weights i = 0
  · simp [hpi]
  · simp [div_self hpi]

/-- Strict positivity away from the prior: for an interior prior $p$, $\Phi(\hat{\nu}) = 0$ if and
only if $\hat{\nu} = p$. -/
theorem simplexNegEntropy_eq_zero_iff {n : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    (ν : ProbSimplex n) : simplexNegEntropy p ν = 0 ↔ ν = p := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ simplexNegEntropy_self p⟩
  rw [simplexNegEntropy_eq_sum_klFun hp, Finset.sum_eq_zero_iff_of_nonneg] at h0
  · ext i
    have hi := mul_eq_zero.mp (h0 i (Finset.mem_univ i))
    rcases hi with hpi | hkl
    · exact absurd hpi (hp i).ne'
    · rw [klFun_eq_zero_iff (div_nonneg (ν.weights_nonneg i) (hp i).le)] at hkl
      exact (div_eq_one_iff_eq (hp i).ne').mp hkl
  · intro i _
    exact mul_nonneg (p.weights_nonneg i) (klFun_nonneg (div_nonneg (ν.weights_nonneg i) (hp i).le))

/-- Euler positive homogeneity of degree 1: $\Phi(\lambda \nu) = \lambda \Phi(\nu)$ for
$\lambda > 0$. -/
theorem negEntropy_smul_of_pos {n : ℕ} (p : ProbSimplex n) {lam : ℝ} (hlam : 0 < lam)
    (ν : Fin (n + 1) → ℝ) :
    negEntropy p (lam • ν) = lam * negEntropy p ν := by
  simp only [negEntropy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum : ∑ x : Fin (n + 1), lam * ν x = lam * ∑ k : Fin (n + 1), ν k := by
    rw [Finset.mul_sum]
  have hdiv : (lam * ν i) / ((∑ x : Fin (n + 1), lam * ν x) * p.weights i) =
      ν i / ((∑ k : Fin (n + 1), ν k) * p.weights i) := by
    rw [hsum, mul_assoc]
    exact mul_div_mul_left _ _ hlam.ne'
  rw [hdiv, mul_assoc]

/-- Euler positive homogeneity of degree 1 for all $\lambda \ge 0$:
$\Phi(\lambda \nu) = \lambda \Phi(\nu)$. -/
theorem negEntropy_smul_of_nonneg {n : ℕ} (p : ProbSimplex n) {lam : ℝ} (hlam : 0 ≤ lam)
    (ν : Fin (n + 1) → ℝ) :
    negEntropy p (lam • ν) = lam * negEntropy p ν := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp [negEntropy]
  · exact negEntropy_smul_of_pos p hpos ν

/-- Nonnegativity of $\Phi(\nu)$ for any nonnegative count/mass vector $\nu$ with positive total
mass $\sum_k \nu_k > 0$. -/
theorem negEntropy_nonneg {n : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    {ν : Fin (n + 1) → ℝ} (hnonneg : ∀ i, 0 ≤ ν i) (hpos : 0 < ∑ k : Fin (n + 1), ν k) :
    0 ≤ negEntropy p ν := by
  let N := ∑ k : Fin (n + 1), ν k
  let νhat : ProbSimplex n := mkProbSimplex (fun i ↦ ν i / N)
    (fun i ↦ div_nonneg (hnonneg i) hpos.le)
    (by simp only [← Finset.sum_div, N, div_self hpos.ne'])
  have hscale : ν = N • simplexCoords νhat := by
    ext i
    simp only [νhat, Pi.smul_apply, simplexCoords_mkProbSimplex, smul_eq_mul]
    exact (mul_div_cancel₀ _ hpos.ne').symm
  rw [hscale, negEntropy_smul_of_pos p hpos]
  exact mul_nonneg hpos.le (simplexNegEntropy_nonneg hp νhat)

/-- Strict convexity of `simplexNegEntropy p` on the probability simplex for an interior prior. -/
theorem strictConvexOn_negEntropy_simplex {n : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p) :
    StrictConvexOn ℝ {ν : Fin (n + 1) → ℝ | (∀ i, 0 ≤ ν i) ∧ ∑ i, ν i = 1}
      (negEntropy p) := by
  have hconv : Convex ℝ {ν : Fin (n + 1) → ℝ | (∀ i, 0 ≤ ν i) ∧ ∑ i, ν i = 1} := by
    intro u hu v hv a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hu.2, hv.2, mul_one]
    exact hab
  refine ⟨hconv, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  have hrepr : ∀ w ∈ {ν : Fin (n + 1) → ℝ | (∀ i, 0 ≤ ν i) ∧ ∑ i, ν i = 1},
      negEntropy p w = ∑ i : Fin (n + 1), p.weights i * klFun (w i / p.weights i) := by
    intro w hw
    simpa [simplexNegEntropy, simplexCoords] using
      simplexNegEntropy_eq_sum_klFun hp (mkProbSimplex w hw.1 hw.2)
  rw [hrepr u hu, hrepr v hv, hrepr (a • u + b • v) (hconv hu hv ha.le hb.le hab)]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum ?_ ?_
  · intro i _
    have hpi : 0 < p.weights i := hp i
    have hsplit : (a • u + b • v) i / p.weights i =
        a * (u i / p.weights i) + b * (v i / p.weights i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsplit]
    have hle := convexOn_klFun.2 (div_nonneg (hu.1 i) hpi.le) (div_nonneg (hv.1 i) hpi.le)
      ha.le hb.le hab
    calc
      p.weights i * klFun (a * (u i / p.weights i) + b * (v i / p.weights i))
        ≤ p.weights i * (a * klFun (u i / p.weights i) + b * klFun (v i / p.weights i)) :=
          mul_le_mul_of_nonneg_left hle hpi.le
      _ = a * (p.weights i * klFun (u i / p.weights i)) +
            b * (p.weights i * klFun (v i / p.weights i)) := by ring
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp huv
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hpi : 0 < p.weights i₀ := hp i₀
    have hdiv_ne : u i₀ / p.weights i₀ ≠ v i₀ / p.weights i₀ := fun h ↦
      hi₀ ((div_eq_div_iff hpi.ne' hpi.ne').mp h |> fun h' ↦ mul_right_cancel₀ hpi.ne' h')
    have hsplit : (a • u + b • v) i₀ / p.weights i₀ =
        a * (u i₀ / p.weights i₀) + b * (v i₀ / p.weights i₀) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsplit]
    have hlt := strictConvexOn_klFun.2 (div_nonneg (hu.1 i₀) hpi.le) (div_nonneg (hv.1 i₀) hpi.le)
      hdiv_ne ha hb hab
    calc
      p.weights i₀ * klFun (a * (u i₀ / p.weights i₀) + b * (v i₀ / p.weights i₀))
        < p.weights i₀ * (a * klFun (u i₀ / p.weights i₀) + b * klFun (v i₀ / p.weights i₀)) :=
          mul_lt_mul_of_pos_left hlt hpi
      _ = a * (p.weights i₀ * klFun (u i₀ / p.weights i₀)) +
            b * (p.weights i₀ * klFun (v i₀ / p.weights i₀)) := by ring

/-! ### Partition function, free energy $\Psi(\mu)$, and Gibbs optimizer $\hat{\nu}^*(\mu)$ -/

/-- Partition function $Z(\mu) = \sum_{i=0}^n p_i e^{-\mu_i}$. -/
noncomputable def partitionFn {n : ℕ} (p : ProbSimplex n) (μ : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), p.weights i * Real.exp (-μ i)

lemma partitionFn_def {n : ℕ} (p : ProbSimplex n) (μ : Fin (n + 1) → ℝ) :
    partitionFn p μ = ∑ i : Fin (n + 1), p.weights i * Real.exp (-μ i) :=
  rfl

/-- Positivity of the partition function for an interior prior. -/
theorem partitionFn_pos {n : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    (μ : Fin (n + 1) → ℝ) : 0 < partitionFn p μ :=
  Finset.sum_pos (fun i _ ↦ mul_pos (hp i) (Real.exp_pos _)) Finset.univ_nonempty

/-- Free energy $\Psi(\mu) = -\ln \sum_{i=0}^n p_i e^{-\mu_i}$ from Eq. `\label{fe-func}`(a). -/
noncomputable def freeEnergy {n : ℕ} (p : ProbSimplex n) (μ : Fin (n + 1) → ℝ) : ℝ :=
  -Real.log (partitionFn p μ)

lemma freeEnergy_def {n : ℕ} (p : ProbSimplex n) (μ : Fin (n + 1) → ℝ) :
    freeEnergy p μ = -Real.log (partitionFn p μ) :=
  rfl

/-- Optimal Boltzmann–Gibbs distribution $\hat{\nu}^*(\mu) \in \mathscr{M}_n$ achieving the
infimum in Eq. `\label{fe-func}`(b):
$(\hat{\nu}^*(\mu))_i = p_i e^{-\mu_i} / \sum_{\ell=0}^n p_\ell e^{-\mu_\ell}$. -/
noncomputable def gibbsOptimizer {n : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    (μ : Fin (n + 1) → ℝ) : ProbSimplex n :=
  mkProbSimplex
    (fun i ↦ p.weights i * Real.exp (-μ i) / partitionFn p μ)
    (fun i ↦ div_nonneg (mul_nonneg (p.weights_nonneg i) (Real.exp_nonneg _))
      (partitionFn_pos hp μ).le)
    (by
      rw [← Finset.sum_div, ← partitionFn_def, div_self (partitionFn_pos hp μ).ne'])

@[simp]
lemma gibbsOptimizer_weights {n : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (gibbsOptimizer hp μ).weights i = p.weights i * Real.exp (-μ i) / partitionFn p μ :=
  mkProbSimplex_weights _ _ _ i

lemma gibbsOptimizer_weights_pos {n : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    0 < (gibbsOptimizer hp μ).weights i := by
  rw [gibbsOptimizer_weights]
  exact div_pos (mul_pos (hp i) (Real.exp_pos _)) (partitionFn_pos hp μ)

/-- Additive gauge covariance of the free energy under $\mu_i \mapsto \mu_i + c$. -/
theorem freeEnergy_add_const {n : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    (μ : Fin (n + 1) → ℝ) (c : ℝ) :
    freeEnergy p (fun i ↦ μ i + c) = freeEnergy p μ + c := by
  have hpart : partitionFn p (fun i ↦ μ i + c) = Real.exp (-c) * partitionFn p μ := by
    simp only [partitionFn, neg_add, Real.exp_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [freeEnergy, hpart, Real.log_mul (Real.exp_ne_zero _) (partitionFn_pos hp μ).ne',
    Real.log_exp, freeEnergy]
  ring

/-- Additive gauge invariance of the Boltzmann–Gibbs optimizer under $\mu_i \mapsto \mu_i + c$. -/
theorem gibbsOptimizer_add_const {n : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    (μ : Fin (n + 1) → ℝ) (c : ℝ) :
    gibbsOptimizer hp (fun i ↦ μ i + c) = gibbsOptimizer hp μ := by
  have hpart : partitionFn p (fun i ↦ μ i + c) = Real.exp (-c) * partitionFn p μ := by
    simp only [partitionFn, neg_add, Real.exp_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  ext i
  rw [gibbsOptimizer_weights, gibbsOptimizer_weights, hpart]
  simp only [neg_add, Real.exp_add]
  have hnum : p.weights i * (Real.exp (-μ i) * Real.exp (-c)) =
      Real.exp (-c) * (p.weights i * Real.exp (-μ i)) := by ring
  rw [hnum, mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-! ### Observables, matrix $\mathbf{G}_J$, holographic & contracted potentials, and ensembles -/

/-- The $(n + 1) \times (J + 1)$ observable matrix $\mathbf{G}_J$ with $(\mathbf{G}_J)_{i,0} = 1$
and $(\mathbf{G}_J)_{i, j+1} = g_j(i)$, matching Eq. `\label{nu2X}`. -/
def observableMatrix {n J : ℕ} (g : Fin J → Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (J + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases 1 (fun k ↦ g k i) j

@[simp]
lemma observableMatrix_zero {n J : ℕ} (g : Fin J → Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    observableMatrix g i 0 = 1 :=
  rfl

@[simp]
lemma observableMatrix_succ {n J : ℕ} (g : Fin J → Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (k : Fin J) :
    observableMatrix g i k.succ = g k i :=
  rfl

/-- Mean values $x_j = \sum_{i=0}^n \hat{\nu}_i g_j(i)$ of observables $g_0, \dots, g_{J-1}$ under
$\hat{\nu} \in \mathscr{M}_n$. -/
noncomputable def observableExpectation {n J : ℕ} (g : Fin J → Fin (n + 1) → ℝ)
    (ν : ProbSimplex n) : Fin J → ℝ :=
  fun j ↦ ∑ i : Fin (n + 1), ν.weights i * g j i

@[simp]
lemma observableExpectation_apply {n J : ℕ} (g : Fin J → Fin (n + 1) → ℝ)
    (ν : ProbSimplex n) (j : Fin J) :
    observableExpectation g ν j = ∑ i : Fin (n + 1), ν.weights i * g j i :=
  rfl

/-- The affine leaf $\{\hat{\nu} \in \mathscr{M}_n \mid \mathbb{E}_{\hat{\nu}}[g] = x'\}$ in the
probability simplex corresponding to Eq. `\label{projection}`. -/
def feasibleLeaf {n J : ℕ} (g : Fin J → Fin (n + 1) → ℝ) (x' : Fin J → ℝ) :
    Set (ProbSimplex n) :=
  {ν : ProbSimplex n | observableExpectation g ν = x'}

@[simp]
lemma mem_feasibleLeaf_iff {n J : ℕ} (g : Fin J → Fin (n + 1) → ℝ) (x' : Fin J → ℝ)
    (ν : ProbSimplex n) :
    ν ∈ feasibleLeaf g x' ↔ observableExpectation g ν = x' :=
  Iff.rfl

/-- The set of realizable observable mean vectors $x' \in \mathbb{R}^J$ for which
`feasibleLeaf g x'` is nonempty. -/
def feasibleMeans {n J : ℕ} (g : Fin J → Fin (n + 1) → ℝ) : Set (Fin J → ℝ) :=
  {x' : Fin J → ℝ | (feasibleLeaf g x').Nonempty}

@[simp]
lemma mem_feasibleMeans_iff {n J : ℕ} (g : Fin J → Fin (n + 1) → ℝ) (x' : Fin J → ℝ) :
    x' ∈ feasibleMeans g ↔ (feasibleLeaf g x').Nonempty :=
  Iff.rfl

/-- Realizable holographic coordinate domain
$\{\mathbf{x} = (1, x_1, \dots, x_n) \in \mathbb{R}^{n+1} \mid (\mathbf{x}\mathbf{G}_n^{-1})_i
\ge 0\}$ corresponding to $\mathscr{M}_n$ under invertible $\mathbf{G}_n$. -/
def holographicSimplex {n : ℕ} (g : Fin n → Fin (n + 1) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x : Fin (n + 1) → ℝ |
    x 0 = 1 ∧ ∀ i : Fin (n + 1), 0 ≤ Matrix.vecMul x (observableMatrix g)⁻¹ i}

@[simp]
lemma mem_holographicSimplex_iff {n : ℕ} (g : Fin n → Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) :
    x ∈ holographicSimplex g ↔
      x 0 = 1 ∧ ∀ i : Fin (n + 1), 0 ≤ Matrix.vecMul x (observableMatrix g)⁻¹ i :=
  Iff.rfl

/-- Holographic neg-entropy $\Phi_{\mathbf{x}}(\mathbf{x}) = \Phi(\mathbf{x} \mathbf{G}_n^{-1})$
from Eq. `\label{eq7}` for a square observable matrix $\mathbf{G}_n$. -/
noncomputable def holographicNegEntropy {n : ℕ} (p : ProbSimplex n)
    (g : Fin n → Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  negEntropy p (Matrix.vecMul x (observableMatrix g)⁻¹)

lemma holographicNegEntropy_def {n : ℕ} (p : ProbSimplex n)
    (g : Fin n → Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) :
    holographicNegEntropy p g x = negEntropy p (Matrix.vecMul x (observableMatrix g)⁻¹) :=
  rfl

/-- Holographic free energy $\Psi_{\mathbf{y}}(\mathbf{y})$ from Eq. `\label{eq8}`:
$\Psi_{\mathbf{y}}(\mathbf{y}) = \inf_{\mathbf{x}}
\{\sum_{j=1}^n x_j y_j + \Phi_{\mathbf{x}}(\mathbf{x})\}$ over realizable holographic coordinates
$\mathbf{x} = (1, x_1, \dots, x_n)$. -/
noncomputable def holographicFreeEnergy {n : ℕ} (p : ProbSimplex n)
    (g : Fin n → Fin (n + 1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  sInf ((fun x : Fin (n + 1) → ℝ ↦
    (∑ j : Fin n, x j.succ * y j) + holographicNegEntropy p g x) '' holographicSimplex g)

lemma holographicFreeEnergy_def {n : ℕ} (p : ProbSimplex n)
    (g : Fin n → Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    holographicFreeEnergy p g y =
      sInf ((fun x : Fin (n + 1) → ℝ ↦
        (∑ j : Fin n, x j.succ * y j) + holographicNegEntropy p g x) '' holographicSimplex g) :=
  rfl

/-- Reduced / contracted neg-entropy $\varphi(x') = \inf\{\Phi(\hat{\nu}) \mid \hat{\nu} \in
\mathscr{M}_n, \mathbb{E}_{\hat{\nu}}[g] = x'\}$ from Eqs. `\label{projection}` and
`\label{eq7}`. -/
noncomputable def contractedNegEntropy {n J : ℕ} (p : ProbSimplex n)
    (g : Fin J → Fin (n + 1) → ℝ) (x' : Fin J → ℝ) : ℝ :=
  sInf ((fun ν : ProbSimplex n ↦ simplexNegEntropy p ν) '' feasibleLeaf g x')

lemma contractedNegEntropy_def {n J : ℕ} (p : ProbSimplex n)
    (g : Fin J → Fin (n + 1) → ℝ) (x' : Fin J → ℝ) :
    contractedNegEntropy p g x' =
      sInf ((fun ν : ProbSimplex n ↦ simplexNegEntropy p ν) '' feasibleLeaf g x') :=
  rfl

/-- Reduced / contracted free energy $\psi(y')$ defined via the Legendre–Fenchel transform
of $\varphi(x')$ from Eq. `\label{phi2psi}`:
$\psi(y') = \inf_{x' \in \mathrm{feasibleMeans}(g)} \{\sum_{j=1}^J x'_j y'_j + \varphi(x')\}$. -/
noncomputable def contractedFreeEnergy {n J : ℕ} (p : ProbSimplex n)
    (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) : ℝ :=
  sInf ((fun x' : Fin J → ℝ ↦
    (∑ j : Fin J, x' j * y' j) + contractedNegEntropy p g x') '' feasibleMeans g)

lemma contractedFreeEnergy_def {n J : ℕ} (p : ProbSimplex n)
    (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) :
    contractedFreeEnergy p g y' =
      sInf ((fun x' : Fin J → ℝ ↦
        (∑ j : Fin J, x' j * y' j) + contractedNegEntropy p g x') '' feasibleMeans g) :=
  rfl

/-- Ensemble partition function $Z(y') = \sum_{i=0}^n p_i \exp(-\sum_{j=0}^{J-1} g_j(i) y'_j)$
from Eq. (14b). -/
noncomputable def ensemblePartitionFn {n J : ℕ} (p : ProbSimplex n)
    (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), p.weights i * Real.exp (-∑ j : Fin J, g j i * y' j)

lemma ensemblePartitionFn_def {n J : ℕ} (p : ProbSimplex n)
    (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) :
    ensemblePartitionFn p g y' =
      ∑ i : Fin (n + 1), p.weights i * Real.exp (-∑ j : Fin J, g j i * y' j) :=
  rfl

/-- Positivity of the ensemble partition function for an interior prior. -/
theorem ensemblePartitionFn_pos {n J : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) :
    0 < ensemblePartitionFn p g y' :=
  Finset.sum_pos (fun i _ ↦ mul_pos (hp i) (Real.exp_pos _)) Finset.univ_nonempty

/-- Gibbs ensemble distribution $\nu^*(y') \in \mathscr{M}_n$ from Eq. (14a):
$\nu^*_i = \frac{1}{Z(y')} p_i \exp(-\sum_{j=0}^{J-1} g_j(i) y'_j)$. -/
noncomputable def gibbsEnsemble {n J : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) : ProbSimplex n :=
  mkProbSimplex
    (fun i ↦ p.weights i * Real.exp (-∑ j : Fin J, g j i * y' j) / ensemblePartitionFn p g y')
    (fun i ↦ div_nonneg (mul_nonneg (p.weights_nonneg i) (Real.exp_nonneg _))
      (ensemblePartitionFn_pos hp g y').le)
    (by
      rw [← Finset.sum_div, ← ensemblePartitionFn_def,
        div_self (ensemblePartitionFn_pos hp g y').ne'])

@[simp]
lemma gibbsEnsemble_weights {n J : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) (i : Fin (n + 1)) :
    (gibbsEnsemble hp g y').weights i =
      p.weights i * Real.exp (-∑ j : Fin J, g j i * y' j) / ensemblePartitionFn p g y' :=
  mkProbSimplex_weights _ _ _ i

lemma gibbsEnsemble_weights_pos {n J : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) (i : Fin (n + 1)) :
    0 < (gibbsEnsemble hp g y').weights i := by
  rw [gibbsEnsemble_weights]
  exact div_pos (mul_pos (hp i) (Real.exp_pos _)) (ensemblePartitionFn_pos hp g y')

/-- Internal energy map $\mu_i(\nu) = -\ln(\nu_i / (N p_i))$ with $N = \sum_{k=0}^n \nu_k$,
corresponding to $-\partial\Phi(\nu)/\partial\nu_i$ in Eqs. `\label{fe-func}`(b) and
`\label{g-GDE}`. -/
noncomputable def internalEnergyMap {n : ℕ} (p : ProbSimplex n) (ν : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : ℝ :=
  -Real.log (ν i / ((∑ k : Fin (n + 1), ν k) * p.weights i))

lemma internalEnergyMap_def {n : ℕ} (p : ProbSimplex n) (ν : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    internalEnergyMap p ν i = -Real.log (ν i / ((∑ k : Fin (n + 1), ν k) * p.weights i)) :=
  rfl

/-! ### Canonical `TauCeti.fenchelConjugate` bilinear pairings and extended-real potentials -/

/-- Standard Euclidean dot-product bilinear pairing on `Fin m → ℝ`. -/
def dotPairing (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v : Fin m → ℝ ↦ ∑ j : Fin m, u j * v j)
    (fun u₁ u₂ v ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun u v₁ v₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring)

@[simp]
lemma dotPairing_apply (m : ℕ) (u v : Fin m → ℝ) :
    dotPairing m u v = ∑ j : Fin m, u j * v j :=
  rfl

lemma dotPairing_flip_apply (m : ℕ) (u v : Fin m → ℝ) :
    (dotPairing m).flip u v = ∑ j : Fin m, u j * v j := by
  simp only [LinearMap.flip_apply, dotPairing_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Extended-real simplex neg-entropy $\Phi_{\mathscr{M}_n}(\nu) \in \mathbb{R} \cup \{+\infty\}$
taking value $\Phi(\nu)$ on the probability simplex $\mathscr{M}_n$ and $+\infty$ outside. -/
noncomputable def simplexNegEntropyExt {n : ℕ} (p : ProbSimplex n) (ν : Fin (n + 1) → ℝ) : EReal :=
  if (∀ i : Fin (n + 1), 0 ≤ ν i) ∧ ∑ i : Fin (n + 1), ν i = 1 then
    (negEntropy p ν : EReal)
  else
    ⊤

lemma simplexNegEntropyExt_def {n : ℕ} (p : ProbSimplex n) (ν : Fin (n + 1) → ℝ) :
    simplexNegEntropyExt p ν =
      if (∀ i : Fin (n + 1), 0 ≤ ν i) ∧ ∑ i : Fin (n + 1), ν i = 1 then
        (negEntropy p ν : EReal)
      else
        ⊤ :=
  rfl

lemma simplexNegEntropyExt_of_simplex {n : ℕ} (p : ProbSimplex n) (ν : ProbSimplex n) :
    simplexNegEntropyExt p (simplexCoords ν) = (simplexNegEntropy p ν : EReal) := by
  unfold simplexNegEntropyExt
  split_ifs with h
  · rfl
  · exact absurd ⟨simplexCoords_nonneg ν, sum_simplexCoords ν⟩ h

lemma simplexNegEntropyExt_of_not_simplex {n : ℕ} (p : ProbSimplex n) {ν : Fin (n + 1) → ℝ}
    (hν : ¬ ((∀ i : Fin (n + 1), 0 ≤ ν i) ∧ ∑ i : Fin (n + 1), ν i = 1)) :
    simplexNegEntropyExt p ν = ⊤ := by
  unfold simplexNegEntropyExt
  simp [hν]

lemma simplexNegEntropyExt_ne_bot {n : ℕ} (p : ProbSimplex n) (ν : Fin (n + 1) → ℝ) :
    simplexNegEntropyExt p ν ≠ ⊥ := by
  unfold simplexNegEntropyExt
  split_ifs <;> simp

/-- Extended-real contracted neg-entropy $\varphi(x') \in \mathbb{R} \cup \{+\infty\}$ taking
value `contractedNegEntropy p g x'` on `feasibleMeans g` and $+\infty$ outside. -/
noncomputable def contractedNegEntropyExt {n J : ℕ} (p : ProbSimplex n)
    (g : Fin J → Fin (n + 1) → ℝ) (x' : Fin J → ℝ) : EReal :=
  @ite EReal (x' ∈ feasibleMeans g) (Classical.propDecidable _)
    (contractedNegEntropy p g x' : EReal) ⊤

lemma contractedNegEntropyExt_of_mem {n J : ℕ} (p : ProbSimplex n)
    {g : Fin J → Fin (n + 1) → ℝ} {x' : Fin J → ℝ} (hx' : x' ∈ feasibleMeans g) :
    contractedNegEntropyExt p g x' = (contractedNegEntropy p g x' : EReal) := by
  unfold contractedNegEntropyExt
  split_ifs; rfl

lemma contractedNegEntropyExt_of_not_mem {n J : ℕ} (p : ProbSimplex n)
    {g : Fin J → Fin (n + 1) → ℝ} {x' : Fin J → ℝ} (hx' : x' ∉ feasibleMeans g) :
    contractedNegEntropyExt p g x' = ⊤ := by
  unfold contractedNegEntropyExt
  split_ifs; rfl

lemma contractedNegEntropyExt_ne_bot {n J : ℕ} (p : ProbSimplex n)
    (g : Fin J → Fin (n + 1) → ℝ) (x' : Fin J → ℝ) :
    contractedNegEntropyExt p g x' ≠ ⊥ := by
  unfold contractedNegEntropyExt
  split_ifs <;> simp

/-! ### Statistical counting simplex $\Delta_N$, multinomial $P^{(N)}$, and generating function -/

/-- The discrete counting simplex $\Delta_N = \{\nu \in \mathbb{N}^{n+1} \mid \sum_{i=0}^n \nu_i
= N\}$ from the Appendix (line 305). -/
noncomputable def countingSimplex (n N : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (n + 1) ↦ Finset.range (N + 1)).filter
    fun ν ↦ ∑ i : Fin (n + 1), ν i = N

lemma mem_countingSimplex_iff {n N : ℕ} {ν : Fin (n + 1) → ℕ} :
    ν ∈ countingSimplex n N ↔ ∑ i : Fin (n + 1), ν i = N := by
  simp only [countingSimplex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : ν i ≤ ∑ j : Fin (n + 1), ν j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact Nat.lt_succ_of_le (hsum ▸ hle)

/-- Multinomial sampling probability $P^{(N)}(\nu) = \frac{N!}{\nu_0! \cdots \nu_n!}
p_0^{\nu_0} \cdots p_n^{\nu_n}$ supported on $\Delta_N$, from the unnumbered display after
Appendix Eq. (A1). -/
noncomputable def multinomialProb {n : ℕ} (p : ProbSimplex n) (N : ℕ)
    (ν : Fin (n + 1) → ℕ) : ℝ :=
  if ∑ i : Fin (n + 1), ν i = N then
    (Nat.multinomial Finset.univ ν : ℝ) * ∏ i : Fin (n + 1), p.weights i ^ ν i
  else
    0

lemma multinomialProb_of_sum_eq {n : ℕ} (p : ProbSimplex n) {N : ℕ}
    {ν : Fin (n + 1) → ℕ} (hsum : ∑ i : Fin (n + 1), ν i = N) :
    multinomialProb p N ν =
      (Nat.multinomial Finset.univ ν : ℝ) * ∏ i : Fin (n + 1), p.weights i ^ ν i := by
  simp [multinomialProb, hsum]

lemma multinomialProb_of_sum_ne {n : ℕ} (p : ProbSimplex n) {N : ℕ}
    {ν : Fin (n + 1) → ℕ} (hsum : ∑ i : Fin (n + 1), ν i ≠ N) :
    multinomialProb p N ν = 0 := by
  simp [multinomialProb, hsum]

lemma multinomialProb_nonneg {n : ℕ} (p : ProbSimplex n) (N : ℕ) (ν : Fin (n + 1) → ℕ) :
    0 ≤ multinomialProb p N ν := by
  unfold multinomialProb
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (p.weights_nonneg i) _)
  · exact le_rfl

/-- Probability generating function $W^{(N)}(\mu) = \sum_{\nu \in \Delta_N} P^{(N)}(\nu)
e^{-\mu \cdot \nu}$ from Appendix Eq. `\label{gf}`. -/
noncomputable def countingGeneratingFn {n : ℕ} (p : ProbSimplex n) (N : ℕ)
    (μ : Fin (n + 1) → ℝ) : ℝ :=
  ∑ ν ∈ countingSimplex n N,
    multinomialProb p N ν * Real.exp (-∑ i : Fin (n + 1), μ i * (ν i : ℝ))

lemma countingGeneratingFn_def {n : ℕ} (p : ProbSimplex n) (N : ℕ) (μ : Fin (n + 1) → ℝ) :
    countingGeneratingFn p N μ =
      ∑ ν ∈ countingSimplex n N,
        multinomialProb p N ν * Real.exp (-∑ i : Fin (n + 1), μ i * (ν i : ℝ)) :=
  rfl

end Papers.arxiv_2209_14337
