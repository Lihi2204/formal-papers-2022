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

public import Papers.arxiv_2209_14337.Defs
public import Papers.arxiv_2209_14337.LegendreTransform
public import TauCeti.Analysis.Convex.FenchelMoreau

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Gibbs Ensemble Theory and Fundamental Thermodynamic Relation

This module establishes the core theorems of Qian's statistical-counting formulation of Gibbs'
ensemble theory (`arXiv:2209.14337v1`):

* `observableExpectation_gibbsEnsemble`, `hasPartialDeriv_contractedFreeEnergy`,
  `hasFDerivAt_contractedFreeEnergy`, and `concaveOn_contractedFreeEnergy`:
  $D\psi(y') = \mathbb{E}_{\nu^*(y')}[g]$ and concavity of $\psi(y')$.
* `gibbsEnsemble_pythagorean`, `gibbsEnsemble_isMinOn_feasibleLeaf`, and
  `contractedNegEntropy_gibbsEnsemble`: Bregman / KL Pythagorean identity and unique minimum
  neg-entropy optimality of $\nu^*(y')$ on its constant-expectation leaf.
* `fundamental_thermodynamic_relation`, `inverse_legendre_contractedFreeEnergy`, and
  `inverse_legendre_contractedFreeEnergy_of_mem`:
  $-\varphi(x') = y' \cdot \nabla\psi(y') - \psi(y')$ and unrestricted Fenchel–Moreau inverse
  Legendre–Fenchel representation of $\varphi$ on `feasibleMeans g`.
* `generalized_clausius_inequality`, `generalized_clausius_eq_iff`, and
  `generalized_clausius_eq_grad_neg`: $\varphi(x') + x' \cdot y' - \psi(y') \ge 0$, equilibrium
  characterization, and equation of state $\partial\varphi(x')/\partial x'_j = -y'_j$.
* `euler_homogeneity_negEntropy`, `euler_homogeneity_negEntropy_deriv`,
  `hasPartialDeriv_internalEnergyMap`, `sum_mul_secondPartialDeriv_negEntropy_eq_zero`,
  `generalized_gibbs_duhem`, and `generalized_gibbs_duhem_fderiv`: Euler homogeneity, the
  second-partial-derivative identity $\sum_{i=0}^n \nu_i \frac{\partial^2 \Phi}{\partial \nu_i
  \partial \nu_j}(\nu) = 0$, and the generalized Gibbs–Duhem identity
  $\sum_{i=0}^n \nu_i \,\mathrm{d}\mu_i = 0$.

## Source correspondence

* `main.tex`: Eqs. (11b), (12), (13),
  (14a)–(14b), (15), and (16) (lines 180–271).

## Formalization notes

* Eq. (13) omits the minus sign inside $\exp(-\sum_j g_j(i) y_j)$ present in Eqs.
  (11b) and (14a)–(14b); `hasPartialDeriv_contractedFreeEnergy`,
  `hasFDerivAt_contractedFreeEnergy`, and `observableExpectation_gibbsEnsemble` formalize the
  signed exponent.
-/

public section

open Finset InformationTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2209_14337

/-! ### Partition function identity, gradient, and concavity of $\psi(y')$ -/

/-- Explicit ratio formula for the $k$-th observable expectation under $\nu^*(y')$. -/
theorem observableExpectation_gibbsEnsemble {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) (k : Fin J) :
    observableExpectation g (gibbsEnsemble hp g y') k =
      (∑ i : Fin (n + 1), g k i * p.weights i * Real.exp (-∑ j : Fin J, g j i * y' j)) /
        ensemblePartitionFn p g y' := by
  simp only [observableExpectation_apply, gibbsEnsemble_weights, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma gibbsEnsemble_log_ratio {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) (i : Fin (n + 1)) :
    Real.log ((gibbsEnsemble hp g y').weights i / p.weights i) =
      (-∑ j : Fin J, g j i * y' j) - Real.log (ensemblePartitionFn p g y') := by
  rw [gibbsEnsemble_weights, mul_div_assoc, mul_div_cancel_left₀ _ (hp i).ne',
    Real.log_div (Real.exp_ne_zero _) (ensemblePartitionFn_pos hp g y').ne', Real.log_exp]

private lemma simplexNegEntropy_bregman_log {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ)
    (ν : ProbSimplex n) :
    simplexNegEntropy p ν =
      -(∑ j : Fin J, observableExpectation g ν j * y' j) -
        Real.log (ensemblePartitionFn p g y') +
        ∑ i : Fin (n + 1),
          (gibbsEnsemble hp g y').weights i *
            klFun (ν.weights i / (gibbsEnsemble hp g y').weights i) := by
  let νs := gibbsEnsemble hp g y'
  have hpt : ∀ i : Fin (n + 1),
      ν.weights i * Real.log (ν.weights i / p.weights i) =
        ν.weights i * Real.log (νs.weights i / p.weights i) +
          νs.weights i * klFun (ν.weights i / νs.weights i) +
          (ν.weights i - νs.weights i) := by
    intro i
    have hpi : p.weights i ≠ 0 := (hp i).ne'
    have hsi : νs.weights i ≠ 0 := (gibbsEnsemble_weights_pos hp g y' i).ne'
    by_cases hνi : ν.weights i = 0
    · simp [hνi, klFun_zero]
    · rw [klFun_apply]
      have hdiv : ν.weights i / p.weights i =
          (ν.weights i / νs.weights i) * (νs.weights i / p.weights i) := by field_simp [hpi, hsi]
      rw [hdiv, Real.log_mul (div_ne_zero hνi hsi) (div_ne_zero hsi hpi)]
      field_simp [hsi]; ring
  rw [simplexNegEntropy_eq_sum_log]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ν.total_of_fintype,
    νs.total_of_fintype, sub_self, add_zero]
  dsimp only [νs]
  simp_rw [gibbsEnsemble_log_ratio hp g y', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ν.total_of_fintype, one_mul]
  have hswap : ∑ i : Fin (n + 1), ν.weights i * (-∑ j : Fin J, g j i * y' j) =
      -(∑ j : Fin J, observableExpectation g ν j * y' j) := by
    simp only [mul_neg, Finset.sum_neg_distrib, observableExpectation_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap]

private lemma gibbsEnsemble_kl_sum_nonneg {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ)
    (ν : ProbSimplex n) :
    0 ≤ ∑ i : Fin (n + 1),
      (gibbsEnsemble hp g y').weights i *
        klFun (ν.weights i / (gibbsEnsemble hp g y').weights i) :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (gibbsEnsemble_weights_pos hp g y' i).le
      (klFun_nonneg (div_nonneg (ν.weights_nonneg i) (gibbsEnsemble_weights_pos hp g y' i).le))

private lemma gibbsEnsemble_kl_sum_zero_iff {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ)
    (ν : ProbSimplex n) :
    (∑ i : Fin (n + 1),
      (gibbsEnsemble hp g y').weights i *
        klFun (ν.weights i / (gibbsEnsemble hp g y').weights i) = 0) ↔
      ν = gibbsEnsemble hp g y' := by
  have hnn : ∀ i : Fin (n + 1), 0 ≤
      (gibbsEnsemble hp g y').weights i *
        klFun (ν.weights i / (gibbsEnsemble hp g y').weights i) := fun i ↦
    mul_nonneg (gibbsEnsemble_weights_pos hp g y' i).le
      (klFun_nonneg (div_nonneg (ν.weights_nonneg i) (gibbsEnsemble_weights_pos hp g y' i).le))
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i]
  refine ⟨fun h0 ↦ ?_, fun heq i _ ↦ ?_⟩
  · ext i
    rcases mul_eq_zero.mp (h0 i (Finset.mem_univ i)) with hsi | hkl
    · exact absurd hsi (gibbsEnsemble_weights_pos hp g y' i).ne'
    · rw [klFun_eq_zero_iff
        (div_nonneg (ν.weights_nonneg i) (gibbsEnsemble_weights_pos hp g y' i).le)] at hkl
      exact (div_eq_one_iff_eq (gibbsEnsemble_weights_pos hp g y' i).ne').mp hkl
  · rw [heq, div_self (gibbsEnsemble_weights_pos hp g y' i).ne', klFun_one, mul_zero]

private lemma simplexNegEntropy_bregman_decomp {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ)
    (ν : ProbSimplex n) :
    simplexNegEntropy p ν =
      -(∑ j : Fin J, observableExpectation g ν j * y' j) + contractedFreeEnergy p g y' +
        ∑ i : Fin (n + 1),
          (gibbsEnsemble hp g y').weights i *
            klFun (ν.weights i / (gibbsEnsemble hp g y').weights i) := by
  rw [simplexNegEntropy_bregman_log hp g y' ν,
    contractedFreeEnergy_eq_neg_log_ensemblePartitionFn hp g y']
  ring

/-- Total Fréchet derivative of the contracted free energy $\psi(y')$:
$D\psi(y') = \sum_{k=0}^{J-1} \mathbb{E}_{\nu^*(y')}[g_k] \, \mathrm{pr}_k$. -/
theorem hasFDerivAt_contractedFreeEnergy {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) :
    HasFDerivAt (contractedFreeEnergy p g)
      (∑ k : Fin J,
        observableExpectation g (gibbsEnsemble hp g y') k •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J ↦ ℝ) k)
      y' := by
  let proj : Fin J → (Fin J → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J ↦ ℝ) k
  have hZ : HasFDerivAt (ensemblePartitionFn p g)
      (∑ i : Fin (n + 1),
        (p.weights i * Real.exp (-∑ j : Fin J, g j i * y' j)) •
          (-∑ j : Fin J, g j i • proj j))
      y' := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        HasFDerivAt (fun w : Fin J → ℝ ↦ p.weights i * Real.exp (-∑ j : Fin J, g j i * w j))
          ((p.weights i * Real.exp (-∑ j : Fin J, g j i * y' j)) •
            (-∑ j : Fin J, g j i • proj j)) y' := by
      intro i _
      have hlin : HasFDerivAt (fun w : Fin J → ℝ ↦ -∑ j : Fin J, g j i * w j)
          (-∑ j : Fin J, g j i • proj j) y' := by
        have hsum : HasFDerivAt (fun w : Fin J → ℝ ↦ ∑ j : Fin J, g j i * w j)
            (∑ j : Fin J, g j i • proj j) y' := by
          convert HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
            (hasFDerivAt_apply (𝕜 := ℝ) j y').const_mul (g j i) using 1
          ext w; simp
        convert hsum.neg using 1
      convert (hlin.exp).const_mul (p.weights i) using 1
      rw [smul_smul]
    convert HasFDerivAt.sum hterm using 1
    ext w; simp [ensemblePartitionFn_def]
  rw [funext (contractedFreeEnergy_eq_neg_log_ensemblePartitionFn hp g)]
  convert (hZ.log (ensemblePartitionFn_pos hp g y').ne').neg using 1
  ext v
  simp only [neg_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, proj, smul_eq_mul,
    observableExpectation_gibbsEnsemble]
  have hswap :
      ∑ i : Fin (n + 1),
        (p.weights i * Real.exp (-∑ j : Fin J, g j i * y' j)) * (-∑ j : Fin J, g j i * v j) =
      -∑ k : Fin J,
        (∑ i : Fin (n + 1), g k i * p.weights i * Real.exp (-∑ j : Fin J, g j i * y' j)) *
          v k := by
    simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap]
  have hdiv : ∀ k : Fin J,
      (∑ i : Fin (n + 1), g k i * p.weights i * Real.exp (-∑ j : Fin J, g j i * y' j)) /
          ensemblePartitionFn p g y' * v k =
        (ensemblePartitionFn p g y')⁻¹ *
          ((∑ i : Fin (n + 1), g k i * p.weights i * Real.exp (-∑ j : Fin J, g j i * y' j)) *
            v k) := fun k ↦ by ring
  simp_rw [hdiv, ← Finset.mul_sum]
  ring

/-- Partial derivative of $\psi(y')$ with respect to $y'_k$:
$\partial\psi(y')/\partial y'_k = \mathbb{E}_{\nu^*(y')}[g_k]$. -/
theorem hasPartialDeriv_contractedFreeEnergy {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) (k : Fin J) :
    HasDerivAt (fun t ↦ contractedFreeEnergy p g (Function.update y' k t))
      (observableExpectation g (gibbsEnsemble hp g y') k) (y' k) := by
  have hline : HasDerivAt (fun t : ℝ ↦ y' + (t - y' k) • Pi.single k (1 : ℝ))
      (Pi.single k (1 : ℝ)) (y' k) := by
    simpa using ((hasDerivAt_id (y' k)).sub_const (y' k)).smul_const
      (Pi.single k (1 : ℝ)) |>.const_add y'
  have hupd : (fun t : ℝ ↦ y' + (t - y' k) • Pi.single k (1 : ℝ)) =
      fun t ↦ Function.update y' k t := by
    ext t j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Function.update_of_ne hjk, Pi.single_eq_of_ne hjk]
  have hF := hasFDerivAt_contractedFreeEnergy hp g y'
  rw [← Function.update_eq_self k y'] at hF
  have hcomp := hF.comp_hasDerivAt (y' k) (by simpa [hupd] using hline)
  convert hcomp using 1
  · rfl
  · simp only [Function.update_eq_self, FunLike.coe_sum, Finset.sum_apply]
    have hterm : ∀ i : Fin J,
        ((observableExpectation g (gibbsEnsemble hp g y') i •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J ↦ ℝ) i)
          (Pi.single k (1 : ℝ))) =
          if i = k then observableExpectation g (gibbsEnsemble hp g y') k else 0 := by
      intro i
      rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq']
    simp

private lemma contractedFreeEnergy_bddBelow {n J : ℕ} (p : ProbSimplex n)
    (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) :
    BddBelow
      ((fun x' : Fin J → ℝ ↦ (∑ j : Fin J, x' j * y' j) + contractedNegEntropy p g x') ''
        feasibleMeans g) := by
  refine ⟨-(∑ j : Fin J, (∑ i : Fin (n + 1), |g j i|) * |y' j|) - (n + 1 : ℝ), ?_⟩
  rintro _ ⟨x', ⟨ν, hν⟩, rfl⟩
  dsimp only
  have hφ : -(n + 1 : ℝ) ≤ contractedNegEntropy p g x' := by
    rw [contractedNegEntropy_def]
    refine le_csInf ⟨_, ⟨ν, hν, rfl⟩⟩ ?_
    rintro _ ⟨w, _, rfl⟩
    dsimp only; rw [simplexNegEntropy_eq_sum_log]
    have hsum_neg : (∑ _ : Fin (n + 1), (-1 : ℝ)) = -(n + 1 : ℝ) := by simp
    rw [← hsum_neg]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hpi : p.weights i = 0
    · simp [hpi]
    · have hpi_pos : 0 < p.weights i := lt_of_le_of_ne (p.weights_nonneg i) (Ne.symm hpi)
      have hkl : 0 ≤ p.weights i * klFun (w.weights i / p.weights i) :=
        mul_nonneg hpi_pos.le (klFun_nonneg (div_nonneg (w.weights_nonneg i) hpi_pos.le))
      have hid : p.weights i * klFun (w.weights i / p.weights i) =
          w.weights i * Real.log (w.weights i / p.weights i) + (p.weights i - w.weights i) := by
        rw [klFun_apply]; field_simp [hpi]; ring
      have hpi_le : p.weights i ≤ 1 := by
        have := Finset.single_le_sum (fun k _ ↦ p.weights_nonneg k) (Finset.mem_univ i)
        rw [p.total_of_fintype] at this; exact this
      linarith [w.weights_nonneg i]
  have hdot : -(∑ j : Fin J, (∑ i : Fin (n + 1), |g j i|) * |y' j|) ≤
      ∑ j : Fin J, x' j * y' j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hxj_abs : |x' j| ≤ ∑ i : Fin (n + 1), |g j i| := by
      rw [congr_fun hν.symm j]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (ν.weights_nonneg i)]
      have hνi_le : ν.weights i ≤ 1 := by
        have := Finset.single_le_sum (fun k _ ↦ ν.weights_nonneg k) (Finset.mem_univ i)
        rw [ν.total_of_fintype] at this; exact this
      exact mul_le_of_le_one_left (abs_nonneg _) hνi_le
    have habs : -(x' j * y' j) ≤ |x' j| * |y' j| := by
      simpa [abs_neg, abs_mul] using le_abs_self (-(x' j * y' j))
    linarith [mul_le_mul_of_nonneg_right hxj_abs (abs_nonneg (y' j))]
  linarith

/-- Concavity of the contracted free energy $\psi(y')$ on $\mathbb{R}^J$: as a pointwise
infimum of affine functions $y' \mapsto x' \cdot y' + \varphi(x')$,
`ConcaveOn ℝ Set.univ (contractedFreeEnergy p g)`. -/
theorem concaveOn_contractedFreeEnergy {n J : ℕ} (p : ProbSimplex n)
    (g : Fin J → Fin (n + 1) → ℝ) :
    ConcaveOn ℝ Set.univ (contractedFreeEnergy p g) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨x'₀, hx'₀⟩ : (feasibleMeans g).Nonempty := ⟨observableExpectation g p, p, rfl⟩
  rw [contractedFreeEnergy_def]
  refine le_csInf ⟨_, x'₀, hx'₀, rfl⟩ ?_
  rintro _ ⟨x', hx', rfl⟩
  dsimp only
  have h1 : contractedFreeEnergy p g y₁ ≤
      (∑ j : Fin J, x' j * y₁ j) + contractedNegEntropy p g x' :=
    csInf_le (contractedFreeEnergy_bddBelow p g y₁) ⟨x', hx', rfl⟩
  have h2 : contractedFreeEnergy p g y₂ ≤
      (∑ j : Fin J, x' j * y₂ j) + contractedNegEntropy p g x' :=
    csInf_le (contractedFreeEnergy_bddBelow p g y₂) ⟨x', hx', rfl⟩
  have halg :
      a * ((∑ j : Fin J, x' j * y₁ j) + contractedNegEntropy p g x') +
          b * ((∑ j : Fin J, x' j * y₂ j) + contractedNegEntropy p g x') =
        (∑ j : Fin J, x' j * (a • y₁ + b • y₂) j) + contractedNegEntropy p g x' := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    have hsum :
        (∑ j : Fin J, a * (x' j * y₁ j)) + (∑ j : Fin J, b * (x' j * y₂ j)) =
          ∑ j : Fin J, (x' j * (a * y₁ j) + x' j * (b * y₂ j)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hφ : a * contractedNegEntropy p g x' + b * contractedNegEntropy p g x' =
        contractedNegEntropy p g x' := by
      calc a * contractedNegEntropy p g x' + b * contractedNegEntropy p g x'
          = (a + b) * contractedNegEntropy p g x' := by ring
        _ = contractedNegEntropy p g x' := by rw [hab, one_mul]
    linarith
  have hcomb :
      a • contractedFreeEnergy p g y₁ + b • contractedFreeEnergy p g y₂ ≤
        a * ((∑ j : Fin J, x' j * y₁ j) + contractedNegEntropy p g x') +
          b * ((∑ j : Fin J, x' j * y₂ j) + contractedNegEntropy p g x') := by
    simp only [smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  exact hcomb.trans_eq halg

/-! ### Pythagorean identity and minimum neg-entropy on expectation leaves -/

/-- Bregman / KL Pythagorean identity on a constant-expectation affine leaf:
$\Phi(\hat{\nu}) = \Phi(\nu^*(y')) + D_{\mathrm{KL}}(\hat{\nu} \,\|\, \nu^*(y'))$. -/
theorem gibbsEnsemble_pythagorean {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ)
    {ν : ProbSimplex n}
    (hleaf : observableExpectation g ν = observableExpectation g (gibbsEnsemble hp g y')) :
    simplexNegEntropy p ν =
      simplexNegEntropy p (gibbsEnsemble hp g y') +
        ∑ i : Fin (n + 1),
          (gibbsEnsemble hp g y').weights i *
            klFun (ν.weights i / (gibbsEnsemble hp g y').weights i) := by
  have h1 := simplexNegEntropy_bregman_decomp hp g y' ν
  have h2 := simplexNegEntropy_bregman_decomp hp g y' (gibbsEnsemble hp g y')
  rw [(gibbsEnsemble_kl_sum_zero_iff hp g y' (gibbsEnsemble hp g y')).mpr rfl, add_zero] at h2
  rw [h1, hleaf, ← h2]

/-- Maximum-entropy / minimum-neg-entropy characterization on expectation leaves. -/
theorem gibbsEnsemble_isMinOn_feasibleLeaf {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ)
    {ν : ProbSimplex n}
    (hν : ν ∈ feasibleLeaf g (observableExpectation g (gibbsEnsemble hp g y'))) :
    simplexNegEntropy p (gibbsEnsemble hp g y') ≤ simplexNegEntropy p ν ∧
      (simplexNegEntropy p ν = simplexNegEntropy p (gibbsEnsemble hp g y') ↔
        ν = gibbsEnsemble hp g y') := by
  rw [mem_feasibleLeaf_iff] at hν
  rw [gibbsEnsemble_pythagorean hp g y' hν]
  refine ⟨le_add_of_nonneg_right (gibbsEnsemble_kl_sum_nonneg hp g y' ν), ?_⟩
  rw [add_eq_left]
  exact gibbsEnsemble_kl_sum_zero_iff hp g y' ν

/-- Value of $\varphi$ at the Gibbs ensemble expectation:
$\varphi(\mathbb{E}_{\nu^*(y')}[g]) = \Phi(\nu^*(y'))$. -/
theorem contractedNegEntropy_gibbsEnsemble {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) :
    contractedNegEntropy p g (observableExpectation g (gibbsEnsemble hp g y')) =
      simplexNegEntropy p (gibbsEnsemble hp g y') := by
  obtain ⟨ν_min, hν_min_leaf, hν_min, hφ_eq⟩ :=
    contractedNegEntropy_exists_isMinOn hp
      (⟨gibbsEnsemble hp g y', rfl⟩ :
        observableExpectation g (gibbsEnsemble hp g y') ∈ feasibleMeans g)
  have hle1 : simplexNegEntropy p (gibbsEnsemble hp g y') ≤ simplexNegEntropy p ν_min :=
    (gibbsEnsemble_isMinOn_feasibleLeaf hp g y' hν_min_leaf).1
  have hle2 : simplexNegEntropy p ν_min ≤ simplexNegEntropy p (gibbsEnsemble hp g y') :=
    hν_min rfl
  linarith

/-! ### Fundamental thermodynamic relation, Fenchel–Moreau inverse LFT, and Clausius inequality -/

/-- Generalized fundamental thermodynamic relation: $-\varphi(x') = y' \cdot x' - \psi(y')$
for $x' = \mathbb{E}_{\nu^*(y')}[g]$. -/
theorem fundamental_thermodynamic_relation {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) :
    -contractedNegEntropy p g (observableExpectation g (gibbsEnsemble hp g y')) =
      (∑ j : Fin J, y' j * observableExpectation g (gibbsEnsemble hp g y') j) -
        contractedFreeEnergy p g y' := by
  rw [contractedNegEntropy_gibbsEnsemble hp g y',
    contractedFreeEnergy_eq_neg_log_ensemblePartitionFn hp g y']
  have h := simplexNegEntropy_bregman_log hp g y' (gibbsEnsemble hp g y')
  rw [(gibbsEnsemble_kl_sum_zero_iff hp g y' (gibbsEnsemble hp g y')).mpr rfl, add_zero] at h
  rw [h]
  have hcomm : ∑ j : Fin J, observableExpectation g (gibbsEnsemble hp g y') j * y' j =
      ∑ j : Fin J, y' j * observableExpectation g (gibbsEnsemble hp g y') j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hcomm]; ring

/-- Generalized Clausius inequality (Eq. `\label{C-inequality}`):
$\varphi(x') + x' \cdot y' - \psi(y') \ge 0$ for $x' \in \mathrm{feasibleMeans}(g)$. -/
theorem generalized_clausius_inequality {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {g : Fin J → Fin (n + 1) → ℝ} {x' : Fin J → ℝ}
    (hx' : x' ∈ feasibleMeans g) (y' : Fin J → ℝ) :
    0 ≤ contractedNegEntropy p g x' + (∑ j : Fin J, x' j * y' j) -
      contractedFreeEnergy p g y' := by
  obtain ⟨ν₀, hν₀⟩ := hx'
  rw [contractedFreeEnergy_eq_neg_log_ensemblePartitionFn hp g y']
  suffices h : -Real.log (ensemblePartitionFn p g y') - (∑ j : Fin J, x' j * y' j) ≤
      contractedNegEntropy p g x' by linarith
  rw [contractedNegEntropy_def]
  refine le_csInf ⟨_, ⟨ν₀, hν₀, rfl⟩⟩ ?_
  rintro _ ⟨ν, hν, rfl⟩
  dsimp only; rw [mem_feasibleLeaf_iff] at hν
  have hbreg := simplexNegEntropy_bregman_log hp g y' ν
  have hkl := gibbsEnsemble_kl_sum_nonneg hp g y' ν
  rw [hν] at hbreg
  linarith

/-- Inverse Legendre–Fenchel transform of $\psi$ at $x' = \mathbb{E}_{\nu^*(y')}[g]$. -/
theorem inverse_legendre_contractedFreeEnergy {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) (y' : Fin J → ℝ) :
    -contractedNegEntropy p g (observableExpectation g (gibbsEnsemble hp g y')) =
      sInf (Set.range fun w' : Fin J → ℝ ↦
        (∑ j : Fin J, observableExpectation g (gibbsEnsemble hp g y') j * w' j) -
          contractedFreeEnergy p g w') := by
  set x' := observableExpectation g (gibbsEnsemble hp g y')
  have hx' : x' ∈ feasibleMeans g := ⟨gibbsEnsemble hp g y', rfl⟩
  have hlb : ∀ w' : Fin J → ℝ,
      -contractedNegEntropy p g x' ≤
        (∑ j : Fin J, x' j * w' j) - contractedFreeEnergy p g w' := fun w' ↦ by
    linarith [generalized_clausius_inequality hp hx' w']
  refine le_antisymm (le_csInf ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨w', hw'⟩ ↦ hw' ▸ hlb w') ?_
  refine csInf_le ⟨-contractedNegEntropy p g x', fun _ ⟨w', hw'⟩ ↦ hw' ▸ hlb w'⟩ ⟨y', ?_⟩
  dsimp only
  have hftr := fundamental_thermodynamic_relation hp g y'
  rw [contractedFreeEnergy_eq_neg_log_ensemblePartitionFn hp g y'] at hftr ⊢
  rw [hftr]
  congr 1; exact Finset.sum_congr rfl fun (j : Fin J) _ ↦ mul_comm (x' j) (y' j)

private lemma isCompact_simplexCoordsSet (n : ℕ) :
    IsCompact {w : Fin (n + 1) → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
  have h1 : IsClosed {w : Fin (n + 1) → ℝ | ∀ i, 0 ≤ w i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {w : Fin (n + 1) → ℝ | ∑ i, w i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_closedBall (0 : Fin (n + 1) → ℝ) 1).of_isClosed_subset (h1.inter h2) ?_
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_of_nonneg (hw.1 i), ← hw.2]
  exact Finset.single_le_sum (fun k _ ↦ hw.1 k) (Finset.mem_univ i)

private lemma convex_epigraph_contractedNegEntropyExt {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) :
    Convex ℝ {q : (Fin J → ℝ) × ℝ | contractedNegEntropyExt p g q.1 ≤ (q.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
  dsimp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
  have hx₁ : x₁ ∈ feasibleMeans g := by
    by_contra hnot
    rw [contractedNegEntropyExt_of_not_mem p hnot] at h₁
    exact EReal.coe_ne_top r₁ (top_le_iff.mp h₁)
  have hx₂ : x₂ ∈ feasibleMeans g := by
    by_contra hnot
    rw [contractedNegEntropyExt_of_not_mem p hnot] at h₂
    exact EReal.coe_ne_top r₂ (top_le_iff.mp h₂)
  rw [contractedNegEntropyExt_of_mem p hx₁, EReal.coe_le_coe_iff] at h₁
  rw [contractedNegEntropyExt_of_mem p hx₂, EReal.coe_le_coe_iff] at h₂
  obtain ⟨ν₁, hν₁_leaf, _, hφ₁_eq⟩ := contractedNegEntropy_exists_isMinOn hp hx₁
  obtain ⟨ν₂, hν₂_leaf, _, hφ₂_eq⟩ := contractedNegEntropy_exists_isMinOn hp hx₂
  let w : Fin (n + 1) → ℝ := a • simplexCoords ν₁ + b • simplexCoords ν₂
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦
    add_nonneg (mul_nonneg ha (ν₁.weights_nonneg i)) (mul_nonneg hb (ν₂.weights_nonneg i))
  have hw_sum : ∑ i : Fin (n + 1), w i = 1 := by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, simplexCoords_apply, ν₁.total_of_fintype, ν₂.total_of_fintype, mul_one]
    exact hab
  let ν : ProbSimplex n := mkProbSimplex w hw_nn hw_sum
  have hν_leaf : ν ∈ feasibleLeaf g (a • x₁ + b • x₂) := by
    rw [mem_feasibleLeaf_iff]
    ext j
    have he1 : (∑ i : Fin (n + 1), ν₁.weights i * g j i) = x₁ j :=
      by simpa [observableExpectation_apply] using congr_fun hν₁_leaf j
    have he2 : (∑ i : Fin (n + 1), ν₂.weights i * g j i) = x₂ j :=
      by simpa [observableExpectation_apply] using congr_fun hν₂_leaf j
    simp only [observableExpectation_apply, ν, mkProbSimplex_weights, w, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, simplexCoords_apply, add_mul, Finset.sum_add_distrib]
    have hs1 : ∑ i : Fin (n + 1), a * ν₁.weights i * g j i = a * x₁ j := by
      simp_rw [mul_assoc, ← Finset.mul_sum, he1]
    have hs2 : ∑ i : Fin (n + 1), b * ν₂.weights i * g j i = b * x₂ j := by
      simp_rw [mul_assoc, ← Finset.mul_sum, he2]
    rw [hs1, hs2]
  change contractedNegEntropyExt p g (a • x₁ + b • x₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  rw [contractedNegEntropyExt_of_mem p ⟨ν, hν_leaf⟩, EReal.coe_le_coe_iff]
  have hφ_le : contractedNegEntropy p g (a • x₁ + b • x₂) ≤ simplexNegEntropy p ν := by
    rw [contractedNegEntropy_def]
    exact csInf_le ⟨0, fun _ ⟨μ, _, hμ⟩ ↦ hμ ▸ simplexNegEntropy_nonneg hp μ⟩ ⟨ν, hν_leaf, rfl⟩
  have hconv : simplexNegEntropy p ν ≤ a * simplexNegEntropy p ν₁ + b * simplexNegEntropy p ν₂ := by
    have hsc := (strictConvexOn_negEntropy_simplex hp).convexOn.2
      ⟨simplexCoords_nonneg ν₁, sum_simplexCoords ν₁⟩
      ⟨simplexCoords_nonneg ν₂, sum_simplexCoords ν₂⟩ ha hb hab
    rw [simplexNegEntropy_def p ν, simplexNegEntropy_def p ν₁, simplexNegEntropy_def p ν₂]
    have hν_coords : simplexCoords ν = w := simplexCoords_mkProbSimplex w hw_nn hw_sum
    rw [hν_coords]
    simpa [w, smul_eq_mul] using hsc
  rw [← hφ₁_eq, ← hφ₂_eq] at hconv
  have hbound : a * contractedNegEntropy p g x₁ + b * contractedNegEntropy p g x₂ ≤
      a * r₁ + b * r₂ :=
    add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
  exact hφ_le.trans (hconv.trans hbound)

private lemma lowerSemicontinuous_contractedNegEntropyExt {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (g : Fin J → Fin (n + 1) → ℝ) :
    LowerSemicontinuous (contractedNegEntropyExt p g) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  by_cases htop : c = ⊤
  · subst htop
    have : contractedNegEntropyExt p g ⁻¹' Set.Iic ⊤ = Set.univ := by ext; simp
    rw [this]; exact isClosed_univ
  by_cases hbot : c = ⊥
  · subst hbot
    have : contractedNegEntropyExt p g ⁻¹' Set.Iic ⊥ = ∅ := by
      ext x'; simp [contractedNegEntropyExt_ne_bot p g x']
    rw [this]; exact isClosed_empty
  lift c to ℝ using ⟨htop, hbot⟩
  let Δ : Set (Fin (n + 1) → ℝ) :=
    {w | (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∑ i, p.weights i * klFun (w i / p.weights i)) ≤ c}
  have hΔ_eq : Δ = {w : Fin (n + 1) → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} ∩
      {w : Fin (n + 1) → ℝ | (∑ i, p.weights i * klFun (w i / p.weights i)) ≤ c} := by
    ext w; simp [Δ, and_assoc]
  have hΔ_compact : IsCompact Δ := by
    rw [hΔ_eq]
    exact (isCompact_simplexCoordsSet n).inter_right (isClosed_le (by fun_prop) continuous_const)
  let L : (Fin (n + 1) → ℝ) → Fin J → ℝ := fun w j ↦ ∑ i : Fin (n + 1), w i * g j i
  have hL_cont : Continuous L := continuous_pi fun j ↦ by fun_prop
  have himg : contractedNegEntropyExt p g ⁻¹' Set.Iic (c : EReal) = L '' Δ := by
    ext x'
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_image]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hx_mem : x' ∈ feasibleMeans g := by
        by_contra hnot
        rw [contractedNegEntropyExt_of_not_mem p hnot] at hx
        exact EReal.coe_ne_top c (top_le_iff.mp hx)
      rw [contractedNegEntropyExt_of_mem p hx_mem, EReal.coe_le_coe_iff] at hx
      obtain ⟨ν, hν_leaf, _, hφ_eq⟩ := contractedNegEntropy_exists_isMinOn hp hx_mem
      refine ⟨simplexCoords ν, ⟨ν.weights_nonneg, ν.total_of_fintype, ?_⟩, ?_⟩
      · have hkl_eq : ∑ i : Fin (n + 1), p.weights i * klFun (ν.weights i / p.weights i) =
            simplexNegEntropy p ν :=
          (simplexNegEntropy_eq_sum_klFun hp ν).symm
        simp_rw [simplexCoords_apply]
        exact hkl_eq.trans_le (hφ_eq.symm.trans_le hx)
      · ext j; simpa [L, observableExpectation_apply] using congr_fun hν_leaf j
    · rintro ⟨w, hw, rfl⟩
      let ν : ProbSimplex n := mkProbSimplex w hw.1 hw.2.1
      have hν_leaf : ν ∈ feasibleLeaf g (L w) := by
        rw [mem_feasibleLeaf_iff]; ext j; simp [L, ν, observableExpectation_apply]
      rw [contractedNegEntropyExt_of_mem p ⟨ν, hν_leaf⟩, EReal.coe_le_coe_iff]
      have hφ_le : contractedNegEntropy p g (L w) ≤ simplexNegEntropy p ν := by
        rw [contractedNegEntropy_def]
        exact csInf_le ⟨0, fun _ ⟨μ, _, hμ⟩ ↦ hμ ▸ simplexNegEntropy_nonneg hp μ⟩ ⟨ν, hν_leaf, rfl⟩
      have hkl_eq : simplexNegEntropy p ν =
          ∑ i : Fin (n + 1), p.weights i * klFun (w i / p.weights i) := by
        rw [simplexNegEntropy_eq_sum_klFun hp]; simp [ν]
      linarith [hw.2.2]
  rw [himg]
  exact (hΔ_compact.image hL_cont).isClosed

/-- Unrestricted inverse Legendre–Fenchel transform of the contracted free energy $\psi$
(Eq. `\label{psi2phi}`): for every interior prior $p$ and every realizable expectation vector
$x' \in \mathrm{feasibleMeans}(g)$,
$-\varphi(x') = \inf_{y' \in \mathbb{R}^J} \{ x' \cdot y' - \psi(y') \}$. -/
theorem inverse_legendre_contractedFreeEnergy_of_mem {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {g : Fin J → Fin (n + 1) → ℝ} {x' : Fin J → ℝ}
    (hx' : x' ∈ feasibleMeans g) :
    -contractedNegEntropy p g x' =
      sInf (Set.range fun y' : Fin J → ℝ ↦
        (∑ j : Fin J, x' j * y' j) - contractedFreeEnergy p g y') := by
  have hB : ∀ ℓ : (Fin J → ℝ) →L[ℝ] ℝ, ∃ y : Fin J → ℝ, ∀ x, dotPairing J x y = ℓ x := by
    intro ℓ
    refine ⟨fun j ↦ ℓ (Pi.single j 1), fun x ↦ ?_⟩
    have hx_sum : x = ∑ j : Fin J, x j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
    conv_rhs => rw [hx_sum, map_sum]
    simp only [map_smul, smul_eq_mul, dotPairing_apply]
  have hfm := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB
    (convex_epigraph_contractedNegEntropyExt hp g)
    (lowerSemicontinuous_contractedNegEntropyExt hp g)
    (contractedNegEntropyExt_ne_bot p g)
  have hfm_at := congr_fun hfm x'
  rw [contractedNegEntropyExt_of_mem p hx', TauCeti.fenchelConjugate_apply] at hfm_at
  let h : (Fin J → ℝ) → ℝ :=
    fun y' ↦ (∑ j : Fin J, x' j * y' j) - contractedFreeEnergy p g y'
  have hsup :
      (⨆ y' : Fin J → ℝ, ((-h y' : ℝ) : EReal)) = (contractedNegEntropy p g x' : EReal) := by
    rw [← hfm_at]
    conv_rhs => rw [← (Equiv.neg (Fin J → ℝ)).iSup_comp]
    refine iSup_congr fun y' ↦ ?_
    simp only [Equiv.neg_apply, h]
    rw [contractedNegEntropyExt_fenchelConjugate hp g (-y'), neg_neg, ← EReal.coe_neg,
      ← EReal.coe_sub]
    congr 1
    simp only [dotPairing_flip_apply, Pi.neg_apply]
    have hsum : ∑ j : Fin J, -y' j * x' j = -∑ j : Fin J, x' j * y' j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]; ring
  have hlb : ∀ y' : Fin J → ℝ, -contractedNegEntropy p g x' ≤ h y' := fun y' ↦ by
    linarith [generalized_clausius_inequality hp hx' y']
  change -contractedNegEntropy p g x' = sInf (Set.range h)
  refine le_antisymm (le_csInf ⟨h 0, 0, rfl⟩ fun _ ⟨y', hy'⟩ ↦ hy' ▸ hlb y') ?_
  rw [← neg_le_neg_iff, neg_neg, ← EReal.coe_le_coe_iff, ← hsup]
  refine iSup_le fun y' ↦ EReal.coe_le_coe_iff.mpr ?_
  rw [neg_le_neg_iff]
  exact csInf_le ⟨-contractedNegEntropy p g x', fun _ ⟨w', hw'⟩ ↦ hw' ▸ hlb w'⟩ ⟨y', rfl⟩

/-- Characterization of equilibrium in the generalized Clausius inequality:
$\varphi(x') + x' \cdot y' - \psi(y') = 0$ iff $x' = \mathbb{E}_{\nu^*(y')}[g]$. -/
theorem generalized_clausius_eq_iff {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {g : Fin J → Fin (n + 1) → ℝ} {x' : Fin J → ℝ}
    (hx' : x' ∈ feasibleMeans g) (y' : Fin J → ℝ) :
    contractedNegEntropy p g x' + (∑ j : Fin J, x' j * y' j) - contractedFreeEnergy p g y' = 0 ↔
      x' = observableExpectation g (gibbsEnsemble hp g y') := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨ν_min, hν_min_leaf, _, hφ_eq⟩ := contractedNegEntropy_exists_isMinOn hp hx'
    rw [mem_feasibleLeaf_iff] at hν_min_leaf
    have hdecomp := simplexNegEntropy_bregman_log hp g y' ν_min
    rw [hν_min_leaf] at hdecomp
    rw [contractedFreeEnergy_eq_neg_log_ensemblePartitionFn hp g y'] at heq
    have hkl_sum_zero : ∑ i : Fin (n + 1),
        (gibbsEnsemble hp g y').weights i *
          klFun (ν_min.weights i / (gibbsEnsemble hp g y').weights i) = 0 := by
      linarith [hφ_eq, hdecomp, heq]
    have hν_eq := (gibbsEnsemble_kl_sum_zero_iff hp g y' ν_min).mp hkl_sum_zero
    rw [← hν_min_leaf, hν_eq]
  · rw [h]
    have hftr := fundamental_thermodynamic_relation hp g y'
    rw [contractedFreeEnergy_eq_neg_log_ensemblePartitionFn hp g y'] at hftr ⊢
    have hcomm : ∑ j : Fin J,
        observableExpectation g (gibbsEnsemble hp g y') j * y' j =
        ∑ j : Fin J, y' j * observableExpectation g (gibbsEnsemble hp g y') j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith

private lemma sum_mul_update_eq {J : ℕ} (a y' : Fin J → ℝ) (k : Fin J) (t : ℝ) :
    ∑ j : Fin J, a j * Function.update y' k t j =
      a k * t + ∑ j ∈ Finset.univ.erase k, a j * y' j := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Equation of state at equilibrium: $\partial\varphi(x')/\partial x'_j = -y'_j$. -/
theorem generalized_clausius_eq_grad_neg {n J : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {g : Fin J → Fin (n + 1) → ℝ} {x' : Fin J → ℝ}
    (y' : Fin J → ℝ) {j : Fin J} {dφ_j : ℝ}
    (heq : contractedNegEntropy p g x' + (∑ k : Fin J, x' k * y' k) -
      contractedFreeEnergy p g y' = 0)
    (hmem : ∀ᶠ z in 𝓝 (x' j), Function.update x' j z ∈ feasibleMeans g)
    (hderiv : HasDerivAt (fun z ↦ contractedNegEntropy p g (Function.update x' j z))
      dφ_j (x' j)) :
    dφ_j = -y' j := by
  let f : ℝ → ℝ := fun z ↦
    contractedNegEntropy p g (Function.update x' j z) +
      (∑ k : Fin J, Function.update x' j z k * y' k) + Real.log (ensemblePartitionFn p g y')
  have hmin : IsLocalMin f (x' j) := by
    refine hmem.mono fun z hz ↦ ?_
    have h0 : f (x' j) = 0 := by
      simpa [f, Function.update_eq_self,
        contractedFreeEnergy_eq_neg_log_ensemblePartitionFn hp g y'] using heq
    rw [h0]
    have hcl := generalized_clausius_inequality hp hz y'
    rw [contractedFreeEnergy_eq_neg_log_ensemblePartitionFn hp g y'] at hcl
    linarith
  have hlin : HasDerivAt (fun z ↦ ∑ k : Fin J, Function.update x' j z k * y' k)
      (y' j) (x' j) := by
    have hswap : ∀ z : ℝ, ∑ k : Fin J, Function.update x' j z k * y' k =
        y' j * z + ∑ k ∈ Finset.univ.erase j, y' k * x' k := fun z ↦ by
      simp_rw [mul_comm _ (y' _)]
      exact sum_mul_update_eq y' x' j z
    simp_rw [hswap]
    simpa using ((hasDerivAt_id (x' j)).const_mul (y' j)).add_const
      (∑ k ∈ Finset.univ.erase j, y' k * x' k)
  have hzero :=
    hmin.hasDerivAt_eq_zero ((hderiv.add hlin).add_const (Real.log (ensemblePartitionFn p g y')))
  linarith

/-! ### Euler homogeneity and generalized Gibbs–Duhem equation -/

/-- Euler homogeneity relation for degree-1 homogeneous neg-entropy:
$\Phi(\nu) = \sum_{i=0}^n \nu_i (-\mu_i(\nu))$. -/
theorem euler_homogeneity_negEntropy {n : ℕ} (p : ProbSimplex n) (ν : Fin (n + 1) → ℝ) :
    negEntropy p ν = ∑ i : Fin (n + 1), ν i * (-internalEnergyMap p ν i) := by
  simp [negEntropy_def, internalEnergyMap_def]

private lemma hasFDerivAt_internalEnergyMap {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {ν : Fin (n + 1) → ℝ} (hν : ∀ k : Fin (n + 1), 0 < ν k)
    (i : Fin (n + 1)) :
    HasFDerivAt (fun w ↦ internalEnergyMap p w i)
      (-((ν i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i) +
        (∑ k : Fin (n + 1), ν k)⁻¹ •
          ∑ k : Fin (n + 1),
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) k)
      ν := by
  let S : ℝ := ∑ k : Fin (n + 1), ν k
  have hS_pos : 0 < S := Finset.sum_pos (fun k _ ↦ hν k) Finset.univ_nonempty
  let U : Set (Fin (n + 1) → ℝ) := {w | ∀ k : Fin (n + 1), 0 < w k}
  have hU : IsOpen U := by
    have hU_eq : U = ⋂ k : Fin (n + 1), {w : Fin (n + 1) → ℝ | 0 < w k} := by
      ext w; simp [U]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const (continuous_apply k)
  have hev : (fun w ↦ internalEnergyMap p w i) =ᶠ[𝓝 ν]
      (fun w ↦ -Real.log (w i) + Real.log (∑ k : Fin (n + 1), w k) +
        Real.log (p.weights i)) := by
    refine Filter.eventuallyEq_of_mem (hU.mem_nhds hν) fun w hw ↦ ?_
    have hwS : 0 < ∑ k : Fin (n + 1), w k :=
      Finset.sum_pos (fun k _ ↦ hw k) Finset.univ_nonempty
    rw [internalEnergyMap_def,
      Real.log_div (hw i).ne' (mul_pos hwS (hp i)).ne',
      Real.log_mul hwS.ne' (hp i).ne']
    ring
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasFDerivAt (fun w : Fin (n + 1) → ℝ ↦ -Real.log (w i))
      (-((ν i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i)) ν :=
    ((hasFDerivAt_apply (𝕜 := ℝ) i ν).log (hν i).ne').neg
  have hsum : HasFDerivAt (fun w : Fin (n + 1) → ℝ ↦ ∑ k : Fin (n + 1), w k)
      (∑ k : Fin (n + 1), ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) k)
      ν := by
    convert HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
      hasFDerivAt_apply (𝕜 := ℝ) k ν using 1
    ext w; simp
  exact (h1.add (hsum.log hS_pos.ne')).add_const (Real.log (p.weights i))

/-- Partial derivative of the internal energy map $\mu_i(\nu)$ with respect to $\nu_j$ on the
positive orthant $\nu \in \mathbb{R}_{>0}^{n+1}$:
$\partial\mu_i/\partial\nu_j = -\delta_{ij}/\nu_i + (\sum_k \nu_k)^{-1}$. -/
theorem hasPartialDeriv_internalEnergyMap {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {ν : Fin (n + 1) → ℝ} (hν : ∀ k : Fin (n + 1), 0 < ν k)
    (i j : Fin (n + 1)) :
    HasDerivAt (fun t ↦ internalEnergyMap p (Function.update ν j t) i)
      ((if i = j then -(ν i)⁻¹ else 0) + (∑ k : Fin (n + 1), ν k)⁻¹) (ν j) := by
  have hline : HasDerivAt (fun t : ℝ ↦ ν + (t - ν j) • Pi.single j (1 : ℝ))
      (Pi.single j (1 : ℝ)) (ν j) := by
    simpa using ((hasDerivAt_id (ν j)).sub_const (ν j)).smul_const
      (Pi.single j (1 : ℝ)) |>.const_add ν
  have hupd : (fun t : ℝ ↦ ν + (t - ν j) • Pi.single j (1 : ℝ)) =
      fun t ↦ Function.update ν j t := by
    ext t k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Function.update_of_ne hkj, Pi.single_eq_of_ne hkj]
  have hF := hasFDerivAt_internalEnergyMap hp hν i
  rw [← Function.update_eq_self j ν] at hF
  have hcomp := hF.comp_hasDerivAt (ν j) (by simpa [hupd] using hline)
  convert hcomp using 1
  · rfl
  · simp only [Function.update_eq_self, add_apply, neg_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
      Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

private lemma hasPartialDeriv_negEntropy_pos {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {ν : Fin (n + 1) → ℝ} (hν : ∀ k : Fin (n + 1), 0 < ν k)
    (i : Fin (n + 1)) :
    HasDerivAt (fun t ↦ negEntropy p (Function.update ν i t))
      (Real.log (ν i / ((∑ k : Fin (n + 1), ν k) * p.weights i))) (ν i) := by
  let S : ℝ := ∑ k : Fin (n + 1), ν k
  have hS_pos : 0 < S := Finset.sum_pos (fun k _ ↦ hν k) Finset.univ_nonempty
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
      HasDerivAt
        (fun t ↦ Function.update ν i t k * (-internalEnergyMap p (Function.update ν i t) k))
        ((if k = i then (1 : ℝ) else 0) * (-internalEnergyMap p ν k) +
          ν k * -((if k = i then -(ν k)⁻¹ else 0) + S⁻¹))
        (ν i) := by
    intro k _
    have hcoord : HasDerivAt (fun t ↦ Function.update ν i t k)
        (if k = i then (1 : ℝ) else 0) (ν i) := by
      by_cases hki : k = i
      · subst hki
        have hupd : (fun t ↦ Function.update ν k t k) = id := by ext t; simp
        rw [hupd, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        exact hasDerivAt_id (ν k)
      · have hupd : (fun t ↦ Function.update ν i t k) = (fun _ ↦ ν k) := by
          ext t; simp [Function.update_of_ne hki]
        rw [hupd, ite_eq_right_iff.mpr (fun h ↦ absurd h hki)]
        exact hasDerivAt_const (ν i) (ν k)
    convert hcoord.mul (hasPartialDeriv_internalEnergyMap hp hν k i).neg using 1
    simp only [Pi.neg_apply, Function.update_eq_self]; rfl
  have hsum := HasDerivAt.sum hterm
  have hfn :
      (∑ k : Fin (n + 1),
        fun t ↦ Function.update ν i t k * (-internalEnergyMap p (Function.update ν i t) k)) =
      fun t ↦ negEntropy p (Function.update ν i t) := by
    ext t
    simp only [Finset.sum_apply, ← euler_homogeneity_negEntropy p]
  rw [hfn] at hsum
  convert hsum using 1
  have hrewrite : ∀ k : Fin (n + 1),
      (if k = i then (1 : ℝ) else 0) * (-internalEnergyMap p ν k) +
          ν k * -((if k = i then -(ν k)⁻¹ else 0) + S⁻¹) =
        (if k = i then -internalEnergyMap p ν k + 1 else 0) - ν k * S⁻¹ := by
    intro k
    by_cases hki : k = i
    · subst hki
      have hmul : ν k * (ν k)⁻¹ = 1 := mul_inv_cancel₀ (hν k).ne'
      simp only [ite_true, one_mul]
      calc -internalEnergyMap p ν k + ν k * -(-(ν k)⁻¹ + S⁻¹)
          = -internalEnergyMap p ν k + ν k * (ν k)⁻¹ - ν k * S⁻¹ := by ring
        _ = -internalEnergyMap p ν k + 1 - ν k * S⁻¹ := by rw [hmul]
    · simp only [hki, ite_false, zero_mul, zero_add, zero_sub]
      ring
  rw [Finset.sum_congr rfl fun k _ ↦ hrewrite k, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, ← Finset.sum_mul, internalEnergyMap_def, neg_neg]
  have hS : S * S⁻¹ = 1 := mul_inv_cancel₀ hS_pos.ne'
  calc Real.log (ν i / (S * p.weights i))
      = Real.log (ν i / (S * p.weights i)) + 1 - 1 := by ring
    _ = Real.log (ν i / (S * p.weights i)) + 1 - S * S⁻¹ := by rw [hS]

/-- Euler homogeneity differential identity for the degree-1 homogeneous neg-entropy
(Eq. `\label{g-GDE}` prelude, line 257 of `main.tex`):
$\Phi(\nu) = \sum_{i=0}^n \nu_i \frac{\partial\Phi}{\partial\nu_i}(\nu)$
on $\mathbb{R}_{>0}^{n+1}$. -/
theorem euler_homogeneity_negEntropy_deriv {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {ν : Fin (n + 1) → ℝ} (hν : ∀ k : Fin (n + 1), 0 < ν k) :
    negEntropy p ν =
      ∑ i : Fin (n + 1), ν i * deriv (fun t ↦ negEntropy p (Function.update ν i t)) (ν i) := by
  rw [negEntropy_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hasPartialDeriv_negEntropy_pos hp hν i).deriv]

/-- Second-partial-derivative Gibbs–Duhem identity (Eq. `\label{g-GDE}`, line 258 of `main.tex`):
$\sum_{i=0}^n \nu_i \frac{\partial^2 \Phi}{\partial \nu_i \partial \nu_j}(\nu) = 0$ on
$\mathbb{R}_{>0}^{n+1}$. -/
theorem sum_mul_secondPartialDeriv_negEntropy_eq_zero {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {ν : Fin (n + 1) → ℝ} (hν : ∀ k : Fin (n + 1), 0 < ν k)
    (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1),
        ν i *
          deriv (fun t ↦
            deriv (fun s ↦ negEntropy p (Function.update (Function.update ν j t) i s))
              (Function.update ν j t i))
            (ν j) =
      0 := by
  let S : ℝ := ∑ k : Fin (n + 1), ν k
  have hS_ne : S ≠ 0 := (Finset.sum_pos (fun k _ ↦ hν k) Finset.univ_nonempty).ne'
  have hsecond : ∀ i : Fin (n + 1),
      deriv (fun t ↦
          deriv (fun s ↦ negEntropy p (Function.update (Function.update ν j t) i s))
            (Function.update ν j t i))
        (ν j) =
        -((if i = j then -(ν i)⁻¹ else 0) + S⁻¹) := by
    intro i
    have hev :
        (fun t ↦
          deriv (fun s ↦ negEntropy p (Function.update (Function.update ν j t) i s))
            (Function.update ν j t i)) =ᶠ[𝓝 (ν j)]
          (fun t ↦ -internalEnergyMap p (Function.update ν j t) i) := by
      refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds (hν j)) fun t (ht : 0 < t) ↦ ?_
      have ht_pos : ∀ k : Fin (n + 1), 0 < Function.update ν j t k := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simpa using ht
        · simpa [Function.update_of_ne hkj] using hν k
      rw [(hasPartialDeriv_negEntropy hp ht_pos i).deriv, internalEnergyMap_def, neg_neg]
    have hneg :
        HasDerivAt (fun t ↦ -internalEnergyMap p (Function.update ν j t) i)
          (-((if i = j then -(ν i)⁻¹ else 0) + S⁻¹)) (ν j) :=
      (hasPartialDeriv_internalEnergyMap hp hν i j).neg
    rw [hev.deriv_eq, hneg.deriv]
  simp_rw [hsecond, mul_neg, Finset.sum_neg_distrib, neg_eq_zero, mul_add,
    Finset.sum_add_distrib]
  have hfirst : ∑ i : Fin (n + 1), ν i * (if i = j then -(ν i)⁻¹ else 0) = -1 := by
    have hterm : ∀ i : Fin (n + 1),
        ν i * (if i = j then -(ν i)⁻¹ else 0) = if i = j then -1 else 0 := by
      intro i
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hν i).ne']
      · simp [hij]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp
  have hsecond_sum : ∑ i : Fin (n + 1), ν i * S⁻¹ = 1 := by
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ hS_ne
  rw [hfirst, hsecond_sum, neg_add_cancel]

private lemma sum_mul_neg_inv_add_total_inv_eq_zero {n : ℕ} {ν : Fin (n + 1) → ℝ}
    (hν : ∀ k : Fin (n + 1), 0 < ν k) (dν : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1),
        ν i * (-(ν i)⁻¹ * dν i + (∑ k : Fin (n + 1), ν k)⁻¹ * ∑ j : Fin (n + 1), dν j) =
      0 := by
  let S : ℝ := ∑ k : Fin (n + 1), ν k
  have hS_ne : S ≠ 0 := (Finset.sum_pos (fun k _ ↦ hν k) Finset.univ_nonempty).ne'
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hfirst : ∑ i : Fin (n + 1), ν i * (-(ν i)⁻¹ * dν i) = -(∑ i : Fin (n + 1), dν i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : ν i * (-(ν i)⁻¹ * dν i) = -(ν i * (ν i)⁻¹) * dν i := by ring
    rw [this, mul_inv_cancel₀ (hν i).ne', neg_one_mul]
  have hsecond : ∑ i : Fin (n + 1), ν i * (S⁻¹ * ∑ j : Fin (n + 1), dν j) =
      ∑ j : Fin (n + 1), dν j := by
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [mul_inv_cancel₀ hS_ne, one_mul]
  rw [hfirst, hsecond, neg_add_cancel]

/-- Generalized Gibbs–Duhem equation (Eq. `\label{g-GDE}`): for any interior prior $p$,
positive count vector $\nu \in \mathbb{R}_{>0}^{n+1}$, and variation $\mathrm{d}\nu \in
\mathbb{R}^{n+1}$,
$\sum_{i=0}^n \nu_i \sum_{j=0}^n \frac{\partial \mu_i}{\partial \nu_j}(\nu)\,\mathrm{d}\nu_j
= 0$. -/
theorem generalized_gibbs_duhem {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {ν : Fin (n + 1) → ℝ} (hν : ∀ k : Fin (n + 1), 0 < ν k)
    (dν : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), ν i *
      (∑ j : Fin (n + 1),
        deriv (fun t ↦ internalEnergyMap p (Function.update ν j t) i) (ν j) * dν j) =
      0 := by
  have hinner : ∀ i : Fin (n + 1),
      (∑ j : Fin (n + 1),
        deriv (fun t ↦ internalEnergyMap p (Function.update ν j t) i) (ν j) * dν j) =
      -(ν i)⁻¹ * dν i + (∑ k : Fin (n + 1), ν k)⁻¹ * (∑ j : Fin (n + 1), dν j) := by
    intro i
    simp_rw [(hasPartialDeriv_internalEnergyMap hp hν i _).deriv, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
  simp_rw [hinner]
  exact sum_mul_neg_inv_add_total_inv_eq_zero hν dν

/-- Total Fréchet differential form of the generalized Gibbs–Duhem equation
(Eq. `\label{g-GDE}`): $\sum_{i=0}^n \nu_i \, \mathrm{d}\mu_i(\nu)(\mathrm{d}\nu) = 0$. -/
theorem generalized_gibbs_duhem_fderiv {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {ν : Fin (n + 1) → ℝ} (hν : ∀ k : Fin (n + 1), 0 < ν k)
    (dν : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), ν i * fderiv ℝ (fun w ↦ internalEnergyMap p w i) ν dν = 0 := by
  have hterm : ∀ i : Fin (n + 1),
      fderiv ℝ (fun w ↦ internalEnergyMap p w i) ν dν =
        -(ν i)⁻¹ * dν i + (∑ k : Fin (n + 1), ν k)⁻¹ * ∑ k : Fin (n + 1), dν k := by
    intro i
    rw [(hasFDerivAt_internalEnergyMap hp hν i).fderiv]
    simp
  simp_rw [hterm]
  exact sum_mul_neg_inv_add_total_inv_eq_zero hν dν

end Papers.arxiv_2209_14337
