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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2209_14337.Defs

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Statistical Counting, Generating Functions, and Large-Deviation Asymptotics

This module formalizes the statistical-counting foundation in the Appendix of Hong Qian's paper
(`arXiv:2209.14337v1`):

* `multinomialProb_zero`, `multinomialProb_master_recursion`, `sum_multinomialProb_eq_one`: the
  Markov counting recursion $P^{(N+1)}(\nu) = \sum_{k=0}^n p_k P^{(N)}(\nu - \delta_k)$ on the
  discrete counting simplex $\Delta_N$, its explicit multinomial solution, and total probability
  normalization.
* `freqProb`, `freqProb_eq_multinomialProb`, `freqProb_master_recursion`,
  `tendsto_multinomialProb_zero_of_ne`: the normalized frequency distribution
  $\tilde{P}^{(N)}(\hat{\nu})$, its rescaled master recursion, and the Dirac-$\delta$ off-prior
  concentration limit $P^{(N)}(\nu^{(N)}) \to 0$ for $\hat{\nu} \neq p$.
* `countingGeneratingFn_zero`, `countingGeneratingFn_succ_partitionFn`,
  `countingGeneratingFn_eq_partitionFn_pow`, `countingGeneratingFn_succ`,
  `countingGeneratingFn_eq_exp_neg_mul_freeEnergy`: the probability generating function
  $W^{(N)}(\mu) = \sum_{\nu \in \Delta_N} P^{(N)}(\nu) e^{-\mu \cdot \nu}$ and its exponential
  scaling $W^{(N)}(\mu) = e^{-N \Psi(\mu)}$.
* `tendsto_one_div_mul_log_multinomialProb`, `tendsto_multinomialProb_ratio_zero_of_gt`: Stirling
  large-deviation convergence $\lim_{N \to \infty} \frac{1}{N} \ln P^{(N)}(\nu^{(N)}) =
  -\Phi(\hat{\nu})$ and exponential concentration around the minimum-entropy distribution.
* `dot_sub_freeEnergy_add_simplexNegEntropy_eq`, `freeEnergy_sub_dot_le_simplexNegEntropy`,
  `sInf_dot_sub_freeEnergy_eq_neg_simplexNegEntropy`: the inverse Legendre–Fenchel duality
  $\inf_{\mu} \{\mu \cdot \hat{\nu} - \Psi(\mu)\} = -\Phi(\hat{\nu})$.
* `sampleTernaryPrior`, `sampleEnergyObservable`, `ternary_gibbsEnsemble_nondegenerate`,
  `sampleHolographicObservables`, `isUnit_det_observableMatrix_sampleHolographicObservables`: a
  concrete non-uniform ternary model on `Fin 3` witnessing joint satisfiability, non-degeneracy
  of the Gibbs ensemble, contracted free energy, and full-rank holographic observables.

## Source correspondence

* `main.tex` Appendix: Eq. (A1) (`\label{e1}`, lines 306–310), unnumbered display after Eq. (A1)
  (lines 313–316), Eq. (A2) and Dirac-$\delta$ limit (lines 318–323), Eq. (A3) (`\label{e-func}`)
  and ratio asymptotics (lines 324–331), Eqs. (A4)–(A5) (`\label{gf}`, lines 334–354), and
  Eq. (A6) (lines 356–374).

## Formalization notes

* In Appendix Eq. (A6) of `arXiv:2209.14337v1` (lines 357–371), the final line writes
  $-\sum_{i=0}^n \nu_i \ln(\hat{\nu}_i / p_i)$ with unnormalized $\nu_i$ outside the logarithm
  alongside normalized $\hat{\nu}_i = \nu_i / N$ inside; here
  `sInf_dot_sub_freeEnergy_eq_neg_simplexNegEntropy` states the exact normalized identity on
  $\hat{\nu} \in \mathscr{M}_n$. See `Papers/arxiv_2209_14337/README.md` (`## Formalization Notes`).
-/

public section

open Finset Filter Real
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2209_14337

/-! ### Master counting recursion and multinomial solution -/

private lemma sum_update_apply {n : ℕ} (ν : Fin (n + 1) → ℕ) (k : Fin (n + 1)) (c : ℕ) :
    ∑ i : Fin (n + 1), Function.update ν k c i + ν k = ∑ i : Fin (n + 1), ν i + c := by
  have h1 := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ k)
  have h2 := Finset.add_sum_erase Finset.univ (Function.update ν k c) (Finset.mem_univ k)
  have herase : ∑ i ∈ Finset.univ.erase k, Function.update ν k c i =
      ∑ i ∈ Finset.univ.erase k, ν i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  rw [Function.update_self, herase] at h2; omega

private lemma prod_factorial_eq_mul_update {n : ℕ} (ν : Fin (n + 1) → ℕ)
    {k : Fin (n + 1)} (hk : 0 < ν k) :
    ∏ i : Fin (n + 1), (ν i)! =
      ν k * ∏ i : Fin (n + 1), (Function.update ν k (ν k - 1) i)! := by
  have h1 := Finset.mul_prod_erase Finset.univ (fun i ↦ (ν i)!) (Finset.mem_univ k)
  have h2 := Finset.mul_prod_erase Finset.univ
    (fun i ↦ (Function.update ν k (ν k - 1) i)!) (Finset.mem_univ k)
  have herase : ∏ i ∈ Finset.univ.erase k, (Function.update ν k (ν k - 1) i)! =
      ∏ i ∈ Finset.univ.erase k, (ν i)! :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Function.update_self, herase] at h2
  rw [← h1, ← h2, ← mul_assoc, Nat.mul_factorial_pred hk.ne']

private lemma nat_multinomial_mul_apply {n N : ℕ} {ν : Fin (n + 1) → ℕ}
    (hsum : ∑ i : Fin (n + 1), ν i = N + 1) {k : Fin (n + 1)} (hk : 0 < ν k) :
    Nat.multinomial Finset.univ ν * ν k =
      (N + 1) * Nat.multinomial Finset.univ (Function.update ν k (ν k - 1)) := by
  have hsum' : ∑ i : Fin (n + 1), Function.update ν k (ν k - 1) i = N := by
    have := sum_update_apply ν k (ν k - 1); omega
  set ν' := Function.update ν k (ν k - 1)
  have hprod_pos : 0 < ∏ i : Fin (n + 1), (ν' i)! :=
    Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
  refine Nat.mul_left_cancel hprod_pos ?_
  calc
    (∏ i : Fin (n + 1), (ν' i)!) * (Nat.multinomial Finset.univ ν * ν k)
      = (ν k * ∏ i : Fin (n + 1), (ν' i)!) * Nat.multinomial Finset.univ ν := by ring
    _ = (∑ i : Fin (n + 1), ν i)! := by
      rw [← prod_factorial_eq_mul_update ν hk, Nat.multinomial_spec Finset.univ ν]
    _ = (N + 1) * ((∏ i : Fin (n + 1), (ν' i)!) * Nat.multinomial Finset.univ ν') := by
      rw [hsum, Nat.factorial_succ, Nat.multinomial_spec Finset.univ ν', hsum']
    _ = (∏ i : Fin (n + 1), (ν' i)!) * ((N + 1) * Nat.multinomial Finset.univ ν') := by ring

private lemma prod_weights_pow_eq_mul_update {n : ℕ} (p : ProbSimplex n)
    (ν : Fin (n + 1) → ℕ) {k : Fin (n + 1)} (hk : 0 < ν k) :
    ∏ i : Fin (n + 1), p.weights i ^ ν i =
      p.weights k * ∏ i : Fin (n + 1), p.weights i ^ Function.update ν k (ν k - 1) i := by
  have h1 := Finset.mul_prod_erase Finset.univ (fun i ↦ p.weights i ^ ν i) (Finset.mem_univ k)
  have h2 := Finset.mul_prod_erase Finset.univ
    (fun i ↦ p.weights i ^ Function.update ν k (ν k - 1) i) (Finset.mem_univ k)
  have herase : ∏ i ∈ Finset.univ.erase k, p.weights i ^ Function.update ν k (ν k - 1) i =
      ∏ i ∈ Finset.univ.erase k, p.weights i ^ ν i :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Function.update_self, herase] at h2
  have hpow : p.weights k ^ ν k = p.weights k * p.weights k ^ (ν k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [← h1, ← h2, hpow, mul_assoc]

/-- Base case of the multinomial counting distribution: $P^{(0)}(0) = 1$. -/
@[simp]
theorem multinomialProb_zero {n : ℕ} (p : ProbSimplex n) :
    multinomialProb p 0 (fun _ ↦ 0) = 1 := by
  rw [multinomialProb_of_sum_eq p (by simp)]; simp [Nat.multinomial]

/-- Master counting recursion on the growing simplex $\Delta_N$ (Appendix Eq. `\label{e1}`):
$P^{(N+1)}(\nu) = \sum_{k=0}^n p_k P^{(N)}(\nu - \delta_k)$ for $\nu \in \Delta_{N+1}$. -/
theorem multinomialProb_master_recursion {n : ℕ} (p : ProbSimplex n) (N : ℕ)
    {ν : Fin (n + 1) → ℕ} (hsum : ∑ i : Fin (n + 1), ν i = N + 1) :
    multinomialProb p (N + 1) ν =
      ∑ k : Fin (n + 1),
        p.weights k *
          (if 0 < ν k then multinomialProb p N (Function.update ν k (ν k - 1)) else 0) := by
  have hterm : ∀ k : Fin (n + 1),
      ((N + 1 : ℕ) : ℝ) *
        (p.weights k *
          (if 0 < ν k then multinomialProb p N (Function.update ν k (ν k - 1)) else 0)) =
        (ν k : ℝ) * multinomialProb p (N + 1) ν := by
    intro k; split_ifs with hk
    · have hsum' : ∑ i : Fin (n + 1), Function.update ν k (ν k - 1) i = N := by
        have := sum_update_apply ν k (ν k - 1); omega
      rw [multinomialProb_of_sum_eq p hsum', multinomialProb_of_sum_eq p hsum]
      have hnat : (((N +
        1) * Nat.multinomial Finset.univ (Function.update ν k (ν k - 1)) : ℕ) : ℝ) =
          ((Nat.multinomial Finset.univ ν * ν k : ℕ) : ℝ) := by
        exact_mod_cast (nat_multinomial_mul_apply hsum hk).symm
      calc
        ((N + 1 : ℕ) : ℝ) * (p.weights k *
            ((Nat.multinomial Finset.univ (Function.update ν k (ν k - 1)) : ℝ) *
              ∏ i : Fin (n + 1), p.weights i ^ Function.update ν k (ν k - 1) i))
          = (((N + 1) * Nat.multinomial Finset.univ (Function.update ν k (ν k - 1)) : ℕ) : ℝ) *
              (p.weights k * ∏ i : Fin (n + 1), p.weights i ^ Function.update ν k (ν k - 1) i) := by
            rw [Nat.cast_mul]; ring
        _ = (ν k : ℝ) *
              ((Nat.multinomial Finset.univ ν : ℝ) * ∏ i : Fin (n + 1), p.weights i ^ ν i) := by
            rw [hnat, ← prod_weights_pow_eq_mul_update p ν hk, Nat.cast_mul]; ring
    · simp [Nat.eq_zero_of_not_pos hk]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)) ?_
  rw [Finset.mul_sum]; simp_rw [hterm]; rw [← Finset.sum_mul]
  have hsumR : ∑ k : Fin (n + 1), (ν k : ℝ) = ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hsum
  rw [hsumR]

private lemma sum_countingSimplex_succ_shift {n N : ℕ} (k : Fin (n + 1))
    (f : (Fin (n + 1) → ℕ) → ℝ) :
    ∑ ν ∈ countingSimplex n (N + 1),
      (if 0 < ν k then f (Function.update ν k (ν k - 1)) else 0) =
      ∑ ν ∈ countingSimplex n N, f ν := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun ν _ ↦ Function.update ν k (ν k - 1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ν hν; rw [Finset.mem_filter, mem_countingSimplex_iff] at hν
    rw [mem_countingSimplex_iff]; have := sum_update_apply ν k (ν k - 1); omega
  · intro ν₁ hν₁ ν₂ hν₂ heq; rw [Finset.mem_filter] at hν₁ hν₂; ext i
    by_cases hik : i = k
    · subst hik; have h12 := congrFun heq i; simp only [Function.update_self] at h12; omega
    · have h12 := congrFun heq i; simpa [Function.update_of_ne hik] using h12
  · intro ν' hν'; rw [mem_countingSimplex_iff] at hν'
    refine ⟨Function.update ν' k (ν' k + 1), ?_, ?_⟩
    · rw [Finset.mem_filter, mem_countingSimplex_iff]
      have := sum_update_apply ν' k (ν' k + 1); exact ⟨by omega, by simp⟩
    · ext i; by_cases hik : i = k
      · subst hik; simp
      · simp [Function.update_of_ne hik]

private lemma countingSimplex_zero_eq_singleton (n : ℕ) :
    countingSimplex n 0 = {fun _ ↦ 0} := by
  ext ν; rw [mem_countingSimplex_iff, Finset.mem_singleton, Finset.sum_eq_zero_iff]
  exact ⟨fun h ↦ funext fun i ↦ h i (Finset.mem_univ i), fun h i _ ↦ by simp [h]⟩

/-- Total probability normalization on the counting simplex:
$\sum_{\nu \in \Delta_N} P^{(N)}(\nu) = 1$ for every $N \in \mathbb{N}$. -/
theorem sum_multinomialProb_eq_one {n : ℕ} (p : ProbSimplex n) (N : ℕ) :
    ∑ ν ∈ countingSimplex n N, multinomialProb p N ν = 1 := by
  induction N with
  | zero => rw [countingSimplex_zero_eq_singleton, Finset.sum_singleton, multinomialProb_zero]
  | succ N ih =>
    have hstep : ∑ ν ∈ countingSimplex n (N + 1), multinomialProb p (N + 1) ν =
        ∑ ν ∈ countingSimplex n (N + 1), ∑ k : Fin (n + 1), p.weights k *
          (if 0 < ν k then multinomialProb p N (Function.update ν k (ν k - 1)) else 0) :=
      Finset.sum_congr rfl fun ν hν ↦
        multinomialProb_master_recursion p N (mem_countingSimplex_iff.mp hν)
    rw [hstep, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_countingSimplex_succ_shift, ih, mul_one]
    exact p.total_of_fintype

/-! ### Frequency distribution $\tilde{P}^{(N)}(\hat{\nu})$ and rescaled recursion -/

/-- Frequency probability distribution $\tilde{P}^{(N)}(\hat{\nu})$ supported on rational
frequency vectors $\hat{\nu} = \nu / N$ with $\nu \in \Delta_N$ (Appendix lines 318–322). -/
noncomputable def freqProb {n : ℕ} (p : ProbSimplex n) (N : ℕ)
    (νhat : Fin (n + 1) → ℝ) : ℝ :=
  if N = 0 then
    if ∀ i : Fin (n + 1), νhat i = 0 then 1 else 0
  else
    if h : ∃ ν ∈ countingSimplex n N, ∀ i : Fin (n + 1), νhat i = (ν i : ℝ) / (N : ℝ) then
      multinomialProb p N (Classical.choose h)
    else
      0

/-- Evaluation of $\tilde{P}^{(N)}(\hat{\nu})$ on rational frequencies $\hat{\nu} = \nu / N$
with $\nu \in \Delta_N$ for $N \ge 1$. -/
theorem freqProb_eq_multinomialProb {n : ℕ} (p : ProbSimplex n) {N : ℕ} (hN : 1 ≤ N)
    {ν : Fin (n + 1) → ℕ} (hν : ν ∈ countingSimplex n N) :
    freqProb p N (fun i ↦ (ν i : ℝ) / (N : ℝ)) = multinomialProb p N ν := by
  have hN0 : N ≠ 0 := by omega
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hex : ∃ ν' ∈ countingSimplex n N,
      ∀ i : Fin (n + 1), (ν i : ℝ) / (N : ℝ) = (ν' i : ℝ) / (N : ℝ) := ⟨ν, hν, fun _ ↦ rfl⟩
  rw [freqProb, ite_eq_right_iff.mpr (fun h ↦ absurd h hN0), dite_eq_left hex]
  have hspec := (Classical.choose_spec hex).2
  have heq : Classical.choose hex = ν := by
    ext i
    have hi : ((Classical.choose hex i : ℝ)) / (N : ℝ) = (ν i : ℝ) / (N : ℝ) := (hspec i).symm
    exact Nat.cast_injective (mul_right_cancel₀ hNR ((div_eq_div_iff hNR hNR).mp hi))
  rw [heq]

private lemma freqProb_of_not_exists {n : ℕ} (p : ProbSimplex n) {N : ℕ} (hN : 1 ≤ N)
    {νhat : Fin (n + 1) → ℝ}
    (hnot : ¬ ∃ ν ∈ countingSimplex n N, ∀ i : Fin (n + 1), νhat i = (ν i : ℝ) / (N : ℝ)) :
    freqProb p N νhat = 0 := by
  have hN0 : N ≠ 0 := by omega
  rw [freqProb, ite_eq_right_iff.mpr (fun h ↦ absurd h hN0), dite_eq_right hnot]

/-- Master counting recursion in frequency coordinates (Appendix Eq. (A2)):
$\tilde{P}^{(N+1)}(\hat{\nu}) = \sum_{k=0}^n p_k \tilde{P}^{(N)}\!\left(\frac{N+1}{N}\hat{\nu} -
\frac{1}{N}\delta_k\right)$ for all $N \ge 1$ and $\hat{\nu} \in \mathbb{R}^{n+1}$. -/
theorem freqProb_master_recursion {n : ℕ} (p : ProbSimplex n) {N : ℕ} (hN : 1 ≤ N)
    (νhat : Fin (n + 1) → ℝ) :
    freqProb p (N + 1) νhat =
      ∑ k : Fin (n + 1), p.weights k *
        freqProb p N (fun i ↦
          ((N + 1 : ℝ) / (N : ℝ)) * νhat i - (if i = k then (1 : ℝ) / (N : ℝ) else 0)) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1R : (N + 1 : ℝ) ≠ 0 := by positivity
  let shift (k : Fin (n + 1)) : Fin (n + 1) → ℝ := fun i ↦
    ((N + 1 : ℝ) / (N : ℝ)) * νhat i - (if i = k then (1 : ℝ) / (N : ℝ) else 0)
  by_cases hex : ∃ ν ∈ countingSimplex n (N + 1),
      ∀ i : Fin (n + 1), νhat i = (ν i : ℝ) / ((N + 1 : ℕ) : ℝ)
  · rcases hex with ⟨ν, hν, hcoord⟩
    have hνhat : νhat = fun i ↦ (ν i : ℝ) / ((N + 1 : ℕ) : ℝ) := funext hcoord
    conv_lhs =>
      rw [hνhat, freqProb_eq_multinomialProb p (by omega : 1 ≤ N + 1) hν,
        multinomialProb_master_recursion p N (mem_countingSimplex_iff.mp hν)]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (p.weights k * ·) ?_
    split_ifs with hk
    · let ν' := Function.update ν k (ν k - 1)
      have hν' : ν' ∈ countingSimplex n N := by
        rw [mem_countingSimplex_iff]; dsimp [ν']
        have := sum_update_apply ν k (ν k - 1); have hsum := mem_countingSimplex_iff.mp hν; omega
      have hshift : shift k = fun i ↦ (ν' i : ℝ) / (N : ℝ) := by
        ext i; dsimp [shift, ν']; rw [hcoord i, Nat.cast_add_one]
        by_cases hik : i = k
        · subst hik
          simp only [Function.update_self, ↓reduceIte, Nat.cast_sub (Nat.succ_le_of_lt hk),
            Nat.cast_one]
          field_simp [hNR, hN1R]
        · simp only [Function.update_of_ne hik, hik, ↓reduceIte]; field_simp [hNR, hN1R]; ring
      change _ = freqProb p N (shift k); rw [hshift, freqProb_eq_multinomialProb p hN hν']
    · have hvk : ν k = 0 := Nat.eq_zero_of_not_pos hk
      symm; refine freqProb_of_not_exists p hN ?_
      rintro ⟨ν', _, hν'⟩
      have hk_eq := hν' k
      simp only [hcoord k, hvk, Nat.cast_zero, zero_div, mul_zero, zero_sub, ↓reduceIte] at hk_eq
      have hnonneg : 0 ≤ (ν' k : ℝ) / (N : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hneg : -(1 / (N : ℝ)) < 0 :=
        neg_lt_zero.mpr (one_div_pos.mpr (Nat.cast_pos.mpr (by omega)))
      linarith
  · rw [freqProb_of_not_exists p (by omega : 1 ≤ N + 1) hex]; symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hzero : freqProb p N (shift k) = 0 := by
      refine freqProb_of_not_exists p hN ?_
      rintro ⟨ν', hν', hshift⟩
      apply hex
      refine ⟨Function.update ν' k (ν' k + 1), ?_, fun i ↦ ?_⟩
      · rw [mem_countingSimplex_iff]
        have := sum_update_apply ν' k (ν' k + 1); have hsum' :=
          mem_countingSimplex_iff.mp hν'; omega
      · have hi := hshift i; dsimp [shift] at hi; rw [Nat.cast_add_one]
        by_cases hik : i = k
        · subst hik
          simp only [Function.update_self, Nat.cast_add, Nat.cast_one, ↓reduceIte] at hi ⊢
          have hmul : ((N : ℝ) + 1) * νhat i - 1 = (ν' i : ℝ) := by
            have := congrArg (· * (N : ℝ)) hi; field_simp [hNR] at this; linarith
          exact (eq_div_iff hN1R).mpr (by linarith)
        · simp only [Function.update_of_ne hik, hik, ↓reduceIte, sub_zero] at hi ⊢
          have hmul : ((N : ℝ) + 1) * νhat i = (ν' i : ℝ) := by
            have := congrArg (· * (N : ℝ)) hi; field_simp [hNR] at this; linarith
          exact (eq_div_iff hN1R).mpr (by linarith)
    change p.weights k * freqProb p N (shift k) = 0; rw [hzero, mul_zero]

/-! ### Probability generating function $W^{(N)}(\mu)$ and multiplicative recursion -/

/-- Base value of the counting generating function: $W^{(0)}(\mu) = 1$. -/
@[simp]
theorem countingGeneratingFn_zero {n : ℕ} (p : ProbSimplex n) (μ : Fin (n + 1) → ℝ) :
    countingGeneratingFn p 0 μ = 1 := by
  rw [countingGeneratingFn_def, countingSimplex_zero_eq_singleton, Finset.sum_singleton,
    multinomialProb_zero]; simp

/-- One-step multiplicative recursion for the probability generating function:
$W^{(N+1)}(\mu) = W^{(N)}(\mu) Z(\mu)$. -/
theorem countingGeneratingFn_succ_partitionFn {n : ℕ} (p : ProbSimplex n) (N : ℕ)
    (μ : Fin (n + 1) → ℝ) :
    countingGeneratingFn p (N + 1) μ = countingGeneratingFn p N μ * partitionFn p μ := by
  rw [countingGeneratingFn_def]
  have hexpand : ∀ ν ∈ countingSimplex n (N + 1),
      multinomialProb p (N + 1) ν * Real.exp (-∑ i : Fin (n + 1), μ i * (ν i : ℝ)) =
        ∑ k : Fin (n + 1), (p.weights k * Real.exp (-μ k)) *
          (if 0 < ν k then
            multinomialProb p N (Function.update ν k (ν k - 1)) *
              Real.exp (-∑ i : Fin (n + 1),
                μ i * ((Function.update ν k (ν k - 1) i : ℕ) : ℝ))
          else 0) := by
    intro ν hν
    rw [multinomialProb_master_recursion p N (mem_countingSimplex_iff.mp hν), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · have hdot : ∑ i : Fin (n + 1), μ i * (ν i : ℝ) =
          μ k + ∑ i : Fin (n + 1), μ i * ((Function.update ν k (ν k - 1) i : ℕ) : ℝ) := by
        have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ μ i * (ν i : ℝ)) (Finset.mem_univ k)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun i ↦ μ i * ((Function.update ν k (ν k - 1) i : ℕ) : ℝ)) (Finset.mem_univ k)
        have herase : ∑ i ∈ Finset.univ.erase k,
            μ i * ((Function.update ν k (ν k - 1) i : ℕ) : ℝ) =
            ∑ i ∈ Finset.univ.erase k, μ i * (ν i : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [Function.update_self, Nat.cast_sub (Nat.succ_le_of_lt hk), Nat.cast_one,
          herase] at h2; linarith
      rw [hdot, neg_add, Real.exp_add]; ring
    · simp
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (by rw [← Finset.sum_mul, ← partitionFn_def, mul_comm])
  rw [← Finset.mul_sum, sum_countingSimplex_succ_shift k
    (fun ν ↦ multinomialProb p N ν * Real.exp (-∑ i : Fin (n + 1), μ i * (ν i : ℝ))),
    ← countingGeneratingFn_def]

/-- Closed-form power representation of the generating function:
$W^{(N)}(\mu) = Z(\mu)^N$ for every prior $p \in \mathscr{M}_n$. -/
theorem countingGeneratingFn_eq_partitionFn_pow {n : ℕ} (p : ProbSimplex n) (N : ℕ)
    (μ : Fin (n + 1) → ℝ) :
    countingGeneratingFn p N μ = (partitionFn p μ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [countingGeneratingFn_succ_partitionFn, ih, pow_succ]

/-- Free-energy recursion for the probability generating function (Appendix Eq. (A5)):
$W^{(N+1)}(\mu) = W^{(N)}(\mu) e^{-\Psi(\mu)}$ for an interior prior. -/
theorem countingGeneratingFn_succ {n : ℕ} {p : ProbSimplex n} (hp : IsInteriorPrior p)
    (N : ℕ) (μ : Fin (n + 1) → ℝ) :
    countingGeneratingFn p (N + 1) μ = countingGeneratingFn p N μ * Real.exp (-freeEnergy p μ) := by
  rw [countingGeneratingFn_succ_partitionFn, freeEnergy_def, neg_neg,
    Real.exp_log (partitionFn_pos hp μ)]

/-- Exponential free-energy law for the counting generating function (Appendix Eq. (A5)):
$W^{(N)}(\mu) = e^{-N \Psi(\mu)}$ for all finite $N \in \mathbb{N}$ and interior prior $p$. -/
theorem countingGeneratingFn_eq_exp_neg_mul_freeEnergy {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (N : ℕ) (μ : Fin (n + 1) → ℝ) :
    countingGeneratingFn p N μ = Real.exp (-(N : ℝ) * freeEnergy p μ) := by
  rw [countingGeneratingFn_eq_partitionFn_pow, freeEnergy_def, neg_mul_neg,
    Real.exp_nat_mul, Real.exp_log (partitionFn_pos hp μ)]

/-! ### Sanov / Stirling large-deviation limit for empirical frequencies -/

private lemma tendsto_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma neg_simplexNegEntropy_eq_sub_sum_log {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (νhat : ProbSimplex n) :
    -(∑ i : Fin (n + 1), νhat.weights i * Real.log (νhat.weights i)) +
      (∑ i : Fin (n + 1), νhat.weights i * Real.log (p.weights i)) =
        -simplexNegEntropy p νhat := by
  rw [simplexNegEntropy_eq_sum_log, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (νhat.weights_nonneg i) with h0 | hpos
  · rw [← h0]; simp
  · rw [Real.log_div hpos.ne' (hp i).ne']; ring

private noncomputable def stirlingRem (m : ℕ) : ℝ :=
  Real.log (m !) - ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ))

private lemma stirlingRem_of_pos {m : ℕ} (hm : 0 < m) :
    stirlingRem m = 1 / 2 * Real.log (2 * (m : ℝ)) + Real.log (Stirling.stirlingSeq m) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog : Real.log ((m : ℝ) / Real.exp 1) = Real.log (m : ℝ) - 1 := by
    rw [Real.log_div hmR.ne' (Real.exp_ne_zero 1), Real.log_exp]
  rw [stirlingRem, Stirling.log_stirlingSeq_formula m, hlog]; ring

private lemma stirlingRem_nonneg (m : ℕ) : 0 ≤ stirlingRem m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [stirlingRem]
  · rw [stirlingRem_of_pos (Nat.pos_of_ne_zero hm)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hm)
    have hpi : (1 : ℝ) ≤ √π := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    have hst : (1 : ℝ) ≤ Stirling.stirlingSeq m := hpi.trans (Stirling.sqrt_pi_le_stirlingSeq hm)
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (m : ℝ)), Real.log_nonneg hst]

private lemma stirlingRem_le_bound {m N : ℕ} (hN : 1 ≤ N) (hmN : m ≤ N) :
    stirlingRem m ≤ 1 / 2 * Real.log (2 * (N : ℝ)) + Real.log (Stirling.stirlingSeq 1) := by
  have hNR : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hlogN : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hpi : (1 : ℝ) ≤ √π := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have hst1 : (1 : ℝ) ≤ Stirling.stirlingSeq 1 :=
    hpi.trans (Stirling.sqrt_pi_le_stirlingSeq one_ne_zero)
  have hlogst1 : 0 ≤ Real.log (Stirling.stirlingSeq 1) := Real.log_nonneg hst1
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [stirlingRem, Nat.factorial_zero, Nat.cast_one, Real.log_one, Nat.cast_zero,
      zero_mul, sub_self]; linarith
  · rw [stirlingRem_of_pos (Nat.pos_of_ne_zero hm)]
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hmle : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hmN
    have hlogm : Real.log (2 * (m : ℝ)) ≤ Real.log (2 * (N : ℝ)) :=
      (Real.log_le_log_iff (by linarith) (by linarith)).mpr (by linarith)
    have hanti : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 := by
      simpa [Function.comp_apply, Nat.sub_add_cancel hm1] using
        Stirling.stirlingSeq'_antitone (Nat.zero_le (m - 1))
    have hstpos : 0 < Stirling.stirlingSeq m := by
      simpa [Nat.sub_add_cancel hm1] using Stirling.stirlingSeq'_pos (m - 1)
    linarith [Real.log_le_log hstpos hanti]

private lemma tendsto_log_two_mul_div_atTop :
    Tendsto (fun N : ℕ ↦ Real.log (2 * (N : ℝ)) / (N : ℝ)) atTop (nhds 0) := by
  have hy : Tendsto (fun N : ℕ ↦ Real.log (2 * (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Tendsto.const_mul_atTop (zero_lt_two : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
  have hratio : Tendsto (fun N : ℕ ↦ (Real.exp (Real.log (2 * (N : ℝ))) /
      Real.log (2 * (N : ℝ)) ^ 1)⁻¹) atTop (nhds 0) :=
    ((Real.tendsto_exp_div_pow_atTop 1).comp hy).inv_tendsto_atTop
  have hmul := tendsto_const_nhds (x := (2 : ℝ)).mul hratio
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [Real.exp_log (by positivity), pow_one, inv_div]; field_simp [hNR.ne']

private lemma tendsto_stirlingRem_div_atTop {mSeq : ℕ → ℕ} (hm : ∀ N, mSeq N ≤ N) :
    Tendsto (fun N : ℕ ↦ stirlingRem (mSeq N) / (N : ℝ)) atTop (nhds 0) := by
  have hbound : Tendsto (fun N : ℕ ↦
      (1 / 2 * Real.log (2 * (N : ℝ)) + Real.log (Stirling.stirlingSeq 1)) / (N : ℝ))
      atTop (nhds 0) := by
    have hsum := (tendsto_const_nhds (x := (1 / 2 : ℝ)).mul tendsto_log_two_mul_div_atTop).add
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log (Stirling.stirlingSeq 1)))
    rw [mul_zero, zero_add] at hsum; exact hsum.congr fun N ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N _
    exact div_nonneg (stirlingRem_nonneg (mSeq N)) (Nat.cast_nonneg N)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact div_le_div_of_nonneg_right (stirlingRem_le_bound hN (hm N)) (Nat.cast_nonneg N)

private lemma multinomialProb_pos_of_interior {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {N : ℕ} {ν : Fin (n + 1) → ℕ}
    (hsum : ∑ i : Fin (n + 1), ν i = N) :
    0 < multinomialProb p N ν := by
  rw [multinomialProb_of_sum_eq p hsum]
  exact mul_pos (Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ ν))
    (Finset.prod_pos fun i _ ↦ pow_pos (hp i) _)

private lemma one_div_mul_log_multinomialProb_eq {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {N : ℕ} (hN : 1 ≤ N) {ν : Fin (n + 1) → ℕ}
    (hsum : ∑ i : Fin (n + 1), ν i = N) :
    (1 / (N : ℝ)) * Real.log (multinomialProb p N ν) =
      stirlingRem N / (N : ℝ) -
        ∑ i : Fin (n + 1), stirlingRem (ν i) / (N : ℝ) -
        ∑ i : Fin (n + 1), ((ν i : ℝ) / (N : ℝ)) * Real.log ((ν i : ℝ) / (N : ℝ)) +
        ∑ i : Fin (n + 1), ((ν i : ℝ) / (N : ℝ)) * Real.log (p.weights i) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hspec : ((∏ i : Fin (n + 1), (ν i)!) * Nat.multinomial Finset.univ ν : ℝ) = (N ! : ℝ) := by
    have hnat := Nat.multinomial_spec Finset.univ ν; rw [hsum] at hnat; exact_mod_cast hnat
  have hprod_ne : (∏ i : Fin (n + 1), ((ν i)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmult_ne : (Nat.multinomial Finset.univ ν : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos Finset.univ ν).ne'
  have hlog_spec : Real.log (N ! : ℝ) =
      (∑ i : Fin (n + 1), Real.log ((ν i)! : ℝ)) +
        Real.log (Nat.multinomial Finset.univ ν : ℝ) := by
    rw [← hspec]; push_cast
    rw [Real.log_mul hprod_ne hmult_ne,
      Real.log_prod fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  have hlog_prob : Real.log (multinomialProb p N ν) =
      Real.log (Nat.multinomial Finset.univ ν : ℝ) +
        ∑ i : Fin (n + 1), (ν i : ℝ) * Real.log (p.weights i) := by
    rw [multinomialProb_of_sum_eq p hsum, Real.log_mul hmult_ne
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (pow_pos (hp i) _).ne'),
      Real.log_prod fun i _ ↦ (pow_pos (hp i) _).ne']; simp [Real.log_pow]
  have hcoord : ∀ i : Fin (n + 1), (ν i : ℝ) * Real.log (ν i : ℝ) =
      (ν i : ℝ) * Real.log (N : ℝ) +
        (N : ℝ) * (((ν i : ℝ) / (N : ℝ)) * Real.log ((ν i : ℝ) / (N : ℝ))) := fun i ↦ by
    rcases eq_or_ne (ν i) 0 with h0 | hne
    · simp [h0]
    · have hvi : (0 : ℝ) < (ν i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
      rw [Real.log_div hvi.ne' hNR.ne']; field_simp [hNR.ne']; ring
  have hsum_cast : ∑ i : Fin (n + 1), (ν i : ℝ) = (N : ℝ) := by exact_mod_cast hsum
  have hsum_coord : ∑ i : Fin (n + 1), (ν i : ℝ) * Real.log (ν i : ℝ) =
      (N : ℝ) * Real.log (N : ℝ) +
        (N : ℝ) * ∑ i : Fin (n + 1), ((ν i : ℝ) / (N : ℝ)) * Real.log ((ν i : ℝ) / (N : ℝ)) := by
    simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_cast]
  have hmain : Real.log (multinomialProb p N ν) =
      stirlingRem N - ∑ i : Fin (n + 1), stirlingRem (ν i) -
        (N : ℝ) * ∑ i : Fin (n + 1), ((ν i : ℝ) / (N : ℝ)) * Real.log ((ν i : ℝ) / (N : ℝ)) +
        ∑ i : Fin (n + 1), (ν i : ℝ) * Real.log (p.weights i) := by
    simp only [stirlingRem, Finset.sum_sub_distrib, hsum_coord, hsum_cast]
    linarith [hlog_spec, hlog_prob]
  rw [hmain]; simp only [mul_add, mul_sub, Finset.mul_sum]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· - ·) (congr_arg₂ (· - ·) (by ring)
    (Finset.sum_congr rfl fun i _ ↦ by ring))
    (Finset.sum_congr rfl fun i _ ↦ by field_simp [hNR.ne']))
    (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Sanov / Stirling large-deviation limit for empirical frequencies
(Appendix Eq. `\label{e-func}`): if $\nu^{(N)} \in \Delta_N$ satisfies
$\nu^{(N)} / N \to \hat{\nu} \in \mathscr{M}_n$, then
$\lim_{N \to \infty} \frac{1}{N} \ln P^{(N)}(\nu^{(N)}) = -\Phi(\hat{\nu})$. -/
theorem tendsto_one_div_mul_log_multinomialProb {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (νhat : ProbSimplex n) {νSeq : ℕ → Fin (n + 1) → ℕ}
    (hsum : ∀ N, ∑ i : Fin (n + 1), νSeq N i = N)
    (hlim : ∀ i : Fin (n + 1),
      Tendsto (fun N : ℕ ↦ (νSeq N i : ℝ) / (N : ℝ)) atTop (nhds (νhat.weights i))) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log (multinomialProb p N (νSeq N)))
      atTop (nhds (-simplexNegEntropy p νhat)) := by
  have ht1 := tendsto_stirlingRem_div_atTop (mSeq := id) (fun _ ↦ le_rfl)
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ i : Fin (n + 1), stirlingRem (νSeq N i) / (N : ℝ))
      atTop (nhds 0) := by
    simpa using tendsto_finset_sum Finset.univ fun i _ ↦
      tendsto_stirlingRem_div_atTop (mSeq := fun N ↦ νSeq N i) fun N ↦
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (hsum N).le
  have ht3 := tendsto_finset_sum Finset.univ fun i _ ↦
    (Real.continuous_mul_log.continuousAt).tendsto.comp (hlim i)
  have ht4 := tendsto_finset_sum Finset.univ fun i _ ↦
    (hlim i).mul (tendsto_const_nhds (x := Real.log (p.weights i)))
  have hcomb := ((ht1.sub ht2).sub ht3).add ht4
  rw [zero_sub, neg_zero, zero_sub, neg_simplexNegEntropy_eq_sub_sum_log hp νhat] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (one_div_mul_log_multinomialProb_eq hp hN (hsum N)).symm

private lemma tendsto_exp_mul_atTop_nhds_zero {f : ℕ → ℝ} {δ : ℝ} (hδ : δ < 0)
    (hf : Tendsto f atTop (nhds δ)) :
    Tendsto (fun N : ℕ ↦ Real.exp ((N : ℝ) * f N)) atTop (nhds 0) := by
  have hev : ∀ᶠ N : ℕ in atTop, f N ≤ δ / 2 :=
    (hf.eventually (ge_mem_nhds (by linarith : δ < δ / 2))).mono fun _ h ↦ h
  refine Real.tendsto_exp_atBot.comp (tendsto_atBot_mono' atTop ?_
    (Tendsto.atTop_mul_neg (by linarith : δ / 2 < 0)
      tendsto_natCast_atTop_atTop tendsto_const_nhds))
  filter_upwards [hev] with N hN; exact mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg N)

/-- Asymptotic concentration / maximum entropy ratio limit (Appendix line 331):
if $\Phi(\hat{\nu}) > \Phi(\hat{\nu}')$, then $P^{(N)}(\nu^{(N)}) / P^{(N)}(\nu'^{(N)}) \to 0$
as $N \to \infty$. -/
theorem tendsto_multinomialProb_ratio_zero_of_gt {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {νhat νhat' : ProbSimplex n}
    (hgt : simplexNegEntropy p νhat' < simplexNegEntropy p νhat)
    {νSeq νSeq' : ℕ → Fin (n + 1) → ℕ}
    (hsum : ∀ N, ∑ i : Fin (n + 1), νSeq N i = N)
    (hsum' : ∀ N, ∑ i : Fin (n + 1), νSeq' N i = N)
    (hlim : ∀ i : Fin (n + 1),
      Tendsto (fun N : ℕ ↦ (νSeq N i : ℝ) / (N : ℝ)) atTop (nhds (νhat.weights i)))
    (hlim' : ∀ i : Fin (n + 1),
      Tendsto (fun N : ℕ ↦ (νSeq' N i : ℝ) / (N : ℝ)) atTop (nhds (νhat'.weights i))) :
    Tendsto (fun N : ℕ ↦ multinomialProb p N (νSeq N) / multinomialProb p N (νSeq' N))
      atTop (nhds 0) := by
  let d : ℕ → ℝ := fun N ↦ (1 / (N : ℝ)) * Real.log (multinomialProb p N (νSeq N)) -
    (1 / (N : ℝ)) * Real.log (multinomialProb p N (νSeq' N))
  let δ : ℝ := simplexNegEntropy p νhat' - simplexNegEntropy p νhat
  have hd : Tendsto d atTop (nhds δ) := by
    have hdiff := (tendsto_one_div_mul_log_multinomialProb hp νhat hsum hlim).sub
      (tendsto_one_div_mul_log_multinomialProb hp νhat' hsum' hlim')
    have hlim_eq : -simplexNegEntropy p νhat - -simplexNegEntropy p νhat' = δ := by dsimp [δ]; ring
    rwa [hlim_eq] at hdiff
  refine (tendsto_exp_mul_atTop_nhds_zero (sub_neg.mpr hgt) hd).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hp1 := multinomialProb_pos_of_interior hp (hsum N)
  have hp2 := multinomialProb_pos_of_interior hp (hsum' N)
  have harg : (N : ℝ) * d N =
      Real.log (multinomialProb p N (νSeq N) / multinomialProb p N (νSeq' N)) := by
    dsimp [d]; rw [Real.log_div hp1.ne' hp2.ne']; field_simp [hNR.ne']
  rw [harg, Real.exp_log (div_pos hp1 hp2)]

/-- Dirac-$\delta$ off-prior concentration limit (Appendix line 323): for an interior prior $p$
and any empirical frequency $\hat{\nu} \in \mathscr{M}_n$ with $\hat{\nu} \neq p$, the multinomial
probability $P^{(N)}(\nu^{(N)}) \to 0$ exponentially fast whenever $\nu^{(N)} / N \to \hat{\nu}$. -/
theorem tendsto_multinomialProb_zero_of_ne {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {νhat : ProbSimplex n} (hne : νhat ≠ p)
    {νSeq : ℕ → Fin (n + 1) → ℕ}
    (hsum : ∀ N, ∑ i : Fin (n + 1), νSeq N i = N)
    (hlim : ∀ i : Fin (n + 1),
      Tendsto (fun N : ℕ ↦ (νSeq N i : ℝ) / (N : ℝ)) atTop (nhds (νhat.weights i))) :
    Tendsto (fun N : ℕ ↦ multinomialProb p N (νSeq N)) atTop (nhds 0) := by
  have hent_pos : 0 < simplexNegEntropy p νhat :=
    lt_of_le_of_ne (simplexNegEntropy_nonneg hp νhat)
      (Ne.symm ((simplexNegEntropy_eq_zero_iff hp νhat).not.mpr hne))
  have hexp := tendsto_exp_mul_atTop_nhds_zero (neg_lt_zero.mpr hent_pos)
    (tendsto_one_div_mul_log_multinomialProb hp νhat hsum hlim)
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcancel : (N : ℝ) * ((1 / (N : ℝ)) * Real.log (multinomialProb p N (νSeq N))) =
      Real.log (multinomialProb p N (νSeq N)) := by field_simp [hNR.ne']
  rw [hcancel, Real.exp_log (multinomialProb_pos_of_interior hp (hsum N))]

/-! ### Inverse Legendre–Fenchel transform of $\Psi(\mu)$ -/

/-- Exact KL-divergence excess identity for the inverse Legendre–Fenchel functional:
$(\mu \cdot \hat{\nu} - \Psi(\mu)) + \Phi(\hat{\nu}) = D_{\mathrm{KL}}(\hat{\nu} \,\|\,
\hat{\nu}^*(\mu))$. -/
theorem dot_sub_freeEnergy_add_simplexNegEntropy_eq {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (νhat : ProbSimplex n) (μ : Fin (n + 1) → ℝ) :
    (∑ i : Fin (n + 1), μ i * νhat.weights i) - freeEnergy p μ + simplexNegEntropy p νhat =
      simplexNegEntropy (gibbsOptimizer hp μ) νhat := by
  rw [freeEnergy_def, sub_neg_eq_add, simplexNegEntropy_eq_sum_log, simplexNegEntropy_eq_sum_log]
  have hZ : Real.log (partitionFn p μ) =
      ∑ i : Fin (n + 1), νhat.weights i * Real.log (partitionFn p μ) := by
    rw [← Finset.sum_mul, νhat.total_of_fintype, one_mul]
  rw [hZ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (νhat.weights_nonneg i) with h0 | hpos
  · rw [← h0]; simp
  · rw [gibbsOptimizer_weights]
    have hZpos := partitionFn_pos hp μ
    rw [Real.log_div hpos.ne' (hp i).ne',
      Real.log_div hpos.ne' (div_pos (mul_pos (hp i) (Real.exp_pos _)) hZpos).ne',
      Real.log_div (mul_pos (hp i) (Real.exp_pos _)).ne' hZpos.ne',
      Real.log_mul (hp i).ne' (Real.exp_ne_zero _), Real.log_exp]; ring

/-- Weak Fenchel–Young inequality for the inverse Legendre–Fenchel transform of $\Psi(\mu)$:
$-\Phi(\hat{\nu}) \le \mu \cdot \hat{\nu} - \Psi(\mu)$ for every $\mu \in \mathbb{R}^{n+1}$. -/
theorem freeEnergy_sub_dot_le_simplexNegEntropy {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (νhat : ProbSimplex n) (μ : Fin (n + 1) → ℝ) :
    -simplexNegEntropy p νhat ≤ (∑ i : Fin (n + 1), μ i * νhat.weights i) - freeEnergy p μ := by
  have hkl := simplexNegEntropy_nonneg (gibbsOptimizer_weights_pos hp μ) νhat
  linarith [dot_sub_freeEnergy_add_simplexNegEntropy_eq hp νhat μ]

/-- Exact attainment of the inverse Legendre–Fenchel infimum at
$\mu^*_i = -\ln(\hat{\nu}_i / p_i)$ for an interior target distribution $\hat{\nu}$. -/
theorem dot_sub_freeEnergy_eq_neg_simplexNegEntropy_of_pos {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) {νhat : ProbSimplex n}
    (hν : ∀ i : Fin (n + 1), 0 < νhat.weights i) :
    (∑ i : Fin (n + 1), (-Real.log (νhat.weights i / p.weights i)) * νhat.weights i) -
        freeEnergy p (fun i ↦ -Real.log (νhat.weights i / p.weights i)) =
      -simplexNegEntropy p νhat := by
  let μStar : Fin (n + 1) → ℝ := fun i ↦ -Real.log (νhat.weights i / p.weights i)
  have hcoord : ∀ i : Fin (n + 1), p.weights i * Real.exp (-μStar i) = νhat.weights i := fun i ↦ by
    dsimp [μStar]; rw [neg_neg, Real.exp_log (div_pos (hν i) (hp i)), mul_div_cancel₀ _ (hp i).ne']
  have hZ : partitionFn p μStar = 1 := by
    rw [partitionFn_def]; simp_rw [hcoord]; exact νhat.total_of_fintype
  have hopt : gibbsOptimizer hp μStar = νhat := by
    ext i; rw [gibbsOptimizer_weights, hZ, div_one, hcoord]
  have hid := dot_sub_freeEnergy_add_simplexNegEntropy_eq hp νhat μStar
  rw [hopt, simplexNegEntropy_self] at hid; linarith

/-- Inverse Legendre–Fenchel transform of the free energy $\Psi(\mu)$ (Appendix Eq. (A6)):
$\inf_{\mu \in \mathbb{R}^{n+1}} \{\mu \cdot \hat{\nu} - \Psi(\mu)\} = -\Phi(\hat{\nu})$
for every interior prior $p$ and probability distribution $\hat{\nu} \in \mathscr{M}_n$. -/
theorem sInf_dot_sub_freeEnergy_eq_neg_simplexNegEntropy {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (νhat : ProbSimplex n) :
    sInf (Set.range fun μ : Fin (n + 1) → ℝ ↦
      (∑ i : Fin (n + 1), μ i * νhat.weights i) - freeEnergy p μ) =
      -simplexNegEntropy p νhat := by
  set S := Set.range fun μ : Fin (n + 1) → ℝ ↦
    (∑ i : Fin (n + 1), μ i * νhat.weights i) - freeEnergy p μ
  have hbdd : BddBelow S := ⟨-simplexNegEntropy p νhat, fun _ ⟨μ, hμ⟩ ↦
    hμ ▸ freeEnergy_sub_dot_le_simplexNegEntropy hp νhat μ⟩
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) fun _ ⟨μ, hμ⟩ ↦
    hμ ▸ freeEnergy_sub_dot_le_simplexNegEntropy hp νhat μ)
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let μSeq : ℕ → Fin (n + 1) → ℝ := fun k i ↦ -Real.log ((νhat.weights i + ε k) / p.weights i)
  let valSeq : ℕ → ℝ := fun k ↦
    (∑ i : Fin (n + 1), μSeq k i * νhat.weights i) - freeEnergy p (μSeq k)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by positivity
  have hε_lim : Tendsto ε atTop (nhds 0) := by
    simpa [ε] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hval_eq : ∀ k : ℕ, valSeq k = Real.log (1 + ((n + 1 : ℕ) : ℝ) * ε k) -
      (∑ i : Fin (n + 1), νhat.weights i * Real.log (νhat.weights i + ε k)) +
      (∑ i : Fin (n + 1), νhat.weights i * Real.log (p.weights i)) := by
    intro k
    have hterm : ∀ i : Fin (n + 1), p.weights i * Real.exp (-μSeq k i) = νhat.weights i + ε k :=
      fun i ↦ by
        have hpos := div_pos (add_pos_of_nonneg_of_pos (νhat.weights_nonneg i) (hε_pos k)) (hp i)
        dsimp [μSeq]; rw [neg_neg, Real.exp_log hpos, mul_div_cancel₀ _ (hp i).ne']
    have hZ : partitionFn p (μSeq k) = 1 + ((n + 1 : ℕ) : ℝ) * ε k := by
      rw [partitionFn_def]; simp_rw [hterm, Finset.sum_add_distrib, νhat.total_of_fintype,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcoord : ∀ i : Fin (n + 1), μSeq k i * νhat.weights i =
        -(νhat.weights i * Real.log (νhat.weights i + ε k)) +
          νhat.weights i * Real.log (p.weights i) := fun i ↦ by
      have hnum := add_pos_of_nonneg_of_pos (νhat.weights_nonneg i) (hε_pos k)
      dsimp [μSeq]; rw [Real.log_div hnum.ne' (hp i).ne']; ring
    dsimp [valSeq]; rw [freeEnergy_def, sub_neg_eq_add, hZ]
    simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
  have ht_log : Tendsto (fun k : ℕ ↦ Real.log (1 + ((n + 1 : ℕ) : ℝ) * ε k)) atTop (nhds 0) := by
    have harg : Tendsto (fun k : ℕ ↦ 1 + ((n + 1 : ℕ) : ℝ) * ε k) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := ((n + 1 : ℕ) : ℝ))).mul hε_lim)
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp harg
  have ht_sum : Tendsto (fun k : ℕ ↦
      ∑ i : Fin (n + 1), νhat.weights i * Real.log (νhat.weights i + ε k))
      atTop (nhds (∑ i : Fin (n + 1), νhat.weights i * Real.log (νhat.weights i))) := by
    refine tendsto_finset_sum Finset.univ fun i _ ↦ ?_
    rcases eq_or_lt_of_le (νhat.weights_nonneg i) with h0 | hpos
    · rw [← h0]; simp
    · refine tendsto_const_nhds.mul ((Real.continuousAt_log hpos.ne').tendsto.comp ?_)
      simpa using (tendsto_const_nhds (x := νhat.weights i)).add hε_lim
  have ht_val : Tendsto valSeq atTop (nhds (-simplexNegEntropy p νhat)) := by
    have hcomb := (ht_log.sub ht_sum).add
      (tendsto_const_nhds (x := ∑ i : Fin (n + 1), νhat.weights i * Real.log (p.weights i)))
    rw [zero_sub, neg_simplexNegEntropy_eq_sub_sum_log hp νhat] at hcomb
    exact hcomb.congr fun k ↦ (hval_eq k).symm
  exact ge_of_tendsto' ht_val fun k ↦ csInf_le hbdd ⟨μSeq k, rfl⟩

/-! ### Concrete non-vacuity witness on a non-uniform ternary system -/

private noncomputable def sampleTernaryCoords : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]

/-- A concrete non-uniform interior prior $p = (1/2, 1/3, 1/6) \in \mathscr{M}_2$ on the
three-state space `Fin 3`. -/
noncomputable def sampleTernaryPrior : ProbSimplex 2 :=
  mkProbSimplex sampleTernaryCoords
    (fun i ↦ by fin_cases i <;> simp [sampleTernaryCoords])
    (by simp [Fin.sum_univ_three, sampleTernaryCoords]; norm_num)

/-- Positivity of all coordinates of `sampleTernaryPrior`. -/
theorem isInteriorPrior_sampleTernaryPrior : IsInteriorPrior sampleTernaryPrior := by
  intro i; fin_cases i <;> simp [sampleTernaryPrior, sampleTernaryCoords]

/-- Non-uniformity of `sampleTernaryPrior`: all three prior probabilities are pairwise distinct. -/
theorem sampleTernaryPrior_nonuniform :
    sampleTernaryPrior.weights 0 ≠ sampleTernaryPrior.weights 1 ∧
      sampleTernaryPrior.weights 1 ≠ sampleTernaryPrior.weights 2 := by
  simp [sampleTernaryPrior, sampleTernaryCoords]

/-- Quadratic energy observable $g_0(i) = i^2$ on the three-state space `Fin 3`. -/
def sampleEnergyObservable : Fin 1 → Fin 3 → ℝ := fun _ i ↦ (i : ℝ) ^ 2

/-- Joint non-vacuity witness for the ternary statistical-counting and Gibbs ensemble model:
at inverse temperature $y'_0 = 1$, the Gibbs ensemble distribution lies on its feasible leaf,
differs strictly from the non-uniform prior, has strictly positive relative entropy
$\Phi(\nu^*(1)) > 0$, and has strictly positive contracted free energy $\psi(1) > 0$. -/
theorem ternary_gibbsEnsemble_nondegenerate :
    let y' : Fin 1 → ℝ := fun _ ↦ 1
    let νStar := gibbsEnsemble isInteriorPrior_sampleTernaryPrior sampleEnergyObservable y'
    νStar ∈ feasibleLeaf sampleEnergyObservable
        (observableExpectation sampleEnergyObservable νStar) ∧
      observableExpectation sampleEnergyObservable νStar ∈ feasibleMeans sampleEnergyObservable ∧
      νStar ≠ sampleTernaryPrior ∧
      0 < simplexNegEntropy sampleTernaryPrior νStar ∧
      0 < contractedFreeEnergy sampleTernaryPrior sampleEnergyObservable y' := by
  intro y' νStar
  have hp : ∀ i : Fin 3, sampleTernaryPrior.weights i = sampleTernaryCoords i := fun _ ↦ rfl
  have hne : νStar ≠ sampleTernaryPrior := by
    intro heq
    have h0 := congrArg (fun ν : ProbSimplex 2 ↦ ν.weights 0) heq
    have h2 := congrArg (fun ν : ProbSimplex 2 ↦ ν.weights 2) heq
    rw [gibbsEnsemble_weights, hp 0, Fin.sum_univ_one] at h0
    rw [gibbsEnsemble_weights, hp 2, Fin.sum_univ_one] at h2
    simp only [y', sampleTernaryCoords, Matrix.cons_val_zero, sampleEnergyObservable, Fin.val_zero,
      CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one,
      neg_zero, Real.exp_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.val_two, Nat.cast_ofNat] at h0 h2
    have hZpos :=
      ensemblePartitionFn_pos isInteriorPrior_sampleTernaryPrior sampleEnergyObservable y'
    have hZ1 : ensemblePartitionFn sampleTernaryPrior sampleEnergyObservable y' = 1 := by
      have hmul := (div_eq_iff hZpos.ne').mp h0; linarith
    rw [hZ1, div_one] at h2; norm_num at h2
  have hent : 0 < simplexNegEntropy sampleTernaryPrior νStar :=
    lt_of_le_of_ne (simplexNegEntropy_nonneg isInteriorPrior_sampleTernaryPrior νStar)
      (Ne.symm
        ((simplexNegEntropy_eq_zero_iff isInteriorPrior_sampleTernaryPrior νStar).not.mpr hne))
  have hfe : 0 < contractedFreeEnergy sampleTernaryPrior sampleEnergyObservable y' := by
    let μ : Fin 3 → ℝ := fun i ↦ (i : ℝ) ^ 2
    have hψ_pos : 0 < freeEnergy sampleTernaryPrior μ := by
      rw [freeEnergy_def, Left.neg_pos_iff]
      refine Real.log_neg (partitionFn_pos isInteriorPrior_sampleTernaryPrior μ) ?_
      rw [partitionFn_def, Fin.sum_univ_three]
      simp only [μ, hp, sampleTernaryCoords]; norm_num
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0),
        Real.exp_lt_one_iff.mpr (by norm_num : (-4 : ℝ) < 0)]
    refine lt_of_lt_of_le hψ_pos (le_csInf
      ⟨_, ⟨observableExpectation sampleEnergyObservable νStar, ⟨νStar, rfl⟩, rfl⟩⟩ ?_)
    rintro _ ⟨x', ⟨ν, hν⟩, rfl⟩
    have hsub : freeEnergy sampleTernaryPrior μ - (∑ j : Fin 1, x' j * y' j) ≤
        contractedNegEntropy sampleTernaryPrior sampleEnergyObservable x' := by
      rw [contractedNegEntropy_def]; refine le_csInf ⟨_, ⟨ν, hν, rfl⟩⟩ ?_
      rintro _ ⟨ν', hν', rfl⟩
      have hdot_eq : (∑ j : Fin 1, x' j * y' j) = ∑ i : Fin 3, μ i * ν'.weights i := by
        rw [Fin.sum_univ_one]
        have hx0 : x' 0 = observableExpectation sampleEnergyObservable ν' 0 := congrFun hν'.symm 0
        rw [hx0, observableExpectation_apply]; simp only [y', sampleEnergyObservable, μ, mul_one]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      linarith [freeEnergy_sub_dot_le_simplexNegEntropy isInteriorPrior_sampleTernaryPrior ν' μ]
    linarith
  exact ⟨rfl, ⟨νStar, rfl⟩, hne, hent, hfe⟩

/-- Full-rank holographic observable basis $g_0(i) = i$, $g_1(i) = i^2$ on the three-state space
`Fin 3`, yielding an invertible $3 \times 3$ Vandermonde observable matrix $\mathbf{G}_2$. -/
def sampleHolographicObservables : Fin 2 → Fin 3 → ℝ :=
  fun k i ↦ if k = 0 then (i : ℝ) else (i : ℝ) ^ 2

/-- Invertibility witness for the full-rank ternary holographic observable matrix $\mathbf{G}_2$
($\det \mathbf{G}_2 = 2 \ne 0$). -/
theorem isUnit_det_observableMatrix_sampleHolographicObservables :
    IsUnit (observableMatrix sampleHolographicObservables).det := by
  have h0 : ∀ i : Fin 3, observableMatrix sampleHolographicObservables i 0 = 1 := fun _ ↦ rfl
  have h1 : ∀ i : Fin 3, observableMatrix sampleHolographicObservables i 1 = (i : ℝ) := fun _ ↦ rfl
  have h2 : ∀ i : Fin 3, observableMatrix sampleHolographicObservables i 2 = (i : ℝ) ^ 2 :=
    fun _ ↦ rfl
  have hdet : (observableMatrix sampleHolographicObservables).det = 2 := by
    rw [Matrix.det_fin_three]; simp only [h0, h1, h2, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  rw [hdet]; exact Ne.isUnit (by norm_num : (2 : ℝ) ≠ 0)

end Papers.arxiv_2209_14337
