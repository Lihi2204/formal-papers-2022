module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Abbasi, Ebrahim Bedeer, "Deep
   Learning-based List Sphere Decoding for Faster-than-Nyquist (FTN) Signaling Detection",
   arXiv:2204.07569 (v1), https://arxiv.org/abs/2204.07569. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2204_07569.SystemModel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# A Priori and A Posteriori Log-Likelihood Ratios (LLRs) for FTN Signaling

This module formalizes the probabilistic log-likelihood ratio (LLR) model in Section II of
Sina Abbasi and Ebrahim Bedeer, *"Deep Learning-based List Sphere Decoding for Faster-than-Nyquist
(FTN) Signaling Detection"* (`arXiv:2204.07569v1`), under standard Lean axioms.

Given statistically independent binary phase-shift keying (BPSK) bits $x_0, \dots, x_{N-1}$ with
marginal probabilities $p_j = P(\mathrm{map}(x_j) = +1) \in (0, 1)$, a priori LLRs
$L_A(x_j) = \ln \frac{p_j}{1 - p_j}$, and conditional Gaussian observation likelihood
$$p(\bm{y} \mid \bm{x}) = \frac{\exp\left(-\frac{1}{2\sigma^2}
  \|\bm{y} - \bm{H}\bm{a}(\bm{x})\|^2\right)}{(2\pi\sigma^2)^N},$$
Bayes' theorem decomposes the exact a posteriori bit LLR $L_D(x_k \mid \bm{y})$ into $L_A(x_k)$
plus the log-ratio of likelihood-weighted sums over the positive and negative half-lattices
$\bm{\mathcal{X}}_{k,+1}$ and $\bm{\mathcal{X}}_{k,-1}$.

## Main declarations

* `Papers.arxiv_2204_07569.priorLLR`, `Papers.arxiv_2204_07569.priorLLR_half`: a priori
  bit log-likelihood ratio $L_A(x_j) = \ln \frac{p_j}{1 - p_j}$ and its vanishing for
  equiprobable bits ($p_j = 1/2$).
* `Papers.arxiv_2204_07569.bitPriorProb`, `Papers.arxiv_2204_07569.productBitPrior`,
  `Papers.arxiv_2204_07569.sum_productBitPrior_eq_one`,
  `Papers.arxiv_2204_07569.productBitPrior_of_mem_bpskSetPos`,
  `Papers.arxiv_2204_07569.productBitPrior_of_mem_bpskSetNeg`: independent bit-block prior
  distribution $P(\bm{x}) = \prod_{j=0}^{N-1} P(x_j)$ and its exponential factorizations over
  $\bm{\mathcal{X}}_{k,+1}$ and $\bm{\mathcal{X}}_{k,-1}$.
* `Papers.arxiv_2204_07569.conditionalLikelihood`,
  `Papers.arxiv_2204_07569.conditionalLikelihood_pos`: Gaussian conditional likelihood
  $p(\bm{y} \mid \bm{x})$ and strict positivity for $\sigma \ne 0$.
* `Papers.arxiv_2204_07569.posteriorBitProb`, `Papers.arxiv_2204_07569.posteriorLLR`,
  `Papers.arxiv_2204_07569.posteriorLLR_eq_priorLLR_add_log_ratio`,
  `Papers.arxiv_2204_07569.posteriorLLR_eq_unnormalized_log_ratio`,
  `Papers.arxiv_2204_07569.posteriorLLR_of_uniform_prior`: exact Bayes a posteriori LLR
  decomposition, normalization-constant cancellation, and equiprobable-bit specialization.
* `Papers.arxiv_2204_07569.exists_nontrivial_posteriorLLR_witness`,
  `Papers.arxiv_2204_07569.posteriorLLR_index_mismatch_counterexample`,
  `Papers.arxiv_2204_07569.gaussianNormalization_real_vs_complex_ne`: intended-domain non-vacuity
  witness and counterexamples documenting minor typos in Equations (10) and (13).

## Source correspondence

* Equation (10) (Section II, a posteriori LLR): `posteriorBitProb`, `posteriorLLR`,
  `posteriorLLR_index_mismatch_counterexample`.
* Equation (11) (Section II, Bayes LLR decomposition): `posteriorLLR_eq_priorLLR_add_log_ratio`,
  `posteriorLLR_eq_unnormalized_log_ratio`, `posteriorLLR_of_uniform_prior`.
* Equation (12) (Section II, a priori LLR): `priorLLR`, `priorLLR_half`.
* Equation (13) (Section II, conditional likelihood): `conditionalLikelihood`,
  `conditionalLikelihood_pos`, `gaussianNormalization_real_vs_complex_ne`.

## Formalization notes

See `README.md#formalization-notes` (Sections 1 and 2) for the bit-index typo $x_j$ in the
right-hand side of Equation (10) and the $(2\pi\sigma^2)^N$ normalization exponent in
Equation (13).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_07569

open Matrix Real
open scoped BigOperators

/-! ### 1. A Priori LLRs and Independent Bit-Block Prior Factorization -/

/-- **Equation (12)**: a priori log-likelihood ratio
$L_A(x_j) = \ln \frac{P(\mathrm{map}(x_j) = +1)}{P(\mathrm{map}(x_j) = -1)} =
\ln \frac{p_j}{1 - p_j}$ for bit $j \in \mathrm{Fin}\;N$ with prior probability
$p_j = P(\mathrm{map}(x_j) = +1)$. -/
def priorLLR {N : ℕ} (p : Fin N → ℝ) (j : Fin N) : ℝ :=
  Real.log (p j / (1 - p j))

theorem priorLLR_def {N : ℕ} (p : Fin N → ℝ) (j : Fin N) :
    priorLLR p j = Real.log (p j / (1 - p j)) := by rfl

@[simp, grind =]
theorem priorLLR_apply {N : ℕ} (p : Fin N → ℝ) (j : Fin N) :
    priorLLR p j = Real.log (p j / (1 - p j)) := by rfl

/-- For equiprobable bits ($p_j = 1 / 2$), the a priori LLR $L_A(x_j)$ vanishes. -/
theorem priorLLR_half {N : ℕ} (j : Fin N) :
    priorLLR (fun _ : Fin N ↦ (1 / 2 : ℝ)) j = 0 := by
  rw [priorLLR_def]
  norm_num

/-- Coordinate prior probability $P(X_j = b)$ of a single bit $b \in \mathrm{Bool}$, equal to $p_j$
for `true` ($+1$) and $1 - p_j$ for `false` ($-1$). -/
def bitPriorProb {N : ℕ} (p : Fin N → ℝ) (j : Fin N) (b : Bool) : ℝ :=
  if b then p j else 1 - p j

theorem bitPriorProb_def {N : ℕ} (p : Fin N → ℝ) (j : Fin N) (b : Bool) :
    bitPriorProb p j b = if b then p j else 1 - p j := by rfl

@[simp, grind =]
theorem bitPriorProb_true {N : ℕ} (p : Fin N → ℝ) (j : Fin N) :
    bitPriorProb p j true = p j := by rfl

@[simp, grind =]
theorem bitPriorProb_false {N : ℕ} (p : Fin N → ℝ) (j : Fin N) :
    bitPriorProb p j false = 1 - p j := by rfl

theorem bitPriorProb_pos {N : ℕ} {p : Fin N → ℝ} (hp : ∀ j : Fin N, 0 < p j ∧ p j < 1)
    (j : Fin N) (b : Bool) :
    0 < bitPriorProb p j b := by
  cases b
  · simp only [bitPriorProb_false]
    linarith [(hp j).2]
  · simp only [bitPriorProb_true]
    exact (hp j).1

/-- Joint product prior probability $P(\bm{x}) = \prod_{j = 0}^{N - 1} P(x_j)$ of an $N$-bit block
under statistical independence of the bits $x_0, \dots, x_{N-1}$. -/
def productBitPrior {N : ℕ} (p : Fin N → ℝ) (x : Fin N → Bool) : ℝ :=
  ∏ j : Fin N, bitPriorProb p j (x j)

theorem productBitPrior_def {N : ℕ} (p : Fin N → ℝ) (x : Fin N → Bool) :
    productBitPrior p x = ∏ j : Fin N, bitPriorProb p j (x j) := by rfl

@[simp, grind =]
theorem productBitPrior_apply {N : ℕ} (p : Fin N → ℝ) (x : Fin N → Bool) :
    productBitPrior p x = ∏ j : Fin N, bitPriorProb p j (x j) := by rfl

theorem productBitPrior_pos {N : ℕ} {p : Fin N → ℝ} (hp : ∀ j : Fin N, 0 < p j ∧ p j < 1)
    (x : Fin N → Bool) :
    0 < productBitPrior p x :=
  Finset.prod_pos fun j _ ↦ bitPriorProb_pos hp j (x j)

/-- The product prior distribution sums to $1$ over all $2^N$ bit blocks $\bm{x} \in
\bm{\mathcal{X}}$. -/
theorem sum_productBitPrior_eq_one {N : ℕ} (p : Fin N → ℝ) :
    ∑ x : Fin N → Bool, productBitPrior p x = 1 := by
  simp only [productBitPrior_def]
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp

private lemma bitPriorProb_eq_neg_mul_exp {N : ℕ} {p : Fin N → ℝ}
    (hp : ∀ j : Fin N, 0 < p j ∧ p j < 1) (j : Fin N) (b : Bool) :
    bitPriorProb p j b = (1 - p j) * if b = true then Real.exp (priorLLR p j) else 1 := by
  have hp0 : 0 < p j := (hp j).1
  have hp1 : 0 < 1 - p j := sub_pos.mpr (hp j).2
  cases b
  · simp
  · simp only [bitPriorProb_true, ↓reduceIte, priorLLR_def, Real.exp_log (div_pos hp0 hp1)]
    exact (mul_div_cancel₀ (p j) hp1.ne').symm

/-- Exponential representation of the independent bit prior on $\bm{\mathcal{X}}_{k,+1}$:
$$P(\bm{x}) = \left(\prod_{j = 0}^{N - 1} (1 - p_j)\right) \exp(L_A(x_k))
  \exp\left(\sum_{j \in \mathcal{J}_{k,\bm{x}}} L_A(x_j)\right).$$ -/
theorem productBitPrior_of_mem_bpskSetPos {N : ℕ} {p : Fin N → ℝ}
    (hp : ∀ j : Fin N, 0 < p j ∧ p j < 1) {k : Fin N} {x : Fin N → Bool}
    (hx : x ∈ bpskSetPos k) :
    productBitPrior p x =
      (∏ j : Fin N, (1 - p j)) * Real.exp (priorLLR p k) *
        Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR p j) := by
  rw [mem_bpskSetPos_iff] at hx
  rw [productBitPrior_def]
  simp_rw [bitPriorProb_eq_neg_mul_exp hp]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
  have hfilter :
      (Finset.univ.filter fun j : Fin N ↦ x j = true) =
        insert k (activeOtherIndices k x) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      mem_activeOtherIndices_iff]
    by_cases hjk : j = k
    · subst hjk; simp [hx]
    · simp [hjk]
  rw [hfilter, Finset.prod_insert (notMem_activeOtherIndices_self k x),
    ← Real.exp_sum, mul_assoc]

/-- Exponential representation of the independent bit prior on $\bm{\mathcal{X}}_{k,-1}$:
$$P(\bm{x}) = \left(\prod_{j = 0}^{N - 1} (1 - p_j)\right)
  \exp\left(\sum_{j \in \mathcal{J}_{k,\bm{x}}} L_A(x_j)\right).$$ -/
theorem productBitPrior_of_mem_bpskSetNeg {N : ℕ} {p : Fin N → ℝ}
    (hp : ∀ j : Fin N, 0 < p j ∧ p j < 1) {k : Fin N} {x : Fin N → Bool}
    (hx : x ∈ bpskSetNeg k) :
    productBitPrior p x =
      (∏ j : Fin N, (1 - p j)) *
        Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR p j) := by
  rw [mem_bpskSetNeg_iff] at hx
  rw [productBitPrior_def]
  simp_rw [bitPriorProb_eq_neg_mul_exp hp]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
  have hfilter :
      (Finset.univ.filter fun j : Fin N ↦ x j = true) = activeOtherIndices k x := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_activeOtherIndices_iff]
    by_cases hjk : j = k
    · subst hjk; simp [hx]
    · simp [hjk]
  rw [hfilter, ← Real.exp_sum]

/-! ### 2. Conditional Gaussian Likelihood and Bayes A Posteriori LLR Decomposition -/

/-- **Equation (13)**: conditional likelihood function
$$p(\bm{y} \mid \bm{x}) = \frac{\exp\left(-\frac{1}{2\sigma^2}
  \|\bm{y} - \bm{H}\bm{a}(\bm{x})\|^2\right)}{(2\pi\sigma^2)^N}.$$ -/
def conditionalLikelihood {N : ℕ} (σ : ℝ) (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : Fin N → Bool) : ℝ :=
  Real.exp (-(1 / (2 * σ ^ 2)) * ‖y - skewedLatticePoint H x‖ ^ 2) /
    (2 * Real.pi * σ ^ 2) ^ N

theorem conditionalLikelihood_def {N : ℕ} (σ : ℝ) (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : Fin N → Bool) :
    conditionalLikelihood σ H y x =
      Real.exp (-(1 / (2 * σ ^ 2)) * ‖y - skewedLatticePoint H x‖ ^ 2) /
        (2 * Real.pi * σ ^ 2) ^ N := by rfl

@[simp, grind =]
theorem conditionalLikelihood_apply {N : ℕ} (σ : ℝ) (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : Fin N → Bool) :
    conditionalLikelihood σ H y x =
      Real.exp (-(1 / (2 * σ ^ 2)) * ‖y - skewedLatticePoint H x‖ ^ 2) /
        (2 * Real.pi * σ ^ 2) ^ N := by rfl

theorem conditionalLikelihood_pos {N : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : Fin N → Bool) :
    0 < conditionalLikelihood σ H y x := by
  rw [conditionalLikelihood_def]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  positivity

/-- A posteriori marginal bit probability $P(x_k = b \mid \bm{y})$ under Bayes' rule:
$$P(x_k = b \mid \bm{y}) = \frac{\sum_{\bm{x} : x_k = b} p(\bm{y} \mid \bm{x})\, P(\bm{x})}
  {\sum_{\bm{x} \in \bm{\mathcal{X}}} p(\bm{y} \mid \bm{x})\, P(\bm{x})}.$$ -/
def posteriorBitProb {N : ℕ} (σ : ℝ) (H : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (k : Fin N) (b : Bool) : ℝ :=
  (∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool ↦ x k = b),
      conditionalLikelihood σ H y x * productBitPrior p x) /
    (∑ x : Fin N → Bool, conditionalLikelihood σ H y x * productBitPrior p x)

theorem posteriorBitProb_def {N : ℕ} (σ : ℝ) (H : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (k : Fin N) (b : Bool) :
    posteriorBitProb σ H p y k b =
      (∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool ↦ x k = b),
          conditionalLikelihood σ H y x * productBitPrior p x) /
        (∑ x : Fin N → Bool, conditionalLikelihood σ H y x * productBitPrior p x) := by rfl

/-- **Equation (10)**: a posteriori bit log-likelihood ratio
$$L_D(x_k \mid \bm{y}) = \ln \frac{P(\mathrm{map}(x_k) = +1 \mid \bm{y})}
  {P(\mathrm{map}(x_k) = -1 \mid \bm{y})}.$$ -/
def posteriorLLR {N : ℕ} (σ : ℝ) (H : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (k : Fin N) : ℝ :=
  Real.log (posteriorBitProb σ H p y k true / posteriorBitProb σ H p y k false)

theorem posteriorLLR_def {N : ℕ} (σ : ℝ) (H : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    posteriorLLR σ H p y k =
      Real.log (posteriorBitProb σ H p y k true / posteriorBitProb σ H p y k false) := by rfl

@[simp, grind =]
theorem posteriorLLR_apply {N : ℕ} (σ : ℝ) (H : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    posteriorLLR σ H p y k =
      Real.log (posteriorBitProb σ H p y k true / posteriorBitProb σ H p y k false) := by rfl

/-- **Equation (11)**: Bayes decomposition of the exact a posteriori LLR for
independent bit priors $p_j \in (0, 1)$ and noise standard deviation $\sigma \ne 0$:
$$L_D(x_k \mid \bm{y}) = L_A(x_k) + \ln \frac{
  \sum_{\bm{x} \in \bm{\mathcal{X}}_{k,+1}} p(\bm{y} \mid \bm{x})
    \exp\left(\sum_{j \in \mathcal{J}_{k,\bm{x}}} L_A(x_j)\right)}{
  \sum_{\bm{x} \in \bm{\mathcal{X}}_{k,-1}} p(\bm{y} \mid \bm{x})
    \exp\left(\sum_{j \in \mathcal{J}_{k,\bm{x}}} L_A(x_j)\right)}.$$ -/
theorem posteriorLLR_eq_priorLLR_add_log_ratio {N : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (H : Matrix (Fin N) (Fin N) ℝ) {p : Fin N → ℝ} (hp : ∀ j : Fin N, 0 < p j ∧ p j < 1)
    (y : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    posteriorLLR σ H p y k =
      priorLLR p k +
        Real.log
          ((∑ x ∈ bpskSetPos k,
              conditionalLikelihood σ H y x *
                Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR p j)) /
            (∑ x ∈ bpskSetNeg k,
              conditionalLikelihood σ H y x *
                Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR p j))) := by
  rw [posteriorLLR_def, posteriorBitProb_def, posteriorBitProb_def,
    ← bpskSetPos_def, ← bpskSetNeg_def]
  have hZ_pos : 0 < ∑ x : Fin N → Bool, conditionalLikelihood σ H y x * productBitPrior p x :=
    Finset.sum_pos (fun x _ ↦ mul_pos (conditionalLikelihood_pos hσ H y x)
      (productBitPrior_pos hp x)) (Finset.univ_nonempty_iff.mpr ⟨fun _ ↦ false⟩)
  rw [div_div_div_cancel_right₀ hZ_pos.ne']
  set C : ℝ := ∏ j : Fin N, (1 - p j)
  have hC_pos : 0 < C := Finset.prod_pos fun j _ ↦ sub_pos.mpr (hp j).2
  have hnum : (∑ x ∈ bpskSetPos k, conditionalLikelihood σ H y x * productBitPrior p x) =
      (C * Real.exp (priorLLR p k)) * ∑ x ∈ bpskSetPos k,
        conditionalLikelihood σ H y x * Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR p j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [productBitPrior_of_mem_bpskSetPos hp hx]; ring
  have hden : (∑ x ∈ bpskSetNeg k, conditionalLikelihood σ H y x * productBitPrior p x) =
      C * ∑ x ∈ bpskSetNeg k,
        conditionalLikelihood σ H y x * Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR p j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [productBitPrior_of_mem_bpskSetNeg hp hx]; ring
  have hsum_pos : 0 < ∑ x ∈ bpskSetPos k,
      conditionalLikelihood σ H y x * Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR p j) :=
    Finset.sum_pos (fun x _ ↦ mul_pos (conditionalLikelihood_pos hσ H y x) (Real.exp_pos _))
      (bpskSetPos_nonempty k)
  have hsum_neg : 0 < ∑ x ∈ bpskSetNeg k,
      conditionalLikelihood σ H y x * Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR p j) :=
    Finset.sum_pos (fun x _ ↦ mul_pos (conditionalLikelihood_pos hσ H y x) (Real.exp_pos _))
      (bpskSetNeg_nonempty k)
  rw [hnum, hden, mul_assoc, mul_div_mul_left _ _ hC_pos.ne', mul_div_assoc,
    Real.log_mul (Real.exp_pos _).ne' (div_pos hsum_pos hsum_neg).ne', Real.log_exp]

/-- Cancellation of the Gaussian normalization factor $(2\pi\sigma^2)^N$ in Equation (11): the a
posteriori LLR depends on $p(\bm{y} \mid \bm{x})$ only through the squared Euclidean distance
$\|\bm{y} - \bm{H}\bm{a}(\bm{x})\|^2$. -/
theorem posteriorLLR_eq_unnormalized_log_ratio {N : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (H : Matrix (Fin N) (Fin N) ℝ) {p : Fin N → ℝ} (hp : ∀ j : Fin N, 0 < p j ∧ p j < 1)
    (y : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    posteriorLLR σ H p y k =
      priorLLR p k +
        Real.log
          ((∑ x ∈ bpskSetPos k,
              Real.exp (-(1 / (2 * σ ^ 2)) * ‖y - skewedLatticePoint H x‖ ^ 2) *
                Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR p j)) /
            (∑ x ∈ bpskSetNeg k,
              Real.exp (-(1 / (2 * σ ^ 2)) * ‖y - skewedLatticePoint H x‖ ^ 2) *
                Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR p j))) := by
  rw [posteriorLLR_eq_priorLLR_add_log_ratio hσ H hp y k]
  congr 2
  set Z : ℝ := (2 * Real.pi * σ ^ 2) ^ N
  have hZ : Z ≠ 0 := by have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ; positivity
  have hscale (S : Finset (Fin N → Bool)) :
      (∑ x ∈ S, conditionalLikelihood σ H y x *
        Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR p j)) =
      Z⁻¹ * ∑ x ∈ S,
        Real.exp (-(1 / (2 * σ ^ 2)) * ‖y - skewedLatticePoint H x‖ ^ 2) *
          Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR p j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [conditionalLikelihood_def]; dsimp [Z]; ring
  rw [hscale (bpskSetPos k), hscale (bpskSetNeg k), mul_div_mul_left _ _ (inv_ne_zero hZ)]

/-- Specialization of **Equation (11)** to equiprobable input bits
($p_j = 1 / 2$, $L_A(x_j) = 0$):
$$L_D(x_k \mid \bm{y}) = \ln \frac{\sum_{\bm{x} \in \bm{\mathcal{X}}_{k,+1}} p(\bm{y} \mid \bm{x})}
  {\sum_{\bm{x} \in \bm{\mathcal{X}}_{k,-1}} p(\bm{y} \mid \bm{x})}.$$ -/
theorem posteriorLLR_of_uniform_prior {N : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (H : Matrix (Fin N) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    posteriorLLR σ H (fun _ : Fin N ↦ (1 / 2 : ℝ)) y k =
      Real.log
        ((∑ x ∈ bpskSetPos k, conditionalLikelihood σ H y x) /
          (∑ x ∈ bpskSetNeg k, conditionalLikelihood σ H y x)) := by
  have hp : ∀ j : Fin N, 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := fun _ ↦ by norm_num
  rw [posteriorLLR_eq_priorLLR_add_log_ratio hσ H hp y k]
  simp only [priorLLR_half, zero_add, Finset.sum_const_zero, Real.exp_zero, mul_one]

/-! ### 3. Intended-Domain Non-Vacuity Witness and Statement Discrepancy Counterexamples -/

/-- Joint intended-domain non-vacuity witness for Equations (10)–(13) (`posteriorLLR` and
`posteriorLLR_eq_priorLLR_add_log_ratio`) on block length $N = 2$ with non-diagonal Toeplitz ISI
matrix $\bm{H}$, non-uniform bit priors $p_0 = 1/3$, $p_1 = 2/3$, nonzero received vector
$\bm{y}$, and $\sigma = 1$. -/
theorem exists_nontrivial_posteriorLLR_witness :
    ∃ (σ : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ)
      (y : EuclideanSpace ℝ (Fin 2)) (k : Fin 2),
      σ ≠ 0 ∧ H 0 1 ≠ 0 ∧ y ≠ 0 ∧ (∀ j : Fin 2, 0 < p j ∧ p j < 1) ∧
      priorLLR p k ≠ 0 ∧
      posteriorLLR σ H p y k =
        priorLLR p k +
          Real.log
            ((∑ x ∈ bpskSetPos k,
                conditionalLikelihood σ H y x *
                  Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR p j)) /
              (∑ x ∈ bpskSetNeg k,
                conditionalLikelihood σ H y x *
                  Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR p j))) := by
  let h_coeff : ℤ → ℝ := fun d ↦ if d = 0 then 1 else if |d| = 1 then 1 / 2 else 0
  let H : Matrix (Fin 2) (Fin 2) ℝ := isiMatrix 2 h_coeff
  let p : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 3 else 2 / 3
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  have hσ : (1 : ℝ) ≠ 0 := one_ne_zero
  have hH : H 0 1 ≠ 0 := by
    change isiMatrix 2 h_coeff 0 1 ≠ 0
    rw [isiMatrix_apply]
    norm_num [h_coeff]
  have hy : y ≠ 0 := by
    intro hy0
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hy0
    norm_num [y] at h0
  have hp : ∀ j : Fin 2, 0 < p j ∧ p j < 1 := fun j ↦ by
    fin_cases j <;> norm_num [p]
  have hprior : priorLLR p 0 ≠ 0 := by
    rw [priorLLR_def]
    norm_num [p]
  exact ⟨1, H, p, y, 0, hσ, hH, hy, hp, hprior,
    posteriorLLR_eq_priorLLR_add_log_ratio hσ H hp y 0⟩

/-- Counterexample showing that the right-hand side bit index $x_j$ printed in Equation (10)
(Section II) differs from the left-hand side bit $x_k$ when $j \ne k$:
with $N = 2$, $\sigma = 1$, $\bm{H} = I_2$, $\bm{y} = 0$, and $p = (1/3, 2/3)$, one has
$L_D(x_0 \mid \bm{y}) \ne L_D(x_1 \mid \bm{y})$. -/
theorem posteriorLLR_index_mismatch_counterexample :
    ∃ (σ : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ)
      (y : EuclideanSpace ℝ (Fin 2)),
      σ ≠ 0 ∧ (∀ j : Fin 2, 0 < p j ∧ p j < 1) ∧
      posteriorLLR σ H p y 0 ≠ posteriorLLR σ H p y 1 := by
  let σ : ℝ := 1
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let p : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 3 else 2 / 3
  let y : EuclideanSpace ℝ (Fin 2) := 0
  have hσ : σ ≠ 0 := one_ne_zero
  have hp : ∀ j : Fin 2, 0 < p j ∧ p j < 1 := fun j ↦ by fin_cases j <;> norm_num [p]
  have hnorm_eq (x : Fin 2 → Bool) : ‖y - skewedLatticePoint H x‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [y, H, zero_sub, Real.norm_eq_abs, sq_abs]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [hx0, hx1, skewedLatticePoint_apply, Matrix.one_mulVec] <;> norm_num
  have hlik_eq (x : Fin 2 → Bool) :
      conditionalLikelihood σ H y x = Real.exp (-1) / (2 * Real.pi) ^ 2 := by
    rw [conditionalLikelihood_def, hnorm_eq x]
    norm_num [σ]
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun b i ↦ if i = 0 then b.1 else b.2
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun b ↦ by ext <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
  have hllr (k : Fin 2) : posteriorLLR σ H p y k = priorLLR p k := by
    rw [posteriorLLR_def, posteriorBitProb_def, posteriorBitProb_def,
      ← bpskSetPos_def, ← bpskSetNeg_def]
    have hc_pos : 0 < Real.exp (-1) / (2 * Real.pi) ^ 2 := by positivity
    have hZ_pos : 0 < ∑ x : Fin 2 → Bool, conditionalLikelihood σ H y x * productBitPrior p x :=
      Finset.sum_pos (fun x _ ↦ mul_pos (conditionalLikelihood_pos hσ H y x)
        (productBitPrior_pos hp x)) (Finset.univ_nonempty_iff.mpr ⟨fun _ ↦ false⟩)
    rw [div_div_div_cancel_right₀ hZ_pos.ne']
    simp_rw [hlik_eq, ← Finset.mul_sum, mul_div_mul_left _ _ hc_pos.ne']
    have hsum_pos : (∑ x ∈ bpskSetPos k, productBitPrior p x) = p k := by
      rw [bpskSetPos_def, Finset.sum_filter, ← e.sum_comp, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, productBitPrior_def, Fin.prod_univ_two, bitPriorProb, e]
      fin_cases k <;> simp <;> ring
    have hsum_neg : (∑ x ∈ bpskSetNeg k, productBitPrior p x) = 1 - p k := by
      rw [bpskSetNeg_def, Finset.sum_filter, ← e.sum_comp, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, productBitPrior_def, Fin.prod_univ_two, bitPriorProb, e]
      fin_cases k <;> simp <;> ring
    rw [hsum_pos, hsum_neg, priorLLR_def]
  refine ⟨σ, H, p, y, hσ, hp, ?_⟩
  rw [hllr 0, hllr 1, priorLLR_def, priorLLR_def]
  norm_num [p]
  intro heq
  have hlog : Real.log (1 / 2) = Real.log 2 := heq
  have hinj := Real.log_injOn_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2) hlog
  norm_num at hinj

/-- Discrepancy witness for the normalization exponent in Equation (13) (Section II):
for real dimension $N = 2$ and $\sigma = 1$, $(2\pi\sigma^2)^N \ne
\sqrt{(2\pi\sigma^2)^N} = (2\pi\sigma^2)^{N/2}$. -/
theorem gaussianNormalization_real_vs_complex_ne :
    (2 * Real.pi * (1 : ℝ) ^ 2) ^ (2 : ℕ) ≠
      Real.sqrt ((2 * Real.pi * (1 : ℝ) ^ 2) ^ (2 : ℕ)) := by
  have hpi : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  rw [Real.sqrt_sq (by positivity)]
  intro heq
  have hsq : (2 * Real.pi) ^ 2 = 2 * Real.pi := by simpa using heq
  nlinarith

end Papers.arxiv_2204_07569
