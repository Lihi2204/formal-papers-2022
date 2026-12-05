module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lindon Roberts, Edward Smyth, "A simplified
   convergence theory for Byzantine resilient stochastic gradient descent", arXiv:2208.11879
   (v1), https://arxiv.org/abs/2208.11879, DOI: https://doi.org/10.1016/j.ejco.2022.100038.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11879.Model
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smoothness Assumptions and Weighting-Sequence Recurrence Lemmas

Formalization of Assumptions 3.1 and 3.2, Lemma 3.3, and Lemma 3.5 from Section 3 and Section 3.1
of Lindon Roberts and Edward Smyth, *A Simplified Convergence Theory for Byzantine Resilient
Stochastic Gradient Descent* (`arXiv:2208.11879v1`):

1. **Objective $L$-smoothness and lower-boundedness** (Assumption 3.1 and equation (3.1)):
   `IsLSmoothBoundedBelow`, derivation from node-wise $L$-smoothness and lower bounds on
   `averageEmpiricalRisk`, and the quadratic upper bound
   $F(y) \le F(x) + \langle \nabla F(x), y - x \rangle + \frac{L}{2} \|y - x\|^2$.
2. **Expected smoothness of stochastic gradients** (Assumption 3.2, equations (3.2)–(3.3)):
   `HasExpectedSmoothGrad` capturing unbiasedness $\mathbb{E}_k[G(w_k)] = \nabla F(w_k)$ and the
   expected smoothness second-moment bound
   $\mathbb{E}_k[\|G(w_k)\|^2] \le 2 A (F(w_k) - F_{\mathrm{low}}) + B \|\nabla F(w_k)\|^2 + C$.
3. **Weighting sequence $W_k$ and deterministic recurrence bound** (Lemma 3.3, equations
(3.4)–(3.14)
   and (3.34)): recursive weighting sequence `weightingSeq` ($W_{-1} = 1$,
   $W_k = W_{k-1} \frac{a_k}{a_{k-1}(1 + L A a_k^2)}$), positivity, non-increasing monotonicity,
   closed-form product formula $W_k = \frac{a_k}{a_{-1}} \prod_{j=0}^k \frac{1}{1 + L A a_j^2}$,
   telescoping sum inequality, and Lemma 3.3 (`lem_weighting_sequence` and
   `lem_weighting_sequence_sInf`).
4. **Probabilistic iterate selection and random weighting-sequence bound** (Section 3.1,
   equation (3.46), and Lemma 3.5, equations (3.47)–(3.49)):
   selection probability weights `iterateSelectionProb`, normalization
   $\sum_{k=0}^{K-1} \mathbb{P}(R_K = k) = 1$, expectation `expectedSelectedIterate`, discrete
   measure `iterateSelectionMeasure`, Fubini product identity, and Lemma 3.5
   (`lem_weighting_sequence_random`).

## Main declarations

* `Papers.arxiv_2208_11879.IsLSmoothBoundedBelow`,
  `Papers.arxiv_2208_11879.IsLSmoothBoundedBelow.of_averageEmpiricalRisk`,
  `Papers.arxiv_2208_11879.IsLSmoothBoundedBelow.apply_le_add_inner_add_div_norm_sq`:
  Assumption 3.1 and equation (3.1).
* `Papers.arxiv_2208_11879.HasExpectedSmoothGrad`: Assumption 3.2 (equations (3.2)–(3.3)).
* `Papers.arxiv_2208_11879.weightingSeq`, `Papers.arxiv_2208_11879.weightingSeqPrev`,
  `Papers.arxiv_2208_11879.weightingSeq_pos`, `Papers.arxiv_2208_11879.weightingSeq_antitone`,
  `Papers.arxiv_2208_11879.weightingSeq_eq_div_mul_prod`,
  `Papers.arxiv_2208_11879.lem_weighting_sequence`,
  `Papers.arxiv_2208_11879.lem_weighting_sequence_sInf`: weighting sequence $W_k$ and Lemma 3.3.
* `Papers.arxiv_2208_11879.iterateSelectionProb`,
  `Papers.arxiv_2208_11879.sum_iterateSelectionProb_eq_one`,
  `Papers.arxiv_2208_11879.expectedSelectedIterate`,
  `Papers.arxiv_2208_11879.iterateSelectionMeasure`,
  `Papers.arxiv_2208_11879.integral_prod_iterateSelectionMeasure_eq`,
  `Papers.arxiv_2208_11879.lem_weighting_sequence_random`: equation (3.46) and Lemma 3.5.

## Source correspondence

From `arXiv:2208.11879v1`, Section 3 & 3.1:

* Assumption 3.1 and equation (3.1): `IsLSmoothBoundedBelow`,
  `IsLSmoothBoundedBelow.of_averageEmpiricalRisk`,
  `IsLSmoothBoundedBelow.apply_le_add_inner_add_div_norm_sq`.
* Assumption 3.2 and equations (3.2)–(3.3): `HasExpectedSmoothGrad`.
* Lemma 3.3 and equations (3.4)–(3.14), (3.34): `weightingSeq`, `weightingSeqPrev`,
  `weightingSeq_eq_div_mul_prod`, `lem_weighting_sequence`, `inf'_range_eq_sInf_image_Iio`,
  `lem_weighting_sequence_sInf`.
* Section 3.1, equation (3.46), and Lemma 3.5 (equations (3.47)–(3.49)): `iterateSelectionProb`,
  `sum_iterateSelectionProb_eq_one`, `expectedSelectedIterate`, `iterateSelectionMeasure`,
  `integral_prod_iterateSelectionMeasure_eq`, `lem_weighting_sequence_random`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2208_11879

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped RealInnerProductSpace Gradient Topology BigOperators

/-! ### Assumptions 3.1 and 3.2: $L$-smoothness and expected smoothness -/

section SmoothnessAssumptions

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {d m : ℕ}

/-- **Assumption 3.1 ($L$-Smooth and Lower-Bounded Objective)** (`\label{ass_new_smoothness}`,
lines 339–341): the objective function $F : \mathbb{R}^d \to \mathbb{R}$ is $L$-smooth
(`HasLipschitzGrad L F (∇ F)`) and bounded below by $F_{\mathrm{low}}$. -/
structure IsLSmoothBoundedBelow (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (L F_low : ℝ) : Prop where
  /-- The objective $F$ is $L$-smooth with gradient $\nabla F$. -/
  lipschitzGrad : HasLipschitzGrad L F (∇ F)
  /-- The objective $F$ is globally bounded below by $F_{\mathrm{low}}$. -/
  bddBelow : ∀ w : EuclideanSpace ℝ (Fin d), F_low ≤ F w

namespace IsLSmoothBoundedBelow

variable {F : EuclideanSpace ℝ (Fin d) → ℝ} {L F_low : ℝ}

/-- The Lipschitz constant $L$ is nonnegative. -/
theorem nonneg_L (h : IsLSmoothBoundedBelow F L F_low) : 0 ≤ L :=
  h.lipschitzGrad.nonneg

/-- The suboptimality gap $F(w) - F_{\mathrm{low}}$ is globally nonnegative. -/
theorem sub_nonneg (h : IsLSmoothBoundedBelow F L F_low) (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ F w - F_low :=
  _root_.sub_nonneg.2 (h.bddBelow w)

/-- **Equation (3.1)** (`\label{eq_lipschitz}`, line 344): for any $L$-smooth objective $F$,
$F(y) \le F(x) + \langle \nabla F(x), y - x \rangle + \frac{L}{2} \|y - x\|^2$ for all
$x, y \in \mathbb{R}^d$. -/
theorem apply_le_add_inner_add_div_norm_sq (h : IsLSmoothBoundedBelow F L F_low)
    (x y : EuclideanSpace ℝ (Fin d)) :
    F y ≤ F x + ⟪∇ F x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  h.lipschitzGrad.apply_le_add_inner_add_div_norm_sq x y

/-- If each node objective $F_i$ ($i \in [m]$, $m > 0$) is $L$-smooth and bounded below by
$F_{\mathrm{low}}$ (Assumption 3.1), then the average empirical risk
$F(w) = \frac{1}{m} \sum_{i=1}^m F_i(w)$ is $L$-smooth and bounded below by $F_{\mathrm{low}}$. -/
theorem of_averageEmpiricalRisk (hm : 0 < m)
    {F_node : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hnode : ∀ i : Fin m, IsLSmoothBoundedBelow (F_node i) L F_low) :
    IsLSmoothBoundedBelow (averageEmpiricalRisk F_node) L F_low where
  lipschitzGrad := hasLipschitzGrad_averageEmpiricalRisk hm fun i ↦ (hnode i).lipschitzGrad
  bddBelow := le_averageEmpiricalRisk_of_forall_le hm fun i ↦ (hnode i).bddBelow

end IsLSmoothBoundedBelow

/-- **Assumption 3.2 (Expected Smoothness)** (`\label{ass_new_gradients}`, lines 350–359):
for all $k \in \mathbb{N}$, the uncorrupted stochastic gradient estimator $G_k = G(w_k)$ is
unbiased ($\mathbb{E}_k[G(w_k)] = \nabla F(w_k)$, equation (3.2) `\label{ass:1}`) and there exist
nonnegative constants $A, B, C \ge 0$ independent of $k$ such that
$\mathbb{E}_k[\|G(w_k)\|^2] \le 2 A (F(w_k) - F_{\mathrm{low}}) + B \|\nabla F(w_k)\|^2 + C$
almost everywhere (equation (3.3) `\label{ass:2}`). -/
structure HasExpectedSmoothGrad (ℱ : Filtration ℕ m₀) (μ : Measure Ω)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (F_low : ℝ)
    (w G : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (A B C : ℝ) : Prop where
  /-- The expected smoothness constant $A$ is nonnegative. -/
  a_nonneg : 0 ≤ A
  /-- The expected smoothness constant $B$ is nonnegative. -/
  b_nonneg : 0 ≤ B
  /-- The expected smoothness constant $C$ is nonnegative. -/
  c_nonneg : 0 ≤ C
  /-- Equation (3.2) (`\label{ass:1}`): $\mathbb{E}_k[G(w_k)] = \nabla F(w_k)$ a.e. -/
  unbiased : ∀ k : ℕ, μ[G k | ℱ k] =ᵐ[μ] fun ω ↦ ∇ F (w k ω)
  /-- Equation (3.3) (`\label{ass:2}`):
  $\mathbb{E}_k[\|G(w_k)\|^2] \le 2 A (F(w_k) - F_{\mathrm{low}}) + B \|\nabla F(w_k)\|^2 + C$
  almost everywhere. -/
  condExp_norm_sq_le : ∀ k : ℕ, ∀ᵐ ω ∂μ,
    μ[fun ω' ↦ ‖G k ω'‖ ^ 2 | ℱ k] ω ≤
      2 * A * (F (w k ω) - F_low) + B * ‖∇ F (w k ω)‖ ^ 2 + C

end SmoothnessAssumptions

/-! ### Lemma 3.3: Weighting sequence $W_k$ and telescoping recurrence inequality -/

section WeightingSequence

/-- Extended sequence $\{a_k\}_{k \in \mathbb{N} \cup \{-1\}}$ indexed on $\mathbb{N}$ by shifting:
index $0$ stores $a_{-1}$ and index $k + 1$ stores $a_k$. -/
def stepSeqPrev (a_neg1 : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a_neg1
  | k + 1 => a k

@[simp, grind =]
theorem stepSeqPrev_zero (a_neg1 : ℝ) (a : ℕ → ℝ) :
    stepSeqPrev a_neg1 a 0 = a_neg1 := rfl

@[simp, grind =]
theorem stepSeqPrev_succ (a_neg1 : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    stepSeqPrev a_neg1 a (k + 1) = a k := rfl

/-- Weighting sequence $W_k$ for $k \in \mathbb{N}$ defined in Lemma 3.3 (line 375 and
equation (3.25)): $W_{-1} = 1$, $W_0 = \frac{a_0}{a_{-1}(1 + L A a_0^2)}$, and
$W_{k+1} = W_k \frac{a_{k+1}}{a_k (1 + L A a_{k+1}^2)}$. -/
def weightingSeq (L A a_neg1 : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0 / (a_neg1 * (1 + L * A * (a 0) ^ 2))
  | k + 1 => weightingSeq L A a_neg1 a k * (a (k + 1) / (a k * (1 + L * A * (a (k + 1)) ^ 2)))

/-- Shifted weighting sequence $W_{k-1}$ for $k \in \mathbb{N}$: index $0$ is $W_{-1} = 1$ and
index $k + 1$ is $W_k$. -/
def weightingSeqPrev (L A a_neg1 : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => weightingSeq L A a_neg1 a k

@[simp, grind =]
theorem weightingSeq_zero (L A a_neg1 : ℝ) (a : ℕ → ℝ) :
    weightingSeq L A a_neg1 a 0 = a 0 / (a_neg1 * (1 + L * A * (a 0) ^ 2)) := rfl

@[simp, grind =]
theorem weightingSeq_succ (L A a_neg1 : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    weightingSeq L A a_neg1 a (k + 1) =
      weightingSeq L A a_neg1 a k * (a (k + 1) / (a k * (1 + L * A * (a (k + 1)) ^ 2))) := rfl

@[simp, grind =]
theorem weightingSeqPrev_zero (L A a_neg1 : ℝ) (a : ℕ → ℝ) :
    weightingSeqPrev L A a_neg1 a 0 = 1 := rfl

@[simp, grind =]
theorem weightingSeqPrev_succ (L A a_neg1 : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    weightingSeqPrev L A a_neg1 a (k + 1) = weightingSeq L A a_neg1 a k := rfl

/-- Step relation $W_k = W_{k-1} \frac{a_k}{a_{k-1}(1 + L A a_k^2)}$ for all $k \in \mathbb{N}$
(equation (3.25), lines 481–486). -/
theorem weightingSeq_eq_prev_mul (L A a_neg1 : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    weightingSeq L A a_neg1 a k =
      weightingSeqPrev L A a_neg1 a k *
        (a k / (stepSeqPrev a_neg1 a k * (1 + L * A * (a k) ^ 2))) := by
  cases k with
  | zero => simp
  | succ k => simp

/-- Strict positivity $1 + L A a_k^2 > 0$ whenever $L \ge 0$ and $A \ge 0$. -/
theorem one_add_mul_sq_pos {L A x : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A) :
    0 < 1 + L * A * x ^ 2 := by
  have hnonneg : 0 ≤ L * A * x ^ 2 := by positivity
  linarith

/-- Every term $W_k$ of the weighting sequence is strictly positive when $L, A \ge 0$,
$a_{-1} > 0$, and $a_k > 0$ for all $k \in \mathbb{N}$. -/
theorem weightingSeq_pos {L A a_neg1 : ℝ} {a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k) :
    ∀ k : ℕ, 0 < weightingSeq L A a_neg1 a k
  | 0 => by
    have h1 : 0 < 1 + L * A * (a 0) ^ 2 := one_add_mul_sq_pos hL hA
    exact div_pos (ha 0) (mul_pos ha_neg1 h1)
  | k + 1 => by
    have h1 : 0 < 1 + L * A * (a (k + 1)) ^ 2 := one_add_mul_sq_pos hL hA
    exact mul_pos (weightingSeq_pos hL hA ha_neg1 ha k) (div_pos (ha (k + 1)) (mul_pos (ha k) h1))

/-- Every term $W_{k-1}$ (`weightingSeqPrev`) is strictly positive. -/
theorem weightingSeqPrev_pos {L A a_neg1 : ℝ} {a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k) :
    ∀ k : ℕ, 0 < weightingSeqPrev L A a_neg1 a k
  | 0 => zero_lt_one
  | k + 1 => weightingSeq_pos hL hA ha_neg1 ha k

/-- Key telescoping ratio identity $\frac{W_k (1 + a_k^2 L A)}{a_k} = \frac{W_{k-1}}{a_{k-1}}$
for all $k \in \mathbb{N}$ (Lemma 3.3 proof, line 382). -/
theorem weightingSeq_mul_one_add_div {L A a_neg1 : ℝ} {a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k) (k : ℕ) :
    weightingSeq L A a_neg1 a k * (1 + (a k) ^ 2 * L * A) / a k =
      weightingSeqPrev L A a_neg1 a k / stepSeqPrev a_neg1 a k := by
  have h1 : 1 + L * A * (a k) ^ 2 ≠ 0 := (one_add_mul_sq_pos hL hA).ne'
  have hak : a k ≠ 0 := (ha k).ne'
  have hprev : stepSeqPrev a_neg1 a k ≠ 0 := by
    cases k with
    | zero => exact ha_neg1.ne'
    | succ k => exact (ha k).ne'
  rw [weightingSeq_eq_prev_mul]
  have hcomm : 1 + (a k) ^ 2 * L * A = 1 + L * A * (a k) ^ 2 := by ring
  rw [hcomm]
  field_simp [h1, hak, hprev]

/-- Step-to-step monotonicity $W_k \le W_{k-1}$ for all $k \in \mathbb{N}$ when $\{a_k\}$ is
non-increasing with $a_0 \le a_{-1}$ and $L, A \ge 0$ (equation (3.13), line 405). -/
theorem weightingSeq_le_prev {L A a_neg1 : ℝ} {a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k)
    (ha0 : a 0 ≤ a_neg1) (hanti : Antitone a) (k : ℕ) :
    weightingSeq L A a_neg1 a k ≤ weightingSeqPrev L A a_neg1 a k := by
  rw [weightingSeq_eq_prev_mul]
  have hWprev : 0 ≤ weightingSeqPrev L A a_neg1 a k :=
    (weightingSeqPrev_pos hL hA ha_neg1 ha k).le
  have hstep_le : a k ≤ stepSeqPrev a_neg1 a k := by
    cases k with
    | zero => exact ha0
    | succ k => exact hanti (Nat.le_succ k)
  have hstep_pos : 0 < stepSeqPrev a_neg1 a k := by
    cases k with
    | zero => exact ha_neg1
    | succ k => exact ha k
  have h1 : 1 ≤ 1 + L * A * (a k) ^ 2 := by
    have : 0 ≤ L * A * (a k) ^ 2 := by positivity
    linarith
  have hdenom : a k ≤ stepSeqPrev a_neg1 a k * (1 + L * A * (a k) ^ 2) := by
    calc
      a k ≤ stepSeqPrev a_neg1 a k * 1 := by linarith
      _ ≤ stepSeqPrev a_neg1 a k * (1 + L * A * (a k) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hstep_pos.le
  have hdiv_le : a k / (stepSeqPrev a_neg1 a k * (1 + L * A * (a k) ^ 2)) ≤ 1 :=
    (div_le_one (mul_pos hstep_pos (one_add_mul_sq_pos hL hA))).2 hdenom
  exact mul_le_of_le_one_right hWprev hdiv_le

/-- The weighting sequence $\{W_k\}_{k \in \mathbb{N}}$ is non-increasing (`Antitone`) when
$\{a_k\}$ is non-increasing and $L, A \ge 0$ (equation (3.13), lines 405–407). -/
theorem weightingSeq_antitone {L A a_neg1 : ℝ} {a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k)
    (ha0 : a 0 ≤ a_neg1) (hanti : Antitone a) :
    Antitone (weightingSeq L A a_neg1 a) :=
  antitone_nat_of_succ_le fun k ↦ weightingSeq_le_prev hL hA ha_neg1 ha ha0 hanti (k + 1)

/-- Upper bound $W_k \le 1$ for all $k \in \mathbb{N}$ when $a_0 \le a_{-1}$ and $\{a_k\}$ is
non-increasing. -/
theorem weightingSeq_le_one {L A a_neg1 : ℝ} {a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k)
    (ha0 : a 0 ≤ a_neg1) (hanti : Antitone a) (k : ℕ) :
    weightingSeq L A a_neg1 a k ≤ 1 := by
  calc
    weightingSeq L A a_neg1 a k ≤ weightingSeq L A a_neg1 a 0 :=
      weightingSeq_antitone hL hA ha_neg1 ha ha0 hanti (Nat.zero_le k)
    _ ≤ weightingSeqPrev L A a_neg1 a 0 :=
      weightingSeq_le_prev hL hA ha_neg1 ha ha0 hanti 0
    _ = 1 := rfl

/-- Closed-form product representation of the weighting sequence (equation (3.27), line 497):
$W_k = \frac{a_k}{a_{-1}} \prod_{j=0}^k \frac{1}{1 + L A a_j^2}$ for all $k \in \mathbb{N}$. -/
theorem weightingSeq_eq_div_mul_prod {L A a_neg1 : ℝ} {a : ℕ → ℝ}
    (ha_neg1 : a_neg1 ≠ 0) (ha : ∀ k, a k ≠ 0) :
    ∀ k : ℕ,
      weightingSeq L A a_neg1 a k =
        (a k / a_neg1) * ∏ j ∈ Finset.range (k + 1), (1 + L * A * (a j) ^ 2)⁻¹
  | 0 => by
    rw [weightingSeq_zero, Finset.prod_range_one, ← div_eq_mul_inv, div_div]
  | k + 1 => by
    rw [weightingSeq_succ, weightingSeq_eq_div_mul_prod ha_neg1 ha k,
      Finset.prod_range_succ _ (k + 1)]
    have hak : a k ≠ 0 := ha k
    rw [← div_div, ← div_eq_mul_inv (b := 1 + L * A * (a (k + 1)) ^ 2)]
    have hcancel : (a k / a_neg1) * (a (k + 1) / a k) = a (k + 1) / a_neg1 := by
      field_simp [ha_neg1, hak]
    calc
      a k / a_neg1 * (∏ j ∈ Finset.range (k + 1), (1 + L * A * a j ^ 2)⁻¹) *
          (a (k + 1) / a k / (1 + L * A * a (k + 1) ^ 2))
          = ((a k / a_neg1) * (a (k + 1) / a k)) *
              (∏ j ∈ Finset.range (k + 1), (1 + L * A * a j ^ 2)⁻¹) /
              (1 + L * A * a (k + 1) ^ 2) := by ring
      _ = a (k + 1) / a_neg1 *
            ((∏ j ∈ Finset.range (k + 1), (1 + L * A * a j ^ 2)⁻¹) /
              (1 + L * A * a (k + 1) ^ 2)) := by
        rw [hcancel]
        ring
      _ = _ := rfl

/-- Cumulative weight sum $\hat{W}_K := \sum_{k=0}^{K-1} W_k$ is bounded below by $K W_{K-1}$ for
all $K \in \mathbb{N}$ (equation (3.14) `\label{lem4:3}`, line 409). -/
theorem mul_weightingSeq_le_sum_weightingSeq {L A a_neg1 : ℝ} {a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k)
    (ha0 : a 0 ≤ a_neg1) (hanti : Antitone a) (K : ℕ) :
    (K : ℝ) * weightingSeq L A a_neg1 a (K - 1) ≤
      ∑ k ∈ Finset.range K, weightingSeq L A a_neg1 a k := by
  have hle : ∀ k ∈ Finset.range K,
      weightingSeq L A a_neg1 a (K - 1) ≤ weightingSeq L A a_neg1 a k := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact weightingSeq_antitone hL hA ha_neg1 ha ha0 hanti (Nat.le_sub_one_of_lt hk)
  calc
    (K : ℝ) * weightingSeq L A a_neg1 a (K - 1)
        = ∑ _k ∈ Finset.range K, weightingSeq L A a_neg1 a (K - 1) := by simp
    _ ≤ ∑ k ∈ Finset.range K, weightingSeq L A a_neg1 a k := Finset.sum_le_sum hle

/-- Reciprocal cumulative weight bound $\frac{1}{\hat{W}_K} \le \frac{1}{K W_{K-1}}$ for $K \ge 1$
(equation (3.14) `\label{lem4:3}`, line 409). -/
theorem inv_sum_weightingSeq_le {L A a_neg1 : ℝ} {a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k)
    (ha0 : a 0 ≤ a_neg1) (hanti : Antitone a) {K : ℕ} (hK : 0 < K) :
    (∑ k ∈ Finset.range K, weightingSeq L A a_neg1 a k)⁻¹ ≤
      ((K : ℝ) * weightingSeq L A a_neg1 a (K - 1))⁻¹ := by
  have hKW_pos : 0 < (K : ℝ) * weightingSeq L A a_neg1 a (K - 1) :=
    mul_pos (Nat.cast_pos.2 hK) (weightingSeq_pos hL hA ha_neg1 ha (K - 1))
  exact inv_anti₀ hKW_pos
    (mul_weightingSeq_le_sum_weightingSeq hL hA ha_neg1 ha ha0 hanti K)

/-- Single-step weighted telescoping inequality (equation (3.8), line 384): multiplying
$\frac{a_k}{2} r_k \le (1 + a_k^2 L A) d_k - d_{k+1} + \frac{L C a_k^2}{2}$ by $\frac{W_k}{a_k}$
gives $\frac{1}{2} r_k W_k \le d_k \frac{W_{k-1}}{a_{k-1}} - d_{k+1} \frac{W_k}{a_k} +
\frac{L C a_k W_k}{2}$. -/
theorem half_mul_weightingSeq_le_sub_add {L A C a_neg1 : ℝ} {r d a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k)
    (hrec : ∀ k : ℕ,
      a k / 2 * r k ≤ (1 + (a k) ^ 2 * L * A) * d k - d (k + 1) + L * C * (a k) ^ 2 / 2)
    (k : ℕ) :
    2⁻¹ * r k * weightingSeq L A a_neg1 a k ≤
      d k * (weightingSeqPrev L A a_neg1 a k / stepSeqPrev a_neg1 a k) -
        d (k + 1) * (weightingSeq L A a_neg1 a k / a k) +
        L * C * a k * weightingSeq L A a_neg1 a k / 2 := by
  have hW_pos : 0 < weightingSeq L A a_neg1 a k := weightingSeq_pos hL hA ha_neg1 ha k
  have hak_pos : 0 < a k := ha k
  have hak_ne : a k ≠ 0 := hak_pos.ne'
  have hdiv_pos : 0 < weightingSeq L A a_neg1 a k / a k := div_pos hW_pos hak_pos
  have hmul := mul_le_mul_of_nonneg_right (hrec k) hdiv_pos.le
  have hratio := weightingSeq_mul_one_add_div hL hA ha_neg1 ha k
  have h1 : a k / 2 * r k * (weightingSeq L A a_neg1 a k / a k) =
      2⁻¹ * r k * weightingSeq L A a_neg1 a k := by
    field_simp [hak_ne]
  have h2 : ((1 + (a k) ^ 2 * L * A) * d k - d (k + 1) + L * C * (a k) ^ 2 / 2) *
        (weightingSeq L A a_neg1 a k / a k) =
      d k * (weightingSeq L A a_neg1 a k * (1 + (a k) ^ 2 * L * A) / a k) -
        d (k + 1) * (weightingSeq L A a_neg1 a k / a k) +
        L * C * a k * weightingSeq L A a_neg1 a k / 2 := by
    field_simp [hak_ne]
  rw [h1, h2, hratio] at hmul
  exact hmul

/-- Telescoping sum inequality (equation (3.9), line 388):
$\frac{1}{2} \sum_{k=0}^{K-1} r_k W_k \le \frac{d_0}{a_{-1}} - \frac{W_{K-1} d_K}{a_{K-1}} +
\frac{L C}{2} \sum_{k=0}^{K-1} a_k W_k \le
\frac{d_0}{a_{-1}} + \frac{L C}{2} \sum_{k=0}^{K-1} a_k W_k$. -/
theorem half_sum_mul_weightingSeq_le {L A C a_neg1 : ℝ} {r d a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k)
    (hd : ∀ k, 0 ≤ d k)
    (hrec : ∀ k : ℕ,
      a k / 2 * r k ≤ (1 + (a k) ^ 2 * L * A) * d k - d (k + 1) + L * C * (a k) ^ 2 / 2) :
    ∀ K : ℕ,
      2⁻¹ * ∑ k ∈ Finset.range K, r k * weightingSeq L A a_neg1 a k ≤
        d 0 / a_neg1 +
          L * C / 2 * ∑ k ∈ Finset.range K, a k * weightingSeq L A a_neg1 a k := by
  have hexact : ∀ K : ℕ,
      2⁻¹ * ∑ k ∈ Finset.range K, r k * weightingSeq L A a_neg1 a k ≤
        d 0 / a_neg1 -
          d K * (weightingSeqPrev L A a_neg1 a K / stepSeqPrev a_neg1 a K) +
          L * C / 2 * ∑ k ∈ Finset.range K, a k * weightingSeq L A a_neg1 a k := by
    intro K
    induction K with
    | zero =>
      simp [div_eq_mul_inv]
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
      have hstep := half_mul_weightingSeq_le_sub_add hL hA ha_neg1 ha hrec K
      simp only [weightingSeqPrev_succ, stepSeqPrev_succ] at ih ⊢
      linarith
  intro K
  have hK := hexact K
  have hterm_nonneg : 0 ≤ d K * (weightingSeqPrev L A a_neg1 a K / stepSeqPrev a_neg1 a K) := by
    have hWprev : 0 < weightingSeqPrev L A a_neg1 a K := weightingSeqPrev_pos hL hA ha_neg1 ha K
    have haprev : 0 < stepSeqPrev a_neg1 a K := by
      cases K with
      | zero => exact ha_neg1
      | succ K => exact ha K
    exact mul_nonneg (hd K) (div_nonneg hWprev.le haprev.le)
  linarith

/-- **Lemma 3.3** (`\label{lem_weighting_sequence}`, equations (3.4)–(3.5), lines 366–412):
if $\frac{a_k}{2} r_k \le (1 + a_k^2 L A) d_k - d_{k+1} + \frac{L C a_k^2}{2}$ for all
$k \in \mathbb{N}$, where $\{d_k\}$ is nonnegative, $\{a_k\}_{k \in \mathbb{N} \cup \{-1\}}$ is a
non-increasing positive sequence ($a_0 \le a_{-1}$), and $L, A, C \ge 0$, then for every $K \ge 1$,
$\min_{0 \le k \le K-1} r_k \le \frac{2 d_0}{a_{-1} K W_{K-1}} +
\frac{L C}{K W_{K-1}} \sum_{k=0}^{K-1} a_k W_k$. -/
theorem lem_weighting_sequence {L A C a_neg1 : ℝ} {r d a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k) (ha0 : a 0 ≤ a_neg1) (hanti : Antitone a)
    (hd : ∀ k, 0 ≤ d k)
    (hrec : ∀ k : ℕ,
      a k / 2 * r k ≤ (1 + (a k) ^ 2 * L * A) * d k - d (k + 1) + L * C * (a k) ^ 2 / 2)
    {K : ℕ} (hK : 0 < K) :
    (Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne') r ≤
      2 * d 0 / (a_neg1 * (K : ℝ) * weightingSeq L A a_neg1 a (K - 1)) +
        L * C / ((K : ℝ) * weightingSeq L A a_neg1 a (K - 1)) *
          ∑ k ∈ Finset.range K, a k * weightingSeq L A a_neg1 a k := by
  let W := weightingSeq L A a_neg1 a
  let W_hat := ∑ k ∈ Finset.range K, W k
  let r_min := (Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne') r
  have hKW_pos : 0 < (K : ℝ) * W (K - 1) :=
    mul_pos (Nat.cast_pos.2 hK) (weightingSeq_pos hL hA ha_neg1 ha (K - 1))
  have hKW_le : (K : ℝ) * W (K - 1) ≤ W_hat :=
    mul_weightingSeq_le_sum_weightingSeq hL hA ha_neg1 ha ha0 hanti K
  have hWhat_pos : 0 < W_hat := hKW_pos.trans_le hKW_le
  have hmin_sum : r_min * W_hat ≤ ∑ k ∈ Finset.range K, r k * W k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hrk : r_min ≤ r k := Finset.inf'_le r hk
    exact mul_le_mul_of_nonneg_right hrk (weightingSeq_pos hL hA ha_neg1 ha k).le
  have htele : 2⁻¹ * ∑ k ∈ Finset.range K, r k * W k ≤
      d 0 / a_neg1 + L * C / 2 * ∑ k ∈ Finset.range K, a k * W k :=
    half_sum_mul_weightingSeq_le hL hA ha_neg1 ha hd hrec K
  have hsum_le : ∑ k ∈ Finset.range K, r k * W k ≤
      2 * d 0 / a_neg1 + L * C * ∑ k ∈ Finset.range K, a k * W k := by
    calc
      ∑ k ∈ Finset.range K, r k * W k
          = 2 * (2⁻¹ * ∑ k ∈ Finset.range K, r k * W k) := by ring
      _ ≤ 2 * (d 0 / a_neg1 + L * C / 2 * ∑ k ∈ Finset.range K, a k * W k) :=
        mul_le_mul_of_nonneg_left htele zero_le_two
      _ = 2 * d 0 / a_neg1 + L * C * ∑ k ∈ Finset.range K, a k * W k := by ring
  have hsum_aW_nonneg : 0 ≤ ∑ k ∈ Finset.range K, a k * W k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k).le (weightingSeq_pos hL hA ha_neg1 ha k).le
  have hnum_nonneg : 0 ≤ 2 * d 0 / a_neg1 + L * C * ∑ k ∈ Finset.range K, a k * W k := by
    have hd0 : 0 ≤ 2 * d 0 / a_neg1 := div_nonneg (mul_nonneg zero_le_two (hd 0)) ha_neg1.le
    have hLC : 0 ≤ L * C * ∑ k ∈ Finset.range K, a k * W k :=
      mul_nonneg (mul_nonneg hL hC) hsum_aW_nonneg
    linarith
  have hmin_What :
      r_min ≤ (2 * d 0 / a_neg1 + L * C * ∑ k ∈ Finset.range K, a k * W k) / W_hat := by
    rw [le_div_iff₀ hWhat_pos]
    exact hmin_sum.trans hsum_le
  have hdiv_KW :
      (2 * d 0 / a_neg1 + L * C * ∑ k ∈ Finset.range K, a k * W k) / W_hat ≤
        (2 * d 0 / a_neg1 + L * C * ∑ k ∈ Finset.range K, a k * W k) /
          ((K : ℝ) * W (K - 1)) :=
    div_le_div_of_nonneg_left hnum_nonneg hKW_pos hKW_le
  have hrhs_eq :
      (2 * d 0 / a_neg1 + L * C * ∑ k ∈ Finset.range K, a k * W k) / ((K : ℝ) * W (K - 1)) =
        2 * d 0 / (a_neg1 * (K : ℝ) * W (K - 1)) +
          L * C / ((K : ℝ) * W (K - 1)) * ∑ k ∈ Finset.range K, a k * W k := by
    ring
  exact (hmin_What.trans hdiv_KW).trans_eq hrhs_eq

/-- Equivalence between `(Finset.range K).inf'` and `sInf (r '' Set.Iio K)` for $K \ge 1$. -/
theorem inf'_range_eq_sInf_image_Iio (r : ℕ → ℝ) {K : ℕ} (hK : 0 < K) :
    (Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne') r =
      sInf (r '' Set.Iio K) := by
  rw [← Finset.coe_range K, ← Finset.inf'_eq_csInf_image]

/-- `sInf` formulation of **Lemma 3.3** (`\label{lem_weighting_sequence}`, equation (3.5)). -/
theorem lem_weighting_sequence_sInf {L A C a_neg1 : ℝ} {r d a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k) (ha0 : a 0 ≤ a_neg1) (hanti : Antitone a)
    (hd : ∀ k, 0 ≤ d k)
    (hrec : ∀ k : ℕ,
      a k / 2 * r k ≤ (1 + (a k) ^ 2 * L * A) * d k - d (k + 1) + L * C * (a k) ^ 2 / 2)
    {K : ℕ} (hK : 0 < K) :
    sInf (r '' Set.Iio K) ≤
      2 * d 0 / (a_neg1 * (K : ℝ) * weightingSeq L A a_neg1 a (K - 1)) +
        L * C / ((K : ℝ) * weightingSeq L A a_neg1 a (K - 1)) *
          ∑ k ∈ Finset.range K, a k * weightingSeq L A a_neg1 a k := by
  rw [← inf'_range_eq_sInf_image_Iio r hK]
  exact lem_weighting_sequence hL hA hC ha_neg1 ha ha0 hanti hd hrec hK

end WeightingSequence

/-! ### Section 3.1 & Lemma 3.5: Probabilistic iterate selection -/

section IterateSelection

/-- Iterate selection probability distribution
$\mathbb{P}(R_K = k) := \frac{W_k}{\sum_{i=0}^{K-1} W_i}$
for $k \in \{0, \dots, K-1\}$ (Section 3.1, equation (3.37) `\label{eq_weighting_iterate}`,
line 556). -/
def iterateSelectionProb (L A a_neg1 : ℝ) (a : ℕ → ℝ) (K k : ℕ) : ℝ :=
  weightingSeq L A a_neg1 a k / ∑ i ∈ Finset.range K, weightingSeq L A a_neg1 a i

/-- Defining formula for `iterateSelectionProb` (equation (3.37)). -/
theorem iterateSelectionProb_def (L A a_neg1 : ℝ) (a : ℕ → ℝ) (K k : ℕ) :
    iterateSelectionProb L A a_neg1 a K k =
      weightingSeq L A a_neg1 a k / ∑ i ∈ Finset.range K, weightingSeq L A a_neg1 a i := rfl

/-- Each selection probability $\mathbb{P}(R_K = k)$ is strictly positive for $K \ge 1$. -/
theorem iterateSelectionProb_pos {L A a_neg1 : ℝ} {a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k)
    {K : ℕ} (hK : 0 < K) (k : ℕ) :
    0 < iterateSelectionProb L A a_neg1 a K k := by
  refine div_pos (weightingSeq_pos hL hA ha_neg1 ha k) ?_
  exact Finset.sum_pos (fun i _ ↦ weightingSeq_pos hL hA ha_neg1 ha i)
    (Finset.nonempty_range_iff.2 hK.ne')

/-- The selection probabilities $\mathbb{P}(R_K = k)$ sum to $1$ over $k \in \{0, \dots, K-1\}$
for any $K \ge 1$. -/
theorem sum_iterateSelectionProb_eq_one {L A a_neg1 : ℝ} {a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k)
    {K : ℕ} (hK : 0 < K) :
    ∑ k ∈ Finset.range K, iterateSelectionProb L A a_neg1 a K k = 1 := by
  have hsum_pos : 0 < ∑ i ∈ Finset.range K, weightingSeq L A a_neg1 a i :=
    Finset.sum_pos (fun i _ ↦ weightingSeq_pos hL hA ha_neg1 ha i)
      (Finset.nonempty_range_iff.2 hK.ne')
  simp only [iterateSelectionProb, ← Finset.sum_div]
  exact div_self hsum_pos.ne'

/-- Expectation $\mathbb{E}[r_{R_K}] := \sum_{k=0}^{K-1} \mathbb{P}(R_K = k) r_k$ of a sequence
$\{r_k\}$ evaluated at the randomly selected iterate index $R_K \in \{0, \dots, K-1\}$
(Section 3.1, equation (3.39), line 566). -/
def expectedSelectedIterate (L A a_neg1 : ℝ) (a : ℕ → ℝ) (K : ℕ) (r : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, iterateSelectionProb L A a_neg1 a K k * r k

/-- Defining formula for `expectedSelectedIterate`. -/
theorem expectedSelectedIterate_def (L A a_neg1 : ℝ) (a : ℕ → ℝ) (K : ℕ) (r : ℕ → ℝ) :
    expectedSelectedIterate L A a_neg1 a K r =
      ∑ k ∈ Finset.range K, iterateSelectionProb L A a_neg1 a K k * r k := rfl

/-- Formula $\mathbb{E}[r_{R_K}] = \frac{1}{\hat{W}_K} \sum_{k=0}^{K-1} r_k W_k$
(equation (3.39), line 566). -/
theorem expectedSelectedIterate_eq_div_sum (L A a_neg1 : ℝ) (a : ℕ → ℝ) (K : ℕ) (r : ℕ → ℝ) :
    expectedSelectedIterate L A a_neg1 a K r =
      (∑ k ∈ Finset.range K, r k * weightingSeq L A a_neg1 a k) /
        ∑ i ∈ Finset.range K, weightingSeq L A a_neg1 a i := by
  unfold expectedSelectedIterate iterateSelectionProb
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The minimum $\min_{0 \le k \le K-1} r_k$ is bounded above by the random-iterate expectation
$\mathbb{E}[r_{R_K}]$. -/
theorem inf'_range_le_expectedSelectedIterate {L A a_neg1 : ℝ} {a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k)
    (r : ℕ → ℝ) {K : ℕ} (hK : 0 < K) :
    (Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne') r ≤
      expectedSelectedIterate L A a_neg1 a K r := by
  let r_min := (Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne') r
  calc
    r_min = (∑ k ∈ Finset.range K, iterateSelectionProb L A a_neg1 a K k) * r_min := by
      rw [sum_iterateSelectionProb_eq_one hL hA ha_neg1 ha hK, one_mul]
    _ = ∑ k ∈ Finset.range K, iterateSelectionProb L A a_neg1 a K k * r_min :=
      Finset.sum_mul _ _ _
    _ ≤ ∑ k ∈ Finset.range K, iterateSelectionProb L A a_neg1 a K k * r k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le r hk)
        (iterateSelectionProb_pos hL hA ha_neg1 ha hK k).le
    _ = expectedSelectedIterate L A a_neg1 a K r := rfl

/-- **Lemma 3.5** (`\label{lem_weighting_sequence_random}`, equation (3.38), lines 552–573):
under the assumptions of Lemma 3.3, for any $K \ge 1$ and $R_K \in \{0, \dots, K-1\}$ distributed
according to equation (3.37),
$\mathbb{E}[r_{R_K}] \le \frac{2 d_0}{a_{-1} K W_{K-1}} +
\frac{L C}{K W_{K-1}} \sum_{k=0}^{K-1} a_k W_k$. -/
theorem lem_weighting_sequence_random {L A C a_neg1 : ℝ} {r d a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k) (ha0 : a 0 ≤ a_neg1) (hanti : Antitone a)
    (hd : ∀ k, 0 ≤ d k)
    (hrec : ∀ k : ℕ,
      a k / 2 * r k ≤ (1 + (a k) ^ 2 * L * A) * d k - d (k + 1) + L * C * (a k) ^ 2 / 2)
    {K : ℕ} (hK : 0 < K) :
    expectedSelectedIterate L A a_neg1 a K r ≤
      2 * d 0 / (a_neg1 * (K : ℝ) * weightingSeq L A a_neg1 a (K - 1)) +
        L * C / ((K : ℝ) * weightingSeq L A a_neg1 a (K - 1)) *
          ∑ k ∈ Finset.range K, a k * weightingSeq L A a_neg1 a k := by
  let W := weightingSeq L A a_neg1 a
  let W_hat := ∑ k ∈ Finset.range K, W k
  have hKW_pos : 0 < (K : ℝ) * W (K - 1) :=
    mul_pos (Nat.cast_pos.2 hK) (weightingSeq_pos hL hA ha_neg1 ha (K - 1))
  have hKW_le : (K : ℝ) * W (K - 1) ≤ W_hat :=
    mul_weightingSeq_le_sum_weightingSeq hL hA ha_neg1 ha ha0 hanti K
  have hWhat_pos : 0 < W_hat := hKW_pos.trans_le hKW_le
  have htele : 2⁻¹ * ∑ k ∈ Finset.range K, r k * W k ≤
      d 0 / a_neg1 + L * C / 2 * ∑ k ∈ Finset.range K, a k * W k :=
    half_sum_mul_weightingSeq_le hL hA ha_neg1 ha hd hrec K
  have hsum_le : ∑ k ∈ Finset.range K, r k * W k ≤
      2 * d 0 / a_neg1 + L * C * ∑ k ∈ Finset.range K, a k * W k := by
    calc
      ∑ k ∈ Finset.range K, r k * W k
          = 2 * (2⁻¹ * ∑ k ∈ Finset.range K, r k * W k) := by ring
      _ ≤ 2 * (d 0 / a_neg1 + L * C / 2 * ∑ k ∈ Finset.range K, a k * W k) :=
        mul_le_mul_of_nonneg_left htele zero_le_two
      _ = 2 * d 0 / a_neg1 + L * C * ∑ k ∈ Finset.range K, a k * W k := by ring
  have hsum_aW_nonneg : 0 ≤ ∑ k ∈ Finset.range K, a k * W k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k).le (weightingSeq_pos hL hA ha_neg1 ha k).le
  have hnum_nonneg : 0 ≤ 2 * d 0 / a_neg1 + L * C * ∑ k ∈ Finset.range K, a k * W k := by
    have hd0 : 0 ≤ 2 * d 0 / a_neg1 := div_nonneg (mul_nonneg zero_le_two (hd 0)) ha_neg1.le
    have hLC : 0 ≤ L * C * ∑ k ∈ Finset.range K, a k * W k :=
      mul_nonneg (mul_nonneg hL hC) hsum_aW_nonneg
    linarith
  have hexp_What :
      expectedSelectedIterate L A a_neg1 a K r ≤
        (2 * d 0 / a_neg1 + L * C * ∑ k ∈ Finset.range K, a k * W k) / W_hat := by
    rw [expectedSelectedIterate_eq_div_sum]
    exact div_le_div_of_nonneg_right hsum_le hWhat_pos.le
  have hdiv_KW :
      (2 * d 0 / a_neg1 + L * C * ∑ k ∈ Finset.range K, a k * W k) / W_hat ≤
        (2 * d 0 / a_neg1 + L * C * ∑ k ∈ Finset.range K, a k * W k) /
          ((K : ℝ) * W (K - 1)) :=
    div_le_div_of_nonneg_left hnum_nonneg hKW_pos hKW_le
  have hrhs_eq :
      (2 * d 0 / a_neg1 + L * C * ∑ k ∈ Finset.range K, a k * W k) / ((K : ℝ) * W (K - 1)) =
        2 * d 0 / (a_neg1 * (K : ℝ) * W (K - 1)) +
          L * C / ((K : ℝ) * W (K - 1)) * ∑ k ∈ Finset.range K, a k * W k := by
    ring
  exact (hexp_What.trans hdiv_KW).trans_eq hrhs_eq

/-- Discrete probability measure $\nu_K$ on $\mathbb{N}$ modelling the random iterate index
$R_K \in \{0, \dots, K-1\}$ with mass
$\nu_K(\{k\}) = \mathbb{P}(R_K = k) = \frac{W_k}{\sum_{i=0}^{K-1} W_i}$ for $k < K$
(Section 3.1, equation (3.37) `\label{eq_weighting_iterate}`). -/
def iterateSelectionMeasure (L A a_neg1 : ℝ) (a : ℕ → ℝ) (K : ℕ) : Measure ℕ :=
  ∑ k ∈ Finset.range K,
    ENNReal.ofReal (iterateSelectionProb L A a_neg1 a K k) • Measure.dirac k

/-- Defining formula for `iterateSelectionMeasure`. -/
theorem iterateSelectionMeasure_def (L A a_neg1 : ℝ) (a : ℕ → ℝ) (K : ℕ) :
    iterateSelectionMeasure L A a_neg1 a K =
      ∑ k ∈ Finset.range K,
        ENNReal.ofReal (iterateSelectionProb L A a_neg1 a K k) • Measure.dirac k := rfl

private lemma finset_sum_dirac_univ {s : Finset ℕ} {w : ℕ → ℝ} :
    (∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac k) Set.univ =
      ∑ k ∈ s, ENNReal.ofReal (w k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]
    simp

/-- For any $K \ge 1$ and positive weighting sequence, `iterateSelectionMeasure` is a probability
measure on $\mathbb{N}$ (equation (3.37)). -/
theorem isProbabilityMeasure_iterateSelectionMeasure {L A a_neg1 : ℝ} {a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k)
    {K : ℕ} (hK : 0 < K) :
    IsProbabilityMeasure (iterateSelectionMeasure L A a_neg1 a K) := by
  constructor
  rw [iterateSelectionMeasure, finset_sum_dirac_univ, ← ENNReal.ofReal_sum_of_nonneg
    (fun k _ ↦ (iterateSelectionProb_pos hL hA ha_neg1 ha hK k).le),
    sum_iterateSelectionProb_eq_one hL hA ha_neg1 ha hK, ENNReal.ofReal_one]

private lemma integrable_finset_sum_dirac {s : Finset ℕ} {w : ℕ → ℝ} {r : ℕ → ℝ} :
    Integrable r (∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine integrable_add_measure.2 ⟨?_, ih⟩
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma integral_finset_sum_dirac {s : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k)
    (r : ℕ → ℝ) :
    ∫ k, r k ∂(∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac k) =
      ∑ k ∈ s, w k * r k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_int : Integrable r (ENNReal.ofReal (w a) • Measure.dirac a) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure ha_int integrable_finset_sum_dirac,
      ih (fun k hk ↦ hw k (Finset.mem_insert_of_mem hk)),
      integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (hw a (Finset.mem_insert_self a s)), smul_eq_mul]

/-- Expectation of $r : \mathbb{N} \to \mathbb{R}$ under `iterateSelectionMeasure` equals
`expectedSelectedIterate`: $\int k, r(k)\, d\nu_K = \sum_{k=0}^{K-1} \mathbb{P}(R_K = k) r_k$. -/
theorem integral_iterateSelectionMeasure_eq {L A a_neg1 : ℝ} {a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k)
    {K : ℕ} (hK : 0 < K) (r : ℕ → ℝ) :
    ∫ k, r k ∂iterateSelectionMeasure L A a_neg1 a K =
      expectedSelectedIterate L A a_neg1 a K r :=
  integral_finset_sum_dirac (fun k _ ↦ (iterateSelectionProb_pos hL hA ha_neg1 ha hK k).le) r

private lemma finset_sum_dirac_compl_eq_zero {s : Finset ℕ} {w : ℕ → ℝ} :
    (∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac k) ((s : Set ℕ)ᶜ) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h2 : (∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac k)
        (((insert a s : Finset ℕ) : Set ℕ)ᶜ) = 0 := by
      refine measure_mono_null ?_ ih
      intro x hx hx_mem
      exact hx (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hx_mem)))
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, h2, add_zero]
    simp

/-- Fubini/product-measure identity for an independent iterate-selection random variable $R_K$:
$$\mathbb{E}_{\omega, R_K}[f(R_K, \omega)] =
\int_{(\omega, k)} f(k, \omega)\, d(\mu \otimes \nu_K) =
\sum_{k=0}^{K-1} \mathbb{P}(R_K = k)\, \mathbb{E}_\omega[f(k, \omega)]$$
(Section 3.1, Corollary 3.6 and Remark 4.2). -/
theorem integral_prod_iterateSelectionMeasure_eq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L A a_neg1 : ℝ} {a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k)
    {K : ℕ} (hK : 0 < K) {f : ℕ → Ω → ℝ}
    (hf : ∀ k, Integrable (f k) μ) :
    ∫ p : Ω × ℕ, f p.2 p.1 ∂(μ.prod (iterateSelectionMeasure L A a_neg1 a K)) =
      expectedSelectedIterate L A a_neg1 a K (fun k ↦ ∫ ω, f k ω ∂μ) := by
  let ν := iterateSelectionMeasure L A a_neg1 a K
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_iterateSelectionMeasure hL hA ha_neg1 ha hK
  have hmeas_sum :
      AEStronglyMeasurable
        (fun p : Ω × ℕ ↦ ∑ k ∈ Finset.range K,
          Set.indicator {q : Ω × ℕ | q.2 = k} (fun q ↦ f k q.1) p)
        (μ.prod ν) := by
    refine Finset.aestronglyMeasurable_fun_sum (Finset.range K) fun k _ ↦ ?_
    have h1 : AEStronglyMeasurable (fun q : Ω × ℕ ↦ f k q.1) (μ.prod ν) :=
      (hf k).aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact h1.indicator (measurable_snd (measurableSet_singleton k))
  have hae_mem : ∀ᵐ p ∂(μ.prod ν), p.2 ∈ Finset.range K := by
    have hnull : ν (((Finset.range K : Finset ℕ) : Set ℕ)ᶜ) = 0 :=
      finset_sum_dirac_compl_eq_zero
    have hprod_null : (μ.prod ν) (Prod.snd ⁻¹' ((Finset.range K : Finset ℕ) : Set ℕ)ᶜ) = 0 := by
      rw [← Set.univ_prod, Measure.prod_prod, hnull, mul_zero]
    rw [ae_iff]
    exact hprod_null
  have hmeas_prod : AEStronglyMeasurable (fun p : Ω × ℕ ↦ f p.2 p.1) (μ.prod ν) := by
    refine hmeas_sum.congr ?_
    filter_upwards [hae_mem] with p hp
    rw [Finset.sum_eq_single p.2]
    · simp [Set.indicator]
    · intro k _ hk
      simp [Set.indicator, hk.symm]
    · intro hnot
      exact absurd hp hnot
  have hint_prod : Integrable (fun p : Ω × ℕ ↦ f p.2 p.1) (μ.prod ν) := by
    rw [integrable_prod_iff' hmeas_prod]
    exact ⟨Eventually.of_forall fun k ↦ hf k, integrable_finset_sum_dirac⟩
  rw [integral_prod_symm _ hint_prod]
  exact integral_iterateSelectionMeasure_eq hL hA ha_neg1 ha hK (fun k ↦ ∫ ω, f k ω ∂μ)

end IterateSelection

end Papers.arxiv_2208_11879
