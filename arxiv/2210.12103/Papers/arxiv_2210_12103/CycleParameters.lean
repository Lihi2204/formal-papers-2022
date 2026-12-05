module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Delcourt, Reaz Huq, Pawel Pralat,
   "Almost All 9-Regular Graphs Have a Modulo-5 Orientation", arXiv:2210.12103,
   https://arxiv.org/abs/2210.12103, DOI: https://doi.org/10.37236/12513. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12103.Definitions

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Cycle Parameters $\lambda_k, \mu_k, \delta_k$ and Small Subgraph Conditioning Series

This module defines the asymptotic cycle-count parameters appearing in the small subgraph
conditioning method for `9`-regular pairings (Section 2, lines 667–727 of Delcourt–Huq–Prałat,
`arXiv:2210.12103`), indexed by `i : ℕ` corresponding to cycle length `k = i + 1`:

1. **Cycle parameters**:
   * `lambdaCycle i` ($\lambda_{i+1} = \frac{8^{i+1}}{2(i+1)}$),
   * `muCycle i` ($\mu_{i+1} = \frac{1}{2(i+1)}\bigl(8^{i+1} + (-16/9)^{i+1}\bigr)$),
   * `deltaCycle i` ($\delta_{i+1} = (-2/9)^{i+1}$),
   satisfying $\mu_{i+1} = \lambda_{i+1}(1 + \delta_{i+1})$ and $1 + \delta_{i+1} > 0$ for all
   `i : ℕ`.
2. **Even-binomial generating identity (`sum_two_mul_choose_two_mul_pow_two_mul`)**:
   for every $k \ge 1$ and $x \in \mathbb{R}$,
   $$\sum_{i=0}^{\lfloor k/2 \rfloor} 2 \binom{k}{2i} x^{2i} = (1 + x)^k + (1 - x)^k,$$
   yielding the exact cycle-orientation sum identity
   $$\frac{1}{2k}\left(\frac{28}{9}\right)^k \sum_{i=0}^{\lfloor k/2 \rfloor} 2 \binom{k}{2i}
     \left(\frac{11}{7}\right)^{2i} = \mu_k.$$
3. **Logarithmic series identity (`hasSum_lambdaCycle_mul_deltaCycle_sq`,
   `exp_tsum_lambdaCycle_mul_deltaCycle_sq`)**:
   $$\sum_{i=0}^{\infty} \lambda_{i+1} \delta_{i+1}^2
     = \sum_{k=1}^{\infty} \frac{8^k}{2k} \left(\frac{4}{81}\right)^k
     = \log\left(\frac{9}{7}\right), \qquad
     \exp\left(\sum_{i=0}^{\infty} \lambda_{i+1} \delta_{i+1}^2\right) = \frac{9}{7}.$$

## Main declarations

* `Papers.arxiv_2210_12103.lambdaCycle`, `Papers.arxiv_2210_12103.muCycle`,
  `Papers.arxiv_2210_12103.deltaCycle`.
* `Papers.arxiv_2210_12103.muCycle_eq_lambdaCycle_mul_one_add_deltaCycle`,
  `Papers.arxiv_2210_12103.one_add_deltaCycle_pos`.
* `Papers.arxiv_2210_12103.cycleOrientSinkCount`,
  `Papers.arxiv_2210_12103.sum_cycleOrientSinkCount_eq_muCycle`.
* `Papers.arxiv_2210_12103.hasSum_lambdaCycle_mul_deltaCycle_sq`,
  `Papers.arxiv_2210_12103.exp_tsum_lambdaCycle_mul_deltaCycle_sq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Section 2,
Equations `(669)`–`(727)`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2210_12103

/-! ### 1. Cycle Parameters $\lambda_{i+1}$, $\mu_{i+1}$, $\delta_{i+1}$ -/

/-- Asymptotic Poisson mean $\lambda_{i+1} = \frac{8^{i+1}}{2(i+1)}$ for cycles of length
`i + 1` in $\mathcal{P}_{2m, 9}$. -/
noncomputable def lambdaCycle (i : ℕ) : ℝ :=
  (8 : ℝ) ^ (i + 1) / (2 * ((i + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `lambdaCycle`. -/
lemma lambdaCycle_def (i : ℕ) :
    lambdaCycle i = (8 : ℝ) ^ (i + 1) / (2 * ((i + 1 : ℕ) : ℝ)) :=
  rfl

/-- Asymptotic tilted mean $\mu_{i+1} = \frac{1}{2(i+1)}\bigl(8^{i+1} + (-16/9)^{i+1}\bigr)$ for
cycles of length `i + 1` weighted by valid modulo-`5` orientations. -/
noncomputable def muCycle (i : ℕ) : ℝ :=
  (1 / (2 * ((i + 1 : ℕ) : ℝ))) * ((8 : ℝ) ^ (i + 1) + (-(16 / 9 : ℝ)) ^ (i + 1))

/-- Relative cycle-tilting perturbation $\delta_{i+1} = (-2/9)^{i+1}$ satisfying
$\mu_{i+1} = \lambda_{i+1}(1 + \delta_{i+1})$. -/
noncomputable def deltaCycle (i : ℕ) : ℝ :=
  (-(2 / 9 : ℝ)) ^ (i + 1)

/-- Positivity of $\lambda_{i+1}$ for every `i : ℕ`. -/
lemma lambdaCycle_pos (i : ℕ) : 0 < lambdaCycle i := by
  dsimp only [lambdaCycle]
  positivity

/-- Exact relation $\mu_{i+1} = \lambda_{i+1}(1 + \delta_{i+1})$ for every `i : ℕ`. -/
theorem muCycle_eq_lambdaCycle_mul_one_add_deltaCycle (i : ℕ) :
    muCycle i = lambdaCycle i * (1 + deltaCycle i) := by
  dsimp only [muCycle, lambdaCycle, deltaCycle]
  have hmul : (8 : ℝ) ^ (i + 1) * (-(2 / 9 : ℝ)) ^ (i + 1) = (-(16 / 9 : ℝ)) ^ (i + 1) := by
    rw [← mul_pow]
    congr 1
    norm_num
  have hden : (2 * ((i + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [hden]
  linarith [hmul]

/-- Uniform positivity bound $1 + \delta_{i+1} \ge 7 / 9 > 0$ for every `i : ℕ`, ensuring
$\delta_{i+1} \ne -1$ for all cycle lengths. -/
theorem seven_ninths_le_one_add_deltaCycle (i : ℕ) :
    (7 / 9 : ℝ) ≤ 1 + deltaCycle i := by
  dsimp only [deltaCycle]
  have habs : |(-(2 / 9 : ℝ)) ^ (i + 1)| ≤ 2 / 9 := by
    rw [abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 9)]
    exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith [(abs_le.mp habs).1]

/-- Strict positivity $0 < 1 + \delta_{i+1}$ for every `i : ℕ`. -/
lemma one_add_deltaCycle_pos (i : ℕ) : 0 < 1 + deltaCycle i := by
  linarith [seven_ninths_le_one_add_deltaCycle i]

/-- Positivity of $\mu_{i+1}$ for every `i : ℕ`. -/
lemma muCycle_pos (i : ℕ) : 0 < muCycle i := by
  rw [muCycle_eq_lambdaCycle_mul_one_add_deltaCycle]
  exact mul_pos (lambdaCycle_pos i) (one_add_deltaCycle_pos i)

/-! ### 2. Alternating-Sink Cycle Orientation Sum Identity -/

/-- Number of cycle orientations of a `k`-cycle having `i` cycle-sinks (and `i` cycle-sources),
namely $a_i = 2 \binom{k}{2i}$. -/
def cycleOrientSinkCount (k i : ℕ) : ℕ :=
  2 * k.choose (2 * i)

/-- Definitional unfolding of `cycleOrientSinkCount`. -/
lemma cycleOrientSinkCount_def (k i : ℕ) :
    cycleOrientSinkCount k i = 2 * k.choose (2 * i) :=
  rfl

/-- Even-degree binomial identity: for every $k \in \mathbb{N}$ and $x \in \mathbb{R}$,
$$\sum_{i=0}^{\lfloor k/2 \rfloor} 2 \binom{k}{2i} x^{2i} = (1 + x)^k + (1 - x)^k.$$ -/
theorem sum_two_mul_choose_two_mul_pow_two_mul (k : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range (k / 2 + 1), 2 * (k.choose (2 * i) : ℝ) * x ^ (2 * i) =
      (1 + x) ^ k + (1 - x) ^ k := by
  rw [add_comm 1 x, sub_eq_add_neg, add_comm 1 (-x), add_pow x 1 k, add_pow (-x) 1 k,
    ← Finset.sum_add_distrib]
  have hterm : ∀ s ∈ Finset.range (k + 1),
      (x ^ s * (1 : ℝ) ^ (k - s) * (k.choose s : ℝ)) +
        ((-x) ^ s * (1 : ℝ) ^ (k - s) * (k.choose s : ℝ)) =
      if Even s then 2 * (k.choose s : ℝ) * x ^ s else 0 := by
    intro s _
    simp only [one_pow, mul_one]
    rcases Nat.even_or_odd s with hev | hodd
    · simp only [hev, ↓reduceIte, hev.neg_pow]
      ring
    · simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte, hodd.neg_pow]
      ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_bij (s := Finset.range (k / 2 + 1))
    (t := (Finset.range (k + 1)).filter Even) (fun i _ ↦ 2 * i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, even_two_mul i⟩
  · intro i₁ _ i₂ _ heq
    omega
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_range] at hs
    rcases hs.2 with ⟨i, rfl⟩
    exact ⟨i, Finset.mem_range.mpr (by omega), by ring⟩
  · intro i _
    ring

/-- Exact tilted-cycle generating identity (lines 703–715 of `arXiv:2210.12103`):
for every `r : ℕ` (`k = r + 1`),
$$\frac{1}{2(r+1)}\left(\frac{28}{9}\right)^{r+1}
  \sum_{i=0}^{\lfloor (r+1)/2 \rfloor} a_i \left(\frac{11}{7}\right)^{2i} = \mu_{r+1}.$$ -/
theorem sum_cycleOrientSinkCount_eq_muCycle (r : ℕ) :
    (1 / (2 * ((r + 1 : ℕ) : ℝ))) * ((28 / 9 : ℝ) ^ (r + 1)) *
      (∑ i ∈ Finset.range ((r + 1) / 2 + 1),
        (cycleOrientSinkCount (r + 1) i : ℝ) * ((11 / 7 : ℝ) ^ (2 * i))) =
      muCycle r := by
  have hsum :
      ∑ i ∈ Finset.range ((r + 1) / 2 + 1),
        (cycleOrientSinkCount (r + 1) i : ℝ) * ((11 / 7 : ℝ) ^ (2 * i)) =
      (1 + (11 / 7 : ℝ)) ^ (r + 1) + (1 - (11 / 7 : ℝ)) ^ (r + 1) := by
    rw [← sum_two_mul_choose_two_mul_pow_two_mul (r + 1) (11 / 7 : ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [cycleOrientSinkCount]
    push_cast
    ring
  rw [hsum]
  have h1 : (1 + (11 / 7 : ℝ)) = 18 / 7 := by norm_num
  have h2 : (1 - (11 / 7 : ℝ)) = -(4 / 7) := by norm_num
  rw [h1, h2, mul_add, mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]
  have hp1 : (28 / 9 : ℝ) * (18 / 7 : ℝ) = 8 := by norm_num
  have hp2 : (28 / 9 : ℝ) * (-(4 / 7 : ℝ)) = -(16 / 9) := by norm_num
  rw [hp1, hp2]
  dsimp only [muCycle]
  ring

/-! ### 3. Logarithmic Series $\sum_{i=0}^{\infty} \lambda_{i+1}\delta_{i+1}^2 = \log(9/7)$ -/

/-- Termwise algebraic identity
$\lambda_{i+1} \delta_{i+1}^2 = \frac{1}{2} \cdot \frac{(32/81)^{i+1}}{i + 1}$. -/
lemma lambdaCycle_mul_deltaCycle_sq_eq (i : ℕ) :
    lambdaCycle i * (deltaCycle i) ^ 2 =
      (1 / 2 : ℝ) * ((32 / 81 : ℝ) ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) := by
  dsimp only [lambdaCycle, deltaCycle]
  have hpow : ((-(2 / 9 : ℝ)) ^ (i + 1)) ^ 2 = (4 / 81 : ℝ) ^ (i + 1) := by
    rw [← pow_mul, mul_comm, pow_mul]
    congr 1
    norm_num
  rw [hpow]
  have hprod : (8 : ℝ) ^ (i + 1) * (4 / 81 : ℝ) ^ (i + 1) = (32 / 81 : ℝ) ^ (i + 1) := by
    rw [← mul_pow]
    congr 1
    norm_num
  have hden : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  linarith [hprod]

/-- Exact convergent series for the small subgraph conditioning variance parameter:
$$\sum_{i=0}^{\infty} \lambda_{i+1} \delta_{i+1}^2 = \log\left(\frac{9}{7}\right).$$ -/
theorem hasSum_lambdaCycle_mul_deltaCycle_sq :
    HasSum (fun i : ℕ ↦ lambdaCycle i * (deltaCycle i) ^ 2) (Real.log (9 / 7)) := by
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one
    (x := (32 / 81 : ℝ)) (by norm_num)).mul_left (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (-Real.log (1 - 32 / 81)) = Real.log (9 / 7) := by
    have h1 : (1 - (32 / 81 : ℝ)) = (7 / 9 : ℝ) ^ 2 := by norm_num
    rw [h1, Real.log_pow, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num)]
    ring
  rw [hval] at hlog
  convert hlog using 1
  ext i
  rw [lambdaCycle_mul_deltaCycle_sq_eq i, Nat.cast_add_one]

/-- Summability of $\lambda_{i+1} \delta_{i+1}^2$. -/
theorem summable_lambdaCycle_mul_deltaCycle_sq :
    Summable (fun i : ℕ ↦ lambdaCycle i * (deltaCycle i) ^ 2) :=
  hasSum_lambdaCycle_mul_deltaCycle_sq.summable

/-- Exponential variance identity matching the second-moment ratio $9/7$:
$$\exp\left(\sum_{i=0}^{\infty} \lambda_{i+1} \delta_{i+1}^2\right) = \frac{9}{7}.$$ -/
theorem exp_tsum_lambdaCycle_mul_deltaCycle_sq :
    Real.exp (∑' i : ℕ, lambdaCycle i * (deltaCycle i) ^ 2) = 9 / 7 := by
  rw [hasSum_lambdaCycle_mul_deltaCycle_sq.tsum_eq, Real.exp_log (by norm_num)]

end Papers.arxiv_2210_12103
