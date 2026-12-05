module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Frank,
   "Moment Generating Stirling Numbers and Applications", arXiv:2206.08837,
   https://arxiv.org/abs/2206.08837. Original paper copyright (c) 2022 Ludwig Frank,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Papers.arxiv_2206_08837.Basic
public import Papers.arxiv_2206_08837.Inversion
public import Papers.arxiv_2206_08837.MarkovChainPassage
public import Papers.arxiv_2206_08837.MarkovChainMoments
public import Papers.arxiv_2206_08837.MarkovPassageMoments

/-!
# Central Moments of Discrete Distributions and Recurrence Times (Theorems 3.7--3.8)

Central-moment and factorial-moment identities on $\{0, 1, 2, \dots\}$ via moment generating
Stirling numbers of the second kind (Ludwig Frank, *Moment Generating Stirling Numbers and
Applications*, `arXiv:2206.08837`, Section 3, Theorems 3.7--3.8, lines 864--938), together with
the repaired form of Theorem 3.8f and a compiling counterexample to its unshifted formula.

## Main declarations

- `discreteMoment`, `discreteCentralMoment`, `discreteFactorialMoment`: moments $M_m(X)$,
  central moments $C_m(X)$, and factorial moments $F_m(X)$ on $\{0, 1, 2, \dots\}$.
- `discreteMoment_eq_sum_factorialMoment`, `discreteCentralMoment_eq_sum_moment`:
  Eqs. `\label{n_29}` and `\label{n_30}`.
- `discreteCentralMoment_eq_sum_factorialMoment`: Theorem 3.7.
- `binomialMoment`, `poissonMoment`, `discreteUniformMoment`, `shiftedPhaseTypeMoment`:
  ordinary moments (`\label{a48}`, line 901, line 903).
- `binomialCentralMoment`, `poissonCentralMoment`, `negBinomialCentralMoment`,
  `altNegBinomialCentralMoment`, `discreteUniformCentralMoment`,
  `shiftedPhaseTypeCentralMoment`, `recurrenceLeftCentralMoment_one`:
  Theorem 3.8a--g (lines 906--935).
- `erratum_centralMoment_phd_counterexample`:
  compiling counterexample for the unshifted printed formula in Theorem 3.8f.

## Source correspondence

Source file: `main.tex`, Section 3 (lines 864--938):

- Eqs. `\label{n_29}`--`\label{n_30}` (lines 868--869): `discreteMoment_eq_sum_factorialMoment`,
  `discreteCentralMoment_eq_sum_moment`.
- Theorem 3.7 (`\label{n_3_31}`, lines 872--876): `discreteCentralMoment_eq_sum_factorialMoment`.
- Eqs. `\label{a48}`--`\label{a47}` and line 901 (lines 888--903): `binomialMoment`,
  `poissonMoment`, `discreteUniformMoment`, `shiftedPhaseTypeMoment`.
- Theorem 3.8a--g (lines 905--936): `binomialCentralMoment`, `poissonCentralMoment`,
  `negBinomialCentralMoment`, `altNegBinomialCentralMoment`, `discreteUniformCentralMoment`,
  `shiftedPhaseTypeCentralMoment`, `recurrenceLeftCentralMoment_one`.

## Formalization Notes

1. Line 901 (`M_m(X_N)`): the binomial coefficient $\binom{N}{r+1}$ has dummy index $r$ instead
   of $j$; formalized with $\binom{N}{j+1}$.
2. Theorem 3.8f (lines 920--927): for $X_{\mathbf{a},\mathbf{A}} \sim PH_D(\mathbf{a},\mathbf{A})$
   on $\{0, 1, 2, \dots\}$, $M_1(X_{\mathbf{a},\mathbf{A}}) = \mathbf{a}(\mathbf{I}-\mathbf{A})^{-1}
   \mathbf{e}$ and $C_m(X_{\mathbf{a},\mathbf{A}}) = (1 - \mathbf{a}\mathbf{e})(-M_1)^m +
   \mathbf{a}\sum_{j=0}^m b_{m,j,1-M_1} \mathbf{A}^j (\mathbf{I}-\mathbf{A})^{-j}\mathbf{e}$
   (the printed formula shifts $X_{\mathbf{a},\mathbf{A}}$ by $+1$, writing $1 - M_1$,
   $b_{m,j,2-M_1}$, and $1 + \mathbf{a}(\mathbf{I}-\mathbf{A})^{-1}\mathbf{e}$).
   See `erratum_centralMoment_phd_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2206_08837

open scoped Finset Matrix.Norms.Operator
open ProbabilityTheory MeasureTheory Matrix

/-! ### Moments, factorial moments, and central moments on $\{0, 1, 2, \dots\}$ -/

section DiscreteMoments

/-- Ordinary $m$-th moment $M_m(X) = \sum_{n=0}^{\infty} n^m P(X = n)$ for a discrete random
variable on $\{0, 1, 2, \dots\}$ with probability mass function `p`. -/
noncomputable def discreteMoment (p : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ m * p n

/-- Central $m$-th moment $C_m(X) = \sum_{n=0}^{\infty} (n - M_1(X))^m P(X = n)$ for a discrete
random variable on $\{0, 1, 2, \dots\}$ with probability mass function `p`. -/
noncomputable def discreteCentralMoment (p : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) - discreteMoment p 1) ^ m * p n

/-- Factorial $m$-th moment $F_m(X) = \sum_{n=0}^{\infty} n(n-1)\cdots(n-m+1) P(X = n)$ for a
discrete random variable on $\{0, 1, 2, \dots\}$ with probability mass function `p`. -/
noncomputable def discreteFactorialMoment (p : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑' n : ℕ, (n.descFactorial m : ℝ) * p n

private lemma integral_pmf_nat_eq_tsum (p : PMF ℕ) (f : ℕ → ℝ)
    (hs : Summable (fun n : ℕ ↦ f n * (p n).toReal)) :
    (∫ n : ℕ, f n ∂p.toMeasure) = ∑' n : ℕ, f n * (p n).toReal := by
  rw [← Measure.sum_smul_dirac p.toMeasure,
    integral_sum_dirac_eq_tsum (fun n ↦ measure_ne_top p.toMeasure {n})]
  · refine tsum_congr fun n ↦ ?_
    simp [PMF.toMeasure_apply_singleton, mul_comm]
  · refine hs.norm.congr fun n ↦ ?_
    simp [PMF.toMeasure_apply_singleton, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]

/-- Bridge between `discreteMoment` and Mathlib's `ProbabilityTheory.moment` on `PMF.toMeasure`. -/
theorem discreteMoment_eq_moment_pmf (p : PMF ℕ) (m : ℕ)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ m * (p n).toReal)) :
    discreteMoment (fun n ↦ (p n).toReal) m =
      ProbabilityTheory.moment (fun n : ℕ ↦ (n : ℝ)) m p.toMeasure := by
  rw [ProbabilityTheory.moment]
  exact (integral_pmf_nat_eq_tsum p (fun n : ℕ ↦ (n : ℝ) ^ m) hs).symm

/-- Bridge between `discreteCentralMoment` and Mathlib's `ProbabilityTheory.centralMoment`. -/
theorem discreteCentralMoment_eq_centralMoment_pmf (p : PMF ℕ) (m : ℕ)
    (hs1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * (p n).toReal))
    (hsm : Summable (fun n : ℕ ↦ ((n : ℝ) - discreteMoment (fun n ↦ (p n).toReal) 1) ^ m *
      (p n).toReal)) :
    discreteCentralMoment (fun n ↦ (p n).toReal) m =
      ProbabilityTheory.centralMoment (fun n : ℕ ↦ (n : ℝ)) m p.toMeasure := by
  have hmean : p.toMeasure[fun n : ℕ ↦ (n : ℝ)] = discreteMoment (fun n ↦ (p n).toReal) 1 := by
    have h1 := discreteMoment_eq_moment_pmf p 1 hs1
    simpa [ProbabilityTheory.moment_one] using h1.symm
  rw [ProbabilityTheory.centralMoment]
  have hfun : (((fun n : ℕ ↦ (n : ℝ)) - fun _ ↦ p.toMeasure[fun n : ℕ ↦ (n : ℝ)]) ^ m) =
      fun n : ℕ ↦ ((n : ℝ) - discreteMoment (fun n ↦ (p n).toReal) 1) ^ m := by
    ext n; simp [hmean]
  rw [hfun]
  exact (integral_pmf_nat_eq_tsum p _ hsm).symm

private lemma natCast_pow_eq_sum_descFactorial (n m : ℕ) :
    (n : ℝ) ^ m = ∑ j ∈ Finset.range (m + 1),
      momentStirlingSecond m j 0 * ((j.factorial : ℝ)⁻¹ * (n.descFactorial j : ℝ)) := by
  have hpow : (n : ℝ) ^ m =
      ∑ j ∈ Finset.range (m + 1), (n.choose j : ℝ) * momentStirlingSecond m j 0 := by
    simpa using add_pow_eq_sum_choose_mul_momentStirlingSecond m n (0 : ℝ)
  rw [hpow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp [hj]

private lemma summable_descFactorial_mul {p : ℕ → ℝ}
    (hp : ∀ m : ℕ, Summable (fun n : ℕ ↦ (n : ℝ) ^ m * p n)) (j : ℕ) :
    Summable (fun n : ℕ ↦ (n.descFactorial j : ℝ) * p n) := by
  have hdom : Summable (fun n : ℕ ↦ ‖(n : ℝ) ^ j * p n‖) := (hp j).norm
  refine (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_).of_norm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    Nat.abs_cast, abs_pow, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact_mod_cast Nat.descFactorial_le_pow n j

/-- Equation `\label{n_29}`: for a discrete random variable on $\{0, 1, 2, \dots\}$ with existing
moments of all orders,
$$M_m(X) = \sum_{j=0}^{m} b_{m,j,0} \cdot \frac{1}{j!} \cdot F_j(X).$$ -/
theorem discreteMoment_eq_sum_factorialMoment {p : ℕ → ℝ}
    (hp : ∀ m : ℕ, Summable (fun n : ℕ ↦ (n : ℝ) ^ m * p n)) (m : ℕ) :
    discreteMoment p m =
      ∑ j ∈ Finset.range (m + 1),
        momentStirlingSecond m j 0 * (j.factorial : ℝ)⁻¹ * discreteFactorialMoment p j := by
  rw [discreteMoment]
  have hterm : (fun n : ℕ ↦ (n : ℝ) ^ m * p n) =
      fun n : ℕ ↦ ∑ j ∈ Finset.range (m + 1),
        (momentStirlingSecond m j 0 * (j.factorial : ℝ)⁻¹) * ((n.descFactorial j : ℝ) * p n) := by
    ext n
    rw [natCast_pow_eq_sum_descFactorial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hterm, Summable.tsum_finsetSum (s := Finset.range (m + 1))
    fun j _ ↦ (summable_descFactorial_mul hp j).mul_left _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Summable.tsum_mul_left _ (summable_descFactorial_mul hp j), discreteFactorialMoment]

/-- Equation `\label{n_30}`: for a discrete random variable on $\{0, 1, 2, \dots\}$ with existing
moments of all orders,
$$C_m(X) = \sum_{j=0}^{m} \binom{m}{j} \cdot (-M_1(X))^{m-j} \cdot M_j(X).$$ -/
theorem discreteCentralMoment_eq_sum_moment {p : ℕ → ℝ}
    (hp : ∀ m : ℕ, Summable (fun n : ℕ ↦ (n : ℝ) ^ m * p n)) (m : ℕ) :
    discreteCentralMoment p m =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * (-discreteMoment p 1) ^ (m - j) * discreteMoment p j := by
  rw [discreteCentralMoment]
  have hterm : (fun n : ℕ ↦ ((n : ℝ) - discreteMoment p 1) ^ m * p n) =
      fun n : ℕ ↦ ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : ℝ) * (-discreteMoment p 1) ^ (m - j)) * ((n : ℝ) ^ j * p n) := by
    ext n
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hterm, Summable.tsum_finsetSum (s := Finset.range (m + 1))
    fun j _ ↦ (hp j).mul_left _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Summable.tsum_mul_left _ (hp j)]
  rfl

/-- Theorem 3.7: for a discrete random variable $X$ on $\{0, 1, 2, \dots\}$
with existing moments of all orders and $m \ge 0$,
$$C_m(X) = \sum_{j=0}^{m} b_{m, j, -M_1(X)} \cdot \frac{1}{j!} \cdot F_j(X).$$ -/
theorem discreteCentralMoment_eq_sum_factorialMoment {p : ℕ → ℝ}
    (hp : ∀ m : ℕ, Summable (fun n : ℕ ↦ (n : ℝ) ^ m * p n)) (m : ℕ) :
    discreteCentralMoment p m =
      ∑ j ∈ Finset.range (m + 1),
        momentStirlingSecond m j (-discreteMoment p 1) *
          (j.factorial : ℝ)⁻¹ * discreteFactorialMoment p j := by
  rw [discreteCentralMoment_eq_sum_moment hp m]
  conv_lhs =>
    arg 2; ext j
    rw [discreteMoment_eq_sum_factorialMoment hp j]
  have hext : ∀ j ∈ Finset.range (m + 1),
      ((m.choose j : ℝ) * (-discreteMoment p 1) ^ (m - j) *
        ∑ i ∈ Finset.range (j + 1),
          momentStirlingSecond j i 0 * (i.factorial : ℝ)⁻¹ * discreteFactorialMoment p i) =
      ∑ i ∈ Finset.range (m + 1),
        ((m.choose j : ℝ) * (-discreteMoment p 1) ^ (m - j) * momentStirlingSecond j i 0) *
          ((i.factorial : ℝ)⁻¹ * discreteFactorialMoment p i) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc]
    refine Finset.sum_subset (M := ℝ) (Finset.range_mono (Nat.succ_le_succ hjm))
      fun i _ hi_not ↦ ?_
    have hlt : j < i := by simp only [Finset.mem_range, not_lt] at hi_not; omega
    rw [momentStirlingSecond_eq_zero_of_lt hlt]; ring
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, ← momentStirlingSecond_add_param m i (-discreteMoment p 1) (0 : ℝ),
    add_zero, ← mul_assoc]

/-- General shift lemma for central moments: if $M_j(X) = \sum_{s \in I} c_s \cdot b_{j, a_s, u_s}$
for all $j \le m$, then $C_m(X) = \sum_{s \in I} c_s \cdot b_{m, a_s, u_s - M_1(X)}$. -/
private lemma discreteCentralMoment_shift_of_moment_eq {p : ℕ → ℝ}
    (hp : ∀ m : ℕ, Summable (fun n : ℕ ↦ (n : ℝ) ^ m * p n))
    {ι : Type*} (I : Finset ι) (c : ι → ℝ) (a : ι → ℕ) (u : ι → ℝ) (m : ℕ)
    (hmom : ∀ j ≤ m, discreteMoment p j = ∑ s ∈ I, c s * momentStirlingSecond j (a s) (u s)) :
    discreteCentralMoment p m =
      ∑ s ∈ I, c s * momentStirlingSecond m (a s) (u s - discreteMoment p 1) := by
  rw [discreteCentralMoment_eq_sum_moment hp m]
  have hsub : ∀ j ∈ Finset.range (m + 1),
      ((m.choose j : ℝ) * (-discreteMoment p 1) ^ (m - j) * discreteMoment p j) =
        ∑ s ∈ I, c s * ((m.choose j : ℝ) * (-discreteMoment p 1) ^ (m - j) *
          momentStirlingSecond j (a s) (u s)) := by
    intro j hj
    rw [hmom j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum, ← momentStirlingSecond_add_param m (a s) (-discreteMoment p 1) (u s),
    add_comm (-discreteMoment p 1) (u s), ← sub_eq_add_neg]

end DiscreteMoments

/-! ### Ordinary and central moments of standard discrete distributions (Theorem 3.8) -/

section StandardDistributions

/-- Binomial PMF $P(X_{n,p} = r) = \binom{n}{r} p^r (1-p)^{n-r}$ for $r \le n$ and $0$ otherwise. -/
def binomialPmf (n : ℕ) (p : ℝ) (r : ℕ) : ℝ :=
  if r ≤ n then (n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r) else 0

lemma summable_pow_mul_binomialPmf (n : ℕ) (p : ℝ) (m : ℕ) :
    Summable (fun r : ℕ ↦ (r : ℝ) ^ m * binomialPmf n p r) := by
  refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun r hr ↦ ?_
  have hgt : ¬r ≤ n := by simp only [Finset.mem_range, not_lt] at hr; omega
  simp [binomialPmf, hgt]

/-- Equation `\label{a48}`: for $X_{n,p} \sim B(n, p)$,
$M_m(X_{n,p}) = \sum_{j=0}^{n} b_{m,j,0} \cdot \binom{n}{j} \cdot p^j$. -/
theorem binomialMoment (n : ℕ) (p : ℝ) (m : ℕ) :
    discreteMoment (binomialPmf n p) m =
      ∑ j ∈ Finset.range (n + 1), momentStirlingSecond m j 0 * (n.choose j : ℝ) * p ^ j := by
  rw [discreteMoment, tsum_eq_sum (s := Finset.range (n + 1)) fun r hr ↦ by
    have hgt : ¬r ≤ n := by simp only [Finset.mem_range, not_lt] at hr; omega
    simp [binomialPmf, hgt]]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      (r : ℝ) ^ m * binomialPmf n p r =
        ∑ j ∈ Finset.range (n + 1),
          (momentStirlingSecond m j 0 * (n.choose j : ℝ) * p ^ j) *
            ((n - j).choose (r - j) : ℝ) * p ^ (r - j) * (1 - p) ^ (n - r) *
            (if j ≤ r then 1 else 0) := by
    intro r hr
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [binomialPmf, hrn, ↓reduceIte]
    have hpow : (r : ℝ) ^ m =
        ∑ j ∈ Finset.range (m + 1), (r.choose j : ℝ) * momentStirlingSecond m j 0 := by
      simpa using add_pow_eq_sum_choose_mul_momentStirlingSecond m r (0 : ℝ)
    rw [hpow, Finset.sum_mul]
    have hsub : ∀ j ∈ Finset.range (m + 1),
        (r.choose j : ℝ) * momentStirlingSecond m j 0 * ((n.choose r : ℝ) * p ^ r *
          (1 - p) ^ (n - r)) =
        ∑ j' ∈ Finset.range (n + 1),
          if j' = j then
            (momentStirlingSecond m j 0 * (n.choose j : ℝ) * p ^ j) *
              ((n - j).choose (r - j) : ℝ) * p ^ (r - j) * (1 - p) ^ (n - r) *
              (if j ≤ r then 1 else 0)
          else 0 := by
      intro j _
      rw [Finset.sum_ite_eq']
      split_ifs with hjn hjr
      · have hch : n.choose r * r.choose j = n.choose j * (n - j).choose (r - j) :=
          Nat.choose_mul hjr
        have hp : p ^ r = p ^ j * p ^ (r - j) := by rw [← pow_add, Nat.add_sub_of_le hjr]
        have hch_r : (n.choose r : ℝ) * (r.choose j : ℝ) =
            (n.choose j : ℝ) * ((n - j).choose (r - j) : ℝ) := by exact_mod_cast hch
        calc (r.choose j : ℝ) * momentStirlingSecond m j 0 *
              ((n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r))
            = momentStirlingSecond m j 0 * ((n.choose r : ℝ) * (r.choose j : ℝ)) *
                p ^ r * (1 - p) ^ (n - r) := by ring
          _ = momentStirlingSecond m j 0 * ((n.choose j : ℝ) * ((n - j).choose (r - j) : ℝ)) *
                (p ^ j * p ^ (r - j)) * (1 - p) ^ (n - r) := by rw [hch_r, hp]
          _ = (momentStirlingSecond m j 0 * (n.choose j : ℝ) * p ^ j) *
                ((n - j).choose (r - j) : ℝ) * p ^ (r - j) * (1 - p) ^ (n - r) * 1 := by ring
      · have hch0 : r.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch0]
      · have hjr' : r < j := by simp only [Finset.mem_range, not_lt] at hjn; omega
        have hch0 : r.choose j = 0 := Nat.choose_eq_zero_of_lt hjr'
        simp [hch0]
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_ite_eq]
    by_cases hjm : j ∈ Finset.range (m + 1)
    · simp [hjm]
    · simp only [hjm, ↓reduceIte]
      have hgt : m < j := by simp only [Finset.mem_range] at hjm; omega
      rw [momentStirlingSecond_eq_zero_of_lt hgt]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsum_r : (∑ r ∈ Finset.range (n + 1),
        (momentStirlingSecond m j 0 * (n.choose j : ℝ) * p ^ j) *
          ((n - j).choose (r - j) : ℝ) * p ^ (r - j) * (1 - p) ^ (n - r) *
          (if j ≤ r then 1 else 0)) =
      (momentStirlingSecond m j 0 * (n.choose j : ℝ) * p ^ j) *
        ∑ s ∈ Finset.range (n - j + 1),
          ((n - j).choose s : ℝ) * p ^ s * (1 - p) ^ ((n - j) - s) := by
    rw [Finset.mul_sum]
    have hsplit_r : Finset.range (n + 1) = Finset.range j ∪ Finset.Icc j n := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    rw [hsplit_r, Finset.sum_union (Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Icc] at hr1 hr2; omega)]
    have hzero_lt : (∑ r ∈ Finset.range j,
          (momentStirlingSecond m j 0 * (n.choose j : ℝ) * p ^ j) *
            ((n - j).choose (r - j) : ℝ) * p ^ (r - j) * (1 - p) ^ (n - r) *
            (if j ≤ r then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hlt : ¬j ≤ r := by simp only [Finset.mem_range] at hr; omega
      simp [hlt]
    rw [hzero_lt, zero_add]
    refine Finset.sum_nbij' (fun r ↦ r - j) (fun s ↦ s + j)
      (fun r hr ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega)
      (fun s hs ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hs ⊢; omega)
      (fun r hr ↦ by simp only [Finset.mem_Icc] at hr; omega)
      (fun s _ ↦ by omega)
      (fun r hr ↦ ?_)
    have hjr : j ≤ r := (Finset.mem_Icc.mp hr).1
    simp only [hjr, ↓reduceIte, mul_one]
    have hsub_eq : n - j - (r - j) = n - r := by omega
    rw [hsub_eq]; ring
  have hbin : (∑ s ∈ Finset.range (n - j + 1),
      ((n - j).choose s : ℝ) * p ^ s * (1 - p) ^ ((n - j) - s)) = (p + (1 - p)) ^ (n - j) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsum_r, hbin, add_sub_cancel, one_pow, mul_one]

/-- First moment of the binomial distribution: $M_1(X_{n,p}) = n p$. -/
lemma binomialMoment_one (n : ℕ) (p : ℝ) :
    discreteMoment (binomialPmf n p) 1 = (n : ℝ) * p := by
  rw [binomialMoment]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', momentStirlingSecond_zero_right, zero_pow one_ne_zero, zero_mul,
      zero_mul, add_zero, Finset.sum_range_succ']
    have hzero : (∑ j ∈ Finset.range n,
          momentStirlingSecond 1 (j + 1 + 1) 0 * ((n + 1).choose (j + 1 + 1) : ℝ) *
            p ^ (j + 1 + 1)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [momentStirlingSecond_eq_zero_of_lt (by omega : 1 < j + 1 + 1), zero_mul, zero_mul]
    rw [hzero, zero_add, momentStirlingSecond_self 1 (0 : ℝ), Nat.choose_one_right]
    push_cast; ring

/-- Theorem 3.8a (line 907): for $X_{n,p} \sim B(n, p)$ and $m \ge 0$,
$$C_m(X_{n,p}) = \sum_{j=0}^{n} b_{m, j, -n p} \cdot \binom{n}{j} \cdot p^j.$$ -/
theorem binomialCentralMoment (n : ℕ) (p : ℝ) (m : ℕ) :
    discreteCentralMoment (binomialPmf n p) m =
      ∑ j ∈ Finset.range (n + 1),
        momentStirlingSecond m j (-(n : ℝ) * p) * (n.choose j : ℝ) * p ^ j := by
  have h := discreteCentralMoment_shift_of_moment_eq (summable_pow_mul_binomialPmf n p)
    (Finset.range (n + 1)) (fun j ↦ (n.choose j : ℝ) * p ^ j) (fun j ↦ j) (fun _ ↦ 0) m
    (fun j _ ↦ by
      rw [binomialMoment]; refine Finset.sum_congr rfl fun s _ ↦ by ring)
  rw [h, binomialMoment_one]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hparam : (0 : ℝ) - (n : ℝ) * p = -(n : ℝ) * p := by ring
  rw [hparam]; ring

/-- Poisson PMF $P(X_\lambda = n) = e^{-\lambda} \lambda^n / n!$. -/
noncomputable def poissonPmf (lam : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-lam) * (lam ^ n / (n.factorial : ℝ))

lemma summable_pow_mul_poissonPmf (lam : ℝ) (m : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ m * poissonPmf lam n) := by
  have hdom : Summable (fun n : ℕ ↦ Real.exp (-lam) * (∑ j ∈ Finset.range (m + 1),
      (momentStirlingSecond m j 0 * (j.factorial : ℝ)⁻¹ * lam ^ j) *
        ((n.descFactorial j : ℝ) / (n.factorial : ℝ) * lam ^ (n - j)))) := by
    refine (summable_sum fun j _ ↦ ?_).mul_left _
    have hs_tail : Summable (fun n : ℕ ↦ lam ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial lam
    rw [← summable_nat_add_iff j]
    have hshift : (fun n : ℕ ↦
          (momentStirlingSecond m j 0 * (j.factorial : ℝ)⁻¹ * lam ^ j) *
            (((n + j).descFactorial j : ℝ) / ((n + j).factorial : ℝ) * lam ^ (n + j - j))) =
        fun n : ℕ ↦
          (momentStirlingSecond m j 0 * (j.factorial : ℝ)⁻¹ * lam ^ j) *
            (lam ^ n / (n.factorial : ℝ)) := by
      ext n
      have hfac_nat : (n + j).factorial = n.factorial * (n + j).descFactorial j := by
        have h := (Nat.factorial_mul_descFactorial (Nat.le_add_left j n)).symm
        rwa [Nat.add_sub_cancel] at h
      have hfac : ((n + j).factorial : ℝ) = (n.factorial : ℝ) * ((n + j).descFactorial j : ℝ) := by
        exact_mod_cast hfac_nat
      have hdesc_ne : ((n + j).descFactorial j : ℝ) ≠ 0 := by
        intro h0
        have : ((n + j).factorial : ℝ) = 0 := by rw [hfac, h0, mul_zero]
        exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + j)) this
      have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [Nat.add_sub_cancel, hfac]
      congr 1
      field_simp [hdesc_ne, hfac_ne]
    rw [hshift]
    exact hs_tail.mul_left _
  have heq : (fun n : ℕ ↦ (n : ℝ) ^ m * poissonPmf lam n) =
      fun n : ℕ ↦ Real.exp (-lam) * (∑ j ∈ Finset.range (m + 1),
        (momentStirlingSecond m j 0 * (j.factorial : ℝ)⁻¹ * lam ^ j) *
          ((n.descFactorial j : ℝ) / (n.factorial : ℝ) * lam ^ (n - j))) := by
    ext n
    simp only [poissonPmf]
    rw [natCast_pow_eq_sum_descFactorial, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjn : j ≤ n
    · have hp : lam ^ n = lam ^ j * lam ^ (n - j) := by rw [← pow_add, Nat.add_sub_of_le hjn]
      rw [hp]; ring
    · have hd0 : n.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [hd0]
  rw [heq]
  exact hdom

/-- Equation `\label{a47}`: for $X_\lambda \sim \mathrm{Poi}(\lambda)$,
$M_m(X_\lambda) = \sum_{j=0}^{m} b_{m,j,0} \cdot \frac{\lambda^j}{j!}$. -/
theorem poissonMoment (lam : ℝ) (m : ℕ) :
    discreteMoment (poissonPmf lam) m =
      ∑ j ∈ Finset.range (m + 1), momentStirlingSecond m j 0 * (lam ^ j / (j.factorial : ℝ)) := by
  rw [discreteMoment_eq_sum_factorialMoment (summable_pow_mul_poissonPmf lam) m]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfac_eq : discreteFactorialMoment (poissonPmf lam) j = lam ^ j := by
    rw [discreteFactorialMoment]
    have hs := summable_descFactorial_mul (summable_pow_mul_poissonPmf lam) j
    rw [← hs.sum_add_tsum_nat_add j]
    have hzero : (∑ n ∈ Finset.range j, (n.descFactorial j : ℝ) * poissonPmf lam n) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hd0 : n.descFactorial j = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hn)
      simp [hd0]
    rw [hzero, zero_add]
    have hshift : (fun n : ℕ ↦ ((n + j).descFactorial j : ℝ) * poissonPmf lam (n + j)) =
        fun n : ℕ ↦ (Real.exp (-lam) * lam ^ j) * (lam ^ n / (n.factorial : ℝ)) := by
      ext n
      simp only [poissonPmf]
      have hfac_nat : (n + j).factorial = n.factorial * (n + j).descFactorial j := by
        have h := (Nat.factorial_mul_descFactorial (Nat.le_add_left j n)).symm
        rwa [Nat.add_sub_cancel] at h
      have hfac : ((n + j).factorial : ℝ) = (n.factorial : ℝ) * ((n + j).descFactorial j : ℝ) := by
        exact_mod_cast hfac_nat
      have hdesc_ne : ((n + j).descFactorial j : ℝ) ≠ 0 := by
        intro h0
        have : ((n + j).factorial : ℝ) = 0 := by rw [hfac, h0, mul_zero]
        exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + j)) this
      have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [pow_add lam n j, hfac]
      field_simp [hdesc_ne, hfac_ne]
    rw [hshift, Summable.tsum_mul_left _ (Real.summable_pow_div_factorial lam)]
    have hexp_sum : (∑' n : ℕ, lam ^ n / (n.factorial : ℝ)) = Real.exp lam := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hexp_sum, mul_comm (Real.exp (-lam)), mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, mul_one]
  rw [hfac_eq]; ring

/-- First moment of the Poisson distribution: $M_1(X_\lambda) = \lambda$. -/
lemma poissonMoment_one (lam : ℝ) : discreteMoment (poissonPmf lam) 1 = lam := by
  rw [poissonMoment, Finset.sum_range_succ', momentStirlingSecond_zero_right,
    zero_pow one_ne_zero, zero_mul, add_zero, Finset.sum_range_one,
    momentStirlingSecond_self 1 (0 : ℝ)]
  simp

/-- Theorem 3.8b (line 908): for $X_\lambda \sim \mathrm{Poi}(\lambda)$ and $m \ge 0$,
$$C_m(X_\lambda) = \sum_{j=0}^{m} b_{m, j, -\lambda} \cdot \frac{\lambda^j}{j!}.$$ -/
theorem poissonCentralMoment (lam : ℝ) (m : ℕ) :
    discreteCentralMoment (poissonPmf lam) m =
      ∑ j ∈ Finset.range (m + 1),
        momentStirlingSecond m j (-lam) * (lam ^ j / (j.factorial : ℝ)) := by
  have h := discreteCentralMoment_shift_of_moment_eq (summable_pow_mul_poissonPmf lam)
    (Finset.range (m + 1)) (fun j ↦ lam ^ j / (j.factorial : ℝ)) (fun j ↦ j) (fun _ ↦ 0) m
    (fun j hjm ↦ by
      rw [poissonMoment]
      have hcomm : (∑ s ∈ Finset.range (j + 1),
            momentStirlingSecond j s 0 * (lam ^ s / (s.factorial : ℝ))) =
          ∑ s ∈ Finset.range (j + 1),
            (lam ^ s / (s.factorial : ℝ)) * momentStirlingSecond j s 0 :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm]
      refine Finset.sum_subset (M := ℝ) (Finset.range_mono (Nat.succ_le_succ hjm))
        fun s _ hs_not ↦ ?_
      have hlt : j < s := by simp only [Finset.mem_range, not_lt] at hs_not; omega
      rw [momentStirlingSecond_eq_zero_of_lt hlt, mul_zero])
  rw [h, poissonMoment_one, zero_sub]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Discrete uniform PMF on $\{0, 1, \dots, N - 1\}$: $P(X_N = r) = 1/N$ for $r < N$ and $0$
otherwise. -/
noncomputable def discreteUniformPmf (N : ℕ) (r : ℕ) : ℝ :=
  if r < N then (N : ℝ)⁻¹ else 0

lemma summable_pow_mul_discreteUniformPmf (N : ℕ) (m : ℕ) :
    Summable (fun r : ℕ ↦ (r : ℝ) ^ m * discreteUniformPmf N r) := by
  refine summable_of_ne_finset_zero (s := Finset.range N) fun r hr ↦ ?_
  simp [discreteUniformPmf, Finset.mem_range.not.mp hr]

private lemma sum_range_choose_succ (N j : ℕ) :
    (∑ r ∈ Finset.range N, r.choose j) = N.choose (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

/-- Equation on line 901 (with index $j + 1$): for $X_N \sim \mathrm{Hom}(N)$ on
$\{0, 1, \dots, N - 1\}$,
$$M_m(X_N) = \frac{1}{N} \cdot \sum_{j=0}^{m} b_{m,j,0} \cdot \binom{N}{j+1}.$$ -/
theorem discreteUniformMoment (N : ℕ) (m : ℕ) :
    discreteMoment (discreteUniformPmf N) m =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1),
        momentStirlingSecond m j 0 * (N.choose (j + 1) : ℝ) := by
  rw [discreteMoment, tsum_eq_sum (s := Finset.range N) fun r hr ↦ by
    simp [discreteUniformPmf, Finset.mem_range.not.mp hr]]
  have hterm : ∀ r ∈ Finset.range N,
      (r : ℝ) ^ m * discreteUniformPmf N r =
        (N : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1),
          momentStirlingSecond m j 0 * (r.choose j : ℝ) := by
    intro r hr
    simp only [discreteUniformPmf, Finset.mem_range.mp hr, ↓reduceIte]
    have hpow : (r : ℝ) ^ m =
        ∑ j ∈ Finset.range (m + 1), (r.choose j : ℝ) * momentStirlingSecond m j 0 := by
      simpa using add_pow_eq_sum_choose_mul_momentStirlingSecond m r (0 : ℝ)
    rw [hpow, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  exact_mod_cast sum_range_choose_succ N j

/-- First moment of the discrete uniform distribution on $\{0, \dots, N - 1\}$ for $N \ge 1$:
$M_1(X_N) = \frac{N - 1}{2}$. -/
lemma discreteUniformMoment_one {N : ℕ} (hN : 1 ≤ N) :
    discreteMoment (discreteUniformPmf N) 1 = ((N : ℝ) - 1) / 2 := by
  rw [discreteUniformMoment, Finset.sum_range_succ', momentStirlingSecond_zero_right,
    zero_pow one_ne_zero, zero_mul, add_zero, Finset.sum_range_one,
    momentStirlingSecond_self 1 (0 : ℝ), Nat.factorial_one, Nat.cast_one, one_mul,
    Nat.choose_two_right]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((N * (N - 1) / 2 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    have heven : 2 ∣ N * (N - 1) := Nat.even_mul_pred_self N |>.two_dvd
    rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one,
      Nat.cast_ofNat]
  rw [hcast]
  field_simp [hN0]

/-- Theorem 3.8e (line 918): for $X_N \sim \mathrm{Hom}(N)$ with $N \ge 1$ and $m \ge 0$,
$$C_m(X_N) = \frac{1}{N} \cdot \sum_{j=0}^{m} b_{m, j, -\frac{N-1}{2}} \cdot \binom{N}{j+1}.$$ -/
theorem discreteUniformCentralMoment {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    discreteCentralMoment (discreteUniformPmf N) m =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1),
        momentStirlingSecond m j (-(((N : ℝ) - 1) / 2)) * (N.choose (j + 1) : ℝ) := by
  have h := discreteCentralMoment_shift_of_moment_eq (summable_pow_mul_discreteUniformPmf N)
    (Finset.range (m + 1)) (fun j ↦ (N : ℝ)⁻¹ * (N.choose (j + 1) : ℝ)) (fun j ↦ j)
    (fun _ ↦ 0) m (fun j hjm ↦ by
      rw [discreteUniformMoment, Finset.mul_sum]
      have hcomm : (∑ s ∈ Finset.range (j + 1),
            (N : ℝ)⁻¹ * (momentStirlingSecond j s 0 * (N.choose (s + 1) : ℝ))) =
          ∑ s ∈ Finset.range (j + 1),
            (N : ℝ)⁻¹ * (N.choose (s + 1) : ℝ) * momentStirlingSecond j s 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcomm]
      refine Finset.sum_subset (M := ℝ) (Finset.range_mono (Nat.succ_le_succ hjm))
        fun s _ hs_not ↦ ?_
      have hlt : j < s := by simp only [Finset.mem_range, not_lt] at hs_not; omega
      rw [momentStirlingSecond_eq_zero_of_lt hlt, mul_zero])
  rw [h, discreteUniformMoment_one hN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hparam : (0 : ℝ) - ((N : ℝ) - 1) / 2 = -(((N : ℝ) - 1) / 2) := by ring
  rw [hparam]; ring

/-! ### Central moments of negative binomial, alternating negative binomial, phase-type,
and $\mathcal{R}_1$ -/

/-- Theorem 3.8c (line 909): for the negative binomial random variable $X_{p,k}$ on
$\{k, k+1, \dots\}$ with moments given by `\label{n3_28}`,
$$C_m(X_{p,k}) = \sum_{j=0}^{m} \binom{j + k - 1}{k - 1} \cdot
b_{m, j, k \cdot (1 - \frac{1}{p})} \cdot \left(\frac{1-p}{p}\right)^j.$$ -/
theorem negBinomialCentralMoment {M M' : Type*} [Fintype M] [Fintype M']
    [Unique M] [Unique M'] (P_M : Matrix M M ℝ)
    (P_MM' : Matrix M M' ℝ) (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM : Summable (fun n : ℕ ↦ ‖P_M ^ n‖))
    (p : ℝ) (hp_mat : P_M default default = 1 - p)
    (hq_mat : P_M' default default = p) (hp0 : p ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    let pmf := fun n : ℕ ↦
      passageRightProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k n default default
    discreteCentralMoment pmf m =
      ∑ j ∈ Finset.range (m + 1),
        (((j + k - 1).choose (k - 1) : ℝ) *
          momentStirlingSecond m j ((k : ℝ) * (1 - 1 / p)) * ((1 - p) / p) ^ j) := by
  intro pmf
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  have hs_all (r : ℕ) : Summable (fun n : ℕ ↦ (n : ℝ) ^ r * pmf n) := by
    have hs := summable_passageRightProb P_M P_MM' P_M'M P_M' hP hPM hk r
    simpa [pmf, Matrix.smul_apply, smul_eq_mul] using
      summable_matrix_entry hs.norm default default
  have hmom (r : ℕ) : discreteMoment pmf r =
      ∑ j ∈ Finset.range (r + 1),
        (((j + k - 1).choose (k - 1) : ℝ) * momentStirlingSecond r j (k : ℝ) *
          ((1 - p) / p) ^ j) := by
    have h := passageRightMoment_negBinomial P_M P_MM' P_M'M P_M' hP hPM p
      hp_mat hq_mat hp0 hk r
    simpa [pmf, discreteMoment, passageRightMoment_def, matrix_tsum_apply
      (summable_passageRightProb P_M P_MM' P_M'M P_M' hP hPM hk r) default default,
      Matrix.smul_apply, smul_eq_mul] using h
  have hmom1 : discreteMoment pmf 1 = (k : ℝ) / p := by
    rw [hmom 1, Finset.sum_range_succ', Finset.sum_range_one]
    simp only [momentStirlingSecond_zero_right, momentStirlingSecond_self 1 (k : ℝ),
      pow_zero, pow_one, mul_one, zero_add, Nat.factorial_one, Nat.cast_one]
    have hk1 : 1 + k - 1 = k := by omega
    have hk2 : k - (k - 1) = 1 := by omega
    rw [hk1, ← Nat.choose_symm (Nat.sub_le k 1), hk2, Nat.choose_one_right, Nat.choose_self]
    field_simp [hp0]
    ring
  have hshift := discreteCentralMoment_shift_of_moment_eq hs_all (Finset.range (m + 1))
    (fun j ↦ ((j + k - 1).choose (k - 1) : ℝ) * ((1 - p) / p) ^ j) (fun j ↦ j)
    (fun _ ↦ (k : ℝ)) m (fun r hrm ↦ by
      rw [hmom r]
      have hcomm : (∑ j ∈ Finset.range (r + 1),
            ((j + k - 1).choose (k - 1) : ℝ) * momentStirlingSecond r j (k : ℝ) *
              ((1 - p) / p) ^ j) =
          ∑ j ∈ Finset.range (r + 1),
            ((j + k - 1).choose (k - 1) : ℝ) * ((1 - p) / p) ^ j *
              momentStirlingSecond r j (k : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcomm]
      refine Finset.sum_subset (M := ℝ) (Finset.range_mono (Nat.succ_le_succ hrm))
        fun j _ hj_not ↦ ?_
      have hlt : r < j := by simp only [Finset.mem_range, not_lt] at hj_not; omega
      rw [momentStirlingSecond_eq_zero_of_lt hlt, mul_zero])
  rw [hshift, hmom1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hparam : (k : ℝ) - (k : ℝ) / p = (k : ℝ) * (1 - 1 / p) := by field_simp [hp0]
  rw [hparam]; ring

/-- Theorem 3.8d (lines 911--916): for the alternating negative binomial random variable
$X_{p,q,k}$ with moments given by `\label{n3_27}`,
$$C_m(X_{p,q,k}) = \sum_{r=0}^{k-1} \binom{k-1}{r} \left(\frac{1-q}{q}\right)^r q^{k-1}
\sum_{j=0}^{m} b_{m, j, k + r - M_1(X_{p,q,k})} \binom{j+r}{j} \left(\frac{1-p}{p}\right)^j$$
with $M_1(X_{p,q,k}) = \frac{(k-1)(p-q) + k}{p}$. -/
theorem altNegBinomialCentralMoment {M M' : Type*} [Fintype M] [Fintype M']
    [Unique M] [Unique M'] (P_M : Matrix M M ℝ)
    (P_MM' : Matrix M M' ℝ) (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM : Summable (fun n : ℕ ↦ ‖P_M ^ n‖))
    (p q : ℝ) (hp_mat : P_M default default = 1 - p) (hp0 : p ≠ 0)
    (hq_mat : P_M' default default = q) (hq0 : q ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    let pmf := fun n : ℕ ↦
      passageRightProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k n default default
    discreteMoment pmf 1 = (((k : ℝ) - 1) * (p - q) + (k : ℝ)) / p ∧
    discreteCentralMoment pmf m =
      ∑ r ∈ Finset.range k, ((k - 1).choose r : ℝ) *
        ((1 - q) / q) ^ r * q ^ (k - 1) *
        ∑ j ∈ Finset.range (m + 1),
          momentStirlingSecond m j (((k + r : ℕ) : ℝ) - discreteMoment pmf 1) *
            ((j + r).choose j : ℝ) * ((1 - p) / p) ^ j := by
  intro pmf
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  have hs_all (r : ℕ) : Summable (fun n : ℕ ↦ (n : ℝ) ^ r * pmf n) := by
    have hs := summable_passageRightProb P_M P_MM' P_M'M P_M' hP hPM hk r
    simpa [pmf, Matrix.smul_apply, smul_eq_mul] using
      summable_matrix_entry hs.norm default default
  have hmom (n : ℕ) : discreteMoment pmf n =
      ∑ r ∈ Finset.range k, ((k - 1).choose r : ℝ) *
        ((1 - q) / q) ^ r * q ^ (k - 1) *
        ∑ j ∈ Finset.range (n + 1),
          (momentStirlingSecond n j ((k + r : ℕ) : ℝ) * ((j + r).choose j : ℝ) *
            ((1 - p) / p) ^ j) := by
    have h := passageRightMoment_twoState P_M P_MM' P_M'M P_M' hP hPM p q
      hp_mat hp0 hq_mat hq0 hk n
    simpa [pmf, discreteMoment, passageRightMoment_def, matrix_tsum_apply
      (summable_passageRightProb P_M P_MM' P_M'M P_M' hP hPM hk n) default default,
      Matrix.smul_apply, smul_eq_mul] using h
  have hmom1 : discreteMoment pmf 1 = (((k : ℝ) - 1) * (p - q) + (k : ℝ)) / p := by
    rw [hmom 1]
    have hinner : ∀ r ∈ Finset.range k,
        (∑ j ∈ Finset.range (1 + 1),
          momentStirlingSecond 1 j ((k + r : ℕ) : ℝ) * ((j + r).choose j : ℝ) *
            ((1 - p) / p) ^ j) =
        ((k + r : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) * ((1 - p) / p) := by
      intro r _
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [momentStirlingSecond_zero_right, momentStirlingSecond_self 1 ((k + r : ℕ) : ℝ),
        Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, mul_one]
      push_cast; ring
    have houter : (∑ r ∈ Finset.range k, ((k - 1).choose r : ℝ) *
          ((1 - q) / q) ^ r * q ^ (k - 1) *
          ∑ j ∈ Finset.range (1 + 1),
            momentStirlingSecond 1 j ((k + r : ℕ) : ℝ) * ((j + r).choose j : ℝ) *
              ((1 - p) / p) ^ j) =
        ∑ r ∈ Finset.range k, ((k - 1).choose r : ℝ) *
          ((1 - q) / q) ^ r * q ^ (k - 1) *
          (((k + r : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) * ((1 - p) / p)) :=
      Finset.sum_congr rfl fun r hr ↦ by rw [hinner r hr]
    rw [houter]
    have hsplit_sum : (∑ r ∈ Finset.range k, ((k - 1).choose r : ℝ) *
          ((1 - q) / q) ^ r * q ^ (k - 1) *
          (((k + r : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) * ((1 - p) / p))) =
        ((k : ℝ) + (1 - p) / p) *
          (∑ r ∈ Finset.range k, ((k - 1).choose r : ℝ) * ((1 - q) / q) ^ r * q ^ (k - 1)) +
        (1 + (1 - p) / p) *
          (∑ r ∈ Finset.range k, ((k - 1).choose r : ℝ) * (r : ℝ) *
            ((1 - q) / q) ^ r * q ^ (k - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      push_cast; ring
    have hbin1 : (∑ r ∈ Finset.range k,
          ((k - 1).choose r : ℝ) * ((1 - q) / q) ^ r * q ^ (k - 1)) = 1 := by
      have hsum_eq : (∑ r ∈ Finset.range k,
            ((k - 1).choose r : ℝ) * ((1 - q) / q) ^ r * q ^ (k - 1)) =
          (((1 - q) / q + 1) ^ (k - 1)) * q ^ (k - 1) := by
        have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk
        rw [← hk_sub, add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hsum_eq, ← mul_pow]
      have h1 : ((1 - q) / q + 1) * q = 1 := by field_simp [hq0]; ring
      rw [h1, one_pow]
    have hbin2 : (∑ r ∈ Finset.range k,
          ((k - 1).choose r : ℝ) * (r : ℝ) * ((1 - q) / q) ^ r * q ^ (k - 1)) =
        ((k : ℝ) - 1) * (1 - q) := by
      cases hk_eq : k - 1 with
      | zero =>
        have hk1 : k = 1 := by omega
        subst hk1; simp
      | succ d =>
        have hk_eq' : k = d + 2 := by omega
        subst hk_eq'
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
        have hterm2 : ∀ r ∈ Finset.range (d + 1),
            ((d + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) *
              ((1 - q) / q) ^ (r + 1) * q ^ (d + 1) =
            ((d + 1 : ℕ) : ℝ) * (1 - q) *
              ((d.choose r : ℝ) * ((1 - q) / q) ^ r * q ^ d) := by
          intro r _
          have hch : (d + 1).choose (r + 1) * (r + 1) = (d + 1) * d.choose r := by
            have hm := Nat.choose_mul (n := d + 1) (Nat.le_add_left 1 r)
            simpa only [Nat.choose_one_right, Nat.add_sub_cancel] using hm
          have hch_r : ((d + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
              ((d + 1 : ℕ) : ℝ) * (d.choose r : ℝ) := by exact_mod_cast hch
          rw [hch_r, pow_succ ((1 - q) / q), pow_succ q]
          have hq_cancel : (1 - q) / q * q = 1 - q := div_mul_cancel₀ _ hq0
          calc ((d + 1 : ℕ) : ℝ) * (d.choose r : ℝ) * (((1 - q) / q) ^ r * ((1 - q) / q)) *
                (q ^ d * q)
              = ((d + 1 : ℕ) : ℝ) * ((1 - q) / q * q) *
                  ((d.choose r : ℝ) * ((1 - q) / q) ^ r * q ^ d) := by ring
            _ = ((d + 1 : ℕ) : ℝ) * (1 - q) *
                  ((d.choose r : ℝ) * ((1 - q) / q) ^ r * q ^ d) := by rw [hq_cancel]
        rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum]
        have hbin_d : (∑ r ∈ Finset.range (d + 1),
              (d.choose r : ℝ) * ((1 - q) / q) ^ r * q ^ d) = 1 := by
          have hsum_eq : (∑ r ∈ Finset.range (d + 1),
                (d.choose r : ℝ) * ((1 - q) / q) ^ r * q ^ d) =
              (((1 - q) / q + 1) ^ d) * q ^ d := by
            rw [add_pow, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          rw [hsum_eq, ← mul_pow]
          have h1 : ((1 - q) / q + 1) * q = 1 := by field_simp [hq0]; ring
          rw [h1, one_pow]
        rw [hbin_d, mul_one]
        push_cast; ring
    rw [hsplit_sum, hbin1, hbin2, mul_one]
    field_simp [hp0]
    ring
  refine ⟨hmom1, ?_⟩
  let I := Finset.range k ×ˢ Finset.range (m + 1)
  have hshift := discreteCentralMoment_shift_of_moment_eq hs_all I
    (fun p' ↦ ((k - 1).choose p'.1 : ℝ) * ((1 - q) / q) ^ p'.1 * q ^ (k - 1) *
      (((p'.2 + p'.1).choose p'.2 : ℝ) * ((1 - p) / p) ^ p'.2))
    (fun p' ↦ p'.2) (fun p' ↦ ((k + p'.1 : ℕ) : ℝ)) m (fun n hnm ↦ by
      rw [hmom n, Finset.sum_product]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      have hcomm : (∑ j ∈ Finset.range (n + 1),
            ((k - 1).choose r : ℝ) * ((1 - q) / q) ^ r * q ^ (k - 1) *
              (momentStirlingSecond n j ((k + r : ℕ) : ℝ) * ((j + r).choose j : ℝ) *
                ((1 - p) / p) ^ j)) =
          ∑ j ∈ Finset.range (n + 1),
            ((k - 1).choose r : ℝ) * ((1 - q) / q) ^ r * q ^ (k - 1) *
              (((j + r).choose j : ℝ) * ((1 - p) / p) ^ j) *
              momentStirlingSecond n j ((k + r : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcomm]
      refine Finset.sum_subset (M := ℝ) (Finset.range_mono (Nat.succ_le_succ hnm))
        fun j _ hj_not ↦ ?_
      have hlt : n < j := by simp only [Finset.mem_range, not_lt] at hj_not; omega
      rw [momentStirlingSecond_eq_zero_of_lt hlt, mul_zero])
  rw [hshift, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Shifted discrete phase-type PMF on $\{0, 1, 2, \dots\}$:
$P(X_{\mathbf{a},\mathbf{A}} = 0) = 1 - \mathbf{a}\mathbf{e}$ and
$P(X_{\mathbf{a},\mathbf{A}} = n) = \mathbf{a}\mathbf{A}^{n-1}(\mathbf{I} - \mathbf{A})\mathbf{e}$
for $n \ge 1$. -/
noncomputable def shiftedPhaseTypePmf {d : Type*} [Fintype d] [DecidableEq d]
    (a : d → ℝ) (A : Matrix d d ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => 1 - ∑ i : d, a i
  | n + 1 => ∑ i : d, a i * ∑ j : d, (A ^ n * (1 - A)) i j

lemma summable_pow_mul_shiftedPhaseTypePmf {d : Type*} [Fintype d] [DecidableEq d]
    (a : d → ℝ) (A : Matrix d d ℝ) (hA : Summable (fun n : ℕ ↦ ‖A ^ n‖)) (m : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ m * shiftedPhaseTypePmf a A n) := by
  have hdom : Summable (fun n : ℕ ↦
      ((∑ i : d, |a i|) * (Fintype.card d : ℝ)) * ∑ r ∈ Finset.range (m + 1),
        ((m.choose r : ℝ) * ‖1 - A‖) * ((n : ℝ) ^ r * ‖A ^ n‖)) :=
    (summable_sum fun r _ ↦
      (summable_pow_mul_norm_pow_of_summable_norm_pow hA r).mul_left _).mul_left _
  have hbin (n : ℕ) : ((n + 1 : ℕ) : ℝ) ^ m * (‖A ^ n‖ * ‖1 - A‖) =
      ∑ r ∈ Finset.range (m + 1),
        ((m.choose r : ℝ) * ‖1 - A‖) * ((n : ℝ) ^ r * ‖A ^ n‖) := by
    push_cast; rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
  rw [← summable_nat_add_iff 1]
  refine (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_).of_norm
  rw [← hbin n]
  simp only [shiftedPhaseTypePmf, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
  rw [mul_comm (((n + 1 : ℕ) : ℝ) ^ m), ← mul_assoc,
    mul_right_comm ((∑ i : d, |a i|) * (Fintype.card d : ℝ))]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)) m)
  calc |∑ i : d, a i * ∑ j : d, (A ^ n * (1 - A)) i j|
      ≤ ∑ i : d, |a i * ∑ j : d, (A ^ n * (1 - A)) i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : d, |a i| * ((Fintype.card d : ℝ) * (‖A ^ n‖ * ‖1 - A‖)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |∑ j : d, (A ^ n * (1 - A)) i j|
            ≤ ∑ j : d, |(A ^ n * (1 - A)) i j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : d, (‖A ^ n‖ * ‖1 - A‖) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              simpa [Real.norm_eq_abs] using
                (Matrix.norm_apply_le_linfty_opNorm (A ^ n * (1 - A)) i j).trans
                  (Matrix.linfty_opNorm_mul _ _)
          _ = (Fintype.card d : ℝ) * (‖A ^ n‖ * ‖1 - A‖) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((∑ i : d, |a i|) * (Fintype.card d : ℝ)) * (‖A ^ n‖ * ‖1 - A‖) := by
        rw [← Finset.sum_mul, mul_assoc]

private lemma summable_matrix_of_norm_bound {d : Type*} [Fintype d] [DecidableEq d]
    {f : ℕ → Matrix d d ℝ} {g : ℕ → ℝ} (hg : Summable g) (hfg : ∀ n, ‖f n‖ ≤ g n) :
    Summable f := by
  change Summable (fun n (i : d) (k : d) ↦ f n i k)
  rw [Pi.summable]; intro i; rw [Pi.summable]; intro k
  refine (hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_).of_norm
  exact (Matrix.norm_apply_le_linfty_opNorm (f n) i k).trans (hfg n)

private lemma summable_norm_choose_smul_pow {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : Summable (fun n : ℕ ↦ ‖A ^ n‖)) (j : ℕ) :
    Summable (fun n : ℕ ↦ ‖(n.choose j : ℝ) • A ^ n‖) := by
  refine ((summable_pow_mul_norm_pow_of_summable_norm_pow hA j).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rw [norm_smul, Real.norm_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact_mod_cast (Nat.choose_le_descFactorial n j).trans (Nat.descFactorial_le_pow n j)

private lemma tsum_choose_smul_pow {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : Summable (fun n : ℕ ↦ ‖A ^ n‖)) (j : ℕ) :
    (∑' n : ℕ, (n.choose j : ℝ) • A ^ n) = A ^ j * (oneSubInv hA) ^ (j + 1) := by
  induction j with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, pow_zero, Matrix.one_mul,
      oneSubInv_eq_tsum_pow hA]
    rw [pow_one]
    rfl
  | succ j ihj =>
    have hsum_j : Summable (fun n : ℕ ↦ ‖(n.choose j : ℝ) • A ^ n‖) :=
      summable_norm_choose_smul_pow hA j
    have hsum_j1 : Summable (fun n : ℕ ↦ ‖(n.choose (j + 1) : ℝ) • A ^ n‖) :=
      summable_norm_choose_smul_pow hA (j + 1)
    have h0 := hsum_j1.of_norm.tsum_eq_zero_add
    simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_smul, zero_add] at h0
    have hpascal : (fun n : ℕ ↦ ((n + 1).choose (j + 1) : ℝ) • A ^ (n + 1)) =
        fun n : ℕ ↦ A * ((n.choose j : ℝ) • A ^ n) +
          A * ((n.choose (j + 1) : ℝ) • A ^ n) := by
      ext n
      rw [Nat.choose_succ_succ, Nat.cast_add, add_smul, pow_succ', Matrix.mul_smul,
        Matrix.mul_smul]
    have hs1 : Summable (fun n : ℕ ↦ A * ((n.choose j : ℝ) • A ^ n)) :=
      summable_matrix_of_norm_bound (hsum_j.mul_left ‖A‖) fun _ ↦ Matrix.linfty_opNorm_mul _ _
    have hs2 : Summable (fun n : ℕ ↦ A * ((n.choose (j + 1) : ℝ) • A ^ n)) :=
      summable_matrix_of_norm_bound (hsum_j1.mul_left ‖A‖) fun _ ↦ Matrix.linfty_opNorm_mul _ _
    have h0' : (∑' n : ℕ, (n.choose (j + 1) : ℝ) • A ^ n) =
        A * (A ^ j * (oneSubInv hA) ^ (j + 1)) +
          A * (∑' n : ℕ, (n.choose (j + 1) : ℝ) • A ^ n) := by
      calc (∑' n : ℕ, (n.choose (j + 1) : ℝ) • A ^ n)
          = ∑' n : ℕ, ((n + 1).choose (j + 1) : ℝ) • A ^ (n + 1) := h0
        _ = ∑' n : ℕ, (A * ((n.choose j : ℝ) • A ^ n) +
              A * ((n.choose (j + 1) : ℝ) • A ^ n)) := by rw [hpascal]
        _ = (∑' n : ℕ, A * ((n.choose j : ℝ) • A ^ n)) +
              (∑' n : ℕ, A * ((n.choose (j + 1) : ℝ) • A ^ n)) := hs1.tsum_add hs2
        _ = A * (∑' n : ℕ, (n.choose j : ℝ) • A ^ n) +
              A * (∑' n : ℕ, (n.choose (j + 1) : ℝ) • A ^ n) := by
            rw [tsum_matrix_mul_left A hsum_j, tsum_matrix_mul_left A hsum_j1]
        _ = A * (A ^ j * (oneSubInv hA) ^ (j + 1)) +
              A * (∑' n : ℕ, (n.choose (j + 1) : ℝ) • A ^ n) := by rw [ihj]
    have h1A : (1 - A) * (∑' n : ℕ, (n.choose (j + 1) : ℝ) • A ^ n) =
        A ^ (j + 1) * (oneSubInv hA) ^ (j + 1) := by
      calc (1 - A) * (∑' n : ℕ, (n.choose (j + 1) : ℝ) • A ^ n)
          = (∑' n : ℕ, (n.choose (j + 1) : ℝ) • A ^ n) -
              A * (∑' n : ℕ, (n.choose (j + 1) : ℝ) • A ^ n) := by
            rw [Matrix.sub_mul, Matrix.one_mul]
        _ = A * (A ^ j * (oneSubInv hA) ^ (j + 1)) := by
            conv_lhs => lhs; rw [h0']
            exact add_sub_cancel_right _ _
        _ = A ^ (j + 1) * (oneSubInv hA) ^ (j + 1) := by
            rw [← Matrix.mul_assoc, ← pow_succ']
    calc (∑' n : ℕ, (n.choose (j + 1) : ℝ) • A ^ n)
        = (oneSubInv hA * (1 - A)) * (∑' n : ℕ, (n.choose (j + 1) : ℝ) • A ^ n) := by
          rw [oneSubInv_mul_one_sub, Matrix.one_mul]
      _ = oneSubInv hA * ((1 - A) * (∑' n : ℕ, (n.choose (j + 1) : ℝ) • A ^ n)) := by
          rw [Matrix.mul_assoc]
      _ = oneSubInv hA * (A ^ (j + 1) * (oneSubInv hA) ^ (j + 1)) := by rw [h1A]
      _ = (oneSubInv hA * A ^ (j + 1)) * (oneSubInv hA) ^ (j + 1) := by
          simp only [Matrix.mul_assoc]
      _ = (A ^ (j + 1) * oneSubInv hA) * (oneSubInv hA) ^ (j + 1) := by
          rw [((commute_oneSubInv hA).symm.pow_right (j + 1)).symm.eq]
      _ = A ^ (j + 1) * (oneSubInv hA * (oneSubInv hA) ^ (j + 1)) := by
          simp only [Matrix.mul_assoc]
      _ = A ^ (j + 1) * (oneSubInv hA) ^ (j + 1 + 1) := by rw [← pow_succ']

/-- Ordinary moments of $X_{\mathbf{a},\mathbf{A}} \sim PH_D(\mathbf{a},\mathbf{A})$ on
$\{0, 1, 2, \dots\}$ (line 903):
$$M_m(X_{\mathbf{a},\mathbf{A}}) = (1 - \mathbf{a}\mathbf{e}) \cdot 0^m +
\sum_{i, k} a_i \left(\sum_{j=0}^{m} b_{m,j,1} \mathbf{A}^j
(\mathbf{I} - \mathbf{A})^{-j}\right)_{i,k}.$$ -/
theorem shiftedPhaseTypeMoment {d : Type*} [Fintype d] [DecidableEq d]
    (a : d → ℝ) (A : Matrix d d ℝ) (hA : Summable (fun n : ℕ ↦ ‖A ^ n‖)) (m : ℕ) :
    discreteMoment (shiftedPhaseTypePmf a A) m =
      (1 - ∑ i : d, a i) * (0 : ℝ) ^ m +
        ∑ i : d, a i * ∑ k : d,
          (∑ j ∈ Finset.range (m + 1),
            momentStirlingSecond m j (1 : ℝ) • (A ^ j * (oneSubInv hA) ^ j)) i k := by
  have hs := summable_pow_mul_shiftedPhaseTypePmf a A hA m
  rw [discreteMoment, hs.tsum_eq_zero_add]
  simp only [shiftedPhaseTypePmf, Nat.cast_zero]
  congr 1
  · ring
  have hpow_succ (n : ℕ) :
      ((n + 1 : ℕ) : ℝ) ^ m =
        ∑ j ∈ Finset.range (m + 1), momentStirlingSecond m j (1 : ℝ) * (n.choose j : ℝ) := by
    have h := add_pow_eq_sum_choose_mul_momentStirlingSecond m n (1 : ℝ)
    push_cast at h ⊢
    rw [h]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ m *
        ∑ i : d, a i * ∑ k : d, (A ^ n * (1 - A)) i k) =
      fun n : ℕ ↦ ∑ j ∈ Finset.range (m + 1), ∑ i : d, ∑ k : d,
        (momentStirlingSecond m j (1 : ℝ) * a i) *
          ((n.choose j : ℝ) * (A ^ n * (1 - A)) i k) := by
    ext n
    rw [hpow_succ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ by ring
  have hsum_entry (j : ℕ) (i k : d) :
      Summable (fun n : ℕ ↦ (n.choose j : ℝ) * (A ^ n * (1 - A)) i k) := by
    have hdom : Summable (fun n : ℕ ↦ (n : ℝ) ^ j * (‖A ^ n‖ * ‖1 - A‖)) := by
      simpa [mul_assoc] using
        (summable_pow_mul_norm_pow_of_summable_norm_pow hA j).mul_right ‖1 - A‖
    refine (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_).of_norm
    rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · have hch : n.choose j ≤ n ^ j :=
        (Nat.choose_le_descFactorial n j).trans (Nat.descFactorial_le_pow n j)
      exact_mod_cast hch
    · simpa [Real.norm_eq_abs] using
        (Matrix.norm_apply_le_linfty_opNorm (A ^ n * (1 - A)) i k).trans
          (Matrix.linfty_opNorm_mul _ _)
  rw [hterm, Summable.tsum_finsetSum (s := Finset.range (m + 1)) fun j _ ↦
      summable_sum fun i _ ↦ summable_sum fun k _ ↦ (hsum_entry j i k).mul_left _]
  simp_rw [Summable.tsum_finsetSum (s := Finset.univ) fun i _ ↦
      summable_sum fun k _ ↦ (hsum_entry _ i k).mul_left _]
  simp_rw [Summable.tsum_finsetSum (s := Finset.univ) fun k _ ↦
      (hsum_entry _ _ k).mul_left _]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
  rw [Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbinom_tsum : (∑' n : ℕ, (n.choose j : ℝ) * (A ^ n * (1 - A)) i k) =
      (A ^ j * (oneSubInv hA) ^ j) i k := by
    have hmul_comm : ∀ n : ℕ, A ^ n * (1 - A) = (1 - A) * A ^ n := fun n ↦ by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← pow_succ', ← pow_succ]
    have hsum_choose : Summable (fun n : ℕ ↦ ‖(n.choose j : ℝ) • A ^ n‖) :=
      summable_norm_choose_smul_pow hA j
    have hsum_sub : Summable (fun n : ℕ ↦ (1 - A) * ((n.choose j : ℝ) • A ^ n)) :=
      summable_matrix_of_norm_bound (hsum_choose.mul_left ‖1 - A‖) fun _ ↦
        Matrix.linfty_opNorm_mul _ _
    calc (∑' n : ℕ, (n.choose j : ℝ) * (A ^ n * (1 - A)) i k)
        = (∑' n : ℕ, ((n.choose j : ℝ) • ((1 - A) * A ^ n)) i k) := by
          refine tsum_congr fun n ↦ by rw [hmul_comm, Matrix.smul_apply, smul_eq_mul]
      _ = (∑' n : ℕ, (1 - A) * ((n.choose j : ℝ) • A ^ n)) i k := by
          rw [matrix_tsum_apply hsum_sub i k]
          refine tsum_congr fun n ↦ by rw [Matrix.mul_smul]
      _ = ((1 - A) * (A ^ j * (oneSubInv hA) ^ (j + 1))) i k := by
          rw [tsum_matrix_mul_left (1 - A) hsum_choose, tsum_choose_smul_pow hA j]
      _ = ((1 - A) * oneSubInv hA * (A ^ j * (oneSubInv hA) ^ j)) i k := by
          refine congrFun (congrFun ?_ i) k
          calc (1 - A) * (A ^ j * (oneSubInv hA) ^ (j + 1))
              = (1 - A) * (A ^ j * (oneSubInv hA * (oneSubInv hA) ^ j)) := by rw [pow_succ']
            _ = (1 - A) * ((A ^ j * oneSubInv hA) * (oneSubInv hA) ^ j) := by
                simp only [Matrix.mul_assoc]
            _ = (1 - A) * ((oneSubInv hA * A ^ j) * (oneSubInv hA) ^ j) := by
                rw [((commute_oneSubInv hA).symm.pow_right j).symm.eq]
            _ = (1 - A) * oneSubInv hA * (A ^ j * (oneSubInv hA) ^ j) := by
                simp only [Matrix.mul_assoc]
      _ = (A ^ j * (oneSubInv hA) ^ j) i k := by rw [one_sub_mul_oneSubInv, Matrix.one_mul]
  rw [Summable.tsum_mul_left _ (hsum_entry j i k), hbinom_tsum, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Repaired Theorem 3.8f (lines 920--927): for $X_{\mathbf{a},\mathbf{A}} \sim
PH_D(\mathbf{a},\mathbf{A})$ on $\{0, 1, 2, \dots\}$,
$M_1(X_{\mathbf{a},\mathbf{A}}) = \mathbf{a}(\mathbf{I} - \mathbf{A})^{-1}\mathbf{e}$ and
$$C_m(X_{\mathbf{a},\mathbf{A}}) = (1 - \mathbf{a}\mathbf{e})(-M_1)^m +
\mathbf{a} \cdot \sum_{j=0}^{m} b_{m,j,1-M_1} \mathbf{A}^j
(\mathbf{I} - \mathbf{A})^{-j}\mathbf{e}.$$ -/
theorem shiftedPhaseTypeCentralMoment {d : Type*} [Fintype d] [DecidableEq d]
    (a : d → ℝ) (A : Matrix d d ℝ) (hA : Summable (fun n : ℕ ↦ ‖A ^ n‖)) (m : ℕ) :
    let M1 := ∑ i : d, a i * ∑ k : d, oneSubInv hA i k
    discreteMoment (shiftedPhaseTypePmf a A) 1 = M1 ∧
    discreteCentralMoment (shiftedPhaseTypePmf a A) m =
      (1 - ∑ i : d, a i) * (-M1) ^ m +
        ∑ i : d, a i * ∑ k : d,
          (∑ j ∈ Finset.range (m + 1),
            momentStirlingSecond m j (1 - M1) • (A ^ j * (oneSubInv hA) ^ j)) i k := by
  intro M1
  have hmom1 : discreteMoment (shiftedPhaseTypePmf a A) 1 = M1 := by
    rw [shiftedPhaseTypeMoment a A hA 1, pow_one, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [momentStirlingSecond_zero_right, pow_zero, pow_one, Matrix.one_mul, one_smul,
      Matrix.add_apply]
    have hgeom : 1 + A * oneSubInv hA = oneSubInv hA := by
      calc 1 + A * oneSubInv hA
          = (1 - A) * oneSubInv hA + A * oneSubInv hA := by rw [one_sub_mul_oneSubInv]
        _ = ((1 - A) + A) * oneSubInv hA := (add_mul _ _ _).symm
        _ = oneSubInv hA := by simp
    simpa using congrFun (congrFun hgeom i) k
  refine ⟨hmom1, ?_⟩
  rw [discreteCentralMoment_eq_sum_moment (summable_pow_mul_shiftedPhaseTypePmf a A hA) m, hmom1]
  simp_rw [shiftedPhaseTypeMoment a A hA]
  have hsplit : ∀ r ∈ Finset.range (m + 1),
      ((m.choose r : ℝ) * (-M1) ^ (m - r) *
        ((1 - ∑ i : d, a i) * (0 : ℝ) ^ r +
          ∑ i : d, a i * ∑ k : d,
            (∑ j ∈ Finset.range (r + 1),
              momentStirlingSecond r j (1 : ℝ) • (A ^ j * (oneSubInv hA) ^ j)) i k)) =
      (1 - ∑ i : d, a i) * ((m.choose r : ℝ) * (-M1) ^ (m - r) * (0 : ℝ) ^ r) +
      ∑ i : d, a i * ∑ k : d, ∑ j ∈ Finset.range (m + 1),
        ((m.choose r : ℝ) * (-M1) ^ (m - r) * momentStirlingSecond r j 1) *
          (A ^ j * (oneSubInv hA) ^ j) i k := by
    intro r hr
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [mul_add]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
      rw [← mul_assoc, mul_comm ((m.choose r : ℝ) * (-M1) ^ (m - r)) (a i), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
      rw [Matrix.sum_apply, Finset.mul_sum]
      simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
      refine Finset.sum_subset (M := ℝ) (Finset.range_mono (Nat.succ_le_succ hrm))
        fun j _ hj_not ↦ ?_
      have hlt : r < j := by simp only [Finset.mem_range, not_lt] at hj_not; omega
      rw [momentStirlingSecond_eq_zero_of_lt hlt]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.mul_sum]
    congr 1
    have hbin0 : (∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * (-M1) ^ (m - i) * (0 : ℝ) ^ i) = ((0 : ℝ) + (-M1)) ^ m := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hbin0, zero_add]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
    rw [Finset.sum_comm, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, ← Finset.sum_mul,
      ← momentStirlingSecond_add_param m j (-M1) (1 : ℝ), neg_add_eq_sub]

/-- Theorem 3.8g (lines 928--934): for the recurrence time $\mathcal{R}_1$ of a single-state
block $M$ (`[Unique M]`) in a block-partitioned stochastic matrix,
$$M_1(\mathcal{R}_1) = 1 + \mathbf{P}_{M\overline{M}} (\mathbf{I} - \mathbf{P}_{\overline{M}})^{-1}
\mathbf{e}_{\overline{M}}$$
and
$$C_m(\mathcal{R}_1) = (\mathbf{P}_M)_{\text{default},\text{default}} (1 - M_1)^m +
\left(\mathbf{P}_{M\overline{M}} \sum_{j=0}^{m} b_{m,j,2-M_1}
\mathbf{P}_{\overline{M}}^j (\mathbf{I} - \mathbf{P}_{\overline{M}})^{-j-1}
\mathbf{P}_{\overline{M}M}\right)_{\text{default},\text{default}}.$$ -/
theorem recurrenceLeftCentralMoment_one {M M' : Type*} [Fintype M] [Fintype M']
    [DecidableEq M'] [Unique M]
    (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM' : Summable (fun n : ℕ ↦ ‖P_M' ^ n‖)) (m : ℕ) :
    let pmf := fun n : ℕ ↦
      recurrenceLeftProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 n default default
    let M1 := 1 + ∑ k : M', (P_MM' * oneSubInv hPM') default k
    discreteMoment pmf 1 = M1 ∧
    discreteCentralMoment pmf m =
      P_M default default * (1 - M1) ^ m +
        (P_MM' * ∑ j ∈ Finset.range (m + 1),
          momentStirlingSecond m j (2 - M1) •
            (P_M' ^ j * (oneSubInv hPM') ^ (j + 1) * P_M'M)) default default := by
  intro pmf M1
  have hs_all (r : ℕ) : Summable (fun n : ℕ ↦ (n : ℝ) ^ r * pmf n) := by
    have hs := summable_recurrenceLeftProb P_M P_MM' P_M'M P_M' hP hPM' (le_refl 1) r
    simpa [pmf, Matrix.smul_apply, smul_eq_mul] using
      summable_matrix_entry hs.norm default default
  have hmom (r : ℕ) : discreteMoment pmf r =
      (P_M + P_MM' * ∑ j ∈ Finset.range (r + 1), momentStirlingSecond r j (2 : ℝ) •
        (P_M' ^ j * (oneSubInv hPM') ^ (j + 1) * P_M'M)) default default := by
    have h := recurrenceLeftMoment_one P_M P_MM' P_M'M P_M' hP hPM' r
    simpa [pmf, discreteMoment, recurrenceLeftMoment_def, matrix_tsum_apply
      (summable_recurrenceLeftProb P_M P_MM' P_M'M P_M' hP hPM' (le_refl 1) r) default default,
      Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun h default) default
  have hcol : ∀ i : M', (oneSubInv hPM' * P_M'M) i default = 1 := by
    intro i
    have hrow : ∀ j : M', P_M'M j default = 1 - ∑ k : M', P_M' j k := by
      intro j
      have hrs := hP.row_sum (Sum.inr j)
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        blockTransitionMatrix_inr_inl, blockTransitionMatrix_inr_inr] at hrs
      linarith
    have hsum_inv : ∑ k : M', (oneSubInv hPM' * (1 - P_M')) i k = 1 := by
      simp only [oneSubInv_mul_one_sub, Matrix.one_apply]
      simp
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, mul_sub, mul_ite, mul_one,
      mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_inv
    simp only [Matrix.mul_apply, hrow, mul_sub, mul_one, Finset.sum_sub_distrib]
    simp_rw [Finset.mul_sum]
    rw [← hsum_inv]
    congr 1
    exact Finset.sum_comm
  have hprob1 : P_M default default + (P_MM' * (oneSubInv hPM' * P_M'M)) default default = 1 := by
    have hrs := hP.row_sum (Sum.inl default)
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      blockTransitionMatrix_inl_inl, blockTransitionMatrix_inl_inr] at hrs
    simp only [Matrix.mul_apply, hcol, mul_one]
    exact hrs
  have hmom1 : discreteMoment pmf 1 = M1 := by
    rw [hmom 1, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [momentStirlingSecond_zero_right, momentStirlingSecond_self 1 (2 : ℝ),
      pow_zero, pow_one, Matrix.one_mul, Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, one_smul]
    have hid : (2 : ℝ) • (oneSubInv hPM' * P_M'M) +
        P_M' * (oneSubInv hPM') ^ 2 * P_M'M =
        oneSubInv hPM' * P_M'M + oneSubInv hPM' * (oneSubInv hPM' * P_M'M) := by
      have hgeom : (1 - P_M') * oneSubInv hPM' = 1 := one_sub_mul_oneSubInv hPM'
      have hgeom2 : oneSubInv hPM' = 1 + P_M' * oneSubInv hPM' := by
        calc oneSubInv hPM' = 1 * oneSubInv hPM' := (Matrix.one_mul _).symm
          _ = ((1 - P_M') + P_M') * oneSubInv hPM' := by simp
          _ = (1 - P_M') * oneSubInv hPM' + P_M' * oneSubInv hPM' := add_mul _ _ _
          _ = 1 + P_M' * oneSubInv hPM' := by rw [hgeom]
      have hsq : (oneSubInv hPM') ^ 2 = oneSubInv hPM' + P_M' * (oneSubInv hPM') ^ 2 := by
        calc (oneSubInv hPM') ^ 2 = oneSubInv hPM' * oneSubInv hPM' := sq _
          _ = (1 + P_M' * oneSubInv hPM') * oneSubInv hPM' := by nth_rw 1 [hgeom2]
          _ = oneSubInv hPM' + P_M' * (oneSubInv hPM') ^ 2 := by
              rw [add_mul, Matrix.one_mul, Matrix.mul_assoc, ← sq]
      calc (2 : ℝ) • (oneSubInv hPM' * P_M'M) + P_M' * (oneSubInv hPM') ^ 2 * P_M'M
          = oneSubInv hPM' * P_M'M +
              (oneSubInv hPM' + P_M' * (oneSubInv hPM') ^ 2) * P_M'M := by
              rw [two_smul, add_assoc]
              congr 1
              exact (Matrix.add_mul (oneSubInv hPM') (P_M' * (oneSubInv hPM') ^ 2) P_M'M).symm
        _ = oneSubInv hPM' * P_M'M + (oneSubInv hPM') ^ 2 * P_M'M := by rw [← hsq]
        _ = oneSubInv hPM' * P_M'M + oneSubInv hPM' * (oneSubInv hPM' * P_M'M) := by
              rw [sq, Matrix.mul_assoc]
    rw [hid, Matrix.mul_add, ← add_assoc, Matrix.add_apply, Matrix.add_apply, hprob1]
    simp only [M1]
    congr 1
    simp only [Matrix.mul_apply, hcol, mul_one, Finset.mul_sum]
    rw [Finset.sum_comm]
  refine ⟨hmom1, ?_⟩
  rw [discreteCentralMoment_eq_sum_moment hs_all m, hmom1]
  simp_rw [hmom]
  have hsplit : ∀ r ∈ Finset.range (m + 1),
      ((m.choose r : ℝ) * (-M1) ^ (m - r) *
        (P_M + P_MM' * ∑ j ∈ Finset.range (r + 1), momentStirlingSecond r j (2 : ℝ) •
          (P_M' ^ j * (oneSubInv hPM') ^ (j + 1) * P_M'M)) default default) =
      P_M default default * ((m.choose r : ℝ) * (-M1) ^ (m - r) * (1 : ℝ) ^ r) +
      ∑ j ∈ Finset.range (m + 1),
        ((m.choose r : ℝ) * (-M1) ^ (m - r) * momentStirlingSecond r j 2) *
          (P_MM' * (P_M' ^ j * (oneSubInv hPM') ^ (j + 1) * P_M'M)) default default := by
    intro r hr
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [Matrix.add_apply, Matrix.mul_sum, Matrix.sum_apply, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul, mul_add]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      simp_rw [← mul_assoc]
      refine Finset.sum_subset (M := ℝ) (Finset.range_mono (Nat.succ_le_succ hrm))
        fun j _ hj_not ↦ ?_
      have hlt : r < j := by simp only [Finset.mem_range, not_lt] at hj_not; omega
      rw [momentStirlingSecond_eq_zero_of_lt hlt]; ring
  have hbin : (∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * (-M1) ^ (m - i) * (1 : ℝ) ^ i) = (1 - M1) ^ m := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.mul_sum, hbin]
  · rw [Finset.sum_comm]
    simp only [Matrix.mul_sum, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, ← momentStirlingSecond_add_param m j (-M1) (2 : ℝ), neg_add_eq_sub]

end StandardDistributions

/-! ### Compiling counterexample for Theorem 3.8f erratum -/

section ErrataCounterexamples

/-- Counterexample for Theorem 3.8f (`main.tex`, lines 920--927):
for $d = \mathrm{Unit}$, $\mathbf{a} = (1/3)$, and $\mathbf{A} = (1/2)$, the shifted
phase-type distribution on $\{0, 1, 2, \dots\}$ has $P(X = 0) = 2/3$ and
$P(X = n) = \frac{1}{6}(1/2)^{n-1}$ for $n \ge 1$, so its true mean is
$M_1(X_{\mathbf{a},\mathbf{A}}) = \mathbf{a}(\mathbf{I} - \mathbf{A})^{-1}\mathbf{e} = 2/3$ and
its true second central moment is $C_2(X_{\mathbf{a},\mathbf{A}}) = 42/27 = 14/9$.
By contrast, the printed side condition $M_1^{\text{print}} = 1 +
\mathbf{a}(\mathbf{I} - \mathbf{A})^{-1}\mathbf{e} = 5/3 \ne 2/3$, and substituting the true
mean $M_1 = 2/3$ into the printed central-moment formula
$(1 - \mathbf{a}\mathbf{e})(1 - M_1)^2 + \mathbf{a} \sum_{j=0}^2
b_{2,j,2 - M_1} \mathbf{A}^j (\mathbf{I} - \mathbf{A})^{-j} \mathbf{e}$
evaluates to $69/27 \ne 42/27$. -/
theorem erratum_centralMoment_phd_counterexample :
    let a : Unit → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    have hA : Summable (fun n : ℕ ↦ ‖A ^ n‖) := by
      have hnorm : ∀ n : ℕ, ‖A ^ n‖ = (1 / 2 : ℝ) ^ n := by
        intro n
        have hpow : A ^ n = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) ^ n := by
          induction n with
          | zero => ext i j; simp
          | succ n ih =>
            rw [pow_succ', ih]; ext i j; simp [A, Matrix.mul_apply, pow_succ']
        rw [hpow, Matrix.linfty_opNorm_def]
        simp
      simp_rw [hnorm]
      exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
    let M1_true := ∑ i : Unit, a i * ∑ k : Unit, oneSubInv hA i k
    let M1_printed := 1 + M1_true
    let C2_printed_with_true_mean :=
      (1 - ∑ i : Unit, a i) * (1 - M1_true) ^ 2 +
        ∑ i : Unit, a i * ∑ k : Unit,
          (∑ j ∈ Finset.range 3,
            momentStirlingSecond 2 j (2 - M1_true) • (A ^ j * (oneSubInv hA) ^ j)) i k
    discreteMoment (shiftedPhaseTypePmf a A) 1 = 2 / 3 ∧
      M1_printed = 5 / 3 ∧
      discreteMoment (shiftedPhaseTypePmf a A) 1 ≠ M1_printed ∧
      discreteCentralMoment (shiftedPhaseTypePmf a A) 2 = 42 / 27 ∧
      C2_printed_with_true_mean = 69 / 27 ∧
      discreteCentralMoment (shiftedPhaseTypePmf a A) 2 ≠ C2_printed_with_true_mean := by
  intro a A hA M1_true M1_printed C2_printed_with_true_mean
  have hU : oneSubInv hA = Matrix.of fun _ _ ↦ (2 : ℝ) := by
    have hinv : (1 - A) * (Matrix.of fun _ _ ↦ (2 : ℝ)) = 1 := by
      ext i j; simp [A, Matrix.mul_apply, Matrix.sub_apply]; norm_num
    calc oneSubInv hA
        = oneSubInv hA * ((1 - A) * (Matrix.of fun _ _ ↦ (2 : ℝ))) := by rw [hinv, Matrix.mul_one]
      _ = (oneSubInv hA * (1 - A)) * (Matrix.of fun _ _ ↦ (2 : ℝ)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.of fun _ _ ↦ (2 : ℝ) := by rw [oneSubInv_mul_one_sub, Matrix.one_mul]
  have hM1 : M1_true = 2 / 3 := by
    simp only [M1_true, hU, a, Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply]
    norm_num
  have hpair := shiftedPhaseTypeCentralMoment a A hA 2
  have hM1_true_eq : discreteMoment (shiftedPhaseTypePmf a A) 1 = 2 / 3 := by
    rw [hpair.1]; exact hM1
  have hM1_pr_eq : M1_printed = 5 / 3 := by
    simp only [M1_printed, hM1]; norm_num
  have hAU : ∀ (j : ℕ) (i k : Unit), (A ^ j * (oneSubInv hA) ^ j) i k = 1 := by
    intro j
    induction j with
    | zero => intro i k; simp
    | succ j ih =>
      have hcomm : (A ^ j * (oneSubInv hA) ^ j) * oneSubInv hA =
          oneSubInv hA * (A ^ j * (oneSubInv hA) ^ j) := by
        ext i k; simp [Matrix.mul_apply]; ring
      intro i k
      have hstep : A ^ (j + 1) * (oneSubInv hA) ^ (j + 1) =
          (A * oneSubInv hA) * (A ^ j * (oneSubInv hA) ^ j) := by
        calc A ^ (j + 1) * (oneSubInv hA) ^ (j + 1)
            = (A * A ^ j) * ((oneSubInv hA) ^ j * oneSubInv hA) := by rw [pow_succ', pow_succ]
          _ = A * ((A ^ j * (oneSubInv hA) ^ j) * oneSubInv hA) := by simp only [Matrix.mul_assoc]
          _ = A * (oneSubInv hA * (A ^ j * (oneSubInv hA) ^ j)) := by rw [hcomm]
          _ = (A * oneSubInv hA) * (A ^ j * (oneSubInv hA) ^ j) := by simp only [Matrix.mul_assoc]
      rw [hstep, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, ih, hU]
      simp [A, Matrix.mul_apply]
  have hb21 : ∀ x : ℝ, momentStirlingSecond 2 1 x = 2 * x + 1 := by
    intro x
    rw [momentStirlingSecond_succ_succ, momentStirlingSecond_zero_right,
      momentStirlingSecond_self 1 x]
    ring
  have hC2_true : discreteCentralMoment (shiftedPhaseTypePmf a A) 2 = 42 / 27 := by
    have h2 := hpair.2
    dsimp only [M1_true] at hM1
    rw [h2, hM1]
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.sum_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, Matrix.smul_apply, smul_eq_mul,
      hAU 0 default default, hAU 1 default default, hAU 2 default default,
      a, momentStirlingSecond_zero_right, hb21, momentStirlingSecond_self 2 (1 - (2 / 3 : ℝ))]
    norm_num
  have hC2_pr : C2_printed_with_true_mean = 69 / 27 := by
    simp only [C2_printed_with_true_mean, hM1, Finset.univ_unique, Finset.sum_singleton,
      Matrix.sum_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      Matrix.smul_apply, smul_eq_mul, hAU 0 default default, hAU 1 default default,
      hAU 2 default default, a, momentStirlingSecond_zero_right, hb21,
      momentStirlingSecond_self 2 (2 - (2 / 3 : ℝ))]
    norm_num
  refine ⟨hM1_true_eq, hM1_pr_eq, ?_, hC2_true, hC2_pr, ?_⟩
  · rw [hM1_true_eq, hM1_pr_eq]; norm_num
  · rw [hC2_true, hC2_pr]; norm_num

end ErrataCounterexamples

end Papers.arxiv_2206_08837
