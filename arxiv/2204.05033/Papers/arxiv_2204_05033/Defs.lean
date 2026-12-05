module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lampros Gavalakis, Ioannis Kontoyiannis,
   "Information in probability: Another information-theoretic proof of a finite de Finetti
   theorem", arXiv:2204.05033v1, https://arxiv.org/abs/2204.05033v1. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.LargeDeviations.Sanov
public import TauCeti.Probability.Exchangeability.Basic
public import TauCeti.Probability.PopulationSampling.Finite
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Process.PathLaw.Basic

/-!
# Definitions and Basic API for Information-Theoretic Finite de Finetti (`arXiv:2204.05033`)

Defines the quantitative parameters $\alpha_{n,k}$, $\delta_{n,k}$, $\epsilon(n,k)$, and $M$ from
Section 2 of Gavalakis and Kontoyiannis (`arXiv:2204.05033`), the empirical-type law $\mu_n$, the
mixture-of-i.i.d.s distribution $M_{\mu,k}$, the constraint set $E_k(Q)$ of distributions on $A^k$
whose $k$ one-dimensional marginals average to $Q$, the uniform distribution $U_k$ on $A^k$, and the
relative-entropy balls $B_r(Q) \subseteq E_k(Q)$, together with basic positivity, singleton, and
entropy/divergence identities.

## Main declarations

* `Papers.arxiv_2204_05033.alphaParam`, `Papers.arxiv_2204_05033.deltaParam`,
  `Papers.arxiv_2204_05033.epsBound`, `Papers.arxiv_2204_05033.permRadius`.
* `Papers.arxiv_2204_05033.empiricalLaw`, `Papers.arxiv_2204_05033.mixtureIID`.
* `Papers.arxiv_2204_05033.avgMarginalSet`, `Papers.arxiv_2204_05033.uniformProd`,
  `Papers.arxiv_2204_05033.divBall`.

## Source correspondence

* Section 2 and Theorem 1 (Eq. (9)) of `main.tex`: `empiricalLaw`, `mixtureIID`, `alphaParam`,
  `deltaParam`, `epsBound`.
* Subsection 2.1 (Lemma 1 and Lemma 2) of `main.tex`:
  `avgMarginalSet`, `permRadius`, `uniformProd`, `divBall`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2204_05033

section Parameters

/-- The auxiliary parameter
$\alpha_{n,k} = \bigl[\frac{2k}{\sqrt{n}}\bigl(\frac{1 + 2k}{\sqrt{n}} + 1\bigr)\bigr]^{1/2}$
from Theorem 1. -/
def alphaParam (n k : ℕ) : ℝ :=
  Real.sqrt (2 * (k : ℝ) / Real.sqrt n * ((1 + 2 * (k : ℝ)) / Real.sqrt n + 1))

/-- Definitional unfolding of `alphaParam`. -/
lemma alphaParam_def (n k : ℕ) :
    alphaParam n k =
      Real.sqrt (2 * (k : ℝ) / Real.sqrt n * ((1 + 2 * (k : ℝ)) / Real.sqrt n + 1)) := by
  rfl

/-- The entropy-continuity tolerance $\delta_{n,k} = \alpha_{n,k} \log(m^k / \alpha_{n,k})$ from
Theorem 1. -/
def deltaParam (m n k : ℕ) : ℝ :=
  alphaParam n k * Real.log ((m : ℝ) ^ k / alphaParam n k)

/-- Definitional unfolding of `deltaParam`. -/
lemma deltaParam_def (m n k : ℕ) :
    deltaParam m n k = alphaParam n k * Real.log ((m : ℝ) ^ k / alphaParam n k) := by
  rfl

/-- The quantitative relative-entropy upper bound
$\epsilon(n, k) = 2 \delta_{n,k} + k e^{-(n/k)\delta_{n,k}} (n/k + 1)^{2 m^k} \log n$
from Theorem 1. -/
def epsBound (m n k : ℕ) : ℝ :=
  2 * deltaParam m n k +
    (k : ℝ) * Real.exp (-((n : ℝ) / k) * deltaParam m n k) *
      ((n : ℝ) / k + 1) ^ (2 * m ^ k) * Real.log n

/-- Definitional unfolding of `epsBound`. -/
lemma epsBound_def (m n k : ℕ) :
    epsBound m n k =
      2 * deltaParam m n k +
        (k : ℝ) * Real.exp (-((n : ℝ) / k) * deltaParam m n k) *
          ((n : ℝ) / k + 1) ^ (2 * m ^ k) * Real.log n := by
  rfl

/-- The radius $M(\ell, k) = \bigl[\frac{2}{\ell} + \frac{4k}{\ell} + 2\sqrt{k/\ell}\bigr]^{1/2}$
from Lemma 1. -/
def permRadius (l k : ℕ) : ℝ :=
  Real.sqrt (2 / (l : ℝ) + 4 * (k : ℝ) / l + 2 * Real.sqrt ((k : ℝ) / l))

/-- Definitional unfolding of `permRadius`. -/
lemma permRadius_def (l k : ℕ) :
    permRadius l k = Real.sqrt (2 / (l : ℝ) + 4 * (k : ℝ) / l + 2 * Real.sqrt ((k : ℝ) / l)) := by
  rfl

/-- For `n = l * k` with `0 < k`, `alphaParam (l * k) k` coincides with `permRadius l k`. -/
lemma alphaParam_mul_eq_permRadius (l : ℕ) {k : ℕ} (hk : 0 < k) :
    alphaParam (l * k) k = permRadius l k := by
  rw [alphaParam_def, permRadius_def]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  congr 1
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hsq : Real.sqrt ((l * k : ℕ) : ℝ) = Real.sqrt l * Real.sqrt k := by
    rw [Nat.cast_mul, Real.sqrt_mul hl0.le]
  have hsq_sq : Real.sqrt ((l * k : ℕ) : ℝ) ^ 2 = (l : ℝ) * k := by
    rw [Nat.cast_mul]; exact Real.sq_sqrt (by positivity)
  have hk_sq : Real.sqrt (k : ℝ) ^ 2 = k := Real.sq_sqrt hk0.le
  have hkl : Real.sqrt ((k : ℝ) / l) = Real.sqrt k / Real.sqrt l :=
    Real.sqrt_div hk0.le l
  rw [hkl, show (2 * (k : ℝ) / Real.sqrt (l * k : ℕ) *
      ((1 + 2 * (k : ℝ)) / Real.sqrt (l * k : ℕ) + 1)) =
      2 * (k : ℝ) * (1 + 2 * k) / (Real.sqrt (l * k : ℕ) ^ 2) +
        2 * (k : ℝ) / Real.sqrt (l * k : ℕ) by ring, hsq_sq, hsq]
  have h1 : 2 * (k : ℝ) * (1 + 2 * k) / ((l : ℝ) * k) = 2 / l + 4 * k / l := by
    field_simp [hk0.ne', hl0.ne']; ring
  have h2 : 2 * (k : ℝ) / (Real.sqrt l * Real.sqrt k) = 2 * (Real.sqrt k / Real.sqrt l) := by
    have hsqk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk0).ne'
    calc
      2 * (k : ℝ) / (Real.sqrt l * Real.sqrt k)
          = 2 * (Real.sqrt k * Real.sqrt k) / (Real.sqrt l * Real.sqrt k) := by
              rw [← pow_two, hk_sq]
      _ = 2 * (Real.sqrt k / Real.sqrt l) := by field_simp [hsqk]
  rw [h1, h2]

/-- Under `1 ≤ k` and `(k : ℝ) ≤ ((n : ℝ) / 100) ^ (1 / 3 : ℝ)`, we have `100 * k ^ 3 ≤ n`. -/
lemma mul_pow_three_le_of_le_rpow {n k : ℕ}
    (hkn : (k : ℝ) ≤ ((n : ℝ) / 100) ^ (1 / 3 : ℝ)) : 100 * k ^ 3 ≤ n := by
  have h0 : (0 : ℝ) ≤ (n : ℝ) / 100 := by positivity
  have hcube : ((k : ℝ) ^ 3) ≤ (((n : ℝ) / 100) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hkn 3
  rw [← Real.rpow_natCast (((n : ℝ) / 100) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul h0] at hcube
  norm_num at hcube
  have hle : ((100 * k ^ 3 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
  exact_mod_cast hle

/-- Under `(k : ℝ) ≤ Real.sqrt l / 10`, we have `100 * k ^ 2 ≤ l`. -/
lemma mul_sq_le_of_le_sqrt_div_ten {l k : ℕ} (hkl : (k : ℝ) ≤ Real.sqrt l / 10) :
    100 * k ^ 2 ≤ l := by
  have h1 : 10 * (k : ℝ) ≤ Real.sqrt l := by linarith
  have h2 : (10 * (k : ℝ)) ^ 2 ≤ (Real.sqrt l) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [Real.sq_sqrt (Nat.cast_nonneg l)] at h2
  have hle : ((100 * k ^ 2 : ℕ) : ℝ) ≤ (l : ℝ) := by push_cast; linarith
  exact_mod_cast hle

/-- Equivalence `(k : ℝ) ≤ ((l * k : ℕ) / 100 : ℝ) ^ (1 / 3 : ℝ)` and
`(k : ℝ) ≤ Real.sqrt l / 10` for `1 ≤ k`. -/
lemma le_rpow_mul_iff_le_sqrt_div_ten {l k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ≤ (((l * k : ℕ) : ℝ) / 100) ^ (1 / 3 : ℝ) ↔ (k : ℝ) ≤ Real.sqrt l / 10 := by
  constructor
  · intro h
    have hcube := mul_pow_three_le_of_le_rpow h
    have hsq : 100 * k ^ 2 ≤ l := by nlinarith
    have hreal : (10 * (k : ℝ)) ^ 2 ≤ (l : ℝ) := by
      exact_mod_cast (show (10 * k) ^ 2 ≤ l by nlinarith)
    have hsqrt : 10 * (k : ℝ) ≤ Real.sqrt l := Real.le_sqrt_of_sq_le hreal
    linarith
  · intro h
    have hsq := mul_sq_le_of_le_sqrt_div_ten h
    have hcube : (k : ℝ) ^ 3 ≤ ((l * k : ℕ) : ℝ) / 100 := by
      have : 100 * k ^ 3 ≤ l * k := by nlinarith
      have hreal : ((100 * k ^ 3 : ℕ) : ℝ) ≤ ((l * k : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hreal ⊢; linarith
    calc
      (k : ℝ) = ((k : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (k : ℝ) 3, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ (((l * k : ℕ) : ℝ) / 100) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hcube (by norm_num)

/-- Positivity and strict upper bound `alphaParam n k < 1` whenever `1 ≤ k` and
`k ≤ (n / 100)^(1/3)` (in fact `alphaParam n k ^ 2 ≤ 13 / 50 < 1`). -/
lemma alphaParam_pos_and_lt_one {n k : ℕ} (hk : 1 ≤ k)
    (hkn : (k : ℝ) ≤ ((n : ℝ) / 100) ^ (1 / 3 : ℝ)) :
    0 < alphaParam n k ∧ alphaParam n k < 1 := by
  have hkpos : 0 < k := by omega
  have hn_ge : 100 * k ^ 3 ≤ n := mul_pow_three_le_of_le_rpow hkn
  have hn100 : 100 ≤ n := by nlinarith [pow_pos hkpos 3]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn_ge : (10 : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hn100)
  have hk_sqn : 10 * (k : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by
      have : (10 * k) ^ 2 ≤ n := by nlinarith
      exact_mod_cast this)
  have hk_div : (k : ℝ) / Real.sqrt n ≤ 1 / 10 :=
    (div_le_iff₀ hsqn_pos).mpr (by linarith)
  have h1_div : (1 : ℝ) / Real.sqrt n ≤ 1 / 10 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqn_ge
  have harg_pos : 0 < 2 * (k : ℝ) / Real.sqrt n * ((1 + 2 * (k : ℝ)) / Real.sqrt n + 1) := by
    positivity
  have harg_le : 2 * (k : ℝ) / Real.sqrt n * ((1 + 2 * (k : ℝ)) / Real.sqrt n + 1) ≤
      (1 / 5 : ℝ) * (1 / 10 + 1 / 5 + 1) := by
    have h2 : 2 * (k : ℝ) / Real.sqrt n ≤ 1 / 5 := by
      rw [mul_div_assoc]; linarith
    have h3 : (1 + 2 * (k : ℝ)) / Real.sqrt n + 1 ≤ 1 / 10 + 1 / 5 + 1 := by
      rw [add_div, mul_div_assoc]; linarith
    exact mul_le_mul h2 h3 (by positivity) (by norm_num)
  refine ⟨Real.sqrt_pos.mpr harg_pos, ?_⟩
  rw [alphaParam_def]
  have hlt : (1 / 5 : ℝ) * (1 / 10 + 1 / 5 + 1) < 1 := by norm_num
  have hsq : Real.sqrt (2 * (k : ℝ) / Real.sqrt n * ((1 + 2 * (k : ℝ)) / Real.sqrt n + 1)) ^ 2 <
      1 := by
    rw [Real.sq_sqrt harg_pos.le]
    exact harg_le.trans_lt hlt
  nlinarith [Real.sqrt_nonneg (2 * (k : ℝ) / Real.sqrt n * ((1 + 2 * (k : ℝ)) / Real.sqrt n + 1))]

/-- Positivity and strict upper bound `alphaParam n k < 1 / 2` whenever `2 ≤ k` and
`k ≤ (n / 100)^(1/3)`. -/
lemma alphaParam_pos_and_lt_half {n k : ℕ} (hk : 2 ≤ k)
    (hkn : (k : ℝ) ≤ ((n : ℝ) / 100) ^ (1 / 3 : ℝ)) :
    0 < alphaParam n k ∧ alphaParam n k < 1 / 2 := by
  have hn_ge : 100 * k ^ 3 ≤ n := mul_pow_three_le_of_le_rpow hkn
  have hn800 : 800 ≤ n := by nlinarith [pow_le_pow_left₀ (by norm_num) hk 3]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn_ge : (28 : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (show 28 ^ 2 ≤ n by omega))
  have hk_sqn : 14 * (k : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by
      have : (14 * k) ^ 2 ≤ n := by nlinarith
      exact_mod_cast this)
  have hk_div : (k : ℝ) / Real.sqrt n ≤ 1 / 14 :=
    (div_le_iff₀ hsqn_pos).mpr (by linarith)
  have h1_div : (1 : ℝ) / Real.sqrt n ≤ 1 / 28 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqn_ge
  have harg_pos : 0 < 2 * (k : ℝ) / Real.sqrt n * ((1 + 2 * (k : ℝ)) / Real.sqrt n + 1) := by
    positivity
  have harg_le : 2 * (k : ℝ) / Real.sqrt n * ((1 + 2 * (k : ℝ)) / Real.sqrt n + 1) ≤
      (1 / 7 : ℝ) * (1 / 28 + 1 / 7 + 1) := by
    have h2 : 2 * (k : ℝ) / Real.sqrt n ≤ 1 / 7 := by
      rw [mul_div_assoc]; linarith
    have h3 : (1 + 2 * (k : ℝ)) / Real.sqrt n + 1 ≤ 1 / 28 + 1 / 7 + 1 := by
      rw [add_div, mul_div_assoc]; linarith
    exact mul_le_mul h2 h3 (by positivity) (by norm_num)
  refine ⟨Real.sqrt_pos.mpr harg_pos, ?_⟩
  rw [alphaParam_def]
  have hlt : (1 / 7 : ℝ) * (1 / 28 + 1 / 7 + 1) < (1 / 2 : ℝ) ^ 2 := by norm_num
  have hsq : Real.sqrt (2 * (k : ℝ) / Real.sqrt n * ((1 + 2 * (k : ℝ)) / Real.sqrt n + 1)) ^ 2 <
      (1 / 2 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt harg_pos.le]
    exact harg_le.trans_lt hlt
  nlinarith [Real.sqrt_nonneg (2 * (k : ℝ) / Real.sqrt n * ((1 + 2 * (k : ℝ)) / Real.sqrt n + 1))]

/-- Under `2 ≤ k ≤ Real.sqrt l / 10`, we have `0 < permRadius l k ∧ permRadius l k < 1 / 2`. -/
lemma permRadius_pos_and_lt_half {l k : ℕ} (hk : 2 ≤ k) (hkl : (k : ℝ) ≤ Real.sqrt l / 10) :
    0 < permRadius l k ∧ permRadius l k < 1 / 2 := by
  have hk1 : 1 ≤ k := by omega
  have hkn : (k : ℝ) ≤ (((l * k : ℕ) : ℝ) / 100) ^ (1 / 3 : ℝ) :=
    (le_rpow_mul_iff_le_sqrt_div_ten hk1).mpr hkl
  rw [← alphaParam_mul_eq_permRadius l hk1]
  exact alphaParam_pos_and_lt_half hk hkn

/-- For `1 ≤ m`, `1 ≤ k`, and `k ≤ (n / 100)^(1/3)`, `deltaParam m n k` is strictly positive. -/
lemma deltaParam_pos {m n k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hkn : (k : ℝ) ≤ ((n : ℝ) / 100) ^ (1 / 3 : ℝ)) : 0 < deltaParam m n k := by
  obtain ⟨hpos, hlt⟩ := alphaParam_pos_and_lt_one hk hkn
  have hmk : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hm)
  have hgt1 : 1 < (m : ℝ) ^ k / alphaParam n k := (one_lt_div hpos).mpr (hlt.trans_le hmk)
  exact mul_pos hpos (Real.log_pos hgt1)

/-- For `1 ≤ m`, `1 ≤ k`, and `k ≤ (n / 100)^(1/3)`, `epsBound m n k` is strictly positive. -/
lemma epsBound_pos {m n k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hkn : (k : ℝ) ≤ ((n : ℝ) / 100) ^ (1 / 3 : ℝ)) : 0 < epsBound m n k := by
  have hdel : 0 < deltaParam m n k := deltaParam_pos hm hk hkn
  have hkpos : 0 < k := by omega
  have hn_ge : 100 * k ^ 3 ≤ n := mul_pow_three_le_of_le_rpow hkn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by nlinarith [pow_pos hkpos 3] : 1 ≤ n)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hrem : 0 ≤ (k : ℝ) * Real.exp (-((n : ℝ) / k) * deltaParam m n k) *
      ((n : ℝ) / k + 1) ^ (2 * m ^ k) * Real.log n := by positivity
  rw [epsBound_def]
  linarith

end Parameters

section Distributions

variable {A : Type*}

/-- The empirical-type law $\mu_n$ on `ProbabilityMeasure A` induced by the first $n$ coordinates
of a process $X : \mathbb{N} \to \Omega \to A$ under $P$ (for $0 < n$). -/
def empiricalLaw [MeasurableSpace A] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → A) (n : ℕ) [NeZero n] : Measure (ProbabilityMeasure A) :=
  (prefixLaw P X n).map (empiricalMeasureOfFintype : (Fin n → A) → ProbabilityMeasure A)

/-- Definitional unfolding of `empiricalLaw`. -/
lemma empiricalLaw_def [MeasurableSpace A] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → A) (n : ℕ) [NeZero n] :
    empiricalLaw P X n =
      (prefixLaw P X n).map (empiricalMeasureOfFintype : (Fin n → A) → ProbabilityMeasure A) := by
  rfl

/-- `empiricalLaw` is a probability measure whenever `P` is a probability measure and the first
`n` coordinates are a.e.-measurable. -/
theorem isProbabilityMeasure_empiricalLaw [MeasurableSpace A] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → A) (n : ℕ) [NeZero n]
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    IsProbabilityMeasure (empiricalLaw P X n) := by
  rw [empiricalLaw_def]
  have hpref : IsProbabilityMeasure (prefixLaw P X n) := by
    rw [prefixLaw_def, blockLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff (AEMeasurable.of_eval fun i ↦ hX i)).mpr
      inferInstance
  exact (Measure.isProbabilityMeasure_map_iff
    measurable_empiricalMeasureOfFintype.aemeasurable).mpr hpref

/-- The mixture-of-i.i.d.s distribution $M_{\mu, k}(x_1^k) = \int_{\mathcal{P}} Q^k(x_1^k)\,d\mu(Q)$
on `Fin k → A` for a mixing measure `μ` on `ProbabilityMeasure A`. -/
def mixtureIID [MeasurableSpace A] (k : ℕ) (μ : Measure (ProbabilityMeasure A)) :
    Measure (Fin k → A) :=
  μ.bind fun Q ↦ Measure.pi fun _ : Fin k ↦ (Q : Measure A)

/-- Definitional unfolding of `mixtureIID`. -/
lemma mixtureIID_def [MeasurableSpace A] (k : ℕ) (μ : Measure (ProbabilityMeasure A)) :
    mixtureIID k μ = μ.bind fun Q ↦ Measure.pi fun _ : Fin k ↦ (Q : Measure A) := by
  rfl

/-- For a finite measurable space with measurable singletons, the product-law map
`Q ↦ Measure.pi fun _ : Fin k ↦ (Q : Measure A)` is measurable. -/
lemma measurable_pi_probabilityMeasure [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (k : ℕ) :
    Measurable (fun Q : ProbabilityMeasure A ↦ Measure.pi fun _ : Fin k ↦ (Q : Measure A)) := by
  cases nonempty_fintype A
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have hs_fin : s.Finite := Set.toFinite s
  have heq : (fun Q : ProbabilityMeasure A ↦
      Measure.pi (fun _ : Fin k ↦ (Q : Measure A)) s) =
      fun Q : ProbabilityMeasure A ↦
        ∑ x ∈ hs_fin.toFinset, ∏ _i : Fin k, (Q : Measure A) {x _i} := by
    ext Q
    conv_lhs => rw [← hs_fin.coe_toFinset, ← sum_measure_singleton]
    exact Finset.sum_congr rfl fun x _ ↦ Measure.pi_singleton _ x
  rw [heq]
  refine Finset.measurable_sum _ fun x _ ↦ Finset.measurable_prod _ fun i _ ↦ ?_
  exact (Measure.measurable_coe (measurableSet_singleton (x i))).comp measurable_subtype_coe

/-- `mixtureIID k μ` is a probability measure whenever `μ` is a probability measure on a finite
measurable-singleton alphabet `A`. -/
instance isProbabilityMeasure_mixtureIID [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (k : ℕ) (μ : Measure (ProbabilityMeasure A))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (mixtureIID k μ) := by
  rw [mixtureIID_def]
  exact MeasureTheory.isProbabilityMeasure_bind
    (measurable_pi_probabilityMeasure k).aemeasurable (ae_of_all _ fun _ ↦ inferInstance)

/-- Singleton probability evaluation of `mixtureIID k μ` equals $\int_{\mathcal{P}} Q^k(x)\,d\mu(Q)$
when `μ` is a measure on `ProbabilityMeasure A`. -/
lemma mixtureIID_apply_singleton [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (k : ℕ) (μ : Measure (ProbabilityMeasure A)) (x : Fin k → A) :
    mixtureIID k μ {x} = ∫⁻ Q : ProbabilityMeasure A, ∏ i : Fin k, (Q : Measure A) {x i} ∂μ := by
  rw [mixtureIID_def, Measure.bind_apply (measurableSet_singleton x)
    (measurable_pi_probabilityMeasure k).aemeasurable]
  refine lintegral_congr fun Q ↦ Measure.pi_singleton _ x

/-- Real-valued singleton mass formula for `mixtureIID k μ`:
$M_{\mu,k}(x_1^k) = \int_{\mathcal{P}} \prod_{i=1}^k Q(x_i)\,d\mu(Q)$. -/
lemma mixtureIID_real_singleton [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (k : ℕ) (μ : Measure (ProbabilityMeasure A)) [IsFiniteMeasure μ] (x : Fin k → A) :
    (mixtureIID k μ).real {x} =
      ∫ Q : ProbabilityMeasure A, ∏ i : Fin k, (Q : Measure A).real {x i} ∂μ := by
  have hm : Measurable (fun Q : ProbabilityMeasure A ↦ ∏ i : Fin k, (Q : Measure A).real {x i}) :=
    Finset.measurable_prod _ fun i _ ↦
      ((Measure.measurable_coe (measurableSet_singleton (x i))).comp
        measurable_subtype_coe).ennreal_toReal
  have hle : ∀ Q : ProbabilityMeasure A,
      (∏ i : Fin k, (Q : Measure A).real {x i}) ≤ 1 := fun Q ↦
    Finset.prod_le_one₀ (fun _ _ ↦ measureReal_nonneg) fun i _ ↦ by
      rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]; exact_mod_cast Q.apply_le_one {x i}
  have hint : Integrable (fun Q : ProbabilityMeasure A ↦
      ∏ i : Fin k, (Q : Measure A).real {x i}) μ :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun Q ↦ by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)]
      exact hle Q)
  rw [measureReal_def, mixtureIID_apply_singleton]
  have hofReal : (fun Q : ProbabilityMeasure A ↦ ∏ i : Fin k, (Q : Measure A) {x i}) =
      fun Q : ProbabilityMeasure A ↦ ENNReal.ofReal (∏ i : Fin k, (Q : Measure A).real {x i}) := by
    ext Q
    rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ measureReal_nonneg]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hofReal, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
      Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)]

/-- On a finite alphabet `A` with `0 < n`, `mixtureIID k (empiricalLaw P X n)` coincides with
`TauCeti.Probability.sampleWithReplacement (ι := Fin k) (prefixLaw P X n)`. -/
lemma mixtureIID_empiricalLaw_eq_sampleWithReplacement [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → A) (k n : ℕ) [NeZero n] :
    mixtureIID k (empiricalLaw P X n) =
      sampleWithReplacement (ι := Fin k) (prefixLaw P X n) := by
  cases nonempty_fintype A
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [sampleWithReplacement_eq_bind_pi_empiricalMeasureOfFintype, empiricalLaw_def, mixtureIID_def,
    Measure.bind_map measurable_empiricalMeasureOfFintype.aemeasurable
      (measurable_pi_probabilityMeasure k).aemeasurable]
  refine Measure.bind_congr_right (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ProbabilityMeasure.toMeasure_pi]

/-- For `k = 1`, `mixtureIID 1 μ` evaluates on singletons `{fun _ ↦ a}` to
`∫⁻ Q, (Q : Measure A) {a} ∂μ`. -/
lemma mixtureIID_one_apply_const [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure (ProbabilityMeasure A)) (a : A) :
    mixtureIID 1 μ {fun _ : Fin 1 ↦ a} = ∫⁻ Q : ProbabilityMeasure A, (Q : Measure A) {a} ∂μ := by
  rw [mixtureIID_apply_singleton]
  simp

/-- The constraint set $E_k(Q)$ of probability measures $W$ on `Fin k → A` whose $k$
one-dimensional marginals average to $Q$: $\frac{1}{k}\sum_{j=1}^k W_j = Q$. -/
def avgMarginalSet [MeasurableSpace A] (k : ℕ) (Q : ProbabilityMeasure A) :
    Set (ProbabilityMeasure (Fin k → A)) :=
  {W | ∀ a : A, ((k : ℝ)⁻¹ * ∑ j : Fin k, ((W : Measure (Fin k → A)).map (· j)).real {a}) =
    (Q : Measure A).real {a}}

/-- Membership characterization for `avgMarginalSet`. -/
@[simp, grind =]
lemma mem_avgMarginalSet_iff [MeasurableSpace A] {k : ℕ} {Q : ProbabilityMeasure A}
    {W : ProbabilityMeasure (Fin k → A)} :
    W ∈ avgMarginalSet k Q ↔
      ∀ a : A, ((k : ℝ)⁻¹ * ∑ j : Fin k, ((W : Measure (Fin k → A)).map (· j)).real {a}) =
        (Q : Measure A).real {a} :=
  Iff.rfl

/-- On a finite alphabet, `W ∈ avgMarginalSet k Q` implies `Q^k` dominates `W`: if `Q` assigns
zero mass to some coordinate value `x i₀`, then `W` assigns zero mass to `{x}`. -/
lemma avgMarginalSet_ac_pi [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {k : ℕ} (hk : 0 < k) {Q : ProbabilityMeasure A} {W : ProbabilityMeasure (Fin k → A)}
    (hW : W ∈ avgMarginalSet k Q) :
    (W : Measure (Fin k → A)) ≪ Measure.pi fun _ : Fin k ↦ (Q : Measure A) := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  have hs_fin : s.Finite := Set.toFinite s
  rw [← hs_fin.coe_toFinset, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hpi0 : Measure.pi (fun _ : Fin k ↦ (Q : Measure A)) {x} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr (hs_fin.mem_toFinset.mp hx)) hs
  rw [Measure.pi_singleton, Finset.prod_eq_zero_iff] at hpi0
  obtain ⟨i₀, _, hi₀⟩ := hpi0
  have hQ0 : (Q : Measure A).real {x i₀} = 0 := by simp [measureReal_def, hi₀]
  have havg := (mem_avgMarginalSet_iff.mp hW) (x i₀)
  rw [hQ0] at havg
  have hk_ne : (k : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne')
  have hsum0 : ∑ j : Fin k, ((W : Measure (Fin k → A)).map (· j)).real {x i₀} = 0 :=
    (mul_eq_zero.mp havg).resolve_left hk_ne
  have hm0 : ((W : Measure (Fin k → A)).map (· i₀)).real {x i₀} = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ measureReal_nonneg).mp hsum0 i₀
      (Finset.mem_univ i₀)
  have hm_enn : ((W : Measure (Fin k → A)).map (· i₀)) {x i₀} = 0 := by
    rwa [measureReal_def, ENNReal.toReal_eq_zero_iff,
      or_iff_left (measure_ne_top _ _)] at hm0
  rw [Measure.map_apply (measurable_pi_apply i₀) (measurableSet_singleton (x i₀))] at hm_enn
  exact measure_mono_null (Set.singleton_subset_iff.mpr rfl) hm_enn

/-- A product distribution `Q^k` lies in `avgMarginalSet k Q` for `0 < k`. -/
lemma pi_mem_avgMarginalSet [MeasurableSpace A] {k : ℕ} (hk : 0 < k)
    (Q : ProbabilityMeasure A) :
    ProbabilityMeasure.pi (fun _ : Fin k ↦ Q) ∈ avgMarginalSet k Q := by
  intro a
  have hmap : ∀ j : Fin k,
      ((ProbabilityMeasure.pi (fun _ : Fin k ↦ Q) : Measure (Fin k → A)).map (· j)) =
        (Q : Measure A) := fun j ↦ by
    rw [ProbabilityMeasure.toMeasure_pi]
    exact (measurePreserving_eval (fun _ : Fin k ↦ (Q : Measure A)) j).map_eq
  simp_rw [hmap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hk_ne]

/-- The uniform probability measure $U_k$ on `Fin k → A`. -/
def uniformProd (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A] (k : ℕ) :
    ProbabilityMeasure (Fin k → A) :=
  (PMF.uniformFintype (Fin k → A)).toMeasure.toProbabilityMeasure

/-- Singleton evaluation of `uniformProd A k`. -/
@[simp, grind =]
lemma uniformProd_apply_singleton (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (k : ℕ) (x : Fin k → A) :
    (uniformProd A k : Measure (Fin k → A)) {x} = ((Fintype.card A : ℝ≥0∞) ^ k)⁻¹ := by
  rw [uniformProd, Measure.coe_toProbabilityMeasure,
    PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
    PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- Real singleton mass of `uniformProd A k`. -/
lemma uniformProd_real_singleton (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (k : ℕ) (x : Fin k → A) :
    (uniformProd A k : Measure (Fin k → A)).real {x} = ((Fintype.card A : ℝ) ^ k)⁻¹ := by
  rw [measureReal_def, uniformProd_apply_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast]

/-- The relative-entropy ball
$B_r(Q) = \{W \in E_k(Q) \mid D(W \Vert U_k) \le D(Q^k \Vert U_k) + r\}$
from Subsection 2.1. -/
def divBall (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A] (k : ℕ)
    (Q : ProbabilityMeasure A) (r : ℝ) : Set (ProbabilityMeasure (Fin k → A)) :=
  {W ∈ avgMarginalSet k Q |
    klDiv (W : Measure (Fin k → A)) (uniformProd A k : Measure (Fin k → A)) ≤
      klDiv (Measure.pi fun _ : Fin k ↦ (Q : Measure A)) (uniformProd A k : Measure (Fin k → A)) +
        ENNReal.ofReal r}

/-- Membership characterization for `divBall`. -/
@[simp, grind =]
lemma mem_divBall_iff {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] {k : ℕ}
    {Q : ProbabilityMeasure A} {r : ℝ} {W : ProbabilityMeasure (Fin k → A)} :
    W ∈ divBall A k Q r ↔ W ∈ avgMarginalSet k Q ∧
      klDiv (W : Measure (Fin k → A)) (uniformProd A k : Measure (Fin k → A)) ≤
        klDiv (Measure.pi fun _ : Fin k ↦ (Q : Measure A)) (uniformProd A k : Measure (Fin k → A)) +
          ENNReal.ofReal r :=
  Iff.rfl

/-- Exact KL divergence against `uniformProd A k`:
`klDiv W U_k = k * log |A| - finiteShannonEntropy W`. -/
lemma klDiv_uniformProd [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (k : ℕ) (W : ProbabilityMeasure (Fin k → A)) :
    klDiv (W : Measure (Fin k → A)) (uniformProd A k : Measure (Fin k → A)) =
      ENNReal.ofReal ((k : ℝ) * Real.log (Fintype.card A) - finiteShannonEntropy W) := by
  have hpos : ∀ x : Fin k → A, (uniformProd A k : Measure (Fin k → A)) {x} ≠ 0 := fun x ↦ by
    rw [uniformProd_apply_singleton]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hpos, probReal_univ, probReal_univ,
    add_sub_cancel_right, finiteShannonEntropy_def]
  congr 1
  have hterm : ∀ x : Fin k → A,
      (W : Measure (Fin k → A)).real {x} *
        Real.log ((W : Measure (Fin k → A)).real {x} /
          (uniformProd A k : Measure (Fin k → A)).real {x}) =
      (W : Measure (Fin k → A)).real {x} * ((k : ℝ) * Real.log (Fintype.card A)) -
        Real.negMulLog ((W : Measure (Fin k → A)).real {x}) := fun x ↦ by
    rw [uniformProd_real_singleton, div_inv_eq_mul, Real.negMulLog]
    by_cases hw : (W : Measure (Fin k → A)).real {x} = 0
    · simp [hw]
    · have hw_pos : 0 < (W : Measure (Fin k → A)).real {x} :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm hw)
      have hcard_pos : (0 : ℝ) < (Fintype.card A : ℝ) ^ k :=
        pow_pos (Nat.cast_pos.mpr Fintype.card_pos) k
      rw [Real.log_mul hw_pos.ne' hcard_pos.ne', Real.log_pow]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsum1 : ∑ x : Fin k → A, (W : Measure (Fin k → A)).real {x} = 1 := by
    have h1 : ∑ x : Fin k → A, (W : Measure (Fin k → A)) {x} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  rw [hsum1, one_mul]

/-- The Shannon entropy of a product measure `Q^k` equals `k * finiteShannonEntropy Q`. -/
lemma finiteShannonEntropy_pi [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (k : ℕ) (Q : ProbabilityMeasure A) :
    finiteShannonEntropy (ProbabilityMeasure.pi fun _ : Fin k ↦ Q) =
      (k : ℝ) * finiteShannonEntropy Q := by
  induction k with
  | zero =>
      simp only [finiteShannonEntropy_def, Nat.cast_zero, zero_mul]
      have h1 : ∑ x : Fin 0 → A, Real.negMulLog
          ((ProbabilityMeasure.pi fun _ : Fin 0 ↦ Q : Measure (Fin 0 → A)).real {x}) =
          Real.negMulLog
            ((ProbabilityMeasure.pi fun _ : Fin 0 ↦ Q : Measure (Fin 0 → A)).real {Fin.elim0}) :=
        Finset.sum_eq_single Fin.elim0 (fun y _ hy ↦ absurd (Subsingleton.elim y Fin.elim0) hy)
          (fun h ↦ absurd (Finset.mem_univ _) h)
      rw [h1, measureReal_def, ProbabilityMeasure.toMeasure_pi, Measure.pi_singleton,
        Fintype.prod_empty, ENNReal.toReal_one, Real.negMulLog_one]
  | succ k ih =>
      rw [finiteShannonEntropy_def]
      let e : (A × (Fin k → A)) ≃ (Fin (k + 1) → A) := Fin.consEquiv fun _ ↦ A
      rw [← Equiv.sum_comp e]
      simp_rw [Fintype.sum_prod_type]
      have hfactor (a : A) (y : Fin k → A) :
          (ProbabilityMeasure.pi (fun _ : Fin (k + 1) ↦ Q) : Measure (Fin (k + 1) → A)).real
            {e (a, y)} =
          (Q : Measure A).real {a} *
            (ProbabilityMeasure.pi (fun _ : Fin k ↦ Q) : Measure (Fin k → A)).real {y} := by
        rw [measureReal_def, measureReal_def, measureReal_def, ProbabilityMeasure.toMeasure_pi,
          ProbabilityMeasure.toMeasure_pi, Measure.pi_singleton, Measure.pi_singleton,
          Fin.prod_univ_succ, ← ENNReal.toReal_mul]
        simp [e]
      simp_rw [hfactor, Real.negMulLog_mul, Finset.sum_add_distrib]
      have hQ1 : ∑ a : A, (Q : Measure A).real {a} = 1 := by
        have h1 : ∑ a : A, (Q : Measure A) {a} = 1 := by
          rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
        rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
        rfl
      have hQk1 : ∑ y : Fin k → A,
          (ProbabilityMeasure.pi (fun _ : Fin k ↦ Q) : Measure (Fin k → A)).real {y} = 1 := by
        have h1 : ∑ y : Fin k → A,
            (ProbabilityMeasure.pi (fun _ : Fin k ↦ Q) : Measure (Fin k → A)) {y} = 1 := by
          rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
        rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
        rfl
      have hs1 : ∑ a : A, ∑ y : Fin k → A,
          (ProbabilityMeasure.pi (fun _ : Fin k ↦ Q) : Measure (Fin k → A)).real {y} *
            Real.negMulLog ((Q : Measure A).real {a}) =
          finiteShannonEntropy Q := by
        simp_rw [← Finset.sum_mul, hQk1, one_mul, ← finiteShannonEntropy_def]
      have hs2 : ∑ a : A, ∑ y : Fin k → A,
          (Q : Measure A).real {a} *
            Real.negMulLog
              ((ProbabilityMeasure.pi (fun _ : Fin k ↦ Q) : Measure (Fin k → A)).real {y}) =
          finiteShannonEntropy (ProbabilityMeasure.pi fun _ : Fin k ↦ Q) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hQ1, one_mul, ← finiteShannonEntropy_def]
      rw [hs1, hs2, ih, Nat.cast_add, Nat.cast_one]
      ring

end Distributions

end Papers.arxiv_2204_05033
