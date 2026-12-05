module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fu-Bo Li, Kun Xu, Ze-Chun Hu, "A study on
   the Poisson, geometric and Pascal distributions motivated by Chv\'{a}tal's conjecture",
   arXiv:2210.16515, https://arxiv.org/abs/2210.16515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.GeometricSum
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

/-!
# Shared Definitions for `arXiv:2210.16515`

Canonical probability measures, tail probabilities `P(X ≤ E[X])`, endpoint sequences, and the
conjectures referenced in Li, Xu, and Hu, *A study on the Poisson, geometric and Pascal
distributions motivated by Chv\'{a}tal's conjecture* (`arXiv:2210.16515`).

## Main declarations

- `Papers.«arxiv-2210.16515».chvatalBinomialConjecture`: Chv\'{a}tal's conjecture on the minimum
  of `P(B(n, m / n) ≤ m)` over `m ∈ {0, ..., n}` (`main.tex:70-71`).
- `Papers.«arxiv-2210.16515».poissonProbLeMean`: `P(X_λ ≤ λ)` for `X_λ ~ Poisson(λ)`
  (`main.tex:86-90`).
- `Papers.«arxiv-2210.16515».shiftedGeometricMeasure` and
  `Papers.«arxiv-2210.16515».geomProbLeMean`: 1-indexed geometric law `Y_p` on `{1, 2, ...}`
  (aliasing canonical `ProbabilityTheory.shiftedGeometricMeasure`) with
  `P(Y_p = k) = p (1 - p)^{k - 1}` and `f(p) = P(Y_p ≤ 1 / p) = 1 - (1 - p)^{⌊1 / p⌋₊}`
  (`main.tex:149-160`).
- `Papers.«arxiv-2210.16515».shiftedPascalMeasure`,
  `Papers.«arxiv-2210.16515».pascalProbLeMean`, `Papers.«arxiv-2210.16515».pascalEndpointSeq`,
  and `Papers.«arxiv-2210.16515».pascalInfConjecture`: Pascal distribution `B^*(r, p)` on
  `{r, r + 1, ...}` with `P(B^*(r, p) = j) = \binom{j - 1}{r - 1} (1 - p)^{j - r} p^r`,
  `f_r(p) = P(B^*(r, p) ≤ r / p)`, endpoint sequence `a_r(n)`, and the referee's Pascal
  infimum conjecture (`main.tex:207-295`).

## Source correspondence

- `main.tex:70-71` (`Conjecture 1`)
- `main.tex:86-90` (`Section 2`)
- `main.tex:149-160` (`\label{sec-3-a}`)
- `main.tex:207-295` (`\label{4.1}`, `\label{4.4}`, `\label{4.5}`, `\label{4.6}`)
-/

public section

namespace Papers.arxiv_2210_16515

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

/-- Helper converting a rational `m / n` (`m ≤ n`, `2 ≤ n`) into a `unitInterval` element. -/
noncomputable def ratioUnitInterval {m n : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) : I :=
  have hn0 : (0 : ℝ) < n := by positivity
  ⟨(m : ℝ) / (n : ℝ),
    ⟨div_nonneg (Nat.cast_nonneg m) hn0.le,
     (div_le_one hn0).mpr (Nat.cast_le.mpr hm)⟩⟩

@[simp]
lemma coe_ratioUnitInterval {m n : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) :
    ((ratioUnitInterval hn hm : I) : ℝ) = (m : ℝ) / (n : ℝ) := by
  rfl

/-- Chv\'{a}tal's conjecture (`main.tex:70-71`): for every integer `n ≥ 2`, as `m` ranges over
`{0, ..., n}`, the binomial probability `q_m := P(B(n, m / n) ≤ m)` attains its minimum at the
integer `m* ∈ {0, ..., n}` closest to `2 n / 3`. -/
def chvatalBinomialConjecture : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (mStar : ℕ) (hmStar : mStar ≤ n),
    (∀ k ≤ n, |(mStar : ℝ) - 2 * (n : ℝ) / 3| ≤ |(k : ℝ) - 2 * (n : ℝ) / 3|) →
      ∀ (m : ℕ) (hm : m ≤ n),
        (binomial n (ratioUnitInterval hn hmStar)).real (Iic mStar) ≤
          (binomial n (ratioUnitInterval hn hm)).real (Iic m)

lemma chvatalBinomialConjecture_def :
    chvatalBinomialConjecture =
      ∀ (n : ℕ) (hn : 2 ≤ n) (mStar : ℕ) (hmStar : mStar ≤ n),
        (∀ k ≤ n, |(mStar : ℝ) - 2 * (n : ℝ) / 3| ≤ |(k : ℝ) - 2 * (n : ℝ) / 3|) →
          ∀ (m : ℕ) (hm : m ≤ n),
            (binomial n (ratioUnitInterval hn hmStar)).real (Iic mStar) ≤
              (binomial n (ratioUnitInterval hn hm)).real (Iic m) := by
  rfl

/-- Probability `P(X_λ ≤ λ)` that a Poisson random variable `X_λ ~ Poisson(λ)` does not exceed
its expectation `λ` (`main.tex:86-90`). -/
noncomputable def poissonProbLeMean (lam : ℝ) : ℝ :=
  (poissonMeasure lam.toNNReal).real {k : ℕ | (k : ℝ) ≤ lam}

lemma poissonProbLeMean_def (lam : ℝ) :
    poissonProbLeMean lam = (poissonMeasure lam.toNNReal).real {k : ℕ | (k : ℝ) ≤ lam} := by
  rfl

@[simp]
lemma poissonProbLeMean_apply (lam : ℝ) :
    poissonProbLeMean lam = (poissonMeasure lam.toNNReal).real {k : ℕ | (k : ℝ) ≤ lam} := by
  rfl

/-- 1-indexed geometric distribution `Y_p` on `{1, 2, ...}` with `P(Y_p = k) = p (1 - p)^{k - 1}`,
transparently aliasing canonical `ProbabilityTheory.shiftedGeometricMeasure`
(`main.tex:149-155`). -/
noncomputable abbrev shiftedGeometricMeasure (p : I) : Measure ℕ :=
  ProbabilityTheory.shiftedGeometricMeasure p

lemma shiftedGeometricMeasure_def (p : I) :
    shiftedGeometricMeasure p = (geometricMeasure p).map (· + 1) :=
  ProbabilityTheory.shiftedGeometricMeasure_def p

@[simp]
lemma shiftedGeometricMeasure_apply (p : I) :
    shiftedGeometricMeasure p = (geometricMeasure p).map (· + 1) :=
  ProbabilityTheory.shiftedGeometricMeasure_def p

/-- Closed-form probability `f(p) := 1 - (1 - p)^{⌊1 / p⌋₊}` for `p ∈ (0, 1]` representing
`P(Y_p ≤ E[Y_p]) = P(Y_p ≤ 1 / p)` (`main.tex:157-160`). -/
noncomputable def geomProbLeMean (p : ℝ) : ℝ :=
  1 - (1 - p) ^ ⌊1 / p⌋₊

lemma geomProbLeMean_def (p : ℝ) :
    geomProbLeMean p = 1 - (1 - p) ^ ⌊1 / p⌋₊ := by
  rfl

@[simp]
lemma geomProbLeMean_apply (p : ℝ) :
    geomProbLeMean p = 1 - (1 - p) ^ ⌊1 / p⌋₊ := by
  rfl

/-- Pascal distribution `B^*(r, p)` on `{r, r + 1, ...}` with `P(B^*(r, p) = j) =
\binom{j - 1}{r - 1} (1 - p)^{j - r} p^r`, obtained by shifting
`TauCeti.Probability.negativeBinomialMeasure r p` by `+ r` (`main.tex:207-216`). -/
noncomputable def shiftedPascalMeasure (r : ℕ) (p : ℝ) : Measure ℕ :=
  (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) p).map (· + r)

lemma shiftedPascalMeasure_def (r : ℕ) (p : ℝ) :
    shiftedPascalMeasure r p =
      (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) p).map (· + r) := by
  rfl

@[simp]
lemma shiftedPascalMeasure_apply (r : ℕ) (p : ℝ) :
    shiftedPascalMeasure r p =
      (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) p).map (· + r) := by
  rfl

/-- Sum expression `f_r(p) := ∑_{k = r}^{⌊r / p⌋₊} \binom{k - 1}{r - 1} p^r (1 - p)^{k - r}` for
`P(B^*(r, p) ≤ r / p)` (`main.tex:251-253`). -/
noncomputable def pascalProbLeMean (r : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc r ⌊(r : ℝ) / p⌋₊,
    ((k - 1).choose (r - 1) : ℝ) * p ^ r * (1 - p) ^ (k - r)

lemma pascalProbLeMean_def (r : ℕ) (p : ℝ) :
    pascalProbLeMean r p =
      ∑ k ∈ Finset.Icc r ⌊(r : ℝ) / p⌋₊,
        ((k - 1).choose (r - 1) : ℝ) * p ^ r * (1 - p) ^ (k - r) := by
  rfl

@[simp]
lemma pascalProbLeMean_apply (r : ℕ) (p : ℝ) :
    pascalProbLeMean r p =
      ∑ k ∈ Finset.Icc r ⌊(r : ℝ) / p⌋₊,
        ((k - 1).choose (r - 1) : ℝ) * p ^ r * (1 - p) ^ (k - r) := by
  rfl

/-- Right-hand endpoint sequence `a_r(n) := (r / (n + 1))^r ∑_{k = r}^n \binom{k - 1}{r - 1}
(1 - r / (n + 1))^{k - r}` for `n ≥ r` (`main.tex:286-291`). -/
noncomputable def pascalEndpointSeq (r n : ℕ) : ℝ :=
  ((r : ℝ) / ((n : ℝ) + 1)) ^ r *
    ∑ k ∈ Finset.Icc r n,
      ((k - 1).choose (r - 1) : ℝ) * (1 - (r : ℝ) / ((n : ℝ) + 1)) ^ (k - r)

lemma pascalEndpointSeq_def (r n : ℕ) :
    pascalEndpointSeq r n =
      ((r : ℝ) / ((n : ℝ) + 1)) ^ r *
        ∑ k ∈ Finset.Icc r n,
          ((k - 1).choose (r - 1) : ℝ) * (1 - (r : ℝ) / ((n : ℝ) + 1)) ^ (k - r) := by
  rfl

@[simp]
lemma pascalEndpointSeq_apply (r n : ℕ) :
    pascalEndpointSeq r n =
      ((r : ℝ) / ((n : ℝ) + 1)) ^ r *
        ∑ k ∈ Finset.Icc r n,
          ((k - 1).choose (r - 1) : ℝ) * (1 - (r : ℝ) / ((n : ℝ) + 1)) ^ (k - r) := by
  rfl

/-- Conjecture posed by the referee (`main.tex:220-225`, `255-257`, `293-295`): for every
positive integer `r ≥ 1`, `inf_{0 < p ≤ 1} P(B^*(r, p) ≤ r / p) = (r / (r + 1))^r`. -/
def pascalInfConjecture : Prop :=
  ∀ (r : ℕ), 1 ≤ r →
    sInf {y : ℝ | ∃ p ∈ Ioc (0 : ℝ) 1,
      y = (shiftedPascalMeasure r p).real {j : ℕ | (j : ℝ) ≤ (r : ℝ) / p}} =
      ((r : ℝ) / ((r : ℝ) + 1)) ^ r

lemma pascalInfConjecture_def :
    pascalInfConjecture =
      ∀ (r : ℕ), 1 ≤ r →
        sInf {y : ℝ | ∃ p ∈ Ioc (0 : ℝ) 1,
          y = (shiftedPascalMeasure r p).real {j : ℕ | (j : ℝ) ≤ (r : ℝ) / p}} =
          ((r : ℝ) / ((r : ℝ) + 1)) ^ r := by
  rfl

end Papers.arxiv_2210_16515
