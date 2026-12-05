module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Hassani, Mohammadreza Esfandiari, "On
   the geometric mean of the values of positive multiplicative arithmetical functions",
   arXiv:2210.04605, https://arxiv.org/abs/2210.04605, DOI: https://doi.org/10.46298/cm.10133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.StronglyMultiplicative
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import PaperLib.NumberTheory.EulerProduct.MertensFirst
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Definitions and Elementary Identities (`arXiv:2210.04605`)

Core summatory functions, asymptotic constants, and exact logarithmic prime-power identities from
Hassani and Esfandiari, *On the geometric mean of the values of positive multiplicative
arithmetical functions* (`arXiv:2210.04605`).

The geometric mean $G_f(n)$ is represented by the canonical `ArithmeticFunction.geomMean f n`, and
the square-free kernel $\kappa(n) = \prod_{p \mid n} p$ is represented by
`ArithmeticFunction.radical n`.

## Main declarations

* `Papers.arxiv_2210_04605.sumS1`, `Papers.arxiv_2210_04605.sumS2`,
  `Papers.arxiv_2210_04605.sumS3`: the auxiliary prime sums $S_1(n)$, $S_2(n)$, and $S_3(n)$ from
  Section 2.
* `Papers.arxiv_2210_04605.constCQ`, `Papers.arxiv_2210_04605.constEta0`,
  `Papers.arxiv_2210_04605.constRho`: the convergent prime series $C_Q$, the linear-term
  constant $\eta_0$, and the Euler-type product $\varrho_f$.
* `Papers.arxiv_2210_04605.mul_log_geomMean_eq_sum_prime_pow`,
  `Papers.arxiv_2210_04605.mul_log_geomMean_eq_sum_prime_add_prime_pow`,
  `Papers.arxiv_2210_04605.mul_log_geomMean_stronglyMultiplicative`: exact identities for
  $n \log G_f(n)$.
* `Papers.arxiv_2210_04605.sum_primesLE_div_mul_log_Q_eq`,
  `Papers.arxiv_2210_04605.sum_Icc_cardDistinctFactors_eq_sumS1`,
  `Papers.arxiv_2210_04605.sum_Icc_log_radical_eq_sumS2`,
  `Papers.arxiv_2210_04605.mul_log_geomMean_radical_eq_sumS2`: decompositions linking $S_1$,
  $S_2$, $S_3$, $\omega$, and the square-free kernel $\kappa$.

## Source correspondence

* `CiM-728-Hassani_Esfandiari.tex`:
  * Section 1 (`nGn-key`, lines 68–76): `mul_log_geomMean_eq_sum_prime_pow`,
    `mul_log_geomMean_eq_sum_prime_add_prime_pow`.
  * Section 1 (`nGn-key-strong`, lines 78–80): `mul_log_geomMean_stronglyMultiplicative`.
  * Section 1 (`strong-mult-gem-mean-thm`, lines 95–98): `constRho`.
  * Section 1 (`sum-Q-thm`, `eta-0`, `CQ`, lines 118–125): `constEta0`, `constCQ`.
  * Section 2 (lines 130–141): `sumS1`, `sumS2`, `sumS3`, `sum_primesLE_div_mul_log_Q_eq`.
  * Section 2 (lines 147–152): `sum_Icc_cardDistinctFactors_eq_sumS1`.
  * Section 2 (lines 191–196, 354): `sum_Icc_log_radical_eq_sumS2`,
    `mul_log_geomMean_radical_eq_sumS2`.

## Formalization Notes

None.
-/

public section

namespace ArithmeticFunction
export PaperLib.ArithmeticFunction (IsStronglyMultiplicative)
end ArithmeticFunction

open Finset PaperLib
open scoped ArithmeticFunction ArithmeticFunction.omega

namespace Papers.arxiv_2210_04605

/-! ### Auxiliary prime sums and constants -/

/-- The auxiliary prime sum `S₁(n) = ∑_{p ≤ n} ⌊n / p⌋` from Section 2. -/
noncomputable def sumS1 (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ)

/-- Definitional unfolding of `sumS1`. -/
theorem sumS1_def (n : ℕ) :
    sumS1 n = ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) := by
  rfl

/-- At `n = 0`, `sumS1 0 = 0`. -/
@[simp]
theorem sumS1_zero : sumS1 0 = 0 := by
  simp [sumS1_def]

/-- The auxiliary prime sum `S₂(n) = ∑_{p ≤ n} ⌊n / p⌋ log p` from Section 2. -/
noncomputable def sumS2 (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)

/-- Definitional unfolding of `sumS2`. -/
theorem sumS2_def (n : ℕ) :
    sumS2 n = ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  rfl

/-- At `n = 0`, `sumS2 0 = 0`. -/
@[simp]
theorem sumS2_zero : sumS2 0 = 0 := by
  simp [sumS2_def]

/-- The auxiliary prime sum `S₃(n) = ∑_{p ≤ n} ⌊n / p⌋ log (1 + (Q(p) - α p^d) / (α p^d))`
from Section 2, with `E(x) = Q(x) - α x^d`. -/
noncomputable def sumS3 (Q : ℝ → ℝ) (d α : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n,
    ((n / p : ℕ) : ℝ) * Real.log (1 + (Q (p : ℝ) - α * (p : ℝ) ^ d) / (α * (p : ℝ) ^ d))

/-- Definitional unfolding of `sumS3`. -/
theorem sumS3_def (Q : ℝ → ℝ) (d α : ℝ) (n : ℕ) :
    sumS3 Q d α n =
      ∑ p ∈ Nat.primesLE n,
        ((n / p : ℕ) : ℝ) * Real.log (1 + (Q (p : ℝ) - α * (p : ℝ) ^ d) / (α * (p : ℝ) ^ d)) := by
  rfl

/-- At `n = 0`, `sumS3 Q d α 0 = 0`. -/
@[simp]
theorem sumS3_zero (Q : ℝ → ℝ) (d α : ℝ) : sumS3 Q d α 0 = 0 := by
  simp [sumS3_def]

/-- Rewrites each summand of `sumS3` using `1 + (Q(p) - α p^d) / (α p^d) = Q(p) / (α p^d)`
when `α ≠ 0`. -/
theorem sumS3_eq_sum_log_div (Q : ℝ → ℝ) (d : ℝ) {α : ℝ} (hα : α ≠ 0) (n : ℕ) :
    sumS3 Q d α n =
      ∑ p ∈ Nat.primesLE n,
        ((n / p : ℕ) : ℝ) * Real.log (Q (p : ℝ) / (α * (p : ℝ) ^ d)) := by
  rw [sumS3_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
  have hden : α * (p : ℝ) ^ d ≠ 0 := mul_ne_zero hα (Real.rpow_pos_of_pos hp_pos d).ne'
  have harg : 1 + (Q (p : ℝ) - α * (p : ℝ) ^ d) / (α * (p : ℝ) ^ d) =
      Q (p : ℝ) / (α * (p : ℝ) ^ d) := by
    field_simp
    ring
  rw [harg]

/-- The constant `C_Q = ∑_p (1 / p) log (Q(p) / (α p^d))` from Theorem 1.3 (`\eqref{CQ}`). -/
noncomputable def constCQ (Q : ℝ → ℝ) (d α : ℝ) : ℝ :=
  ∑' p : Nat.Primes, (1 / ((p : ℕ) : ℝ)) * Real.log (Q ((p : ℕ) : ℝ) / (α * ((p : ℕ) : ℝ) ^ d))

/-- Definitional unfolding of `constCQ`. -/
theorem constCQ_def (Q : ℝ → ℝ) (d α : ℝ) :
    constCQ Q d α =
      ∑' p : Nat.Primes,
        (1 / ((p : ℕ) : ℝ)) * Real.log (Q ((p : ℕ) : ℝ) / (α * ((p : ℕ) : ℝ) ^ d)) := by
  rfl

/-- Natural-number prime-indicator form of `constCQ`. -/
theorem constCQ_eq_tsum_nat (Q : ℝ → ℝ) (d α : ℝ) :
    constCQ Q d α =
      ∑' p : ℕ, if p.Prime then
        (1 / (p : ℝ)) * Real.log (Q (p : ℝ) / (α * (p : ℝ) ^ d)) else 0 := by
  rw [constCQ_def]
  exact Nat.Primes.tsum_eq_tsum_ite
    (fun p : ℕ ↦ (1 / (p : ℝ)) * Real.log (Q (p : ℝ) / (α * (p : ℝ) ^ d)))

/-- The linear-term constant `η₀ = M log α + d (γ + E - 1) + C_Q` from Theorem 1.3
(`\eqref{eta-0}`). -/
noncomputable def constEta0 (Q : ℝ → ℝ) (d α : ℝ) : ℝ :=
  EulerProduct.meisselMertensConstant * Real.log α +
    d * (Real.eulerMascheroniConstant + EulerProduct.mertensFirstConstant - 1) +
    constCQ Q d α

/-- Definitional unfolding of `constEta0`. -/
theorem constEta0_def (Q : ℝ → ℝ) (d α : ℝ) :
    constEta0 Q d α =
      EulerProduct.meisselMertensConstant * Real.log α +
        d * (Real.eulerMascheroniConstant + EulerProduct.mertensFirstConstant - 1) +
        constCQ Q d α := by
  rfl

/-- The Euler-type prime product `ϱ_f = ∏_p (f(p) / (α p^d)) ^ (1 / p)` from Theorem 1.1. -/
noncomputable def constRho (f : ArithmeticFunction ℝ) (d α : ℝ) : ℝ :=
  ∏' p : Nat.Primes, (f (p : ℕ) / (α * ((p : ℕ) : ℝ) ^ d)) ^ ((1 : ℝ) / ((p : ℕ) : ℝ))

/-- Definitional unfolding of `constRho`. -/
theorem constRho_def (f : ArithmeticFunction ℝ) (d α : ℝ) :
    constRho f d α =
      ∏' p : Nat.Primes,
        (f (p : ℕ) / (α * ((p : ℕ) : ℝ) ^ d)) ^ ((1 : ℝ) / ((p : ℕ) : ℝ)) := by
  rfl

/-! ### Exact logarithmic prime-power identities -/

/-- For any positive multiplicative arithmetic function `f` and `n ≠ 0`, `n log G_f(n)` decomposes
over prime powers `p^a ≤ n` (`a ≥ 1`) with differences `log f(p^a) - log f(p^(a - 1))`. -/
theorem mul_log_geomMean_eq_sum_prime_pow {f : ArithmeticFunction ℝ}
    (hmult : f.IsMultiplicative) (hpos : ∀ k, k ≠ 0 → 0 < f k) {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) * Real.log (ArithmeticFunction.geomMean f n) =
      ∑ p ∈ Nat.primesLE n, ∑ a ∈ Finset.Icc 1 (Nat.log p n),
        ((n / p ^ a : ℕ) : ℝ) * (Real.log (f (p ^ a)) - Real.log (f (p ^ (a - 1)))) := by
  rw [ArithmeticFunction.mul_log_geomMean_eq_sum_log hpos hn,
    PaperLib.ArithmeticFunction.IsMultiplicative.sum_Icc_log_eq_sum_prime_pow hmult hpos n,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
  have hple : p ≤ n := Nat.le_of_mem_primesLE hp
  have hlog1 : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hpp.one_lt (by simpa using hple)
  have hinsert : Finset.Icc 1 (Nat.log p n) = insert 1 (Finset.Icc 2 (Nat.log p n)) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : 1 ∉ Finset.Icc 2 (Nat.log p n) := by simp
  rw [hinsert, Finset.sum_insert hnotmem]
  simp only [pow_one, Nat.sub_self, pow_zero, hmult.map_one, Real.log_one, sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
  have hpa_pos : 0 < f (p ^ a) := hpos _ (pow_ne_zero a hpp.ne_zero)
  have hpa1_pos : 0 < f (p ^ (a - 1)) := hpos _ (pow_ne_zero (a - 1) hpp.ne_zero)
  rw [Real.log_div hpa_pos.ne' hpa1_pos.ne']

/-- Split prime-power identity `\eqref{nGn-key}` for positive multiplicative arithmetic functions:
separates the first-power term `∑_{p ≤ n} ⌊n / p⌋ log f(p)` from `a ≥ 2`. -/
theorem mul_log_geomMean_eq_sum_prime_add_prime_pow {f : ArithmeticFunction ℝ}
    (hmult : f.IsMultiplicative) (hpos : ∀ k, k ≠ 0 → 0 < f k) {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) * Real.log (ArithmeticFunction.geomMean f n) =
      (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (f p)) +
        ∑ p ∈ Nat.primesLE n, ∑ a ∈ Finset.Icc 2 (Nat.log p n),
          ((n / p ^ a : ℕ) : ℝ) * Real.log (f (p ^ a) / f (p ^ (a - 1))) := by
  rw [ArithmeticFunction.mul_log_geomMean_eq_sum_log hpos hn,
    PaperLib.ArithmeticFunction.IsMultiplicative.sum_Icc_log_eq_sum_prime_pow hmult hpos n]

/-- Strong multiplicativity identity `\eqref{nGn-key-strong}`: for positive strongly multiplicative
`f` and `n ≠ 0`, `n log G_f(n) = ∑_{p ≤ n} ⌊n / p⌋ log f(p)`. -/
theorem mul_log_geomMean_stronglyMultiplicative {f : ArithmeticFunction ℝ}
    (hsm : f.IsStronglyMultiplicative) (hpos : ∀ k, k ≠ 0 → 0 < f k) {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) * Real.log (ArithmeticFunction.geomMean f n) =
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (f p) :=
  hsm.mul_log_geomMean_eq_sum_primesLE hpos hn

/-- Breakup of `∑_{p ≤ n} ⌊n / p⌋ log Q(p)` into `(log α) S₁(n) + d S₂(n) + S₃(n)` from
Section 2 when `α > 0` and `Q(p) > 0` for all primes `p`. -/
theorem sum_primesLE_div_mul_log_Q_eq (Q : ℝ → ℝ) (d : ℝ) {α : ℝ} (hα : 0 < α)
    (hQpos : ∀ p : ℕ, p.Prime → 0 < Q (p : ℝ)) (n : ℕ) :
    (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (Q (p : ℝ))) =
      Real.log α * sumS1 n + d * sumS2 n + sumS3 Q d α n := by
  rw [sumS1_def, sumS2_def, sumS3_eq_sum_log_div Q d hα.ne' n,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
  have hQp : 0 < Q (p : ℝ) := hQpos p hpp
  have hpd_pos : 0 < (p : ℝ) ^ d := Real.rpow_pos_of_pos hp_pos d
  have hden_pos : 0 < α * (p : ℝ) ^ d := mul_pos hα hpd_pos
  rw [Real.log_div hQp.ne' hden_pos.ne', Real.log_mul hα.ne' hpd_pos.ne',
    Real.log_rpow hp_pos]
  ring

/-- Summatory identity `∑_{k = 1}^n ω(k) = S₁(n)` from Section 2. -/
theorem sum_Icc_cardDistinctFactors_eq_sumS1 (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (ω k : ℝ)) = sumS1 n := by
  have h := ArithmeticFunction.sum_Icc_cardDistinctFactors_eq_sum_primesLE_div n
  have hcast : (∑ k ∈ Finset.Icc 1 n, (ω k : ℝ)) = ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [hcast, sumS1_def]

/-- Summatory identity `∑_{k = 1}^n log κ(k) = S₂(n)` from Section 2. -/
theorem sum_Icc_log_radical_eq_sumS2 (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, Real.log (ArithmeticFunction.radical k : ℝ)) = sumS2 n := by
  rw [sumS2_def]
  exact ArithmeticFunction.sum_Icc_log_radical_eq_sum_primesLE_div_mul_log n

/-- Geometric mean identity `n log G_κ(n) = S₂(n)` for `n ≠ 0` used in Corollary 1.2. -/
theorem mul_log_geomMean_radical_eq_sumS2 {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) * Real.log (ArithmeticFunction.geomMean
      (ArithmeticFunction.radical : ArithmeticFunction ℝ) n) = sumS2 n := by
  rw [sumS2_def]
  exact ArithmeticFunction.mul_log_geomMean_radical_eq_sum_primesLE hn

end Papers.arxiv_2210_04605
