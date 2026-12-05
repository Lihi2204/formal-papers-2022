module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Ma, Ronghui Wu, "On a sum involving
   general arithmetic functions and the integral part function", arXiv:2205.08773,
   https://arxiv.org/abs/2205.08773. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.Monomial.VaalerSawtooth
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Definitions for Ma--Wu (arXiv:2205.08773)

This module defines the arithmetic sums and auxiliary objects studied by Jing Ma and Ronghui Wu,
*On a sum involving general arithmetic functions and the integral part function* (arXiv:2205.08773):

* `idArith`: the identity arithmetic function $\mathrm{id}(n) = n$ valued in $\mathbb{C}$.
* `primeIndicator`: the prime indicator arithmetic function $\mathbb{1}_{\mathbb{P}}$ from (1.8).
* `floorDivSum`: the main integral-part sum $S_f(x) = \sum_{n \le x} f(\lfloor x/n \rfloor) /
  \lfloor x/n \rfloor$.
* `mainSeries`: the leading-term series $\sum_{m \ge 1} f(m) / (m^2 (m + 1))$.
* `dyadicSawtoothSum`: the dyadic sawtooth sum $\mathfrak{S}_\delta^f(x, D)$ from Section 3.
* `sawtoothRemainder`: the remainder sum $R_\delta^f(x)$ from Sections 4 and 5.
* `floorDivSumLow` and `floorDivSumHigh`: the split sums $S_f^\dag(x)$ and $S_f^\sharp(x)$.
-/

public section

namespace Papers.arxiv_2205_08773

open scoped ArithmeticFunction

/-- The complex-valued identity arithmetic function $\mathrm{id}(n) = n$ (`main.tex:267`). -/
noncomputable def idArith : ArithmeticFunction ℂ :=
  (ArithmeticFunction.id : ArithmeticFunction ℂ)

/-- Evaluation of `idArith` at any natural number $n$. -/
@[simp]
theorem idArith_apply (n : ℕ) : idArith n = (n : ℂ) := by
  simp [idArith]

/-- The prime indicator arithmetic function $\mathbb{1}_{\mathbb{P}}$ from equation (1.8)
(`main.tex:319-323`). -/
noncomputable def primeIndicator : ArithmeticFunction ℂ where
  toFun n := if Nat.Prime n then (1 : ℂ) else 0
  map_zero' := by simp [Nat.not_prime_zero]

/-- Evaluation of `primeIndicator` at any natural number $n$. -/
@[simp]
theorem primeIndicator_apply (n : ℕ) :
    primeIndicator n = if Nat.Prime n then (1 : ℂ) else 0 := by rfl

/-- The prime indicator is bounded in norm by $1$. -/
theorem norm_primeIndicator_le_one (n : ℕ) : ‖primeIndicator n‖ ≤ 1 := by
  by_cases h : Nat.Prime n <;> simp [primeIndicator, h]

/-- The integral-part sum
$S_f(x) := \sum_{1 \le n \le x} \frac{f(\lfloor x/n \rfloor)}{\lfloor x/n \rfloor}$
(`main.tex:194, 258-259`). -/
noncomputable def floorDivSum (f : ArithmeticFunction ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f ⌊x / (n : ℝ)⌋₊ / (⌊x / (n : ℝ)⌋₊ : ℂ)

/-- Definitional unfolding of `floorDivSum`. -/
theorem floorDivSum_def (f : ArithmeticFunction ℂ) (x : ℝ) :
    floorDivSum f x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f ⌊x / (n : ℝ)⌋₊ / (⌊x / (n : ℝ)⌋₊ : ℂ) := by rfl

/-- The leading-term series $\sum_{m \ge 1} \frac{f(m)}{m^2 (m + 1)}$ (`main.tex:280, 298`).
Indexed over $m \in \mathbb{N}$ shifted by $1$ so every denominator $(m + 1)^2 (m + 2)$ is
manifestly nonzero. -/
noncomputable def mainSeries (f : ArithmeticFunction ℂ) : ℂ :=
  ∑' m : ℕ, f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ))

/-- Definitional unfolding of `mainSeries`. -/
theorem mainSeries_def (f : ArithmeticFunction ℂ) :
    mainSeries f =
      ∑' m : ℕ, f (m + 1) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ)) := by rfl

/-- The dyadic sawtooth sum
$\mathfrak{S}_\delta^f(x, D) :=
  \sum_{D < d \le 2D} \frac{f(d)}{d} \psi\!\left(\frac{x}{d+\delta}\right)$
from Section 3 (`main.tex:387`). -/
noncomputable def dyadicSawtoothSum (f : ArithmeticFunction ℂ) (δ x D : ℝ) : ℂ :=
  ∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊,
    (f d / (d : ℂ)) * (CircleMethod.sawtooth (x / ((d : ℝ) + δ)) : ℂ)

/-- Definitional unfolding of `dyadicSawtoothSum`. -/
theorem dyadicSawtoothSum_def (f : ArithmeticFunction ℂ) (δ x D : ℝ) :
    dyadicSawtoothSum f δ x D =
      ∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊,
        (f d / (d : ℂ)) * (CircleMethod.sawtooth (x / ((d : ℝ) + δ)) : ℂ) := by rfl

/-- The sawtooth remainder sum
$R_\delta^f(x) := \sum_{N_f < m \le x / N_f} \frac{f(m)}{m} \psi\!\left(\frac{x}{m+\delta}\right)$
from Sections 4 and 5 (`main.tex:483, 548`). -/
noncomputable def sawtoothRemainder (f : ArithmeticFunction ℂ) (δ x N : ℝ) : ℂ :=
  ∑ m ∈ Finset.Ioc ⌊N⌋₊ ⌊x / N⌋₊,
    (f m / (m : ℂ)) * (CircleMethod.sawtooth (x / ((m : ℝ) + δ)) : ℂ)

/-- Definitional unfolding of `sawtoothRemainder`. -/
theorem sawtoothRemainder_def (f : ArithmeticFunction ℂ) (δ x N : ℝ) :
    sawtoothRemainder f δ x N =
      ∑ m ∈ Finset.Ioc ⌊N⌋₊ ⌊x / N⌋₊,
        (f m / (m : ℂ)) * (CircleMethod.sawtooth (x / ((m : ℝ) + δ)) : ℂ) := by rfl

/-- The low-range part $S_f^\dag(x) := \sum_{1 \le n \le N} f(\lfloor x/n \rfloor) /
\lfloor x/n \rfloor$ (`main.tex:464, 529`). -/
noncomputable def floorDivSumLow (f : ArithmeticFunction ℂ) (x N : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, f ⌊x / (n : ℝ)⌋₊ / (⌊x / (n : ℝ)⌋₊ : ℂ)

/-- Definitional unfolding of `floorDivSumLow`. -/
theorem floorDivSumLow_def (f : ArithmeticFunction ℂ) (x N : ℝ) :
    floorDivSumLow f x N =
      ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, f ⌊x / (n : ℝ)⌋₊ / (⌊x / (n : ℝ)⌋₊ : ℂ) := by rfl

/-- The high-range part $S_f^\sharp(x) := \sum_{N < n \le x} f(\lfloor x/n \rfloor) /
\lfloor x/n \rfloor$ (`main.tex:465, 530`). -/
noncomputable def floorDivSumHigh (f : ArithmeticFunction ℂ) (x N : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊x⌋₊, f ⌊x / (n : ℝ)⌋₊ / (⌊x / (n : ℝ)⌋₊ : ℂ)

/-- Definitional unfolding of `floorDivSumHigh`. -/
theorem floorDivSumHigh_def (f : ArithmeticFunction ℂ) (x N : ℝ) :
    floorDivSumHigh f x N =
      ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊x⌋₊, f ⌊x / (n : ℝ)⌋₊ / (⌊x / (n : ℝ)⌋₊ : ℂ) := by rfl

/-- Equation (4.1) / (5.1) (`main.tex:460, 525`): splitting $S_f(x) = S_f^\dag(x) + S_f^\sharp(x)$
for $N \le x$. -/
theorem floorDivSum_eq_low_add_high (f : ArithmeticFunction ℂ) {x N : ℝ} (hNx : N ≤ x) :
    floorDivSum f x = floorDivSumLow f x N + floorDivSumHigh f x N := by
  rw [floorDivSum_def, floorDivSumLow_def, floorDivSumHigh_def]
  have hle : ⌊N⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hNx
  have hdisj : Disjoint (Finset.Icc 1 ⌊N⌋₊) (Finset.Ioc ⌊N⌋₊ ⌊x⌋₊) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at ha1 ha2
    omega
  have hunion : Finset.Icc 1 ⌊N⌋₊ ∪ Finset.Ioc ⌊N⌋₊ ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← Finset.sum_union hdisj, hunion]

/-- Equation (3.1) (`main.tex:392`): if $f = \mathrm{id} \ast g$ and $d \ge 1$, then
$\frac{f(d)}{d} = \sum_{m \mid d} \frac{g(m)}{m}$. -/
theorem div_self_eq_sum_divisors {f g : ArithmeticFunction ℂ}
    (hfg : f = idArith * g) {d : ℕ} (hd : 1 ≤ d) :
    f d / (d : ℂ) = ∑ m ∈ d.divisors, g m / (m : ℂ) := by
  have hd0 : d ≠ 0 := by omega
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  rw [hfg, ArithmeticFunction.mul_apply, Finset.sum_div]
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b ↦ idArith a * g b / (d : ℂ))]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_dvd : m ∣ d := Nat.dvd_of_mem_divisors hm
  have hm0 : m ≠ 0 := (Nat.pos_of_mem_divisors hm).ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hdm : ((d / m : ℕ) : ℂ) * (m : ℂ) = (d : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel hm_dvd
  rw [idArith_apply]
  field_simp [hdC, hmC]
  linear_combination g m * hdm

end Papers.arxiv_2205_08773
