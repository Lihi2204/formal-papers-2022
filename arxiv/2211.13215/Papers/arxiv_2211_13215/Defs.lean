module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milo Moses, "Partial Liouville sums over
   divisors", arXiv:2211.13215, https://arxiv.org/abs/2211.13215. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Core Definitions and Divisor-Sum Identities for `arXiv:2211.13215`

This module defines the partial divisor sums $M(n, z)$ and $L(n, z)$, the averaged progression sums
$f_x(q)$, their Möbius transforms $g_x(q)$, and the normalized exponential sums $S_x(\alpha)$ from
Milo Moses, *Partial Liouville sums over divisors* (`arXiv:2211.13215`), together with `EReal`
$\limsup < \infty$ equivalences, Möbius inversion identities, and divisor-sum exchange formulas.

## Main declarations

- `Papers.«arxiv-2211.13215».moebiusPartialSum`,
  `Papers.«arxiv-2211.13215».liouvillePartialSum`: the partial divisor sums
  $M(n, z) = \sum_{d \mid n,\, d < z} \mu(d)$ and
  $L(n, z) = \sum_{d \mid n,\, d < z} \lambda(d)$, including the closed form at $z = 3$.
- `Papers.«arxiv-2211.13215».zeroAtZero`,
  `Papers.«arxiv-2211.13215».expAvgSumFromZero`, `Papers.«arxiv-2211.13215».expAvgSum`,
  `Papers.«arxiv-2211.13215».avgMultipleSumFromZero`, `Papers.«arxiv-2211.13215».avgMultipleSum`,
  `Papers.«arxiv-2211.13215».moebiusAvgSumFromZero`, `Papers.«arxiv-2211.13215».moebiusAvgSum`:
  both zero-indexed ($n \ge 0$) and positive-indexed ($n \ge 1$) versions of $S_x$, $f_x$, and
  $g_x$, along with `zeroAtZero` transfer and Möbius inversion identities.
- `Papers.«arxiv-2211.13215».limsup_ereal_lt_top_iff_eventually_le`: characterization of
  $\limsup_{x \to \infty} F(x) < \infty$ in `EReal` as eventual boundedness above.
- `Papers.«arxiv-2211.13215».sum_Ico_mul_liouvillePartialSum_eq`,
  `Papers.«arxiv-2211.13215».inv_mul_sum_Ico_mul_liouvillePartialSum_eq`: exact divisor-sum
  regrouping for $\sum_{1 \le n < x} a_{n,x} L(n, z)$.

## Source correspondence

- `Partial-Liouville-Sums.tex`:
  - Section 1 ($M(n, z)$, $L(n, z)$): `moebiusPartialSum`, `liouvillePartialSum`.
  - Section 2 (Lemma 2.1 notation $f_x(q)$, $g_x(q)$, $S_x(b/q)$):
    `avgMultipleSumFromZero`, `moebiusAvgSumFromZero`, `expAvgSumFromZero` (and positive-indexed
    `avgMultipleSum`, `moebiusAvgSum`, `expAvgSum`).
  - Proof of Proposition 1 and Theorem 1.1 sum exchange:
    `sum_Ico_mul_liouvillePartialSum_eq`, `inv_mul_sum_Ico_mul_liouvillePartialSum_eq`.
-/

@[expose] public section

open Filter Finset
open scoped Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_2211_13215

/-! ### Partial Möbius and Liouville divisor sums -/

/-- The partial Möbius divisor sum $M(n, z) = \sum_{d \mid n,\, d < z} \mu(d)$. -/
noncomputable def moebiusPartialSum (n : ℕ) (z : ℝ) : ℤ :=
  ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), μ d

/-- Definitional equality for `moebiusPartialSum`. -/
theorem moebiusPartialSum_def (n : ℕ) (z : ℝ) :
    moebiusPartialSum n z = ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), μ d :=
  rfl

/-- At $n = 0$, the partial Möbius sum vanishes identically. -/
@[simp, grind =]
theorem moebiusPartialSum_zero (z : ℝ) : moebiusPartialSum 0 z = 0 := by
  simp [moebiusPartialSum]

/-- Characterization of `moebiusPartialSum` using the integer cutoff `d < ⌈z⌉₊`. -/
theorem moebiusPartialSum_eq_sum_filter_lt_ceil (n : ℕ) (z : ℝ) :
    moebiusPartialSum n z = ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ d < ⌈z⌉₊), μ d := by
  simp only [moebiusPartialSum_def, Nat.lt_ceil]

/-- When $z \le 1$, no positive divisor of $n$ satisfies $d < z$, so `moebiusPartialSum n z = 0`. -/
theorem moebiusPartialSum_of_le_one (n : ℕ) {z : ℝ} (hz : z ≤ 1) :
    moebiusPartialSum n z = 0 := by
  rw [moebiusPartialSum_def, Finset.sum_eq_zero]
  intro d hd
  rw [Finset.mem_filter] at hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_mem_divisors hd.1)
  linarith [hd.2]

/-- The partial Liouville divisor sum $L(n, z) = \sum_{d \mid n,\, d < z} \lambda(d)$. -/
noncomputable def liouvillePartialSum (n : ℕ) (z : ℝ) : ℤ :=
  ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), ArithmeticFunction.liouville d

/-- Definitional equality for `liouvillePartialSum`. -/
theorem liouvillePartialSum_def (n : ℕ) (z : ℝ) :
    liouvillePartialSum n z =
      ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), ArithmeticFunction.liouville d :=
  rfl

/-- At $n = 0$, the partial Liouville sum vanishes identically. -/
@[simp, grind =]
theorem liouvillePartialSum_zero (z : ℝ) : liouvillePartialSum 0 z = 0 := by
  simp [liouvillePartialSum]

/-- Characterization of `liouvillePartialSum` using the integer cutoff `d < ⌈z⌉₊`. -/
theorem liouvillePartialSum_eq_sum_filter_lt_ceil (n : ℕ) (z : ℝ) :
    liouvillePartialSum n z =
      ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ d < ⌈z⌉₊), ArithmeticFunction.liouville d := by
  simp only [liouvillePartialSum_def, Nat.lt_ceil]

/-- When $z \le 1$, no positive divisor of $n$ satisfies $d < z$, so
`liouvillePartialSum n z = 0`. -/
theorem liouvillePartialSum_of_le_one (n : ℕ) {z : ℝ} (hz : z ≤ 1) :
    liouvillePartialSum n z = 0 := by
  rw [liouvillePartialSum_def, Finset.sum_eq_zero]
  intro d hd
  rw [Finset.mem_filter] at hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_mem_divisors hd.1)
  linarith [hd.2]

/-- Closed-form evaluation at $z = 3$: for $n \ge 1$, $L(n, 3) = \mathbf{1}_{2 \nmid n}$. -/
theorem liouvillePartialSum_three {n : ℕ} (hn : 1 ≤ n) :
    liouvillePartialSum n 3 = if 2 ∣ n then 0 else 1 := by
  classical
  have hceil : ⌈(3 : ℝ)⌉₊ = 3 := by norm_num
  rw [liouvillePartialSum_eq_sum_filter_lt_ceil, hceil]
  have hsub : (n.divisors.filter fun d ↦ d < 3) = if 2 ∣ n then {1, 2} else {1} := by
    ext d
    rw [Finset.mem_filter, Nat.mem_divisors]
    by_cases h2 : 2 ∣ n
    · rw [ite_eq_left h2]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hdn, _⟩, hd3⟩ ↦ ?_, ?_⟩
      · have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hn
        omega
      · rintro (rfl | rfl)
        · exact ⟨⟨one_dvd n, by omega⟩, by omega⟩
        · exact ⟨⟨h2, by omega⟩, by omega⟩
    · rw [ite_eq_right h2]
      simp only [Finset.mem_singleton]
      refine ⟨fun ⟨⟨hdn, _⟩, hd3⟩ ↦ ?_, ?_⟩
      · have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hn
        have hd_ne2 : d ≠ 2 := fun h ↦ h2 (h ▸ hdn)
        omega
      · rintro rfl
        exact ⟨⟨one_dvd n, by omega⟩, by omega⟩
  have hL2 : ArithmeticFunction.liouville 2 = -1 := by
    rw [ArithmeticFunction.liouville_apply (by norm_num),
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_two]
    norm_num
  rw [hsub]
  split_ifs with h2
  · rw [Finset.sum_pair (by decide), ArithmeticFunction.liouville_apply_one, hL2]
    norm_num
  · rw [Finset.sum_singleton, ArithmeticFunction.liouville_apply_one]

/-! ### Averaged progression sums, Möbius transforms, and exponential sums -/

/-- Zero-extension at $n = 0$ turning a sequence $(a_{n,x})_{n \ge 1}$ into a sequence on
$n \ge 0$ without changing sums over $n \ge 1$. -/
def zeroAtZero (a : ℕ → ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  if n = 0 then 0 else a n x

/-- Definitional equality for `zeroAtZero`. -/
theorem zeroAtZero_def (a : ℕ → ℝ → ℂ) (n : ℕ) (x : ℝ) :
    zeroAtZero a n x = if n = 0 then 0 else a n x :=
  rfl

/-- At $n = 0$, `zeroAtZero a 0 x` vanishes. -/
@[simp, grind =]
theorem zeroAtZero_zero (a : ℕ → ℝ → ℂ) (x : ℝ) : zeroAtZero a 0 x = 0 := by
  simp [zeroAtZero]

/-- At positive indices $n \ne 0$, `zeroAtZero a n x` agrees with `a n x`. -/
@[simp, grind =]
theorem zeroAtZero_of_ne_zero (a : ℕ → ℝ → ℂ) {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    zeroAtZero a n x = a n x := by
  simp [zeroAtZero, hn]

/-- Normalized exponential average $S_x(\alpha) = x^{-1} \sum_{0 \le n < x} a_{n,x} e(n \alpha)$
for sequences indexed from $n \ge 0$. -/
noncomputable def expAvgSumFromZero (a : ℕ → ℝ → ℂ) (x α : ℝ) : ℂ :=
  (x : ℂ)⁻¹ * ∑ n ∈ Finset.range ⌈x⌉₊, a n x * CircleMethod.stdExp ((n : ℝ) * α)

/-- Definitional equality for `expAvgSumFromZero`. -/
theorem expAvgSumFromZero_def (a : ℕ → ℝ → ℂ) (x α : ℝ) :
    expAvgSumFromZero a x α =
      (x : ℂ)⁻¹ * ∑ n ∈ Finset.range ⌈x⌉₊, a n x * CircleMethod.stdExp ((n : ℝ) * α) :=
  rfl

/-- Normalized exponential average $S_x(\alpha) = x^{-1} \sum_{1 \le n < x} a_{n,x} e(n \alpha)$
for sequences indexed from $n \ge 1$. -/
noncomputable def expAvgSum (a : ℕ → ℝ → ℂ) (x α : ℝ) : ℂ :=
  (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n x * CircleMethod.stdExp ((n : ℝ) * α)

/-- Definitional equality for `expAvgSum`. -/
theorem expAvgSum_def (a : ℕ → ℝ → ℂ) (x α : ℝ) :
    expAvgSum a x α =
      (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n x * CircleMethod.stdExp ((n : ℝ) * α) :=
  rfl

private lemma sum_range_eq_sum_Ico_one {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M)
    (hf0 : f 0 = 0) :
    ∑ n ∈ Finset.range N, f n = ∑ n ∈ Finset.Ico 1 N, f n := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico hN1,
      Finset.sum_insert (by simp), hf0, zero_add]
    rfl

/-- Compatibility between `expAvgSumFromZero (zeroAtZero a)` and `expAvgSum a`. -/
@[simp, grind =]
theorem expAvgSumFromZero_zeroAtZero (a : ℕ → ℝ → ℂ) (x α : ℝ) :
    expAvgSumFromZero (zeroAtZero a) x α = expAvgSum a x α := by
  rw [expAvgSumFromZero_def, expAvgSum_def, sum_range_eq_sum_Ico_one ⌈x⌉₊ _ (by simp)]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Ico.mp hn).1
  rw [zeroAtZero_of_ne_zero a hn0]

/-- Averaged multiple sum $f_x(q) = \frac{q}{x} \sum_{0 \le n < x/q} a_{qn, x}$ for sequences
indexed from $n \ge 0$. -/
noncomputable def avgMultipleSumFromZero (a : ℕ → ℝ → ℂ) (x : ℝ) (q : ℕ) : ℂ :=
  ((q : ℂ) / (x : ℂ)) * ∑ n ∈ Finset.range ⌈x / (q : ℝ)⌉₊, a (q * n) x

/-- Definitional equality for `avgMultipleSumFromZero`. -/
theorem avgMultipleSumFromZero_def (a : ℕ → ℝ → ℂ) (x : ℝ) (q : ℕ) :
    avgMultipleSumFromZero a x q =
      ((q : ℂ) / (x : ℂ)) * ∑ n ∈ Finset.range ⌈x / (q : ℝ)⌉₊, a (q * n) x :=
  rfl

/-- Averaged multiple sum $f_x(q) = \frac{q}{x} \sum_{1 \le n < x/q} a_{qn, x}$ for sequences
indexed from $n \ge 1$. -/
noncomputable def avgMultipleSum (a : ℕ → ℝ → ℂ) (x : ℝ) (q : ℕ) : ℂ :=
  ((q : ℂ) / (x : ℂ)) * ∑ n ∈ Finset.Ico 1 ⌈x / (q : ℝ)⌉₊, a (q * n) x

/-- Definitional equality for `avgMultipleSum`. -/
theorem avgMultipleSum_def (a : ℕ → ℝ → ℂ) (x : ℝ) (q : ℕ) :
    avgMultipleSum a x q =
      ((q : ℂ) / (x : ℂ)) * ∑ n ∈ Finset.Ico 1 ⌈x / (q : ℝ)⌉₊, a (q * n) x :=
  rfl

/-- Compatibility between `avgMultipleSumFromZero (zeroAtZero a)` and `avgMultipleSum a`. -/
@[simp, grind =]
theorem avgMultipleSumFromZero_zeroAtZero (a : ℕ → ℝ → ℂ) (x : ℝ) (q : ℕ) :
    avgMultipleSumFromZero (zeroAtZero a) x q = avgMultipleSum a x q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [avgMultipleSumFromZero_def, avgMultipleSum_def]
  · rw [avgMultipleSumFromZero_def, avgMultipleSum_def,
      sum_range_eq_sum_Ico_one ⌈x / (q : ℝ)⌉₊ _ (by simp)]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Ico.mp hn).1
    rw [zeroAtZero_of_ne_zero a (Nat.mul_ne_zero hq hn0)]

/-- Möbius-inverted progression average $g_x(q) = \sum_{d \mid q} \mu(q/d) f_x(d)$ for sequences
indexed from $n \ge 0$. -/
noncomputable def moebiusAvgSumFromZero (a : ℕ → ℝ → ℂ) (x : ℝ) (q : ℕ) : ℂ :=
  ∑ d ∈ q.divisors, (μ (q / d) : ℂ) * avgMultipleSumFromZero a x d

/-- Definitional equality for `moebiusAvgSumFromZero`. -/
theorem moebiusAvgSumFromZero_def (a : ℕ → ℝ → ℂ) (x : ℝ) (q : ℕ) :
    moebiusAvgSumFromZero a x q =
      ∑ d ∈ q.divisors, (μ (q / d) : ℂ) * avgMultipleSumFromZero a x d :=
  rfl

/-- Möbius-inverted progression average $g_x(q) = \sum_{d \mid q} \mu(q/d) f_x(d)$ for sequences
indexed from $n \ge 1$. -/
noncomputable def moebiusAvgSum (a : ℕ → ℝ → ℂ) (x : ℝ) (q : ℕ) : ℂ :=
  ∑ d ∈ q.divisors, (μ (q / d) : ℂ) * avgMultipleSum a x d

/-- Definitional equality for `moebiusAvgSum`. -/
theorem moebiusAvgSum_def (a : ℕ → ℝ → ℂ) (x : ℝ) (q : ℕ) :
    moebiusAvgSum a x q = ∑ d ∈ q.divisors, (μ (q / d) : ℂ) * avgMultipleSum a x d :=
  rfl

/-- Compatibility between `moebiusAvgSumFromZero (zeroAtZero a)` and `moebiusAvgSum a`. -/
@[simp, grind =]
theorem moebiusAvgSumFromZero_zeroAtZero (a : ℕ → ℝ → ℂ) (x : ℝ) (q : ℕ) :
    moebiusAvgSumFromZero (zeroAtZero a) x q = moebiusAvgSum a x q := by
  simp [moebiusAvgSumFromZero_def, moebiusAvgSum_def]

/-- Möbius inversion recovering $f_x(q) = \sum_{d \mid q} g_x(d)$ for `avgMultipleSumFromZero`
and $q \ge 1$. -/
theorem avgMultipleSumFromZero_eq_sum_divisors_moebiusAvgSumFromZero
    (a : ℕ → ℝ → ℂ) (x : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    avgMultipleSumFromZero a x q = ∑ d ∈ q.divisors, moebiusAvgSumFromZero a x d := by
  symm
  refine (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr fun n _ ↦ ?_) q hq
  rw [Nat.sum_divisorsAntidiagonal' (f := fun u v ↦ (μ u : ℂ) * avgMultipleSumFromZero a x v),
    ← moebiusAvgSumFromZero_def]

/-- Möbius inversion recovering $f_x(q) = \sum_{d \mid q} g_x(d)$ for `avgMultipleSum`
and $q \ge 1$. -/
theorem avgMultipleSum_eq_sum_divisors_moebiusAvgSum
    (a : ℕ → ℝ → ℂ) (x : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    avgMultipleSum a x q = ∑ d ∈ q.divisors, moebiusAvgSum a x d := by
  simpa using avgMultipleSumFromZero_eq_sum_divisors_moebiusAvgSumFromZero (zeroAtZero a) x hq

/-! ### Extended-real `limsup < ∞` equivalence and divisor-sum exchange -/

/-- A real-valued function $F : \mathbb{R} \to \mathbb{R}$ satisfies
$\limsup_{x \to \infty} F(x) < \infty$ in `EReal` if and only if $F$ is eventually bounded above
by some real constant $C \in \mathbb{R}$. -/
theorem limsup_ereal_lt_top_iff_eventually_le {F : ℝ → ℝ} :
    Filter.limsup (fun x : ℝ ↦ (F x : EReal)) atTop < ⊤ ↔ ∃ C : ℝ, ∀ᶠ x in atTop, F x ≤ C := by
  constructor
  · intro h
    obtain ⟨C, hlt, _⟩ := EReal.exists_between_coe_real h
    have hev : ∀ᶠ x in atTop, (F x : EReal) < (C : EReal) :=
      Filter.eventually_lt_of_limsup_lt hlt
    exact ⟨C, hev.mono fun x hx ↦ (EReal.coe_lt_coe_iff.mp hx).le⟩
  · rintro ⟨C, hC⟩
    have hle : Filter.limsup (fun x : ℝ ↦ (F x : EReal)) atTop ≤ (C : EReal) :=
      Filter.limsup_le_of_le (by isBoundedDefault)
        (hC.mono fun x hx ↦ EReal.coe_le_coe_iff.mpr hx)
    exact lt_of_le_of_lt hle (EReal.coe_lt_top C)

/-- Positive eventual upper bound extracted from $\limsup_{x \to \infty} F(x) < \infty$ in
`EReal`. -/
theorem exists_pos_eventually_le_of_limsup_lt_top {F : ℝ → ℝ}
    (h : Filter.limsup (fun x : ℝ ↦ (F x : EReal)) atTop < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, F x ≤ C := by
  obtain ⟨C, hC⟩ := limsup_ereal_lt_top_iff_eventually_le.mp h
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), ?_⟩
  exact hC.mono fun _ hx ↦ hx.trans (le_max_left C 1)

/-- Exact divisor-sum exchange identity for $\sum_{1 \le n < x} a_{n,x} L(n, z)$. -/
theorem sum_Ico_mul_liouvillePartialSum_eq (a : ℕ → ℝ → ℂ) (x z : ℝ) :
    ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n x * (liouvillePartialSum n z : ℂ) =
      ∑ d ∈ Finset.Ico 1 ⌈z⌉₊, (ArithmeticFunction.liouville d : ℂ) *
        ∑ m ∈ Finset.Ico 1 ⌈x / (d : ℝ)⌉₊, a (d * m) x := by
  have hlhs : ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n x * (liouvillePartialSum n z : ℂ) =
      ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ∑ d ∈ n.divisors with d < ⌈z⌉₊,
        a n x * (ArithmeticFunction.liouville d : ℂ) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [liouvillePartialSum_eq_sum_filter_lt_ceil, Int.cast_sum, Finset.mul_sum]
  have hrhs : ∑ d ∈ Finset.Ico 1 ⌈z⌉₊, (ArithmeticFunction.liouville d : ℂ) *
        ∑ m ∈ Finset.Ico 1 ⌈x / (d : ℝ)⌉₊, a (d * m) x =
      ∑ d ∈ Finset.Ico 1 ⌈z⌉₊, ∑ m ∈ Finset.Ico 1 ⌈x / (d : ℝ)⌉₊,
        (ArithmeticFunction.liouville d : ℂ) * a (d * m) x :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
  rw [hlhs, hrhs, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p ↦ ⟨p.2, p.1 / p.2⟩)
    (fun q ↦ ⟨q.1 * q.2, q.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hn1, hnx⟩, ⟨⟨hdn, _⟩, hdz⟩⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hn1
    have hq_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd_pos
    have hnd_lt : ((n / d : ℕ) : ℝ) < x / (d : ℝ) := by
      have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      rw [lt_div_iff₀ hd_rpos, ← Nat.cast_mul, Nat.div_mul_cancel hdn]
      exact Nat.lt_ceil.mp hnx
    exact ⟨⟨hd_pos, hdz⟩, ⟨hq_pos, Nat.lt_ceil.mpr hnd_lt⟩⟩
  · rintro ⟨d, m⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Nat.mem_divisors] at hq ⊢
    rcases hq with ⟨⟨hd1, hdz⟩, ⟨hm1, hmx⟩⟩
    have hdm1 : 1 ≤ d * m := Nat.mul_pos hd1 hm1
    have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hdm_lt : ((d * m : ℕ) : ℝ) < x := by
      rw [Nat.cast_mul, mul_comm (d : ℝ)]
      exact (lt_div_iff₀ hd_rpos).mp (Nat.lt_ceil.mp hmx)
    exact ⟨⟨hdm1, Nat.lt_ceil.mpr hdm_lt⟩, ⟨⟨dvd_mul_right d m, by omega⟩, hdz⟩⟩
  · rintro ⟨n, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
    exact Sigma.ext (Nat.mul_div_cancel' hp.2.1.1) (heq_of_eq rfl)
  · rintro ⟨d, m⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Ico] at hq
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left m hq.1.1))
  · rintro ⟨n, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
    rw [Nat.mul_div_cancel' hp.2.1.1, mul_comm]

/-- Normalized version of `sum_Ico_mul_liouvillePartialSum_eq` in terms of `avgMultipleSum`. -/
theorem inv_mul_sum_Ico_mul_liouvillePartialSum_eq (a : ℕ → ℝ → ℂ) (x z : ℝ) :
    (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n x * (liouvillePartialSum n z : ℂ) =
      ∑ d ∈ Finset.Ico 1 ⌈z⌉₊,
        ((ArithmeticFunction.liouville d : ℂ) / (d : ℂ)) * avgMultipleSum a x d := by
  rw [sum_Ico_mul_liouvillePartialSum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Finset.mem_Ico.mp hd).1)
  rw [avgMultipleSum_def, div_eq_mul_inv, div_eq_mul_inv]
  calc (x : ℂ)⁻¹ *
        ((ArithmeticFunction.liouville d : ℂ) * ∑ m ∈ Finset.Ico 1 ⌈x / (d : ℝ)⌉₊, a (d * m) x)
      = ((ArithmeticFunction.liouville d : ℂ) * ((d : ℂ)⁻¹ * (d : ℂ))) *
          ((x : ℂ)⁻¹ * ∑ m ∈ Finset.Ico 1 ⌈x / (d : ℝ)⌉₊, a (d * m) x) := by
        rw [inv_mul_cancel₀ hd_ne, mul_one]
        ring
    _ = ((ArithmeticFunction.liouville d : ℂ) * (d : ℂ)⁻¹) *
          ((d : ℂ) * (x : ℂ)⁻¹ * ∑ m ∈ Finset.Ico 1 ⌈x / (d : ℝ)⌉₊, a (d * m) x) := by ring

end Papers.arxiv_2211_13215
