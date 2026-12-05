module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, "A hidden signal in
   Hofstadter's $H$ sequence", arXiv:2206.00750 (v1), https://arxiv.org/abs/2206.00750. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2206_00750.Defs
public import Papers.arxiv_2206_00750.ReplacementWeyl
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import Mathlib.Data.Nat.Fib.Basic

/-!
# Additional Weyl Applications: Sum of Digits, Base Replacement, and Dyadic Product Formula

This module formalizes Propositions 5.1–5.2 and the dyadic product formula of Section 5 of
Rodrigo Angelo's *"A hidden signal in Hofstadter's $H$ sequence"* (`arXiv:2206.00750v1`).
For the factorial-sum circle distributions (Proposition 5.3), see
`Papers.arxiv_2206_00750.FactorialDistribution`.

## Main declarations

- `Papers.arxiv_2206_00750.digitSum`,
  `Papers.arxiv_2206_00750.tendsto_empiricalCircleMeasure_digitSum_haar`: Proposition 5.1,
  proving equidistribution modulo $1$ of $\alpha s(n)$ for irrational $\alpha$ and the base-$a$
  sum-of-digits function $s(n)$ of any sequence $a$ of mild signature.
- `Papers.arxiv_2206_00750.not_tendsto_distInt_mul_pow`: non-convergence of $\|\beta b^i\|$
  to $0$ for any integer base $b \ge 2$ and irrational $\beta \in \mathbb{R}$.
- `Papers.arxiv_2206_00750.base2To3`,
  `Papers.arxiv_2206_00750.tendsto_empiricalCircleMeasure_base2To3_haar`: Proposition 5.2,
  proving equidistribution modulo $1$ of $\alpha w_n$ for irrational $\alpha$ and the
  base-$2$-to-base-$3$ replacement sequence $w_n$ (OEIS A005836).
- `Papers.arxiv_2206_00750.moserDeBruijn`,
  `Papers.arxiv_2206_00750.tendsto_empiricalCircleMeasure_moserDeBruijn_haar`: equidistribution
  modulo $1$ of $\alpha m_n$ for irrational $\alpha$ and the Moser--de Bruijn sequence
  $m_n$ (base-$2$-to-base-$4$, OEIS A000695).
- `Papers.arxiv_2206_00750.genNarayana_two_eq_fib`,
  `Papers.arxiv_2206_00750.fibToBinary`,
  `Papers.arxiv_2206_00750.tendsto_empiricalCircleMeasure_fibToBinary_haar`: identification of
  `genNarayana 2 k` with `Nat.fib (k + 2)` and equidistribution modulo $1$ of $\alpha u_n$ for
  irrational $\alpha$ and the Fibonacci-to-binary replacement sequence $u_n$ (OEIS A003714).
- `Papers.arxiv_2206_00750.factorialSum`,
  `Papers.arxiv_2206_00750.weylSum_two_pow_replacementSeq`: OEIS A059590 and the exact dyadic
  product formula for base-$2$ replacement sequences.

## Source correspondence

Corresponds to `hofstadter_h.ver4.tex`, Section 5 (lines 704–768):
Propositions 5.1, 5.2, and the Section 5 remark sequences (Moser--de Bruijn and Fibbinary).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace Papers.arxiv_2206_00750

/-! ### Sum of Digits, Base-$b$ Non-Convergence, and Base-Replacement Applications -/

private lemma irrational_intCast_mul {α : ℝ} (hα : Irrational α) {d : ℤ} (hd : d ≠ 0) :
    Irrational ((d : ℝ) * α) := by
  rintro ⟨q, hq⟩
  refine hα ⟨q / d, ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, div_eq_iff (Int.cast_ne_zero.mpr hd), mul_comm]
  exact hq

private lemma tendsto_empiricalCircleMeasure_haar_of_not_tendsto_distInt
    {a b : ℕ → ℕ} (ha : IsMildSignature a)
    {α : ℝ} (hnot : ∀ d : ℤ, d ≠ 0 →
      ¬ Tendsto (fun i ↦ Real.distInt (((d : ℝ) * α) * (b i : ℝ))) atTop (𝓝 0)) :
    Tendsto (empiricalCircleMeasure (fun n ↦ α * (replacementSeqNat a b n : ℝ))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) := by
  refine tendsto_haarAddCircle_of_forall_fourier_tendsto_zero _ fun d hd ↦ ?_
  have hnotZ : ¬ Tendsto (fun i ↦ Real.distInt (((d : ℝ) * α) * ((b i : ℤ) : ℝ))) atTop (𝓝 0) :=
    hnot d hd
  have hlim := tendsto_weylSum_replacementSeq_zero_of_not_tendsto ha (fun k ↦ (b k : ℤ))
    ((d : ℝ) * α) hnotZ
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [integral_fourier_empiricalCircleMeasure _ d hn]
  congr 1; ext j
  rw [realCast_replacementSeqNat]; ring

/-- Sum of digits $s(n)$ of $n$ in greedy base $a$, defined as `replacementSeqNat a (fun _ ↦ 1) n`.
-/
noncomputable def digitSum (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  replacementSeqNat a (fun _ ↦ 1) n

/-- Definitional formula for `digitSum`. -/
lemma digitSum_def (a : ℕ → ℕ) (n : ℕ) :
    digitSum a n = replacementSeqNat a (fun _ ↦ 1) n := rfl

/-- If $a : \mathbb{N} \to \mathbb{N}$ has mild signature and $\alpha \in \mathbb{R}$ is irrational,
then $\alpha s(n) \bmod 1$ is uniformly distributed on `UnitAddCircle`. -/
theorem tendsto_empiricalCircleMeasure_digitSum_haar {a : ℕ → ℕ}
    (ha : IsMildSignature a) {α : ℝ} (hα : Irrational α) :
    Tendsto (empiricalCircleMeasure (fun n ↦ α * (digitSum a n : ℝ))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) := by
  refine tendsto_empiricalCircleMeasure_haar_of_not_tendsto_distInt ha fun d hd hlim ↦ ?_
  have hlim' : Tendsto (fun _ : ℕ ↦ Real.distInt ((d : ℝ) * α)) atTop (𝓝 0) := by
    simpa [Nat.cast_one, mul_one] using hlim
  have hzero : Real.distInt ((d : ℝ) * α) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim'
  obtain ⟨k, hk⟩ := (Real.distInt_eq_zero_iff).mp hzero
  exact irrational_intCast_mul hα hd ⟨k, by simpa using hk.symm⟩

/-- For any integer base $b \ge 2$ and any irrational $\beta \in \mathbb{R}$, the distance to the
nearest integer $\|\beta b^i\|$ does not converge to $0$ as $i \to \infty$. -/
lemma not_tendsto_distInt_mul_pow {b : ℕ} (hb : 2 ≤ b) {β : ℝ} (hβ : Irrational β) :
    ¬ Tendsto (fun i ↦ Real.distInt (β * ((b ^ i : ℕ) : ℝ))) atTop (𝓝 0) := by
  intro hlim
  have hbR : (2 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb
  set ε : ℝ := 1 / (2 * ((b : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε_pos
  let z : ℕ → ℤ := fun i ↦ round (β * ((b ^ i : ℕ) : ℝ))
  let δ : ℕ → ℝ := fun i ↦ β * ((b ^ i : ℕ) : ℝ) - (z i : ℝ)
  have hδ_lt : ∀ i, N ≤ i → |δ i| < ε := fun i hi ↦ by
    simpa [Real.dist_eq, abs_of_nonneg (Real.distInt_nonneg _), Real.distInt_def, δ, z] using
      hN i hi
  have hz_step : ∀ i, N ≤ i → z (i + 1) = (b : ℤ) * z i := fun i hi ↦ by
    have hrel : ((z (i + 1) - (b : ℤ) * z i : ℤ) : ℝ) = (b : ℝ) * δ i - δ (i + 1) := by
      dsimp [δ, z]; push_cast; rw [pow_succ']; ring
    have habs : |((z (i + 1) - (b : ℤ) * z i : ℤ) : ℝ)| < 1 := by
      rw [hrel]
      have htri := abs_sub ((b : ℝ) * δ i) (δ (i + 1))
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (b : ℝ))] at htri
      have h1 := mul_lt_mul_of_pos_left (hδ_lt i hi) (by linarith : (0 : ℝ) < (b : ℝ))
      have h2 := hδ_lt (i + 1) (by omega)
      have hsum : (b : ℝ) * ε + ε = 1 / 2 := by
        dsimp [ε]
        have hb1 : (b : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hb1]
      linarith
    have hint : |z (i + 1) - (b : ℤ) * z i| < 1 := by exact_mod_cast habs
    rcases abs_lt.mp hint with ⟨hlo, hhi⟩; omega
  have hz_pow : ∀ k : ℕ, z (N + k) = (b : ℤ) ^ k * z N := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc, hz_step (N + k) (by omega), ih, pow_succ']; ring
  have hdiff_le : ∀ k : ℕ, |β - (z N : ℝ) / ((b ^ N : ℕ) : ℝ)| ≤ ε / ((b ^ k : ℕ) : ℝ) := by
    intro k
    have hbN : (0 : ℝ) < ((b ^ N : ℕ) : ℝ) := by positivity
    have hbk : (0 : ℝ) < ((b ^ k : ℕ) : ℝ) := by positivity
    have heq : β - (z N : ℝ) / ((b ^ N : ℕ) : ℝ) = δ (N + k) / ((b ^ (N + k) : ℕ) : ℝ) := by
      dsimp [δ]; rw [hz_pow k]; push_cast; rw [pow_add]; field_simp [hbN.ne', hbk.ne']
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((b ^ (N + k) : ℕ) : ℝ))]
    have hpow_cast : ((b ^ (N + k) : ℕ) : ℝ) = ((b ^ N : ℕ) : ℝ) * ((b ^ k : ℕ) : ℝ) := by
      push_cast; rw [pow_add]
    rw [hpow_cast, div_le_div_iff₀ (mul_pos hbN hbk) hbk]
    have h1 : |δ (N + k)| ≤ ε := (hδ_lt (N + k) (by omega)).le
    have h2 : (1 : ℝ) ≤ ((b ^ N : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow N b (by omega)
    calc |δ (N + k)| * ((b ^ k : ℕ) : ℝ)
        ≤ ε * ((b ^ k : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h1 hbk.le
      _ ≤ ε * (((b ^ N : ℕ) : ℝ) * ((b ^ k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hbk.le h2) hε_pos.le
  have hzero : |β - (z N : ℝ) / ((b ^ N : ℕ) : ℝ)| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    have htend : Tendsto (fun k : ℕ ↦ ε / ((b ^ k : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hlt : (1 / (b : ℝ)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).const_mul ε
      simpa [one_div, inv_pow, div_eq_mul_inv] using h1
    exact ge_of_tendsto' htend hdiff_le
  rw [abs_eq_zero, sub_eq_zero] at hzero
  exact hβ ⟨(z N : ℚ) / (b ^ N : ℚ), by push_cast; rw [← Nat.cast_pow]; exact hzero.symm⟩

/-- The sequence obtained by writing $n$ in base $2$ and reading the digits in base $3$
(OEIS A005836): `replacementSeqNat (fun k ↦ 2 ^ k) (fun k ↦ 3 ^ k) n`. -/
noncomputable def base2To3 (n : ℕ) : ℕ :=
  replacementSeqNat (fun k ↦ 2 ^ k) (fun k ↦ 3 ^ k) n

/-- Definitional formula for `base2To3`. -/
lemma base2To3_def (n : ℕ) :
    base2To3 n = replacementSeqNat (fun k ↦ 2 ^ k) (fun k ↦ 3 ^ k) n := rfl

/-- If $\alpha \in \mathbb{R}$ is irrational and $w_n$ is obtained by writing $n$ in base $2$
and reading it in base $3$ (OEIS A005836), then $\alpha w_n \bmod 1$ is uniformly distributed on
`UnitAddCircle`. -/
theorem tendsto_empiricalCircleMeasure_base2To3_haar {α : ℝ} (hα : Irrational α) :
    Tendsto (empiricalCircleMeasure (fun n ↦ α * (base2To3 n : ℝ))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) :=
  tendsto_empiricalCircleMeasure_haar_of_not_tendsto_distInt
    (isMildSignature_pow (by omega : 2 ≤ 2))
    fun _ hd ↦ not_tendsto_distInt_mul_pow (by omega : 2 ≤ 3) (irrational_intCast_mul hα hd)

/-- The Moser--de Bruijn sequence obtained by writing $n$ in base $2$ and reading the digits in
base $4$ (OEIS A000695): `replacementSeqNat (fun k ↦ 2 ^ k) (fun k ↦ 4 ^ k) n`. -/
noncomputable def moserDeBruijn (n : ℕ) : ℕ :=
  replacementSeqNat (fun k ↦ 2 ^ k) (fun k ↦ 4 ^ k) n

/-- Definitional formula for `moserDeBruijn`. -/
lemma moserDeBruijn_def (n : ℕ) :
    moserDeBruijn n = replacementSeqNat (fun k ↦ 2 ^ k) (fun k ↦ 4 ^ k) n := rfl

/-- If $\alpha \in \mathbb{R}$ is irrational and $m_n$ is the Moser--de Bruijn sequence
(OEIS A000695), then $\alpha m_n \bmod 1$ is uniformly distributed on `UnitAddCircle`. -/
theorem tendsto_empiricalCircleMeasure_moserDeBruijn_haar {α : ℝ} (hα : Irrational α) :
    Tendsto (empiricalCircleMeasure (fun n ↦ α * (moserDeBruijn n : ℝ))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) :=
  tendsto_empiricalCircleMeasure_haar_of_not_tendsto_distInt
    (isMildSignature_pow (by omega : 2 ≤ 2))
    fun _ hd ↦ not_tendsto_distInt_mul_pow (by omega : 2 ≤ 4) (irrational_intCast_mul hα hd)

/-- The $d = 2$ generalized Narayana sequence coincides with the shifted Fibonacci numbers:
`genNarayana 2 k = Nat.fib (k + 2)`. -/
theorem genNarayana_two_eq_fib : ∀ k, genNarayana 2 k = Nat.fib (k + 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [genNarayana_zero, Nat.fib_two]
    · simp [genNarayana_of_lt (by omega : 1 < 2), Nat.fib_add_two]
    · rw [genNarayana_add_self (d := 2) (by omega) k, show k + 2 - 1 = k + 1 by omega,
        ih (k + 1) (by omega), ih k (by omega)]
      conv_rhs => rw [show k + 2 + 2 = (k + 2) + 2 by omega, Nat.fib_add_two]
      rw [add_comm]

/-- The Fibbinary sequence obtained by writing $n$ in Fibonacci (Zeckendorf) base
`genNarayana 2 k = Nat.fib (k + 2)` and reading the digits in base $2$ (OEIS A003714):
`replacementSeqNat (fun k ↦ genNarayana 2 k) (fun k ↦ 2 ^ k) n`. -/
noncomputable def fibToBinary (n : ℕ) : ℕ :=
  replacementSeqNat (fun k ↦ genNarayana 2 k) (fun k ↦ 2 ^ k) n

/-- Definitional formula for `fibToBinary`. -/
lemma fibToBinary_def (n : ℕ) :
    fibToBinary n = replacementSeqNat (fun k ↦ genNarayana 2 k) (fun k ↦ 2 ^ k) n := rfl

/-- If $\alpha \in \mathbb{R}$ is irrational and $u_n$ is the Fibonacci-to-binary replacement
sequence (OEIS A003714), then $\alpha u_n \bmod 1$ is uniformly distributed on
`UnitAddCircle`. -/
theorem tendsto_empiricalCircleMeasure_fibToBinary_haar {α : ℝ} (hα : Irrational α) :
    Tendsto (empiricalCircleMeasure (fun n ↦ α * (fibToBinary n : ℝ))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) :=
  tendsto_empiricalCircleMeasure_haar_of_not_tendsto_distInt
    (isMildSignature_genNarayana (by omega : 1 ≤ 2))
    fun _ hd ↦ not_tendsto_distInt_mul_pow (by omega : 2 ≤ 2) (irrational_intCast_mul hα hd)

/-! ### Dyadic Product Formula and Factorial-Sum Distributions -/

/-- Sums of distinct positive factorials $1!, 2!, 3!, \dots$ arranged in increasing order
(OEIS A059590), defined as `replacementSeqNat (fun k ↦ 2 ^ k) (fun k ↦ (k + 1).factorial) n`. -/
noncomputable def factorialSum (n : ℕ) : ℕ :=
  replacementSeqNat (fun k ↦ 2 ^ k) (fun k ↦ Nat.factorial (k + 1)) n

/-- Definitional formula for `factorialSum`. -/
lemma factorialSum_def (n : ℕ) :
    factorialSum n = replacementSeqNat (fun k ↦ 2 ^ k) (fun k ↦ Nat.factorial (k + 1)) n := rfl

/-- Exact dyadic product formula for base-$2$ replacement sequences:
$$W_{2^k}(\beta A) = \prod_{i=0}^{k-1} \frac{1 + e(\beta b_i)}{2}.$$ -/
theorem weylSum_two_pow_replacementSeq (b : ℕ → ℤ) (β : ℝ) (k : ℕ) :
    weylSum (fun j ↦ β * (replacementSeq (fun i ↦ 2 ^ i) b j : ℝ)) (2 ^ k) =
      ∏ i ∈ Finset.range k, ((1 + fourier 1 ((β * (b i : ℝ) : ℝ) : UnitAddCircle)) / 2) := by
  have ha : StrictMono (fun i ↦ 2 ^ i) :=
    strictMono_nat_of_lt_succ fun i ↦ Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self i)
  induction k with
  | zero =>
    rw [pow_zero, weylSum_of_ne_zero _ one_ne_zero, Finset.range_one, Finset.sum_singleton,
      replacementSeq_zero, Int.cast_zero, mul_zero, QuotientAddGroup.mk_zero]
    simp [fourier_apply]
  | succ k ih =>
    have h2k1 : 2 ≤ 2 ^ (k + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
    have hrec := weylSum_replacementSeq_recurrence ha (pow_zero 2) b β h2k1
    rw [strictBaseIdx_apply_succ ha (pow_zero 2) k, show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by
      rw [pow_succ']; omega] at hrec
    have hhalf : ((2 ^ k : ℕ) : ℂ) / ((2 ^ (k + 1) : ℕ) : ℂ) = 1 / 2 := by
      have hne : ((2 ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (by omega))
      push_cast; rw [pow_succ']; field_simp [hne]
    rw [hrec, hhalf, ih, Finset.prod_range_succ]; ring


end Papers.arxiv_2206_00750
