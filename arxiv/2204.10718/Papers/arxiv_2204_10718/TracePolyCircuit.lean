module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, "Determinants from
   homomorphisms", arXiv:2204.10718 (v1), https://arxiv.org/abs/2204.10718. Original paper
   copyright (c) 2022 Radu Curticapean, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2204_10718.MatrixMulCircuit
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace Generating Polynomials and Determinant Arithmetic Circuits

This module formalizes the generating-polynomial expansion of the partition-trace determinant
sum together with the sequential and parallel bounded fan-in arithmetic circuits computing it
from matrix entries, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_10718.tracePartitionSum`,
  `Papers.arxiv_2204_10718.tracePartitionSum_def`,
  `Papers.arxiv_2204_10718.tracePartitionSum_congr`,
  `Papers.arxiv_2204_10718.traceFactorPoly`,
  `Papers.arxiv_2204_10718.traceFactorPoly_def`,
  `Papers.arxiv_2204_10718.coeff_traceFactorPoly`,
  `Papers.arxiv_2204_10718.tracePartitionSum_eq_sign_mul_coeff_prod`: generating polynomial
  expansion expressing the partition-trace sum as $(-1)^n [X^n] \prod_{\ell=1}^n p_\ell(X)$.
- `Papers.arxiv_2204_10718.truncPolyMulCircuit`,
  `Papers.arxiv_2204_10718.eval_truncPolyMulCircuit`,
  `Papers.arxiv_2204_10718.eval_truncPolyMulCircuit_coeff`,
  `Papers.arxiv_2204_10718.size_truncPolyMulCircuit_le`,
  `Papers.arxiv_2204_10718.depth_truncPolyMulCircuit_le`: truncated degree-$\le n$ polynomial
  multiplication circuits of size $\le 2(n+1)^2$ and depth $\le \lceil \log_2(n+1) \rceil + 1$.
- `Papers.arxiv_2204_10718.detFromTracesCircuit`,
  `Papers.arxiv_2204_10718.eval_detFromTracesCircuit`,
  `Papers.arxiv_2204_10718.eval_detFromTracesCircuit_trace`,
  `Papers.arxiv_2204_10718.size_detFromTracesCircuit_isBigO`: $O(n^3)$-size arithmetic circuit
  evaluating the partition-trace sum from $\mathrm{tr}(A^1), \ldots, \mathrm{tr}(A^n)$.
- `Papers.arxiv_2204_10718.detFromMatMulCircuit`,
  `Papers.arxiv_2204_10718.eval_detFromMatMulCircuit`,
  `Papers.arxiv_2204_10718.size_detFromMatMulCircuit_isBigO`: $O(n^{\tau + 1})$-size sequential
  matrix-power and trace-polynomial circuit parameterized by a matrix multiplication circuit $M$.
- `Papers.arxiv_2204_10718.matPowCircuit`,
  `Papers.arxiv_2204_10718.eval_matPowCircuit`,
  `Papers.arxiv_2204_10718.depth_matPowCircuit_le`,
  `Papers.arxiv_2204_10718.size_matPowCircuit_le`,
  `Papers.arxiv_2204_10718.parallelDetCircuit`,
  `Papers.arxiv_2204_10718.eval_parallelDetCircuit`,
  `Papers.arxiv_2204_10718.depth_parallelDetCircuit_isBigO`,
  `Papers.arxiv_2204_10718.size_parallelDetCircuit_isBigO`: repeated-squaring matrix power
  circuits and the $O(\log^2 n)$-depth, $O(n^4 \log n)$-size parallel determinant circuit.

## Source correspondence

Corresponds to `simple-det.tex` (`arXiv:2204.10718v1`):

- Section 1 (Our results, lines 123–143): partition-trace determinant sum
  (`\label{eq: det-partsum}`).
- Section 3 (`\label{sec:Algorithmic-applications}`, lines 386–446): generating polynomial
  reduction (`\label{lem: dp}`), $O(n^{\omega + 1})$ sequential circuit, and
  $O(\log^2 n)$-depth, $\tilde{O}(n^4)$-size parallel circuit.
-/

public section

namespace Papers.arxiv_2204_10718

/-! ### Generating Polynomial Expansion for the Partition-Trace Formula -/

/-- Weighted partition-trace sum of order $n \in \mathbb{N}$ over a field $K$ evaluated at
trace sequence $t : \mathbb{N} \to K$:
$(-1)^n \sum_{\lambda \vdash n} (-1)^{|\lambda|} \prod_{\ell=1}^n
  t(\ell)^{s_\ell(\lambda)} / (s_\ell(\lambda)! \cdot \ell^{s_\ell(\lambda)})$. -/
@[expose] noncomputable def tracePartitionSum {K : Type*} [Field K] (n : ℕ) (t : ℕ → K) : K :=
  (-1 : K) ^ n * ∑ p : Nat.Partition n, (-1 : K) ^ p.parts.card *
    ∏ ℓ ∈ Finset.Icc 1 n, (t ℓ) ^ (p.parts.count ℓ) /
      (((p.parts.count ℓ).factorial * ℓ ^ (p.parts.count ℓ) : ℕ) : K)

/-- Definitional unfolding of `tracePartitionSum`. -/
lemma tracePartitionSum_def {K : Type*} [Field K] (n : ℕ) (t : ℕ → K) :
    tracePartitionSum n t = (-1 : K) ^ n * ∑ p : Nat.Partition n, (-1 : K) ^ p.parts.card *
      ∏ ℓ ∈ Finset.Icc 1 n, (t ℓ) ^ (p.parts.count ℓ) /
        (((p.parts.count ℓ).factorial * ℓ ^ (p.parts.count ℓ) : ℕ) : K) := rfl

/-- Congruence for `tracePartitionSum` depending only on `t ℓ` for `1 ≤ ℓ ≤ n`. -/
lemma tracePartitionSum_congr {K : Type*} [Field K] {n : ℕ} {t₁ t₂ : ℕ → K}
    (ht : ∀ ℓ ∈ Finset.Icc 1 n, t₁ ℓ = t₂ ℓ) :
    tracePartitionSum n t₁ = tracePartitionSum n t₂ := by
  simp only [tracePartitionSum_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  exact Finset.prod_congr rfl fun ℓ hℓ ↦ by rw [ht ℓ hℓ]

/-- Univariate factor polynomial of degree at most $n$ attached to cycle length
$\ell \in \mathbb{N}$:
$p_\ell(X) = \sum_{i = 0}^{\lfloor n/\ell \rfloor}
  (-1)^i \frac{t(\ell)^i}{i! \ell^i} X^{\ell i}$. -/
@[expose] noncomputable def traceFactorPoly {K : Type*} [Field K] (n : ℕ) (t : ℕ → K)
    (ℓ : ℕ) : Polynomial K :=
  ∑ i ∈ Finset.Iic (n / ℓ), Polynomial.monomial (ℓ * i)
    ((-1 : K) ^ i * (t ℓ) ^ i / (((i.factorial * ℓ ^ i) : ℕ) : K))

/-- Definitional unfolding of `traceFactorPoly`. -/
lemma traceFactorPoly_def {K : Type*} [Field K] (n : ℕ) (t : ℕ → K) (ℓ : ℕ) :
    traceFactorPoly n t ℓ =
      ∑ i ∈ Finset.Iic (n / ℓ), Polynomial.monomial (ℓ * i)
        ((-1 : K) ^ i * (t ℓ) ^ i / (((i.factorial * ℓ ^ i) : ℕ) : K)) := rfl

/-- Coefficient formula for `traceFactorPoly n t ℓ` when $1 \le \ell$. -/
lemma coeff_traceFactorPoly {K : Type*} [Field K] (n : ℕ) (t : ℕ → K) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (k : ℕ) :
    (traceFactorPoly n t ℓ).coeff k =
      if ℓ ∣ k ∧ k ≤ n then
        (-1 : K) ^ (k / ℓ) * (t ℓ) ^ (k / ℓ) / ((((k / ℓ).factorial * ℓ ^ (k / ℓ)) : ℕ) : K)
      else 0 := by
  rw [traceFactorPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hk : ℓ ∣ k ∧ k ≤ n
  · simp only [hk]
    have hmem : k / ℓ ∈ Finset.Iic (n / ℓ) := Finset.mem_Iic.mpr (Nat.div_le_div_right hk.2)
    refine (Finset.sum_eq_single (k / ℓ) (fun i _ hi ↦ ?_) (fun hnot ↦ absurd hmem hnot)).trans ?_
    · have hne : ℓ * i ≠ k := fun heq ↦ hi <| Nat.eq_of_mul_eq_mul_left hℓ
        (heq.trans (Nat.mul_div_cancel' hk.1).symm)
      simp [hne]
    · simp [Nat.mul_div_cancel' hk.1]
  · simp only [hk]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hle : i ≤ n / ℓ := Finset.mem_Iic.mp hi
    have hne : ℓ * i ≠ k := fun heq ↦ hk ⟨⟨i, heq.symm⟩,
      heq.symm.le.trans ((Nat.mul_le_mul_left ℓ hle).trans (Nat.mul_div_le n ℓ))⟩
    simp [hne]

/-- Coefficient of `X ^ (ℓ * i)` in `traceFactorPoly n t ℓ` for $1 \le \ell$ and
$i \le \lfloor n/\ell \rfloor$. -/
lemma coeff_traceFactorPoly_mul {K : Type*} [Field K] (n : ℕ) (t : ℕ → K) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {i : ℕ} (hi : i ≤ n / ℓ) :
    (traceFactorPoly n t ℓ).coeff (ℓ * i) =
      (-1 : K) ^ i * (t ℓ) ^ i / (((i.factorial * ℓ ^ i) : ℕ) : K) := by
  have hdvd : ℓ ∣ ℓ * i := dvd_mul_right ℓ i
  have hle : ℓ * i ≤ n := (Nat.mul_le_mul_left ℓ hi).trans (Nat.mul_div_le n ℓ)
  rw [coeff_traceFactorPoly n t hℓ (ℓ * i)]
  simp [hdvd, hle, Nat.mul_div_right i hℓ]

private lemma prod_monomial_finset {R ι : Type*} [CommSemiring R] (s : Finset ι) (d : ι → ℕ)
    (a : ι → R) :
    ∏ i ∈ s, Polynomial.monomial (d i) (a i) =
      Polynomial.monomial (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, Polynomial.monomial_mul_monomial, Finset.sum_insert hi,
      Finset.prod_insert hi]

private lemma mem_finset_sum_multiset {ι α : Type*} (s : Finset ι) (f : ι → Multiset α) (x : α) :
    x ∈ ∑ i ∈ s, f i ↔ ∃ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Multiset.mem_add, ih, Finset.mem_insert, exists_eq_or_imp]

private lemma sum_finset_sum_multiset {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ s, f i).sum = ∑ i ∈ s, (f i).sum := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma count_finset_sum_multiset {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (f : ι → Multiset α) (x : α) :
    (∑ i ∈ s, f i).count x = ∑ i ∈ s, (f i).count x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma partition_sum_count_mul {n : ℕ} (p : Nat.Partition n) :
    ∑ ℓ ∈ Finset.Icc 1 n, ℓ * p.parts.count ℓ = n := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := fun ℓ hℓ ↦
    Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hℓ),
      p.le_of_mem_parts (Multiset.mem_toFinset.mp hℓ)⟩
  calc
    ∑ ℓ ∈ Finset.Icc 1 n, ℓ * p.parts.count ℓ
      = ∑ ℓ ∈ Finset.Icc 1 n, p.parts.count ℓ * ℓ :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = ∑ ℓ ∈ p.parts.toFinset, p.parts.count ℓ * ℓ := by
        symm
        refine Finset.sum_subset hsub fun ℓ _ hnot ↦ ?_
        simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hnot)]
    _ = p.parts.sum := (Finset.sum_multiset_count p.parts).symm
    _ = n := p.parts_sum

private lemma partition_card_eq_sum_count {n : ℕ} (p : Nat.Partition n) :
    p.parts.card = ∑ ℓ ∈ Finset.Icc 1 n, p.parts.count ℓ := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := fun ℓ hℓ ↦
    Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hℓ),
      p.le_of_mem_parts (Multiset.mem_toFinset.mp hℓ)⟩
  calc
    p.parts.card = ∑ ℓ ∈ p.parts.toFinset, p.parts.count ℓ :=
        (Multiset.toFinset_sum_count_eq p.parts).symm
    _ = ∑ ℓ ∈ Finset.Icc 1 n, p.parts.count ℓ :=
        Finset.sum_subset hsub fun _ _ hnot ↦
          Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hnot)

/-- The generating polynomial expansion for the partition-trace sum: `tracePartitionSum n t`
equals $(-1)^n$ times the coefficient of $X^n$ in $\prod_{\ell = 1}^n p_\ell(X)$. -/
theorem tracePartitionSum_eq_sign_mul_coeff_prod {K : Type*} [Field K] (n : ℕ) (t : ℕ → K) :
    tracePartitionSum n t =
      (-1 : K) ^ n * (∏ ℓ ∈ Finset.Icc 1 n, traceFactorPoly n t ℓ).coeff n := by
  classical
  let c : ℕ → ℕ → K := fun ℓ i ↦
    (-1 : K) ^ i * (t ℓ) ^ i / (((i.factorial * ℓ ^ i) : ℕ) : K)
  let S := Finset.Icc 1 n
  let M := Fintype.piFinset (fun ℓ : S ↦ Finset.Iic (n / ℓ.1))
  have hprod :
      (∏ ℓ ∈ Finset.Icc 1 n, traceFactorPoly n t ℓ).coeff n =
        ∑ m ∈ M.filter (fun m ↦ ∑ ℓ : S, ℓ.1 * m ℓ = n), ∏ ℓ : S, c ℓ.1 (m ℓ) := by
    have hcoe :
        ∏ ℓ ∈ Finset.Icc 1 n, traceFactorPoly n t ℓ =
          ∏ ℓ : S, ∑ i ∈ Finset.Iic (n / ℓ.1), Polynomial.monomial (ℓ.1 * i) (c ℓ.1 i) :=
      (Finset.prod_coe_sort (Finset.Icc 1 n) (fun ℓ ↦ traceFactorPoly n t ℓ)).symm
    rw [hcoe, Finset.prod_univ_sum]
    have hmono :
        (∑ m ∈ M, ∏ ℓ : S, Polynomial.monomial (ℓ.1 * m ℓ) (c ℓ.1 (m ℓ))) =
          ∑ m ∈ M, Polynomial.monomial (∑ ℓ : S, ℓ.1 * m ℓ) (∏ ℓ : S, c ℓ.1 (m ℓ)) :=
      Finset.sum_congr rfl fun m _ ↦
        prod_monomial_finset Finset.univ (fun ℓ : S ↦ ℓ.1 * m ℓ) (fun ℓ : S ↦ c ℓ.1 (m ℓ))
    rw [hmono, Polynomial.finsetSum_coeff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.coeff_monomial]
    by_cases h : ∑ ℓ : S, ℓ.1 * m ℓ = n
    · rw [h, Finsupp.single_eq_same, ite_eq_left rfl]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), ite_eq_right h]
  rw [hprod, tracePartitionSum_def]
  congr 1
  refine Finset.sum_bij
      (fun (p : Nat.Partition n) _ (ℓ : S) ↦ p.parts.count ℓ.1)
      (fun p _ ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun m hm ↦ ?_) (fun p _ ↦ ?_)
  · rw [Finset.mem_filter, Fintype.mem_piFinset]
    have hsum_coe : ∑ ℓ : S, ℓ.1 * p.parts.count ℓ.1 = n := by
      rw [Finset.sum_coe_sort (Finset.Icc 1 n) (fun ℓ ↦ ℓ * p.parts.count ℓ)]
      exact partition_sum_count_mul p
    refine ⟨fun ℓ ↦ Finset.mem_Iic.mpr ?_, hsum_coe⟩
    have hpos : 0 < ℓ.1 := (Finset.mem_Icc.mp ℓ.2).1
    have hle : ℓ.1 * p.parts.count ℓ.1 ≤ ∑ x : S, x.1 * p.parts.count x.1 :=
      Finset.single_le_sum (f := fun x : S ↦ x.1 * p.parts.count x.1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ)
    exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [mul_comm]; exact hle.trans_eq hsum_coe)
  · ext x
    by_cases hx : x ∈ Finset.Icc 1 n
    · exact congrFun h ⟨x, hx⟩
    · have hnot₁ : x ∉ p₁.parts := fun hm ↦
        hx (Finset.mem_Icc.mpr ⟨p₁.parts_pos hm, p₁.le_of_mem_parts hm⟩)
      have hnot₂ : x ∉ p₂.parts := fun hm ↦
        hx (Finset.mem_Icc.mpr ⟨p₂.parts_pos hm, p₂.le_of_mem_parts hm⟩)
      rw [Multiset.count_eq_zero.mpr hnot₁, Multiset.count_eq_zero.mpr hnot₂]
  · rw [Finset.mem_filter, Fintype.mem_piFinset] at hm
    refine ⟨⟨∑ ℓ : S, Multiset.replicate (m ℓ) ℓ.1, ?_, ?_⟩, Finset.mem_univ _, ?_⟩
    · intro x hx
      rw [mem_finset_sum_multiset] at hx
      rcases hx with ⟨ℓ, _, hxℓ⟩
      rw [(Multiset.mem_replicate.mp hxℓ).2]
      exact (Finset.mem_Icc.mp ℓ.2).1
    · rw [sum_finset_sum_multiset]
      simp only [Multiset.sum_replicate, smul_eq_mul]
      calc
        ∑ ℓ : S, m ℓ * ℓ.1 = ∑ ℓ : S, ℓ.1 * m ℓ := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = n := hm.2
    · ext ℓ
      change (∑ ℓ' : S, Multiset.replicate (m ℓ') ℓ'.1).count ℓ.1 = m ℓ
      rw [count_finset_sum_multiset]
      simp only [Multiset.count_replicate]
      refine (Finset.sum_eq_single ℓ (fun ℓ' _ hne ↦ ?_) (fun hnot ↦ ?_)).trans ?_
      · simp [hne]
      · exact (hnot (Finset.mem_univ ℓ)).elim
      · simp
  · have hsign : (-1 : K) ^ p.parts.card = ∏ ℓ ∈ Finset.Icc 1 n, (-1 : K) ^ (p.parts.count ℓ) := by
      rw [partition_card_eq_sum_count p, Finset.prod_pow_eq_pow_sum]
    rw [hsign, ← Finset.prod_mul_distrib]
    symm
    calc
      (∏ ℓ : S, c ℓ.1 (p.parts.count ℓ.1))
        = ∏ ℓ ∈ Finset.Icc 1 n, c ℓ (p.parts.count ℓ) :=
          Finset.prod_coe_sort (Finset.Icc 1 n) (fun ℓ ↦ c ℓ (p.parts.count ℓ))
      _ = ∏ ℓ ∈ Finset.Icc 1 n, (-1 : K) ^ (p.parts.count ℓ) *
            ((t ℓ) ^ (p.parts.count ℓ) /
              (((p.parts.count ℓ).factorial * ℓ ^ (p.parts.count ℓ) : ℕ) : K)) :=
          Finset.prod_congr rfl fun ℓ _ ↦ (mul_div_assoc' _ _ _).symm

/-! ### Truncated Polynomial Multiplication Circuit and Sequential Trace-to-Det Circuit -/

private def truncPolyCoeffCircuit (R : Type*) [CommRing R] (n : ℕ) (d : Fin (n + 1)) :
    ArithCircuit R (Fin (n + 1) ⊕ Fin (n + 1)) Unit :=
  (balancedSumCircuit R (d.val + 1)).comp
    ((ArithCircuit.pi fun j : Fin (d.val + 1) ↦
        ArithCircuit.mul2
          (ArithCircuit.inputScalar (Sum.inl (⟨j.val, by omega⟩ : Fin (n + 1))))
          (ArithCircuit.inputScalar (Sum.inr (⟨d.val - j.val, by omega⟩ : Fin (n + 1))))).mapOutput
      (fun j ↦ ⟨j, ()⟩))

/-- Bounded fan-in arithmetic circuit computing the truncated product of two degree-$\le n$
polynomials represented by their coefficient vectors on `Fin (n + 1)`. -/
def truncPolyMulCircuit (R : Type*) [CommRing R] (n : ℕ) :
    ArithCircuit R (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1)) :=
  (ArithCircuit.pi fun d : Fin (n + 1) ↦ truncPolyCoeffCircuit R n d).mapOutput (fun d ↦ ⟨d, ()⟩)

/-- Explicit convolution formula computed by `truncPolyMulCircuit R n`. -/
theorem eval_truncPolyMulCircuit {R : Type*} [CommRing R] {n : ℕ}
    (f g : Fin (n + 1) → R) (d : Fin (n + 1)) :
    (truncPolyMulCircuit R n).eval (Sum.elim f g) d =
      ∑ j : Fin (d.val + 1), f ⟨j.val, by omega⟩ * g ⟨d.val - j.val, by omega⟩ := by
  simp [truncPolyMulCircuit, truncPolyCoeffCircuit]

/-- Exact polynomial multiplication semantics for `truncPolyMulCircuit R n` on the first
$n + 1$ coefficients. -/
theorem eval_truncPolyMulCircuit_coeff {R : Type*} [CommRing R] {n : ℕ}
    {f g : Fin (n + 1) → R} {P Q : Polynomial R}
    (hf : ∀ d : Fin (n + 1), f d = P.coeff d.val)
    (hg : ∀ d : Fin (n + 1), g d = Q.coeff d.val) (d : Fin (n + 1)) :
    (truncPolyMulCircuit R n).eval (Sum.elim f g) d = (P * Q).coeff d.val := by
  rw [eval_truncPolyMulCircuit]
  have hsum :
      ∑ j : Fin (d.val + 1), f ⟨j.val, by omega⟩ * g ⟨d.val - j.val, by omega⟩ =
        ∑ j ∈ Finset.range (d.val + 1), P.coeff j * Q.coeff (d.val - j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hf ⟨j.val, by omega⟩, hg ⟨d.val - j.val, by omega⟩]
  rw [hsum, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ P.coeff a * Q.coeff b),
    Polynomial.coeff_mul]

/-- `truncPolyMulCircuit R n` has gate size at most $2(n + 1)^2$. -/
theorem size_truncPolyMulCircuit_le (R : Type*) [CommRing R] (n : ℕ) :
    (truncPolyMulCircuit R n).size ≤ 2 * (n + 1) ^ 2 := by
  have hterm : ∀ d : Fin (n + 1), (truncPolyCoeffCircuit R n d).size ≤ 2 * (n + 1) := by
    intro d
    simp only [truncPolyCoeffCircuit, ArithCircuit.size_comp, ArithCircuit.size_mapOutput,
      ArithCircuit.size_pi, ArithCircuit.size_mul2, ArithCircuit.size_inputScalar, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hs := size_balancedSumCircuit_le R (d.val + 1)
    omega
  simp only [truncPolyMulCircuit, ArithCircuit.size_mapOutput, ArithCircuit.size_pi]
  calc
    (∑ d : Fin (n + 1), (truncPolyCoeffCircuit R n d).size)
      ≤ ∑ _d : Fin (n + 1), 2 * (n + 1) := Finset.sum_le_sum fun d _ ↦ hterm d
    _ = 2 * (n + 1) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- `truncPolyMulCircuit R n` has combinational depth at most $\lceil \log_2(n + 1) \rceil + 1$.
-/
theorem depth_truncPolyMulCircuit_le (R : Type*) [CommRing R] (n : ℕ) :
    (truncPolyMulCircuit R n).depth ≤ Nat.clog 2 (n + 1) + 1 := by
  rw [truncPolyMulCircuit]
  refine le_trans (ArithCircuit.depth_mapOutput_le _ _)
    (le_trans (ArithCircuit.depth_pi_le _) (Finset.sup_le fun d _ ↦ ?_))
  rw [truncPolyCoeffCircuit]
  refine le_trans (ArithCircuit.depth_comp_le _ _) ?_
  have hp : ((ArithCircuit.pi fun j : Fin (d.val + 1) ↦
      ArithCircuit.mul2
        (ArithCircuit.inputScalar (R := R) (Sum.inl (⟨j.val, by omega⟩ : Fin (n + 1))))
        (ArithCircuit.inputScalar
          (Sum.inr (⟨d.val - j.val, by omega⟩ : Fin (n + 1))))).mapOutput
      (fun j ↦ ⟨j, ()⟩)).depth ≤ 1 := by
    refine le_trans (ArithCircuit.depth_mapOutput_le _ _)
      (le_trans (ArithCircuit.depth_pi_le _) (Finset.sup_le fun j _ ↦ ?_))
    simpa using ArithCircuit.depth_mul2_le
      (ArithCircuit.inputScalar (R := R) (Sum.inl (⟨j.val, by omega⟩ : Fin (n + 1))))
      (ArithCircuit.inputScalar (Sum.inr (⟨d.val - j.val, by omega⟩ : Fin (n + 1))))
  have hs := le_trans (depth_balancedSumCircuit_le R (d.val + 1))
    (Nat.clog_mono_right 2 (by omega : d.val + 1 ≤ n + 1))
  omega

private def sqScalar {R α : Type*} (C : ArithCircuit R α Unit) : ArithCircuit R α Unit :=
  ArithCircuit.comp
    { size := 1
      gates := fun _ ↦ .mul (.input ()) (.input ())
      outputs := fun _ ↦ .gate ⟨0, Nat.zero_lt_one⟩ } C

@[simp] private lemma size_sqScalar {R α : Type*} (C : ArithCircuit R α Unit) :
    (sqScalar C).size = C.size + 1 := by simp [sqScalar]

@[simp] private lemma eval_sqScalar {R α : Type*} [CommRing R] (C : ArithCircuit R α Unit)
    (x : α → R) : (sqScalar C).eval x () = C.eval x () * C.eval x () := by
  rw [sqScalar, ArithCircuit.eval_comp, ArithCircuit.eval_apply, ArithCircuit.wireVal_def]
  dsimp only
  rw [ArithWire.evalVal_gate, ArithCircuit.gateVal_eq]
  simp

private lemma clog_two_div_two_add_one_le {k : ℕ} (hk : 2 ≤ k) :
    Nat.clog 2 (k / 2) + 1 ≤ Nat.clog 2 k := by
  have hpos : 0 < Nat.clog 2 k := Nat.clog_pos (by decide) (by omega)
  have hpow : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by decide) k
  have hpow' : k ≤ 2 * 2 ^ (Nat.clog 2 k - 1) := by
    have hsucc : Nat.clog 2 k = (Nat.clog 2 k - 1) + 1 := by omega
    rw [hsucc, Nat.pow_succ'] at hpow
    exact hpow
  have hclog : Nat.clog 2 (k / 2) ≤ Nat.clog 2 k - 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
  omega

private def scalarPowCircuit (R : Type*) [CommRing R] (k : ℕ) : ArithCircuit R Unit Unit :=
  if _h0 : k = 0 then
    ArithCircuit.constScalar 1
  else if _h1 : k = 1 then
    ArithCircuit.inputScalar ()
  else
    let half := scalarPowCircuit R (k / 2)
    if k % 2 = 0 then
      sqScalar half
    else
      ArithCircuit.mul2 (sqScalar half) (ArithCircuit.inputScalar ())
termination_by k
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private lemma eval_scalarPowCircuit {R : Type*} [CommRing R] (k : ℕ) (x : Unit → R) :
    (scalarPowCircuit R k).eval x () = (x ()) ^ k := by
  induction k using Nat.strongRecOn with
  | ind m ih =>
    rw [scalarPowCircuit]
    split_ifs with h0 h1 hmod
    · subst h0; simp
    · subst h1; simp
    · simp only [eval_sqScalar]
      rw [ih (m / 2) (Nat.div_lt_self (by omega) (by decide)), ← pow_add,
        show m / 2 + m / 2 = m by omega]
    · simp only [ArithCircuit.eval_mul2, eval_sqScalar, ArithCircuit.eval_inputScalar]
      rw [ih (m / 2) (Nat.div_lt_self (by omega) (by decide))]
      have hm : m = m / 2 + m / 2 + 1 := by omega
      conv_rhs => rw [hm, pow_add, pow_add, pow_one]

private lemma size_scalarPowCircuit_le (R : Type*) [CommRing R] (k : ℕ) :
    (scalarPowCircuit R k).size ≤ 2 * Nat.clog 2 k := by
  induction k using Nat.strongRecOn with
  | ind m ih =>
    rw [scalarPowCircuit]
    split_ifs with h0 h1 hmod
    · subst h0; simp
    · subst h1; simp
    · have hlog := clog_two_div_two_add_one_le (by omega : 2 ≤ m)
      have hs := ih (m / 2) (Nat.div_lt_self (by omega) (by decide))
      simp only [size_sqScalar]
      omega
    · have hlog := clog_two_div_two_add_one_le (by omega : 2 ≤ m)
      have hs := ih (m / 2) (Nat.div_lt_self (by omega) (by decide))
      simp only [ArithCircuit.size_mul2, size_sqScalar, ArithCircuit.size_inputScalar]
      omega

private def traceFactorPolyTerm (K : Type*) [Field K] (ℓ : ℕ) (d : ℕ) :
    ArithCircuit K Unit Unit :=
  if ℓ ≠ 0 ∧ ℓ ∣ d then
    if d / ℓ = 0 then
      ArithCircuit.constScalar 1
    else
      ArithCircuit.mul2
        (ArithCircuit.constScalar
          ((-1 : K) ^ (d / ℓ) / ((((d / ℓ).factorial * ℓ ^ (d / ℓ)) : ℕ) : K)))
        (scalarPowCircuit K (d / ℓ))
  else
    ArithCircuit.constScalar 0

private def traceFactorPolyCircuit (K : Type*) [Field K] (n ℓ : ℕ) :
    ArithCircuit K Unit (Fin (n + 1)) :=
  (ArithCircuit.pi fun d : Fin (n + 1) ↦ traceFactorPolyTerm K ℓ d.val).mapOutput
    (fun d ↦ ⟨d, ()⟩)

private lemma eval_traceFactorPolyCircuit {K : Type*} [Field K] (n : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (t : ℕ → K) (x : Unit → K) (hx : x () = t ℓ) (d : Fin (n + 1)) :
    (traceFactorPolyCircuit K n ℓ).eval x d = (traceFactorPoly n t ℓ).coeff d.val := by
  have hℓ0 : ℓ ≠ 0 := by omega
  simp only [traceFactorPolyCircuit, ArithCircuit.eval_mapOutput, Function.comp_apply,
    ArithCircuit.eval_pi]
  rw [coeff_traceFactorPoly n t hℓ d.val]
  by_cases hdvd : ℓ ∣ d.val
  · have hle : d.val ≤ n := Nat.lt_succ_iff.mp d.isLt
    simp only [traceFactorPolyTerm, hℓ0, hdvd, hle, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    by_cases hi : d.val / ℓ = 0
    · simp [hi]
    · simp [hi, eval_scalarPowCircuit, hx, mul_comm, mul_div_assoc']
  · simp [traceFactorPolyTerm, hdvd]

private lemma size_traceFactorPolyCircuit_le (K : Type*) [Field K] (n ℓ : ℕ) :
    (traceFactorPolyCircuit K n ℓ).size ≤ (n + 1) * (2 * Nat.clog 2 n + 1) := by
  have hterm : ∀ d : Fin (n + 1), (traceFactorPolyTerm K ℓ d.val).size ≤ 2 * Nat.clog 2 n + 1 := by
    intro d
    dsimp only [traceFactorPolyTerm]
    split_ifs
    · simp
    · simp only [ArithCircuit.size_mul2, ArithCircuit.size_constScalar, zero_add]
      have hdiv : d.val / ℓ ≤ n := (Nat.div_le_self d.val ℓ).trans (Nat.lt_succ_iff.mp d.isLt)
      have hs := le_trans (size_scalarPowCircuit_le K (d.val / ℓ))
        (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 hdiv))
      omega
    · simp
  simp only [traceFactorPolyCircuit, ArithCircuit.size_mapOutput, ArithCircuit.size_pi]
  calc
    (∑ d : Fin (n + 1), (traceFactorPolyTerm K ℓ d.val).size)
      ≤ ∑ _d : Fin (n + 1), (2 * Nat.clog 2 n + 1) := Finset.sum_le_sum fun d _ ↦ hterm d
    _ = (n + 1) * (2 * Nat.clog 2 n + 1) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma depth_traceFactorPolyCircuit_le (K : Type*) [Field K] (n ℓ : ℕ) :
    (traceFactorPolyCircuit K n ℓ).depth ≤ 2 * Nat.clog 2 n + 1 := by
  rw [traceFactorPolyCircuit]
  refine le_trans (ArithCircuit.depth_mapOutput_le _ _)
    (le_trans (ArithCircuit.depth_pi_le _) (Finset.sup_le fun d _ ↦ ?_))
  dsimp only [traceFactorPolyTerm]
  split_ifs
  · simp
  · refine le_trans (ArithCircuit.depth_mul2_le _ _) ?_
    simp only [ArithCircuit.depth_constScalar, zero_le, sup_of_le_right]
    have hdiv : d.val / ℓ ≤ n := (Nat.div_le_self d.val ℓ).trans (Nat.lt_succ_iff.mp d.isLt)
    have hd := le_trans (ArithCircuit.depth_le_size _)
      (le_trans (size_scalarPowCircuit_le K (d.val / ℓ))
        (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 hdiv)))
    omega
  · simp

private def polyConstOneCircuit (R α : Type*) [CommRing R] (n : ℕ) :
    ArithCircuit R α (Fin (n + 1)) :=
  ArithCircuit.ofWires fun d ↦ if d.val = 0 then .const 1 else .const 0

@[simp] private lemma size_polyConstOneCircuit (R α : Type*) [CommRing R] (n : ℕ) :
    (polyConstOneCircuit R α n).size = 0 := by simp [polyConstOneCircuit]

@[simp] private lemma eval_polyConstOneCircuit {R α : Type*} [CommRing R] (n : ℕ) (x : α → R)
    (d : Fin (n + 1)) :
    (polyConstOneCircuit R α n).eval x d = (1 : Polynomial R).coeff d.val := by
  simp only [polyConstOneCircuit, ArithCircuit.eval_ofWires, Polynomial.coeff_one]
  split_ifs <;> simp

private def polyProdPrefixCircuit (K : Type*) [Field K] (n : ℕ) :
    (m : ℕ) → m ≤ n → ArithCircuit K (Fin n) (Fin (n + 1))
  | 0, _ => polyConstOneCircuit K (Fin n) n
  | m + 1, hm =>
    let prev := polyProdPrefixCircuit K n m (Nat.le_of_succ_le hm)
    let curr := (traceFactorPolyCircuit K n (m + 1)).mapInput (fun _ : Unit ↦ (⟨m, hm⟩ : Fin n))
    (truncPolyMulCircuit K n).comp (prev.prod curr)

private lemma eval_polyProdPrefixCircuit {K : Type*} [Field K] (n : ℕ) (u : Fin n → K) :
    ∀ (m : ℕ) (hm : m ≤ n) (d : Fin (n + 1)),
      (polyProdPrefixCircuit K n m hm).eval u d =
        (∏ ℓ ∈ Finset.Icc 1 m,
          traceFactorPoly n
            (fun ℓ ↦ if h : 1 ≤ ℓ ∧ ℓ ≤ n then u ⟨ℓ - 1, by omega⟩ else 0) ℓ).coeff d.val
  | 0, _, d => by simp [polyProdPrefixCircuit]
  | m + 1, hm, d => by
    let t : ℕ → K := fun ℓ ↦ if h : 1 ≤ ℓ ∧ ℓ ≤ n then u ⟨ℓ - 1, by omega⟩ else 0
    have hprev : ∀ d' : Fin (n + 1),
        (polyProdPrefixCircuit K n m (Nat.le_of_succ_le hm)).eval u d' =
          (∏ ℓ ∈ Finset.Icc 1 m, traceFactorPoly n t ℓ).coeff d'.val :=
      eval_polyProdPrefixCircuit n u m (Nat.le_of_succ_le hm)
    have hcurr : ∀ d' : Fin (n + 1),
        ((traceFactorPolyCircuit K n (m + 1)).mapInput
          (fun _ : Unit ↦ (⟨m, hm⟩ : Fin n))).eval u d' =
          (traceFactorPoly n t (m + 1)).coeff d'.val := by
      intro d'
      rw [ArithCircuit.eval_mapInput]
      exact eval_traceFactorPolyCircuit n (by omega : 1 ≤ m + 1) t _ (by simp [t, hm]) d'
    simp only [polyProdPrefixCircuit, ArithCircuit.eval_comp, ArithCircuit.eval_prod]
    rw [eval_truncPolyMulCircuit_coeff hprev hcurr d,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]

private lemma size_polyProdPrefixCircuit_le (K : Type*) [Field K] (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (polyProdPrefixCircuit K n m hm).size ≤
        m * ((n + 1) * (2 * Nat.clog 2 n + 1) + 2 * (n + 1) ^ 2)
  | 0, _ => by simp [polyProdPrefixCircuit]
  | m + 1, hm => by
    have hprev := size_polyProdPrefixCircuit_le K n m (Nat.le_of_succ_le hm)
    have hcurr := size_traceFactorPolyCircuit_le K n (m + 1)
    have hmul := size_truncPolyMulCircuit_le K n
    simp only [polyProdPrefixCircuit, ArithCircuit.size_comp, ArithCircuit.size_prod,
      ArithCircuit.size_mapInput]
    nlinarith

/-- Sequential $O(n^3)$-size arithmetic circuit evaluating the partition-trace sum from the $n$
trace inputs $t_1, \ldots, t_n$. -/
def detFromTracesCircuit (K : Type*) [Field K] (n : ℕ) : ArithCircuit K (Fin n) Unit :=
  ArithCircuit.mul2
    (ArithCircuit.constScalar ((-1 : K) ^ n))
    ((polyProdPrefixCircuit K n n le_rfl).mapOutput (fun _ : Unit ↦ ⟨n, Nat.lt_succ_self n⟩))

/-- Exact evaluation of `detFromTracesCircuit K n` on arbitrary trace inputs `u : Fin n → K`. -/
theorem eval_detFromTracesCircuit {K : Type*} [Field K] (n : ℕ) (u : Fin n → K) :
    (detFromTracesCircuit K n).eval u () =
      tracePartitionSum n (fun ℓ ↦ if h : 1 ≤ ℓ ∧ ℓ ≤ n then u ⟨ℓ - 1, by omega⟩ else 0) := by
  simp only [detFromTracesCircuit, ArithCircuit.eval_mul2, ArithCircuit.eval_constScalar,
    ArithCircuit.eval_mapOutput, Function.comp_apply]
  rw [eval_polyProdPrefixCircuit n u n le_rfl ⟨n, Nat.lt_succ_self n⟩]
  exact (tracePartitionSum_eq_sign_mul_coeff_prod n _).symm

/-- Evaluation of `detFromTracesCircuit K n` on matrix power traces
$j \mapsto \mathrm{tr}(A^{j + 1})$. -/
theorem eval_detFromTracesCircuit_trace {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    (detFromTracesCircuit K n).eval (fun j ↦ Matrix.trace (A ^ (j.val + 1))) () =
      tracePartitionSum n (fun ℓ ↦ Matrix.trace (A ^ ℓ)) := by
  rw [eval_detFromTracesCircuit]
  refine tracePartitionSum_congr fun ℓ hℓ ↦ ?_
  rw [Finset.mem_Icc] at hℓ
  simp only [hℓ, and_self, ↓reduceDIte]
  rw [Nat.sub_add_cancel hℓ.1]

/-- Explicit polynomial gate-size upper bound for `detFromTracesCircuit K n`. -/
lemma size_detFromTracesCircuit_le (K : Type*) [Field K] (n : ℕ) :
    (detFromTracesCircuit K n).size ≤
      n * ((n + 1) * (2 * Nat.clog 2 n + 1) + 2 * (n + 1) ^ 2) + 1 := by
  simp only [detFromTracesCircuit, ArithCircuit.size_mul2, ArithCircuit.size_constScalar,
    ArithCircuit.size_mapOutput, zero_add]
  exact Nat.add_le_add_right (size_polyProdPrefixCircuit_le K n n le_rfl) 1

private lemma clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le

/-- `detFromTracesCircuit K n` has asymptotic gate size $O(n^3)$ as $n \to \infty$. -/
theorem size_detFromTracesCircuit_isBigO (K : Type*) [Field K] :
    (fun n : ℕ ↦ ((detFromTracesCircuit K n).size : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (3 : ℕ)) := by
  refine Asymptotics.IsBigO.of_bound 15 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hlog : Nat.clog 2 n ≤ n := clog_two_le_self n
  have hnat : (detFromTracesCircuit K n).size ≤ 15 * n ^ 3 := by
    have h1 : (detFromTracesCircuit K n).size ≤
        n * ((n + 1) * (2 * n + 1) + 2 * (n + 1) ^ 2) + 1 :=
      (size_detFromTracesCircuit_le K n).trans (by gcongr)
    have h2 : n + 1 ≤ 2 * n := by omega
    have h3 : (n + 1) * (2 * n + 1) + 2 * (n + 1) ^ 2 ≤ 14 * n ^ 2 := by nlinarith
    have h4 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
    nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 3)]
  exact_mod_cast hnat

/-! ### Sequential Matrix-Power and Trace Circuit -/

private def traceCircuit (R : Type*) [CommRing R] (n : ℕ) :
    ArithCircuit R (Fin n × Fin n) Unit :=
  (balancedSumCircuit R n).comp (ArithCircuit.ofWires fun i : Fin n ↦ .input (i, i))

private lemma eval_traceCircuit {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    (traceCircuit R n).eval (fun (p : Fin n × Fin n) ↦ A p.1 p.2) () = Matrix.trace A := by
  simp [traceCircuit, Matrix.trace, Matrix.diag]

private lemma size_traceCircuit_le (R : Type*) [CommRing R] (n : ℕ) :
    (traceCircuit R n).size ≤ n := by
  simpa [traceCircuit] using size_balancedSumCircuit_le R n

private lemma depth_traceCircuit_le (R : Type*) [CommRing R] (n : ℕ) :
    (traceCircuit R n).depth ≤ Nat.clog 2 n := by
  refine le_trans (ArithCircuit.depth_comp_le _ _) ?_
  simpa [traceCircuit] using depth_balancedSumCircuit_le R n

private def seqMulStep {K : Type*} {n : ℕ} (k : ℕ)
    (M : ArithCircuit K (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n)) :
    ArithCircuit K ((Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ Fin k))
      ((Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ Fin k)) :=
  (ArithCircuit.ofWires fun p ↦ .input (Sum.inl p)).prod
    ((M.mapInput (Sum.elim (fun p ↦ Sum.inr (Sum.inl p)) (fun p ↦ Sum.inl p))).prod
      (ArithCircuit.ofWires fun j ↦ .input (Sum.inr (Sum.inr j))))

private def seqTraceStep (K : Type*) [Field K] (n k : ℕ) :
    ArithCircuit K ((Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ Fin k))
      ((Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ Fin (k + 1))) :=
  (ArithCircuit.ofWires fun p ↦ .input (Sum.inl p)).prod
    ((ArithCircuit.ofWires fun p ↦ .input (Sum.inr (Sum.inl p))).prod
      (((ArithCircuit.ofWires fun j : Fin k ↦ .input (Sum.inr (Sum.inr j))).prod
        ((traceCircuit K n).mapInput (fun p ↦ Sum.inr (Sum.inl p)))).mapOutput
        fun i : Fin (k + 1) ↦ if hi : i.val < k then Sum.inl ⟨i.val, hi⟩ else Sum.inr ()))

private def seqTracesLoop {K : Type*} [Field K] {n : ℕ}
    (M : ArithCircuit K (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n)) :
    (m : ℕ) → 1 ≤ m →
      ArithCircuit K (Fin n × Fin n) ((Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ Fin m))
  | 0, hm => False.elim (by omega)
  | 1, _ =>
    (ArithCircuit.ofWires fun p ↦ .input p).prod
      ((ArithCircuit.ofWires fun p ↦ .input p).prod
        ((traceCircuit K n).mapOutput fun (_ : Fin 1) ↦ ()))
  | m + 2, _ =>
    ((seqTraceStep K n (m + 1)).comp (seqMulStep (m + 1) M)).comp
      (seqTracesLoop M (m + 1) (by omega))

private lemma eval_seqTracesLoop {K : Type*} [Field K] {n : ℕ}
    {M : ArithCircuit K (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n)}
    (hM : ComputesMatMul M) (A : Matrix (Fin n) (Fin n) K) :
    ∀ (m : ℕ) (hm : 1 ≤ m),
      (seqTracesLoop M m hm).eval (fun (p : Fin n × Fin n) ↦ A p.1 p.2) =
        Sum.elim (fun (p : Fin n × Fin n) ↦ A p.1 p.2)
          (Sum.elim (fun (p : Fin n × Fin n) ↦ (A ^ m) p.1 p.2)
            (fun j : Fin m ↦ Matrix.trace (A ^ (j.val + 1))))
  | 0, hm => False.elim (by omega)
  | 1, _ => by
    ext s
    rcases s with p | p | j
    · simp [seqTracesLoop]
    · simp [seqTracesLoop]
    · simp [seqTracesLoop, eval_traceCircuit]
  | m + 2, _ => by
    have ih := eval_seqTracesLoop hM A (m + 1) (by omega)
    let st₁ := Sum.elim (fun (p : Fin n × Fin n) ↦ A p.1 p.2)
      (Sum.elim (fun (p : Fin n × Fin n) ↦ (A ^ (m + 1)) p.1 p.2)
        (fun j : Fin (m + 1) ↦ Matrix.trace (A ^ (j.val + 1))))
    let st₂ := Sum.elim (fun (p : Fin n × Fin n) ↦ A p.1 p.2)
      (Sum.elim (fun (p : Fin n × Fin n) ↦ (A ^ (m + 2)) p.1 p.2)
        (fun j : Fin (m + 1) ↦ Matrix.trace (A ^ (j.val + 1))))
    have hmul : (seqMulStep (m + 1) M).eval st₁ = st₂ := by
      ext s
      rcases s with p | p | j
      · simp [seqMulStep, st₁, st₂]
      · simp only [seqMulStep, ArithCircuit.eval_prod, Sum.elim_inr, Sum.elim_inl,
          ArithCircuit.eval_mapInput, st₂]
        have hcomp : st₁ ∘ Sum.elim (fun p ↦ Sum.inr (Sum.inl p)) (fun p ↦ Sum.inl p) =
            Sum.elim (fun (p : Fin n × Fin n) ↦ (A ^ (m + 1)) p.1 p.2)
              (fun (p : Fin n × Fin n) ↦ A p.1 p.2) := by ext t; cases t <;> rfl
        rw [hcomp, congrFun (hM (A ^ (m + 1)) A) p, ← pow_succ]
      · simp [seqMulStep, st₁, st₂]
    have htrace : (seqTraceStep K n (m + 1)).eval st₂ =
        Sum.elim (fun (p : Fin n × Fin n) ↦ A p.1 p.2)
          (Sum.elim (fun (p : Fin n × Fin n) ↦ (A ^ (m + 2)) p.1 p.2)
            (fun j : Fin (m + 2) ↦ Matrix.trace (A ^ (j.val + 1)))) := by
      ext s
      rcases s with p | p | j
      · simp [seqTraceStep, st₂]
      · simp [seqTraceStep, st₂]
      · simp only [seqTraceStep, ArithCircuit.eval_prod, Sum.elim_inr,
          ArithCircuit.eval_mapOutput, Function.comp_apply]
        split_ifs with hj
        · simp [st₂]
        · have hcomp : st₂ ∘ (fun p ↦ Sum.inr (Sum.inl p)) =
              fun (p : Fin n × Fin n) ↦ (A ^ (m + 2)) p.1 p.2 := by ext q; rfl
          simp only [Sum.elim_inr, ArithCircuit.eval_mapInput]
          rw [hcomp, eval_traceCircuit (A ^ (m + 2)), show j.val = m + 1 by omega]
    simp only [seqTracesLoop, ArithCircuit.eval_comp]
    rw [ih, hmul, htrace]

private lemma size_seqTracesLoop_le {K : Type*} [Field K] {n : ℕ}
    (M : ArithCircuit K (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n)) :
    ∀ (m : ℕ) (hm : 1 ≤ m),
      (seqTracesLoop M m hm).size ≤ (m - 1) * M.size + m * n
  | 0, hm => False.elim (by omega)
  | 1, _ => by simpa [seqTracesLoop] using size_traceCircuit_le K n
  | m + 2, _ => by
    have ih := size_seqTracesLoop_le M (m + 1) (by omega)
    have hmul_sz : (seqMulStep (m + 1) M).size = M.size := by simp [seqMulStep]
    have htr_sz : (seqTraceStep K n (m + 1)).size ≤ n := by
      simpa [seqTraceStep] using size_traceCircuit_le K n
    have hm1 : m + 1 - 1 = m := by omega
    have hm2 : m + 2 - 1 = m + 1 := by omega
    rw [hm1] at ih
    simp only [seqTracesLoop, ArithCircuit.size_comp, hmul_sz, hm2]
    nlinarith

/-- Sequential determinant arithmetic circuit parameterized by a matrix multiplication circuit $M$:
computes $A^1, \ldots, A^n$ via $n - 1$ sequential invocations of $M$, extracts their traces via
balanced summation trees, and feeds them to `detFromTracesCircuit K n`. -/
def detFromMatMulCircuit {K : Type*} [Field K] {n : ℕ}
    (M : ArithCircuit K (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n)) :
    ArithCircuit K (Fin n × Fin n) Unit :=
  if hn : n = 0 then
    (detFromTracesCircuit K n).comp (ArithCircuit.ofWires fun j : Fin n ↦ Fin.elim0 (hn ▸ j))
  else
    (detFromTracesCircuit K n).comp
      ((seqTracesLoop M n (Nat.pos_of_ne_zero hn)).mapOutput fun j ↦ Sum.inr (Sum.inr j))

/-- Exact evaluation of `detFromMatMulCircuit M` when `ComputesMatMul M`. -/
theorem eval_detFromMatMulCircuit {K : Type*} [Field K] {n : ℕ}
    {M : ArithCircuit K (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n)}
    (hM : ComputesMatMul M) (A : Matrix (Fin n) (Fin n) K) :
    (detFromMatMulCircuit M).eval (fun (p : Fin n × Fin n) ↦ A p.1 p.2) () =
      tracePartitionSum n (fun ℓ ↦ Matrix.trace (A ^ ℓ)) := by
  by_cases hn : n = 0
  · subst hn
    simp only [detFromMatMulCircuit, ↓reduceDIte, ArithCircuit.eval_comp]
    have hfun : (ArithCircuit.ofWires (R := K) fun j : Fin 0 ↦ Fin.elim0 j).eval
        (fun (p : Fin 0 × Fin 0) ↦ A p.1 p.2) =
        fun j : Fin 0 ↦ Matrix.trace (A ^ (j.val + 1)) := by ext j; exact Fin.elim0 j
    rw [hfun, eval_detFromTracesCircuit_trace]
  · simp only [detFromMatMulCircuit, hn, ↓reduceDIte, ArithCircuit.eval_comp,
      ArithCircuit.eval_mapOutput]
    rw [eval_seqTracesLoop hM A n (Nat.pos_of_ne_zero hn)]
    exact eval_detFromTracesCircuit_trace A

private lemma size_detFromMatMulCircuit_le {K : Type*} [Field K] {n : ℕ}
    (M : ArithCircuit K (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n)) :
    (detFromMatMulCircuit M).size ≤
      (n - 1) * M.size + n ^ 2 + (detFromTracesCircuit K n).size := by
  by_cases hn : n = 0
  · subst hn; simp [detFromMatMulCircuit]
  · simp only [detFromMatMulCircuit, hn, ↓reduceDIte, ArithCircuit.size_comp,
      ArithCircuit.size_mapOutput]
    have hloop := size_seqTracesLoop_le M n (Nat.pos_of_ne_zero hn)
    have hsq : n * n = n ^ 2 := by ring
    omega

private lemma natPow_isBigO_rpow {k : ℕ} {s : ℝ} (hks : (k : ℝ) ≤ s) :
    (fun n : ℕ ↦ (n : ℝ) ^ k) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ s) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [one_mul, Real.norm_of_nonneg (pow_nonneg (by positivity) k),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hn1 hks

/-- Gate size bound $O(n^{\tau + 1})$ for `detFromMatMulCircuit (M n)` whenever `M n` computes
matrix multiplication in size $O(n^\tau)$. -/
theorem size_detFromMatMulCircuit_isBigO {K : Type*} [Field K] {τ : ℝ}
    {M : ∀ n : ℕ, ArithCircuit K (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n)}
    (hM : ∀ n, ComputesMatMul (M n))
    (hO : (fun n : ℕ ↦ ((M n).size : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ τ)) :
    (fun n : ℕ ↦ ((detFromMatMulCircuit (M n)).size : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (τ + 1)) := by
  have hτ : 2 ≤ τ := two_le_of_isMatMulExponent ⟨M, hM, hO⟩
  have h1 : (fun n : ℕ ↦ (((n - 1 : ℕ) * (M n).size : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (τ + 1)) := by
    rw [Asymptotics.isBigO_iff] at hO ⊢
    rcases hO with ⟨c, hc⟩
    refine ⟨max c 0, ?_⟩
    filter_upwards [hc, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Nat.cast_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le (τ + 1))]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le τ)] at hn
    have hn_sub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    calc
      ((n - 1 : ℕ) : ℝ) * ((M n).size : ℝ)
        ≤ (n : ℝ) * (max c 0 * (n : ℝ) ^ τ) :=
          mul_le_mul hn_sub (hn.trans (mul_le_mul_of_nonneg_right (le_max_left c 0)
            (Real.rpow_nonneg hn_pos.le τ))) (Nat.cast_nonneg _) hn_pos.le
      _ = max c 0 * ((n : ℝ) ^ τ * (n : ℝ)) := by ring
      _ = max c 0 * (n : ℝ) ^ (τ + 1) := by rw [Real.rpow_add hn_pos, Real.rpow_one]
  have h2 : (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (τ + 1)) := by
    simpa [Nat.cast_pow] using natPow_isBigO_rpow (k := 2) (by norm_num; linarith)
  have h3 : (fun n : ℕ ↦ ((detFromTracesCircuit K n).size : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (τ + 1)) :=
    (size_detFromTracesCircuit_isBigO K).trans
      (natPow_isBigO_rpow (k := 3) (by norm_num; linarith))
  have hsum := (h1.add h2).add h3
  rw [Asymptotics.isBigO_iff] at hsum ⊢
  rcases hsum with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  filter_upwards [hc] with n hn
  have hle : ((detFromMatMulCircuit (M n)).size : ℝ) ≤
      (((n - 1 : ℕ) * (M n).size : ℕ) : ℝ) + ((n ^ 2 : ℕ) : ℝ) +
        ((detFromTracesCircuit K n).size : ℝ) := by
    exact_mod_cast size_detFromMatMulCircuit_le (M n)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rw [Real.norm_of_nonneg (by positivity)] at hn
  exact hle.trans hn

/-! ### Repeated-Squaring Matrix Powers and Parallel Determinant Circuit -/

private def matSquareCircuit (R : Type*) [CommRing R] (n : ℕ) :
    ArithCircuit R (Fin n × Fin n) (Fin n × Fin n) :=
  (naiveMatMulCircuit R n).mapInput (Sum.elim id id)

private lemma eval_matSquareCircuit {R : Type*} [CommRing R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) :
    (matSquareCircuit R n).eval (fun (p : Fin n × Fin n) ↦ B p.1 p.2) =
      fun p ↦ (B * B) p.1 p.2 := by
  simp only [matSquareCircuit, ArithCircuit.eval_mapInput]
  have hcomp : (fun (p : Fin n × Fin n) ↦ B p.1 p.2) ∘ Sum.elim id id =
      Sum.elim (fun (p : Fin n × Fin n) ↦ B p.1 p.2) (fun (p : Fin n × Fin n) ↦ B p.1 p.2) := by
    ext s; cases s <;> rfl
  rw [hcomp]
  exact computesMatMul_naiveMatMulCircuit R n B B

private lemma size_matSquareCircuit_le (R : Type*) [CommRing R] (n : ℕ) :
    (matSquareCircuit R n).size ≤ 2 * n ^ 3 := by
  simpa [matSquareCircuit] using size_naiveMatMulCircuit_le R n

private lemma depth_matSquareCircuit_le (R : Type*) [CommRing R] (n : ℕ) :
    (matSquareCircuit R n).depth ≤ Nat.clog 2 n + 1 := by
  simpa [matSquareCircuit] using depth_naiveMatMulCircuit_le R n

/-- Repeated-squaring arithmetic circuit computing $A^\ell$ for an $n \times n$ matrix $A$ over
commutative ring $R$ in depth $O(\log n \cdot \log \ell)$ and size $O(n^3 \log \ell)$. -/
def matPowCircuit (R : Type*) [CommRing R] (n ℓ : ℕ) :
    ArithCircuit R (Fin n × Fin n) (Fin n × Fin n) :=
  if _h0 : ℓ = 0 then
    ArithCircuit.ofWires fun p ↦ if p.1 = p.2 then .const 1 else .const 0
  else if _h1 : ℓ = 1 then
    ArithCircuit.ofWires fun p ↦ .input p
  else
    let half := matPowCircuit R n (ℓ / 2)
    if ℓ % 2 = 0 then
      (matSquareCircuit R n).comp half
    else
      let step1 := (ArithCircuit.ofWires fun p ↦ .input (Sum.inl p)).prod
        ((matSquareCircuit R n).mapInput Sum.inr)
      let step2 := (naiveMatMulCircuit R n).mapInput (Sum.elim Sum.inr Sum.inl)
      step2.comp (step1.comp ((ArithCircuit.ofWires fun p ↦ .input p).prod half))
termination_by ℓ
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- `matPowCircuit R n ℓ` computes the matrix power $A^\ell$. -/
theorem eval_matPowCircuit {R : Type*} [CommRing R] {n : ℕ} (ℓ : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    (matPowCircuit R n ℓ).eval (fun (p : Fin n × Fin n) ↦ A p.1 p.2) =
      fun p ↦ (A ^ ℓ) p.1 p.2 := by
  induction ℓ using Nat.strongRecOn with
  | ind m ih =>
    rw [matPowCircuit]
    split_ifs with h0 h1 hmod
    · subst h0
      ext p
      by_cases hp : p.1 = p.2 <;> simp [hp]
    · subst h1; ext p; simp
    · simp only [ArithCircuit.eval_comp]
      rw [ih (m / 2) (Nat.div_lt_self (by omega) (by decide)), eval_matSquareCircuit, ← pow_add,
        show m / 2 + m / 2 = m by omega]
    · simp only [ArithCircuit.eval_comp, ArithCircuit.eval_prod, ArithCircuit.eval_ofWires,
        ArithWire.evalVal_input, Sum.elim_inl, ArithCircuit.eval_mapInput]
      rw [ih (m / 2) (Nat.div_lt_self (by omega) (by decide))]
      have hcomp2 : (Sum.elim (fun (p : Fin n × Fin n) ↦ A p.1 p.2)
          (fun (p : Fin n × Fin n) ↦ (A ^ (m / 2)) p.1 p.2)) ∘ Sum.inr =
          fun (p : Fin n × Fin n) ↦ (A ^ (m / 2)) p.1 p.2 := rfl
      have hcomp3 : (Sum.elim (fun (p : Fin n × Fin n) ↦ A p.1 p.2)
            (fun (p : Fin n × Fin n) ↦ (A ^ (m / 2) * A ^ (m / 2)) p.1 p.2)) ∘
          Sum.elim Sum.inr Sum.inl =
          Sum.elim (fun (p : Fin n × Fin n) ↦ (A ^ (m / 2) * A ^ (m / 2)) p.1 p.2)
            (fun (p : Fin n × Fin n) ↦ A p.1 p.2) := by ext s; cases s <;> rfl
      rw [hcomp2, eval_matSquareCircuit (A ^ (m / 2)), hcomp3,
        computesMatMul_naiveMatMulCircuit R n (A ^ (m / 2) * A ^ (m / 2)) A]
      conv_rhs => rw [show m = m / 2 + m / 2 + 1 by omega, pow_add, pow_add, pow_one]

private lemma size_matPowCircuit_le_clog (R : Type*) [CommRing R] (n ℓ : ℕ) :
    (matPowCircuit R n ℓ).size ≤ 4 * n ^ 3 * Nat.clog 2 ℓ := by
  induction ℓ using Nat.strongRecOn with
  | ind m ih =>
    rw [matPowCircuit]
    split_ifs with h0 h1 hmod
    · subst h0; simp
    · subst h1; simp
    · have ih' := ih (m / 2) (Nat.div_lt_self (by omega) (by decide))
      have hsq := size_matSquareCircuit_le R n
      have hlog := clog_two_div_two_add_one_le (by omega : 2 ≤ m)
      simp only [ArithCircuit.size_comp]
      nlinarith
    · have ih' := ih (m / 2) (Nat.div_lt_self (by omega) (by decide))
      have hsq := size_matSquareCircuit_le R n
      have hmul := size_naiveMatMulCircuit_le R n
      have hlog := clog_two_div_two_add_one_le (by omega : 2 ≤ m)
      simp only [ArithCircuit.size_comp, ArithCircuit.size_prod, ArithCircuit.size_ofWires,
        ArithCircuit.size_mapInput, zero_add]
      nlinarith

/-- Gate size bound for `matPowCircuit R n ℓ`. -/
theorem size_matPowCircuit_le (R : Type*) [CommRing R] (n ℓ : ℕ) :
    (matPowCircuit R n ℓ).size ≤ 4 * (n + 1) ^ 3 * (Nat.clog 2 ℓ + 1) := by
  refine (size_matPowCircuit_le_clog R n ℓ).trans ?_
  gcongr
  · exact Nat.le_succ n
  · exact Nat.le_succ _

private lemma depth_matPowCircuit_le_clog (R : Type*) [CommRing R] (n ℓ : ℕ) :
    (matPowCircuit R n ℓ).depth ≤ 2 * (Nat.clog 2 n + 1) * Nat.clog 2 ℓ := by
  induction ℓ using Nat.strongRecOn with
  | ind m ih =>
    rw [matPowCircuit]
    split_ifs with h0 h1 hmod
    · subst h0; simp
    · subst h1; simp
    · have ih' := ih (m / 2) (Nat.div_lt_self (by omega) (by decide))
      have hsq := depth_matSquareCircuit_le R n
      have hlog := clog_two_div_two_add_one_le (by omega : 2 ≤ m)
      refine le_trans (ArithCircuit.depth_comp_le _ _) ?_
      nlinarith
    · have ih' := ih (m / 2) (Nat.div_lt_self (by omega) (by decide))
      have hsq := depth_matSquareCircuit_le R n
      have hmul := depth_naiveMatMulCircuit_le R n
      have hlog := clog_two_div_two_add_one_le (by omega : 2 ≤ m)
      have hprod : ((ArithCircuit.ofWires (R := R) fun (p : Fin n × Fin n) ↦ .input p).prod
          (matPowCircuit R n (m / 2))).depth ≤ (matPowCircuit R n (m / 2)).depth :=
        le_trans (ArithCircuit.depth_prod_le _ _) (by simp)
      have hstep1 : ((ArithCircuit.ofWires (R := R)
          fun (p : Fin n × Fin n) ↦ .input (Sum.inl (β := Fin n × Fin n) p)).prod
          ((matSquareCircuit R n).mapInput Sum.inr)).depth ≤ Nat.clog 2 n + 1 :=
        le_trans (ArithCircuit.depth_prod_le _ _) (by simpa using hsq)
      have hstep2 : ((naiveMatMulCircuit R n).mapInput (Sum.elim Sum.inr Sum.inl)).depth ≤
          Nat.clog 2 n + 1 := by simpa using hmul
      refine le_trans (ArithCircuit.depth_comp_le _ _) ?_
      refine le_trans (Nat.add_le_add (ArithCircuit.depth_comp_le _ _) hstep2) ?_
      nlinarith

/-- Combinational depth bound for `matPowCircuit R n ℓ`. -/
theorem depth_matPowCircuit_le (R : Type*) [CommRing R] (n ℓ : ℕ) :
    (matPowCircuit R n ℓ).depth ≤ 2 * (Nat.clog 2 n + 1) * (Nat.clog 2 ℓ + 1) :=
  (depth_matPowCircuit_le_clog R n ℓ).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

private def allTracesParallelCircuit (K : Type*) [Field K] (n : ℕ) :
    ArithCircuit K (Fin n × Fin n) (Fin n) :=
  (ArithCircuit.pi fun j : Fin n ↦
    (traceCircuit K n).comp (matPowCircuit K n (j.val + 1))).mapOutput (fun j ↦ ⟨j, ()⟩)

private lemma eval_allTracesParallelCircuit {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    (allTracesParallelCircuit K n).eval (fun (p : Fin n × Fin n) ↦ A p.1 p.2) j =
      Matrix.trace (A ^ (j.val + 1)) := by
  simp only [allTracesParallelCircuit, ArithCircuit.eval_mapOutput, Function.comp_apply,
    ArithCircuit.eval_pi, ArithCircuit.eval_comp]
  rw [eval_matPowCircuit (j.val + 1) A, eval_traceCircuit]

private lemma size_allTracesParallelCircuit_le (K : Type*) [Field K] (n : ℕ) :
    (allTracesParallelCircuit K n).size ≤ n * (4 * n ^ 3 * Nat.clog 2 n + n) := by
  simp only [allTracesParallelCircuit, ArithCircuit.size_mapOutput, ArithCircuit.size_pi,
    ArithCircuit.size_comp]
  have hterm : ∀ j : Fin n,
      (matPowCircuit K n (j.val + 1)).size + (traceCircuit K n).size ≤
        4 * n ^ 3 * Nat.clog 2 n + n := fun j ↦ by
    have hp := le_trans (size_matPowCircuit_le_clog K n (j.val + 1))
      (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 j.isLt))
    have ht := size_traceCircuit_le K n
    omega
  calc
    (∑ j : Fin n, _) ≤ ∑ _j : Fin n, (4 * n ^ 3 * Nat.clog 2 n + n) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = n * (4 * n ^ 3 * Nat.clog 2 n + n) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma depth_allTracesParallelCircuit_le (K : Type*) [Field K] (n : ℕ) :
    (allTracesParallelCircuit K n).depth ≤
      2 * (Nat.clog 2 n + 1) * Nat.clog 2 n + Nat.clog 2 n := by
  rw [allTracesParallelCircuit]
  refine le_trans (ArithCircuit.depth_mapOutput_le _ _)
    (le_trans (ArithCircuit.depth_pi_le _) (Finset.sup_le fun j _ ↦ ?_))
  refine le_trans (ArithCircuit.depth_comp_le _ _) ?_
  have hp := le_trans (depth_matPowCircuit_le_clog K n (j.val + 1))
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 j.isLt))
  have ht := depth_traceCircuit_le K n
  omega

private def allFactorPolysCircuit (K : Type*) [Field K] (n : ℕ) :
    ArithCircuit K (Fin n) (Fin n × Fin (n + 1)) :=
  (ArithCircuit.pi fun j : Fin n ↦
    (traceFactorPolyCircuit K n (j.val + 1)).mapInput (fun _ : Unit ↦ j)).mapOutput
    (fun p ↦ ⟨p.1, p.2⟩)

private lemma eval_allFactorPolysCircuit {K : Type*} [Field K] (n : ℕ) (u : Fin n → K)
    (j : Fin n) (d : Fin (n + 1)) :
    (allFactorPolysCircuit K n).eval u (j, d) =
      (traceFactorPoly n
        (fun ℓ ↦ if h : 1 ≤ ℓ ∧ ℓ ≤ n then u ⟨ℓ - 1, by omega⟩ else 0)
        (j.val + 1)).coeff d.val := by
  simp only [allFactorPolysCircuit, ArithCircuit.eval_mapOutput, Function.comp_apply,
    ArithCircuit.eval_pi, ArithCircuit.eval_mapInput]
  exact eval_traceFactorPolyCircuit n (by omega : 1 ≤ j.val + 1) _ _ (by simp [j.isLt]) d

private lemma size_allFactorPolysCircuit_le (K : Type*) [Field K] (n : ℕ) :
    (allFactorPolysCircuit K n).size ≤ n * ((n + 1) * (2 * Nat.clog 2 n + 1)) := by
  simp only [allFactorPolysCircuit, ArithCircuit.size_mapOutput, ArithCircuit.size_pi,
    ArithCircuit.size_mapInput]
  calc
    (∑ j : Fin n, (traceFactorPolyCircuit K n (j.val + 1)).size)
      ≤ ∑ _j : Fin n, ((n + 1) * (2 * Nat.clog 2 n + 1)) :=
        Finset.sum_le_sum fun j _ ↦ size_traceFactorPolyCircuit_le K n (j.val + 1)
    _ = n * ((n + 1) * (2 * Nat.clog 2 n + 1)) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma depth_allFactorPolysCircuit_le (K : Type*) [Field K] (n : ℕ) :
    (allFactorPolysCircuit K n).depth ≤ 2 * Nat.clog 2 n + 1 := by
  rw [allFactorPolysCircuit]
  refine le_trans (ArithCircuit.depth_mapOutput_le _ _)
    (le_trans (ArithCircuit.depth_pi_le _) (Finset.sup_le fun j _ ↦ ?_))
  simpa using depth_traceFactorPolyCircuit_le K n (j.val + 1)

private lemma prod_fin_split {M : Type*} [CommMonoid M] {m a b : ℕ} (hab : a + b = m)
    (x : Fin m → M) :
    ∏ i : Fin m, x i =
      (∏ i : Fin a, x ⟨i.val, by omega⟩) * (∏ j : Fin b, x ⟨a + j.val, by omega⟩) := by
  subst hab; rw [Fin.prod_univ_add]; rfl

private def polyProdTreeCircuit (R : Type*) [CommRing R] (n m : ℕ) :
    ArithCircuit R (Fin m × Fin (n + 1)) (Fin (n + 1)) :=
  if _h0 : m = 0 then
    polyConstOneCircuit R (Fin m × Fin (n + 1)) n
  else if _h1 : m = 1 then
    ArithCircuit.ofWires fun d ↦ .input (⟨0, by omega⟩, d)
  else
    let left := (polyProdTreeCircuit R n (m / 2)).mapInput
      (fun p : Fin (m / 2) × Fin (n + 1) ↦ (⟨p.1.val, by omega⟩, p.2))
    let right := (polyProdTreeCircuit R n (m - m / 2)).mapInput
      (fun p : Fin (m - m / 2) × Fin (n + 1) ↦ (⟨m / 2 + p.1.val, by omega⟩, p.2))
    (truncPolyMulCircuit R n).comp (left.prod right)
termination_by m
decreasing_by
  · exact Nat.div_lt_self (by omega) (by decide)
  · omega

private lemma eval_polyProdTreeCircuit {R : Type*} [CommRing R] {n : ℕ} :
    ∀ (m : ℕ) (P : Fin m → Polynomial R) (x : Fin m × Fin (n + 1) → R),
      (∀ (i : Fin m) (d : Fin (n + 1)), x (i, d) = (P i).coeff d.val) →
      ∀ d : Fin (n + 1), (polyProdTreeCircuit R n m).eval x d = (∏ i : Fin m, P i).coeff d.val := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro P x hx d
    rw [polyProdTreeCircuit]
    split_ifs with h0 h1
    · subst h0; simp
    · subst h1
      simp only [ArithCircuit.eval_ofWires, Fin.prod_univ_one]
      exact hx ⟨0, by omega⟩ d
    · let P1 : Fin (m / 2) → Polynomial R := fun i ↦ P ⟨i.val, by omega⟩
      let P2 : Fin (m - m / 2) → Polynomial R := fun j ↦ P ⟨m / 2 + j.val, by omega⟩
      have hleft : ∀ d' : Fin (n + 1),
          ((polyProdTreeCircuit R n (m / 2)).mapInput
            (fun p : Fin (m / 2) × Fin (n + 1) ↦ (⟨p.1.val, by omega⟩, p.2))).eval x d' =
            (∏ i : Fin (m / 2), P1 i).coeff d'.val := fun d' ↦ by
        rw [ArithCircuit.eval_mapInput]
        exact ih (m / 2) (Nat.div_lt_self (by omega) (by decide)) P1 _
          (fun i d'' ↦ hx ⟨i.val, by omega⟩ d'') d'
      have hright : ∀ d' : Fin (n + 1),
          ((polyProdTreeCircuit R n (m - m / 2)).mapInput
            (fun p : Fin (m - m / 2) × Fin (n + 1) ↦ (⟨m / 2 + p.1.val, by omega⟩, p.2))).eval
            x d' = (∏ j : Fin (m - m / 2), P2 j).coeff d'.val := fun d' ↦ by
        rw [ArithCircuit.eval_mapInput]
        exact ih (m - m / 2) (by omega) P2 _ (fun j d'' ↦ hx ⟨m / 2 + j.val, by omega⟩ d'') d'
      simp only [ArithCircuit.eval_comp, ArithCircuit.eval_prod]
      rw [eval_truncPolyMulCircuit_coeff hleft hright d,
        prod_fin_split (by omega : m / 2 + (m - m / 2) = m) P]

private lemma size_polyProdTreeCircuit_le (R : Type*) [CommRing R] (n m : ℕ) :
    (polyProdTreeCircuit R n m).size ≤ (m - 1) * (2 * (n + 1) ^ 2) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [polyProdTreeCircuit]
    split_ifs with h0 h1
    · subst h0; simp
    · subst h1; simp
    · have ih1 := ih (m / 2) (Nat.div_lt_self (by omega) (by decide))
      have ih2 := ih (m - m / 2) (by omega)
      have hmul := size_truncPolyMulCircuit_le R n
      simp only [ArithCircuit.size_comp, ArithCircuit.size_prod, ArithCircuit.size_mapInput]
      have hsum : (m / 2 - 1) + (m - m / 2 - 1) + 1 = m - 1 := by omega
      have h1 : (m / 2 - 1) * (2 * (n + 1) ^ 2) + (m - m / 2 - 1) * (2 * (n + 1) ^ 2) +
          2 * (n + 1) ^ 2 = (m - 1) * (2 * (n + 1) ^ 2) := by
        rw [← hsum]; ring
      omega

private lemma depth_polyProdTreeCircuit_le (R : Type*) [CommRing R] (n m : ℕ) :
    (polyProdTreeCircuit R n m).depth ≤ Nat.clog 2 m * (Nat.clog 2 (n + 1) + 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [polyProdTreeCircuit]
    split_ifs with h0 h1
    · subst h0
      have hsz := ArithCircuit.depth_le_size (polyConstOneCircuit R (Fin 0 × Fin (n + 1)) n)
      simp only [size_polyConstOneCircuit, Nat.le_zero] at hsz; simp [hsz]
    · subst h1; simp
    · have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) (by omega)
      set c := Nat.clog 2 m - 1
      have hc : Nat.clog 2 m = c + 1 := by omega
      have hpow : m ≤ 2 ^ (c + 1) := hc ▸ Nat.le_pow_clog (by decide) m
      rw [Nat.pow_succ'] at hpow
      have hleft_clog : Nat.clog 2 (m / 2) ≤ c :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
      have hright_clog : Nat.clog 2 (m - m / 2) ≤ c :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
      have hl := (ih (m / 2) (Nat.div_lt_self (by omega) (by decide))).trans
        (Nat.mul_le_mul_right _ hleft_clog)
      have hr := (ih (m - m / 2) (by omega)).trans (Nat.mul_le_mul_right _ hright_clog)
      have hmul : c * (Nat.clog 2 (n + 1) + 1) + (Nat.clog 2 (n + 1) + 1) =
          Nat.clog 2 m * (Nat.clog 2 (n + 1) + 1) := by rw [hc]; ring
      refine le_trans (ArithCircuit.depth_comp_le _ _) ?_
      refine le_trans (Nat.add_le_add (ArithCircuit.depth_prod_le _ _)
        (depth_truncPolyMulCircuit_le R n)) ?_
      simp only [ArithCircuit.depth_mapInput]
      omega

private def parallelDetFromTracesCircuit (K : Type*) [Field K] (n : ℕ) :
    ArithCircuit K (Fin n) Unit :=
  ArithCircuit.mul2
    (ArithCircuit.constScalar ((-1 : K) ^ n))
    (((polyProdTreeCircuit K n n).comp (allFactorPolysCircuit K n)).mapOutput
      (fun _ : Unit ↦ ⟨n, Nat.lt_succ_self n⟩))

private lemma eval_parallelDetFromTracesCircuit {K : Type*} [Field K] (n : ℕ) (u : Fin n → K) :
    (parallelDetFromTracesCircuit K n).eval u () =
      tracePartitionSum n (fun ℓ ↦ if h : 1 ≤ ℓ ∧ ℓ ≤ n then u ⟨ℓ - 1, by omega⟩ else 0) := by
  let t : ℕ → K := fun ℓ ↦ if h : 1 ≤ ℓ ∧ ℓ ≤ n then u ⟨ℓ - 1, by omega⟩ else 0
  let P : Fin n → Polynomial K := fun j ↦ traceFactorPoly n t (j.val + 1)
  have hall : ∀ (j : Fin n) (d : Fin (n + 1)),
      (allFactorPolysCircuit K n).eval u (j, d) = (P j).coeff d.val :=
    fun j d ↦ eval_allFactorPolysCircuit n u j d
  simp only [parallelDetFromTracesCircuit, ArithCircuit.eval_mul2, ArithCircuit.eval_constScalar,
    ArithCircuit.eval_mapOutput, Function.comp_apply, ArithCircuit.eval_comp]
  rw [eval_polyProdTreeCircuit n P _ hall ⟨n, Nat.lt_succ_self n⟩]
  have hprod : ∏ j : Fin n, P j = ∏ ℓ ∈ Finset.Icc 1 n, traceFactorPoly n t ℓ := by
    refine Finset.prod_bij (fun (j : Fin n) _ ↦ j.val + 1)
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
      (fun ℓ hℓ ↦ ?_) (fun _ _ ↦ rfl)
    rcases Finset.mem_Icc.mp hℓ with ⟨h1, h2⟩
    exact ⟨⟨ℓ - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  rw [hprod]
  exact (tracePartitionSum_eq_sign_mul_coeff_prod n t).symm

private lemma size_parallelDetFromTracesCircuit_le (K : Type*) [Field K] (n : ℕ) :
    (parallelDetFromTracesCircuit K n).size ≤
      n * ((n + 1) * (2 * Nat.clog 2 n + 1)) + (n - 1) * (2 * (n + 1) ^ 2) + 1 := by
  simp only [parallelDetFromTracesCircuit, ArithCircuit.size_mul2, ArithCircuit.size_constScalar,
    ArithCircuit.size_mapOutput, ArithCircuit.size_comp, zero_add]
  have hf := size_allFactorPolysCircuit_le K n
  have ht := size_polyProdTreeCircuit_le K n n
  omega

private lemma depth_parallelDetFromTracesCircuit_le (K : Type*) [Field K] (n : ℕ) :
    (parallelDetFromTracesCircuit K n).depth ≤
      (2 * Nat.clog 2 n + 1) + Nat.clog 2 n * (Nat.clog 2 (n + 1) + 1) + 1 := by
  rw [parallelDetFromTracesCircuit]
  refine le_trans (ArithCircuit.depth_mul2_le _ _) ?_
  simp only [ArithCircuit.depth_constScalar, zero_le, sup_of_le_right]
  refine Nat.add_le_add_right ?_ 1
  refine le_trans (ArithCircuit.depth_mapOutput_le _ _)
    (le_trans (ArithCircuit.depth_comp_le _ _) ?_)
  exact Nat.add_le_add (depth_allFactorPolysCircuit_le K n) (depth_polyProdTreeCircuit_le K n n)

/-- Parallel bounded fan-in determinant circuit of depth $O(\log^2 n)$ and size
$O(n^4 \log n)$, computing matrix powers in parallel by repeated squaring and multiplying their
trace factor polynomials in a balanced binary tree. -/
def parallelDetCircuit (K : Type*) [Field K] (n : ℕ) : ArithCircuit K (Fin n × Fin n) Unit :=
  (parallelDetFromTracesCircuit K n).comp (allTracesParallelCircuit K n)

/-- Exact evaluation of `parallelDetCircuit K n` on an $n \times n$ matrix $A$. -/
theorem eval_parallelDetCircuit {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    (parallelDetCircuit K n).eval (fun (p : Fin n × Fin n) ↦ A p.1 p.2) () =
      tracePartitionSum n (fun ℓ ↦ Matrix.trace (A ^ ℓ)) := by
  simp only [parallelDetCircuit, ArithCircuit.eval_comp]
  have htr : (allTracesParallelCircuit K n).eval (fun (p : Fin n × Fin n) ↦ A p.1 p.2) =
      fun j : Fin n ↦ Matrix.trace (A ^ (j.val + 1)) := by
    ext j; exact eval_allTracesParallelCircuit A j
  rw [htr, eval_parallelDetFromTracesCircuit]
  refine tracePartitionSum_congr fun ℓ hℓ ↦ ?_
  rw [Finset.mem_Icc] at hℓ
  simp only [hℓ, and_self, ↓reduceDIte]
  rw [Nat.sub_add_cancel hℓ.1]

private lemma parallel_log_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.log 2 ∧ Real.log 2 ≤ Real.log (n : ℝ) ∧
      1 ≤ Real.log (n : ℝ) / Real.log 2 ∧
      (Nat.clog 2 n : ℝ) ≤ 2 * (Real.log (n : ℝ) / Real.log 2) ∧
      (Nat.clog 2 (n + 1) : ℝ) ≤ 3 * (Real.log (n : ℝ) / Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
  have hclog_log : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hle
      have hclog : Nat.clog 2 n ≤ Nat.clog 2 n - 1 :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
      omega
    have hle : Nat.clog 2 n - 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hlt.le
    omega
  have hnat_log : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    simpa [Real.logb] using Real.natLog_le_logb n 2
  have hclog : (Nat.clog 2 n : ℝ) ≤ 2 * (Real.log (n : ℝ) / Real.log 2) := by
    have hcast : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hclog_log
    linarith
  have hsucc : Nat.clog 2 (n + 1) ≤ Nat.clog 2 n + 1 := by
    refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
    have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    have hpow1 : 1 ≤ 2 ^ Nat.clog 2 n := Nat.one_le_pow _ _ (by decide)
    rw [Nat.pow_succ']; omega
  have hclog_succ : (Nat.clog 2 (n + 1) : ℝ) ≤ 3 * (Real.log (n : ℝ) / Real.log 2) := by
    have hcast : (Nat.clog 2 (n + 1) : ℝ) ≤ (Nat.clog 2 n : ℝ) + 1 := by exact_mod_cast hsucc
    linarith
  exact ⟨hlog2_pos, hlog_ge, h1, hclog, hclog_succ⟩

/-- `parallelDetCircuit K n` has combinational depth $O(\log^2 n)$ as $n \to \infty$. -/
theorem depth_parallelDetCircuit_isBigO (K : Type*) [Field K] :
    (fun n : ℕ ↦ ((parallelDetCircuit K n).depth : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (2 : ℕ)) := by
  refine Asymptotics.IsBigO.of_bound (28 / (Real.log 2) ^ 2) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rcases parallel_log_bounds hn with ⟨hlog2_pos, hlogn_ge, hL1, hclog, hclog_succ⟩
  set L : ℝ := Real.log (n : ℝ) / Real.log 2
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := le_trans hlog2_pos.le hlogn_ge
  have hd_nat : (parallelDetCircuit K n).depth ≤
      (2 * (Nat.clog 2 n + 1) * Nat.clog 2 n + Nat.clog 2 n) +
        ((2 * Nat.clog 2 n + 1) + Nat.clog 2 n * (Nat.clog 2 (n + 1) + 1) + 1) :=
    le_trans (ArithCircuit.depth_comp_le _ _)
      (Nat.add_le_add (depth_allTracesParallelCircuit_le K n)
        (depth_parallelDetFromTracesCircuit_le K n))
  have hd_real : ((parallelDetCircuit K n).depth : ℝ) ≤
      (2 * ((Nat.clog 2 n : ℝ) + 1) * (Nat.clog 2 n : ℝ) + (Nat.clog 2 n : ℝ)) +
        ((2 * (Nat.clog 2 n : ℝ) + 1) +
          (Nat.clog 2 n : ℝ) * ((Nat.clog 2 (n + 1) : ℝ) + 1) + 1) := by exact_mod_cast hd_nat
  have hL_sq : L ≤ L ^ 2 := by nlinarith
  have hcn : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) := Nat.cast_nonneg _
  have hmul1 : ((Nat.clog 2 n : ℝ) + 1) * (Nat.clog 2 n : ℝ) ≤ (3 * L) * (2 * L) :=
    mul_le_mul (by linarith) hclog hcn (by linarith)
  have hmul2 : (Nat.clog 2 n : ℝ) * ((Nat.clog 2 (n + 1) : ℝ) + 1) ≤ (2 * L) * (4 * L) :=
    mul_le_mul hclog (by linarith) (by linarith) (by linarith)
  have h28 : ((parallelDetCircuit K n).depth : ℝ) ≤ 28 * L ^ 2 := by linarith
  have hrew : 28 * L ^ 2 = (28 / (Real.log 2) ^ 2) * (Real.log (n : ℝ)) ^ (2 : ℕ) := by
    dsimp [L]; ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hlogn_nonneg 2)]
  exact h28.trans_eq hrew

/-- `parallelDetCircuit K n` has asymptotic gate size $O(n^4 \log n)$ as $n \to \infty$. -/
theorem size_parallelDetCircuit_isBigO (K : Type*) [Field K] :
    (fun n : ℕ ↦ ((parallelDetCircuit K n).size : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (4 : ℕ) * Real.log (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (28 / Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rcases parallel_log_bounds hn with ⟨hlog2_pos, hlogn_ge, hL1, hclog, _⟩
  set L : ℝ := Real.log (n : ℝ) / Real.log 2
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := le_trans hlog2_pos.le hlogn_ge
  have hsz_nat : (parallelDetCircuit K n).size ≤ 8 * n ^ 4 * Nat.clog 2 n + 12 * n ^ 4 := by
    have hcomp : (parallelDetCircuit K n).size ≤
        n * (4 * n ^ 3 * Nat.clog 2 n + n) +
          (n * ((n + 1) * (2 * Nat.clog 2 n + 1)) + (n - 1) * (2 * (n + 1) ^ 2) + 1) := by
      simp only [parallelDetCircuit, ArithCircuit.size_comp]
      exact Nat.add_le_add (size_allTracesParallelCircuit_le K n)
        (size_parallelDetFromTracesCircuit_le K n)
    have h1 : n + 1 ≤ 2 * n := by omega
    have h2 : n - 1 ≤ n := Nat.sub_le n 1
    have h3 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have h4 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have h5 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    nlinarith
  have hsz_real : ((parallelDetCircuit K n).size : ℝ) ≤
      8 * (n : ℝ) ^ 4 * (Nat.clog 2 n : ℝ) + 12 * (n : ℝ) ^ 4 := by exact_mod_cast hsz_nat
  have h28 : ((parallelDetCircuit K n).size : ℝ) ≤ 28 * (n : ℝ) ^ 4 * L := by
    have ha : 8 * (n : ℝ) ^ 4 * (Nat.clog 2 n : ℝ) ≤ 8 * (n : ℝ) ^ 4 * (2 * L) := by gcongr
    have hb : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 * L := le_mul_of_one_le_right (by positivity) hL1
    linarith
  have hrew : 28 * (n : ℝ) ^ 4 * L =
      (28 / Real.log 2) * ((n : ℝ) ^ (4 : ℕ) * Real.log (n : ℝ)) := by dsimp [L]; ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) 4) hlogn_nonneg)]
  exact h28.trans_eq hrew

end Papers.arxiv_2204_10718
