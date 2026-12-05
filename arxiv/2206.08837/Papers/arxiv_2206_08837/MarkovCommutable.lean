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
public import Papers.arxiv_2206_08837.Basic
public import Papers.arxiv_2206_08837.MarkovChainPassage
public import Papers.arxiv_2206_08837.MarkovChainMoments
public import Papers.arxiv_2206_08837.MarkovRecursion

/-!
# Closed-Form Multi-Step Recurrence and First-Passage Moments

Closed-form expressions for $M_m(\mathcal{R}_k)$, $M_m(\overline{\mathcal{R}}_k)$, and
$M_m(\mathcal{N}_k)$ under $M$- and $\overline{M}$-commutability and row-sum specializations,
including the alternating negative binomial and negative binomial distributions
(Ludwig Frank, *Moment Generating Stirling Numbers and Applications*, `arXiv:2206.08837`,
Section 3, Theorems 3.5--3.6, lines 637--860).

## Main declarations

- `recurrenceLeftMoment_of_commutable`, `recurrenceLeftMoment_single_of_rowSum`,
  `recurrenceRightMoment_single_of_rowSum`: Theorem 3.5a--c (`\label{n3_18}`--`\label{n3_20}`).
- `passageRightMoment_of_commutable`, `passageRightMoment_single_of_rowSum`,
  `passageRightMoment_twoState`, `passageRightMoment_negBinomial`: Theorem 3.6a--d
  (`\label{n3_25}`--`\label{n3_28}`).

## Source correspondence

Source file: `main.tex`, Section 3 (lines 637--860):

- Theorem 3.5 (`\label{n3_18}`--`\label{n3_20}`, Eqs. `\label{n3_21}`--`\label{n3_23}`,
  lines 641--760): `recurrenceLeftMoment_of_commutable`,
  `recurrenceLeftMoment_single_of_rowSum`, `recurrenceRightMoment_single_of_rowSum`.
- Theorem 3.6 (`\label{n3_25}`--`\label{n3_28}`, lines 765--859):
  `passageRightMoment_of_commutable`, `passageRightMoment_single_of_rowSum`,
  `passageRightMoment_twoState`, `passageRightMoment_negBinomial`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08837

open scoped Finset Matrix.Norms.Operator
open ProbabilityTheory Matrix

/-! ### Combinatorial and block-commutation helper lemmas -/

section CommutableClosedForms

variable {M M' : Type*} [Fintype M] [Fintype M']

private lemma sum_range_choose_add_pred {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    (∑ s ∈ Finset.range (i + 1), (s + r - 1).choose s) = (i + r).choose i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : i + 1 + r - 1 = i + r := by omega
    have h2 : i + 1 + r = (i + r) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ]

private lemma rowSum_pow {N : Type*} [Fintype N] [DecidableEq N] (A : Matrix N N ℝ) (s : ℝ)
    (hs : ∀ i : N, ∑ j : N, A i j = s) (n : ℕ) (i : N) :
    ∑ j : N, (A ^ n) i j = s ^ n := by
  induction n generalizing i with
  | zero =>
    have h1 : (A ^ 0 : Matrix N N ℝ) = 1 := pow_zero A
    rw [h1]; simp [Matrix.one_apply]
  | succ n ih =>
    have hpow : (A ^ (n + 1) : Matrix N N ℝ) = A * A ^ n := pow_succ' A n
    rw [hpow]
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, ← Finset.sum_mul, hs, pow_succ']

private lemma rowSum_oneSubInv {N : Type*} [Fintype N] [DecidableEq N]
    (A U : Matrix N N ℝ) (hmul : (1 - A) * U = 1) (s : ℝ)
    (hs : ∀ i : N, ∑ j : N, A i j = s) (hs1 : s ≠ 1) (n : ℕ) (i : N) :
    ∑ j : N, (U ^ n) i j = (1 - s)⁻¹ ^ n := by
  have h1 : ∀ x : N, ∑ j : N, U x j = (1 - s)⁻¹ := by
    intro x
    have hmul' : U * (1 - A) = 1 := mul_eq_one_comm.mp hmul
    have hrow : ∑ j : N, (U * (1 - A)) x j = 1 := by
      rw [hmul']; simp [Matrix.one_apply]
    have hentry : ∀ j : N, (U * (1 - A)) x j = U x j - ∑ k : N, U x k * A k j := fun j ↦ by
      simp [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, mul_sub]
    simp_rw [hentry] at hrow
    rw [Finset.sum_sub_distrib, Finset.sum_comm] at hrow
    have hsumA : (∑ k : N, ∑ j : N, U x k * A k j) = s * ∑ k : N, U x k := by
      calc (∑ k : N, ∑ j : N, U x k * A k j)
          = ∑ k : N, U x k * ∑ j : N, A k j :=
              Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]
        _ = ∑ k : N, U x k * s := Finset.sum_congr rfl fun k _ ↦ by rw [hs k]
        _ = s * ∑ k : N, U x k := by rw [← Finset.sum_mul, mul_comm]
    rw [hsumA] at hrow
    have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    calc ∑ j : N, U x j
        = (1 - s)⁻¹ * ((1 - s) * ∑ j : N, U x j) := by
          rw [← mul_assoc, inv_mul_cancel₀ h1s, one_mul]
      _ = (1 - s)⁻¹ * (∑ j : N, U x j - s * ∑ j : N, U x j) := by
          ring
      _ = (1 - s)⁻¹ := by rw [hrow, mul_one]
  exact rowSum_pow U (1 - s)⁻¹ h1 n i

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedSpace Matrix.linftyOpIsBoundedSMul

private lemma commute_Q_pow_right [DecidableEq M] [DecidableEq M']
    {P_M : Matrix M M ℝ} {P_MM' : Matrix M M' ℝ}
    {P_M'M : Matrix M' M ℝ} {P_M' : Matrix M' M' ℝ}
    (hright : IsRightCommutable P_M P_MM' P_M'M P_M') (r : ℕ) :
    (P_M'M * P_MM') * P_M' ^ r = P_M' ^ r * (P_M'M * P_MM') := by
  simpa [Matrix.mul_assoc] using hright r 0

private lemma commute_Q_oneSubInv_right [DecidableEq M] [DecidableEq M']
    {P_M : Matrix M M ℝ} {P_MM' : Matrix M M' ℝ}
    {P_M'M : Matrix M' M ℝ} {P_M' : Matrix M' M' ℝ}
    (hright : IsRightCommutable P_M P_MM' P_M'M P_M')
    (hPM' : Summable (fun n : ℕ ↦ ‖P_M' ^ n‖)) (a : ℕ) :
    (P_M'M * P_MM') * (oneSubInv hPM') ^ a = (oneSubInv hPM') ^ a * (P_M'M * P_MM') := by
  have h1 : (P_M'M * P_MM') * oneSubInv hPM' = oneSubInv hPM' * (P_M'M * P_MM') := by
    rw [oneSubInv_eq_tsum_pow hPM']
    have hs := hPM'.of_norm
    rw [← hs.tsum_mul_left, ← hs.tsum_mul_right]
    exact tsum_congr fun n ↦ commute_Q_pow_right hright n
  exact (Commute.pow_right h1 a).eq

private lemma mul_Q_step_right [DecidableEq M] [DecidableEq M']
    {P_M : Matrix M M ℝ} {P_MM' : Matrix M M' ℝ}
    {P_M'M : Matrix M' M ℝ} {P_M' : Matrix M' M' ℝ}
    (hright : IsRightCommutable P_M P_MM' P_M'M P_M')
    (hPM' : Summable (fun n : ℕ ↦ ‖P_M' ^ n‖)) (r s t a b : ℕ) :
    P_MM' * (P_M'M * P_MM') ^ r * P_M' ^ s * (oneSubInv hPM') ^ a * P_M'M *
      (P_MM' * P_M' ^ t * (oneSubInv hPM') ^ b * P_M'M) =
      P_MM' * (P_M'M * P_MM') ^ (r + 1) * P_M' ^ (s + t) * (oneSubInv hPM') ^ (a + b) * P_M'M := by
  let Q := P_M'M * P_MM'
  let U' := oneSubInv hPM'
  have hQ_pow : Q * P_M' ^ s = P_M' ^ s * Q := commute_Q_pow_right hright s
  have hQ_U : Q * U' ^ a = U' ^ a * Q := commute_Q_oneSubInv_right hright hPM' a
  have hU_pow : U' ^ a * P_M' ^ t = P_M' ^ t * U' ^ a :=
    Commute.pow_pow (commute_oneSubInv hPM').symm a t
  calc P_MM' * Q ^ r * P_M' ^ s * U' ^ a * P_M'M * (P_MM' * P_M' ^ t * U' ^ b * P_M'M)
      = P_MM' * Q ^ r * (P_M' ^ s * (U' ^ a * Q)) * P_M' ^ t * U' ^ b * P_M'M := by
        simp only [Q, Matrix.mul_assoc]
    _ = P_MM' * Q ^ r * ((P_M' ^ s * Q) * U' ^ a) * P_M' ^ t * U' ^ b * P_M'M := by
        rw [← hQ_U]; simp only [Matrix.mul_assoc]
    _ = P_MM' * (Q ^ r * Q) * (P_M' ^ s * (U' ^ a * P_M' ^ t)) * U' ^ b * P_M'M := by
        rw [← hQ_pow]; simp only [Matrix.mul_assoc]
    _ = P_MM' * Q ^ (r + 1) * (P_M' ^ s * P_M' ^ t) * (U' ^ a * U' ^ b) * P_M'M := by
        rw [hU_pow, ← pow_succ]; simp only [Matrix.mul_assoc]
    _ = P_MM' * Q ^ (r + 1) * P_M' ^ (s + t) * U' ^ (a + b) * P_M'M := by
        rw [← pow_add, ← pow_add]

private lemma mul_Q_commute_left [DecidableEq M] [DecidableEq M']
    {P_M : Matrix M M ℝ} {P_MM' : Matrix M M' ℝ}
    {P_M'M : Matrix M' M ℝ} {P_M' : Matrix M' M' ℝ}
    (hleft : IsLeftCommutable P_M P_MM' P_M'M P_M')
    (hPM' : Summable (fun n : ℕ ↦ ‖P_M' ^ n‖)) (r s a : ℕ) :
    P_MM' * (P_M'M * P_MM') ^ r * P_M' ^ s * (oneSubInv hPM') ^ a * P_M'M * P_M =
      P_M * P_MM' * (P_M'M * P_MM') ^ r * P_M' ^ s * (oneSubInv hPM') ^ a * P_M'M := by
  induction r with
  | zero =>
    simpa using hleft.commute_oneSubInv hPM' 1 s a
  | succ r ih =>
    have h0 : P_MM' * P_M'M * P_M = P_M * P_MM' * P_M'M := by simpa using hleft 1 0
    calc P_MM' * (P_M'M * P_MM') ^ (r + 1) * P_M' ^ s * (oneSubInv hPM') ^ a * P_M'M * P_M
        = (P_MM' * P_M'M) * (P_MM' * (P_M'M * P_MM') ^ r * P_M' ^ s *
            (oneSubInv hPM') ^ a * P_M'M * P_M) := by
          rw [pow_succ']; simp only [Matrix.mul_assoc]
      _ = (P_MM' * P_M'M * P_M) * P_MM' * (P_M'M * P_MM') ^ r * P_M' ^ s *
            (oneSubInv hPM') ^ a * P_M'M := by
          rw [ih]; simp only [Matrix.mul_assoc]
      _ = P_M * P_MM' * (P_M'M * P_MM') ^ (r + 1) * P_M' ^ s * (oneSubInv hPM') ^ a * P_M'M := by
          rw [h0, pow_succ']; simp only [Matrix.mul_assoc]

private theorem recurrenceLeftMoment_of_t4_step [DecidableEq M] [DecidableEq M']
    (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM' : Summable (fun n : ℕ ↦ ‖P_M' ^ n‖))
    (hleft : IsLeftCommutable P_M P_MM' P_M'M P_M')
    (ht4_step : ∀ (r s t : ℕ), 1 ≤ r →
      P_MM' * (P_M'M * P_MM') ^ (r - 1) * P_M' ^ s * (oneSubInv hPM') ^ (s + r) * P_M'M *
        (P_MM' * P_M' ^ t * (oneSubInv hPM') ^ (t + 1) * P_M'M) =
      P_MM' * (P_M'M * P_MM') ^ r * P_M' ^ (s + t) * (oneSubInv hPM') ^ (s + t + r + 1) * P_M'M)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    recurrenceLeftMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k m =
      (k : ℝ) ^ m • P_M ^ k +
        ∑ r ∈ Finset.Icc 1 k, (k.choose r : ℝ) •
          (P_M ^ (k - r) * P_MM' * (P_M'M * P_MM') ^ (r - 1) *
            ∑ j ∈ Finset.range (m + 1),
              (((j + r - 1).choose j : ℝ) * momentStirlingSecond m j ((k + r : ℕ) : ℝ)) •
                (P_M' ^ j * (oneSubInv hPM') ^ (j + r) * P_M'M)) := by
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  let Q := P_M'M * P_MM'
  let U' := oneSubInv hPM'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction d generalizing m with
  | zero =>
    rw [recurrenceLeftMoment_one P_M P_MM' P_M'M P_M' hP hPM' m]
    simp only [Nat.cast_one, one_pow, one_smul, Finset.Icc_self, Finset.sum_singleton,
      Nat.choose_self, Nat.sub_self, pow_zero, pow_one, Matrix.mul_one, Matrix.one_mul,
      Nat.add_sub_cancel, Nat.reduceAdd, Nat.cast_ofNat, one_mul]
  | succ d ih =>
    let k := d + 1
    have hk1 : 1 ≤ k := by omega
    rw [recurrenceLeftMoment_add_one P_M P_MM' P_M'M P_M' hP hPM' hk1 m]
    have hsplit : ∀ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) • (recurrenceLeftMoment P hP k j * recurrenceLeftMoment P hP 1 (m - j)) =
          ((m.choose j : ℝ) * (k : ℝ) ^ j) • (P_M ^ k * P_M) +
          ((m.choose j : ℝ) * (k : ℝ) ^ j) •
            (P_M ^ k * P_MM' * ∑ i ∈ Finset.range (m - j + 1),
              momentStirlingSecond (m - j) i (2 : ℝ) • (P_M' ^ i * U' ^ (i + 1) * P_M'M)) +
          ∑ r ∈ Finset.Icc 1 k, (k.choose r : ℝ) •
            ∑ i ∈ Finset.range (j + 1),
              ((m.choose j : ℝ) * ((i + r - 1).choose i : ℝ) *
                momentStirlingSecond j i ((k + r : ℕ) : ℝ)) •
                (P_M ^ (k - r) * P_MM' * Q ^ (r - 1) * P_M' ^ i * U' ^ (i + r) * P_M'M * P_M) +
          ∑ r ∈ Finset.Icc 1 k, (k.choose r : ℝ) •
            ∑ s ∈ Finset.range (j + 1), ∑ t ∈ Finset.range (m - j + 1),
              ((m.choose j : ℝ) * ((s + r - 1).choose s : ℝ) *
                momentStirlingSecond j s ((k + r : ℕ) : ℝ) *
                momentStirlingSecond (m - j) t (2 : ℝ)) •
                (P_M ^ (k - r) * P_MM' * Q ^ (r - 1) * P_M' ^ s * U' ^ (s + r) * P_M'M *
                  (P_MM' * P_M' ^ t * U' ^ (t + 1) * P_M'M)) := by
      intro j _
      rw [ih j hk1, recurrenceLeftMoment_one P_M P_MM' P_M'M P_M' hP hPM' (m - j),
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, smul_add, smul_add, smul_add]
      simp only [add_assoc]
      congr 1
      · rw [Matrix.smul_mul, smul_smul]
      · congr 1
        · rw [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
        · congr 1
          · rw [Finset.sum_mul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [Matrix.mul_sum, Matrix.smul_mul, Finset.sum_mul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Q, U', Matrix.mul_assoc, k]
            ring_nf
          · rw [Finset.sum_mul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [Matrix.mul_sum, Matrix.smul_mul, Finset.sum_mul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp only [Matrix.mul_smul, Matrix.smul_mul]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp only [smul_smul, Q, U', Matrix.mul_assoc, k]
            ring_nf
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have hT1 : (∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℝ) * (k : ℝ) ^ j) • (P_M ^ k * P_M)) =
        ((k + 1 : ℕ) : ℝ) ^ m • P_M ^ (k + 1) := by
      rw [← Finset.sum_smul, ← pow_succ]
      congr 1
      have hbin := add_pow (k : ℝ) (1 : ℝ) m
      simpa [mul_comm] using hbin.symm
    have hT2 : (∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℝ) * (k : ℝ) ^ j) •
            (P_M ^ k * P_MM' * ∑ i ∈ Finset.range (m - j + 1),
              momentStirlingSecond (m - j) i (2 : ℝ) • (P_M' ^ i * U' ^ (i + 1) * P_M'M))) =
        P_M ^ k * P_MM' * ∑ i ∈ Finset.range (m + 1),
          momentStirlingSecond m i ((k + 2 : ℕ) : ℝ) • (P_M' ^ i * U' ^ (i + 1) * P_M'M) := by
      have hext : ∀ j ∈ Finset.range (m + 1),
          ((m.choose j : ℝ) * (k : ℝ) ^ j) •
            (P_M ^ k * P_MM' * ∑ i ∈ Finset.range (m - j + 1),
              momentStirlingSecond (m - j) i (2 : ℝ) • (P_M' ^ i * U' ^ (i + 1) * P_M'M)) =
          P_M ^ k * P_MM' * ∑ i ∈ Finset.range (m + 1),
            ((m.choose j : ℝ) * (k : ℝ) ^ j * momentStirlingSecond (m - j) i (2 : ℝ)) •
              (P_M' ^ i * U' ^ (i + 1) * P_M'M) := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← Matrix.mul_smul, Finset.smul_sum, Matrix.mul_sum, Matrix.mul_sum]
        simp_rw [smul_smul]
        refine Finset.sum_subset (Finset.range_mono (by omega : m - j + 1 ≤ m + 1))
          fun i _ hi_not ↦ ?_
        have hlt : m - j < i := by simp only [Finset.mem_range, not_lt] at hi_not; omega
        rw [momentStirlingSecond_eq_zero_of_lt hlt, mul_zero, zero_smul, Matrix.mul_zero]
      rw [Finset.sum_congr rfl hext, ← Matrix.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      rw [← Finset.sum_range_reflect (fun j ↦ (m.choose j : ℝ) * (k : ℝ) ^ j *
        momentStirlingSecond (m - j) i (2 : ℝ)) (m + 1)]
      have hrefl : (∑ j ∈ Finset.range (m + 1),
            (m.choose (m + 1 - 1 - j) : ℝ) * (k : ℝ) ^ (m + 1 - 1 - j) *
              momentStirlingSecond (m - (m + 1 - 1 - j)) i (2 : ℝ)) =
          ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * (k : ℝ) ^ (m - j) * momentStirlingSecond j i (2 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [Nat.add_sub_cancel]
        rw [Nat.choose_symm hjm, Nat.sub_sub_self hjm]
      have hparam : (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hrefl, ← momentStirlingSecond_add_param m i (k : ℝ) (2 : ℝ), hparam]
    have hT3 : (∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.Icc 1 k, (k.choose r : ℝ) •
          ∑ i ∈ Finset.range (j + 1),
            ((m.choose j : ℝ) * ((i + r - 1).choose i : ℝ) *
              momentStirlingSecond j i ((k + r : ℕ) : ℝ)) •
              (P_M ^ (k - r) * P_MM' * Q ^ (r - 1) * P_M' ^ i * U' ^ (i + r) * P_M'M * P_M)) =
        ∑ r ∈ Finset.Icc 1 k, (k.choose r : ℝ) •
          (P_M ^ (k + 1 - r) * P_MM' * Q ^ (r - 1) *
            ∑ i ∈ Finset.range (m + 1),
              (((i + r - 1).choose i : ℝ) * momentStirlingSecond m i ((k + 1 + r : ℕ) : ℝ)) •
                (P_M' ^ i * U' ^ (i + r) * P_M'M)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ k := (Finset.mem_Icc.mp hr).2
      rw [← Finset.smul_sum]
      congr 1
      have hext : ∀ j ∈ Finset.range (m + 1),
          (∑ i ∈ Finset.range (j + 1),
            ((m.choose j : ℝ) * ((i + r - 1).choose i : ℝ) *
              momentStirlingSecond j i ((k + r : ℕ) : ℝ)) •
              (P_M ^ (k - r) * P_MM' * Q ^ (r - 1) * P_M' ^ i * U' ^ (i + r) * P_M'M * P_M)) =
          ∑ i ∈ Finset.range (m + 1),
            ((m.choose j : ℝ) * ((i + r - 1).choose i : ℝ) *
              momentStirlingSecond j i ((k + r : ℕ) : ℝ)) •
              (P_M ^ (k + 1 - r) * P_MM' * Q ^ (r - 1) * (P_M' ^ i * U' ^ (i + r) * P_M'M)) := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcomm_term : ∀ i : ℕ,
            P_M ^ (k - r) * P_MM' * Q ^ (r - 1) * P_M' ^ i * U' ^ (i + r) * P_M'M * P_M =
              P_M ^ (k + 1 - r) * P_MM' * Q ^ (r - 1) * (P_M' ^ i * U' ^ (i + r) * P_M'M) := by
          intro i
          have hksub : k + 1 - r = (k - r) + 1 := by omega
          rw [hksub, pow_succ]
          have hq := mul_Q_commute_left hleft hPM' (r - 1) i (i + r)
          dsimp only [Q, U'] at *
          calc P_M ^ (k - r) * P_MM' * (P_M'M * P_MM') ^ (r - 1) * P_M' ^ i *
                oneSubInv hPM' ^ (i + r) * P_M'M * P_M
              = P_M ^ (k - r) * (P_MM' * (P_M'M * P_MM') ^ (r - 1) * P_M' ^ i *
                  oneSubInv hPM' ^ (i + r) * P_M'M * P_M) := by simp only [Matrix.mul_assoc]
            _ = P_M ^ (k - r) * (P_M * P_MM' * (P_M'M * P_MM') ^ (r - 1) * P_M' ^ i *
                  oneSubInv hPM' ^ (i + r) * P_M'M) := by rw [hq]
            _ = P_M ^ (k - r) * P_M * P_MM' * (P_M'M * P_MM') ^ (r - 1) *
                  (P_M' ^ i * oneSubInv hPM' ^ (i + r) * P_M'M) := by simp only [Matrix.mul_assoc]
        simp_rw [hcomm_term]
        refine Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ m + 1)) fun i _ hi_not ↦ ?_
        have hlt : j < i := by simp only [Finset.mem_range, not_lt] at hi_not; omega
        rw [momentStirlingSecond_eq_zero_of_lt hlt, mul_zero, zero_smul]
      rw [Finset.sum_congr rfl hext, Finset.sum_comm, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_smul, Matrix.mul_smul]
      congr 1
      have hfactor : (∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * ((i + r - 1).choose i : ℝ) *
              momentStirlingSecond j i ((k + r : ℕ) : ℝ)) =
          ((i + r - 1).choose i : ℝ) *
            ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * 1 ^ (m - j) *
              momentStirlingSecond j i ((k + r : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hparam : (1 : ℝ) + ((k + r : ℕ) : ℝ) = ((k + 1 + r : ℕ) : ℝ) := by push_cast; ring
      rw [hfactor, ← momentStirlingSecond_add_param m i (1 : ℝ) ((k + r : ℕ) : ℝ), hparam]
    have hT4 : (∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.Icc 1 k, (k.choose r : ℝ) •
          ∑ s ∈ Finset.range (j + 1), ∑ t ∈ Finset.range (m - j + 1),
            ((m.choose j : ℝ) * ((s + r - 1).choose s : ℝ) *
              momentStirlingSecond j s ((k + r : ℕ) : ℝ) *
              momentStirlingSecond (m - j) t (2 : ℝ)) •
              (P_M ^ (k - r) * P_MM' * Q ^ (r - 1) * P_M' ^ s * U' ^ (s + r) * P_M'M *
                (P_MM' * P_M' ^ t * U' ^ (t + 1) * P_M'M))) =
        ∑ r ∈ Finset.Icc 1 k, (k.choose r : ℝ) •
          (P_M ^ (k - r) * P_MM' * Q ^ r *
            ∑ i ∈ Finset.range (m + 1),
              (((i + r).choose i : ℝ) * momentStirlingSecond m i ((k + 1 + (r + 1) : ℕ) : ℝ)) •
                (P_M' ^ i * U' ^ (i + r + 1) * P_M'M)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_pos : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [← Finset.smul_sum]
      congr 1
      have hterm_eq : ∀ j ∈ Finset.range (m + 1),
          (∑ s ∈ Finset.range (j + 1), ∑ t ∈ Finset.range (m - j + 1),
            ((m.choose j : ℝ) * ((s + r - 1).choose s : ℝ) *
              momentStirlingSecond j s ((k + r : ℕ) : ℝ) *
              momentStirlingSecond (m - j) t (2 : ℝ)) •
              (P_M ^ (k - r) * P_MM' * Q ^ (r - 1) * P_M' ^ s * U' ^ (s + r) * P_M'M *
                (P_MM' * P_M' ^ t * U' ^ (t + 1) * P_M'M))) =
          ∑ i ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (i + 1),
            ((m.choose j : ℝ) * ((s + r - 1).choose s : ℝ) *
              momentStirlingSecond j s ((k + r : ℕ) : ℝ) *
              momentStirlingSecond (m - j) (i - s) (2 : ℝ)) •
              (P_M ^ (k - r) * P_MM' * Q ^ r * (P_M' ^ i * U' ^ (i + r + 1) * P_M'M)) := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hext_s : (∑ s ∈ Finset.range (j + 1), ∑ t ∈ Finset.range (m - j + 1),
              ((m.choose j : ℝ) * ((s + r - 1).choose s : ℝ) *
                momentStirlingSecond j s ((k + r : ℕ) : ℝ) *
                momentStirlingSecond (m - j) t (2 : ℝ)) •
                (P_M ^ (k - r) * P_MM' * Q ^ (r - 1) * P_M' ^ s * U' ^ (s + r) * P_M'M *
                  (P_MM' * P_M' ^ t * U' ^ (t + 1) * P_M'M))) =
            ∑ s ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (m + 1 - s),
              ((m.choose j : ℝ) * ((s + r - 1).choose s : ℝ) *
                momentStirlingSecond j s ((k + r : ℕ) : ℝ) *
                momentStirlingSecond (m - j) t (2 : ℝ)) •
                (P_M ^ (k - r) * P_MM' * Q ^ r *
                  (P_M' ^ (s + t) * U' ^ (s + t + r + 1) * P_M'M)) := by
          have hinner_t : ∀ s ∈ Finset.range (j + 1),
              (∑ t ∈ Finset.range (m - j + 1),
                ((m.choose j : ℝ) * ((s + r - 1).choose s : ℝ) *
                  momentStirlingSecond j s ((k + r : ℕ) : ℝ) *
                  momentStirlingSecond (m - j) t (2 : ℝ)) •
                  (P_M ^ (k - r) * P_MM' * Q ^ (r - 1) * P_M' ^ s * U' ^ (s + r) * P_M'M *
                    (P_MM' * P_M' ^ t * U' ^ (t + 1) * P_M'M))) =
              ∑ t ∈ Finset.range (m + 1 - s),
                ((m.choose j : ℝ) * ((s + r - 1).choose s : ℝ) *
                  momentStirlingSecond j s ((k + r : ℕ) : ℝ) *
                  momentStirlingSecond (m - j) t (2 : ℝ)) •
                  (P_M ^ (k - r) * P_MM' * Q ^ r *
                    (P_M' ^ (s + t) * U' ^ (s + t + r + 1) * P_M'M)) := by
            intro s hs
            have hsj : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            have hmat : ∀ t : ℕ,
                P_M ^ (k - r) * P_MM' * Q ^ (r - 1) * P_M' ^ s * U' ^ (s + r) * P_M'M *
                  (P_MM' * P_M' ^ t * U' ^ (t + 1) * P_M'M) =
                P_M ^ (k - r) * P_MM' * Q ^ r *
                  (P_M' ^ (s + t) * U' ^ (s + t + r + 1) * P_M'M) := by
              intro t
              calc P_M ^ (k - r) * P_MM' * Q ^ (r - 1) * P_M' ^ s * U' ^ (s + r) * P_M'M *
                    (P_MM' * P_M' ^ t * U' ^ (t + 1) * P_M'M)
                  = P_M ^ (k - r) * (P_MM' * Q ^ (r - 1) * P_M' ^ s * U' ^ (s + r) * P_M'M *
                      (P_MM' * P_M' ^ t * U' ^ (t + 1) * P_M'M)) := by
                    simp only [Matrix.mul_assoc]
                _ = P_M ^ (k - r) * (P_MM' * Q ^ r * P_M' ^ (s + t) *
                      U' ^ (s + t + r + 1) * P_M'M) := by
                    rw [ht4_step r s t hr_pos]
                _ = P_M ^ (k - r) * P_MM' * Q ^ r *
                      (P_M' ^ (s + t) * U' ^ (s + t + r + 1) * P_M'M) := by
                    simp only [Matrix.mul_assoc]
            simp_rw [hmat]
            refine Finset.sum_subset (Finset.range_mono (by omega : m - j + 1 ≤ m + 1 - s))
              fun t _ ht_not ↦ ?_
            have hlt : m - j < t := by simp only [Finset.mem_range, not_lt] at ht_not; omega
            rw [momentStirlingSecond_eq_zero_of_lt hlt, mul_zero, zero_smul]
          rw [Finset.sum_congr rfl hinner_t]
          refine Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ m + 1))
            fun s _ hs_not ↦ ?_
          have hlt : j < s := by simp only [Finset.mem_range, not_lt] at hs_not; omega
          simp [momentStirlingSecond_eq_zero_of_lt hlt]
        rw [hext_s, Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij'
          (s := (Finset.range (m + 1)).sigma fun s ↦ Finset.range (m + 1 - s))
          (t := (Finset.range (m + 1)).sigma fun i ↦ Finset.range (i + 1))
          (fun p ↦ ⟨p.1 + p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1 - q.2⟩)
          (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
        · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
        · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
        · ext <;> simp
        · simp only [Finset.mem_sigma, Finset.mem_range] at hq
          ext <;> simp; omega
        · simp
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]
      rw [← Matrix.mul_smul]
      congr 1
      have hinner_s : ∀ s ∈ Finset.range (i + 1),
          (∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * ((s + r - 1).choose s : ℝ) *
              momentStirlingSecond j s ((k + r : ℕ) : ℝ) *
              momentStirlingSecond (m - j) (i - s) (2 : ℝ)) =
          ((s + r - 1).choose s : ℝ) * momentStirlingSecond m i ((k + 1 + (r + 1) : ℕ) : ℝ) := by
        intro s hs
        have hsi : s ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hfac : (∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℝ) * ((s + r - 1).choose s : ℝ) *
                momentStirlingSecond j s ((k + r : ℕ) : ℝ) *
                momentStirlingSecond (m - j) (i - s) (2 : ℝ)) =
            ((s + r - 1).choose s : ℝ) *
              ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
                momentStirlingSecond j s ((k + r : ℕ) : ℝ) *
                momentStirlingSecond (m - j) (i - s) (2 : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfac, ← momentStirlingSecond_add_add m s (i - s) ((k + r : ℕ) : ℝ) (2 : ℝ),
          Nat.add_sub_of_le hsi]
        have hparam : ((k + r : ℕ) : ℝ) + 2 = ((k + 1 + (r + 1) : ℕ) : ℝ) := by push_cast; ring
        rw [hparam]
      have hch : (∑ s ∈ Finset.range (i + 1), ((s + r - 1).choose s : ℝ)) =
          ((i + r).choose i : ℝ) := by
        exact_mod_cast sum_range_choose_add_pred hr_pos i
      rw [Finset.sum_congr rfl hinner_s, ← Finset.sum_mul, hch]
    rw [hT1, hT2, hT3, hT4]
    let F (r : ℕ) : Matrix M M ℝ :=
      P_M ^ (k + 1 - r) * P_MM' * Q ^ (r - 1) *
        ∑ i ∈ Finset.range (m + 1),
          (((i + r - 1).choose i : ℝ) * momentStirlingSecond m i ((k + 1 + r : ℕ) : ℝ)) •
            (P_M' ^ i * U' ^ (i + r) * P_M'M)
    have hT2_eq : P_M ^ k * P_MM' * ∑ i ∈ Finset.range (m + 1),
          momentStirlingSecond m i ((k + 2 : ℕ) : ℝ) • (P_M' ^ i * U' ^ (i + 1) * P_M'M) =
        F 1 := by
      dsimp only [F]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one,
        Nat.choose_self, Nat.cast_one, one_mul, show k + 1 + 1 = k + 2 by omega]
    have hT3_eq : (∑ r ∈ Finset.Icc 1 k, (k.choose r : ℝ) •
          (P_M ^ (k + 1 - r) * P_MM' * Q ^ (r - 1) *
            ∑ i ∈ Finset.range (m + 1),
              (((i + r - 1).choose i : ℝ) * momentStirlingSecond m i ((k + 1 + r : ℕ) : ℝ)) •
                (P_M' ^ i * U' ^ (i + r) * P_M'M))) =
        ∑ r ∈ Finset.Icc 1 k, (k.choose r : ℝ) • F r := rfl
    have hT4_eq : (∑ r ∈ Finset.Icc 1 k, (k.choose r : ℝ) •
          (P_M ^ (k - r) * P_MM' * Q ^ r *
            ∑ i ∈ Finset.range (m + 1),
              (((i + r).choose i : ℝ) * momentStirlingSecond m i ((k + 1 + (r + 1) : ℕ) : ℝ)) •
                (P_M' ^ i * U' ^ (i + r + 1) * P_M'M))) =
        ∑ r ∈ Finset.Icc 2 (k + 1), (k.choose (r - 1) : ℝ) • F r := by
      refine Finset.sum_nbij' (fun r ↦ r + 1) (fun r ↦ r - 1)
        (fun r hr ↦ ?_) (fun r hr ↦ ?_) (fun r _ ↦ by omega) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
      · simp only [Finset.mem_Icc] at hr ⊢; omega
      · simp only [Finset.mem_Icc] at hr ⊢; omega
      · simp only [Finset.mem_Icc] at hr; omega
      · simp only [Finset.mem_Icc] at hr
        have h1 : k + 1 - (r + 1) = k - r := by omega
        have h2 : r + 1 - 1 = r := by omega
        simp only [F, h1, h2]
        congr 2
    rw [hT2_eq, hT3_eq, hT4_eq]
    simp only [add_assoc]
    congr 1
    have hIcc1 : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum1 : (∑ r ∈ Finset.Icc 1 (k + 1), (k.choose r : ℝ) • F r) =
        ∑ r ∈ Finset.Icc 1 k, (k.choose r : ℝ) • F r := by
      rw [hIcc2, Finset.sum_insert (by simp), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k),
        Nat.cast_zero, zero_smul, zero_add]
    have hsum2 : (∑ r ∈ Finset.Icc 1 (k + 1), (k.choose (r - 1) : ℝ) • F r) =
        F 1 + ∑ r ∈ Finset.Icc 2 (k + 1), (k.choose (r - 1) : ℝ) • F r := by
      rw [hIcc1, Finset.sum_insert (by simp), Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
        one_smul]
    calc F 1 + ((∑ r ∈ Finset.Icc 1 k, (k.choose r : ℝ) • F r) +
          ∑ r ∈ Finset.Icc 2 (k + 1), (k.choose (r - 1) : ℝ) • F r)
        = (∑ r ∈ Finset.Icc 1 k, (k.choose r : ℝ) • F r) +
            (F 1 + ∑ r ∈ Finset.Icc 2 (k + 1), (k.choose (r - 1) : ℝ) • F r) := by abel
      _ = (∑ r ∈ Finset.Icc 1 (k + 1), (k.choose r : ℝ) • F r) +
            ∑ r ∈ Finset.Icc 1 (k + 1), (k.choose (r - 1) : ℝ) • F r := by
          rw [hsum1, hsum2]
      _ = ∑ r ∈ Finset.Icc 1 (k + 1), ((k + 1).choose r : ℝ) • F r := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr1
          rw [Nat.add_sub_cancel, ← add_smul, ← Nat.cast_add, Nat.add_comm (k.choose (r' + 1)),
            ← Nat.choose_succ_succ k r']
      _ = _ := by
          simp only [F, k, Q, U', add_assoc]

/-- Theorem 3.5a: if $\mathbf{P}$ is $M$- and $\overline{M}$-commutable
and $\mathbf{Q} = \mathbf{P}_{\overline{M}M} \cdot \mathbf{P}_{M\overline{M}}$, then for
$m \ge 0$ and $k \ge 1$,
$$M_m(\mathcal{R}_k) = k^m \cdot \mathbf{P}_M^k + \sum_{r=1}^{k} \binom{k}{r} \cdot
\mathbf{P}_M^{k-r} \cdot \mathbf{P}_{M\overline{M}} \cdot \mathbf{Q}^{r-1} \cdot
\sum_{j=0}^{m} \binom{j+r-1}{j} \cdot b_{m,j,k+r} \cdot \mathbf{P}_{\overline{M}}^j \cdot
(\mathbf{I} - \mathbf{P}_{\overline{M}})^{-j-r} \cdot \mathbf{P}_{\overline{M}M}.$$ -/
theorem recurrenceLeftMoment_of_commutable [DecidableEq M] [DecidableEq M']
    (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM' : Summable (fun n : ℕ ↦ ‖P_M' ^ n‖))
    (hleft : IsLeftCommutable P_M P_MM' P_M'M P_M')
    (hright : IsRightCommutable P_M P_MM' P_M'M P_M')
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    recurrenceLeftMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k m =
      (k : ℝ) ^ m • P_M ^ k +
        ∑ r ∈ Finset.Icc 1 k, (k.choose r : ℝ) •
          (P_M ^ (k - r) * P_MM' * (P_M'M * P_MM') ^ (r - 1) *
            ∑ j ∈ Finset.range (m + 1),
              (((j + r - 1).choose j : ℝ) * momentStirlingSecond m j ((k + r : ℕ) : ℝ)) •
                (P_M' ^ j * (oneSubInv hPM') ^ (j + r) * P_M'M)) := by
  refine recurrenceLeftMoment_of_t4_step P_M P_MM' P_M'M P_M' hP hPM' hleft (fun r s t hr ↦ ?_) hk m
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hexp : s + r + (t + 1) = s + t + r + 1 := by omega
  calc P_MM' * (P_M'M * P_MM') ^ (r - 1) * P_M' ^ s * (oneSubInv hPM') ^ (s + r) * P_M'M *
        (P_MM' * P_M' ^ t * (oneSubInv hPM') ^ (t + 1) * P_M'M)
      = P_MM' * (P_M'M * P_MM') ^ (r - 1 + 1) * P_M' ^ (s + t) *
          (oneSubInv hPM') ^ (s + r + (t + 1)) * P_M'M :=
        mul_Q_step_right hright hPM' (r - 1) s t (s + r) (t + 1)
    _ = P_MM' * (P_M'M * P_MM') ^ r * P_M' ^ (s + t) *
          (oneSubInv hPM') ^ (s + t + r + 1) * P_M'M := by
        rw [hr1, hexp]

/-- Theorem 3.5b: if $|M| = 1$ with $\mathbf{P}_M = (1 - p)$ and
$\mathbf{P}_{\overline{M}} \cdot \mathbf{e}_{\overline{M}} = s_{\overline{M}} \cdot
\mathbf{e}_{\overline{M}}$, then for $m \ge 0$ and $k \ge 1$,
$$M_m(\mathcal{R}_k) = \sum_{r=0}^{k} \binom{k}{r} \left(\frac{p}{1 - p}\right)^r (1 - p)^k
\sum_{j=0}^{m} \binom{j + r - 1}{j} b_{m,j,k+r}
\left(\frac{s_{\overline{M}}}{1 - s_{\overline{M}}}\right)^j.$$ -/
theorem recurrenceLeftMoment_single_of_rowSum [Unique M] [DecidableEq M']
    (P_M : Matrix M M ℝ)
    (P_MM' : Matrix M M' ℝ) (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM' : Summable (fun n : ℕ ↦ ‖P_M' ^ n‖))
    (p s_M' : ℝ) (hp_mat : P_M default default = 1 - p) (hp1 : p ≠ 1)
    (hs_M' : ∀ i' : M', ∑ j' : M', P_M' i' j' = s_M') (hs_M'1 : s_M' ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    recurrenceLeftMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k m default default =
      ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
        (p / (1 - p)) ^ r * (1 - p) ^ k *
        ∑ j ∈ Finset.range (m + 1),
          (((j + r - 1).choose j : ℝ) * momentStirlingSecond m j ((k + r : ℕ) : ℝ) *
            (s_M' / (1 - s_M')) ^ j) := by
  classical
  have hrow_MM' : ∑ j' : M', P_MM' default j' = p := by
    have hr := hP.row_sum (Sum.inl default)
    simp only [blockTransitionMatrix_def, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Finset.univ_unique, Finset.sum_singleton, hp_mat] at hr
    linarith
  have hcol_M'M : ∀ j' : M', P_M'M j' default = 1 - s_M' := by
    intro j'
    have hr := hP.row_sum (Sum.inr j')
    simp only [blockTransitionMatrix_def, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Finset.univ_unique, Finset.sum_singleton, hs_M' j'] at hr
    linarith
  have hblock (s a : ℕ) :
      (P_MM' * P_M' ^ s * (oneSubInv hPM') ^ a * P_M'M) default default =
        p * s_M' ^ s * (1 - s_M')⁻¹ ^ a * (1 - s_M') := by
    calc (P_MM' * P_M' ^ s * (oneSubInv hPM') ^ a * P_M'M) default default
        = ∑ x' : M', (P_MM' * P_M' ^ s * (oneSubInv hPM') ^ a) default x' * P_M'M x' default := by
          rw [Matrix.mul_apply]
      _ = (∑ x' : M', (P_MM' * P_M' ^ s * (oneSubInv hPM') ^ a) default x') * (1 - s_M') := by
          simp_rw [hcol_M'M, ← Finset.sum_mul]
      _ = (∑ y' : M', (P_MM' * P_M' ^ s) default y' * (1 - s_M')⁻¹ ^ a) * (1 - s_M') := by
          congr 1
          simp_rw [Matrix.mul_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ ↦ ?_
          rw [← Finset.mul_sum,
            rowSum_oneSubInv P_M' (oneSubInv hPM') (one_sub_mul_oneSubInv hPM') s_M' hs_M' hs_M'1
              a y']
      _ = (∑ z' : M', P_MM' default z' * s_M' ^ s) * (1 - s_M')⁻¹ ^ a * (1 - s_M') := by
          congr 2
          rw [← Finset.sum_mul]
          congr 1
          simp_rw [Matrix.mul_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ ↦ ?_
          rw [← Finset.mul_sum, rowSum_pow P_M' s_M' hs_M' s z']
      _ = p * s_M' ^ s * (1 - s_M')⁻¹ ^ a * (1 - s_M') := by
          rw [← Finset.sum_mul, hrow_MM']
  have hQ_block (r s a : ℕ) :
      (P_MM' * (P_M'M * P_MM') ^ r * P_M' ^ s * (oneSubInv hPM') ^ a * P_M'M) default default =
        (p * (1 - s_M')) ^ r * (p * s_M' ^ s * (1 - s_M')⁻¹ ^ a * (1 - s_M')) := by
    induction r with
    | zero => simp [hblock s a]
    | succ r ih =>
      have hdecomp :
          P_MM' * (P_M'M * P_MM') ^ (r + 1) * P_M' ^ s * (oneSubInv hPM') ^ a * P_M'M =
            (P_MM' * P_M'M) *
              (P_MM' * (P_M'M * P_MM') ^ r * P_M' ^ s * (oneSubInv hPM') ^ a * P_M'M) := by
        rw [pow_succ']; simp only [Matrix.mul_assoc]
      rw [hdecomp, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, ih]
      have h0 : (P_MM' * P_M'M) default default = p * (1 - s_M') := by
        simpa using hblock 0 0
      rw [h0, pow_succ']
      ring
  have hmain := recurrenceLeftMoment_of_t4_step P_M P_MM' P_M'M P_M' hP hPM'
    (IsLeftCommutable.of_subsingleton P_M P_MM' P_M'M P_M') (fun r s t hr ↦ ?_) hk m
  · have hmat_entry := congrFun (congrFun hmain default) default
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hmat_entry
    rw [hmat_entry]
    conv_rhs => rw [Finset.sum_range_succ' _ k, add_comm]
    have hPM_pow (n : ℕ) : (P_M ^ n) default default = (1 - p) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, hp_mat, ih,
          pow_succ']
    have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
    have h1s : 1 - s_M' ≠ 0 := sub_ne_zero.mpr hs_M'1.symm
    congr 1
    · rw [show (P_M ^ k) default default = (1 - p) ^ k from hPM_pow k,
        Finset.sum_range_succ' (n := m)]
      simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one, add_zero,
        Nat.choose_self, momentStirlingSecond_zero_right]
      have hzero_tail : (∑ j ∈ Finset.range m,
            (((j + 1 - 1).choose (j + 1) : ℝ) *
              momentStirlingSecond m (j + 1) ((k : ℕ) : ℝ) *
                (s_M' / (1 - s_M')) ^ (j + 1))) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hch : (j + 1 - 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch]; simp
      rw [hzero_tail, zero_add]
      ring
    · have hIcc : Finset.Icc 1 k = Finset.image (· + 1) (Finset.range k) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
        · rintro ⟨hr1, hrk⟩; exact ⟨r - 1, by omega, by omega⟩
        · rintro ⟨r', hr', rfl⟩; omega
      rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, Finset.univ_unique,
        Finset.sum_singleton,
        show (P_M ^ (k - (r + 1))) default default = (1 - p) ^ (k - (r + 1)) from
          hPM_pow (k - (r + 1))]
      simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [← Matrix.mul_assoc]
      rw [Nat.add_sub_cancel, hQ_block r j (j + (r + 1))]
      have hp_pow : p ^ (r + 1) * (1 - p) ^ (k - (r + 1)) =
          (p / (1 - p)) ^ (r + 1) * (1 - p) ^ k := by
        have hle : r + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp ‹_›)
        rw [div_pow, div_mul_eq_mul_div, ← pow_sub_mul_pow (1 - p) hle, mul_div_assoc,
          mul_div_cancel_right₀ _ (pow_ne_zero _ h1p)]
      have hs_pow : s_M' ^ j * (1 - s_M')⁻¹ ^ (j + (r + 1)) * (1 - s_M') ^ (r + 1) =
          (s_M' / (1 - s_M')) ^ j := by
        rw [div_eq_mul_inv, mul_pow, pow_add, inv_pow, inv_pow]
        have hinv : ((1 - s_M') ^ (r + 1))⁻¹ * (1 - s_M') ^ (r + 1) = 1 :=
          inv_mul_cancel₀ (pow_ne_zero _ h1s)
        calc s_M' ^ j * (((1 - s_M') ^ j)⁻¹ * ((1 - s_M') ^ (r + 1))⁻¹) * (1 - s_M') ^ (r + 1)
            = s_M' ^ j * ((1 - s_M') ^ j)⁻¹ *
                (((1 - s_M') ^ (r + 1))⁻¹ * (1 - s_M') ^ (r + 1)) := by ring
          _ = s_M' ^ j * ((1 - s_M') ^ j)⁻¹ := by rw [hinv, mul_one]
      have hidx : j + (r + 1) - 1 = j + r := by omega
      rw [hidx]
      have hrearr : (k.choose (r + 1) : ℝ) *
            ((1 - p) ^ (k - (r + 1)) *
              (((j + r).choose j : ℝ) * momentStirlingSecond m j ((k + (r + 1) : ℕ) : ℝ) *
                ((p * (1 - s_M')) ^ r *
                  (p * s_M' ^ j * (1 - s_M')⁻¹ ^ (j + (r + 1)) * (1 - s_M'))))) =
          (k.choose (r + 1) : ℝ) * (p ^ (r + 1) * (1 - p) ^ (k - (r + 1))) *
            (((j + r).choose j : ℝ) * momentStirlingSecond m j ((k + (r + 1) : ℕ) : ℝ) *
              (s_M' ^ j * (1 - s_M')⁻¹ ^ (j + (r + 1)) * (1 - s_M') ^ (r + 1))) := by
        rw [mul_pow, pow_succ' p r, pow_succ' (1 - s_M') r]; ring
      rw [hrearr, hp_pow, hs_pow]
      ring
  · refine Matrix.ext fun i₁ i₂ ↦ ?_
    have h0t := hQ_block 0 t (t + 1)
    simp only [pow_zero, Matrix.mul_one] at h0t
    rw [Unique.eq_default i₁, Unique.eq_default i₂, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton, hQ_block (r - 1) s (s + r), h0t,
      hQ_block r (s + t) (s + t + r + 1)]
    have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
    have hexp : s + r + (t + 1) = s + t + r + 1 := by omega
    have hpow_r : (p * (1 - s_M')) ^ r = (p * (1 - s_M')) * (p * (1 - s_M')) ^ (r - 1) := by
      conv_lhs => rw [← hr1, pow_succ']
    rw [one_mul, pow_add s_M' s t, ← hexp, pow_add (1 - s_M')⁻¹ (s + r) (t + 1), hpow_r]
    ring

/-- Theorem 3.5c: if $|\overline{M}| = 1$ with $\mathbf{P}_{\overline{M}} = (0)$
and $\mathbf{P}_M \cdot \mathbf{e}_M = s_M \cdot \mathbf{e}_M$, then for $m \ge 0$ and $k \ge 1$,
$$M_m(\overline{\mathcal{R}}_k) = \sum_{j=0}^{m} \binom{j + k - 1}{j} b_{m,j,2k}
\left(\frac{s_M}{1 - s_M}\right)^j.$$ -/
theorem recurrenceRightMoment_single_of_rowSum [Unique M'] [DecidableEq M]
    (P_M : Matrix M M ℝ)
    (P_MM' : Matrix M M' ℝ) (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM : Summable (fun n : ℕ ↦ ‖P_M ^ n‖))
    (s_M : ℝ) (hp_mat : P_M' default default = 0)
    (hs_M : ∀ i : M, ∑ j : M, P_M i j = s_M) (hs_M1 : s_M ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    recurrenceRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k m default default =
      ∑ j ∈ Finset.range (m + 1),
        (((j + k - 1).choose j : ℝ) * momentStirlingSecond m j ((2 * k : ℕ) : ℝ) *
          (s_M / (1 - s_M)) ^ j) := by
  classical
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  have hswap : P.submatrix Sum.swap Sum.swap = blockTransitionMatrix P_M' P_M'M P_MM' P_M :=
    Matrix.fromBlocks_submatrix_sum_swap_sum_swap P_M P_MM' P_M'M P_M'
  have hswap_stoch : IsStochasticMatrix (P.submatrix Sum.swap Sum.swap) :=
    ⟨fun x y ↦ hP.nonneg _ _, fun x ↦ by
      simpa [Matrix.submatrix_apply, Fintype.sum_sum_type, add_comm] using hP.row_sum (Sum.swap x)⟩
  have hgen : ∀ (Q : Matrix (M' ⊕ M) (M' ⊕ M) ℝ) (hQ : IsStochasticMatrix Q),
      Q = blockTransitionMatrix P_M' P_M'M P_MM' P_M →
        recurrenceLeftMoment Q hQ k m default default =
          ∑ j ∈ Finset.range (m + 1),
            (((j + k - 1).choose j : ℝ) * momentStirlingSecond m j ((2 * k : ℕ) : ℝ) *
              (s_M / (1 - s_M)) ^ j) := by
    rintro _ hQ rfl
    have hrow_M'M : ∑ j : M, P_M'M default j = 1 := by
      have hr := hQ.row_sum (Sum.inl default)
      simp only [blockTransitionMatrix_def, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Finset.univ_unique, Finset.sum_singleton, hp_mat] at hr
      linarith
    have hcol_MM' : ∀ j : M, P_MM' j default = 1 - s_M := by
      intro j
      have hr := hQ.row_sum (Sum.inr j)
      simp only [blockTransitionMatrix_def, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Finset.univ_unique, Finset.sum_singleton, hs_M j] at hr
      linarith
    have hblock (s a : ℕ) :
        (P_M'M * P_M ^ s * (oneSubInv hPM) ^ a * P_MM') default default =
          s_M ^ s * (1 - s_M)⁻¹ ^ a * (1 - s_M) := by
      calc (P_M'M * P_M ^ s * (oneSubInv hPM) ^ a * P_MM') default default
          = ∑ x : M, (P_M'M * P_M ^ s * (oneSubInv hPM) ^ a) default x * P_MM' x default := by
            rw [Matrix.mul_apply]
        _ = (∑ x : M, (P_M'M * P_M ^ s * (oneSubInv hPM) ^ a) default x) * (1 - s_M) := by
            simp_rw [hcol_MM', ← Finset.sum_mul]
        _ = (∑ y : M, (P_M'M * P_M ^ s) default y * (1 - s_M)⁻¹ ^ a) * (1 - s_M) := by
            congr 1; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← Finset.mul_sum,
              rowSum_oneSubInv P_M (oneSubInv hPM) (one_sub_mul_oneSubInv hPM) s_M hs_M hs_M1 a y]
        _ = (∑ z : M, P_M'M default z * s_M ^ s) * (1 - s_M)⁻¹ ^ a * (1 - s_M) := by
            congr 2; rw [← Finset.sum_mul]; congr 1
            simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [← Finset.mul_sum, rowSum_pow P_M s_M hs_M s z]
        _ = s_M ^ s * (1 - s_M)⁻¹ ^ a * (1 - s_M) := by
            rw [← Finset.sum_mul, hrow_M'M, one_mul]
    have hQ_block (r s a : ℕ) :
        (P_M'M * (P_MM' * P_M'M) ^ r * P_M ^ s * (oneSubInv hPM) ^ a * P_MM') default default =
          (1 - s_M) ^ r * (s_M ^ s * (1 - s_M)⁻¹ ^ a * (1 - s_M)) := by
      induction r with
      | zero => simp [hblock s a]
      | succ r ih =>
        have hdecomp :
            P_M'M * (P_MM' * P_M'M) ^ (r + 1) * P_M ^ s * (oneSubInv hPM) ^ a * P_MM' =
              (P_M'M * P_MM') *
                (P_M'M * (P_MM' * P_M'M) ^ r * P_M ^ s * (oneSubInv hPM) ^ a * P_MM') := by
          rw [pow_succ']; simp only [Matrix.mul_assoc]
        rw [hdecomp, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, ih]
        have h0 : (P_M'M * P_MM') default default = 1 - s_M := by simpa using hblock 0 0
        rw [h0, pow_succ']; ring
    have hmain := recurrenceLeftMoment_of_t4_step P_M' P_M'M P_MM' P_M hQ hPM
      (IsLeftCommutable.of_subsingleton P_M' P_M'M P_MM' P_M) (fun r s t hr ↦ ?_) hk m
    · have hmat_entry := congrFun (congrFun hmain default) default
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hmat_entry
      have hPM'_pow (n : ℕ) : (P_M' ^ n) default default = if n = 0 then 1 else 0 := by
        cases n with
        | zero => simp
        | succ n =>
          rw [pow_succ', Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, hp_mat,
            zero_mul, ite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.succ_ne_zero n)]
      have h1s : 1 - s_M ≠ 0 := sub_ne_zero.mpr hs_M1.symm
      rw [hmat_entry, hPM'_pow k, ite_eq_right_iff.mpr fun h' ↦ absurd h' (by omega : k ≠ 0),
        mul_zero, zero_add]
      have hIcc_k : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hIcc_k, Finset.sum_insert (by simp)]
      have hzero_lt : (∑ r ∈ Finset.Ico 1 k, (k.choose r : ℝ) *
            (P_M' ^ (k - r) * P_M'M * (P_MM' * P_M'M) ^ (r - 1) *
              ∑ j ∈ Finset.range (m + 1),
                (((j + r - 1).choose j : ℝ) * momentStirlingSecond m j ((k + r : ℕ) : ℝ)) •
                  (P_M ^ j * (oneSubInv hPM) ^ (j + r) * P_MM')) default default) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrk : r < k := (Finset.mem_Ico.mp hr).2
        simp only [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_unique, hPM'_pow (k - r),
          ite_eq_right_iff.mpr fun h' ↦ absurd h' (by omega : k - r ≠ 0), zero_mul,
          Finset.sum_const_zero, mul_zero]
      rw [hzero_lt, add_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
        Matrix.one_mul, Matrix.mul_sum, Matrix.sum_apply]
      simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← Matrix.mul_assoc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hQ_block (k - 1) j (j + k)]
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have hs_pow : s_M ^ j * (1 - s_M)⁻¹ ^ (j + k) * (1 - s_M) ^ k =
          (s_M / (1 - s_M)) ^ j := by
        rw [div_eq_mul_inv, mul_pow, pow_add, inv_pow, inv_pow]
        have hinv : ((1 - s_M) ^ k)⁻¹ * (1 - s_M) ^ k = 1 := inv_mul_cancel₀ (pow_ne_zero _ h1s)
        calc s_M ^ j * (((1 - s_M) ^ j)⁻¹ * ((1 - s_M) ^ k)⁻¹) * (1 - s_M) ^ k
            = s_M ^ j * ((1 - s_M) ^ j)⁻¹ * (((1 - s_M) ^ k)⁻¹ * (1 - s_M) ^ k) := by ring
          _ = s_M ^ j * ((1 - s_M) ^ j)⁻¹ := by rw [hinv, mul_one]
      have h2k : k + k = 2 * k := by omega
      rw [h2k]
      calc (((j + k - 1).choose j : ℝ) * momentStirlingSecond m j ((2 * k : ℕ) : ℝ)) *
            ((1 - s_M) ^ (k - 1) * (s_M ^ j * (1 - s_M)⁻¹ ^ (j + k) * (1 - s_M)))
          = ((j + k - 1).choose j : ℝ) * momentStirlingSecond m j ((2 * k : ℕ) : ℝ) *
              (s_M ^ j * (1 - s_M)⁻¹ ^ (j + k) * (1 - s_M) ^ k) := by
            have hp : (1 - s_M) ^ (k - 1) * (1 - s_M) = (1 - s_M) ^ k := by
              conv_rhs => rw [← hk1, pow_succ]
            calc (((j + k - 1).choose j : ℝ) * momentStirlingSecond m j ((2 * k : ℕ) : ℝ)) *
                  ((1 - s_M) ^ (k - 1) * (s_M ^ j * (1 - s_M)⁻¹ ^ (j + k) * (1 - s_M)))
                = ((j + k - 1).choose j : ℝ) * momentStirlingSecond m j ((2 * k : ℕ) : ℝ) *
                    (s_M ^ j * (1 - s_M)⁻¹ ^ (j + k) * ((1 - s_M) ^ (k - 1) * (1 - s_M))) := by
                  ring
              _ = ((j + k - 1).choose j : ℝ) * momentStirlingSecond m j ((2 * k : ℕ) : ℝ) *
                    (s_M ^ j * (1 - s_M)⁻¹ ^ (j + k) * (1 - s_M) ^ k) := by rw [hp]
        _ = ((j + k - 1).choose j : ℝ) * momentStirlingSecond m j ((2 * k : ℕ) : ℝ) *
              (s_M / (1 - s_M)) ^ j := by rw [hs_pow]
    · refine Matrix.ext fun i₁ i₂ ↦ ?_
      have h0t := hQ_block 0 t (t + 1)
      simp only [pow_zero, Matrix.mul_one] at h0t
      rw [Unique.eq_default i₁, Unique.eq_default i₂, Matrix.mul_apply, Finset.univ_unique,
        Finset.sum_singleton, hQ_block (r - 1) s (s + r), h0t,
        hQ_block r (s + t) (s + t + r + 1)]
      have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
      have hexp : s + r + (t + 1) = s + t + r + 1 := by omega
      have hpow_r : (1 - s_M) ^ r = (1 - s_M) * (1 - s_M) ^ (r - 1) := by
        conv_lhs => rw [← hr1, pow_succ']
      rw [one_mul, pow_add s_M s t, ← hexp, pow_add (1 - s_M)⁻¹ (s + r) (t + 1), hpow_r]
      ring
  exact hgen (P.submatrix Sum.swap Sum.swap) hswap_stoch hswap

end CommutableClosedForms

end Papers.arxiv_2206_08837
