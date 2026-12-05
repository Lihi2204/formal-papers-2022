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
public import Papers.arxiv_2206_08837.MarkovCommutable

/-!
# Closed-Form Multi-Step First-Passage Moments (Theorem 3.6)

Closed-form expressions for $M_m(\mathcal{N}_k)$ under $M$- and $\overline{M}$-commutability
and row-sum specializations, including phase-type ($|\overline{M}| = 1$), alternating negative
binomial ($|M| = |\overline{M}| = 1$), and negative binomial ($p = q$) distributions
(Ludwig Frank, *Moment Generating Stirling Numbers and Applications*, `arXiv:2206.08837`,
Section 3, Theorem 3.6, lines 764--859).

## Main declarations

- `passageRightMoment_of_commutable`: Theorem 3.6a.
- `passageRightMoment_single_of_rowSum`: Theorem 3.6b.
- `passageRightMoment_twoState`: Theorem 3.6c.
- `passageRightMoment_negBinomial`: Theorem 3.6d.

## Source correspondence

Source file: `main.tex`, Section 3 (lines 764--859):

- Theorem 3.6a (`\label{n3_25}`, lines 767--773): `passageRightMoment_of_commutable`.
- Theorem 3.6b (`\label{n3_26}`, lines 774--782): `passageRightMoment_single_of_rowSum`.
- Theorem 3.6c (`\label{n3_27}`, lines 783--788): `passageRightMoment_twoState`.
- Theorem 3.6d (`\label{n3_28}`, lines 789--791): `passageRightMoment_negBinomial`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08837

open scoped Finset Matrix.Norms.Operator
open ProbabilityTheory Matrix

section PassageClosedForms

variable {M M' : Type*} [Fintype M] [Fintype M']

private lemma sum_range_choose_add_right {s : ℕ} (hs : 1 ≤ s) (l : ℕ) :
    (∑ r ∈ Finset.range (l + 1), (l - r + s - 1).choose (l - r)) = (l + s).choose l := by
  rw [← Finset.sum_range_reflect (fun r ↦ (l - r + s - 1).choose (l - r)) (l + 1)]
  have hrefl : (∑ r ∈ Finset.range (l + 1),
        (l - (l + 1 - 1 - r) + s - 1).choose (l - (l + 1 - 1 - r))) =
      ∑ r ∈ Finset.range (l + 1), (r + s - 1).choose r := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrl : r ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [Nat.add_sub_cancel]
    rw [Nat.sub_sub_self hrl]
  rw [hrefl]
  clear hrefl
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : l + 1 + s - 1 = l + s := by omega
    have h2 : l + 1 + s = (l + s) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ]

private lemma rowSum_pow_right {N : Type*} [Fintype N] [DecidableEq N] (A : Matrix N N ℝ) (s : ℝ)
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

private lemma rowSum_oneSubInv_right {N : Type*} [Fintype N] [DecidableEq N]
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
  exact rowSum_pow_right U (1 - s)⁻¹ h1 n i

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedSpace Matrix.linftyOpIsBoundedSMul

private lemma passage_step_commutable [DecidableEq M] [DecidableEq M']
    (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hPM : Summable (fun n : ℕ ↦ ‖P_M ^ n‖))
    (hleft : IsLeftCommutable P_M P_MM' P_M'M P_M')
    (r i s a b : ℕ) (hs : 1 ≤ s) :
    P_M ^ r * (oneSubInv hPM) ^ a * P_MM' *
      (P_M' ^ b * P_M'M * (P_MM' * P_M'M) ^ (s - 1) * P_M ^ i * (oneSubInv hPM) ^ (i + s) * P_MM') =
      P_M ^ (r + i) * (oneSubInv hPM) ^ (a + i + s) * P_MM' * P_M' ^ b *
        (P_M'M * P_MM') ^ s := by
  let U := oneSubInv hPM
  let Qbar := P_MM' * P_M'M
  have hB_commP (k : ℕ) : (P_MM' * P_M' ^ k * P_M'M) * P_M = P_M * (P_MM' * P_M' ^ k * P_M'M) := by
    simpa [pow_one, Matrix.mul_assoc] using hleft 1 k
  have hB_comm1P (k : ℕ) :
      (P_MM' * P_M' ^ k * P_M'M) * (1 - P_M) = (1 - P_M) * (P_MM' * P_M' ^ k * P_M'M) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hB_commP k]
  have hB_commU (k : ℕ) : (P_MM' * P_M' ^ k * P_M'M) * U = U * (P_MM' * P_M' ^ k * P_M'M) := by
    let B := P_MM' * P_M' ^ k * P_M'M
    calc B * U = (U * (1 - P_M)) * (B * U) := by rw [oneSubInv_mul_one_sub hPM, Matrix.one_mul]
      _ = U * (((1 - P_M) * B) * U) := by simp only [Matrix.mul_assoc]
      _ = U * ((B * (1 - P_M)) * U) := by rw [← hB_comm1P k]
      _ = U * (B * ((1 - P_M) * U)) := by simp only [Matrix.mul_assoc]
      _ = U * B := by rw [one_sub_mul_oneSubInv hPM, Matrix.mul_one]
  have hB_comm (k c d : ℕ) :
      (P_MM' * P_M' ^ k * P_M'M) * P_M ^ c * U ^ d =
        P_M ^ c * U ^ d * (P_MM' * P_M' ^ k * P_M'M) := by
    have hc : (P_MM' * P_M' ^ k * P_M'M) * P_M ^ c = P_M ^ c * (P_MM' * P_M' ^ k * P_M'M) := by
      simpa [Matrix.mul_assoc] using hleft c k
    have hd : (P_MM' * P_M' ^ k * P_M'M) * U ^ d = U ^ d * (P_MM' * P_M' ^ k * P_M'M) :=
      Commute.pow_right (hB_commU k) d
    calc (P_MM' * P_M' ^ k * P_M'M) * P_M ^ c * U ^ d
        = P_M ^ c * ((P_MM' * P_M' ^ k * P_M'M) * U ^ d) := by rw [hc]; simp only [Matrix.mul_assoc]
      _ = P_M ^ c * U ^ d * (P_MM' * P_M' ^ k * P_M'M) := by rw [hd]; simp only [Matrix.mul_assoc]
  have hQbar_comm (c d : ℕ) : Qbar * P_M ^ c * U ^ d = P_M ^ c * U ^ d * Qbar := by
    simpa [Qbar, pow_zero, Matrix.mul_one, Matrix.mul_assoc] using hB_comm 0 c d
  have hQbar_pow_comm (t c d : ℕ) : Qbar ^ t * P_M ^ c * U ^ d = P_M ^ c * U ^ d * Qbar ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
      calc Qbar ^ (t + 1) * P_M ^ c * U ^ d
          = Qbar ^ t * (Qbar * P_M ^ c * U ^ d) := by rw [pow_succ]; simp only [Matrix.mul_assoc]
        _ = Qbar ^ t * (P_M ^ c * U ^ d * Qbar) := by rw [hQbar_comm]
        _ = (Qbar ^ t * P_M ^ c * U ^ d) * Qbar := by simp only [Matrix.mul_assoc]
        _ = P_M ^ c * U ^ d * Qbar ^ (t + 1) := by rw [ih, pow_succ]; simp only [Matrix.mul_assoc]
  have hU_pow : U ^ a * P_M ^ i = P_M ^ i * U ^ a :=
    Commute.pow_pow (commute_oneSubInv hPM).symm a i
  have hreassoc : ∀ t : ℕ,
      (P_MM' * P_M' ^ b * P_M'M) * Qbar ^ t * P_MM' =
        P_MM' * P_M' ^ b * (P_M'M * P_MM') ^ (t + 1) := by
    intro t
    induction t with
    | zero => simp [pow_one, Matrix.mul_assoc]
    | succ t ih =>
      calc (P_MM' * P_M' ^ b * P_M'M) * Qbar ^ (t + 1) * P_MM'
          = ((P_MM' * P_M' ^ b * P_M'M) * Qbar ^ t * P_MM') * (P_M'M * P_MM') := by
            rw [pow_succ]; simp only [Qbar, Matrix.mul_assoc]
        _ = P_MM' * P_M' ^ b * (P_M'M * P_MM') ^ (t + 1 + 1) := by
            rw [ih]; simp only [Matrix.mul_assoc]
            conv_rhs => rw [pow_succ]
  have hs1 : s - 1 + 1 = s := Nat.sub_add_cancel hs
  calc P_M ^ r * U ^ a * P_MM' *
        (P_M' ^ b * P_M'M * Qbar ^ (s - 1) * P_M ^ i * U ^ (i + s) * P_MM')
      = P_M ^ r * U ^ a * ((P_MM' * P_M' ^ b * P_M'M) * Qbar ^ (s - 1) * P_M ^ i * U ^ (i + s)) *
          P_MM' := by simp only [Matrix.mul_assoc]
    _ = P_M ^ r * U ^ a * ((P_MM' * P_M' ^ b * P_M'M) *
          (Qbar ^ (s - 1) * P_M ^ i * U ^ (i + s))) * P_MM' := by simp only [Matrix.mul_assoc]
    _ = P_M ^ r * U ^ a * (((P_MM' * P_M' ^ b * P_M'M) * P_M ^ i * U ^ (i + s)) *
          Qbar ^ (s - 1)) * P_MM' := by rw [hQbar_pow_comm]; simp only [Matrix.mul_assoc]
    _ = P_M ^ r * (U ^ a * P_M ^ i) * U ^ (i + s) *
          ((P_MM' * P_M' ^ b * P_M'M) * Qbar ^ (s - 1) * P_MM') := by
        rw [hB_comm b]; simp only [Matrix.mul_assoc]
    _ = (P_M ^ r * P_M ^ i) * (U ^ a * U ^ (i + s)) *
          (P_MM' * P_M' ^ b * (P_M'M * P_MM') ^ (s - 1 + 1)) := by
        rw [hU_pow, hreassoc]; simp only [Matrix.mul_assoc]
    _ = P_M ^ (r + i) * U ^ (a + i + s) * P_MM' * P_M' ^ b * (P_M'M * P_MM') ^ s := by
        rw [← pow_add, ← pow_add, hs1, Nat.add_assoc a i s]; simp only [Matrix.mul_assoc]

omit [Fintype M] [Fintype M'] in
private lemma blockTransitionMatrix_submatrix_swap
    (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ) :
    (blockTransitionMatrix P_M P_MM' P_M'M P_M').submatrix Sum.swap Sum.swap =
      blockTransitionMatrix P_M' P_M'M P_MM' P_M :=
  Matrix.fromBlocks_submatrix_sum_swap_sum_swap P_M P_MM' P_M'M P_M'

private lemma isStochasticMatrix_submatrix_swap
    {P : Matrix (M ⊕ M') (M ⊕ M') ℝ} (hP : IsStochasticMatrix P) :
    IsStochasticMatrix (P.submatrix Sum.swap Sum.swap) :=
  ⟨fun x y ↦ hP.nonneg _ _, fun x ↦ by
    simpa [Matrix.submatrix_apply, Fintype.sum_sum_type, add_comm] using hP.row_sum (Sum.swap x)⟩

private lemma sum_triangle_reindex {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f g : ℕ → ℕ → α) (hfg : ∀ l r, r ≤ l → f r (l - r) = g l r) :
    (∑ r ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1 - r), f r i) =
      ∑ l ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (l + 1), g l r := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (s := (Finset.range (m + 1)).sigma fun r ↦ Finset.range (m + 1 - r))
    (t := (Finset.range (m + 1)).sigma fun l ↦ Finset.range (l + 1))
    (fun p ↦ ⟨p.1 + p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1 - q.2⟩)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
  · ext <;> simp
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq
    ext <;> simp; omega
  · exact (hfg (p.1 + p.2) p.1 (Nat.le_add_right _ _)).symm ▸ by simp

private lemma sum_range_extend_of_lt {α : Type*} [AddCommMonoid α] {a b : ℕ} (hab : a ≤ b)
    (f : ℕ → α) (hf : ∀ r, a < r → f r = 0) :
    (∑ r ∈ Finset.range (a + 1), f r) = ∑ r ∈ Finset.range (b + 1), f r := by
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hab)) fun r _ hr_not ↦ ?_
  have hlt : a < r := by simp only [Finset.mem_range, not_lt] at hr_not; omega
  exact hf r hlt

/-- Theorem 3.6a: if $\mathbf{P}$ is $M$- and $\overline{M}$-commutable
and $\mathbf{Q} = \mathbf{P}_{\overline{M}M} \cdot \mathbf{P}_{M\overline{M}}$, then for
$m \ge 0$ and $k \ge 1$,
$$M_m(\mathcal{N}_k) = \sum_{r=0}^{k-1} \binom{k-1}{r} \sum_{j=0}^{m} b_{m,j,k+r}
\binom{j+r}{j} \mathbf{P}_M^j (\mathbf{I} - \mathbf{P}_M)^{-(j+r+1)}
\mathbf{P}_{M\overline{M}} \mathbf{P}_{\overline{M}}^{k-1-r} \mathbf{Q}^r.$$ -/
theorem passageRightMoment_of_commutable [DecidableEq M] [DecidableEq M']
    (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM : Summable (fun n : ℕ ↦ ‖P_M ^ n‖))
    (hleft : IsLeftCommutable P_M P_MM' P_M'M P_M')
    (hright : IsRightCommutable P_M P_MM' P_M'M P_M')
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    passageRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k m =
      ∑ r ∈ Finset.range k, ((k - 1).choose r : ℝ) •
        ∑ j ∈ Finset.range (m + 1),
          (momentStirlingSecond m j ((k + r : ℕ) : ℝ) * ((j + r).choose j : ℝ)) •
            (P_M ^ j * (oneSubInv hPM) ^ (j + r + 1) * P_MM' *
              P_M' ^ (k - 1 - r) * (P_M'M * P_MM') ^ r) := by
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  let U := oneSubInv hPM
  let Q := P_M'M * P_MM'
  let Qbar := P_MM' * P_M'M
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction d generalizing m with
  | zero =>
    rw [passageRightMoment_one P_M P_MM' P_M'M P_M' hP hPM m]
    simp only [zero_add, Nat.sub_self, Finset.range_one, Finset.sum_singleton,
      Nat.cast_one, one_smul, add_zero, Nat.choose_self, mul_one,
      pow_zero, Matrix.mul_one]
  | succ d _ =>
    let k := d + 1
    have hk1 : 1 ≤ k := by omega
    rw [passageRightMoment_add_one P_M P_MM' P_M'M P_M' hP hPM hk1 m]
    have hswap := blockTransitionMatrix_submatrix_swap P_M P_MM' P_M'M P_M'
    have hswap_stoch := isStochasticMatrix_submatrix_swap hP
    have hrec_right (j : ℕ) :
        recurrenceRightMoment P hP k j =
          (k : ℝ) ^ j • P_M' ^ k +
            ∑ s ∈ Finset.Icc 1 k, (k.choose s : ℝ) •
              (P_M' ^ (k - s) * P_M'M * Qbar ^ (s - 1) *
                ∑ i ∈ Finset.range (j + 1),
                  (((i + s - 1).choose i : ℝ) * momentStirlingSecond j i ((k + s : ℕ) : ℝ)) •
                    (P_M ^ i * U ^ (i + s) * P_MM')) := by
      have hgen : ∀ (R : Matrix (M' ⊕ M) (M' ⊕ M) ℝ) (hR : IsStochasticMatrix R),
          R = blockTransitionMatrix P_M' P_M'M P_MM' P_M →
            recurrenceLeftMoment R hR k j =
              (k : ℝ) ^ j • P_M' ^ k +
                ∑ s ∈ Finset.Icc 1 k, (k.choose s : ℝ) •
                  (P_M' ^ (k - s) * P_M'M * Qbar ^ (s - 1) *
                    ∑ i ∈ Finset.range (j + 1),
                      (((i + s - 1).choose i : ℝ) * momentStirlingSecond j i ((k + s : ℕ) : ℝ)) •
                        (P_M ^ i * U ^ (i + s) * P_MM')) := by
        rintro _ hR rfl
        exact recurrenceLeftMoment_of_commutable P_M' P_M'M P_MM' P_M hR hPM
          (fun a b ↦ hright a b) (fun a b ↦ hleft a b) hk1 j
      exact hgen (P.submatrix Sum.swap Sum.swap) hswap_stoch hswap
    have hsplit : ∀ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) • (passageRightMoment P hP 1 (m - j) * recurrenceRightMoment P hP k j) =
          (∑ r ∈ Finset.range (m - j + 1),
            ((m.choose j : ℝ) * (k : ℝ) ^ j * momentStirlingSecond (m - j) r (1 : ℝ)) •
              (P_M ^ r * U ^ (r + 1) * P_MM' * P_M' ^ k)) +
          ∑ s ∈ Finset.Icc 1 k, (k.choose s : ℝ) •
            ∑ r ∈ Finset.range (m - j + 1), ∑ i ∈ Finset.range (j + 1),
              ((m.choose j : ℝ) * momentStirlingSecond (m - j) r (1 : ℝ) *
                ((i + s - 1).choose i : ℝ) * momentStirlingSecond j i ((k + s : ℕ) : ℝ)) •
                (P_M ^ r * U ^ (r + 1) * P_MM' *
                  (P_M' ^ (k - s) * P_M'M * Qbar ^ (s - 1) * P_M ^ i * U ^ (i + s) * P_MM')) := by
      intro j _
      rw [passageRightMoment_one P_M P_MM' P_M'M P_M' hP hPM (m - j), hrec_right j,
        Matrix.mul_add, smul_add]
      congr 1
      · rw [Matrix.mul_smul, Matrix.sum_mul, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.smul_mul, smul_smul, smul_smul]
      · simp only [Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.sum_mul, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.smul_mul, smul_smul, U, Qbar, Matrix.mul_assoc]
        ring_nf
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hT1 : (∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m - j + 1),
          ((m.choose j : ℝ) * (k : ℝ) ^ j * momentStirlingSecond (m - j) r (1 : ℝ)) •
            (P_M ^ r * U ^ (r + 1) * P_MM' * P_M' ^ k)) =
        ∑ r ∈ Finset.range (m + 1),
          momentStirlingSecond m r ((k + 1 : ℕ) : ℝ) •
            (P_M ^ r * U ^ (r + 1) * P_MM' * P_M' ^ k) := by
      have hext : ∀ j ∈ Finset.range (m + 1),
          (∑ r ∈ Finset.range (m - j + 1),
            ((m.choose j : ℝ) * (k : ℝ) ^ j * momentStirlingSecond (m - j) r (1 : ℝ)) •
              (P_M ^ r * U ^ (r + 1) * P_MM' * P_M' ^ k)) =
          ∑ r ∈ Finset.range (m + 1),
            ((m.choose j : ℝ) * (k : ℝ) ^ j * momentStirlingSecond (m - j) r (1 : ℝ)) •
              (P_M ^ r * U ^ (r + 1) * P_MM' * P_M' ^ k) := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine Finset.sum_subset (Finset.range_mono (by omega : m - j + 1 ≤ m + 1))
          fun r _ hr_not ↦ ?_
        have hlt : m - j < r := by simp only [Finset.mem_range, not_lt] at hr_not; omega
        rw [momentStirlingSecond_eq_zero_of_lt hlt, mul_zero, zero_smul]
      rw [Finset.sum_congr rfl hext, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      rw [← Finset.sum_range_reflect (fun j ↦ (m.choose j : ℝ) * (k : ℝ) ^ j *
        momentStirlingSecond (m - j) r (1 : ℝ)) (m + 1)]
      have hrefl : (∑ j ∈ Finset.range (m + 1),
            (m.choose (m + 1 - 1 - j) : ℝ) * (k : ℝ) ^ (m + 1 - 1 - j) *
              momentStirlingSecond (m - (m + 1 - 1 - j)) r (1 : ℝ)) =
          ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * (k : ℝ) ^ (m - j) * momentStirlingSecond j r (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [Nat.add_sub_cancel]
        rw [Nat.choose_symm hjm, Nat.sub_sub_self hjm]
      have hparam : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hrefl, ← momentStirlingSecond_add_param m r (k : ℝ) (1 : ℝ), hparam]
    have hT2 : (∑ j ∈ Finset.range (m + 1), ∑ s ∈ Finset.Icc 1 k, (k.choose s : ℝ) •
          ∑ r ∈ Finset.range (m - j + 1), ∑ i ∈ Finset.range (j + 1),
            ((m.choose j : ℝ) * momentStirlingSecond (m - j) r (1 : ℝ) *
              ((i + s - 1).choose i : ℝ) * momentStirlingSecond j i ((k + s : ℕ) : ℝ)) •
              (P_M ^ r * U ^ (r + 1) * P_MM' *
                (P_M' ^ (k - s) * P_M'M * Qbar ^ (s - 1) * P_M ^ i * U ^ (i + s) * P_MM'))) =
        ∑ s ∈ Finset.Icc 1 k, (k.choose s : ℝ) •
          ∑ l ∈ Finset.range (m + 1),
            (momentStirlingSecond m l ((k + 1 + s : ℕ) : ℝ) * ((l + s).choose l : ℝ)) •
              (P_M ^ l * U ^ (l + s + 1) * P_MM' * P_M' ^ (k - s) * Q ^ s) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_pos : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      rw [← Finset.smul_sum]
      congr 1
      have hterm_eq : ∀ j ∈ Finset.range (m + 1),
          (∑ r ∈ Finset.range (m - j + 1), ∑ i ∈ Finset.range (j + 1),
            ((m.choose j : ℝ) * momentStirlingSecond (m - j) r (1 : ℝ) *
              ((i + s - 1).choose i : ℝ) * momentStirlingSecond j i ((k + s : ℕ) : ℝ)) •
              (P_M ^ r * U ^ (r + 1) * P_MM' *
                (P_M' ^ (k - s) * P_M'M * Qbar ^ (s - 1) * P_M ^ i * U ^ (i + s) * P_MM'))) =
          ∑ l ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (l + 1),
            ((m.choose j : ℝ) * momentStirlingSecond (m - j) r (1 : ℝ) *
              ((l - r + s - 1).choose (l - r) : ℝ) *
              momentStirlingSecond j (l - r) ((k + s : ℕ) : ℝ)) •
              (P_M ^ l * U ^ (l + s + 1) * P_MM' * P_M' ^ (k - s) * Q ^ s) := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hext_r : (∑ r ∈ Finset.range (m - j + 1), ∑ i ∈ Finset.range (j + 1),
              ((m.choose j : ℝ) * momentStirlingSecond (m - j) r (1 : ℝ) *
                ((i + s - 1).choose i : ℝ) * momentStirlingSecond j i ((k + s : ℕ) : ℝ)) •
                (P_M ^ r * U ^ (r + 1) * P_MM' *
                  (P_M' ^ (k - s) * P_M'M * Qbar ^ (s - 1) * P_M ^ i * U ^ (i + s) * P_MM'))) =
            ∑ r ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1 - r),
              ((m.choose j : ℝ) * momentStirlingSecond (m - j) r (1 : ℝ) *
                ((i + s - 1).choose i : ℝ) * momentStirlingSecond j i ((k + s : ℕ) : ℝ)) •
                (P_M ^ (r + i) * U ^ (r + i + s + 1) * P_MM' * P_M' ^ (k - s) * Q ^ s) := by
          have hinner_i : ∀ r ∈ Finset.range (m - j + 1),
              (∑ i ∈ Finset.range (j + 1),
                ((m.choose j : ℝ) * momentStirlingSecond (m - j) r (1 : ℝ) *
                  ((i + s - 1).choose i : ℝ) * momentStirlingSecond j i ((k + s : ℕ) : ℝ)) •
                  (P_M ^ r * U ^ (r + 1) * P_MM' *
                    (P_M' ^ (k - s) * P_M'M * Qbar ^ (s - 1) * P_M ^ i * U ^ (i + s) * P_MM'))) =
              ∑ i ∈ Finset.range (m + 1 - r),
                ((m.choose j : ℝ) * momentStirlingSecond (m - j) r (1 : ℝ) *
                  ((i + s - 1).choose i : ℝ) * momentStirlingSecond j i ((k + s : ℕ) : ℝ)) •
                  (P_M ^ (r + i) * U ^ (r + i + s + 1) * P_MM' * P_M' ^ (k - s) * Q ^ s) := by
            intro r hr
            have hrmj : r ≤ m - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hmat : ∀ i : ℕ,
                P_M ^ r * U ^ (r + 1) * P_MM' *
                  (P_M' ^ (k - s) * P_M'M * Qbar ^ (s - 1) * P_M ^ i * U ^ (i + s) * P_MM') =
                P_M ^ (r + i) * U ^ (r + i + s + 1) * P_MM' * P_M' ^ (k - s) * Q ^ s := by
              intro i
              have hexp : r + 1 + i + s = r + i + s + 1 := by omega
              simpa [U, Q, Qbar, hexp] using
                passage_step_commutable P_M P_MM' P_M'M P_M' hPM hleft r i s (r + 1) (k - s) hs_pos
            simp_rw [hmat]
            refine Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ m + 1 - r))
              fun i _ hi_not ↦ ?_
            have hlt : j < i := by simp only [Finset.mem_range, not_lt] at hi_not; omega
            rw [momentStirlingSecond_eq_zero_of_lt hlt, mul_zero, zero_smul]
          rw [Finset.sum_congr rfl hinner_i]
          exact sum_range_extend_of_lt (by omega : m - j ≤ m) _ fun r hr ↦ by
            simp [momentStirlingSecond_eq_zero_of_lt hr]
        rw [hext_r]
        refine sum_triangle_reindex m _ _ fun l r hrl ↦ ?_
        rw [Nat.add_sub_of_le hrl]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]
      congr 1
      have hinner_r : ∀ r ∈ Finset.range (l + 1),
          (∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * momentStirlingSecond (m - j) r (1 : ℝ) *
              ((l - r + s - 1).choose (l - r) : ℝ) *
              momentStirlingSecond j (l - r) ((k + s : ℕ) : ℝ)) =
          ((l - r + s - 1).choose (l - r) : ℝ) *
            momentStirlingSecond m l ((k + 1 + s : ℕ) : ℝ) := by
        intro r hr
        have hrl : r ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [← Finset.sum_range_reflect (fun j ↦
          (m.choose j : ℝ) * momentStirlingSecond (m - j) r (1 : ℝ) *
            ((l - r + s - 1).choose (l - r) : ℝ) *
            momentStirlingSecond j (l - r) ((k + s : ℕ) : ℝ)) (m + 1)]
        have hrefl : (∑ j ∈ Finset.range (m + 1),
              (m.choose (m + 1 - 1 - j) : ℝ) *
                momentStirlingSecond (m - (m + 1 - 1 - j)) r (1 : ℝ) *
                ((l - r + s - 1).choose (l - r) : ℝ) *
                momentStirlingSecond (m + 1 - 1 - j) (l - r) ((k + s : ℕ) : ℝ)) =
            ((l - r + s - 1).choose (l - r) : ℝ) *
              ∑ j ∈ Finset.range (m + 1),
                (m.choose j : ℝ) * momentStirlingSecond j r (1 : ℝ) *
                  momentStirlingSecond (m - j) (l - r) ((k + s : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp only [Nat.add_sub_cancel]
          rw [Nat.choose_symm hjm, Nat.sub_sub_self hjm]
          ring
        rw [hrefl, ← momentStirlingSecond_add_add m r (l - r) (1 : ℝ) ((k + s : ℕ) : ℝ)]
        have hparam : (1 : ℝ) + ((k + s : ℕ) : ℝ) = ((k + 1 + s : ℕ) : ℝ) := by push_cast; ring
        rw [hparam, Nat.add_sub_of_le hrl]
      have hch_r : (∑ r ∈ Finset.range (l + 1),
            ((l - r + s - 1).choose (l - r) : ℝ)) = ((l + s).choose l : ℝ) := by
        exact_mod_cast sum_range_choose_add_right hs_pos l
      rw [Finset.sum_congr rfl hinner_r, ← Finset.sum_mul, mul_comm, hch_r]
    rw [hT1, hT2, Nat.add_sub_cancel]
    conv_rhs => rw [Finset.sum_range_succ' _ k, add_comm]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, add_zero, Nat.choose_self, mul_one,
      Nat.sub_zero, pow_zero, Matrix.mul_one]
    congr 1
    have hIcc : Finset.Icc 1 k = Finset.image (· + 1) (Finset.range k) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
      · rintro ⟨hs1, hsk⟩; exact ⟨s - 1, by omega, by omega⟩
      · rintro ⟨s', hs', rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ by omega)]

/-- Theorem 3.6b: if $|\overline{M}| = 1$ with $\mathbf{P}_{\overline{M}} = (q)$
and $\mathbf{P}_M \cdot \mathbf{e}_M = s_M \cdot \mathbf{e}_M$, then for $m \ge 0$, $k \ge 1$,
and $i \in M$,
$$M_m(\mathcal{N}_k)_{i, \text{default}} = \sum_{r=0}^{k-1} \binom{k-1}{r}
\left(\frac{1-q}{q}\right)^r q^{k-1} \sum_{j=0}^{m} b_{m,j,k+r} \binom{j+r}{j}
\left(\frac{s_M}{1 - s_M}\right)^j.$$ -/
theorem passageRightMoment_single_of_rowSum [Unique M'] [DecidableEq M]
    (P_M : Matrix M M ℝ)
    (P_MM' : Matrix M M' ℝ) (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM : Summable (fun n : ℕ ↦ ‖P_M ^ n‖))
    (q s_M : ℝ) (hq_mat : P_M' default default = q) (hq0 : q ≠ 0)
    (hs_M : ∀ i : M, ∑ j : M, P_M i j = s_M) (hs_M1 : s_M ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (i : M) :
    passageRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k m i default =
      ∑ r ∈ Finset.range k, ((k - 1).choose r : ℝ) *
        ((1 - q) / q) ^ r * q ^ (k - 1) *
        ∑ j ∈ Finset.range (m + 1),
          (momentStirlingSecond m j ((k + r : ℕ) : ℝ) * ((j + r).choose j : ℝ) *
            (s_M / (1 - s_M)) ^ j) := by
  classical
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  have hcol_MM' : ∀ x : M, P_MM' x default = 1 - s_M := by
    intro x
    have hr := hP.row_sum (Sum.inl x)
    simp only [blockTransitionMatrix_def, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Finset.univ_unique, Finset.sum_singleton, hs_M x] at hr
    linarith
  have h1s : 1 - s_M ≠ 0 := sub_ne_zero.mpr hs_M1.symm
  have hbase (r : ℕ) (x : M) :
      passageRightMoment P hP 1 r x default =
        ∑ j ∈ Finset.range (r + 1),
          momentStirlingSecond r j (1 : ℝ) * (s_M / (1 - s_M)) ^ j := by
    rw [passageRightMoment_one P_M P_MM' P_M'M P_M' hP hPM r]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    calc (P_M ^ j * (oneSubInv hPM) ^ (j + 1) * P_MM') x default
        = (∑ y : M, (P_M ^ j * (oneSubInv hPM) ^ (j + 1)) x y) * (1 - s_M) := by
          rw [Matrix.mul_apply]; simp_rw [hcol_MM', ← Finset.sum_mul]
      _ = s_M ^ j * (1 - s_M)⁻¹ ^ (j + 1) * (1 - s_M) := by
          congr 1
          simp_rw [Matrix.mul_apply]
          rw [Finset.sum_comm]
          have hinner : ∀ z : M,
              (∑ y : M, (P_M ^ j) x z * ((oneSubInv hPM) ^ (j + 1)) z y) =
                (P_M ^ j) x z * (1 - s_M)⁻¹ ^ (j + 1) := fun z ↦ by
            rw [← Finset.mul_sum,
              rowSum_oneSubInv_right P_M (oneSubInv hPM) (one_sub_mul_oneSubInv hPM)
                s_M hs_M hs_M1 (j + 1) z]
          simp_rw [hinner, ← Finset.sum_mul, rowSum_pow_right P_M s_M hs_M j x]
      _ = (s_M / (1 - s_M)) ^ j := by
          rw [div_eq_mul_inv, mul_pow, pow_succ, inv_pow]
          have hinv : (1 - s_M)⁻¹ * (1 - s_M) = 1 := inv_mul_cancel₀ h1s
          calc s_M ^ j * (((1 - s_M) ^ j)⁻¹ * (1 - s_M)⁻¹) * (1 - s_M)
              = s_M ^ j * ((1 - s_M) ^ j)⁻¹ * ((1 - s_M)⁻¹ * (1 - s_M)) := by ring
            _ = s_M ^ j * ((1 - s_M) ^ j)⁻¹ := by rw [hinv, mul_one]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases d with
  | zero =>
    rw [hbase m i]
    conv_rhs => rw [zero_add, Finset.sum_range_one]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [add_zero, Nat.choose_self, Nat.cast_one, mul_one, div_eq_mul_inv, mul_pow]
  | succ d =>
    let k := d + 1
    have hk1 : 1 ≤ k := by omega
    rw [passageRightMoment_add_one P_M P_MM' P_M'M P_M' hP hPM hk1 m]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton, smul_eq_mul]
    have hswap := blockTransitionMatrix_submatrix_swap P_M P_MM' P_M'M P_M'
    have hswap_stoch := isStochasticMatrix_submatrix_swap hP
    have hq1 : 1 - q ≠ 1 := by intro h; apply hq0; linarith
    have hrec_right (j : ℕ) :
        recurrenceRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k j default default =
          ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
            ((1 - q) / q) ^ r * q ^ k *
            ∑ l ∈ Finset.range (j + 1),
              (((l + r - 1).choose l : ℝ) * momentStirlingSecond j l ((k + r : ℕ) : ℝ) *
                (s_M / (1 - s_M)) ^ l) := by
      have hgen : ∀ (R : Matrix (M' ⊕ M) (M' ⊕ M) ℝ) (hR : IsStochasticMatrix R),
          R = blockTransitionMatrix P_M' P_M'M P_MM' P_M →
            recurrenceLeftMoment R hR k j default default =
              ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
                ((1 - q) / q) ^ r * q ^ k *
                ∑ l ∈ Finset.range (j + 1),
                  (((l + r - 1).choose l : ℝ) * momentStirlingSecond j l ((k + r : ℕ) : ℝ) *
                    (s_M / (1 - s_M)) ^ l) := by
        rintro _ hR rfl
        have h := recurrenceLeftMoment_single_of_rowSum P_M' P_M'M P_MM' P_M hR hPM
          (1 - q) s_M (by simp [hq_mat]) hq1 hs_M hs_M1 hk1 j
        simpa [sub_sub_cancel] using h
      exact hgen (P.submatrix Sum.swap Sum.swap) hswap_stoch hswap
    have hbase' : ∀ r : ℕ,
        passageRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 r i default =
          ∑ j ∈ Finset.range (r + 1), momentStirlingSecond r j 1 * (s_M / (1 - s_M)) ^ j :=
      fun r ↦ hbase r i
    simp_rw [hbase', hrec_right]
    have hsplit : ∀ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) *
          ((∑ a ∈ Finset.range (m - j + 1),
              momentStirlingSecond (m - j) a (1 : ℝ) * (s_M / (1 - s_M)) ^ a) *
            ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
              ((1 - q) / q) ^ r * q ^ k *
              ∑ b ∈ Finset.range (j + 1),
                (((b + r - 1).choose b : ℝ) * momentStirlingSecond j b ((k + r : ℕ) : ℝ) *
                  (s_M / (1 - s_M)) ^ b)) =
          (∑ a ∈ Finset.range (m - j + 1),
            ((m.choose j : ℝ) * (k : ℝ) ^ j * momentStirlingSecond (m - j) a (1 : ℝ) *
              q ^ k * (s_M / (1 - s_M)) ^ a)) +
          ∑ r ∈ Finset.range k, (k.choose (r + 1) : ℝ) *
            ((1 - q) / q) ^ (r + 1) * q ^ k *
            ∑ a ∈ Finset.range (m - j + 1), ∑ b ∈ Finset.range (j + 1),
              ((m.choose j : ℝ) * momentStirlingSecond (m - j) a (1 : ℝ) *
                ((b + r).choose b : ℝ) * momentStirlingSecond j b ((k + (r + 1) : ℕ) : ℝ) *
                (s_M / (1 - s_M)) ^ (a + b)) := by
      intro j _
      conv_lhs =>
        arg 2; arg 2
        rw [Finset.sum_range_succ' _ k, add_comm]
      rw [mul_add, mul_add]
      congr 1
      · simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one, one_mul, add_zero]
        conv_lhs =>
          arg 2; arg 2; arg 2
          rw [Finset.sum_range_succ' _ j, add_comm]
        have hzero_b : (∑ b ∈ Finset.range j,
              (((b + 1 - 1).choose (b + 1) : ℝ) *
                momentStirlingSecond j (b + 1) ((k : ℕ) : ℝ) *
                (s_M / (1 - s_M)) ^ (b + 1))) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hch : (b + 1 - 1).choose (b + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hch]; simp
        rw [hzero_b, add_zero]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one,
          momentStirlingSecond_zero_right]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hidx : ∀ b : ℕ, b + (r + 1) - 1 = b + r := fun _ ↦ by omega
        simp_rw [hidx]
        conv_lhs => rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        conv_lhs => rw [Finset.mul_sum, Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr (M := ℝ) rfl fun b _ ↦ ?_
        rw [pow_add]
        ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hT1 : (∑ j ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - j + 1),
          ((m.choose j : ℝ) * (k : ℝ) ^ j * momentStirlingSecond (m - j) a (1 : ℝ) *
            q ^ k * (s_M / (1 - s_M)) ^ a)) =
        ∑ a ∈ Finset.range (m + 1),
          (momentStirlingSecond m a ((k + 1 : ℕ) : ℝ) * q ^ k * (s_M / (1 - s_M)) ^ a) := by
      have hext : ∀ j ∈ Finset.range (m + 1),
          (∑ a ∈ Finset.range (m - j + 1),
            ((m.choose j : ℝ) * (k : ℝ) ^ j * momentStirlingSecond (m - j) a (1 : ℝ) *
              q ^ k * (s_M / (1 - s_M)) ^ a)) =
          ∑ a ∈ Finset.range (m + 1),
            ((m.choose j : ℝ) * (k : ℝ) ^ j * momentStirlingSecond (m - j) a (1 : ℝ) *
              q ^ k * (s_M / (1 - s_M)) ^ a) := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine Finset.sum_subset (Finset.range_mono (by omega : m - j + 1 ≤ m + 1))
          fun a _ ha_not ↦ ?_
        have hlt : m - j < a := by simp only [Finset.mem_range, not_lt] at ha_not; omega
        rw [momentStirlingSecond_eq_zero_of_lt hlt]; ring
      rw [Finset.sum_congr rfl hext, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hfac : (∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * (k : ℝ) ^ j * momentStirlingSecond (m - j) a (1 : ℝ) *
              q ^ k * (s_M / (1 - s_M)) ^ a) =
          (∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * (k : ℝ) ^ j * momentStirlingSecond (m - j) a (1 : ℝ)) *
            (q ^ k * (s_M / (1 - s_M)) ^ a) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfac, ← Finset.sum_range_reflect (fun j ↦ (m.choose j : ℝ) * (k : ℝ) ^ j *
        momentStirlingSecond (m - j) a (1 : ℝ)) (m + 1)]
      have hrefl : (∑ j ∈ Finset.range (m + 1),
            (m.choose (m + 1 - 1 - j) : ℝ) * (k : ℝ) ^ (m + 1 - 1 - j) *
              momentStirlingSecond (m - (m + 1 - 1 - j)) a (1 : ℝ)) =
          ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * (k : ℝ) ^ (m - j) * momentStirlingSecond j a (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [Nat.add_sub_cancel]
        rw [Nat.choose_symm hjm, Nat.sub_sub_self hjm]
      have hparam : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hrefl, ← momentStirlingSecond_add_param m a (k : ℝ) (1 : ℝ), hparam]
      ring
    have hT2 : (∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.range k, (k.choose (r + 1) : ℝ) *
          ((1 - q) / q) ^ (r + 1) * q ^ k *
          ∑ a ∈ Finset.range (m - j + 1), ∑ b ∈ Finset.range (j + 1),
            ((m.choose j : ℝ) * momentStirlingSecond (m - j) a (1 : ℝ) *
              ((b + r).choose b : ℝ) * momentStirlingSecond j b ((k + (r + 1) : ℕ) : ℝ) *
              (s_M / (1 - s_M)) ^ (a + b))) =
        ∑ r ∈ Finset.range k, (k.choose (r + 1) : ℝ) *
          ((1 - q) / q) ^ (r + 1) * q ^ k *
          ∑ l ∈ Finset.range (m + 1),
            (momentStirlingSecond m l ((k + 1 + (r + 1) : ℕ) : ℝ) * ((l + (r + 1)).choose l : ℝ) *
              (s_M / (1 - s_M)) ^ l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      have hterm_eq : ∀ j ∈ Finset.range (m + 1),
          (∑ a ∈ Finset.range (m - j + 1), ∑ b ∈ Finset.range (j + 1),
            ((m.choose j : ℝ) * momentStirlingSecond (m - j) a (1 : ℝ) *
              ((b + r).choose b : ℝ) * momentStirlingSecond j b ((k + (r + 1) : ℕ) : ℝ) *
              (s_M / (1 - s_M)) ^ (a + b))) =
          ∑ l ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (l + 1),
            ((m.choose j : ℝ) * momentStirlingSecond (m - j) a (1 : ℝ) *
              ((l - a + (r + 1) - 1).choose (l - a) : ℝ) *
              momentStirlingSecond j (l - a) ((k + (r + 1) : ℕ) : ℝ) *
              (s_M / (1 - s_M)) ^ l) := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hext_a : (∑ a ∈ Finset.range (m - j + 1), ∑ b ∈ Finset.range (j + 1),
              ((m.choose j : ℝ) * momentStirlingSecond (m - j) a (1 : ℝ) *
                ((b + r).choose b : ℝ) * momentStirlingSecond j b ((k + (r + 1) : ℕ) : ℝ) *
                (s_M / (1 - s_M)) ^ (a + b))) =
            ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - a),
              ((m.choose j : ℝ) * momentStirlingSecond (m - j) a (1 : ℝ) *
                ((b + (r + 1) - 1).choose b : ℝ) *
                momentStirlingSecond j b ((k + (r + 1) : ℕ) : ℝ) *
                (s_M / (1 - s_M)) ^ (a + b)) := by
          have hinner_b : ∀ a ∈ Finset.range (m - j + 1),
              (∑ b ∈ Finset.range (j + 1),
                ((m.choose j : ℝ) * momentStirlingSecond (m - j) a (1 : ℝ) *
                  ((b + r).choose b : ℝ) * momentStirlingSecond j b ((k + (r + 1) : ℕ) : ℝ) *
                  (s_M / (1 - s_M)) ^ (a + b))) =
              ∑ b ∈ Finset.range (m + 1 - a),
                ((m.choose j : ℝ) * momentStirlingSecond (m - j) a (1 : ℝ) *
                  ((b + (r + 1) - 1).choose b : ℝ) *
                  momentStirlingSecond j b ((k + (r + 1) : ℕ) : ℝ) *
                  (s_M / (1 - s_M)) ^ (a + b)) := by
            intro a ha
            have hamj : a ≤ m - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            have hidx : ∀ b : ℕ, b + r = b + (r + 1) - 1 := fun _ ↦ by omega
            simp_rw [hidx]
            refine Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ m + 1 - a))
              fun b _ hb_not ↦ ?_
            have hlt : j < b := by simp only [Finset.mem_range, not_lt] at hb_not; omega
            rw [momentStirlingSecond_eq_zero_of_lt hlt]; ring
          rw [Finset.sum_congr rfl hinner_b]
          exact sum_range_extend_of_lt (by omega : m - j ≤ m) _ fun a ha ↦ by
            simp [momentStirlingSecond_eq_zero_of_lt ha]
        rw [hext_a]
        refine sum_triangle_reindex m _ _ fun l a hal ↦ ?_
        rw [Nat.add_sub_of_le hal]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      have hinner_a : ∀ a ∈ Finset.range (l + 1),
          (∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * momentStirlingSecond (m - j) a (1 : ℝ) *
              ((l - a + (r + 1) - 1).choose (l - a) : ℝ) *
              momentStirlingSecond j (l - a) ((k + (r + 1) : ℕ) : ℝ) *
              (s_M / (1 - s_M)) ^ l) =
          ((l - a + (r + 1) - 1).choose (l - a) : ℝ) *
            (momentStirlingSecond m l ((k + 1 + (r + 1) : ℕ) : ℝ) * (s_M / (1 - s_M)) ^ l) := by
        intro a ha
        have hal : a ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [← Finset.sum_range_reflect (fun j ↦
          (m.choose j : ℝ) * momentStirlingSecond (m - j) a (1 : ℝ) *
            ((l - a + (r + 1) - 1).choose (l - a) : ℝ) *
            momentStirlingSecond j (l - a) ((k + (r + 1) : ℕ) : ℝ) *
            (s_M / (1 - s_M)) ^ l) (m + 1)]
        have hrefl : (∑ j ∈ Finset.range (m + 1),
              (m.choose (m + 1 - 1 - j) : ℝ) *
                momentStirlingSecond (m - (m + 1 - 1 - j)) a (1 : ℝ) *
                ((l - a + (r + 1) - 1).choose (l - a) : ℝ) *
                momentStirlingSecond (m + 1 - 1 - j) (l - a) ((k + (r + 1) : ℕ) : ℝ) *
                (s_M / (1 - s_M)) ^ l) =
            ((l - a + (r + 1) - 1).choose (l - a) : ℝ) * (s_M / (1 - s_M)) ^ l *
              ∑ j ∈ Finset.range (m + 1),
                (m.choose j : ℝ) * momentStirlingSecond j a (1 : ℝ) *
                  momentStirlingSecond (m - j) (l - a) ((k + (r + 1) : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp only [Nat.add_sub_cancel]
          rw [Nat.choose_symm hjm, Nat.sub_sub_self hjm]
          ring
        rw [hrefl, ← momentStirlingSecond_add_add m a (l - a) (1 : ℝ) ((k + (r + 1) : ℕ) : ℝ)]
        have hparam : (1 : ℝ) + ((k + (r + 1) : ℕ) : ℝ) = ((k + 1 + (r + 1) : ℕ) : ℝ) := by
          push_cast; ring
        rw [hparam, Nat.add_sub_of_le hal]; ring
      rw [Finset.sum_congr rfl hinner_a, ← Finset.sum_mul]
      have hch_sum : (∑ a ∈ Finset.range (l + 1),
            ((l - a + (r + 1) - 1).choose (l - a) : ℝ)) = ((l + (r + 1)).choose l : ℝ) := by
        exact_mod_cast sum_range_choose_add_right (by omega : 1 ≤ r + 1) l
      rw [hch_sum]; ring
    rw [hT1, hT2, Nat.add_sub_cancel]
    conv_rhs => rw [Finset.sum_range_succ' _ k, add_comm]
    simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one, one_mul, add_zero,
      Nat.choose_self]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Theorem 3.6c: if $|M| = |\overline{M}| = 1$ with
$\mathbf{P}_{\overline{M}} = (q)$ and $\mathbf{P}_M = (1 - p)$ (alternating negative binomial
distribution), then for $m \ge 0$ and $k \ge 1$,
$$M_m(\mathcal{N}_k)_{\text{default}, \text{default}} = \sum_{r=0}^{k-1} \binom{k-1}{r}
\left(\frac{1-q}{q}\right)^r q^{k-1} \sum_{j=0}^{m} b_{m,j,k+r} \binom{j+r}{j}
\left(\frac{1-p}{p}\right)^j.$$ -/
theorem passageRightMoment_twoState [Unique M] [Unique M'] (P_M : Matrix M M ℝ)
    (P_MM' : Matrix M M' ℝ) (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM : Summable (fun n : ℕ ↦ ‖P_M ^ n‖))
    (p q : ℝ) (hp_mat : P_M default default = 1 - p) (hp0 : p ≠ 0)
    (hq_mat : P_M' default default = q) (hq0 : q ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    passageRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k m default default =
      ∑ r ∈ Finset.range k, ((k - 1).choose r : ℝ) *
        ((1 - q) / q) ^ r * q ^ (k - 1) *
        ∑ j ∈ Finset.range (m + 1),
          (momentStirlingSecond m j ((k + r : ℕ) : ℝ) * ((j + r).choose j : ℝ) *
            ((1 - p) / p) ^ j) := by
  have hs_M : ∀ i : M, ∑ j : M, P_M i j = 1 - p := fun i ↦ by
    rw [Unique.eq_default i, Finset.univ_unique, Finset.sum_singleton, hp_mat]
  have h1p : 1 - p ≠ 1 := by intro h; apply hp0; linarith
  have h := passageRightMoment_single_of_rowSum P_M P_MM' P_M'M P_M' hP hPM q (1 - p)
    hq_mat hq0 hs_M h1p hk m default
  simpa [sub_sub_cancel] using h

private def finPrefixCount (p : M ⊕ M' → Bool) {m : ℕ}
    (w : Fin (m + 1) → M ⊕ M') (a : ℕ) : ℕ :=
  #{u ∈ Finset.Icc 1 a | if hu : u ≤ m then p (w ⟨u, Nat.lt_succ_of_le hu⟩) else false}

omit [Fintype M] [Fintype M'] in
private lemma finPrefixCount_eq_card_Icc (p : M ⊕ M' → Bool) {m : ℕ}
    (w : Fin (m + 1) → M ⊕ M') (ω : ℕ → M ⊕ M')
    (hω : ∀ u (hu : u ≤ m), ω u = w ⟨u, Nat.lt_succ_of_le hu⟩) {a : ℕ} (ha : a ≤ m) :
    finPrefixCount p w a = #{u ∈ Finset.Icc 1 a | p (ω u)} := by
  simp only [finPrefixCount]
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_right fun hu ↦ ?_
  have hum : u ≤ m := hu.2.trans ha
  simp only [hum, ↓reduceDIte, hω u hum]

private lemma recurrenceRightProb_eq_passageRightProb_of_twoState_eq [Unique M] [Unique M']
    (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ) (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (p : ℝ) (hp_mat : P_M default default = 1 - p) (hq_mat : P_M' default default = p)
    (k n : ℕ) :
    recurrenceRightProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k n default default =
      passageRightProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k n default default := by
  classical
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  have hrow_MM' : P_MM' default default = p := by
    have hr := hP.row_sum (Sum.inl default)
    simp only [blockTransitionMatrix_def, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Finset.univ_unique, Finset.sum_singleton, hp_mat] at hr
    linarith
  have hrow_M'M : P_M'M default default = 1 - p := by
    have hr := hP.row_sum (Sum.inr default)
    simp only [blockTransitionMatrix_def, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Finset.univ_unique, Finset.sum_singleton, hq_mat] at hr
    linarith
  have hsame_row : ∀ x : M ⊕ M', P (Sum.inl default) x = P (Sum.inr default) x := by
    rintro (a | b)
    · rw [Unique.eq_default a]; simp [P, hp_mat, hrow_M'M]
    · rw [Unique.eq_default b]; simp [P, hrow_MM', hq_mat]
  let : MeasurableSpace (M ⊕ M') := ⊤
  have hsing : MeasurableSingletonClass (M ⊕ M') := ⟨fun _ ↦ trivial⟩
  have hmk : IsMarkovKernel (blockMarkovKernel P) := isMarkovKernel_blockMarkovKernel hP
  let S_N : Finset (Fin (n + 1) → M ⊕ M') :=
    Finset.univ.filter fun w ↦
      w 0 = Sum.inl default ∧ 1 ≤ n ∧
        finPrefixCount Sum.isRight w n = k ∧
        (∀ t ∈ Finset.Ico 1 n, finPrefixCount Sum.isRight w t < k) ∧
        w ⟨n, Nat.lt_succ_self n⟩ = Sum.inr default
  let S_R : Finset (Fin (n + 1) → M ⊕ M') :=
    Finset.univ.filter fun w ↦
      w 0 = Sum.inr default ∧ 1 ≤ n ∧
        finPrefixCount Sum.isRight w n = k ∧
        (∀ t ∈ Finset.Ico 1 n, finPrefixCount Sum.isRight w t < k) ∧
        w ⟨n, Nat.lt_succ_self n⟩ = Sum.inr default
  have hN : passageRightProb P hP k n default default =
      ∑ w ∈ S_N, (if w 0 = Sum.inl default then (1 : ℝ) else 0) *
        ∏ t : Fin n, P (w t.castSucc) (w t.succ) := by
    simp only [passageRightProb_apply]
    have hev : passageRightEvent (M := M) (M' := M') k n default ∩ {ω | ω 0 = Sum.inl default} =
        {ω | (fun t : Fin (n + 1) ↦ ω t.1) ∈ S_N} := by
      ext ω
      have hcnt_n : finPrefixCount Sum.isRight (fun t : Fin (n + 1) ↦ ω t.1) n =
          visitCountRight ω n :=
        finPrefixCount_eq_card_Icc Sum.isRight _ ω (fun _ _ ↦ rfl) le_rfl
      have hcnt_t : ∀ t ∈ Finset.Ico 1 n,
          finPrefixCount Sum.isRight (fun s : Fin (n + 1) ↦ ω s.1) t = visitCountRight ω t :=
        fun t ht ↦ finPrefixCount_eq_card_Icc Sum.isRight _ ω (fun _ _ ↦ rfl)
          (by have := (Finset.mem_Ico.mp ht).2; omega)
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, passageRightEvent_def, S_N,
        Finset.mem_filter, Finset.mem_univ, true_and, hcnt_n]
      refine ⟨fun ⟨⟨hn1, hc, hlt, hlast⟩, h0⟩ ↦ ⟨h0, hn1, hc, fun t ht ↦ ?_, hlast⟩,
        fun ⟨h0, hn1, hc, hlt, hlast⟩ ↦ ⟨⟨hn1, hc, fun t ht ↦ ?_, hlast⟩, h0⟩⟩
      · rw [hcnt_t t ht]; exact hlt t ht
      · rw [← hcnt_t t ht]; exact hlt t ht
    rw [markovChainLaw_real_inter_start P (Sum.inl default), hev,
      markovChainLaw_cylinder_real P hP (Sum.inl default) n S_N]
  have hR : recurrenceRightProb P hP k n default default =
      ∑ w ∈ S_R, (if w 0 = Sum.inr default then (1 : ℝ) else 0) *
        ∏ t : Fin n, P (w t.castSucc) (w t.succ) := by
    let P' := P.submatrix Sum.swap Sum.swap
    have hswap_stoch : IsStochasticMatrix P' := isStochasticMatrix_submatrix_swap hP
    change recurrenceLeftProb P' hswap_stoch k n default default = _
    simp only [recurrenceLeftProb_apply]
    have hev : recurrenceLeftEvent (M := M') (M' := M) k n default ∩ {ω | ω 0 = Sum.inl default} =
        {ω | (fun t : Fin (n + 1) ↦ ω t.1) ∈
          Finset.univ.filter fun w : Fin (n + 1) → M' ⊕ M ↦ (fun t ↦ Sum.swap (w t)) ∈ S_R} := by
      ext ω
      have hcnt_n : finPrefixCount Sum.isRight (fun t : Fin (n + 1) ↦ Sum.swap (ω t.1)) n =
          visitCountLeft ω n := by
        rw [finPrefixCount_eq_card_Icc Sum.isRight _ (fun t ↦ Sum.swap (ω t)) (fun _ _ ↦ rfl)
          le_rfl]
        simp only [visitCountLeft_def]
        congr 1; ext u; simp only [Finset.mem_filter]; cases ω u <;> simp
      have hcnt_t : ∀ t ∈ Finset.Ico 1 n,
          finPrefixCount Sum.isRight (fun s : Fin (n + 1) ↦ Sum.swap (ω s.1)) t =
            visitCountLeft ω t := by
        intro t ht
        rw [finPrefixCount_eq_card_Icc Sum.isRight _ (fun s ↦ Sum.swap (ω s)) (fun _ _ ↦ rfl)
          (by have := (Finset.mem_Ico.mp ht).2; omega)]
        simp only [visitCountLeft_def]
        congr 1; ext u; simp only [Finset.mem_filter]; cases ω u <;> simp
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, recurrenceLeftEvent_def, S_R,
        Finset.mem_filter, Finset.mem_univ, true_and, hcnt_n]
      refine ⟨fun ⟨⟨hn1, hc, hlt, hlast⟩, h0⟩ ↦ ⟨by simp [h0], hn1, hc, fun t ht ↦ ?_,
          by simp [hlast]⟩,
        fun ⟨h0, hn1, hc, hlt, hlast⟩ ↦ ⟨⟨hn1, hc, fun t ht ↦ ?_, ?_⟩, ?_⟩⟩
      · rw [hcnt_t t ht]; exact hlt t ht
      · rw [← hcnt_t t ht]; exact hlt t ht
      · cases hωn : ω n with
        | inl val => rw [hωn] at hlast; cases hlast; rfl
        | inr _ => rw [hωn] at hlast; cases hlast
      · cases hω0 : ω 0 with
        | inl x => rw [Unique.eq_default x]
        | inr _ => simp [hω0] at h0
    let : MeasurableSpace (M' ⊕ M) := ⊤
    have hsing' : MeasurableSingletonClass (M' ⊕ M) := ⟨fun _ ↦ trivial⟩
    have hmk' : IsMarkovKernel (blockMarkovKernel P') :=
      isMarkovKernel_blockMarkovKernel hswap_stoch
    rw [markovChainLaw_real_inter_start P' (Sum.inl default), hev,
      markovChainLaw_cylinder_real P' hswap_stoch (Sum.inl default) n _]
    refine Finset.sum_nbij' (fun w t ↦ Sum.swap (w t)) (fun w t ↦ Sum.swap (w t))
      (fun w hw ↦ by simpa using hw) (fun w hw ↦ by simp [hw])
      (fun w _ ↦ funext fun t ↦ Sum.swap_swap _) (fun w _ ↦ funext fun t ↦ Sum.swap_swap _)
      (fun w _ ↦ ?_)
    cases hw0 : w 0 <;> simp [hw0, P', Matrix.submatrix_apply]
  rw [hR, hN]
  let flip0 (hd : M ⊕ M') (w : Fin (n + 1) → M ⊕ M') (t : Fin (n + 1)) : M ⊕ M' :=
    if t = 0 then hd else w t
  have hcnt_flip (hd : M ⊕ M') (w : Fin (n + 1) → M ⊕ M') (m : ℕ) (hm : m ≤ n) :
      finPrefixCount Sum.isRight (flip0 hd w) m = finPrefixCount Sum.isRight w m := by
    simp only [finPrefixCount, Finset.card_filter]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have hum : u ≤ m := (Finset.mem_Icc.mp hu).2
    have hne : (⟨u, Nat.lt_succ_of_le (hum.trans hm)⟩ : Fin (n + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
    simp [flip0, hne]
  refine Finset.sum_nbij' (flip0 (Sum.inl default)) (flip0 (Sum.inr default))
    (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · simp only [S_R, S_N, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rcases hw with ⟨hw0, hn1, hcnt, hlt, hlast⟩
    have hn0 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
    refine ⟨by simp [flip0], hn1, ?_, fun t ht ↦ ?_, by simpa [flip0, hn0] using hlast⟩
    · rw [hcnt_flip _ _ n le_rfl]; exact hcnt
    · rw [hcnt_flip _ _ t (by have := (Finset.mem_Ico.mp ht).2; omega)]; exact hlt t ht
  · simp only [S_R, S_N, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rcases hw with ⟨hw0, hn1, hcnt, hlt, hlast⟩
    have hn0 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
    refine ⟨by simp [flip0], hn1, ?_, fun t ht ↦ ?_, by simpa [flip0, hn0] using hlast⟩
    · rw [hcnt_flip _ _ n le_rfl]; exact hcnt
    · rw [hcnt_flip _ _ t (by have := (Finset.mem_Ico.mp ht).2; omega)]; exact hlt t ht
  · simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    ext t; by_cases ht : t = 0 <;> simp [flip0, ht, hw.1]
  · simp only [S_N, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    ext t; by_cases ht : t = 0 <;> simp [flip0, ht, hw.1]
  · simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    cases n with
    | zero => omega
    | succ n =>
      simp only [hw.1, flip0, ↓reduceIte]
      conv_lhs => rw [Fin.prod_univ_succ]
      conv_rhs => rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one,
        show (1 : Fin (n + 2)) ≠ 0 from Fin.ne_of_val_ne (by simp), ↓reduceIte, hsame_row]
      rw [hw.1]
      congr 2

/-- Theorem 3.6d: when $|M| = |\overline{M}| = 1$ and $p = q$ (negative
binomial distribution), for $m \ge 0$ and $k \ge 1$,
$$M_m(\mathcal{N}_k)_{\text{default}, \text{default}} = \sum_{j=0}^{m} \binom{j + k - 1}{k - 1}
b_{m,j,k} \left(\frac{1-p}{p}\right)^j.$$ -/
theorem passageRightMoment_negBinomial [Unique M] [Unique M'] (P_M : Matrix M M ℝ)
    (P_MM' : Matrix M M' ℝ) (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM : Summable (fun n : ℕ ↦ ‖P_M ^ n‖))
    (p : ℝ) (hp_mat : P_M default default = 1 - p)
    (hq_mat : P_M' default default = p) (hp0 : p ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    passageRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k m default default =
      ∑ j ∈ Finset.range (m + 1),
        (((j + k - 1).choose (k - 1) : ℝ) * momentStirlingSecond m j (k : ℝ) *
          ((1 - p) / p) ^ j) := by
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction d generalizing m with
  | zero =>
    have h := passageRightMoment_twoState P_M P_MM' P_M'M P_M' hP hPM p p
      hp_mat hp0 hq_mat hp0 le_rfl m
    simpa [Nat.choose_zero_right] using h
  | succ d ih =>
    let k := d + 1
    have hk1 : 1 ≤ k := by omega
    rw [passageRightMoment_add_one P_M P_MM' P_M'M P_M' hP hPM hk1 m]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton, smul_eq_mul]
    have hrec_eq (r : ℕ) :
        recurrenceRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k r
            default default =
          passageRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k r
            default default := by
      have hsumR : Summable (fun n : ℕ ↦ (n : ℝ) ^ r • recurrenceRightProb P hP k n) := by
        have hswap := blockTransitionMatrix_submatrix_swap P_M P_MM' P_M'M P_M'
        have hswap_stoch := isStochasticMatrix_submatrix_swap hP
        have hgen : ∀ (R : Matrix (M' ⊕ M) (M' ⊕ M) ℝ) (hR : IsStochasticMatrix R),
            R = blockTransitionMatrix P_M' P_M'M P_MM' P_M →
              Summable (fun n : ℕ ↦ (n : ℝ) ^ r • recurrenceLeftProb R hR k n) := by
          rintro _ hR rfl
          exact summable_recurrenceLeftProb P_M' P_M'M P_MM' P_M hR hPM hk1 r
        exact hgen (P.submatrix Sum.swap Sum.swap) hswap_stoch hswap
      have hsumN : Summable (fun n : ℕ ↦ (n : ℝ) ^ r • passageRightProb P hP k n) :=
        summable_passageRightProb P_M P_MM' P_M'M P_M' hP hPM hk1 r
      change recurrenceRightMoment P hP k r default default =
        passageRightMoment P hP k r default default
      have hR_entry : (∑' n : ℕ, (n : ℝ) ^ r • recurrenceRightProb P hP k n) default default =
          ∑' n : ℕ, ((n : ℝ) ^ r • recurrenceRightProb P hP k n) default default :=
        ((hsumR.hasSum.map
          (⟨⟨fun A : Matrix M' M' ℝ ↦ A default default, rfl⟩, fun _ _ ↦ rfl⟩ :
            Matrix M' M' ℝ →+ ℝ)
          (continuous_apply_apply default default)).tsum_eq).symm
      have hN_entry : (∑' n : ℕ, (n : ℝ) ^ r • passageRightProb P hP k n) default default =
          ∑' n : ℕ, ((n : ℝ) ^ r • passageRightProb P hP k n) default default :=
        ((hsumN.hasSum.map
          (⟨⟨fun A : Matrix M M' ℝ ↦ A default default, rfl⟩, fun _ _ ↦ rfl⟩ :
            Matrix M M' ℝ →+ ℝ)
          (continuous_apply_apply default default)).tsum_eq).symm
      rw [recurrenceRightMoment_def, passageRightMoment_def, hR_entry, hN_entry]
      refine tsum_congr fun n ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [recurrenceRightProb_eq_passageRightProb_of_twoState_eq P_M P_MM' P_M'M P_M' hP p
        hp_mat hq_mat k n]
    have ih' : ∀ r : ℕ,
        passageRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k r default default =
          ∑ j ∈ Finset.range (r + 1),
            (((j + k - 1).choose (k - 1) : ℝ) * momentStirlingSecond r j (k : ℝ) *
              ((1 - p) / p) ^ j) := fun r ↦ ih r hk1
    have hbase : ∀ r : ℕ,
        passageRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 r default default =
          ∑ s ∈ Finset.range (r + 1),
            momentStirlingSecond r s (1 : ℝ) * ((1 - p) / p) ^ s := by
      intro r
      have h := passageRightMoment_twoState P_M P_MM' P_M'M P_M' hP hPM p p
        hp_mat hp0 hq_mat hp0 le_rfl r
      simpa using h
    simp_rw [hrec_eq, ih', hbase]
    have hterm_eq : ∀ r ∈ Finset.range (m + 1),
        (m.choose r : ℝ) *
          ((∑ a ∈ Finset.range (m - r + 1),
              momentStirlingSecond (m - r) a (1 : ℝ) * ((1 - p) / p) ^ a) *
            ∑ s ∈ Finset.range (r + 1),
              (((s + k - 1).choose (k - 1) : ℝ) * momentStirlingSecond r s (k : ℝ) *
                ((1 - p) / p) ^ s)) =
        ∑ l ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (l + 1),
          ((m.choose r : ℝ) * momentStirlingSecond (m - r) (l - s) (1 : ℝ) *
            momentStirlingSecond r s (k : ℝ) *
            ((s + k - 1).choose (k - 1) : ℝ) * ((1 - p) / p) ^ l) := by
      intro r hr
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hext_s : (m.choose r : ℝ) *
            ((∑ a ∈ Finset.range (m - r + 1),
                momentStirlingSecond (m - r) a (1 : ℝ) * ((1 - p) / p) ^ a) *
              ∑ s ∈ Finset.range (r + 1),
                (((s + k - 1).choose (k - 1) : ℝ) * momentStirlingSecond r s (k : ℝ) *
                  ((1 - p) / p) ^ s)) =
          ∑ s ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m + 1 - s),
            ((m.choose r : ℝ) * momentStirlingSecond (m - r) a (1 : ℝ) *
              momentStirlingSecond r s (k : ℝ) *
              ((s + k - 1).choose (k - 1) : ℝ) * ((1 - p) / p) ^ (s + a)) := by
        rw [mul_comm (∑ a ∈ _, _), Finset.sum_mul, Finset.mul_sum]
        have hinner_a : ∀ s ∈ Finset.range (r + 1),
            (m.choose r : ℝ) *
              ((((s + k - 1).choose (k - 1) : ℝ) * momentStirlingSecond r s (k : ℝ) *
                ((1 - p) / p) ^ s) *
                ∑ a ∈ Finset.range (m - r + 1),
                  momentStirlingSecond (m - r) a (1 : ℝ) * ((1 - p) / p) ^ a) =
            ∑ a ∈ Finset.range (m + 1 - s),
              ((m.choose r : ℝ) * momentStirlingSecond (m - r) a (1 : ℝ) *
                momentStirlingSecond r s (k : ℝ) *
                ((s + k - 1).choose (k - 1) : ℝ) * ((1 - p) / p) ^ (s + a)) := by
          intro s hs
          have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          rw [Finset.mul_sum, Finset.mul_sum]
          have hmul : ∀ a : ℕ,
              (m.choose r : ℝ) *
                ((((s + k - 1).choose (k - 1) : ℝ) * momentStirlingSecond r s (k : ℝ) *
                  ((1 - p) / p) ^ s) *
                  (momentStirlingSecond (m - r) a (1 : ℝ) * ((1 - p) / p) ^ a)) =
              (m.choose r : ℝ) * momentStirlingSecond (m - r) a (1 : ℝ) *
                momentStirlingSecond r s (k : ℝ) *
                ((s + k - 1).choose (k - 1) : ℝ) * ((1 - p) / p) ^ (s + a) := fun a ↦ by
            rw [pow_add]; ring
          simp_rw [hmul]
          refine Finset.sum_subset (Finset.range_mono (by omega : m - r + 1 ≤ m + 1 - s))
            fun a _ ha_not ↦ ?_
          have hlt : m - r < a := by simp only [Finset.mem_range, not_lt] at ha_not; omega
          rw [momentStirlingSecond_eq_zero_of_lt hlt]; ring
        rw [Finset.sum_congr rfl hinner_a]
        exact sum_range_extend_of_lt (by omega : r ≤ m) _ fun s hs ↦ by
          simp [momentStirlingSecond_eq_zero_of_lt hs]
      rw [hext_s]
      refine sum_triangle_reindex m _ _ fun l s hsl ↦ ?_
      rw [Nat.add_sub_of_le hsl]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner_s : ∀ s ∈ Finset.range (l + 1),
        (∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℝ) * momentStirlingSecond (m - r) (l - s) (1 : ℝ) *
            momentStirlingSecond r s (k : ℝ) *
            ((s + k - 1).choose (k - 1) : ℝ) * ((1 - p) / p) ^ l) =
        ((s + k - 1).choose (k - 1) : ℝ) *
          (momentStirlingSecond m l ((k + 1 : ℕ) : ℝ) * ((1 - p) / p) ^ l) := by
      intro s hs
      have hsl : s ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hfac : (∑ r ∈ Finset.range (m + 1),
            (m.choose r : ℝ) * momentStirlingSecond (m - r) (l - s) (1 : ℝ) *
              momentStirlingSecond r s (k : ℝ) *
              ((s + k - 1).choose (k - 1) : ℝ) * ((1 - p) / p) ^ l) =
          ((s + k - 1).choose (k - 1) : ℝ) * ((1 - p) / p) ^ l *
            ∑ r ∈ Finset.range (m + 1),
              (m.choose r : ℝ) * momentStirlingSecond r s (k : ℝ) *
                momentStirlingSecond (m - r) (l - s) (1 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hfac, ← momentStirlingSecond_add_add m s (l - s) (k : ℝ) (1 : ℝ)]
      have hparam : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hparam, Nat.add_sub_of_le hsl]; ring
    rw [Finset.sum_congr rfl hinner_s, ← Finset.sum_mul]
    clear hinner_s
    have hch_sum : (∑ s ∈ Finset.range (l + 1), ((s + k - 1).choose (k - 1) : ℝ)) =
        ((l + (k + 1) - 1).choose (k + 1 - 1) : ℝ) := by
      have hnat : ∀ l' : ℕ, (∑ s ∈ Finset.range (l' + 1), (s + k - 1).choose (k - 1)) =
          (l' + k).choose k := by
        intro l'
        induction l' with
        | zero => simp [Nat.choose_self]
        | succ l' ihl =>
          rw [Finset.sum_range_succ, ihl]
          have h1 : l' + 1 + k - 1 = l' + k := by omega
          have h2 : (k - 1).succ = k := Nat.succ_pred_eq_of_pos hk1
          have h3 : l' + 1 + k = (l' + k).succ := by omega
          have hch := Nat.choose_succ_succ (l' + k) (k - 1)
          rw [h2] at hch
          rw [h1, h3]
          omega
      have hidx1 : l + (k + 1) - 1 = l + k := by omega
      have hidx2 : k + 1 - 1 = k := by omega
      rw [hidx1, hidx2]
      exact_mod_cast hnat l
    rw [hch_sum]; ring

end PassageClosedForms

end Papers.arxiv_2206_08837
