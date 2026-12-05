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

/-!
# Discrete-Time Markov Chains: First Passage and Recurrence Moments

Recursive moment equations and closed-form expressions for $M_m(\mathcal{N}_1)$ and
$M_m(\mathcal{R}_1)$ in terms of $b_{m, j, 1}$ and $b_{m, j, 2}$ (Ludwig Frank, *Moment Generating
Stirling Numbers and Applications*, `arXiv:2206.08837`, Section 3, lines 567--615).

## Main declarations

- `passageRightMoment`, `recurrenceLeftMoment`, `passageLeftMoment`, `recurrenceRightMoment`.
- `summable_pow_mul_norm_pow_of_summable_norm_pow`, `isUnit_one_sub_of_summable_norm_pow`,
  `oneSubInv`, `oneSubInv_eq_tsum_pow`, `one_sub_mul_oneSubInv`, `oneSubInv_mul_one_sub`.
- `passageRightMoment_one_zero`, `passageRightMoment_one_succ`, `recurrenceLeftMoment_one_eq_sum`
  (Lemma 3.2a--c).
- `passageRightMoment_one`, `recurrenceLeftMoment_one` (Theorem 3.3a--b).

## Source correspondence

Source file: `main.tex`, Section 3 (lines 567--615):

- Eqs. `\label{MmNk}`--`\label{MmRk}` & Lemma 3.2 (`\label{lemma2_neu}`,
  `\label{lemma2a}`--`\label{lemma2c}`, lines 567--586): `passageRightMoment`,
  `recurrenceLeftMoment`, `passageLeftMoment`, `recurrenceRightMoment`,
  `passageRightMoment_one_zero`, `passageRightMoment_one_succ`,
  `recurrenceLeftMoment_one_eq_sum`.
- Theorem 3.3 (`\label{n3_14}`--`\label{n3_15}`, lines 591--601): `passageRightMoment_one`,
  `recurrenceLeftMoment_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08837

open scoped Finset Matrix.Norms.Operator
open ProbabilityTheory Matrix

/-! ### Matrix moments and geometric-series convergence -/

section FirstPassageMoments

variable {M M' : Type*} [Fintype M] [Fintype M'] [DecidableEq M] [DecidableEq M']

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedSpace Matrix.linftyOpIsBoundedSMul

/-- The $m$-th moment matrix $M_m(\mathcal{N}_k) = \sum_{n=0}^{\infty} n^m P(\mathcal{N}_k = n)$. -/
noncomputable def passageRightMoment (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (k m : ℕ) : Matrix M M' ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ m • passageRightProb P hP k n

omit [DecidableEq M] [DecidableEq M'] in
/-- Unfolding of `passageRightMoment`. -/
theorem passageRightMoment_def (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (k m : ℕ) :
    passageRightMoment P hP k m = ∑' n : ℕ, (n : ℝ) ^ m • passageRightProb P hP k n := rfl

/-- The $m$-th moment matrix $M_m(\mathcal{R}_k) = \sum_{n=0}^{\infty} n^m P(\mathcal{R}_k = n)$. -/
noncomputable def recurrenceLeftMoment (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (k m : ℕ) : Matrix M M ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ m • recurrenceLeftProb P hP k n

omit [DecidableEq M] [DecidableEq M'] in
/-- Unfolding of `recurrenceLeftMoment`. -/
theorem recurrenceLeftMoment_def (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (k m : ℕ) :
    recurrenceLeftMoment P hP k m = ∑' n : ℕ, (n : ℝ) ^ m • recurrenceLeftProb P hP k n := rfl

/-- Swapped $m$-th moment matrix $M_m(\overline{\mathcal{N}}_k)$. -/
noncomputable def passageLeftMoment (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (k m : ℕ) : Matrix M' M ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ m • passageLeftProb P hP k n

omit [DecidableEq M] [DecidableEq M'] in
/-- Unfolding of `passageLeftMoment`. -/
theorem passageLeftMoment_def (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (k m : ℕ) :
    passageLeftMoment P hP k m = ∑' n : ℕ, (n : ℝ) ^ m • passageLeftProb P hP k n := rfl

/-- Swapped $m$-th moment matrix $M_m(\overline{\mathcal{R}}_k)$. -/
noncomputable def recurrenceRightMoment (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (k m : ℕ) : Matrix M' M' ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ m • recurrenceRightProb P hP k n

omit [DecidableEq M] [DecidableEq M'] in
/-- Unfolding of `recurrenceRightMoment`. -/
theorem recurrenceRightMoment_def (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (k m : ℕ) :
    recurrenceRightMoment P hP k m = ∑' n : ℕ, (n : ℝ) ^ m • recurrenceRightProb P hP k n := rfl

/-- Summability of matrix powers `∑' n, ‖A ^ n‖` implies exponential decay `‖A ^ n‖ ≤ C * r ^ n`
with `0 ≤ r < 1`, yielding summability of polynomial-weighted matrix powers for all degrees `m`. -/
lemma summable_pow_mul_norm_pow_of_summable_norm_pow {α : Type*} [NormedRing α]
    {A : α} (hA : Summable (fun n : ℕ ↦ ‖A ^ n‖)) (m : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ m * ‖A ^ n‖) := by
  have htend := hA.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 2 : ℝ) (by norm_num)
  have hAN : ‖A ^ (N + 1)‖ < 1 / 2 := by
    have h0 := hN (N + 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h0
    exact h0
  let C : ℝ := ∑ r ∈ Finset.range (N + 1), ‖A ^ r‖ * 2 ^ r
  have hbound : ∀ n : ℕ, ‖A ^ n‖ ≤ C * ((1 / 2 : ℝ) ^ (1 / (N + 1 : ℝ))) ^ n := by
    intro n
    let q := n / (N + 1)
    let r := n % (N + 1)
    have hqr : (N + 1) * q + r = n := Nat.div_add_mod n (N + 1)
    have hrlt : r < N + 1 := Nat.mod_lt n (by omega)
    have hnorm : ‖A ^ n‖ ≤ (1 / 2 : ℝ) ^ q * ‖A ^ r‖ := by
      rw [← hqr]
      rcases Nat.eq_zero_or_pos q with hq0 | hq
      · rw [hq0]; simp
      · rw [pow_add, pow_mul]
        refine (norm_mul_le _ _).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (norm_pow_le' _ hq).trans (pow_le_pow_left₀ (norm_nonneg _) hAN.le q)
    have hrC : ‖A ^ r‖ ≤ C * (1 / 2 : ℝ) ^ r := by
      have hterm : ‖A ^ r‖ * 2 ^ r ≤ C :=
        Finset.single_le_sum (f := fun k ↦ ‖A ^ k‖ * 2 ^ k)
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hrlt)
      calc ‖A ^ r‖ = (‖A ^ r‖ * 2 ^ r) * (1 / 2 : ℝ) ^ r := by
            rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ C * (1 / 2 : ℝ) ^ r := mul_le_mul_of_nonneg_right hterm (by positivity)
    have hexp : (1 / 2 : ℝ) ^ q * (1 / 2 : ℝ) ^ r ≤ ((1 / 2 : ℝ) ^ (1 / (N + 1 : ℝ))) ^ n := by
      rw [← pow_add, ← Real.rpow_natCast (1 / 2 : ℝ) (q + r),
        ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / (N + 1 : ℝ))) n, ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
      have hNpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
      have hle : (n : ℝ) ≤ ((N + 1 : ℝ)) * ((q + r : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : n ≤ (N + 1) * (q + r))
      linarith
    calc ‖A ^ n‖ ≤ (1 / 2 : ℝ) ^ q * (C * (1 / 2 : ℝ) ^ r) :=
          hnorm.trans (mul_le_mul_of_nonneg_left hrC (by positivity))
      _ = C * ((1 / 2 : ℝ) ^ q * (1 / 2 : ℝ) ^ r) := by ring
      _ ≤ C * ((1 / 2 : ℝ) ^ (1 / (N + 1 : ℝ))) ^ n :=
          mul_le_mul_of_nonneg_left hexp (Finset.sum_nonneg fun _ _ ↦ by positivity)
  let ρ : ℝ := (1 / 2 : ℝ) ^ (1 / (N + 1 : ℝ))
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hsum_dom : Summable (fun n : ℕ ↦ (n : ℝ) ^ m * (C * ρ ^ n)) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one m
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0] : ‖ρ‖ < 1)
    exact (h1.mul_left C).congr fun n ↦ by ring
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_left (hbound n) (by positivity)) hsum_dom

/-- Summability of `∑' n, ‖A ^ n‖` implies `IsUnit (1 - A)`. -/
lemma isUnit_one_sub_of_summable_norm_pow {α : Type*} [NormedRing α] [CompleteSpace α]
    {A : α} (hA : Summable (fun n : ℕ ↦ ‖A ^ n‖)) : IsUnit (1 - A) := by
  have hs : Summable (fun n : ℕ ↦ A ^ n) := hA.of_norm
  have h1 : (1 - A) * (∑' n : ℕ, A ^ n) = 1 := by
    rw [sub_mul, one_mul, ← hs.tsum_mul_left, hs.tsum_eq_zero_add, pow_zero]
    have hpow : (∑' n : ℕ, A ^ (n + 1)) = ∑' n : ℕ, A * A ^ n :=
      tsum_congr fun n ↦ pow_succ' A n
    rw [hpow]; abel
  have h2 : (∑' n : ℕ, A ^ n) * (1 - A) = 1 := by
    rw [mul_sub, mul_one, ← hs.tsum_mul_right, hs.tsum_eq_zero_add, pow_zero]
    have hpow : (∑' n : ℕ, A ^ (n + 1)) = ∑' n : ℕ, A ^ n * A :=
      tsum_congr fun n ↦ pow_succ A n
    rw [hpow]; abel
  exact ⟨⟨1 - A, ∑' n : ℕ, A ^ n, h1, h2⟩, rfl⟩

/-- The two-sided inverse $(\mathbf{I} - A)^{-1} = \sum_{n=0}^{\infty} A^n$ in a complete normed
ring when $\sum_{n=0}^{\infty} \|A^n\| < \infty$. -/
noncomputable def oneSubInv {α : Type*} [NormedRing α] [CompleteSpace α]
    {A : α} (hA : Summable (fun n : ℕ ↦ ‖A ^ n‖)) : α :=
  ((isUnit_one_sub_of_summable_norm_pow hA).unit⁻¹ : αˣ)

/-- Neumann series expansion `(1 - A)⁻¹ = ∑' n, A ^ n`. -/
lemma oneSubInv_eq_tsum_pow {α : Type*} [NormedRing α] [CompleteSpace α]
    {A : α} (hA : Summable (fun n : ℕ ↦ ‖A ^ n‖)) :
    oneSubInv hA = ∑' n : ℕ, A ^ n := by
  have hu := isUnit_one_sub_of_summable_norm_pow hA
  apply hu.mul_left_cancel
  change (1 - A) * ((isUnit_one_sub_of_summable_norm_pow hA).unit⁻¹ : αˣ) = _
  rw [IsUnit.mul_val_inv]
  have hs : Summable (fun n : ℕ ↦ A ^ n) := hA.of_norm
  rw [sub_mul, one_mul, ← hs.tsum_mul_left, hs.tsum_eq_zero_add, pow_zero]
  have hpow : (∑' n : ℕ, A ^ (n + 1)) = ∑' n : ℕ, A * A ^ n :=
    tsum_congr fun n ↦ pow_succ' A n
  rw [hpow]; abel

lemma one_sub_mul_oneSubInv {α : Type*} [NormedRing α] [CompleteSpace α]
    {A : α} (hA : Summable (fun n : ℕ ↦ ‖A ^ n‖)) :
    (1 - A) * oneSubInv hA = 1 :=
  IsUnit.mul_val_inv _

lemma oneSubInv_mul_one_sub {α : Type*} [NormedRing α] [CompleteSpace α]
    {A : α} (hA : Summable (fun n : ℕ ↦ ‖A ^ n‖)) :
    oneSubInv hA * (1 - A) = 1 :=
  IsUnit.val_inv_mul _

lemma commute_oneSubInv {α : Type*} [NormedRing α] [CompleteSpace α]
    {A : α} (hA : Summable (fun n : ℕ ↦ ‖A ^ n‖)) :
    Commute A (oneSubInv hA) := by
  rw [Commute, SemiconjBy, oneSubInv_eq_tsum_pow hA]
  have hs := hA.of_norm
  rw [← hs.tsum_mul_left, ← hs.tsum_mul_right]
  exact tsum_congr fun n ↦ (pow_succ' A n).symm.trans (pow_succ A n)

lemma summable_matrix_entry {L N : Type*} [Fintype L] [Fintype N]
    {f : ℕ → Matrix L N ℝ} (hf : Summable (fun n : ℕ ↦ ‖f n‖)) (i : L) (j : N) :
    Summable (fun n : ℕ ↦ f n i j) :=
  (hf.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun n ↦ by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm (f n) i j)).of_abs

lemma matrix_tsum_apply {L N : Type*} {f : ℕ → Matrix L N ℝ} (hf : Summable f)
    (i : L) (j : N) : (∑' n : ℕ, f n) i j = ∑' n : ℕ, f n i j := by
  have hcont : Continuous (fun A : L → N → ℝ ↦ A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  let ev : (L → N → ℝ) →+ ℝ := ⟨⟨fun A ↦ A i j, rfl⟩, fun _ _ ↦ rfl⟩
  exact ((hf : Summable (fun n ↦ (f n : L → N → ℝ))).hasSum.map ev hcont).tsum_eq.symm

lemma tsum_matrix_mul_right {L N K : Type*} [Fintype L] [Fintype N] [Finite K]
    {f : ℕ → Matrix L N ℝ} (hf : Summable (fun n : ℕ ↦ ‖f n‖)) (B : Matrix N K ℝ) :
    (∑' n : ℕ, f n * B) = (∑' n : ℕ, f n) * B := by
  let := Fintype.ofFinite K
  have hprod : Summable (fun n : ℕ ↦ f n * B) :=
    ((hf.mul_right ‖B‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ Matrix.linfty_opNorm_mul _ _)).of_norm
  ext i j
  rw [matrix_tsum_apply hprod i j, Matrix.mul_apply]
  simp only [Matrix.mul_apply, matrix_tsum_apply hf.of_norm]
  rw [Summable.tsum_finsetSum (fun r _ ↦ (summable_matrix_entry hf i r).mul_right _)]
  exact Finset.sum_congr rfl fun r _ ↦ Summable.tsum_mul_right _ (summable_matrix_entry hf i r)

lemma tsum_matrix_mul_left {L N K : Type*} [Finite L] [Fintype N] [Fintype K]
    (A : Matrix L N ℝ) {g : ℕ → Matrix N K ℝ} (hg : Summable (fun n : ℕ ↦ ‖g n‖)) :
    (∑' n : ℕ, A * g n) = A * (∑' n : ℕ, g n) := by
  let := Fintype.ofFinite L
  have hprod : Summable (fun n : ℕ ↦ A * g n) :=
    ((hg.mul_left ‖A‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ Matrix.linfty_opNorm_mul _ _)).of_norm
  ext i j
  rw [matrix_tsum_apply hprod i j, Matrix.mul_apply]
  simp only [Matrix.mul_apply, matrix_tsum_apply hg.of_norm]
  rw [Summable.tsum_finsetSum (fun r _ ↦ (summable_matrix_entry hg r j).mul_left _)]
  exact Finset.sum_congr rfl fun r _ ↦ Summable.tsum_mul_left _ (summable_matrix_entry hg r j)

omit [DecidableEq M'] in
lemma summable_passageRightProb_one {P_M : Matrix M M ℝ} {P_MM' : Matrix M M' ℝ}
    {P_M'M : Matrix M' M ℝ} {P_M' : Matrix M' M' ℝ}
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM : Summable (fun n : ℕ ↦ ‖P_M ^ n‖)) (m : ℕ) :
    Summable (fun n : ℕ ↦
      (n : ℝ) ^ m • passageRightProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 n) := by
  classical
  have hdom : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ m * (‖P_M ^ n‖ * ‖P_MM'‖)) := by
    have hbin : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ m * (‖P_M ^ n‖ * ‖P_MM'‖)) =
        fun n : ℕ ↦ ∑ r ∈ Finset.range (m + 1),
          ((m.choose r : ℝ) * ‖P_MM'‖) * ((n : ℝ) ^ r * ‖P_M ^ n‖) := by
      ext n; push_cast; rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
    rw [hbin]
    exact summable_sum fun r _ ↦ (summable_pow_mul_norm_pow_of_summable_norm_pow hPM r).mul_left _
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [passageRightProb_one P_M P_MM' P_M'M P_M' hP (by omega : 1 ≤ n + 1), Nat.add_sub_cancel,
    norm_smul, norm_pow, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mul _ _) (by positivity)

omit [DecidableEq M] in
lemma summable_recurrenceLeftProb_one {P_M : Matrix M M ℝ} {P_MM' : Matrix M M' ℝ}
    {P_M'M : Matrix M' M ℝ} {P_M' : Matrix M' M' ℝ}
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM' : Summable (fun n : ℕ ↦ ‖P_M' ^ n‖)) (m : ℕ) :
    Summable (fun n : ℕ ↦
      (n : ℝ) ^ m • recurrenceLeftProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 n) := by
  classical
  have hdom : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ m * (‖P_MM'‖ * ‖P_M' ^ n‖ * ‖P_M'M‖)) := by
    have hbin : (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ m * (‖P_MM'‖ * ‖P_M' ^ n‖ * ‖P_M'M‖)) =
        fun n : ℕ ↦ ∑ r ∈ Finset.range (m + 1),
          ((m.choose r : ℝ) * (2 : ℝ) ^ (m - r) * ‖P_MM'‖ * ‖P_M'M‖) *
            ((n : ℝ) ^ r * ‖P_M' ^ n‖) := by
      ext n; push_cast; rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
    rw [hbin]
    exact summable_sum fun r _ ↦
      (summable_pow_mul_norm_pow_of_summable_norm_pow hPM' r).mul_left _
  rw [← summable_nat_add_iff 2]
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [recurrenceLeftProb_one_of_two_le P_M P_MM' P_M'M P_M' hP (by omega : 2 ≤ n + 2),
    Nat.add_sub_cancel, norm_smul, norm_pow, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))) (by positivity)

/-! ### Recursive moment identities (Lemma 3.2) and closed forms (Theorem 3.3) -/

omit [DecidableEq M'] in
/-- Lemma 3.2a:
$M_0(\mathcal{N}_1) = (\mathbf{I} - \mathbf{P}_M)^{-1} \cdot \mathbf{P}_{M\overline{M}}$. -/
theorem passageRightMoment_one_zero (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM : Summable (fun n : ℕ ↦ ‖P_M ^ n‖)) :
    passageRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 0 =
      oneSubInv hPM * P_MM' := by
  classical
  have hs := summable_passageRightProb_one hP hPM 0
  rw [passageRightMoment, hs.tsum_eq_zero_add, passageRightProb_zero]
  simp only [pow_zero, one_smul, zero_add]
  have hterm : (fun n : ℕ ↦
      passageRightProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 (n + 1)) =
      fun n : ℕ ↦ P_M ^ n * P_MM' := funext fun n ↦ by
    simpa using passageRightProb_one P_M P_MM' P_M'M P_M' hP (by omega : 1 ≤ n + 1)
  rw [hterm, tsum_matrix_mul_right hPM, oneSubInv_eq_tsum_pow hPM]
  rfl

omit [DecidableEq M'] in
/-- Lemma 3.2b: for $m \ge 1$,
$M_m(\mathcal{N}_1) = (\mathbf{I} - \mathbf{P}_M)^{-1} \cdot \left(\mathbf{P}_{M\overline{M}} +
\mathbf{P}_M \cdot \sum_{j=0}^{m-1} \binom{m}{j} M_j(\mathcal{N}_1)\right)$. -/
theorem passageRightMoment_one_succ (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM : Summable (fun n : ℕ ↦ ‖P_M ^ n‖)) (m : ℕ) :
    passageRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 (m + 1) =
      oneSubInv hPM *
        (P_MM' + P_M * ∑ j ∈ Finset.range (m + 1),
          ((m + 1).choose j : ℝ) •
            passageRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 j) := by
  classical
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  have hs_succ := summable_passageRightProb_one hP hPM (m + 1)
  have hs_j (j : ℕ) := summable_passageRightProb_one hP hPM j
  have hrec : (1 - P_M) * passageRightMoment P hP 1 (m + 1) =
      P_MM' + P_M * ∑ j ∈ Finset.range (m + 1),
        ((m + 1).choose j : ℝ) • passageRightMoment P hP 1 j := by
    have hsplit : passageRightMoment P hP 1 (m + 1) =
        P_MM' + P_M * ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (m + 1) •
          passageRightProb P hP 1 (n + 1) := by
      rw [passageRightMoment, hs_succ.tsum_eq_zero_add, passageRightProb_zero, smul_zero, zero_add]
      have h0 : ((0 + 1 : ℕ) : ℝ) ^ (m + 1) • passageRightProb P hP 1 (0 + 1) = P_MM' := by
        have h1 := passageRightProb_one P_M P_MM' P_M'M P_M' hP (by omega : 1 ≤ 1)
        simpa using h1
      have htail :
          (∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (m + 1) • passageRightProb P hP 1 (n + 1 + 1)) =
            P_M * ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (m + 1) • passageRightProb P hP 1 (n + 1) := by
        have hsum_shift : Summable (fun n : ℕ ↦
            ‖((n + 1 + 1 : ℕ) : ℝ) ^ (m + 1) • passageRightProb P hP 1 (n + 1)‖) := by
          have hdom : Summable (fun n : ℕ ↦
              ((2 : ℝ) ^ (m + 1)) *
                ‖((n + 1 : ℕ) : ℝ) ^ (m + 1) • passageRightProb P hP 1 (n + 1)‖) :=
            ((summable_nat_add_iff 1).mpr hs_succ).norm.mul_left _
          refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
          rw [norm_smul, norm_smul, norm_pow, norm_pow, Real.norm_natCast, Real.norm_natCast,
            ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hle : ((n + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
          calc ((n + 1 + 1 : ℕ) : ℝ) ^ (m + 1)
              ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ (m + 1) := pow_le_pow_left₀ (by positivity) hle _
            _ = 2 ^ (m + 1) * ((n + 1 : ℕ) : ℝ) ^ (m + 1) := mul_pow _ _ _
        rw [← tsum_matrix_mul_left P_M hsum_shift]
        refine tsum_congr fun n ↦ ?_
        have h1 := passageRightProb_one P_M P_MM' P_M'M P_M' hP (by omega : 1 ≤ n + 1 + 1)
        have h2 := passageRightProb_one P_M P_MM' P_M'M P_M' hP (by omega : 1 ≤ n + 1)
        simp only [Nat.add_sub_cancel] at h1 h2
        rw [h1, h2, pow_succ' P_M n, Matrix.mul_assoc P_M (P_M ^ n) P_MM', Matrix.mul_smul]
      calc (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (m + 1) • passageRightProb P hP 1 (n + 1))
          = ((0 + 1 : ℕ) : ℝ) ^ (m + 1) • passageRightProb P hP 1 (0 + 1) +
              ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (m + 1) •
                passageRightProb P hP 1 (n + 1 + 1) :=
            ((summable_nat_add_iff 1).mpr hs_succ).tsum_eq_zero_add
        _ = P_MM' + P_M * ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (m + 1) •
              passageRightProb P hP 1 (n + 1) := by
            rw [h0, htail]
    have hbin : (∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (m + 1) • passageRightProb P hP 1 (n + 1)) =
        passageRightMoment P hP 1 (m + 1) + ∑ j ∈ Finset.range (m + 1),
          ((m + 1).choose j : ℝ) • passageRightMoment P hP 1 j := by
      have hterm : (fun n : ℕ ↦ ((n + 1 + 1 : ℕ) : ℝ) ^ (m + 1) • passageRightProb P hP 1 (n + 1)) =
          fun n : ℕ ↦ ∑ j ∈ Finset.range (m + 2),
            ((m + 1).choose j : ℝ) • (((n + 1 : ℕ) : ℝ) ^ j • passageRightProb P hP 1 (n + 1)) := by
        have hsum_smul (s : Finset ℕ) (f : ℕ → ℝ) (A : Matrix M M' ℝ) :
            (∑ j ∈ s, f j) • A = ∑ j ∈ s, f j • A := by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, add_smul, ih]
        ext n
        have hp : (((n + 1 + 1 : ℕ) : ℝ) ^ (m + 1)) =
            ∑ j ∈ Finset.range (m + 2),
              ((n + 1 : ℕ) : ℝ) ^ j * (1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) := by
          rw [show ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
          exact add_pow _ _ _
        rw [hp, hsum_smul (Finset.range (m + 2))
          (fun j ↦ ((n + 1 : ℕ) : ℝ) ^ j * (1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ))
          (passageRightProb P hP 1 (n + 1))]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hterm,
        Summable.tsum_finsetSum (s := Finset.range (m + 2))
          (f := fun j n ↦
            ((m + 1).choose j : ℝ) • (((n + 1 : ℕ) : ℝ) ^ j • passageRightProb P hP 1 (n + 1)))
          fun j _ ↦ ((summable_nat_add_iff 1).mpr (hs_j j)).const_smul _,
        Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, add_comm]
      have hmoment_shift (j : ℕ) :
          (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ j • passageRightProb P hP 1 (n + 1)) =
            passageRightMoment P hP 1 j := by
        have h0 := (hs_j j).tsum_eq_zero_add
        rw [passageRightProb_zero, smul_zero, zero_add] at h0
        exact h0.symm
      congr 1
      · simp only [one_smul]
        exact hmoment_shift (m + 1)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [((summable_nat_add_iff 1).mpr (hs_j j)).tsum_const_smul, hmoment_shift]
    calc (1 - P_M) * passageRightMoment P hP 1 (m + 1)
        = passageRightMoment P hP 1 (m + 1) - P_M * passageRightMoment P hP 1 (m + 1) := by
          rw [Matrix.sub_mul, Matrix.one_mul]
      _ = (P_MM' + P_M * ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (m + 1) •
            passageRightProb P hP 1 (n + 1)) -
            P_M * passageRightMoment P hP 1 (m + 1) := by rw [← hsplit]
      _ = P_MM' + P_M * ∑ j ∈ Finset.range (m + 1),
            ((m + 1).choose j : ℝ) • passageRightMoment P hP 1 j := by
          rw [hbin, Matrix.mul_add]; abel
  calc passageRightMoment P hP 1 (m + 1)
      = (oneSubInv hPM * (1 - P_M)) * passageRightMoment P hP 1 (m + 1) := by
        rw [oneSubInv_mul_one_sub, Matrix.one_mul]
    _ = oneSubInv hPM * ((1 - P_M) * passageRightMoment P hP 1 (m + 1)) := by
        rw [Matrix.mul_assoc]
    _ = oneSubInv hPM * (P_MM' + P_M * ∑ j ∈ Finset.range (m + 1),
          ((m + 1).choose j : ℝ) • passageRightMoment P hP 1 j) := by rw [hrec]

omit [DecidableEq M] in
/-- Lemma 3.2c: for $m \ge 0$,
$M_m(\mathcal{R}_1) = \mathbf{P}_M + \mathbf{P}_{M\overline{M}} \cdot
\sum_{j=0}^{m} \binom{m}{j} M_j(\overline{\mathcal{N}}_1)$. -/
theorem recurrenceLeftMoment_one_eq_sum (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM' : Summable (fun n : ℕ ↦ ‖P_M' ^ n‖)) (m : ℕ) :
    recurrenceLeftMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 m =
      P_M + P_MM' * ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) •
          passageLeftMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 j := by
  classical
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  have hs := summable_recurrenceLeftProb_one hP hPM' m
  have hswap : P.submatrix Sum.swap Sum.swap = blockTransitionMatrix P_M' P_M'M P_MM' P_M :=
    Matrix.fromBlocks_submatrix_sum_swap_sum_swap P_M P_MM' P_M'M P_M'
  have hswap_stoch : IsStochasticMatrix (P.submatrix Sum.swap Sum.swap) :=
    ⟨fun x y ↦ hP.nonneg _ _, fun x ↦ by
      simpa [Matrix.submatrix_apply, Fintype.sum_sum_type, add_comm] using hP.row_sum (Sum.swap x)⟩
  have hs_left (j : ℕ) : Summable (fun n : ℕ ↦ (n : ℝ) ^ j • passageLeftProb P hP 1 n) := by
    have hgen : ∀ (Q : Matrix (M' ⊕ M) (M' ⊕ M) ℝ) (hQ : IsStochasticMatrix Q),
        Q = blockTransitionMatrix P_M' P_M'M P_MM' P_M →
          Summable (fun n : ℕ ↦ (n : ℝ) ^ j • passageRightProb Q hQ 1 n) := by
      rintro _ hQ rfl; exact summable_passageRightProb_one hQ hPM' j
    exact hgen (P.submatrix Sum.swap Sum.swap) hswap_stoch hswap
  rw [recurrenceLeftMoment, hs.tsum_eq_zero_add, recurrenceLeftProb_zero, smul_zero, zero_add,
    ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
  have h1 : ((0 + 1 : ℕ) : ℝ) ^ m • recurrenceLeftProb P hP 1 (0 + 1) = P_M := by
    simpa using recurrenceLeftProb_one_one P_M P_MM' P_M'M P_M' hP
  have htail : (∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ m • recurrenceLeftProb P hP 1 (n + 1 + 1)) =
      P_MM' * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) • passageLeftMoment P hP 1 j := by
    have hrewrite :
        (fun n : ℕ ↦ ((n + 1 + 1 : ℕ) : ℝ) ^ m • recurrenceLeftProb P hP 1 (n + 1 + 1)) =
          fun n : ℕ ↦ P_MM' * ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) • (((n + 1 : ℕ) : ℝ) ^ j • passageLeftProb P hP 1 (n + 1)) := by
      ext n
      rw [recurrenceLeftProb_one_eq_mul_passageLeftProb P_M P_MM' P_M'M P_M' hP
        (by omega : 2 ≤ n + 1 + 1), Nat.add_sub_cancel, ← Matrix.mul_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [Nat.cast_add, Nat.cast_one, add_pow]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hrewrite,
      tsum_matrix_mul_left P_MM'
        (summable_sum fun j _ ↦ ((summable_nat_add_iff 1).mpr (hs_left j)).const_smul _).norm,
      Summable.tsum_finsetSum (s := Finset.range (m + 1))
        fun j _ ↦ ((summable_nat_add_iff 1).mpr (hs_left j)).const_smul _]
    congr 1
    refine Matrix.ext fun i k ↦ ?_
    simp only [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsumj : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ j • passageLeftProb P hP 1 (n + 1)) :=
      (summable_nat_add_iff 1).mpr (hs_left j)
    rw [matrix_tsum_apply (hsumj.const_smul _) i k]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Summable.tsum_mul_left
      (f := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ j * passageLeftProb P hP 1 (n + 1) i k)
      _ (summable_matrix_entry hsumj.norm i k)]
    congr 1
    have hz : passageLeftProb P hP 1 0 = 0 := passageRightProb_zero _ _ 1
    have h0 : (((0 : ℕ) : ℝ) ^ j • passageLeftProb P hP 1 0) i k = 0 := by
      rw [hz]; simp
    have hshift := (summable_matrix_entry (hs_left j).norm i k).tsum_eq_zero_add
    simp only [Matrix.smul_apply, smul_eq_mul] at h0 hshift
    rw [h0, zero_add] at hshift
    rw [passageLeftMoment_def, matrix_tsum_apply (hs_left j) i k]
    exact hshift.symm
  rw [h1, htail]

omit [DecidableEq M'] in
/-- Theorem 3.3a: for $m \ge 0$,
$M_m(\mathcal{N}_1) = \sum_{j=0}^{m} b_{m, j, 1} \cdot \mathbf{P}_M^j \cdot
(\mathbf{I} - \mathbf{P}_M)^{-j-1} \cdot \mathbf{P}_{M\overline{M}}$. -/
theorem passageRightMoment_one (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM : Summable (fun n : ℕ ↦ ‖P_M ^ n‖)) (m : ℕ) :
    passageRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 m =
      ∑ j ∈ Finset.range (m + 1), momentStirlingSecond m j (1 : ℝ) •
        (P_M ^ j * (oneSubInv hPM) ^ (j + 1) * P_MM') := by
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      simpa [momentStirlingSecond_zero_zero] using
        passageRightMoment_one_zero P_M P_MM' P_M'M P_M' hP hPM
    | succ m =>
      rw [passageRightMoment_one_succ P_M P_MM' P_M'M P_M' hP hPM m]
      have hinner : ∑ j ∈ Finset.range (m + 1),
          ((m + 1).choose j : ℝ) • passageRightMoment P hP 1 j =
          ∑ r ∈ Finset.range (m + 1), momentStirlingSecond (m + 1) (r + 1) (1 : ℝ) •
            (P_M ^ r * (oneSubInv hPM) ^ (r + 1) * P_MM') := by
        refine Matrix.ext fun i k ↦ ?_
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        have hsub_ih : ∀ j ∈ Finset.range (m + 1),
            ((m + 1).choose j : ℝ) * passageRightMoment P hP 1 j i k =
              ∑ r ∈ Finset.range (m + 1),
                (((m + 1).choose j : ℝ) * momentStirlingSecond j r (1 : ℝ)) *
                  (P_M ^ r * (oneSubInv hPM) ^ (r + 1) * P_MM') i k := fun j hj ↦ by
          have hjm : j < m + 1 := Finset.mem_range.mp hj
          rw [ih j hjm]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
          refine Finset.sum_subset
            (f := fun r ↦ (((m + 1).choose j : ℝ) * momentStirlingSecond j r (1 : ℝ)) *
              (P_M ^ r * (oneSubInv hPM) ^ (r + 1) * P_MM') i k)
            (Finset.range_mono (Nat.succ_le_of_lt hjm)) fun r _ hr_not ↦ ?_
          have hjr : j < r := by
            have : ¬r < j + 1 := fun hlt ↦ hr_not (Finset.mem_range.mpr hlt)
            omega
          rw [momentStirlingSecond_eq_zero_of_lt hjr]; ring
        rw [Finset.sum_congr rfl hsub_ih, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_mul, momentStirlingSecond_succ_right_eq_sum]
      rw [hinner, Matrix.mul_add, Finset.sum_range_succ' _ (m + 1),
        momentStirlingSecond_zero_right, add_comm]
      congr 1
      · refine Matrix.ext fun i k ↦ ?_
        simp only [Matrix.mul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hmat : P_M * (momentStirlingSecond (m + 1) (r + 1) (1 : ℝ) •
              (P_M ^ r * oneSubInv hPM ^ (r + 1) * P_MM')) =
            momentStirlingSecond (m + 1) (r + 1) (1 : ℝ) •
              (P_M ^ (r + 1) * oneSubInv hPM ^ (r + 1) * P_MM') := by
          rw [Matrix.mul_smul]
          congr 1
          calc P_M * (P_M ^ r * oneSubInv hPM ^ (r + 1) * P_MM')
              = (P_M * P_M ^ r) * oneSubInv hPM ^ (r + 1) * P_MM' := by
                simp only [Matrix.mul_assoc]
            _ = P_M ^ (r + 1) * oneSubInv hPM ^ (r + 1) * P_MM' := by rw [← pow_succ']
        have hmat2 : oneSubInv hPM * (P_M * (momentStirlingSecond (m + 1) (r + 1) (1 : ℝ) •
              (P_M ^ r * oneSubInv hPM ^ (r + 1) * P_MM'))) =
            momentStirlingSecond (m + 1) (r + 1) (1 : ℝ) •
              (P_M ^ (r + 1) * oneSubInv hPM ^ (r + 1 + 1) * P_MM') := by
          rw [hmat, Matrix.mul_smul]
          congr 1
          calc oneSubInv hPM * (P_M ^ (r + 1) * oneSubInv hPM ^ (r + 1) * P_MM')
              = (oneSubInv hPM * P_M ^ (r + 1)) * oneSubInv hPM ^ (r + 1) * P_MM' := by
                simp only [Matrix.mul_assoc]
            _ = (P_M ^ (r + 1) * oneSubInv hPM) * oneSubInv hPM ^ (r + 1) * P_MM' := by
                rw [((commute_oneSubInv hPM).symm.pow_right (r + 1)).eq]
            _ = P_M ^ (r + 1) * (oneSubInv hPM * oneSubInv hPM ^ (r + 1)) * P_MM' := by
                simp only [Matrix.mul_assoc]
            _ = P_M ^ (r + 1) * oneSubInv hPM ^ (r + 1 + 1) * P_MM' := by rw [← pow_succ']
        rw [hmat2, Matrix.smul_apply, smul_eq_mul]
      · simp

omit [DecidableEq M] in
/-- Theorem 3.3b: for $m \ge 0$,
$M_m(\mathcal{R}_1) = \mathbf{P}_M + \mathbf{P}_{M\overline{M}} \cdot
\sum_{j=0}^{m} b_{m, j, 2} \cdot \mathbf{P}_{\overline{M}}^j \cdot
(\mathbf{I} - \mathbf{P}_{\overline{M}})^{-j-1} \cdot \mathbf{P}_{\overline{M}M}$. -/
theorem recurrenceLeftMoment_one (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM' : Summable (fun n : ℕ ↦ ‖P_M' ^ n‖)) (m : ℕ) :
    recurrenceLeftMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 m =
      P_M + P_MM' * ∑ j ∈ Finset.range (m + 1), momentStirlingSecond m j (2 : ℝ) •
        (P_M' ^ j * (oneSubInv hPM') ^ (j + 1) * P_M'M) := by
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  have hswap : P.submatrix Sum.swap Sum.swap = blockTransitionMatrix P_M' P_M'M P_MM' P_M :=
    Matrix.fromBlocks_submatrix_sum_swap_sum_swap P_M P_MM' P_M'M P_M'
  have hswap_stoch : IsStochasticMatrix (P.submatrix Sum.swap Sum.swap) :=
    ⟨fun x y ↦ hP.nonneg _ _, fun x ↦ by
      simpa [Matrix.submatrix_apply, Fintype.sum_sum_type, add_comm] using hP.row_sum (Sum.swap x)⟩
  rw [recurrenceLeftMoment_one_eq_sum P_M P_MM' P_M'M P_M' hP hPM' m]
  congr 2
  have hleft (j : ℕ) : passageLeftMoment P hP 1 j =
      ∑ r ∈ Finset.range (j + 1), momentStirlingSecond j r (1 : ℝ) •
        (P_M' ^ r * (oneSubInv hPM') ^ (r + 1) * P_M'M) := by
    have hgen : ∀ (Q : Matrix (M' ⊕ M) (M' ⊕ M) ℝ) (hQ : IsStochasticMatrix Q),
        Q = blockTransitionMatrix P_M' P_M'M P_MM' P_M →
          passageRightMoment Q hQ 1 j =
            ∑ r ∈ Finset.range (j + 1), momentStirlingSecond j r (1 : ℝ) •
              (P_M' ^ r * (oneSubInv hPM') ^ (r + 1) * P_M'M) := by
      rintro _ hQ rfl; exact passageRightMoment_one P_M' P_M'M P_MM' P_M hQ hPM' j
    exact hgen (P.submatrix Sum.swap Sum.swap) hswap_stoch hswap
  refine Matrix.ext fun i k ↦ ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hsub : ∀ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * passageLeftMoment P hP 1 j i k =
        ∑ r ∈ Finset.range (m + 1),
          ((m.choose j : ℝ) * momentStirlingSecond j r (1 : ℝ)) *
            (P_M' ^ r * (oneSubInv hPM') ^ (r + 1) * P_M'M) i k :=
    fun j hj ↦ by
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hleft j]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
      refine Finset.sum_subset
        (f := fun r ↦ ((m.choose j : ℝ) * momentStirlingSecond j r (1 : ℝ)) *
          (P_M' ^ r * (oneSubInv hPM') ^ (r + 1) * P_M'M) i k)
        (Finset.range_mono (Nat.succ_le_succ hjm)) fun r _ hr_not ↦ ?_
      have hjr : j < r := by
        have : ¬r < j + 1 := fun hlt ↦ hr_not (Finset.mem_range.mpr hlt)
        omega
      rw [momentStirlingSecond_eq_zero_of_lt hjr]; ring
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_mul, ← momentStirlingSecond_add_one_eq_sum m r (1 : ℝ)]
  norm_num

end FirstPassageMoments

end Papers.arxiv_2206_08837
