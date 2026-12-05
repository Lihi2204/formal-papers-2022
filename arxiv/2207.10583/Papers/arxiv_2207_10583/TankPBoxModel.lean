module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Miralles-Dolz, Ander Gray, Edoardo
   Patelli, Scott Ferson, "Correlated Boolean Operators for Uncertainty Logic",
   arXiv:2207.10583, https://arxiv.org/abs/2207.10583, DOI:
   https://doi.org/10.1007/978-3-031-08971-8_64. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10583.PressureTankFaultTree
public import TauCeti.Probability.Distributions.Binomial.Tail

import Mathlib.Tactic

/-!
# Tank Probability Box Model and Rational Binomial Certificates (Section 5.2, Tables 3 & 6)

Provides the probability-box models and computable rational binomial approximants used in
Section 5.2 (Table 6):
* Computable `@[expose]` rational helpers `chooseQ`, `onePlusPowTrunc`, `oneSubPowUpperQ`,
  `oneSubPowLowerQ`, `knLowerQ`, `knLowerUpperQ`, and `knUpperLowerQ`.
* Rigorous rational-to-real bounds against `(knCBox k n).lower` and `(knCBox k n).upper`.
* Interval probability box `intervalProbBox` (`IsUnitProbBox`, almost-sure `[a, b]` enclosure).
* `IsTankPBoxModel` and `IsTankIndepPBoxModel` (upper-level independence of `(R, K₁, K₂)`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2207_10583

/-! ### 1. Rational Binomial Approximation Functions (Computable) -/

/-- Computable rational sum `∑_{i < n} f i` via structural recursion on `n` for fast kernel
reduction. -/
@[expose] def sumUpToQ (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => sumUpToQ f n + f n

/-- Exact rational binomial coefficient `C(n, k)` computed by recurrence. -/
@[expose] def chooseQ (n : ℕ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => chooseQ n k * ((n - k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ)

/-- Truncated binomial sum `∑_{i=0}^{min d q} C(q, i) * p^i ≤ (1 + p)^q`. -/
@[expose] def onePlusPowTrunc (q d : ℕ) (p : ℚ) : ℚ :=
  sumUpToQ (fun i ↦ chooseQ q i * p ^ i) (min (d + 1) (q + 1))

/-- Rational upper bound on `(1 - p)^m` using `(1 - p) * (1 + p) ≤ 1` in `chunks` blocks. -/
@[expose] def oneSubPowUpperQ (m chunks d : ℕ) (p : ℚ) : ℚ :=
  (1 / onePlusPowTrunc (m / chunks) d p) ^ chunks

/-- Rational lower bound on `(1 - p)^m` via Bernoulli's inequality in `chunks` blocks. -/
@[expose] def oneSubPowLowerQ (m chunks : ℕ) (p : ℚ) : ℚ :=
  (max 0 (1 - ((m / chunks : ℕ) : ℚ) * p)) ^ chunks * max 0 (1 - ((m % chunks : ℕ) : ℚ) * p)

/-- Certified rational lower bound on `(knCBox k n).lower p`. -/
@[expose] def knLowerQ (k n chunks d : ℕ) (p : ℚ) : ℚ :=
  1 - sumUpToQ (fun j ↦ chooseQ n j * p ^ j * oneSubPowUpperQ (n - j) chunks d p) (k + 1)

/-- Certified rational upper bound on `(knCBox k n).lower p`. -/
@[expose] def knLowerUpperQ (k n chunks : ℕ) (p : ℚ) : ℚ :=
  1 - sumUpToQ (fun j ↦ chooseQ n j * p ^ j * oneSubPowLowerQ (n - j) chunks p) (k + 1)

/-- Certified rational lower bound on `(knCBox k n).upper p`. -/
@[expose] def knUpperLowerQ (k n chunks d : ℕ) (p : ℚ) : ℚ :=
  1 - sumUpToQ (fun j ↦ chooseQ n j * p ^ j * oneSubPowUpperQ (n - j) chunks d p) k

theorem sumUpToQ_zero (f : ℕ → ℚ) : sumUpToQ f 0 = 0 := by rfl

theorem sumUpToQ_succ (f : ℕ → ℚ) (n : ℕ) : sumUpToQ f (n + 1) = sumUpToQ f n + f n := by rfl

theorem chooseQ_zero (n : ℕ) : chooseQ n 0 = 1 := by rfl

theorem chooseQ_succ (n k : ℕ) :
    chooseQ n (k + 1) = chooseQ n k * ((n - k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) := by rfl

theorem onePlusPowTrunc_def (q d : ℕ) (p : ℚ) :
    onePlusPowTrunc q d p = sumUpToQ (fun i ↦ chooseQ q i * p ^ i) (min (d + 1) (q + 1)) := by
  rfl

theorem oneSubPowUpperQ_def (m chunks d : ℕ) (p : ℚ) :
    oneSubPowUpperQ m chunks d p = (1 / onePlusPowTrunc (m / chunks) d p) ^ chunks := by rfl

theorem oneSubPowLowerQ_def (m chunks : ℕ) (p : ℚ) :
    oneSubPowLowerQ m chunks p =
      (max 0 (1 - ((m / chunks : ℕ) : ℚ) * p)) ^ chunks *
        max 0 (1 - ((m % chunks : ℕ) : ℚ) * p) := by rfl

theorem knLowerQ_def (k n chunks d : ℕ) (p : ℚ) :
    knLowerQ k n chunks d p =
      1 - sumUpToQ (fun j ↦ chooseQ n j * p ^ j * oneSubPowUpperQ (n - j) chunks d p)
        (k + 1) := by rfl

theorem knLowerUpperQ_def (k n chunks : ℕ) (p : ℚ) :
    knLowerUpperQ k n chunks p =
      1 - sumUpToQ (fun j ↦ chooseQ n j * p ^ j * oneSubPowLowerQ (n - j) chunks p)
        (k + 1) := by rfl

theorem knUpperLowerQ_def (k n chunks d : ℕ) (p : ℚ) :
    knUpperLowerQ k n chunks d p =
      1 - sumUpToQ (fun j ↦ chooseQ n j * p ^ j * oneSubPowUpperQ (n - j) chunks d p) k := by
  rfl

noncomputable section

/-! ### 2. Binomial Polynomial Bound Lemmas -/

/-- `sumUpToQ f n` equals the `Finset.range n` sum `∑ i ∈ Finset.range n, f i`. -/
theorem sumUpToQ_eq_sum_range (f : ℕ → ℚ) (n : ℕ) :
    sumUpToQ f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumUpToQ]
  | succ n ih => rw [sumUpToQ, ih, Finset.sum_range_succ]

/-- `chooseQ n k` cast to `ℝ` equals `(n.choose k : ℝ)`. -/
theorem chooseQ_eq_choose (n k : ℕ) : (chooseQ n k : ℝ) = (n.choose k : ℝ) := by
  have hq : chooseQ n k = (n.choose k : ℚ) := by
    induction k with
    | zero => simp [chooseQ]
    | succ k ih =>
      rw [chooseQ, ih]
      have hmul := Nat.choose_succ_right_eq n k
      have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [div_eq_iff hk]
      exact_mod_cast hmul.symm
  exact_mod_cast hq

private lemma onePlusPowTrunc_bounds (q d : ℕ) {p : ℚ} (hp : 0 ≤ (p : ℝ)) :
    (1 : ℝ) ≤ (onePlusPowTrunc q d p : ℝ) ∧
      (onePlusPowTrunc q d p : ℝ) ≤ (1 + (p : ℝ)) ^ q := by
  have hsum_eq : (onePlusPowTrunc q d p : ℝ) =
      ∑ i ∈ Finset.range (min (d + 1) (q + 1)), (q.choose i : ℝ) * (p : ℝ) ^ i := by
    simp only [onePlusPowTrunc, sumUpToQ_eq_sum_range, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
      chooseQ_eq_choose]
  rw [hsum_eq]
  have hnonneg : ∀ i ∈ Finset.range (q + 1), (0 : ℝ) ≤ (q.choose i : ℝ) * (p : ℝ) ^ i :=
    fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp i)
  have hmem0 : 0 ∈ Finset.range (min (d + 1) (q + 1)) :=
    Finset.mem_range.mpr (lt_min (Nat.succ_pos _) (Nat.succ_pos _))
  have hsub : Finset.range (min (d + 1) (q + 1)) ⊆ Finset.range (q + 1) :=
    Finset.range_mono (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · calc (1 : ℝ) = (q.choose 0 : ℝ) * (p : ℝ) ^ 0 := by simp
      _ ≤ ∑ i ∈ Finset.range (min (d + 1) (q + 1)), (q.choose i : ℝ) * (p : ℝ) ^ i :=
          Finset.single_le_sum (fun i hi ↦ hnonneg i (hsub hi)) hmem0
  · calc ∑ i ∈ Finset.range (min (d + 1) (q + 1)), (q.choose i : ℝ) * (p : ℝ) ^ i
        ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * (p : ℝ) ^ i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ hnonneg i hi
      _ = ((p : ℝ) + 1) ^ q := by
          rw [add_pow]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (1 + (p : ℝ)) ^ q := by ring

/-- Rational upper bound `(1 - p) ^ m ≤ oneSubPowUpperQ m chunks d p` on `[0, 1]`. -/
theorem oneSubPowUpperQ_sound (m chunks d : ℕ) {p : ℚ} (hp0 : 0 ≤ (p : ℝ)) (hp1 : (p : ℝ) ≤ 1) :
    (1 - (p : ℝ)) ^ m ≤ (oneSubPowUpperQ m chunks d p : ℝ) := by
  have hT := onePlusPowTrunc_bounds (m / chunks) d hp0
  have h1p_pos : (0 : ℝ) < (onePlusPowTrunc (m / chunks) d p : ℝ) := by linarith
  have hprod_le : (1 - (p : ℝ)) * (1 + (p : ℝ)) ≤ 1 := by nlinarith [sq_nonneg (p : ℝ)]
  have hblock : (1 - (p : ℝ)) ^ (m / chunks) ≤ (1 / (onePlusPowTrunc (m / chunks) d p : ℝ)) := by
    rw [le_div_iff₀ h1p_pos]
    calc (1 - (p : ℝ)) ^ (m / chunks) * (onePlusPowTrunc (m / chunks) d p : ℝ)
        ≤ (1 - (p : ℝ)) ^ (m / chunks) * (1 + (p : ℝ)) ^ (m / chunks) :=
          mul_le_mul_of_nonneg_left hT.2 (pow_nonneg (sub_nonneg.mpr hp1) _)
      _ = ((1 - (p : ℝ)) * (1 + (p : ℝ))) ^ (m / chunks) := (mul_pow _ _ _).symm
      _ ≤ 1 ^ (m / chunks) := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hp1) (by linarith))
          hprod_le _
      _ = 1 := one_pow _
  have hpow : (1 - (p : ℝ)) ^ ((m / chunks) * chunks) ≤ (oneSubPowUpperQ m chunks d p : ℝ) := by
    have hcast : (oneSubPowUpperQ m chunks d p : ℝ) =
        (1 / (onePlusPowTrunc (m / chunks) d p : ℝ)) ^ chunks := by
      simp [oneSubPowUpperQ]
    rw [hcast, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hp1) _) hblock _
  have hmono : (1 - (p : ℝ)) ^ m ≤ (1 - (p : ℝ)) ^ ((m / chunks) * chunks) :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (sub_le_self 1 hp0) (Nat.div_mul_le_self m chunks)
  exact hmono.trans hpow

/-- Rational lower bound `oneSubPowLowerQ m chunks p ≤ (1 - p) ^ m` for `p ≤ 1`. -/
theorem oneSubPowLowerQ_sound (m chunks : ℕ) {p : ℚ} (hp1 : (p : ℝ) ≤ 1) :
    (oneSubPowLowerQ m chunks p : ℝ) ≤ (1 - (p : ℝ)) ^ m := by
  have hb1 : max (0 : ℝ) (1 - ((m / chunks : ℕ) : ℝ) * p) ≤ (1 - (p : ℝ)) ^ (m / chunks) := by
    refine max_le (pow_nonneg (sub_nonneg.mpr hp1) _) ?_
    simpa [mul_comm, sub_eq_add_neg] using
      one_add_mul_le_pow (a := -(p : ℝ)) (by linarith) (m / chunks)
  have hb2 : max (0 : ℝ) (1 - ((m % chunks : ℕ) : ℝ) * p) ≤ (1 - (p : ℝ)) ^ (m % chunks) := by
    refine max_le (pow_nonneg (sub_nonneg.mpr hp1) _) ?_
    simpa [mul_comm, sub_eq_add_neg] using
      one_add_mul_le_pow (a := -(p : ℝ)) (by linarith) (m % chunks)
  have hpow1 : (max (0 : ℝ) (1 - ((m / chunks : ℕ) : ℝ) * p)) ^ chunks ≤
      ((1 - (p : ℝ)) ^ (m / chunks)) ^ chunks :=
    pow_le_pow_left₀ (le_max_left _ _) hb1 chunks
  have hcast : (oneSubPowLowerQ m chunks p : ℝ) =
      (max (0 : ℝ) (1 - ((m / chunks : ℕ) : ℝ) * p)) ^ chunks *
        max (0 : ℝ) (1 - ((m % chunks : ℕ) : ℝ) * p) := by
    simp [oneSubPowLowerQ]
  rw [hcast]
  calc (max (0 : ℝ) (1 - ((m / chunks : ℕ) : ℝ) * p)) ^ chunks *
        max (0 : ℝ) (1 - ((m % chunks : ℕ) : ℝ) * p)
      ≤ ((1 - (p : ℝ)) ^ (m / chunks)) ^ chunks * (1 - (p : ℝ)) ^ (m % chunks) :=
        mul_le_mul hpow1 hb2 (le_max_left _ _) (pow_nonneg (pow_nonneg (sub_nonneg.mpr hp1) _) _)
    _ = (1 - (p : ℝ)) ^ ((m / chunks) * chunks + m % chunks) := by rw [← pow_mul, ← pow_add]
    _ = (1 - (p : ℝ)) ^ m := by rw [Nat.mul_comm (m / chunks) chunks, Nat.div_add_mod]

private lemma one_sub_sum_binomial_eq {m n : ℕ} (hm : m ≤ n) {p : unitInterval} :
    (1 : ℝ) - ∑ j ∈ Finset.range m, (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (n - j) =
      TauCeti.regularizedIncompleteBeta (m : ℝ) ((n : ℝ) - m + 1) p := by
  rw [← TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta (m := m) (n := n) p]
  have hsplit : Finset.range m ∪ Finset.Icc m n = Finset.range (n + 1) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range m) (Finset.Icc m n) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2
    omega
  have htot : ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (n - j) = 1 := by
    calc ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (n - j)
        = ∑ j ∈ Finset.range (n + 1),
          (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j) * (n.choose j : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ((p : ℝ) + (1 - (p : ℝ))) ^ n := (add_pow _ _ _).symm
      _ = 1 := by simp
  rw [← hsplit, Finset.sum_union hdisj] at htot
  linarith

/-- Certified rational lower bound `knLowerQ k n chunks d p ≤ (knCBox k n).lower p`. -/
theorem knLowerQ_le_knCBox_lower {k n chunks d : ℕ} (hkn : k < n)
    {p : ℚ} (hp0 : 0 ≤ (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (knLowerQ k n chunks d p : ℝ) ≤ (knCBox k n).lower p := by
  let pu : unitInterval := ⟨p, hp0, hp1.le⟩
  have hbeta : (knCBox k n).lower p =
      1 - ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (n - j) := by
    rw [knCBox_lower_eq_beta hkn]
    have h1 := one_sub_sum_binomial_eq (m := k + 1) (n := n) hkn (p := pu)
    simp only [Nat.cast_add, Nat.cast_one] at h1
    rw [show (n : ℝ) - ((k : ℝ) + 1) + 1 = (n : ℝ) - k by ring] at h1
    exact h1.symm
  have hcast : (knLowerQ k n chunks d p : ℝ) =
      1 - ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * (p : ℝ) ^ j *
        (oneSubPowUpperQ (n - j) chunks d p : ℝ) := by
    simp only [knLowerQ, sumUpToQ_eq_sum_range, Rat.cast_sub, Rat.cast_one, Rat.cast_sum,
      Rat.cast_mul, Rat.cast_pow, chooseQ_eq_choose]
  rw [hbeta, hcast]
  refine sub_le_sub_left (Finset.sum_le_sum fun j _ ↦ ?_) 1
  exact mul_le_mul_of_nonneg_left (oneSubPowUpperQ_sound (n - j) chunks d hp0 hp1.le)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))

/-- Certified rational upper bound `(knCBox k n).lower p ≤ knLowerUpperQ k n chunks p`. -/
theorem knCBox_lower_le_knLowerUpperQ {k n chunks : ℕ} (hkn : k < n)
    {p : ℚ} (hp0 : 0 ≤ (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (knCBox k n).lower p ≤ (knLowerUpperQ k n chunks p : ℝ) := by
  let pu : unitInterval := ⟨p, hp0, hp1.le⟩
  have hbeta : (knCBox k n).lower p =
      1 - ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (n - j) := by
    rw [knCBox_lower_eq_beta hkn]
    have h1 := one_sub_sum_binomial_eq (m := k + 1) (n := n) hkn (p := pu)
    simp only [Nat.cast_add, Nat.cast_one] at h1
    rw [show (n : ℝ) - ((k : ℝ) + 1) + 1 = (n : ℝ) - k by ring] at h1
    exact h1.symm
  have hcast : (knLowerUpperQ k n chunks p : ℝ) =
      1 - ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * (p : ℝ) ^ j *
        (oneSubPowLowerQ (n - j) chunks p : ℝ) := by
    simp only [knLowerUpperQ, sumUpToQ_eq_sum_range, Rat.cast_sub, Rat.cast_one, Rat.cast_sum,
      Rat.cast_mul, Rat.cast_pow, chooseQ_eq_choose]
  rw [hbeta, hcast]
  refine sub_le_sub_left (Finset.sum_le_sum fun j _ ↦ ?_) 1
  exact mul_le_mul_of_nonneg_left (oneSubPowLowerQ_sound (n - j) chunks hp1.le)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))

/-- Certified rational lower bound `knUpperLowerQ k n chunks d p ≤ (knCBox k n).upper p`. -/
theorem knUpperLowerQ_le_knCBox_upper {k n chunks d : ℕ} (hk0 : 0 < k) (hkn : k ≤ n)
    {p : ℚ} (hp0 : 0 ≤ (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (knUpperLowerQ k n chunks d p : ℝ) ≤ (knCBox k n).upper p := by
  let pu : unitInterval := ⟨p, hp0, hp1.le⟩
  have hbeta : (knCBox k n).upper p =
      1 - ∑ j ∈ Finset.range k, (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - p) ^ (n - j) := by
    rw [knCBox_upper_eq_beta hk0 hkn]
    exact (one_sub_sum_binomial_eq (m := k) (n := n) hkn (p := pu)).symm
  have hcast : (knUpperLowerQ k n chunks d p : ℝ) =
      1 - ∑ j ∈ Finset.range k, (n.choose j : ℝ) * (p : ℝ) ^ j *
        (oneSubPowUpperQ (n - j) chunks d p : ℝ) := by
    simp only [knUpperLowerQ, sumUpToQ_eq_sum_range, Rat.cast_sub, Rat.cast_one, Rat.cast_sum,
      Rat.cast_mul, Rat.cast_pow, chooseQ_eq_choose]
  rw [hbeta, hcast]
  refine sub_le_sub_left (Finset.sum_le_sum fun j _ ↦ ?_) 1
  exact mul_le_mul_of_nonneg_left (oneSubPowUpperQ_sound (n - j) chunks d hp0 hp1.le)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))

/-! ### 3. Interval Probability Boxes and Tank P-Box Model (Tables 3 & 6) -/

/-- Probability box enclosing any random variable supported almost surely in `[a, b]`. -/
def intervalProbBox (a b : ℝ) : ProbBox where
  lower x := if x < b then 0 else 1
  upper x := if x < a then 0 else 1

theorem intervalProbBox_lower_def (a b x : ℝ) :
    (intervalProbBox a b).lower x = if x < b then 0 else 1 := by rfl

theorem intervalProbBox_upper_def (a b x : ℝ) :
    (intervalProbBox a b).upper x = if x < a then 0 else 1 := by rfl

/-- `intervalProbBox a b` is a valid `IsUnitProbBox` whenever `0 ≤ a ≤ b ≤ 1`. -/
theorem isUnitProbBox_intervalProbBox {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    IsUnitProbBox (intervalProbBox a b) := by
  have hstep : ∀ c ∈ Set.Icc (0 : ℝ) 1, IsUnitCdf (fun x : ℝ ↦ if x < c then (0 : ℝ) else 1) := by
    intro c hc
    rw [isUnitCdf_iff]
    refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_, fun x hx ↦ ite_eq_left (hx.trans_le hc.1),
      fun x hx ↦ ite_eq_right (not_lt.mpr (hc.2.trans hx))⟩
    · dsimp only; split_ifs <;> linarith
    · rcases lt_or_ge x c with hx | hx
      · exact ((continuousAt_const (y := (0 : ℝ))).congr
          (Filter.eventually_of_mem (Iio_mem_nhds hx)
            fun y hy ↦ (ite_eq_left (mem_Iio.mp hy)).symm)).continuousWithinAt
      · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
          (fun y hy ↦ ite_eq_right (not_lt.mpr (hx.trans hy))) (ite_eq_right (not_lt.mpr hx))
  have hlo := hstep b ⟨ha0.trans hab, hb1⟩
  have hhi := hstep a ⟨ha0, hab.trans hb1⟩
  rw [isUnitProbBox_def, isProbBox_iff]
  refine ⟨⟨hlo.monotone, hhi.monotone, fun x ↦ (hlo.mem_Icc x).1, fun x ↦ ?_,
      fun x ↦ (hhi.mem_Icc x).2⟩, hlo, hhi⟩
  dsimp only [intervalProbBox]
  split_ifs with h1 h2
  · exact le_rfl
  · exact zero_le_one
  · linarith
  · exact le_rfl

/-- Any probability measure enclosed by `intervalProbBox a b` is supported a.e. on `[a, b]`. -/
theorem ae_mem_Icc_of_intervalProbBox {a b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ x, (intervalProbBox a b).lower x ≤ cdf μ x ∧
      cdf μ x ≤ (intervalProbBox a b).upper x) :
    ∀ᵐ x ∂μ, x ∈ Set.Icc a b := by
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ x ∈ Set.Icc a b} ⊆ Set.Iio a ∪ Set.Ioi b := by
    intro x hx
    simp only [Set.mem_Icc, not_and, not_le] at hx
    rcases lt_or_ge x a with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr (hx hge)
  have hIio : μ (Set.Iio a) = 0 := by
    have heq : Set.Iio a = ⋃ n : ℕ, Set.Iic (a - 1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [heq]
    refine measure_iUnion_null fun n ↦ ?_
    have hm : μ (Set.Iic (a - 1 / ((n : ℝ) + 1))) =
        ENNReal.ofReal (cdf μ (a - 1 / ((n : ℝ) + 1))) := by
      rw [cdf_eq_real, ofReal_measureReal]
    have hlt : a - 1 / ((n : ℝ) + 1) < a := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hc0 : cdf μ (a - 1 / ((n : ℝ) + 1)) = 0 := by
      have hup := (hμ (a - 1 / ((n : ℝ) + 1))).2
      rw [intervalProbBox_upper_def, ite_eq_left hlt] at hup
      exact le_antisymm hup (cdf_nonneg μ _)
    rw [hm, hc0, ENNReal.ofReal_zero]
  have hIoi : μ (Set.Ioi b) = 0 := by
    rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top μ _)]
    have hc1 : cdf μ b = 1 := by
      have hlo := (hμ b).1
      rw [intervalProbBox_lower_def, ite_eq_right (not_lt.mpr le_rfl)] at hlo
      exact le_antisymm (cdf_le_one μ b) hlo
    have hm1 : μ (Set.Iic b) = 1 := by
      rw [← ENNReal.ofReal_one, ← hc1, cdf_eq_real, ofReal_measureReal]
    rw [hm1, measure_univ, tsub_self]
  exact measure_mono_null hsub (measure_union_null hIio hIoi)

/-- Any probability measure supported a.e. on `[a, b]` is enclosed by `intervalProbBox a b`. -/
theorem encloses_intervalProbBox_of_ae_mem_Icc {a b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) :
    ∀ x, (intervalProbBox a b).lower x ≤ cdf μ x ∧ cdf μ x ≤ (intervalProbBox a b).upper x := by
  intro x
  constructor
  · rw [intervalProbBox_lower_def]
    split_ifs with hx
    · exact cdf_nonneg μ x
    · have hge : b ≤ x := not_lt.mp hx
      have hsub : Set.Iic x =ᵐ[μ] Set.univ := ae_eq_univ.mpr <| by
        filter_upwards [hμ] with y hy
        exact hy.2.trans hge
      rw [cdf_eq_real, measureReal_congr hsub, probReal_univ]
  · rw [intervalProbBox_upper_def]
    split_ifs with hx
    · have hsub : ∀ᵐ y ∂μ, y ∉ Set.Iic x := by
        filter_upwards [hμ] with y hy
        exact not_le.mpr (hx.trans_le hy.1)
      have hae : Set.Iic x =ᵐ[μ] (∅ : Set ℝ) := by
        filter_upwards [hsub] with y hy
        exact ⟨fun h ↦ False.elim (hy h), False.elim⟩
      rw [cdf_eq_real, measureReal_congr hae, measureReal_empty]
    · exact cdf_le_one μ x

/-- Joint distribution on `(T, K₂, S, K₁, R, S₁) ∈ ℝ⁶` whose six marginals are enclosed by the
Table 3 p-box / interval specifications (`samplepaper.tex:442-449`). -/
def IsTankPBoxModel (P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ x, (intervalProbBox tankTLo tankTHi).lower x ≤ cdf (P.map fun p ↦ p.1) x ∧
    cdf (P.map fun p ↦ p.1) x ≤ (intervalProbBox tankTLo tankTHi).upper x) ∧
  (∀ x, (knCBox 3 100000).lower x ≤ cdf (P.map fun p ↦ p.2.1) x ∧
    cdf (P.map fun p ↦ p.2.1) x ≤ (knCBox 3 100000).upper x) ∧
  (∀ x, (intervalProbBox tankSLo tankSHi).lower x ≤ cdf (P.map fun p ↦ p.2.2.1) x ∧
    cdf (P.map fun p ↦ p.2.2.1) x ≤ (intervalProbBox tankSLo tankSHi).upper x) ∧
  (∀ x, (knCBox 3 100000).lower x ≤ cdf (P.map fun p ↦ p.2.2.2.1) x ∧
    cdf (P.map fun p ↦ p.2.2.2.1) x ≤ (knCBox 3 100000).upper x) ∧
  (∀ x, (knCBox 1 10000).lower x ≤ cdf (P.map fun p ↦ p.2.2.2.2.1) x ∧
    cdf (P.map fun p ↦ p.2.2.2.2.1) x ≤ (knCBox 1 10000).upper x) ∧
  (∀ x, (intervalProbBox tankS1Lo tankS1Hi).lower x ≤ cdf (P.map fun p ↦ p.2.2.2.2.2) x ∧
    cdf (P.map fun p ↦ p.2.2.2.2.2) x ≤ (intervalProbBox tankS1Lo tankS1Hi).upper x)

theorem isTankPBoxModel_def (P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)) :
    IsTankPBoxModel P ↔ IsProbabilityMeasure P ∧
      (∀ x, (intervalProbBox tankTLo tankTHi).lower x ≤ cdf (P.map fun p ↦ p.1) x ∧
        cdf (P.map fun p ↦ p.1) x ≤ (intervalProbBox tankTLo tankTHi).upper x) ∧
      (∀ x, (knCBox 3 100000).lower x ≤ cdf (P.map fun p ↦ p.2.1) x ∧
        cdf (P.map fun p ↦ p.2.1) x ≤ (knCBox 3 100000).upper x) ∧
      (∀ x, (intervalProbBox tankSLo tankSHi).lower x ≤ cdf (P.map fun p ↦ p.2.2.1) x ∧
        cdf (P.map fun p ↦ p.2.2.1) x ≤ (intervalProbBox tankSLo tankSHi).upper x) ∧
      (∀ x, (knCBox 3 100000).lower x ≤ cdf (P.map fun p ↦ p.2.2.2.1) x ∧
        cdf (P.map fun p ↦ p.2.2.2.1) x ≤ (knCBox 3 100000).upper x) ∧
      (∀ x, (knCBox 1 10000).lower x ≤ cdf (P.map fun p ↦ p.2.2.2.2.1) x ∧
        cdf (P.map fun p ↦ p.2.2.2.2.1) x ≤ (knCBox 1 10000).upper x) ∧
      (∀ x, (intervalProbBox tankS1Lo tankS1Hi).lower x ≤ cdf (P.map fun p ↦ p.2.2.2.2.2) x ∧
        cdf (P.map fun p ↦ p.2.2.2.2.2) x ≤
          (intervalProbBox tankS1Lo tankS1Hi).upper x) := by rfl

/-- Tank p-box model with independent upper-level components `(R, K₁, K₂)` (Section 4 `C = Π`). -/
def IsTankIndepPBoxModel (P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)) : Prop :=
  IsTankPBoxModel P ∧
  P.map (fun p ↦ (p.2.2.2.2.1, p.2.2.2.1, p.2.1)) =
    (P.map fun p ↦ p.2.2.2.2.1).prod ((P.map fun p ↦ p.2.2.2.1).prod (P.map fun p ↦ p.2.1))

theorem isTankIndepPBoxModel_def (P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)) :
    IsTankIndepPBoxModel P ↔ IsTankPBoxModel P ∧
      P.map (fun p ↦ (p.2.2.2.2.1, p.2.2.2.1, p.2.1)) =
        (P.map fun p ↦ p.2.2.2.2.1).prod
          ((P.map fun p ↦ p.2.2.2.1).prod (P.map fun p ↦ p.2.1)) := by rfl

end

end Papers.arxiv_2207_10583
