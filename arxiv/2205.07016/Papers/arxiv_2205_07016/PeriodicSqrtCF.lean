module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, "A note on class number of
   certain real cyclotomic field", arXiv:2205.07016 (v1), https://arxiv.org/abs/2205.07016.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.Computation.Translations
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Pell
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Periodic Continued Fractions of $\sqrt{d}$ and Solvability Criteria

Formalization in Lean with standard axioms of continuants, quadratic characterization, parity
solvability, and Section 2 counterexamples for Om Prakash, *"A note on the class number of
certain real cyclotomic fields"* (`arXiv:2205.07016v1`, `Proposition \ref{p1}`).
-/

@[expose] public section

namespace Papers.arxiv_2205_07016

/-! ### Section 1: Continuant Sequences and Matrix Reversal -/

/-- Auxiliary pair recurrence `(s_n, s_{n+1})` for continuant sequences. -/
def contPair (u v : ℤ) (a : List ℕ) : ℕ → ℤ × ℤ
  | 0 => (u, v)
  | n + 1 => let p := contPair u v a n; (p.2, (a[n]! : ℤ) * p.2 + p.1)

/-- General two-term continuant sequence on `ℤ` starting with `(s_{-1}, s_0) = (u, v)`. -/
def contSeq (u v : ℤ) (a : List ℕ) : ℤ → ℤ
  | Int.ofNat n => (contPair u v a (n + 1)).1
  | Int.negSucc 0 => u
  | Int.negSucc (_ + 1) => 0

/-- Continuant denominator sequence $q_k(a)$ indexed over $k \in \mathbb{Z}$. -/
def qSeq (a : List ℕ) (k : ℤ) : ℤ := contSeq 0 1 a k
/-- Continuant numerator sequence $r_k(a)$ indexed over $k \in \mathbb{Z}$. -/
def rSeq (a : List ℕ) (k : ℤ) : ℤ := contSeq 1 0 a k
/-- Alias for `qSeq`, giving the $k$-th continuant denominator $q_k(a)$. -/
abbrev continuantQ (a : List ℕ) (k : ℤ) : ℤ := qSeq a k
/-- Continuant numerator $p_k(a, z) = z \cdot q_k(a) + r_k(a)$ for $[z; a_1, \dots, a_{t-1}]$. -/
def continuantP (a : List ℕ) (z : ℕ) (k : ℤ) : ℤ := (z : ℤ) * qSeq a k + rSeq a k

private lemma contSeq_lt_neg_one (u v : ℤ) (a : List ℕ) {k : ℤ} (hk : k < -1) :
    contSeq u v a k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = Int.negSucc (m + 1) := ⟨(-k - 2).toNat, by omega⟩; rfl

private lemma contSeq_nat_succ (u v : ℤ) (a : List ℕ) : ∀ n : ℕ,
    contSeq u v a ((n + 1 : ℕ) : ℤ) = (a[n]! : ℤ) * contSeq u v a n + contSeq u v a ((n : ℤ) - 1)
  | 0 => rfl
  | k + 1 => by rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]; rfl

/-- Vanishing of `qSeq` at indices $k < -1$. -/
lemma qSeq_lt_neg_one (a : List ℕ) {k : ℤ} (hk : k < -1) : qSeq a k = 0 :=
  contSeq_lt_neg_one 0 1 a hk
/-- Vanishing of `rSeq` at indices $k < -1$. -/
lemma rSeq_lt_neg_one (a : List ℕ) {k : ℤ} (hk : k < -1) : rSeq a k = 0 :=
  contSeq_lt_neg_one 1 0 a hk
/-- Initial value $q_{-1}(a) = 0$. -/
@[simp] lemma qSeq_neg_one (a : List ℕ) : qSeq a (-1) = 0 := rfl
/-- Initial value $q_0(a) = 1$. -/
@[simp] lemma qSeq_zero (a : List ℕ) : qSeq a 0 = 1 := rfl
/-- Initial value $r_{-1}(a) = 1$. -/
@[simp] lemma rSeq_neg_one (a : List ℕ) : rSeq a (-1) = 1 := rfl
/-- Initial value $r_0(a) = 0$. -/
@[simp] lemma rSeq_zero (a : List ℕ) : rSeq a 0 = 0 := rfl
/-- Natural-number step recurrence for `qSeq`. -/
lemma qSeq_nat_succ (a : List ℕ) (n : ℕ) :
    qSeq a ((n + 1 : ℕ) : ℤ) = (a[n]! : ℤ) * qSeq a n + qSeq a ((n : ℤ) - 1) :=
  contSeq_nat_succ 0 1 a n
/-- Natural-number step recurrence for `rSeq`. -/
lemma rSeq_nat_succ (a : List ℕ) (n : ℕ) :
    rSeq a ((n + 1 : ℕ) : ℤ) = (a[n]! : ℤ) * rSeq a n + rSeq a ((n : ℤ) - 1) :=
  contSeq_nat_succ 1 0 a n
/-- Integer step recurrence for `qSeq` at $i \ge 0$. -/
@[simp] lemma qSeq_succ (a : List ℕ) {i : ℤ} (hi : 0 ≤ i) :
    qSeq a (i + 1) = (a[i.toNat]! : ℤ) * qSeq a i + qSeq a (i - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by omega⟩
  simpa [Int.ofNat_eq_natCast, Nat.cast_add] using qSeq_nat_succ a n
/-- Integer step recurrence for `rSeq` at $i \ge 0$. -/
@[simp] lemma rSeq_succ (a : List ℕ) {i : ℤ} (hi : 0 ≤ i) :
    rSeq a (i + 1) = (a[i.toNat]! : ℤ) * rSeq a i + rSeq a (i - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by omega⟩
  simpa [Int.ofNat_eq_natCast, Nat.cast_add] using rSeq_nat_succ a n

private lemma contSeq_prefix_eq (u v : ℤ) (a b : List ℕ) : ∀ n : ℕ, n ≤ a.length + 1 →
    contSeq u v (a ++ b) ((n : ℤ) - 1) = contSeq u v a ((n : ℤ) - 1)
  | 0, _ | 1, _ => rfl
  | m + 2, hm => by
    have ih1 := contSeq_prefix_eq u v a b (m + 1) (by omega)
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega] at ih1
    have hget : (a ++ b)[m]! = a[m]! := by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega : m < a.length)]
    rw [show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
      contSeq_nat_succ, contSeq_nat_succ, hget, ih1, contSeq_prefix_eq u v a b m (by omega)]

/-- Nonnegativity of `contSeq u v a (k - 1)` for nonnegative seeds $u, v \ge 0$ and $k \ge 0$. -/
theorem contSeq_nonneg (u v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (a : List ℕ) :
    ∀ k : ℕ, 0 ≤ contSeq u v a ((k : ℤ) - 1)
  | 0 => hu | 1 => hv
  | k + 2 => by
    have ih1 := contSeq_nonneg u v hu hv a (k + 1)
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega] at ih1
    rw [show ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by omega, contSeq_nat_succ]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) ih1) (contSeq_nonneg u v hu hv a k)

private def stepMat (c : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![(c : ℤ), 1; 1, 0]
private def contMat (a : List ℕ) : Matrix (Fin 2) (Fin 2) ℤ := (a.map stepMat).prod

private lemma contMat_transpose_and_det (a : List ℕ) :
    Matrix.transpose (contMat a) = contMat a.reverse ∧ (contMat a).det = (-1) ^ a.length := by
  induction a using List.reverseRecOn with
  | nil => simp [contMat]
  | append_singleton a c ih =>
    have h3 : Matrix.transpose (stepMat c) = stepMat c := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have h2 : (stepMat c).det = -1 := by simp [stepMat, Matrix.det_fin_two]
    rw [show contMat (a ++ [c]) = contMat a * stepMat c by simp [contMat],
      show contMat (a ++ [c]).reverse = stepMat c * contMat a.reverse by simp [contMat],
      Matrix.transpose_mul, h3, ih.1, Matrix.det_mul, ih.2, h2, List.length_append,
      List.length_singleton, pow_succ]
    exact ⟨rfl, rfl⟩

private lemma contMat_eq_matrix (a : List ℕ) :
    contMat a = !![qSeq a a.length, qSeq a ((a.length : ℤ) - 1);
      rSeq a a.length, rSeq a ((a.length : ℤ) - 1)] := by
  induction a using List.reverseRecOn with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> rfl
  | append_singleton a c ih =>
    rw [show contMat (a ++ [c]) = contMat a * stepMat c by simp [contMat], ih]
    have hlen : (a ++ [c]).length = a.length + 1 := by simp
    have hpq1 : qSeq (a ++ [c]) a.length = qSeq a a.length := by
      simpa [qSeq] using contSeq_prefix_eq 0 1 a [c] (a.length + 1) le_rfl
    have hpr1 : rSeq (a ++ [c]) a.length = rSeq a a.length := by
      simpa [rSeq] using contSeq_prefix_eq 1 0 a [c] (a.length + 1) le_rfl
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [stepMat, hlen, hpq1, hpr1, mul_comm,
        show qSeq (a ++ [c]) ((a.length : ℤ) - 1) = qSeq a ((a.length : ℤ) - 1) from
          contSeq_prefix_eq 0 1 a [c] a.length (by omega),
        show rSeq (a ++ [c]) ((a.length : ℤ) - 1) = rSeq a ((a.length : ℤ) - 1) from
          contSeq_prefix_eq 1 0 a [c] a.length (by omega)]

/-- Determinant identity for continuant sequences: $q_k r_{k-1} - q_{k-1} r_k = (-1)^k$. -/
theorem qSeq_mul_rSeq_sub (a : List ℕ) {k : ℕ} (hk : k ≤ a.length) :
    qSeq a k * rSeq a ((k : ℤ) - 1) - qSeq a ((k : ℤ) - 1) * rSeq a k = (-1) ^ k := by
  have htake : a = a.take k ++ a.drop k := (List.take_append_drop k a).symm
  have hlen : (a.take k).length = k := List.length_take_of_le hk
  have hdet := (contMat_transpose_and_det (a.take k)).2
  rw [contMat_eq_matrix, Matrix.det_fin_two, hlen] at hdet
  have hpq1 := contSeq_prefix_eq 0 1 (a.take k) (a.drop k) (k + 1) (by omega)
  have hpq0 := contSeq_prefix_eq 0 1 (a.take k) (a.drop k) k (by omega)
  have hpr1 := contSeq_prefix_eq 1 0 (a.take k) (a.drop k) (k + 1) (by omega)
  have hpr0 := contSeq_prefix_eq 1 0 (a.take k) (a.drop k) k (by omega)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← htake] at hpq1 hpr1
  rw [← htake] at hpq0 hpr0
  exact (congrArg₂ (fun x y ↦ x * rSeq a ((k : ℤ) - 1) - y * rSeq a k) hpq1 hpq0).trans
    ((congrArg₂ (fun x y ↦ qSeq (a.take k) k * x - qSeq (a.take k) ((k : ℤ) - 1) * y)
      hpr0 hpr1).trans hdet)

/-- Palindrome symmetry for continuants: if $a.\mathrm{reverse} = a$, then $q_{m-1}(a) = r_m(a)$. -/
theorem qSeq_pred_eq_rSeq {a : List ℕ} (ha : a.reverse = a) :
    qSeq a ((a.length : ℤ) - 1) = rSeq a a.length := by
  have ht := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) (contMat_transpose_and_det a).1
  rw [ha] at ht; simp only [Matrix.transpose_apply, contMat_eq_matrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at ht; exact ht.symm

/-- Natural-number predecessor version of `qSeq_pred_eq_rSeq` for nonempty lists $a \ne []$. -/
theorem qSeq_natPred_eq_rSeq {a : List ℕ} (hne : a ≠ []) (ha : a.reverse = a) :
    qSeq a (a.length - 1 : ℕ) = rSeq a a.length := by
  have hpos := List.length_pos_of_ne_nil hne
  rw [Nat.cast_sub (by omega), Nat.cast_one]; exact qSeq_pred_eq_rSeq ha

/-- Symmetric continuant determinant identity $q_m r_{m-1} - q_{m-1}^2 = (-1)^m$. -/
theorem qSeq_mul_rSeq_pred_sub_sq {a : List ℕ} (ha : a.reverse = a) :
    qSeq a a.length * rSeq a ((a.length : ℤ) - 1) -
      qSeq a ((a.length : ℤ) - 1) ^ 2 = (-1) ^ a.length := by
  have h1 := qSeq_mul_rSeq_sub a le_rfl; have h2 := qSeq_pred_eq_rSeq ha
  linear_combination h1 - qSeq a ((a.length : ℤ) - 1) * h2

/-- Positivity $q_k(a) > 0$ and monotonicity $q_{k-1}(a) \le q_k(a)$ for positive entries. -/
theorem qSeq_pos_and_pred_le {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) :
    ∀ {k : ℕ}, k ≤ a.length → 0 < qSeq a k ∧ qSeq a ((k : ℤ) - 1) ≤ qSeq a k
  | 0, _ => by simp
  | k + 1, hk => by
    obtain ⟨hqk, _⟩ := qSeq_pos_and_pred_le ha (by omega : k ≤ a.length)
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, qSeq_nat_succ]
    rcases eq_or_ne k 0 with rfl | hk0
    · have h0 : 0 < a[0] := ha _ (List.getElem_mem (by omega))
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < a.length),
        Option.getD_some, CharP.cast_eq_zero, qSeq_zero, mul_one, zero_sub, Int.reduceNeg,
        qSeq_neg_one, add_zero]; exact ⟨by omega, by omega⟩
    · have ha_pos : (1 : ℤ) ≤ a[k]! := by
        exact_mod_cast ha _ (by simp [show k < a.length by omega, List.getElem_mem])
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hnn : 0 ≤ qSeq a (j : ℤ) := by
        have h := contSeq_nonneg 0 1 le_rfl zero_le_one a (j + 1)
        rwa [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega] at h
      rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega]; exact ⟨by nlinarith, by nlinarith⟩

/-- Positivity of $q_k(a)$ for $0 \le k \le a.\mathrm{length}$ when entries of $a$ are positive. -/
theorem qSeq_pos {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) {k : ℕ} (hk : k ≤ a.length) :
    0 < qSeq a k := (qSeq_pos_and_pred_le ha hk).1

private lemma rSeq_pred_le_qSeq {a : List ℕ} (ha_pos : ∀ x ∈ a, 0 < x) (ha_symm : a.reverse = a) :
    rSeq a ((a.length : ℤ) - 1) ≤ qSeq a a.length := by
  rcases Nat.eq_zero_or_pos a.length with h0 | hpos
  · rw [h0]; simp
  · have hstep : rSeq a ((a.length : ℤ) - 1) ≤ rSeq a a.length := by
      obtain ⟨k, hk⟩ : ∃ k, a.length = k + 1 := ⟨a.length - 1, by omega⟩
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [hk, show ((0 + 1 : ℕ) : ℤ) - 1 = 0 by rfl, rSeq_zero]
        have h := contSeq_nonneg 1 0 zero_le_one le_rfl a 2
        rwa [show ((2 : ℕ) : ℤ) - 1 = (1 : ℤ) by omega] at h
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have ha1 : (1 : ℤ) ≤ a[j + 1]! := by
          exact_mod_cast ha_pos _ (by simp [show j + 1 < a.length by omega, List.getElem_mem])
        have hr1 : 0 ≤ rSeq a ((j + 1 : ℕ) : ℤ) := by
          have h := contSeq_nonneg 1 0 zero_le_one le_rfl a (j + 2)
          rwa [show ((j + 2 : ℕ) : ℤ) - 1 = ((j + 1 : ℕ) : ℤ) by omega] at h
        have hr0 : 0 ≤ rSeq a (j : ℤ) := by
          have h := contSeq_nonneg 1 0 zero_le_one le_rfl a (j + 1)
          rwa [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega] at h
        rw [hk, show ((j + 1 + 1 : ℕ) : ℤ) - 1 = ((j + 1 : ℕ) : ℤ) by omega]
        conv_rhs => rw [rSeq_nat_succ, show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega]
        linarith [le_mul_of_one_le_left hr1 ha1]
    exact hstep.trans ((qSeq_pred_eq_rSeq ha_symm).symm ▸ (qSeq_pos_and_pred_le ha_pos le_rfl).2)

/-! ### Section 2: Periodic Continued Fraction Expansion of $\sqrt{d}$ -/

/-- Periodic continued fraction expansion $\sqrt{d} = [z; \overline{a_1, \dots, a_{t-1}, 2z}]$
with $z = \lfloor \sqrt{d} \rfloor$. -/
def HasPeriodicSqrtCF (a : List ℕ) (d z : ℕ) : Prop :=
  ⌊Real.sqrt d⌋ = (z : ℤ) ∧ (GenContFract.of (Real.sqrt d)).h = (z : ℤ) ∧
    ∀ k : ℕ, (GenContFract.of (Real.sqrt d)).s.get? k =
      some ⟨1, ((a ++ [2 * z])[k % (a.length + 1)]! : ℝ)⟩

/-- Expanding equivalence for `HasPeriodicSqrtCF`. -/
lemma hasPeriodicSqrtCF_def (a : List ℕ) (d z : ℕ) :
    HasPeriodicSqrtCF a d z ↔
      ⌊Real.sqrt d⌋ = (z : ℤ) ∧ (GenContFract.of (Real.sqrt d)).h = (z : ℤ) ∧
        ∀ k : ℕ, (GenContFract.of (Real.sqrt d)).s.get? k =
          some ⟨1, ((a ++ [2 * z])[k % (a.length + 1)]! : ℝ)⟩ := Iff.rfl

private noncomputable def mobiusTail (w : List ℕ) (y : ℝ) : ℝ :=
  ((qSeq w w.length : ℝ) * y + (qSeq w ((w.length : ℤ) - 1) : ℝ)) /
    ((rSeq w w.length : ℝ) * y + (rSeq w ((w.length : ℤ) - 1) : ℝ))

private lemma mobiusTail_nil (y : ℝ) : mobiusTail [] y = y := by simp [mobiusTail]

private lemma contSeq_cons_shift (u v : ℤ) (c : ℕ) (w : List ℕ) :
    ∀ k : ℕ, contSeq u v (c :: w) ((k + 1 : ℕ) : ℤ) = contSeq v ((c : ℤ) * v + u) w k
  | 0 | 1 => rfl
  | m + 2 => by
    rw [contSeq_nat_succ u v (c :: w) (m + 2), show (c :: w)[m + 2]! = w[m + 1]! from rfl,
      show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega, contSeq_cons_shift u v c w (m + 1),
      contSeq_cons_shift u v c w m, contSeq_nat_succ v ((c : ℤ) * v + u) w (m + 1),
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega]

private lemma contSeq_eq_lin (u v : ℤ) (w : List ℕ) :
    ∀ k : ℕ, contSeq u v w k = v * qSeq w k + u * rSeq w k
  | 0 => by simp [qSeq, rSeq, contSeq, contPair]
  | 1 => by simp [qSeq, rSeq, contSeq, contPair]; ring
  | m + 2 => by
    rw [contSeq_nat_succ, qSeq_nat_succ, rSeq_nat_succ,
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega,
      contSeq_eq_lin u v w (m + 1), contSeq_eq_lin u v w m]; ring

private lemma qSeq_cons_succ (c : ℕ) (w : List ℕ) (k : ℕ) :
    qSeq (c :: w) ((k + 1 : ℕ) : ℤ) = (c : ℤ) * qSeq w k + rSeq w k := by
  change contSeq 0 1 (c :: w) ((k + 1 : ℕ) : ℤ) = _
  rw [contSeq_cons_shift, mul_one, add_zero, contSeq_eq_lin]; ring

private lemma rSeq_cons_succ (c : ℕ) (w : List ℕ) (k : ℕ) :
    rSeq (c :: w) ((k + 1 : ℕ) : ℤ) = qSeq w k := by
  change contSeq 1 0 (c :: w) ((k + 1 : ℕ) : ℤ) = _
  rw [contSeq_cons_shift, mul_zero, zero_add]; rfl

private lemma mobiusTail_cons (c : ℕ) (w : List ℕ) {y : ℝ} (hy : 1 < y) (hw : ∀ x ∈ w, 0 < x) :
    mobiusTail (c :: w) y = (c : ℝ) + (mobiusTail w y)⁻¹ := by
  have hq_pos : (0 : ℝ) < qSeq w w.length := by exact_mod_cast qSeq_pos hw le_rfl
  have hqp_nn : (0 : ℝ) ≤ qSeq w ((w.length : ℤ) - 1) := by
    exact_mod_cast contSeq_nonneg 0 1 le_rfl zero_le_one w w.length
  have hrp_nn : (0 : ℝ) ≤ rSeq w ((w.length : ℤ) - 1) := by
    exact_mod_cast contSeq_nonneg 1 0 zero_le_one le_rfl w w.length
  have hden_w : 0 < (rSeq w w.length : ℝ) * y + (rSeq w ((w.length : ℤ) - 1) : ℝ) := by
    rcases w with _ | ⟨c0, w0⟩; · simp
    have hr_pos : (0 : ℝ) < rSeq (c0 :: w0) (c0 :: w0).length := by
      rw [List.length_cons, rSeq_cons_succ]
      exact_mod_cast qSeq_pos (fun x hx ↦ hw x (by simp [hx])) le_rfl
    nlinarith
  have hnum_w : 0 < (qSeq w w.length : ℝ) * y + (qSeq w ((w.length : ℤ) - 1) : ℝ) := by nlinarith
  have hqp_c : qSeq (c :: w) (((w.length + 1 : ℕ) : ℤ) - 1) =
      (c : ℤ) * qSeq w ((w.length : ℤ) - 1) + rSeq w ((w.length : ℤ) - 1) := by
    cases w with | nil => simp | cons c0 w0 =>
      simpa [List.length_cons] using qSeq_cons_succ c (c0 :: w0) w0.length
  have hrp_c : rSeq (c :: w) (((w.length + 1 : ℕ) : ℤ) - 1) = qSeq w ((w.length : ℤ) - 1) := by
    cases w with | nil => simp | cons c0 w0 =>
      simpa [List.length_cons] using rSeq_cons_succ c (c0 :: w0) w0.length
  rw [mobiusTail, mobiusTail, List.length_cons, qSeq_cons_succ, hqp_c, rSeq_cons_succ, hrp_c]
  push_cast; field_simp [hnum_w.ne', hden_w.ne']; ring

private lemma one_lt_mobiusTail (w : List ℕ) {y : ℝ} (hy : 1 < y) (hw : ∀ x ∈ w, 0 < x) :
    1 < mobiusTail w y := by
  induction w with
  | nil => simpa [mobiusTail_nil] using hy
  | cons c w ih =>
    have hc : (1 : ℝ) ≤ c := by exact_mod_cast hw c (by simp)
    rw [mobiusTail_cons c w hy fun x hx ↦ hw x (by simp [hx])]
    linarith [inv_pos.mpr (zero_lt_one.trans (ih fun x hx ↦ hw x (by simp [hx])))]

private lemma of_s_int_add (n : ℤ) (v : ℝ) (k : ℕ) :
    (GenContFract.of ((n : ℝ) + v)).s.get? k = (GenContFract.of v).s.get? k := by
  cases k with
  | zero =>
    rcases eq_or_ne (Int.fract v) 0 with hv | hv
    · have hv' : v = ((⌊v⌋ : ℤ) : ℝ) := sub_eq_zero.mp hv
      have h2 : (n : ℝ) + v = ((n + ⌊v⌋ : ℤ) : ℝ) := by
        (conv_lhs => rw [hv']); push_cast; ring
      have hL : (GenContFract.of ((n : ℝ) + v)).s.get? 0 = none := by
        rw [h2, GenContFract.of_s_of_int]; simp
      have hR : (GenContFract.of v).s.get? 0 = none := by
        (conv_lhs => rw [hv', GenContFract.of_s_of_int]); simp
      exact hL.trans hR.symm
    · have h1 : Int.fract ((n : ℝ) + v) ≠ 0 := by rw [Int.fract_intCast_add]; exact hv
      change (GenContFract.of ((n : ℝ) + v)).s.head = (GenContFract.of v).s.head
      rw [GenContFract.of_s_head h1, GenContFract.of_s_head hv, Int.fract_intCast_add]
  | succ k => rw [GenContFract.of_s_succ, GenContFract.of_s_succ, Int.fract_intCast_add]

private lemma mobiusTail_head_and_stream (z : ℕ) (hz : 1 ≤ z) (d : ℕ)
    (hd_low : (z : ℝ) < Real.sqrt d) (hd_high : Real.sqrt d < (z : ℝ) + 1) :
    ∀ (w : List ℕ), (∀ x ∈ w, 0 < x) →
      ⌊mobiusTail w (Real.sqrt d + (z : ℝ))⌋ = ((w ++ [2 * z])[0]! : ℤ) ∧
      ∀ k : ℕ, (GenContFract.of (mobiusTail w (Real.sqrt d + (z : ℝ)))).s.get? k =
        if k < w.length then some ⟨1, ((w ++ [2 * z])[k + 1]! : ℝ)⟩
        else (GenContFract.of (Real.sqrt d)).s.get? (k - w.length)
  | [], _ => by
    have hy : Real.sqrt d + (z : ℝ) = ((2 * z : ℕ) : ℝ) + (Real.sqrt d - (z : ℝ)) := by
      push_cast; ring
    have hfl_sqrt : ⌊Real.sqrt d⌋ = (z : ℤ) := Int.floor_eq_iff.mpr ⟨hd_low.le, hd_high⟩
    have hfr_sqrt : Int.fract (Real.sqrt d) = Real.sqrt d - (z : ℝ) := by
      rw [Int.fract, hfl_sqrt, Int.cast_natCast]
    refine ⟨?_, fun k ↦ ?_⟩
    · rw [mobiusTail_nil, hy, ← Int.cast_natCast (2 * z), Int.floor_intCast_add,
        Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩, add_zero]; simp
    · simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      rw [mobiusTail_nil, hy, ← hfr_sqrt, ← Int.cast_natCast (2 * z), of_s_int_add]
      conv_rhs => rw [← Int.floor_add_fract (Real.sqrt d), of_s_int_add]
  | c :: w, hw => by
    have hy_gt : 1 < Real.sqrt d + (z : ℝ) := by
      have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast hz
      linarith
    have hw' : ∀ x ∈ w, 0 < x := fun x hx ↦ hw x (by simp [hx])
    have hu : 1 < mobiusTail w (Real.sqrt d + (z : ℝ)) := one_lt_mobiusTail w hy_gt hw'
    obtain ⟨ih_fl, ih_s⟩ := mobiusTail_head_and_stream z hz d hd_low hd_high w hw'
    rw [mobiusTail_cons c w hy_gt hw']
    have hfl : ⌊(c : ℝ) + (mobiusTail w (Real.sqrt d + (z : ℝ)))⁻¹⌋ = (c : ℤ) := by
      rw [← Int.cast_natCast c, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr
        ⟨(inv_pos.mpr (zero_lt_one.trans hu)).le, inv_lt_one_of_one_lt₀ hu⟩, add_zero]
    have hfr : (Int.fract ((c : ℝ) + (mobiusTail w (Real.sqrt d + (z : ℝ)))⁻¹))⁻¹ =
        mobiusTail w (Real.sqrt d + (z : ℝ)) := by
      rw [Int.fract, hfl, Int.cast_natCast, add_sub_cancel_left, inv_inv]
    refine ⟨by simpa using hfl, fun k ↦ ?_⟩
    cases k with
    | zero =>
      have hne : Int.fract ((c : ℝ) + (mobiusTail w (Real.sqrt d + (z : ℝ)))⁻¹) ≠ 0 := fun h0 ↦ by
        rw [h0, inv_zero] at hfr; linarith
      change (GenContFract.of _).s.head = _; rw [GenContFract.of_s_head hne, hfr, ih_fl]; simp
    | succ k =>
      rw [GenContFract.of_s_succ, hfr, ih_s k]
      simp only [List.length_cons, Nat.add_lt_add_iff_right]
      split_ifs with hk; · rfl
      · rw [show k + 1 - (w.length + 1) = k - w.length by omega]

/-- Iterated reciprocal fractional part $T^n(v)$ for continued fraction remainders. -/
noncomputable def iterFractInv (v : ℝ) : ℕ → ℝ
  | 0 => v
  | n + 1 => (Int.fract (iterFractInv v n))⁻¹

/-- Base value `iterFractInv v 0 = v`. -/
@[simp] lemma iterFractInv_zero (v : ℝ) : iterFractInv v 0 = v := rfl
/-- Recursive step `iterFractInv v (n + 1) = (Int.fract (iterFractInv v n))⁻¹`. -/
@[simp] lemma iterFractInv_succ (v : ℝ) (n : ℕ) :
    iterFractInv v (n + 1) = (Int.fract (iterFractInv v n))⁻¹ := rfl

/-- Step-shift identity for `iterFractInv`. -/
lemma iterFractInv_add_one (v : ℝ) (n : ℕ) :
    iterFractInv v (n + 1) = iterFractInv (Int.fract v)⁻¹ n := by
  induction n with | zero => rfl | succ n ih => rw [iterFractInv, ih]; rfl

/-- Irrationality is preserved by `iterFractInv`. -/
lemma irrational_iterFractInv {v : ℝ} (hv : Irrational v) : ∀ n : ℕ, Irrational (iterFractInv v n)
  | 0 => hv
  | n + 1 => by
    have ihn := irrational_iterFractInv hv n; rintro ⟨q, hq⟩
    have hinv : Int.fract (iterFractInv v n) = ((q⁻¹ : ℚ) : ℝ) := by
      rw [Rat.cast_inv, hq, iterFractInv, inv_inv]
    exact ihn ⟨q⁻¹ + ⌊iterFractInv v n⌋,
      by rw [Rat.cast_add, Rat.cast_intCast, ← hinv, Int.fract_add_floor]⟩

/-- An irrational number has nonzero fractional part. -/
lemma fract_ne_zero_of_irrational {v : ℝ} (hv : Irrational v) : Int.fract v ≠ 0 :=
  fun h ↦ hv ⟨⌊v⌋, (sub_eq_zero.mp h).symm⟩

private lemma of_iterFractInv_s {v : ℝ} (hv : Irrational v) :
    ∀ n k : ℕ, (GenContFract.of (iterFractInv v n)).s.get? k =
      (GenContFract.of v).s.get? (n + k)
  | 0, k => by simp [iterFractInv]
  | n + 1, k => by
    rw [iterFractInv, ← GenContFract.of_s_succ (iterFractInv v n) k,
      of_iterFractInv_s hv n (k + 1), Nat.add_right_comm n 1 k, Nat.add_assoc]

private lemma of_s_get?_eq_floor_iterFractInv {v : ℝ} (hv : Irrational v) (k : ℕ) :
    (GenContFract.of v).s.get? k = some ⟨1, (⌊iterFractInv v (k + 1)⌋ : ℝ)⟩ := by
  have hfr := fract_ne_zero_of_irrational (irrational_iterFractInv hv k)
  have h0 : (GenContFract.of v).s.get? k = (GenContFract.of (iterFractInv v k)).s.get? 0 := by
    simpa using (of_iterFractInv_s hv k 0).symm
  rw [h0]; change (GenContFract.of (iterFractInv v k)).s.head = _
  rw [GenContFract.of_s_head hfr, iterFractInv]

/-- Irrationality of $\sqrt{d}$ for nonsquare $d : \mathbb{N}$. -/
theorem irrational_sqrt_nat {d : ℕ} (hd : ¬ IsSquare d) : Irrational (Real.sqrt d) := by
  refine irrational_nrt_of_notint_nrt 2 d (Real.sq_sqrt (Nat.cast_nonneg d)) ?_ two_pos
  rintro ⟨x, hx⟩
  have hdx : (d : ℤ) = x * x := @Int.cast_injective ℝ _ _ (d : ℤ) (x * x) (by
    push_cast; rw [← Real.sq_sqrt (Nat.cast_nonneg d), hx, sq])
  exact hd ⟨x.natAbs, by
    exact_mod_cast (by rw [← sq, Int.natAbs_sq, sq, hdx] :
      (x.natAbs : ℤ) * (x.natAbs : ℤ) = (d : ℤ)).symm⟩

private lemma iterFractInv_eq_mobiusTail (a : List ℕ) (ha_pos : ∀ x ∈ a, 0 < x)
    (v : ℕ → ℝ) (hv_gt : 1 < v (a.length + 1))
    (hv : ∀ j < a.length, v (j + 1) = (a[j]! : ℝ) + (v (j + 2))⁻¹) :
    ∀ i : ℕ, i ≤ a.length → v (i + 1) = mobiusTail (a.drop i) (v (a.length + 1))
  | i, hi => by
    rcases eq_or_lt_of_le hi with rfl | hi_lt
    · simp [mobiusTail_nil]
    · have hdrop : a.drop i = a[i]! :: a.drop (i + 1) := by
        rw [show a[i]! = a[i] by simp [hi_lt]]; exact (List.getElem_cons_drop hi_lt).symm
      rw [hdrop, mobiusTail_cons a[i]! (a.drop (i + 1)) hv_gt
        (fun x hx ↦ ha_pos x (List.mem_of_mem_drop hx)),
        ← iterFractInv_eq_mobiusTail a ha_pos v hv_gt hv (i + 1) (by omega), hv i hi_lt]

private lemma quadratic_bounds_of_eq {a : List ℕ}
    (ha_pos : ∀ x ∈ a, 0 < x) (ha_symm : a.reverse = a) {d z : ℕ} (hz : 1 ≤ z)
    (hq : qSeq a a.length * (d : ℤ) = qSeq a a.length * (z : ℤ) ^ 2 +
      2 * qSeq a ((a.length : ℤ) - 1) * (z : ℤ) + rSeq a ((a.length : ℤ) - 1)) :
    z ^ 2 < d ∧ d < (z + 1) ^ 2 := by
  set Q := qSeq a a.length; set R := qSeq a ((a.length : ℤ) - 1)
  set S := rSeq a ((a.length : ℤ) - 1); have hQ_pos := qSeq_pos ha_pos le_rfl
  have hR_nn : 0 ≤ R := contSeq_nonneg 0 1 le_rfl zero_le_one a a.length
  have hS_nn : 0 ≤ S := contSeq_nonneg 1 0 zero_le_one le_rfl a a.length
  have hdet : Q * S - R ^ 2 = (-1) ^ a.length := qSeq_mul_rSeq_pred_sub_sq ha_symm
  have hz1 : (1 : ℤ) ≤ z := by exact_mod_cast hz
  have hlow_lin : 1 ≤ 2 * R * (z : ℤ) + S := by
    rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
    · rw [← hR0, sq, mul_zero, sub_zero] at hdet
      have hS1 : 1 ≤ S := by
        rcases neg_one_pow_eq_or ℤ a.length with h1 | h1 <;> rw [h1] at hdet <;> nlinarith
      nlinarith
    · have hR1 : (1 : ℤ) ≤ R := hR_pos; nlinarith
  have hR_le : R ≤ Q := (qSeq_pos_and_pred_le ha_pos le_rfl).2
  have hS_le : S ≤ Q := rSeq_pred_le_qSeq ha_pos ha_symm
  have hhigh_lin : 2 * R * (z : ℤ) + S < 2 * Q * (z : ℤ) + Q := by
    rcases eq_or_lt_of_le hR_le with hRQ | hR_lt
    · rw [hRQ] at hdet ⊢
      have hS_lt : S < Q := by
        rcases neg_one_pow_eq_or ℤ a.length with h1 | h1 <;> rw [h1] at hdet <;> nlinarith
      linarith
    · have := mul_le_mul_of_nonneg_right (by omega : R ≤ Q - 1) (by omega : (0 : ℤ) ≤ z); linarith
  exact ⟨by zify; nlinarith, by zify; nlinarith⟩

private lemma mobius_den_pos {a : List ℕ} (ha_pos : ∀ x ∈ a, 0 < x) (ha_symm : a.reverse = a)
    {z : ℕ} (hz : 1 ≤ z) (x : ℝ) (hx : 0 ≤ x) :
    0 < (qSeq a ((a.length : ℤ) - 1) : ℝ) * (x + (z : ℝ)) +
      (rSeq a ((a.length : ℤ) - 1) : ℝ) := by
  have hQ_pos := qSeq_pos ha_pos le_rfl
  have hR_nn : 0 ≤ qSeq a ((a.length : ℤ) - 1) := contSeq_nonneg 0 1 le_rfl zero_le_one a a.length
  have hS_nn : 0 ≤ rSeq a ((a.length : ℤ) - 1) := contSeq_nonneg 1 0 zero_le_one le_rfl a a.length
  have hdet := qSeq_mul_rSeq_pred_sub_sq ha_symm; have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast hz
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · rw [← hR0, sq, mul_zero, sub_zero] at hdet
    have hS1 : rSeq a ((a.length : ℤ) - 1) = 1 := by
      rcases neg_one_pow_eq_or ℤ a.length with h1 | h1 <;> rw [h1] at hdet <;> nlinarith
    simp [← hR0, hS1]
  · nlinarith [show (1 : ℝ) ≤ qSeq a ((a.length : ℤ) - 1) by exact_mod_cast hR_pos,
      show (0 : ℝ) ≤ rSeq a ((a.length : ℤ) - 1) by exact_mod_cast hS_nn]

/-- Exact equivalence between the periodic continued fraction expansion
$\sqrt{d} = [z; \overline{a_1, \dots, a_{t-1}, 2z}]$ ($z = \lfloor \sqrt{d} \rfloor$) and the
quadratic Diophantine equation $q_{t-1} d = q_{t-1} z^2 + 2 q_{t-2} z + r_{t-2}$. -/
theorem hasPeriodicSqrtCF_iff_quadratic {a : List ℕ}
    (ha_pos : ∀ x ∈ a, 0 < x) (ha_symm : a.reverse = a)
    {d z : ℕ} (hz : 1 ≤ z) (hd_nsq : ¬ IsSquare d) :
    HasPeriodicSqrtCF a d z ↔
      qSeq a a.length * (d : ℤ) =
        qSeq a a.length * (z : ℤ) ^ 2 +
          2 * qSeq a ((a.length : ℤ) - 1) * (z : ℤ) + rSeq a ((a.length : ℤ) - 1) := by
  have hr_eq : rSeq a a.length = qSeq a ((a.length : ℤ) - 1) := (qSeq_pred_eq_rSeq ha_symm).symm
  constructor
  · intro ⟨hfl, _, hs⟩
    have hv_irr := irrational_sqrt_nat hd_nsq; let s := iterFractInv (Real.sqrt d)
    have hs_fl : ∀ j, ⌊s (j + 1)⌋ = ((a ++ [2 * z])[j % (a.length + 1)]! : ℤ) := fun j ↦ by
      have h1 := of_s_get?_eq_floor_iterFractInv hv_irr j; rw [hs j] at h1
      exact_mod_cast (by simpa [s] using h1.symm :
        ((⌊s (j + 1)⌋ : ℤ) : ℝ) = ((a ++ [2 * z])[j % (a.length + 1)]! : ℝ))
    have hs_step : ∀ j < a.length, s (j + 1) = (a[j]! : ℝ) + (s (j + 2))⁻¹ := fun j hj ↦ by
      have hflj : ⌊s (j + 1)⌋ = (a[j]! : ℤ) := by
        rw [hs_fl j, Nat.mod_eq_of_lt (by omega)]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hj]
      conv_lhs => rw [← Int.floor_add_fract (s (j + 1))]
      rw [show s (j + 2) = (Int.fract (s (j + 1)))⁻¹ from rfl, inv_inv, hflj, Int.cast_natCast]
    have hs_m : s (a.length + 1) = (2 * z : ℝ) + (s (a.length + 2))⁻¹ := by
      have hflm : ⌊s (a.length + 1)⌋ = (2 * z : ℕ) := by
        rw [hs_fl a.length, Nat.mod_eq_of_lt (by omega)]; simp
      conv_lhs => rw [← Int.floor_add_fract (s (a.length + 1))]
      rw [show s (a.length + 2) = (Int.fract (s (a.length + 1)))⁻¹ from rfl, inv_inv, hflm]
      push_cast; ring
    have h_of_eq : GenContFract.of (s (a.length + 2)) = GenContFract.of (s 1) := by
      ext1
      · rw [GenContFract.of_h_eq_floor, GenContFract.of_h_eq_floor, hs_fl (a.length + 1), hs_fl 0,
          Nat.mod_self, Nat.zero_mod]
      · ext k gp; rw [of_iterFractInv_s hv_irr (a.length + 2) k, of_iterFractInv_s hv_irr 1 k, hs,
          hs, show (a.length + 2 + k) % (a.length + 1) = (1 + k) % (a.length + 1) by
            rw [show a.length + 2 + k = (1 + k) + (a.length + 1) by omega, Nat.add_mod_right]]
    have hs1_eq : s 1 = (Real.sqrt d - (z : ℝ))⁻¹ := by simp [s, iterFractInv, Int.fract, hfl]
    have hsm1_eq : s (a.length + 1) = Real.sqrt d + (z : ℝ) := by
      have hinj := tendsto_nhds_unique (GenContFract.of_convergence (s (a.length + 2)))
        (h_of_eq ▸ GenContFract.of_convergence (s 1))
      rw [hs_m, hinj, hs1_eq, inv_inv]; ring
    have hsm1_gt : 1 < s (a.length + 1) := one_lt_inv_iff₀.mpr ⟨lt_of_le_of_ne (Int.fract_nonneg _)
      (fract_ne_zero_of_irrational (irrational_iterFractInv hv_irr a.length)).symm,
      Int.fract_lt_one _⟩
    have hmob : s 1 = mobiusTail a (Real.sqrt d + (z : ℝ)) := by
      simpa [hsm1_eq] using
        iterFractInv_eq_mobiusTail a ha_pos s hsm1_gt hs_step 0 (Nat.zero_le a.length)
    have hsub_ne : Real.sqrt d - (z : ℝ) ≠ 0 := fun h0 ↦ hd_nsq ⟨z, @Nat.cast_injective ℝ _ _ d
      (z * z) (by rw [← Real.sq_sqrt (Nat.cast_nonneg d), sub_eq_zero.mp h0]; push_cast; ring)⟩
    have hden_pos := mobius_den_pos ha_pos ha_symm hz (Real.sqrt d) (Real.sqrt_nonneg d)
    rw [hs1_eq, mobiusTail, hr_eq] at hmob
    have h1 := congrArg (fun t ↦ (Real.sqrt d - (z : ℝ)) * t *
      ((qSeq a ((a.length : ℤ) - 1) : ℝ) * (Real.sqrt d + (z : ℝ)) +
        (rSeq a ((a.length : ℤ) - 1) : ℝ))) hmob
    rw [mul_inv_cancel₀ hsub_ne, one_mul, mul_assoc (Real.sqrt d - (z : ℝ)),
      div_mul_cancel₀ _ hden_pos.ne'] at h1
    exact_mod_cast (by rw [← Real.sq_sqrt (Nat.cast_nonneg d)]; linear_combination -h1 :
      (qSeq a a.length : ℝ) * (d : ℝ) = (qSeq a a.length : ℝ) * (z : ℝ) ^ 2 +
        2 * (qSeq a ((a.length : ℤ) - 1) : ℝ) * (z : ℝ) + (rSeq a ((a.length : ℤ) - 1) : ℝ))
  · intro hq
    obtain ⟨hlow, hhigh⟩ := quadratic_bounds_of_eq ha_pos ha_symm hz hq
    have hd_low : (z : ℝ) < Real.sqrt d := by
      rw [Real.lt_sqrt (Nat.cast_nonneg z)]; exact_mod_cast hlow
    have hd_high : Real.sqrt d < (z : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]; exact_mod_cast hhigh
    have hfl : ⌊Real.sqrt d⌋ = (z : ℤ) := Int.floor_eq_iff.mpr ⟨hd_low.le, hd_high⟩
    refine ⟨hfl, ?_, ?_⟩
    · rw [GenContFract.of_h_eq_floor, hfl]
    · have hsub_pos : 0 < Real.sqrt d - (z : ℝ) := sub_pos.mpr hd_low
      have hden_pos := mobius_den_pos ha_pos ha_symm hz (Real.sqrt d) (Real.sqrt_nonneg d)
      have hv0 : (Real.sqrt d - (z : ℝ))⁻¹ = mobiusTail a (Real.sqrt d + (z : ℝ)) := by
        rw [mobiusTail, hr_eq, eq_div_iff hden_pos.ne', inv_mul_eq_iff_eq_mul₀ hsub_pos.ne']
        have hqR := congrArg (Int.cast (R := ℝ)) hq; push_cast at hqR
        rw [← Real.sq_sqrt (Nat.cast_nonneg d)] at hqR; linear_combination -hqR
      obtain ⟨hhead, htail⟩ := mobiusTail_head_and_stream z hz d hd_low hd_high a ha_pos
      have hfr_ne : Int.fract (Real.sqrt d) ≠ 0 := by rw [Int.fract, hfl]; exact hsub_pos.ne'
      intro k; induction k using Nat.strong_induction_on with | ind k ih =>
      cases k with
      | zero =>
        change (GenContFract.of (Real.sqrt d)).s.head = _
        rw [GenContFract.of_s_head hfr_ne, Int.fract, hfl, Int.cast_natCast, hv0, hhead]; simp
      | succ j =>
        rw [GenContFract.of_s_succ, Int.fract, hfl, Int.cast_natCast, hv0, htail j]
        split_ifs with hj
        · rw [Nat.mod_eq_of_lt (by omega)]
        · rw [ih (j - a.length) (by omega),
            show (j - a.length) % (a.length + 1) = (j + 1) % (a.length + 1) by
              rw [show j + 1 = (j - a.length) + (a.length + 1) by omega, Nat.add_mod_right]]

/-- Natural-number predecessor version of `hasPeriodicSqrtCF_iff_quadratic` for nonempty `a`. -/
theorem hasPeriodicSqrtCF_iff_quadratic_of_ne_nil {a : List ℕ} (hne : a ≠ [])
    (ha_pos : ∀ x ∈ a, 0 < x) (ha_symm : a.reverse = a)
    {d z : ℕ} (hz : 1 ≤ z) (hd_nsq : ¬ IsSquare d) :
    HasPeriodicSqrtCF a d z ↔
      qSeq a a.length * (d : ℤ) =
        qSeq a a.length * (z : ℤ) ^ 2 +
          2 * qSeq a (a.length - 1 : ℕ) * (z : ℤ) + rSeq a (a.length - 1 : ℕ) := by
  have hpos := List.length_pos_of_ne_nil hne; rw [Nat.cast_sub (by omega), Nat.cast_one]
  exact hasPeriodicSqrtCF_iff_quadratic ha_pos ha_symm hz hd_nsq

/-! ### Section 3: Exact Solvability Criterion & Disproofs of Proposition 1 Discrepancies -/

/-- When both $q_{t-1}$ and $r_{t-2}$ are even for a symmetric list $a$, $t - 1 = a.\mathrm{length}$
is odd (so $t = a.\mathrm{length} + 1$ is even). -/
theorem odd_length_of_two_dvd_qSeq_and_rSeq {a : List ℕ} (ha_symm : a.reverse = a)
    (hq : (2 : ℤ) ∣ qSeq a a.length) (hr : (2 : ℤ) ∣ rSeq a ((a.length : ℤ) - 1)) :
    Odd a.length ∧ Even (a.length + 1) := by
  have hdet := qSeq_mul_rSeq_pred_sub_sq ha_symm
  rcases hq with ⟨q1, hq1⟩; rcases hr with ⟨r1, hr1⟩
  have hnot_even : ¬ Even a.length := by
    rintro ⟨k, hk⟩
    have hpow : (-1 : ℤ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [hq1, hr1, hk, hpow] at hdet
    have h4 : qSeq a (((k + k : ℕ) : ℤ) - 1) ^ 2 = 4 * (q1 * r1) - 1 := by
      linear_combination -hdet
    rcases Int.even_or_odd (qSeq a (((k + k : ℕ) : ℤ) - 1)) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have : 4 * (q1 * r1 - m * m) = 1 := by rw [hm] at h4; linear_combination -h4
      omega
    · have : 4 * (q1 * r1 - m * m - m) = 2 := by rw [hm] at h4; linear_combination -h4
      omega
  have hodd : Odd a.length := Nat.not_even_iff_odd.mp hnot_even; exact ⟨hodd, hodd.add_one⟩

/-- Exact solvability criterion for $\sqrt{d} = [z; \overline{a_1, \dots, a_{t-1}, 2z}]$:
solutions $(d, z)$ exist iff $2 \nmid q_{t-1}$ or $2 \mid r_{t-2}$. -/
theorem exists_hasPeriodicSqrtCF_iff {a : List ℕ}
    (ha_pos : ∀ x ∈ a, 0 < x) (ha_symm : a.reverse = a) :
    (∃ d z : ℕ, 1 ≤ z ∧ ¬ IsSquare d ∧ HasPeriodicSqrtCF a d z) ↔
      ¬ (2 : ℤ) ∣ qSeq a a.length ∨ (2 : ℤ) ∣ rSeq a ((a.length : ℤ) - 1) := by
  have hQ_pos := qSeq_pos ha_pos le_rfl; have hdet := qSeq_mul_rSeq_pred_sub_sq ha_symm
  constructor
  · rintro ⟨d, z, hz, hd_nsq, hcf⟩
    rw [hasPeriodicSqrtCF_iff_quadratic ha_pos ha_symm hz hd_nsq] at hcf
    by_contra! hboth; rcases hboth with ⟨⟨q1, hq1⟩, hS_ndvd⟩; rw [hq1] at hcf
    exact hS_ndvd ⟨q1 * (d : ℤ) - q1 * (z : ℤ) ^ 2 - qSeq a ((a.length : ℤ) - 1) * (z : ℤ),
      by linear_combination -hcf⟩
  · intro hpar
    set m := a.length; set Q := qSeq a m; set R := qSeq a ((m : ℤ) - 1)
    set S := rSeq a ((m : ℤ) - 1)
    have hm2 : (-1 : ℤ) ^ m * (-1) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hR2 : R ^ 2 = Q * S - (-1) ^ m := by linear_combination -hdet
    have hex_z0 : ∃ z0 : ℤ, Q ∣ (2 * R * z0 + S) := by
      rcases hpar with hQ_ndvd | ⟨s1, hs1⟩
      · have hQ_odd : Q % 2 = 1 := by
          rcases Int.even_or_odd Q with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact absurd ⟨t, by omega⟩ hQ_ndvd
          · omega
        set K : ℤ := (-1) ^ m * R * ((Q + 1) / 2)
        have hdiv2 : 2 * ((Q + 1) / 2) = Q + 1 := by omega
        refine ⟨K * S, (-1) ^ m * S ^ 2 * (Q + 1) - S, ?_⟩
        dsimp [K]; rw [show 2 * R * ((-1) ^ m * R * ((Q + 1) / 2) * S) + S =
          (-1) ^ m * R ^ 2 * (2 * ((Q + 1) / 2)) * S + S by ring, hdiv2, hR2]
        linear_combination -(Q + 1) * S * hm2
      · refine ⟨(-1) ^ m * R * s1, 2 * (-1) ^ m * s1 * S, ?_⟩
        linear_combination hs1 + 2 * s1 * (-1) ^ m * hR2 - 2 * s1 * hm2
    obtain ⟨z0, k0, hk0⟩ := hex_z0; set zZ : ℤ := (z0 % Q) + Q
    have hzZ_pos : 1 ≤ zZ := by have := Int.emod_nonneg z0 hQ_pos.ne'; omega
    set z : ℕ := zZ.toNat
    have hz_eq : (z : ℤ) = zZ := Int.toNat_of_nonneg (by omega)
    have hz_pos : 1 ≤ z := by omega
    have hdiv_z : Q ∣ (2 * R * (z : ℤ) + S) := by
      have hmod : (z : ℤ) = z0 + Q * (1 - z0 / Q) := by
        have hdiv := Int.mul_ediv_add_emod z0 Q; rw [hz_eq]; dsimp [zZ]; linarith
      rw [hmod]; exact ⟨k0 + 2 * R * (1 - z0 / Q), by linear_combination hk0⟩
    obtain ⟨t0, ht0⟩ := hdiv_z
    have hd_pos : 1 ≤ (z : ℤ) ^ 2 + t0 := by
      have hR_nn : 0 ≤ R := contSeq_nonneg 0 1 le_rfl zero_le_one a m
      have hS_nn : 0 ≤ S := contSeq_nonneg 1 0 zero_le_one le_rfl a m
      have ht0_nn : 0 ≤ t0 := nonneg_of_mul_nonneg_right (by rw [← ht0]; nlinarith) hQ_pos
      nlinarith
    set d : ℕ := ((z : ℤ) ^ 2 + t0).toNat
    have hd_eq : (d : ℤ) = (z : ℤ) ^ 2 + t0 := Int.toNat_of_nonneg (by omega)
    have hquad : Q * (d : ℤ) = Q * (z : ℤ) ^ 2 + 2 * R * (z : ℤ) + S := by
      rw [hd_eq]; linear_combination -ht0
    obtain ⟨hlow, hhigh⟩ := quadratic_bounds_of_eq ha_pos ha_symm hz_pos hquad
    have hd_nsq : ¬ IsSquare d := fun ⟨u, hu⟩ ↦ by
      simp only [sq] at hlow hhigh; rw [hu] at hlow hhigh
      have h1 : z < u := by nlinarith
      have h2 : u < z + 1 := by nlinarith
      omega
    exact ⟨d, z, hz_pos, hd_nsq,
      (hasPeriodicSqrtCF_iff_quadratic ha_pos ha_symm hz_pos hd_nsq).mpr hquad⟩

/-- Natural-number predecessor version of `exists_hasPeriodicSqrtCF_iff` for nonempty `a`. -/
theorem exists_hasPeriodicSqrtCF_iff_of_ne_nil {a : List ℕ} (hne : a ≠ [])
    (ha_pos : ∀ x ∈ a, 0 < x) (ha_symm : a.reverse = a) :
    (∃ d z : ℕ, 1 ≤ z ∧ ¬ IsSquare d ∧ HasPeriodicSqrtCF a d z) ↔
      ¬ (2 : ℤ) ∣ qSeq a a.length ∨ (2 : ℤ) ∣ rSeq a (a.length - 1 : ℕ) := by
  have hpos := List.length_pos_of_ne_nil hne; rw [Nat.cast_sub (by omega), Nat.cast_one]
  exact exists_hasPeriodicSqrtCF_iff ha_pos ha_symm

private lemma not_isSquare_three : ¬ IsSquare 3 := fun ⟨u, hu⟩ ↦ by
  match u with | 0 | 1 => contradiction | _ + 2 => nlinarith

/-- Witness separating $\lfloor \sqrt{d} \rfloor$ from $\lfloor d \rfloor$ in a periodic
continued fraction expansion: for $a = [1]$ and $d = 3$, `HasPeriodicSqrtCF [1] 3 1` holds with
$\lfloor \sqrt{3} \rfloor = 1$, whereas $\lfloor 3 \rfloor = 3 \ne 1$. -/
theorem prop1_floor_typo_counterexample :
    HasPeriodicSqrtCF [1] 3 1 ∧ ⌊Real.sqrt 3⌋ = (1 : ℤ) ∧ ⌊(3 : ℝ)⌋ = (3 : ℤ) ∧ (1 : ℤ) ≠ 3 := by
  have hcf : HasPeriodicSqrtCF [1] 3 1 :=
    (hasPeriodicSqrtCF_iff_quadratic (by decide) (by decide) le_rfl not_isSquare_three).mpr
      (by decide)
  exact ⟨hcf, hcf.1, by norm_num, by decide⟩

/-- Witness showing that evenness of $q_{t-1}$ and $q_{t-2} q_{t-3}$ is insufficient for
solvability: for $a = [2, 1, 2]$, both `qSeq [2, 1, 2] 3` and
`qSeq [2, 1, 2] 2 * qSeq [2, 1, 2] 1` are even, yet no $d, z \ge 1$ satisfy the quadratic
continuant equation and no nonsquare $d$ with $z \ge 1$ satisfies
`HasPeriodicSqrtCF [2, 1, 2] d z`. -/
theorem prop1_parity_iff_backward_counterexample :
    Even (qSeq [2, 1, 2] 3) ∧ Even (qSeq [2, 1, 2] 2 * qSeq [2, 1, 2] 1) ∧
      (¬ ∃ d z : ℕ, 1 ≤ z ∧ qSeq [2, 1, 2] 3 * (d : ℤ) =
        qSeq [2, 1, 2] 3 * (z : ℤ) ^ 2 + 2 * qSeq [2, 1, 2] 2 * (z : ℤ) + rSeq [2, 1, 2] 2) ∧
      (¬ ∃ d z : ℕ, 1 ≤ z ∧ ¬ IsSquare d ∧ HasPeriodicSqrtCF [2, 1, 2] d z) := by
  have hq3 : qSeq [2, 1, 2] 3 = 8 := by decide
  have hq2 : qSeq [2, 1, 2] 2 = 3 := by decide
  have hr2 : rSeq [2, 1, 2] 2 = 1 := by decide
  refine ⟨by rw [hq3]; decide, by rw [hq2, show qSeq [2, 1, 2] 1 = 2 by decide]; decide, ?_, ?_⟩
  · rintro ⟨d, z, _, h⟩; rw [hq3, hq2, hr2] at h; omega
  · rintro ⟨d, z, hz, hnsq, hcf⟩
    have hq := (hasPeriodicSqrtCF_iff_quadratic (by decide) (by decide) hz hnsq).mp hcf
    rw [show ([2, 1, 2] : List ℕ).length = 3 by rfl] at hq
    norm_num at hq; rw [hq3, hq2, hr2] at hq; omega

/-- Witness showing that the Pell solution coming from a periodic continued fraction need not
be fundamental when partial denominators exceed $2z$: for $a = [1, 2, 1, 2, 1]$ and $z = 1$,
the squarefree radicand $d = 3 \equiv 3 \pmod 4$ satisfies `HasPeriodicSqrtCF [1, 2, 1, 2, 1] 3 1`
and $26^2 - 3 \cdot 15^2 = 1$, yet $(26, 15)$ is not `Pell.IsFundamental` and in
$\mathcal{O}_{\mathbb{Q}(\sqrt{3})}$ we have $(2 + \sqrt{3})^3 = 26 + 15\sqrt{3}$. -/
theorem prop1_fundamental_unit_counterexample :
    Squarefree 3 ∧ 3 % 4 = 3 ∧ HasPeriodicSqrtCF [1, 2, 1, 2, 1] 3 1 ∧
      (∃ h : (26 : ℤ) ^ 2 - 3 * (15 : ℤ) ^ 2 = 1,
        ¬ Pell.IsFundamental (Pell.Solution₁.mk 26 15 h)) ∧
      (∀ (hsf : Squarefree (3 : ℤ)) (hd4 : (3 : ℤ) % 4 ≠ 1),
        let inst : Fact (¬ IsSquare (3 : ℤ)) := ⟨fun ⟨u, hu⟩ ↦ by
          rcases Int.isUnit_iff.mp (hsf u (by rw [hu])) with rfl | rfl <;> omega⟩
        let e := @QuadraticAlgebra.ringOfIntegersEquiv 3 inst hsf hd4
        (e.symm ⟨2, 1⟩) ^ 3 = e.symm ⟨26, 15⟩) := by
  have hcf : HasPeriodicSqrtCF [1, 2, 1, 2, 1] 3 1 :=
    (hasPeriodicSqrtCF_iff_quadratic (by decide) (by decide) le_rfl not_isSquare_three).mpr
      (by decide)
  have hsf3 : Squarefree 3 := by
    rw [Nat.squarefree_iff_prime_squarefree]; intro p hp hdvd
    have : p * p ≤ 3 := Nat.le_of_dvd (by decide) hdvd; nlinarith [hp.two_le]
  refine ⟨hsf3, by decide, hcf, ⟨by decide, fun hf ↦ ?_⟩, fun hsf hd4 ↦ ?_⟩
  · have hlt := hf.2.2 (by simp : (1 : ℤ) < (Pell.Solution₁.mk 2 1 (by decide)).x)
    change 26 ≤ 2 at hlt; omega
  · have hpow : (⟨2, 1⟩ : QuadraticAlgebra ℤ 3 0) ^ 3 = ⟨26, 15⟩ := by ext <;> decide
    dsimp only; rw [← map_pow, hpow]

end Papers.arxiv_2205_07016
