module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Williamson, "Sharp
   Indistinguishability Bounds from Non-Uniform Approximations", lipics-stacs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.lipics_stacs_2022_59.Preliminaries
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Chebyshev (Gram) Polynomials

This module constructs the orthonormal discrete Chebyshev (Gram) polynomials
$\{\phi_d\}_{d=0}^{n-1}$ on $D_n^{\text{in}}$ (Section 2.1, Equations (3)–(7)) via the discrete
Rodrigues formula $Q_d(j) = \Delta^d[j^{\underline{d}} (j - n)^{\underline{d}}]$, proves their
orthonormality, exact degrees, explicit leading coefficients, three-term recurrence (6)–(7),
unique basis expansion, pointwise bound $|\phi_d(x)| \le \sqrt{n}$, and exact second moment
$\frac{1}{n} \sum_{x \in D_n^{\text{in}}} x^2 \phi_d(x)^2 = b_d^2 + b_{d-1}^2$.
-/

public section

namespace Papers.lipics_stacs_2022_59

open Finset Polynomial
open scoped BigOperators Nat

/-! ### Inner product on $D_n^{\text{in}}$ (Equation (3)) -/

/-- The discrete inner product $(p, q) = \frac{1}{n} \sum_{x \in D_n^{\text{in}}} p(x) q(x)$
(Equation (3)). -/
@[expose] noncomputable def gramInner (n : ℕ) (p q : ℝ[X]) : ℝ :=
  (1 / (n : ℝ)) * ∑ x ∈ gridIn n, p.eval x * q.eval x

lemma gramInner_eq_avg (n : ℕ) (p q : ℝ[X]) :
    gramInner n p q = (1 / (n : ℝ)) * ∑ x ∈ gridIn n, p.eval x * q.eval x := rfl

lemma gramInner_eq_sum_range {n : ℕ} (hn : 0 < n) (p q : ℝ[X]) :
    gramInner n p q =
      (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, p.eval (gridInPt n j) * q.eval (gridInPt n j) := by
  rw [gramInner, gridIn_eq_image, Finset.sum_image]
  intro a _ b _ h
  exact gridInPt_injective hn h

lemma gramInner_comm (n : ℕ) (p q : ℝ[X]) : gramInner n p q = gramInner n q p := by
  simp only [gramInner, mul_comm]

lemma gramInner_add_left (n : ℕ) (p₁ p₂ q : ℝ[X]) :
    gramInner n (p₁ + p₂) q = gramInner n p₁ q + gramInner n p₂ q := by
  simp only [gramInner, eval_add, add_mul, Finset.sum_add_distrib, mul_add]

lemma gramInner_add_right (n : ℕ) (p q₁ q₂ : ℝ[X]) :
    gramInner n p (q₁ + q₂) = gramInner n p q₁ + gramInner n p q₂ := by
  simp only [gramInner, eval_add, mul_add, Finset.sum_add_distrib]

lemma gramInner_sub_left (n : ℕ) (p₁ p₂ q : ℝ[X]) :
    gramInner n (p₁ - p₂) q = gramInner n p₁ q - gramInner n p₂ q := by
  simp only [gramInner, eval_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]

lemma gramInner_C_mul_left (n : ℕ) (c : ℝ) (p q : ℝ[X]) :
    gramInner n (C c * p) q = c * gramInner n p q := by
  simp only [gramInner, eval_mul, eval_C]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma gramInner_C_mul_right (n : ℕ) (c : ℝ) (p q : ℝ[X]) :
    gramInner n p (C c * q) = c * gramInner n p q := by
  rw [gramInner_comm, gramInner_C_mul_left, gramInner_comm]

lemma gramInner_sum_left {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → ℝ[X]) (q : ℝ[X]) :
    gramInner n (∑ i ∈ s, f i) q = ∑ i ∈ s, gramInner n (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gramInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, gramInner_add_left, ih, Finset.sum_insert ha]

lemma gramInner_X_mul_left (n : ℕ) (p q : ℝ[X]) :
    gramInner n (X * p) q = gramInner n p (X * q) := by
  simp only [gramInner, eval_mul, eval_X]
  congr 1
  refine Finset.sum_congr rfl fun x _ => by ring

lemma gramInner_self_nonneg (n : ℕ) (p : ℝ[X]) : 0 ≤ gramInner n p p := by
  rw [gramInner]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => mul_self_nonneg _)

/-! ### Forward and backward difference operators on `ℝ[X]` -/

/-- Forward difference operator $(\Delta p)(x) = p(x + 1) - p(x)$. -/
private noncomputable def fwdDiff (p : ℝ[X]) : ℝ[X] :=
  p.comp (X + 1) - p

/-- Backward difference operator $(\nabla p)(x) = p(x) - p(x - 1)$. -/
private noncomputable def bwdDiff (p : ℝ[X]) : ℝ[X] :=
  p - p.comp (X - 1)

private lemma fwdDiff_eval (p : ℝ[X]) (x : ℝ) :
    (fwdDiff p).eval x = p.eval (x + 1) - p.eval x := by
  simp [fwdDiff, eval_comp]

private lemma bwdDiff_eval (p : ℝ[X]) (x : ℝ) :
    (bwdDiff p).eval x = p.eval x - p.eval (x - 1) := by
  simp [bwdDiff, eval_comp]

private lemma fwdDiff_add (p q : ℝ[X]) : fwdDiff (p + q) = fwdDiff p + fwdDiff q := by
  simp only [fwdDiff, add_comp]; ring

private lemma fwdDiff_C_mul (c : ℝ) (p : ℝ[X]) : fwdDiff (C c * p) = C c * fwdDiff p := by
  simp only [fwdDiff, mul_comp, C_comp]; ring

private lemma fwdDiff_C (c : ℝ) : fwdDiff (C c) = 0 := by
  simp [fwdDiff]

private lemma bwdDiff_add (p q : ℝ[X]) : bwdDiff (p + q) = bwdDiff p + bwdDiff q := by
  simp only [bwdDiff, add_comp]; ring

private lemma bwdDiff_C_mul (c : ℝ) (p : ℝ[X]) : bwdDiff (C c * p) = C c * bwdDiff p := by
  simp only [bwdDiff, mul_comp, C_comp]; ring

private lemma bwdDiff_C (c : ℝ) : bwdDiff (C c) = 0 := by
  simp [bwdDiff]

private lemma bwdDiff_zero : bwdDiff 0 = 0 := by
  simp [bwdDiff]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private lemma coeff_X_add_one_pow (m k : ℕ) :
    ((X + 1 : ℝ[X]) ^ m).coeff k = (m.choose k : ℝ) := by
  rw [add_pow]
  simp only [one_pow, mul_one, ← C_eq_natCast, coeff_finset_sum]
  have hterm : ∀ b ∈ Finset.range (m + 1),
      (X ^ b * C (m.choose b : ℝ)).coeff k = if k = b then (m.choose b : ℝ) else 0 := by
    intro b _
    rw [mul_comm, coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkm : k ≤ m
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro hk; exact (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))).elim
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkm), Nat.cast_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbm : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hbk : k ≠ b := fun h => hkm (h ▸ hbm)
    simp [hbk]

private lemma coeff_X_sub_one_pow (m k : ℕ) :
    ((X - 1 : ℝ[X]) ^ m).coeff k = (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) := by
  rw [sub_eq_add_neg, add_pow]
  simp only [coeff_finset_sum, ← C_eq_natCast, ← C_neg, ← C_1, ← C_pow]
  have hterm : ∀ b ∈ Finset.range (m + 1),
      (X ^ b * C ((-1 : ℝ) ^ (m - b)) * C (m.choose b : ℝ)).coeff k =
        if k = b then (-1 : ℝ) ^ (m - b) * (m.choose b : ℝ) else 0 := by
    intro b _
    rw [mul_assoc, ← C_mul, mul_comm (X ^ b), coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkm : k ≤ m
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro hk; exact (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))).elim
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkm), Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbm : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hbk : k ≠ b := fun h => hkm (h ▸ hbm)
    simp [hbk]

private lemma fwdDiff_X_pow_coeff (m k : ℕ) :
    (fwdDiff (X ^ m : ℝ[X])).coeff k = (m.choose k : ℝ) - if k = m then 1 else 0 := by
  simp only [fwdDiff, pow_comp, X_comp, coeff_sub, coeff_X_add_one_pow, coeff_X_pow]

private lemma bwdDiff_X_pow_coeff (m k : ℕ) :
    (bwdDiff (X ^ m : ℝ[X])).coeff k =
      (if k = m then 1 else 0) - (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) := by
  simp only [bwdDiff, pow_comp, X_comp, coeff_sub, coeff_X_sub_one_pow, coeff_X_pow]

private lemma fwdDiff_coeff_eq_zero_of_ge (p : ℝ[X]) {k : ℕ} (hk : p.natDegree ≤ k) :
    (fwdDiff p).coeff k = 0 := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  have hlin : ∀ s : Finset ℕ,
      fwdDiff (∑ i ∈ s, C (p.coeff i) * X ^ i) = ∑ i ∈ s, C (p.coeff i) * fwdDiff (X ^ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [fwdDiff]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, fwdDiff_add, fwdDiff_C_mul, ih, Finset.sum_insert ha]
  rw [hlin, coeff_finset_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have him : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_C_mul, fwdDiff_X_pow_coeff]
  by_cases hki : k = i
  · subst hki; simp
  · have hilt : i < k := lt_of_le_of_ne (him.trans hk) (Ne.symm hki)
    simp [Nat.choose_eq_zero_of_lt hilt, hki]

private lemma fwdDiff_coeff_pred (p : ℝ[X]) (hp : 1 ≤ p.natDegree) :
    (fwdDiff p).coeff (p.natDegree - 1) = (p.natDegree : ℝ) * p.leadingCoeff := by
  have hlin : ∀ s : Finset ℕ,
      fwdDiff (∑ i ∈ s, C (p.coeff i) * X ^ i) = ∑ i ∈ s, C (p.coeff i) * fwdDiff (X ^ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [fwdDiff]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, fwdDiff_add, fwdDiff_C_mul, ih, Finset.sum_insert ha]
  have hp_sum : fwdDiff p =
      ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * fwdDiff (X ^ i) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    exact hlin _
  rw [hp_sum, coeff_finset_sum]
  rw [Finset.sum_eq_single p.natDegree]
  · rw [coeff_C_mul, fwdDiff_X_pow_coeff]
    have hne : p.natDegree - 1 ≠ p.natDegree := by omega
    simp only [hne, ↓reduceIte, sub_zero]
    have hch : p.natDegree.choose (p.natDegree - 1) = p.natDegree := by
      have : p.natDegree = (p.natDegree - 1) + 1 := (Nat.sub_add_cancel hp).symm
      conv_lhs => rw [this]
      rw [Nat.add_sub_cancel, Nat.choose_succ_self_right]
      omega
    rw [hch, leadingCoeff, mul_comm]
  · intro i hi hine
    have him : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hile : i ≤ p.natDegree - 1 := by omega
    rw [coeff_C_mul, fwdDiff_X_pow_coeff]
    by_cases hki : p.natDegree - 1 = i
    · rw [← hki, Nat.choose_self]; simp
    · have hilt : i < p.natDegree - 1 := lt_of_le_of_ne hile (Ne.symm hki)
      simp [Nat.choose_eq_zero_of_lt hilt, hki]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

private lemma natDegree_fwdDiff_eq (p : ℝ[X]) (hp : 1 ≤ p.natDegree) :
    (fwdDiff p).natDegree = p.natDegree - 1 := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hlc : (fwdDiff p).coeff (p.natDegree - 1) ≠ 0 := by
    rw [fwdDiff_coeff_pred p hp]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (leadingCoeff_ne_zero.mpr hp0)
  refine le_antisymm ?_ (le_natDegree_of_ne_zero hlc)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  exact fwdDiff_coeff_eq_zero_of_ge p (by omega)

private lemma leadingCoeff_fwdDiff (p : ℝ[X]) (hp : 1 ≤ p.natDegree) :
    (fwdDiff p).leadingCoeff = (p.natDegree : ℝ) * p.leadingCoeff := by
  rw [leadingCoeff, natDegree_fwdDiff_eq p hp, fwdDiff_coeff_pred p hp]

private lemma bwdDiff_coeff_eq_zero_of_ge (p : ℝ[X]) {k : ℕ} (hk : p.natDegree ≤ k) :
    (bwdDiff p).coeff k = 0 := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  have hlin : ∀ s : Finset ℕ,
      bwdDiff (∑ i ∈ s, C (p.coeff i) * X ^ i) = ∑ i ∈ s, C (p.coeff i) * bwdDiff (X ^ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [bwdDiff]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, bwdDiff_add, bwdDiff_C_mul, ih, Finset.sum_insert ha]
  rw [hlin, coeff_finset_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have him : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_C_mul, bwdDiff_X_pow_coeff]
  by_cases hki : k = i
  · subst hki; simp
  · have hilt : i < k := lt_of_le_of_ne (him.trans hk) (Ne.symm hki)
    simp [Nat.choose_eq_zero_of_lt hilt, hki]

private lemma bwdDiff_coeff_pred (p : ℝ[X]) (hp : 1 ≤ p.natDegree) :
    (bwdDiff p).coeff (p.natDegree - 1) = (p.natDegree : ℝ) * p.leadingCoeff := by
  have hlin : ∀ s : Finset ℕ,
      bwdDiff (∑ i ∈ s, C (p.coeff i) * X ^ i) = ∑ i ∈ s, C (p.coeff i) * bwdDiff (X ^ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [bwdDiff]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, bwdDiff_add, bwdDiff_C_mul, ih, Finset.sum_insert ha]
  have hp_sum : bwdDiff p =
      ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * bwdDiff (X ^ i) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    exact hlin _
  rw [hp_sum, coeff_finset_sum]
  rw [Finset.sum_eq_single p.natDegree]
  · rw [coeff_C_mul, bwdDiff_X_pow_coeff]
    have hne : p.natDegree - 1 ≠ p.natDegree := by omega
    simp only [hne, ↓reduceIte, zero_sub]
    have hsub : p.natDegree - (p.natDegree - 1) = 1 := by omega
    have hch : p.natDegree.choose (p.natDegree - 1) = p.natDegree := by
      have : p.natDegree = (p.natDegree - 1) + 1 := (Nat.sub_add_cancel hp).symm
      conv_lhs => rw [this]
      rw [Nat.add_sub_cancel, Nat.choose_succ_self_right]
      omega
    rw [hsub, pow_one, hch, leadingCoeff]
    ring
  · intro i hi hine
    have him : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hile : i ≤ p.natDegree - 1 := by omega
    rw [coeff_C_mul, bwdDiff_X_pow_coeff]
    by_cases hki : p.natDegree - 1 = i
    · rw [← hki, Nat.choose_self, Nat.sub_self, pow_zero]; simp
    · have hilt : i < p.natDegree - 1 := lt_of_le_of_ne hile (Ne.symm hki)
      simp [Nat.choose_eq_zero_of_lt hilt, hki]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

private lemma bwdDiff_eq_zero_of_natDegree_eq_zero {p : ℝ[X]} (hp : p.natDegree = 0) :
    bwdDiff p = 0 := by
  rw [eq_C_of_natDegree_eq_zero hp, bwdDiff_C]

private lemma natDegree_bwdDiff_le (p : ℝ[X]) : (bwdDiff p).natDegree ≤ p.natDegree - 1 := by
  by_cases hp : p.natDegree = 0
  · rw [bwdDiff_eq_zero_of_natDegree_eq_zero hp]; simp
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact bwdDiff_coeff_eq_zero_of_ge p (by omega)

private lemma bwdDiff_iterate_eq_zero_of_natDegree_lt (d : ℕ) :
    ∀ p : ℝ[X], p.natDegree < d → bwdDiff^[d] p = 0 := by
  induction d with
  | zero => intro p hp; omega
  | succ d ih =>
    intro p hp
    rw [Function.iterate_succ_apply]
    by_cases hp0 : p.natDegree = 0
    · rw [bwdDiff_eq_zero_of_natDegree_eq_zero hp0]
      exact Function.iterate_fixed bwdDiff_zero d
    · exact ih (bwdDiff p) ((natDegree_bwdDiff_le p).trans_lt (by omega))

private lemma bwdDiff_iterate_eq_C_of_natDegree_eq (d : ℕ) :
    ∀ p : ℝ[X], p.natDegree = d → bwdDiff^[d] p = C ((d ! : ℝ) * p.leadingCoeff) := by
  induction d with
  | zero =>
    intro p hp
    simp [leadingCoeff, hp, ← eq_C_of_natDegree_eq_zero hp]
  | succ d ih =>
    intro p hp
    rw [Function.iterate_succ_apply]
    have hp1 : 1 ≤ p.natDegree := by omega
    have hdeg : (bwdDiff p).natDegree = d := by
      have hp0 : p ≠ 0 := fun h => by simp [h] at hp1
      have hlc : (bwdDiff p).coeff d ≠ 0 := by
        have h := bwdDiff_coeff_pred p hp1
        rw [hp, Nat.add_sub_cancel] at h
        rw [h]
        exact mul_ne_zero (by positivity) (leadingCoeff_ne_zero.mpr hp0)
      refine le_antisymm ?_ (le_natDegree_of_ne_zero hlc)
      have := natDegree_bwdDiff_le p
      omega
    have hlc_eq : (bwdDiff p).leadingCoeff = ((d + 1 : ℕ) : ℝ) * p.leadingCoeff := by
      rw [leadingCoeff, hdeg]
      have h := bwdDiff_coeff_pred p hp1
      rwa [hp, Nat.add_sub_cancel] at h
    rw [ih (bwdDiff p) hdeg, hlc_eq, Nat.factorial_succ, Nat.cast_mul]
    congr 1
    ring

private lemma natDegree_fwdDiff_iterate_eq (d : ℕ) :
    ∀ p : ℝ[X], d ≤ p.natDegree →
      (fwdDiff^[d] p).natDegree = p.natDegree - d ∧
        (fwdDiff^[d] p).leadingCoeff =
          ((p.natDegree.descFactorial d : ℕ) : ℝ) * p.leadingCoeff := by
  induction d with
  | zero => intro p _; simp
  | succ d ih =>
    intro p hdp
    rw [Function.iterate_succ_apply]
    have hp1 : 1 ≤ p.natDegree := by omega
    have hdeg1 : (fwdDiff p).natDegree = p.natDegree - 1 := natDegree_fwdDiff_eq p hp1
    have hlc1 : (fwdDiff p).leadingCoeff = (p.natDegree : ℝ) * p.leadingCoeff :=
      leadingCoeff_fwdDiff p hp1
    obtain ⟨hdeg2, hlc2⟩ := ih (fwdDiff p) (by omega)
    refine ⟨by omega, ?_⟩
    rw [hlc2, hdeg1, hlc1, ← mul_assoc]
    congr 1
    have hdesc : p.natDegree.descFactorial (d + 1) =
        (p.natDegree - 1).descFactorial d * p.natDegree := by
      have hp' : p.natDegree = (p.natDegree - 1) + 1 := (Nat.sub_add_cancel hp1).symm
      conv_lhs => rw [hp']
      rw [Nat.succ_descFactorial_succ, mul_comm, ← hp']
    rw [hdesc, Nat.cast_mul]

/-! ### Summation by parts for discrete differences -/

private lemma sum_fwdDiff_mul_eq_neg_sum_mul_bwdDiff (n : ℕ) (F q : ℝ[X])
    (hF0 : F.eval 0 = 0) (hFn : F.eval (n : ℝ) = 0) :
    ∑ j ∈ Finset.range n, (fwdDiff F).eval (j : ℝ) * q.eval (j : ℝ) =
      -∑ j ∈ Finset.range n, F.eval (j : ℝ) * (bwdDiff q).eval (j : ℝ) := by
  simp_rw [fwdDiff_eval, bwdDiff_eval, sub_mul, mul_sub, Finset.sum_sub_distrib]
  suffices hshift :
      ∑ j ∈ Finset.range n, F.eval ((j : ℝ) + 1) * q.eval (j : ℝ) =
        ∑ j ∈ Finset.range n, F.eval (j : ℝ) * q.eval ((j : ℝ) - 1) by
    linarith
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h1 : F.eval ((m : ℝ) + 1) = 0 := by simpa [Nat.cast_add, Nat.cast_one] using hFn
    simp only [Nat.cast_zero, hF0, zero_mul, add_zero, h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring_nf

private lemma fwdDiff_iterate_eval_zero_of_vanish (r : ℕ) :
    ∀ (F : ℝ[X]) (x : ℝ), (∀ s ≤ r, F.eval (x + (s : ℝ)) = 0) →
      (fwdDiff^[r] F).eval x = 0 := by
  induction r with
  | zero =>
    intro F x h
    simpa using h 0 (le_refl 0)
  | succ r ih =>
    intro F x h
    rw [Function.iterate_succ_apply']
    rw [fwdDiff_eval]
    have h1 : (fwdDiff^[r] F).eval (x + 1) = 0 := by
      refine ih F (x + 1) fun s hs => ?_
      have := h (s + 1) (by omega)
      push_cast at this
      simpa [add_assoc, add_comm, add_left_comm] using this
    have h2 : (fwdDiff^[r] F).eval x = 0 :=
      ih F x fun s hs => h s (by omega)
    rw [h1, h2, sub_self]

private lemma sum_fwdDiff_iterate_mul (d n : ℕ) :
    ∀ (F q : ℝ[X]),
      (∀ s < d, F.eval (s : ℝ) = 0 ∧ F.eval ((n + s : ℕ) : ℝ) = 0) →
      ∑ j ∈ Finset.range n, (fwdDiff^[d] F).eval (j : ℝ) * q.eval (j : ℝ) =
        (-1 : ℝ) ^ d * ∑ j ∈ Finset.range n, F.eval (j : ℝ) * (bwdDiff^[d] q).eval (j : ℝ) := by
  induction d with
  | zero => intro F q _; simp
  | succ d ih =>
    intro F q hvan
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    have h0 : (fwdDiff^[d] F).eval 0 = 0 := by
      refine fwdDiff_iterate_eval_zero_of_vanish d F 0 fun s hs => ?_
      simpa using (hvan s (by omega)).1
    have hn : (fwdDiff^[d] F).eval (n : ℝ) = 0 := by
      refine fwdDiff_iterate_eval_zero_of_vanish d F (n : ℝ) fun s hs => ?_
      have := (hvan s (by omega)).2
      push_cast at this
      exact this
    rw [sum_fwdDiff_mul_eq_neg_sum_mul_bwdDiff n (fwdDiff^[d] F) q h0 hn]
    rw [ih F (bwdDiff q) fun s hs => hvan s (by omega)]
    rw [pow_succ']
    ring

/-! ### Chu-Vandermonde parallel summation identity -/

private lemma sum_range_choose_mul_choose_sub (M : ℕ) :
    ∀ a b : ℕ, ∑ j ∈ Finset.range (M + 1), j.choose a * (M - j).choose b =
      (M + 1).choose (a + b + 1) := by
  induction M with
  | zero =>
    intro a b
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    cases a <;> cases b <;> simp [Nat.choose_eq_zero_of_lt]
  | succ m ih =>
    intro a b
    cases b with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one, add_zero]
      rw [Finset.sum_range_succ]
      have h0 := ih a 0
      simp only [Nat.choose_zero_right, mul_one, add_zero] at h0
      rw [h0, add_comm, ← Nat.choose_succ_succ]
    | succ b =>
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have hsplit : ∀ j ∈ Finset.range (m + 1),
          j.choose a * (m + 1 - j).choose (b + 1) =
            j.choose a * (m - j).choose b + j.choose a * (m - j).choose (b + 1) := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : m + 1 - j = (m - j) + 1 := by omega
        rw [hsub, Nat.choose_succ_succ, mul_add]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih a b, ih a (b + 1)]
      have heq : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
      rw [heq]
      exact (Nat.choose_succ_succ (m + 1) (a + b + 1)).symm

/-! ### Discrete Rodrigues polynomials -/

private lemma descPochhammer_monic_real (d : ℕ) : (descPochhammer ℝ d).Monic := by
  induction d with
  | zero => simp [monic_one]
  | succ d ih =>
    rw [descPochhammer_succ_right]
    exact ih.mul (monic_X_sub_C _)

/-- Base polynomial $w_d(j) = j^{\underline{d}} (j - n)^{\underline{d}}$ for the discrete
Rodrigues construction. -/
private noncomputable def rodriguesBase (n d : ℕ) : ℝ[X] :=
  descPochhammer ℝ d * (descPochhammer ℝ d).comp (X - C (n : ℝ))

/-- Discrete Rodrigues polynomial
$Q_d(j) = \Delta^d [j^{\underline{d}} (j - n)^{\underline{d}}]$. -/
private noncomputable def rodriguesPoly (n d : ℕ) : ℝ[X] :=
  fwdDiff^[d] (rodriguesBase n d)

private lemma rodriguesBase_monic (n d : ℕ) : (rodriguesBase n d).Monic := by
  refine (descPochhammer_monic_real d).mul ?_
  have h1 : (X - C (n : ℝ) : ℝ[X]).Monic := monic_X_sub_C (n : ℝ)
  exact (descPochhammer_monic_real d).comp h1 (by rw [natDegree_X_sub_C]; exact one_ne_zero)

private lemma rodriguesBase_natDegree (n d : ℕ) : (rodriguesBase n d).natDegree = 2 * d := by
  have h1 : (descPochhammer ℝ d).Monic := descPochhammer_monic_real d
  have h2 : ((descPochhammer ℝ d).comp (X - C (n : ℝ))).Monic :=
    h1.comp (monic_X_sub_C _) (by rw [natDegree_X_sub_C]; exact one_ne_zero)
  rw [rodriguesBase, h1.natDegree_mul h2, descPochhammer_natDegree,
    natDegree_comp, descPochhammer_natDegree, natDegree_X_sub_C, mul_one]
  ring

private lemma rodriguesBase_vanish (n d s : ℕ) (hs : s < d) :
    (rodriguesBase n d).eval (s : ℝ) = 0 ∧ (rodriguesBase n d).eval ((n + s : ℕ) : ℝ) = 0 := by
  constructor
  · simp only [rodriguesBase, eval_mul, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_zero_iff_lt.mpr hs, Nat.cast_zero, zero_mul]
  · simp only [rodriguesBase, eval_mul, eval_comp, eval_sub, eval_X, eval_C]
    have harg : ((n + s : ℕ) : ℝ) - (n : ℝ) = (s : ℝ) := by push_cast; ring
    have hzero : (descPochhammer ℝ d).eval (s : ℝ) = 0 := by
      rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr hs,
        Nat.cast_zero]
    rw [harg, hzero, mul_zero]

private lemma rodriguesPoly_natDegree (n d : ℕ) : (rodriguesPoly n d).natDegree = d := by
  have h := (natDegree_fwdDiff_iterate_eq d (rodriguesBase n d)
    (by rw [rodriguesBase_natDegree]; omega)).1
  rw [rodriguesBase_natDegree] at h
  rw [rodriguesPoly, h]
  omega

private lemma rodriguesPoly_leadingCoeff (n d : ℕ) :
    (rodriguesPoly n d).leadingCoeff = ((2 * d).descFactorial d : ℝ) := by
  have h := (natDegree_fwdDiff_iterate_eq d (rodriguesBase n d)
    (by rw [rodriguesBase_natDegree]; omega)).2
  rw [rodriguesBase_natDegree, (rodriguesBase_monic n d).leadingCoeff, mul_one] at h
  exact h

private lemma rodriguesPoly_ortho (n d : ℕ) (q : ℝ[X]) (hq : q.natDegree < d) :
    ∑ j ∈ Finset.range n, (rodriguesPoly n d).eval (j : ℝ) * q.eval (j : ℝ) = 0 := by
  rw [rodriguesPoly, sum_fwdDiff_iterate_mul d n (rodriguesBase n d) q (rodriguesBase_vanish n d)]
  rw [bwdDiff_iterate_eq_zero_of_natDegree_lt d q hq]
  simp

private lemma descPochhammer_eval_neg_shift (d : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ d * (descPochhammer ℝ d).eval (-x) =
      (descPochhammer ℝ d).eval (x + (d : ℝ) - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    conv_lhs => rw [descPochhammer_succ_right]
    conv_rhs => rw [descPochhammer_succ_left]
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_natCast, eval_comp, pow_succ']
    have hshift : (descPochhammer ℝ d).eval (x + ((d + 1 : ℕ) : ℝ) - 1 - 1) =
        (descPochhammer ℝ d).eval (x + (d : ℝ) - 1) := by
      congr 1; push_cast; ring
    rw [hshift, ← ih]
    push_cast
    ring

private lemma rodriguesPoly_norm_sq {n d : ℕ} (hd : d < n) :
    ∑ j ∈ Finset.range n, (rodriguesPoly n d).eval (j : ℝ) * (rodriguesPoly n d).eval (j : ℝ) =
      ((d ! : ℝ) ^ 2 / (2 * (d : ℝ) + 1)) * (((n + d)! : ℝ) / ((n - d - 1)! : ℝ)) := by
  have hrew :
      ∑ j ∈ Finset.range n, (rodriguesPoly n d).eval (j : ℝ) * (rodriguesPoly n d).eval (j : ℝ) =
        ∑ j ∈ Finset.range n,
          (fwdDiff^[d] (rodriguesBase n d)).eval (j : ℝ) * (rodriguesPoly n d).eval (j : ℝ) := rfl
  rw [hrew, sum_fwdDiff_iterate_mul d n (rodriguesBase n d) (rodriguesPoly n d)
    (rodriguesBase_vanish n d)]
  rw [bwdDiff_iterate_eq_C_of_natDegree_eq d (rodriguesPoly n d) (rodriguesPoly_natDegree n d)]
  rw [rodriguesPoly_leadingCoeff]
  have hdesc_fac : (d ! : ℝ) * ((2 * d).descFactorial d : ℝ) = ((2 * d)! : ℝ) := by
    have h : (2 * d).descFactorial d * d ! = (2 * d)! := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose (2 * d) d
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : d ≤ 2 * d)
      have hsub : 2 * d - d = d := by omega
      rw [hsub] at h2
      nlinarith
    exact_mod_cast (mul_comm (d !) _ ▸ h)
  simp only [eval_C, hdesc_fac]
  have hpull :
      (-1 : ℝ) ^ d * ∑ j ∈ Finset.range n, (rodriguesBase n d).eval (j : ℝ) * ((2 * d)! : ℝ) =
        ((2 * d)! : ℝ) * ∑ j ∈ Finset.range n, (-1 : ℝ) ^ d * (rodriguesBase n d).eval (j : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hpull]
  have hterm : ∀ j ∈ Finset.range n,
      (-1 : ℝ) ^ d * (rodriguesBase n d).eval (j : ℝ) =
        ((d ! : ℝ) ^ 2) * ((j.choose d : ℕ) : ℝ) * (((n + d - 1 - j).choose d : ℕ) : ℝ) := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    simp only [rodriguesBase, eval_mul, eval_comp, eval_sub, eval_X, eval_C]
    have hneg : (j : ℝ) - (n : ℝ) = -((n : ℝ) - (j : ℝ)) := by ring
    rw [mul_left_comm, hneg, descPochhammer_eval_neg_shift]
    have hnat : (n : ℝ) - (j : ℝ) + (d : ℝ) - 1 = ((n + d - 1 - j : ℕ) : ℝ) := by
      have h1 : j ≤ n + d - 1 := by omega
      have h2 : 1 ≤ n + d := by omega
      rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_add, Nat.cast_one]
      ring
    rw [hnat, descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsum_pull :
      ∑ j ∈ Finset.range n,
        ((d ! : ℝ) ^ 2) * ((j.choose d : ℕ) : ℝ) * (((n + d - 1 - j).choose d : ℕ) : ℝ) =
      (d ! : ℝ) ^ 2 *
        ((∑ j ∈ Finset.range n, j.choose d * (n + d - 1 - j).choose d : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [hsum_pull]
  have hext :
      ∑ j ∈ Finset.range n, j.choose d * (n + d - 1 - j).choose d =
        ∑ j ∈ Finset.range (n + d), j.choose d * (n + d - 1 - j).choose d := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hjnot => ?_
    have hjnd : j < n + d := Finset.mem_range.mp hj
    have hjn : n ≤ j := Nat.le_of_not_lt (by simpa using hjnot)
    have hlt : n + d - 1 - j < d := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
  rw [hext]
  have hnd : n + d = (n + d - 1) + 1 := by omega
  have hvand :
      ∑ j ∈ Finset.range (n + d), j.choose d * (n + d - 1 - j).choose d =
        (n + d).choose (2 * d + 1) := by
    have h1 := sum_range_choose_mul_choose_sub (n + d - 1) d d
    rw [← hnd] at h1
    have hd2 : d + d + 1 = 2 * d + 1 := by omega
    rw [hd2] at h1
    exact h1
  rw [hvand]
  have hch_eq :
      (((n + d).choose (2 * d + 1) : ℕ) : ℝ) * ((2 * d + 1)! : ℝ) * ((n - d - 1)! : ℝ) =
        ((n + d)! : ℝ) := by
    have hsub : n + d - (2 * d + 1) = n - d - 1 := by omega
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * d + 1 ≤ n + d)
    rw [hsub] at h
    exact_mod_cast h
  have hfac2d1 : ((2 * d + 1)! : ℝ) = (2 * (d : ℝ) + 1) * ((2 * d)! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hpos1 : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  have hpos2 : ((2 * d)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpos3 : ((n - d - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_div : (((n + d).choose (2 * d + 1) : ℕ) : ℝ) =
      ((n + d)! : ℝ) / ((2 * (d : ℝ) + 1) * ((2 * d)! : ℝ) * ((n - d - 1)! : ℝ)) := by
    rw [eq_div_iff (by positivity)]
    rw [hfac2d1] at hch_eq
    linarith
  rw [hch_div]
  field_simp

/-! ### Orthonormal discrete Chebyshev (Gram) polynomials $\phi_d$ on $D_n^{\text{in}}$ -/

/-- Unnormalized Gram polynomial obtained by pulling back `rodriguesPoly n d` to $D_n^{\text{in}}$
via $j = \frac{n x + n - 1}{2}$. -/
private noncomputable def gramPolyUnnorm (n d : ℕ) : ℝ[X] :=
  (rodriguesPoly n d).comp (C ((n : ℝ) / 2) * X + C (((n : ℝ) - 1) / 2))

private lemma gramPolyUnnorm_eval_gridInPt {n d j : ℕ} (hn : 0 < n) :
    (gramPolyUnnorm n d).eval (gridInPt n j) = (rodriguesPoly n d).eval (j : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [gramPolyUnnorm, eval_comp, eval_add, eval_mul, eval_C, eval_X, gridInPt_apply]
  congr 1
  field_simp
  ring

private lemma natDegree_linear (a b : ℝ) (ha : a ≠ 0) : (C a * X + C b).natDegree = 1 := by
  have h1 : (C a * X : ℝ[X]).natDegree = 1 := natDegree_C_mul_X a ha
  have hlt : (C b : ℝ[X]).natDegree < (C a * X : ℝ[X]).natDegree := by
    rw [natDegree_C, h1]; exact zero_lt_one
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, h1]

private lemma gramPolyUnnorm_natDegree {n d : ℕ} (hn : 0 < n) :
    (gramPolyUnnorm n d).natDegree = d := by
  rw [gramPolyUnnorm, natDegree_comp, rodriguesPoly_natDegree]
  have hlin : (C ((n : ℝ) / 2) * X + C (((n : ℝ) - 1) / 2)).natDegree = 1 :=
    natDegree_linear _ _ (by positivity)
  rw [hlin, mul_one]

private lemma gramPolyUnnorm_leadingCoeff {n d : ℕ} (hn : 0 < n) :
    (gramPolyUnnorm n d).leadingCoeff =
      ((2 * d).descFactorial d : ℝ) * ((n : ℝ) / 2) ^ d := by
  rw [gramPolyUnnorm]
  have hlin_deg : (C ((n : ℝ) / 2) * X + C (((n : ℝ) - 1) / 2)).natDegree = 1 :=
    natDegree_linear _ _ (by positivity)
  have hlin_lc : (C ((n : ℝ) / 2) * X + C (((n : ℝ) - 1) / 2)).leadingCoeff = (n : ℝ) / 2 := by
    rw [leadingCoeff, hlin_deg, coeff_add, coeff_C_mul_X, coeff_C]
    simp
  rw [leadingCoeff_comp (by omega : (C ((n : ℝ) / 2) * X + C (((n : ℝ) - 1) / 2)).natDegree ≠ 0),
    rodriguesPoly_leadingCoeff, rodriguesPoly_natDegree, hlin_lc]

private lemma gramInner_unnorm_self {n d : ℕ} (hd : d < n) :
    gramInner n (gramPolyUnnorm n d) (gramPolyUnnorm n d) =
      ((d ! : ℝ) ^ 2 / ((n : ℝ) * (2 * (d : ℝ) + 1))) *
        (((n + d)! : ℝ) / ((n - d - 1)! : ℝ)) := by
  have hn : 0 < n := by omega
  rw [gramInner_eq_sum_range hn]
  simp_rw [gramPolyUnnorm_eval_gridInPt hn]
  rw [rodriguesPoly_norm_sq hd]
  field_simp

private lemma gramInner_unnorm_self_pos {n d : ℕ} (hd : d < n) :
    0 < gramInner n (gramPolyUnnorm n d) (gramPolyUnnorm n d) := by
  rw [gramInner_unnorm_self hd]
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  positivity

private lemma gramInner_unnorm_ortho {n d : ℕ} (hd : d < n) (q : ℝ[X]) (hq : q.natDegree < d) :
    gramInner n (gramPolyUnnorm n d) q = 0 := by
  have hn : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [gramInner_eq_sum_range hn]
  let q' : ℝ[X] := q.comp (C (2 / (n : ℝ)) * X + C ((1 - (n : ℝ)) / (n : ℝ)))
  have hq'_eval : ∀ j : ℕ, q.eval (gridInPt n j) = q'.eval (j : ℝ) := by
    intro j
    simp only [q', eval_comp, eval_add, eval_mul, eval_C, eval_X, gridInPt_apply]
    congr 1
    field_simp
    ring
  have hq'_deg : q'.natDegree < d := by
    have hdeg_le : q'.natDegree ≤ q.natDegree := by
      rw [natDegree_comp]
      have hlin : (C (2 / (n : ℝ)) * X + C ((1 - (n : ℝ)) / (n : ℝ))).natDegree = 1 :=
        natDegree_linear _ _ (by positivity)
      rw [hlin, mul_one]
    exact lt_of_le_of_lt hdeg_le hq
  simp_rw [gramPolyUnnorm_eval_gridInPt hn, hq'_eval]
  rw [rodriguesPoly_ortho n d q' hq'_deg, mul_zero]

/-- The orthonormal discrete Chebyshev (Gram) polynomial $\phi_d$ for parameter $n$
(Section 2.1). -/
noncomputable def gramPoly (n d : ℕ) : ℝ[X] :=
  C ((Real.sqrt (gramInner n (gramPolyUnnorm n d) (gramPolyUnnorm n d)))⁻¹) * gramPolyUnnorm n d

/-- Recurrence coefficient $\alpha_{d-1} = \frac{n}{d} \sqrt{\frac{d^2 - 1/4}{n^2 - d^2}}$
(Equation (7)), indexed so `gramAlpha n i` is $\alpha_i$ (i.e., $d = i + 1$). -/
@[expose] noncomputable def gramAlpha (n i : ℕ) : ℝ :=
  ((n : ℝ) / ((i + 1 : ℕ) : ℝ)) *
    Real.sqrt ((((i + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) / ((n : ℝ) ^ 2 - ((i + 1 : ℕ) : ℝ) ^ 2))

lemma gramAlpha_formula (n i : ℕ) :
    gramAlpha n i =
      ((n : ℝ) / ((i + 1 : ℕ) : ℝ)) *
        Real.sqrt ((((i + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) / ((n : ℝ) ^ 2 - ((i + 1 : ℕ) : ℝ) ^ 2)) := rfl

lemma gramAlpha_pos {n i : ℕ} (hi : i + 1 < n) : 0 < gramAlpha n i := by
  rw [gramAlpha]
  have h1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) ^ 2 - 1 / 4 := by
    have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + 1)
    nlinarith
  have h2 : (0 : ℝ) < (n : ℝ) ^ 2 - ((i + 1 : ℕ) : ℝ) ^ 2 := by
    have : ((i + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hi
    nlinarith
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  positivity

/-- Equation (5): $\deg(\phi_d) = d$ for all $d < n$. -/
theorem gramPoly_natDegree {n d : ℕ} (hd : d < n) : (gramPoly n d).natDegree = d := by
  have hn : 0 < n := by omega
  have hne : (Real.sqrt (gramInner n (gramPolyUnnorm n d) (gramPolyUnnorm n d)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (gramInner_unnorm_self_pos hd))
  rw [gramPoly, natDegree_C_mul hne, gramPolyUnnorm_natDegree hn]

lemma gramPoly_leadingCoeff_pos {n d : ℕ} (hd : d < n) : 0 < (gramPoly n d).leadingCoeff := by
  have hn : 0 < n := by omega
  rw [gramPoly, leadingCoeff_mul, leadingCoeff_C, gramPolyUnnorm_leadingCoeff hn]
  have hdesc : 0 < (2 * d).descFactorial d :=
    Nat.descFactorial_pos.mpr (by omega)
  have hsqrt : 0 < Real.sqrt (gramInner n (gramPolyUnnorm n d) (gramPolyUnnorm n d)) :=
    Real.sqrt_pos.mpr (gramInner_unnorm_self_pos hd)
  positivity

lemma gramPoly_leadingCoeff_sq {n d : ℕ} (hd : d < n) :
    ((gramPoly n d).leadingCoeff) ^ 2 =
      ((((2 * d)! : ℝ) ^ 2 * (2 * (d : ℝ) + 1) * (n : ℝ) ^ (2 * d + 1)) /
        (4 ^ d * (d ! : ℝ) ^ 4)) *
        (((n - d - 1)! : ℝ) / ((n + d)! : ℝ)) := by
  have hn : 0 < n := by omega
  have hpos := gramInner_unnorm_self_pos hd
  rw [gramPoly, leadingCoeff_mul, leadingCoeff_C, mul_pow, inv_pow, Real.sq_sqrt hpos.le,
    gramPolyUnnorm_leadingCoeff hn, gramInner_unnorm_self hd]
  have hdesc_fac : ((2 * d).descFactorial d : ℝ) * (d ! : ℝ) = ((2 * d)! : ℝ) := by
    have h : (2 * d).descFactorial d * d ! = (2 * d)! := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose (2 * d) d
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : d ≤ 2 * d)
      have hsub : 2 * d - d = d := by omega
      rw [hsub] at h2
      nlinarith
    exact_mod_cast h
  have hdesc_eq : ((2 * d).descFactorial d : ℝ) = ((2 * d)! : ℝ) / (d ! : ℝ) := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))]
    exact hdesc_fac
  rw [hdesc_eq]
  have h2d : (n : ℝ) ^ (2 * d + 1) = (n : ℝ) ^ (2 * d) * (n : ℝ) := by rw [pow_succ]
  rw [mul_pow, div_pow, div_pow, div_pow]
  have hn2d : ((n : ℝ) ^ d) ^ 2 = (n : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm]
  have h22d : ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hn2d, h22d, h2d]
  have hne1 : (d ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hne2 : ((n + d)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : ((n - d - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne4 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hne5 : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- Equations (3) & (4): The discrete Chebyshev polynomials $\{\phi_d\}_{d < n}$ are orthonormal
with respect to `gramInner n`. -/
theorem gramPoly_orthonormal {n i j : ℕ} (hi : i < n) (hj : j < n) :
    gramInner n (gramPoly n i) (gramPoly n j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [gramPoly, gramInner_C_mul_left, gramInner_C_mul_right]
    have hpos := gramInner_unnorm_self_pos hi
    calc
      (Real.sqrt (gramInner n (gramPolyUnnorm n i) (gramPolyUnnorm n i)))⁻¹ *
          ((Real.sqrt (gramInner n (gramPolyUnnorm n i) (gramPolyUnnorm n i)))⁻¹ *
            gramInner n (gramPolyUnnorm n i) (gramPolyUnnorm n i))
        = (Real.sqrt (gramInner n (gramPolyUnnorm n i) (gramPolyUnnorm n i)) ^ 2)⁻¹ *
            gramInner n (gramPolyUnnorm n i) (gramPolyUnnorm n i) := by ring
      _ = (gramInner n (gramPolyUnnorm n i) (gramPolyUnnorm n i))⁻¹ *
            gramInner n (gramPolyUnnorm n i) (gramPolyUnnorm n i) := by rw [Real.sq_sqrt hpos.le]
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · simp only [hij, ↓reduceIte]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [gramInner_comm, gramPoly, gramInner_C_mul_left,
        gramInner_unnorm_ortho hj (gramPoly n i) (by rw [gramPoly_natDegree hi]; exact hlt),
        mul_zero]
    · rw [gramPoly, gramInner_C_mul_left,
        gramInner_unnorm_ortho hi (gramPoly n j) (by rw [gramPoly_natDegree hj]; exact hgt),
        mul_zero]

/-- Orthogonality of $\phi_d$ to all polynomials of degree $< d$. -/
theorem gramInner_gramPoly_eq_zero_of_natDegree_lt {n d : ℕ} (hd : d < n)
    (q : ℝ[X]) (hq : q.natDegree < d) :
    gramInner n (gramPoly n d) q = 0 := by
  rw [gramPoly, gramInner_C_mul_left, gramInner_unnorm_ortho hd q hq, mul_zero]

/-- Equation (4) explicit form: $\phi_0 = 1$ for $n \ge 1$. -/
theorem gramPoly_zero {n : ℕ} (hn : 0 < n) : gramPoly n 0 = 1 := by
  have h0 : gramPolyUnnorm n 0 = 1 := by
    simp [gramPolyUnnorm, rodriguesPoly, rodriguesBase]
  have hnorm : gramInner n 1 1 = 1 := by
    rw [gramInner_eq_sum_range hn]
    simp only [eval_one, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  simp [gramPoly, h0, hnorm]

/-- Unique expansion of any polynomial of degree `< n` in the discrete Chebyshev basis
(Section 2.1). -/
theorem gramPoly_expansion {n k : ℕ} (hk : k < n) (p : ℝ[X]) (hp : p.natDegree ≤ k) :
    p = ∑ d ∈ Finset.range (k + 1), C (gramInner n p (gramPoly n d)) * gramPoly n d := by
  induction k generalizing p with
  | zero =>
    have hn : 0 < n := by omega
    have hdeg0 : p.natDegree = 0 := Nat.le_zero.mp hp
    rw [Finset.range_one, Finset.sum_singleton, gramPoly_zero hn, mul_one]
    have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    have hinner : gramInner n p 1 = p.coeff 0 := by
      conv_lhs => rw [hpC]
      rw [gramInner_eq_sum_range hn]
      simp only [eval_C, eval_one, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp
    rw [hinner, ← hpC]
  | succ k ih =>
    let c : ℝ := p.coeff (k + 1) / (gramPoly n (k + 1)).leadingCoeff
    let r : ℝ[X] := p - C c * gramPoly n (k + 1)
    have hlc_ne : (gramPoly n (k + 1)).leadingCoeff ≠ 0 := (gramPoly_leadingCoeff_pos hk).ne'
    have hr_deg : r.natDegree ≤ k := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      simp only [r, coeff_sub, coeff_C_mul]
      by_cases hmk : m = k + 1
      · subst hmk
        have hlc : (gramPoly n (k + 1)).coeff (k + 1) = (gramPoly n (k + 1)).leadingCoeff := by
          rw [leadingCoeff, gramPoly_natDegree hk]
        rw [hlc]
        simp only [c]
        field_simp
        ring
      · have hgt : k + 1 < m := by omega
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt),
          coeff_eq_zero_of_natDegree_lt (by rw [gramPoly_natDegree hk]; exact hgt)]
        ring
    have hr_exp := ih (by omega) r hr_deg
    have hp_eq : p = r + C c * gramPoly n (k + 1) := by simp [r]
    have hinner_top : gramInner n p (gramPoly n (k + 1)) = c := by
      rw [hp_eq, gramInner_add_left, gramInner_C_mul_left, gramPoly_orthonormal hk hk]
      simp only [↓reduceIte, mul_one]
      rw [gramInner_comm, gramInner_gramPoly_eq_zero_of_natDegree_lt hk r (by omega), zero_add]
    have hinner_low : ∀ d ∈ Finset.range (k + 1),
        gramInner n r (gramPoly n d) = gramInner n p (gramPoly n d) := by
      intro d hd
      have hdk : d < k + 1 := Finset.mem_range.mp hd
      simp only [r, gramInner_sub_left, gramInner_C_mul_left]
      have hne : k + 1 ≠ d := by omega
      rw [gramPoly_orthonormal hk (by omega : d < n)]
      simp only [hne, ↓reduceIte]
      ring
    rw [Finset.sum_range_succ, hinner_top]
    conv_lhs => rw [hp_eq, hr_exp]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hinner_low d hd]

/-- Uniqueness of the discrete Chebyshev coefficients for polynomials of degree `< n`. -/
theorem gramPoly_expansion_unique {n k : ℕ} (hk : k < n) (c : ℕ → ℝ) (d : ℕ) (hd : d ≤ k) :
    gramInner n (∑ i ∈ Finset.range (k + 1), C (c i) * gramPoly n i) (gramPoly n d) = c d := by
  rw [gramInner_sum_left]
  rw [Finset.sum_eq_single d]
  · rw [gramInner_C_mul_left, gramPoly_orthonormal (by omega) (by omega)]
    simp
  · intro i hi hid
    have hik : i < k + 1 := Finset.mem_range.mp hi
    rw [gramInner_C_mul_left, gramPoly_orthonormal (by omega) (by omega)]
    simp [hid]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).elim

/-- Leading-coefficient relation: for a polynomial `p` of degree `≤ d < n`, its `d`-th Gram
coefficient equals `p.coeff d / (gramPoly n d).leadingCoeff`. -/
theorem gramInner_eq_coeff_div_leadingCoeff {n d : ℕ} (hd : d < n) (p : ℝ[X])
    (hp : p.natDegree ≤ d) :
    gramInner n p (gramPoly n d) = p.coeff d / (gramPoly n d).leadingCoeff := by
  have hexp := gramPoly_expansion hd p hp
  have hcoeff := congrArg (fun q : ℝ[X] => q.coeff d) hexp
  rw [coeff_finset_sum, Finset.sum_range_succ] at hcoeff
  have hlow : ∑ i ∈ Finset.range d,
      (C (gramInner n p (gramPoly n i)) * gramPoly n i).coeff d = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hid : i < d := Finset.mem_range.mp hi
    have hdeg_lt : (gramPoly n i).natDegree < d := by
      rw [gramPoly_natDegree (by omega)]; exact hid
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
  have hlc_eq : (gramPoly n d).coeff d = (gramPoly n d).leadingCoeff := by
    rw [leadingCoeff, gramPoly_natDegree hd]
  rw [hlow, zero_add, coeff_C_mul, hlc_eq] at hcoeff
  have hlc : (gramPoly n d).leadingCoeff ≠ 0 := (gramPoly_leadingCoeff_pos hd).ne'
  rw [eq_div_iff hlc, hcoeff]

/-- Ratio of consecutive leading coefficients equals `2 * gramAlpha n (d - 1)`. -/
theorem gramPoly_leadingCoeff_ratio {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    (gramPoly n d).leadingCoeff / (gramPoly n (d - 1)).leadingCoeff =
      2 * gramAlpha n (d - 1) := by
  have hpos_lhs : 0 < (gramPoly n d).leadingCoeff / (gramPoly n (d - 1)).leadingCoeff :=
    div_pos (gramPoly_leadingCoeff_pos hdn) (gramPoly_leadingCoeff_pos (by omega))
  have hpos_rhs : 0 < 2 * gramAlpha n (d - 1) := by
    have h := gramAlpha_pos (n := n) (i := d - 1) (by omega)
    positivity
  have hsq : ((gramPoly n d).leadingCoeff / (gramPoly n (d - 1)).leadingCoeff) ^ 2 =
      (2 * gramAlpha n (d - 1)) ^ 2 := by
    rw [div_pow, gramPoly_leadingCoeff_sq hdn, gramPoly_leadingCoeff_sq (by omega), gramAlpha]
    have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd1
    rw [hd_eq, mul_pow, mul_pow]
    have hnum_nonneg : (0 : ℝ) ≤ ((d : ℝ) ^ 2 - 1 / 4) / ((n : ℝ) ^ 2 - (d : ℝ) ^ 2) := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have h2 : (d : ℝ) < (n : ℝ) := by exact_mod_cast hdn
      exact div_nonneg (by nlinarith) (by nlinarith)
    rw [Real.sq_sqrt hnum_nonneg]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    have hfac_m1 : ((m + 1)! : ℝ) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac_2m2 : ((2 * (m + 1))! : ℝ) =
        ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m)! : ℝ) := by
      have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      ring
    have hfac_add : ((n + (m + 1))! : ℝ) = ((n + m + 1 : ℕ) : ℝ) * ((n + m)! : ℝ) := by
      have : n + (m + 1) = (n + m) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.cast_mul]
    have hfac_sub : ((n - m - 1)! : ℝ) = ((n - m - 1 : ℕ) : ℝ) * ((n - (m + 1) - 1)! : ℝ) := by
      have h1 : n - m - 1 = (n - (m + 1) - 1) + 1 := by omega
      conv_lhs => rw [h1]
      rw [Nat.factorial_succ, Nat.cast_mul, ← h1]
    rw [hsub1, hfac_m1, hfac_2m2, hfac_add, hfac_sub]
    have hcast_sub : ((n - m - 1 : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 1 := by
      have h1 : m + 1 ≤ n := by omega
      have h2 : m ≤ n := by omega
      have h3 : 1 ≤ n - m := by omega
      rw [Nat.cast_sub h3, Nat.cast_sub h2, Nat.cast_one]
    rw [hcast_sub]
    have hpow4 : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by rw [pow_succ']
    have hpown : (n : ℝ) ^ (2 * (m + 1) + 1) = (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * m + 1) := by
      have : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [this, pow_add]; ring
    rw [hpow4, hpown]
    have hne_n : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hne_m1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne_2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hne_2m3 : (2 * ((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hne_f1 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_f2 : ((2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_f3 : ((n + m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_f4 : ((n - (m + 1) - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_sub : (n : ℝ) - (m : ℝ) - 1 ≠ 0 := by
      have : ((m + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hdn
      push_cast at this; linarith
    have hne_add : (n : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
    have hne_n2 : (n : ℝ) ^ 2 - ((m : ℝ) + 1) ^ 2 ≠ 0 := by
      have : (n : ℝ) ^ 2 - ((m : ℝ) + 1) ^ 2 = ((n : ℝ) - (m : ℝ) - 1) * ((n : ℝ) + (m : ℝ) + 1) :=
        by ring
      rw [this]
      exact mul_ne_zero hne_sub hne_add
    have hne_4m : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hne_np : (n : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne_n2, hne_sub, hne_add]
    ring
  nlinarith [sq_nonneg ((gramPoly n d).leadingCoeff / (gramPoly n (d - 1)).leadingCoeff -
    2 * gramAlpha n (d - 1))]

/-- Parity of discrete Chebyshev polynomials: $\phi_d(-x) = (-1)^d \phi_d(x)$. -/
theorem gramPoly_comp_neg {n d : ℕ} (hd : d < n) :
    (gramPoly n d).comp (-X) = C ((-1 : ℝ) ^ d) * gramPoly n d := by
  have hn : 0 < n := by omega
  let q : ℝ[X] := (gramPoly n d).comp (-X)
  have hq_deg : q.natDegree = d := by
    rw [natDegree_comp, gramPoly_natDegree hd, natDegree_neg, natDegree_X, mul_one]
  have hq_lc : q.leadingCoeff = (-1 : ℝ) ^ d * (gramPoly n d).leadingCoeff := by
    rw [leadingCoeff_comp (by simp : (-X : ℝ[X]).natDegree ≠ 0), gramPoly_natDegree hd]
    have hneg_lc : (-X : ℝ[X]).leadingCoeff = -1 := by simp
    rw [hneg_lc, mul_comm]
  have hq_exp := gramPoly_expansion hd q (by rw [hq_deg])
  have hsymm_inner : ∀ p₁ p₂ : ℝ[X],
      gramInner n (p₁.comp (-X)) p₂ = gramInner n p₁ (p₂.comp (-X)) := by
    intro p₁ p₂
    rw [gramInner_eq_sum_range hn, gramInner_eq_sum_range hn]
    congr 1
    refine Finset.sum_bij (fun j _ => n - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    · intro a ha b hb h
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      simp only [eval_comp, eval_neg, eval_X, gridInPt_symm hn hj', neg_neg]
  have hlow : ∀ i ∈ Finset.range d, gramInner n q (gramPoly n i) = 0 := by
    intro i hi
    have hid : i < d := Finset.mem_range.mp hi
    rw [hsymm_inner, gramInner_gramPoly_eq_zero_of_natDegree_lt hd]
    rw [natDegree_comp, gramPoly_natDegree (by omega), natDegree_neg, natDegree_X, mul_one]
    exact hid
  have htop : gramInner n q (gramPoly n d) = (-1 : ℝ) ^ d := by
    rw [gramInner_eq_coeff_div_leadingCoeff hd q (by rw [hq_deg])]
    have hcoeff : q.coeff d = q.leadingCoeff := by rw [leadingCoeff, hq_deg]
    rw [hcoeff, hq_lc]
    have hlc_ne : (gramPoly n d).leadingCoeff ≠ 0 := (gramPoly_leadingCoeff_pos hd).ne'
    field_simp
  rw [Finset.sum_range_succ] at hq_exp
  have hzero : ∑ i ∈ Finset.range d, C (gramInner n q (gramPoly n i)) * gramPoly n i = 0 := by
    refine Finset.sum_eq_zero fun i hi => by rw [hlow i hi, map_zero, zero_mul]
  rw [hzero, zero_add, htop] at hq_exp
  exact hq_exp

/-- Symmetry vanishing: $(X \phi_d, \phi_d) = 0$. -/
lemma gramInner_X_mul_self_eq_zero {n d : ℕ} (hd : d < n) :
    gramInner n (X * gramPoly n d) (gramPoly n d) = 0 := by
  have hn : 0 < n := by omega
  have hneg : gramInner n (X * gramPoly n d) (gramPoly n d) =
      -gramInner n (X * gramPoly n d) (gramPoly n d) := by
    rw [gramInner_eq_sum_range hn, ← mul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ => n - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    · intro a ha b hb h
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      have hparity : (gramPoly n d).eval (-gridInPt n j) =
          (-1 : ℝ) ^ d * (gramPoly n d).eval (gridInPt n j) := by
        have h := congrArg (fun p : ℝ[X] => p.eval (gridInPt n j)) (gramPoly_comp_neg hd)
        simpa [eval_comp] using h
      simp only [eval_mul, eval_X, gridInPt_symm hn hj', hparity]
      have hsq : ((-1 : ℝ) ^ d) * ((-1 : ℝ) ^ d) = 1 := by
        rw [← mul_pow]; norm_num
      calc
        gridInPt n j * (gramPoly n d).eval (gridInPt n j) * (gramPoly n d).eval (gridInPt n j)
          = gridInPt n j * (gramPoly n d).eval (gridInPt n j) *
              (gramPoly n d).eval (gridInPt n j) * (((-1 : ℝ) ^ d) * ((-1 : ℝ) ^ d)) := by
            rw [hsq, mul_one]
        _ = -(-gridInPt n j * ((-1 : ℝ) ^ d * (gramPoly n d).eval (gridInPt n j)) *
              ((-1 : ℝ) ^ d * (gramPoly n d).eval (gridInPt n j))) := by ring
  linarith

/-- Three-term multiplication identity for $d = 1$: $X \phi_0 = \frac{1}{2\alpha_0} \phi_1$,
i.e., $\phi_1 = 2 \alpha_0 X \phi_0$. -/
theorem gramPoly_one {n : ℕ} (hn : 1 < n) :
    gramPoly n 1 = C (2 * gramAlpha n 0) * X := by
  have h1 : (X * gramPoly n 0).natDegree ≤ 1 := by
    rw [gramPoly_zero (by omega), mul_one, natDegree_X]
  have hexp := gramPoly_expansion hn (X * gramPoly n 0) h1
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at hexp
  rw [gramInner_X_mul_self_eq_zero (by omega), map_zero, zero_mul, zero_add] at hexp
  have hc1 : gramInner n (X * gramPoly n 0) (gramPoly n 1) = (2 * gramAlpha n 0)⁻¹ := by
    rw [gramInner_eq_coeff_div_leadingCoeff hn _ h1]
    have hcoeff : (X * gramPoly n 0).coeff 1 = (gramPoly n 0).leadingCoeff := by
      rw [gramPoly_zero (by omega), mul_one, leadingCoeff_one, coeff_X_one]
    rw [hcoeff, ← inv_div, gramPoly_leadingCoeff_ratio (d := 1) (le_refl 1) hn]
  rw [hc1, gramPoly_zero (by omega), mul_one] at hexp
  have hpos : 2 * gramAlpha n 0 ≠ 0 := (mul_pos two_pos (gramAlpha_pos hn)).ne'
  calc
    gramPoly n 1 = C (2 * gramAlpha n 0) * (C (2 * gramAlpha n 0)⁻¹ * gramPoly n 1) := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hpos, map_one, one_mul]
    _ = C (2 * gramAlpha n 0) * X := by rw [← hexp]

/-- Three-term recurrence (Equations (6) & (7)): for $2 \le d < n$,
$\phi_d(x) = 2 \alpha_{d-1} x \phi_{d-1}(x) - \frac{\alpha_{d-1}}{\alpha_{d-2}} \phi_{d-2}(x)$. -/
theorem gramPoly_recurrence {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d < n) :
    gramPoly n d =
      C (2 * gramAlpha n (d - 1)) * X * gramPoly n (d - 1) -
        C (gramAlpha n (d - 1) / gramAlpha n (d - 2)) * gramPoly n (d - 2) := by
  have hdeg : (X * gramPoly n (d - 1)).natDegree ≤ d := by
    have hne : gramPoly n (d - 1) ≠ 0 :=
      leadingCoeff_ne_zero.mp (gramPoly_leadingCoeff_pos (by omega)).ne'
    rw [natDegree_X_mul hne, gramPoly_natDegree (by omega)]
    omega
  have hexp := gramPoly_expansion hdn (X * gramPoly n (d - 1)) hdeg
  have hc_top : gramInner n (X * gramPoly n (d - 1)) (gramPoly n d) =
      (2 * gramAlpha n (d - 1))⁻¹ := by
    rw [gramInner_eq_coeff_div_leadingCoeff hdn _ hdeg]
    have hcoeff : (X * gramPoly n (d - 1)).coeff d = (gramPoly n (d - 1)).leadingCoeff := by
      have hrew : (X * gramPoly n (d - 1)).coeff d = (X * gramPoly n (d - 1)).coeff ((d - 1) + 1) :=
        congrArg _ (by omega)
      rw [hrew, coeff_X_mul, leadingCoeff, gramPoly_natDegree (by omega)]
    rw [hcoeff, ← inv_div, gramPoly_leadingCoeff_ratio (by omega) hdn]
  have hc_mid : gramInner n (X * gramPoly n (d - 1)) (gramPoly n (d - 1)) = 0 :=
    gramInner_X_mul_self_eq_zero (by omega)
  have hc_prev : gramInner n (X * gramPoly n (d - 1)) (gramPoly n (d - 2)) =
      (2 * gramAlpha n (d - 2))⁻¹ := by
    rw [gramInner_X_mul_left, gramInner_comm]
    have hdeg' : (X * gramPoly n (d - 2)).natDegree ≤ d - 1 := by
      have hne : gramPoly n (d - 2) ≠ 0 :=
        leadingCoeff_ne_zero.mp (gramPoly_leadingCoeff_pos (by omega)).ne'
      rw [natDegree_X_mul hne, gramPoly_natDegree (by omega)]
      omega
    rw [gramInner_eq_coeff_div_leadingCoeff (by omega) _ hdeg']
    have hcoeff : (X * gramPoly n (d - 2)).coeff (d - 1) = (gramPoly n (d - 2)).leadingCoeff := by
      have hrew : (X * gramPoly n (d - 2)).coeff (d - 1) =
          (X * gramPoly n (d - 2)).coeff ((d - 2) + 1) := congrArg _ (by omega)
      rw [hrew, coeff_X_mul, leadingCoeff, gramPoly_natDegree (by omega)]
    rw [hcoeff, ← inv_div]
    have hsub : d - 1 - 1 = d - 2 := by omega
    rw [← hsub, gramPoly_leadingCoeff_ratio (by omega) (by omega), hsub]
  have hc_low : ∀ i ∈ Finset.range (d - 2),
      gramInner n (X * gramPoly n (d - 1)) (gramPoly n i) = 0 := by
    intro i hi
    have hi' : i < d - 2 := Finset.mem_range.mp hi
    rw [gramInner_X_mul_left, gramInner_gramPoly_eq_zero_of_natDegree_lt (by omega)]
    have hne : gramPoly n i ≠ 0 :=
      leadingCoeff_ne_zero.mp (gramPoly_leadingCoeff_pos (by omega)).ne'
    rw [natDegree_X_mul hne, gramPoly_natDegree (by omega)]
    omega
  have hsplit : d + 1 = (d - 2) + 3 := by omega
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at hexp
  have hsum0 : ∑ i ∈ Finset.range (d - 2),
      C (gramInner n (X * gramPoly n (d - 1)) (gramPoly n i)) * gramPoly n i = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hc_low i hi, map_zero, zero_mul]
  have hidx1 : d - 2 + 1 = d - 1 := by omega
  have hidx2 : d - 2 + 2 = d := by omega
  rw [hsum0, zero_add, hidx1, hidx2, hc_prev, hc_mid, hc_top, map_zero, zero_mul, add_zero] at hexp
  have hα1 : gramAlpha n (d - 1) ≠ 0 := (gramAlpha_pos (by omega)).ne'
  have hα2 : gramAlpha n (d - 2) ≠ 0 := (gramAlpha_pos (by omega)).ne'
  have hmul := congrArg (fun p : ℝ[X] => C (2 * gramAlpha n (d - 1)) * p) hexp
  simp only [mul_add, ← mul_assoc, ← map_mul] at hmul
  have hc1 : 2 * gramAlpha n (d - 1) * (2 * gramAlpha n (d - 1))⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero hα1)
  have hc2 : 2 * gramAlpha n (d - 1) * (2 * gramAlpha n (d - 2))⁻¹ =
      gramAlpha n (d - 1) / gramAlpha n (d - 2) := by
    field_simp
  rw [hc1, hc2, map_one, one_mul] at hmul
  linear_combination -hmul

/-! ### Pointwise bound and exact second moment of $\phi_d$ on $D_n^{\text{in}}$ -/

/-- Pointwise upper bound on $D_n^{\text{in}}$: $|\phi_d(x)| \le \sqrt{n}$ for all
$x \in D_n^{\text{in}}$. -/
theorem abs_eval_gramPoly_le_sqrt {n d : ℕ} (hd : d < n) {x : ℝ} (hx : x ∈ gridIn n) :
    |(gramPoly n d).eval x| ≤ Real.sqrt (n : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnorm : gramInner n (gramPoly n d) (gramPoly n d) = 1 := by
    rw [gramPoly_orthonormal hd hd]
    simp
  rw [gramInner, one_div, inv_mul_eq_one₀ hn.ne'] at hnorm
  have hsingle : (gramPoly n d).eval x * (gramPoly n d).eval x ≤ (n : ℝ) := by
    rw [hnorm]
    exact Finset.single_le_sum
      (f := fun y => (gramPoly n d).eval y * (gramPoly n d).eval y)
      (fun y _ => mul_self_nonneg _) hx
  rw [← sq] at hsingle
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsingle

/-- Exact second moment of $\phi_d$ on $D_n^{\text{in}}$ for $1 \le d \le n - 2$:
$\frac{1}{n} \sum_{x \in D_n^{\text{in}}} x^2 \phi_d(x)^2 =
(2\alpha_d)^{-2} + (2\alpha_{d-1})^{-2}$. -/
theorem gramInner_X_mul_gramPoly_sq {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d + 1 < n) :
    gramInner n (X * gramPoly n d) (X * gramPoly n d) =
      (2 * gramAlpha n d)⁻¹ ^ 2 + (2 * gramAlpha n (d - 1))⁻¹ ^ 2 := by
  have hrec := gramPoly_recurrence (n := n) (d := d + 1) (by omega) hd2
  have hsub1 : d + 1 - 1 = d := Nat.add_sub_cancel d 1
  have hsub2 : d + 1 - 2 = d - 1 := by omega
  rw [hsub1, hsub2] at hrec
  have hα0 : gramAlpha n d ≠ 0 := (gramAlpha_pos hd2).ne'
  have hαprev : gramAlpha n (d - 1) ≠ 0 := (gramAlpha_pos (by omega)).ne'
  have hX : X * gramPoly n d =
      C (2 * gramAlpha n d)⁻¹ * gramPoly n (d + 1) +
        C (2 * gramAlpha n (d - 1))⁻¹ * gramPoly n (d - 1) := by
    have hmul := congrArg (fun p : ℝ[X] => C (2 * gramAlpha n d)⁻¹ * p) hrec
    simp only [mul_sub, ← mul_assoc, ← map_mul] at hmul
    have h1 : (2 * gramAlpha n d)⁻¹ * 2 * gramAlpha n d = 1 := by
      field_simp [hα0]
    have h2 : (2 * gramAlpha n d)⁻¹ * (gramAlpha n d / gramAlpha n (d - 1)) =
        (2 * gramAlpha n (d - 1))⁻¹ := by
      field_simp [hα0, hαprev]
    rw [h1, h2, map_one, one_mul] at hmul
    linear_combination -hmul
  rw [hX, gramInner_add_left, gramInner_add_right, gramInner_add_right]
  simp only [gramInner_C_mul_left, gramInner_C_mul_right]
  rw [gramPoly_orthonormal hd2 hd2, gramPoly_orthonormal hd2 (by omega),
    gramPoly_orthonormal (by omega) hd2, gramPoly_orthonormal (by omega) (by omega)]
  have hne1 : d + 1 ≠ d - 1 := by omega
  have hne2 : d - 1 ≠ d + 1 := by omega
  simp only [↓reduceIte, hne1, hne2]
  ring

end Papers.lipics_stacs_2022_59
