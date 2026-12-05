module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate hyperharmonic numbers", arXiv:2205.10010, https://arxiv.org/abs/2205.10010.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10010.AnalyticSeries
public import Papers.arxiv_2205_10010.Derivative

import Mathlib.RingTheory.Binomial

/-!
# Explicit Expressions for Degenerate Hyperharmonic Numbers (Equations `(30)`--`(31)`, Theorem 3)

Formalization of Equations `(30)`--`(31)`, **Theorem 3**, and the classical limit $\lambda \to 0$
back to Conway--Guy's formula `(10)` from Section 2 of Taekyun Kim and Dae San Kim,
*Some identities on degenerate hyperharmonic numbers* (`arXiv:2205.10010`).

## Main declarations

- `Papers.arxiv_2205_10010.choose_mul_degHyperHarmonic_add_eq_descPochhammer`: Equation `(30)`
  over any commutative $\mathbb{Q}$-algebra $A$ using descending Pochhammer polynomials.
- `Papers.arxiv_2205_10010.choose_mul_degHyperHarmonic_add_eq_choose`: Equation `(30)` over any
  binomial ring $A$ with an `Algebra ℚ A` structure.
- `Papers.arxiv_2205_10010.choose_mul_degHarmonic_add_eq_add_choose_mul_degHyperHarmonic`:
  Equation `(31)` at $r = 1$, giving
  $\binom{n+k}{k} H_{n+k,\lambda} = \binom{n+k}{n} H_{k,\lambda} +
  (-1)^k \binom{\lambda - 1}{k} H_{n,\lambda}^{(k+1)}$.
- `Papers.arxiv_2205_10010.choose_mul_degHyperHarmonic_eq_choose_mul_sub`: **Theorem 3** in
  cleared polynomial form (valid unconditionally for all $\lambda \in A$, including
  $\binom{\lambda - 1}{k} = 0$).
- `Papers.arxiv_2205_10010.degHyperHarmonic_eq_inv_choose_mul_choose_mul_sub`: **Theorem 3** in
  divided form over a characteristic-$0$ field $F$, guarded by `Ring.choose (lam - 1) k ≠ 0`.
- `Papers.arxiv_2205_10010.tendsto_degHyperHarmonic_zero_eq_hyperHarmonic`: $\lambda \to 0$
  limit of Theorem 3 recovering Conway--Guy's identity `(10)` in $\mathbb{R}$.

## Source correspondence

- `main.tex`, Section 2 (Equations `(30)`--`(31)`, Theorem 3, and
  the concluding $\lambda \to 0$ limit to Equation `(10)`).

## Formalization Notes

- Theorem 3 in `main.tex` (lines 290--295) writes
  $H_{n,\lambda}^{(k+1)} = \frac{(-1)^k}{\binom{\lambda - 1}{k}} \binom{n+k}{n}
  (H_{n+k,\lambda} - H_{k,\lambda})$ without excluding the zeros $\lambda \in \{1, \dots, k\}$ of
  $\binom{\lambda - 1}{k}$ (see `Papers/arxiv_2205_10010/Errata.lean` and
  `README.md#formalization-notes`). Here we prove both the cleared identity valid for all
  $\lambda$ and the divided formula under $\binom{\lambda - 1}{k} \ne 0$.
-/

@[expose] public section

namespace Papers.arxiv_2205_10010

open Finset
open scoped Topology
open PaperLib

section EquationsThirtyAndThirtyOne

variable {A : Type*} [CommRing A] [Algebra ℚ A]

private lemma inv_natCast_mul_descPochhammer_eval_eq_choose [BinomialRing A] (m : ℕ) (x : A) :
    algebraMap ℚ A (1 / (m.factorial : ℚ)) * (descPochhammer A m).eval x =
      Ring.choose x m := by
  have hdesc : (descPochhammer A m).eval x = (m.factorial : A) * Ring.choose x m := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
    induction m with
    | zero => simp
    | succ s ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
      simp
  have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [hdesc, ← mul_assoc, ← map_natCast (algebraMap ℚ A) m.factorial, ← map_mul,
    one_div_mul_cancel hmf, map_one, one_mul]

/-- Equation `(30)` of `arXiv:2205.10010` over any commutative $\mathbb{Q}$-algebra $A$:
$$\binom{n + k}{k} H_{n + k, \lambda}^{(r)} = \binom{n + r + k - 1}{n} H_k^{(r)}
+ \binom{n + r + k - 1}{n}\binom{r + k - 1}{k} \sum_{l = 2}^k \frac{1}{r + l - 1}
\left(\frac{(-1)^{l-1}}{\binom{r + l - 2}{l - 1} (l - 1)!} (\lambda - r)^{\underline{l - 1}} - 1
\right) + \frac{(-1)^k}{k!} (\lambda - r)^{\underline{k}} H_{n, \lambda}^{(k + r)}.$$ -/
theorem choose_mul_degHyperHarmonic_add_eq_descPochhammer (lam : A) {r : ℕ} (hr : 1 ≤ r)
    (k n : ℕ) :
    ((n + k).choose k : A) * degHyperHarmonic lam (n + k) r =
      ((n + r + k - 1).choose n : A) * algebraMap ℚ A (Harmonic.hyperharmonic r k) +
        ((n + r + k - 1).choose n : A) * ((r + k - 1).choose k : A) *
          ∑ l ∈ Finset.Icc 2 k,
            algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
              (algebraMap ℚ A
                  ((-1 : ℚ) ^ (l - 1) / (((r + (l - 1) - 1).choose (l - 1) *
                    (l - 1).factorial : ℕ) : ℚ)) *
                  (descPochhammer A (l - 1)).eval (lam - (r : A)) - 1) +
        algebraMap ℚ A ((-1 : ℚ) ^ k / (k.factorial : ℚ)) *
          (descPochhammer A k).eval (lam - (r : A)) * degHyperHarmonic lam n (k + r) := by
  have hthm2 := choose_mul_degHyperHarmonic_add lam hr k n
  have hsum :
      lam * ∑ l ∈ Finset.Icc 2 k,
          algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
            Polynomial.aeval lam (degPolyQ r (l - 1)) =
        ∑ l ∈ Finset.Icc 2 k,
          algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
            (algebraMap ℚ A
                ((-1 : ℚ) ^ (l - 1) / (((r + (l - 1) - 1).choose (l - 1) *
                  (l - 1).factorial : ℕ) : ℚ)) *
                (descPochhammer A (l - 1)).eval (lam - (r : A)) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hq := one_add_mul_aeval_degPolyQ hr (l - 1) lam
    have hql : lam * Polynomial.aeval lam (degPolyQ r (l - 1)) =
        algebraMap ℚ A
            ((-1 : ℚ) ^ (l - 1) / (((r + (l - 1) - 1).choose (l - 1) *
              (l - 1).factorial : ℕ) : ℚ)) *
            (descPochhammer A (l - 1)).eval (lam - (r : A)) - 1 := by
      linear_combination hq
    calc
      lam * (algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
          Polynomial.aeval lam (degPolyQ r (l - 1)))
          = algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
              (lam * Polynomial.aeval lam (degPolyQ r (l - 1))) := by ring
      _ = _ := by rw [hql]
  have hlast :
      ((r + k - 1).choose k : A) * degHyperHarmonic lam n (k + r) +
          lam * (((r + k - 1).choose k : A) * Polynomial.aeval lam (degPolyQ r k) *
            degHyperHarmonic lam n (k + r)) =
        algebraMap ℚ A ((-1 : ℚ) ^ k / (k.factorial : ℚ)) *
          (descPochhammer A k).eval (lam - (r : A)) * degHyperHarmonic lam n (k + r) := by
    have hqk := one_add_mul_aeval_degPolyQ hr k lam
    have hcoeff : ((r + k - 1).choose k : A) * (1 + lam * Polynomial.aeval lam (degPolyQ r k)) =
        algebraMap ℚ A ((-1 : ℚ) ^ k / (k.factorial : ℚ)) *
          (descPochhammer A k).eval (lam - (r : A)) := by
      rw [hqk, ← mul_assoc, ← map_natCast (algebraMap ℚ A) ((r + k - 1).choose k), ← map_mul]
      congr 1
      congr 1
      have hch : ((r + k - 1).choose k : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : k ≤ r + k - 1)).ne'
      have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      push_cast; field_simp
    calc
      ((r + k - 1).choose k : A) * degHyperHarmonic lam n (k + r) +
          lam * (((r + k - 1).choose k : A) * Polynomial.aeval lam (degPolyQ r k) *
            degHyperHarmonic lam n (k + r))
          = ((r + k - 1).choose k : A) * (1 + lam * Polynomial.aeval lam (degPolyQ r k)) *
              degHyperHarmonic lam n (k + r) := by ring
      _ = _ := by rw [hcoeff]
  calc
    ((n + k).choose k : A) * degHyperHarmonic lam (n + k) r
        = ((n + r + k - 1).choose n : A) * algebraMap ℚ A (Harmonic.hyperharmonic r k) +
            ((n + r + k - 1).choose n : A) * ((r + k - 1).choose k : A) *
              (lam * ∑ l ∈ Finset.Icc 2 k,
                algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
                  Polynomial.aeval lam (degPolyQ r (l - 1))) +
            (((r + k - 1).choose k : A) * degHyperHarmonic lam n (k + r) +
              lam * (((r + k - 1).choose k : A) * Polynomial.aeval lam (degPolyQ r k) *
                degHyperHarmonic lam n (k + r))) := by
          rw [hthm2]; ring
    _ = _ := by rw [hsum, hlast]

/-- Equation `(30)` of `arXiv:2205.10010` in binomial form over any binomial ring $A$ with
`Algebra ℚ A`:
$$\binom{n + k}{k} H_{n + k, \lambda}^{(r)} = \binom{n + r + k - 1}{n} H_k^{(r)}
+ \binom{n + r + k - 1}{n}\binom{r + k - 1}{k} \sum_{l = 2}^k \frac{1}{r + l - 1}
\left(\frac{(-1)^{l-1}}{\binom{r + l - 2}{l - 1}} \binom{\lambda - r}{l - 1} - 1\right)
+ (-1)^k \binom{\lambda - r}{k} H_{n, \lambda}^{(k + r)}.$$ -/
theorem choose_mul_degHyperHarmonic_add_eq_choose [BinomialRing A] (lam : A) {r : ℕ}
    (hr : 1 ≤ r) (k n : ℕ) :
    ((n + k).choose k : A) * degHyperHarmonic lam (n + k) r =
      ((n + r + k - 1).choose n : A) * algebraMap ℚ A (Harmonic.hyperharmonic r k) +
        ((n + r + k - 1).choose n : A) * ((r + k - 1).choose k : A) *
          ∑ l ∈ Finset.Icc 2 k,
            algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
              (algebraMap ℚ A ((-1 : ℚ) ^ (l - 1) / ((r + l - 2).choose (l - 1) : ℚ)) *
                  Ring.choose (lam - (r : A)) (l - 1) - 1) +
        (-1 : A) ^ k * Ring.choose (lam - (r : A)) k * degHyperHarmonic lam n (k + r) := by
  rw [choose_mul_degHyperHarmonic_add_eq_descPochhammer lam hr k n]
  have hsum :
      (∑ l ∈ Finset.Icc 2 k,
          algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
            (algebraMap ℚ A
                ((-1 : ℚ) ^ (l - 1) / (((r + (l - 1) - 1).choose (l - 1) *
                  (l - 1).factorial : ℕ) : ℚ)) *
                (descPochhammer A (l - 1)).eval (lam - (r : A)) - 1)) =
        ∑ l ∈ Finset.Icc 2 k,
          algebraMap ℚ A (1 / ((r + l - 1 : ℕ) : ℚ)) *
            (algebraMap ℚ A ((-1 : ℚ) ^ (l - 1) / ((r + l - 2).choose (l - 1) : ℚ)) *
                Ring.choose (lam - (r : A)) (l - 1) - 1) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
    have hidx : r + (l - 1) - 1 = r + l - 2 := by omega
    rw [hidx]
    congr 2
    have hsplit :
        algebraMap ℚ A
            ((-1 : ℚ) ^ (l - 1) / (((r + l - 2).choose (l - 1) *
              (l - 1).factorial : ℕ) : ℚ)) =
          algebraMap ℚ A ((-1 : ℚ) ^ (l - 1) / ((r + l - 2).choose (l - 1) : ℚ)) *
            algebraMap ℚ A (1 / ((l - 1).factorial : ℚ)) := by
      rw [← map_mul]; congr 1; push_cast; ring
    rw [hsplit, mul_assoc, inv_natCast_mul_descPochhammer_eval_eq_choose]
  have hlast :
      algebraMap ℚ A ((-1 : ℚ) ^ k / (k.factorial : ℚ)) *
          (descPochhammer A k).eval (lam - (r : A)) =
        (-1 : A) ^ k * Ring.choose (lam - (r : A)) k := by
    have hsplit :
        algebraMap ℚ A ((-1 : ℚ) ^ k / (k.factorial : ℚ)) =
          algebraMap ℚ A ((-1 : ℚ) ^ k) * algebraMap ℚ A (1 / (k.factorial : ℚ)) := by
      rw [← map_mul]; congr 1; ring
    rw [hsplit, mul_assoc, inv_natCast_mul_descPochhammer_eval_eq_choose]
    simp
  rw [hsum, hlast]

/-- Equation `(31)` of `arXiv:2205.10010` ($r = 1$ specialization of Equation `(30)`) over any
binomial ring $A$ with `Algebra ℚ A`:
$$\binom{n + k}{k} H_{n + k, \lambda} = \binom{n + k}{n} H_{k, \lambda} +
(-1)^k \binom{\lambda - 1}{k} H_{n, \lambda}^{(k + 1)}.$$ -/
theorem choose_mul_degHarmonic_add_eq_add_choose_mul_degHyperHarmonic [BinomialRing A]
    (lam : A) (k n : ℕ) :
    ((n + k).choose k : A) * degHarmonic lam (n + k) =
      ((n + k).choose n : A) * degHarmonic lam k +
        (-1 : A) ^ k * Ring.choose (lam - 1) k * degHyperHarmonic lam n (k + 1) := by
  have h30 := choose_mul_degHyperHarmonic_add_eq_choose lam le_rfl k n
  rw [degHyperHarmonic_one_right, add_comm 1 k, Nat.cast_one] at h30
  have hnk1 : n + 1 + k - 1 = n + k := by omega
  have h1k : k + 1 - 1 = k := by omega
  have hsym : ((n + k).choose k : A) = ((n + k).choose n : A) := by
    rw [← Nat.choose_symm (by omega : n ≤ n + k), show n + k - n = k by omega]
  rw [hnk1, h1k, Harmonic.hyperharmonic_one_left, Nat.choose_self, Nat.cast_one, mul_one] at h30
  have hsum_deg :
      ((n + k).choose k : A) * (degHarmonic lam k - algebraMap ℚ A (harmonic k)) =
        ((n + k).choose n : A) *
          ∑ l ∈ Finset.Icc 2 k,
            algebraMap ℚ A (1 / ((1 + l - 1 : ℕ) : ℚ)) *
              (algebraMap ℚ A ((-1 : ℚ) ^ (l - 1) / ((1 + l - 2).choose (l - 1) : ℚ)) *
                  Ring.choose (lam - 1) (l - 1) - 1) := by
    rw [← hsym]
    congr 1
    have hhar_icc : ∀ t : ℕ, algebraMap ℚ A (harmonic t) =
        ∑ l ∈ Finset.Icc 1 t, algebraMap ℚ A (1 / (l : ℚ)) := fun t ↦ by
      induction t with
      | zero => simp
      | succ m ih =>
        rw [harmonic_succ, map_add, ih, Finset.sum_Icc_succ_top (Nat.succ_pos m)]
        simp [one_div]
    have hdeg_icc : ∀ t : ℕ, degHarmonic lam t =
        ∑ l ∈ Finset.Icc 1 t,
          algebraMap ℚ A (1 / (l : ℚ)) * ((-1 : A) ^ (l - 1) * Ring.choose (lam - 1) (l - 1)) :=
      fun t ↦ by
      induction t with
      | zero => simp
      | succ m ih =>
        rw [degHarmonic_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos m),
          coeff_compDegLog_succ_eq_choose, Nat.add_sub_cancel]
        push_cast; ring
    have hdiff1 :
        degHarmonic lam k - algebraMap ℚ A (harmonic k) =
          ∑ l ∈ Finset.Icc 1 k,
            algebraMap ℚ A (1 / (l : ℚ)) *
              ((-1 : A) ^ (l - 1) * Ring.choose (lam - 1) (l - 1) - 1) := by
      rw [hdeg_icc k, hhar_icc k, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hdiff1]
    clear h30 hnk1 h1k hsym hhar_icc hdeg_icc hdiff1
    rcases k with _ | m
    · simp
    · have h0 :
          (∑ l ∈ Finset.Icc 1 (m + 1),
              algebraMap ℚ A (1 / (l : ℚ)) *
                ((-1 : A) ^ (l - 1) * Ring.choose (lam - 1) (l - 1) - 1)) =
            algebraMap ℚ A (1 / (1 : ℚ)) *
                ((-1 : A) ^ (1 - 1) * Ring.choose (lam - 1) (1 - 1) - 1) +
              ∑ l ∈ Finset.Icc 2 (m + 1),
                algebraMap ℚ A (1 / (l : ℚ)) *
                  ((-1 : A) ^ (l - 1) * Ring.choose (lam - 1) (l - 1) - 1) := by
        induction m with
        | zero => simp
        | succ m' ihm' =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m' + 2), ihm',
            Finset.sum_Icc_succ_top (by omega : 2 ≤ m' + 2), add_assoc]
      have hterm1 : algebraMap ℚ A (1 / (1 : ℚ)) *
          ((-1 : A) ^ (1 - 1) * Ring.choose (lam - 1) (1 - 1) - 1) = 0 := by
        simp
      rw [h0, hterm1, zero_add]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
      have hidx1 : 1 + l - 1 = l := by omega
      have hidx2 : 1 + l - 2 = l - 1 := by omega
      rw [hidx1, hidx2, Nat.choose_self, Nat.cast_one, div_one]
      simp
  rw [h30, ← hsum_deg, hsym]
  ring

/-- **Theorem 3** (polynomial-cleared form, unconditional for all $\lambda \in A$):
over any binomial ring $A$ with `Algebra ℚ A` and all $n, k \in \mathbb{N}$,
$$(-1)^k \binom{\lambda - 1}{k} H_{n, \lambda}^{(k + 1)}
= \binom{n + k}{n} (H_{n + k, \lambda} - H_{k, \lambda}).$$ -/
theorem choose_mul_degHyperHarmonic_eq_choose_mul_sub [BinomialRing A]
    (lam : A) (k n : ℕ) :
    (-1 : A) ^ k * Ring.choose (lam - 1) k * degHyperHarmonic lam n (k + 1) =
      ((n + k).choose n : A) * (degHarmonic lam (n + k) - degHarmonic lam k) := by
  have h := choose_mul_degHarmonic_add_eq_add_choose_mul_degHyperHarmonic lam k n
  have hsym : ((n + k).choose k : A) = ((n + k).choose n : A) := by
    rw [← Nat.choose_symm (by omega : n ≤ n + k), show n + k - n = k by omega]
  rw [hsym] at h
  linear_combination -h

/-- **Theorem 3** of `arXiv:2205.10010` (divided form with zero-denominator guard):
over any characteristic-$0$ field $F$, whenever $\binom{\lambda - 1}{k} \ne 0$,
$$H_{n, \lambda}^{(k + 1)} = \frac{(-1)^k}{\binom{\lambda - 1}{k}} \binom{n + k}{n}
\big(H_{n + k, \lambda} - H_{k, \lambda}\big).$$ -/
theorem degHyperHarmonic_eq_inv_choose_mul_choose_mul_sub {F : Type*} [Field F] [CharZero F]
    {lam : F} {k : ℕ} (hk : Ring.choose (lam - 1) k ≠ 0) (n : ℕ) :
    degHyperHarmonic lam n (k + 1) =
      ((-1 : F) ^ k / Ring.choose (lam - 1) k) *
        ((n + k).choose n : F) * (degHarmonic lam (n + k) - degHarmonic lam k) := by
  have h := choose_mul_degHyperHarmonic_eq_choose_mul_sub lam k n
  have hpow : ((-1 : F) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have h' := congrArg (((-1 : F) ^ k / Ring.choose (lam - 1) k) * ·) h
  have hleft :
      ((-1 : F) ^ k / Ring.choose (lam - 1) k) *
          ((-1 : F) ^ k * Ring.choose (lam - 1) k * degHyperHarmonic lam n (k + 1)) =
        degHyperHarmonic lam n (k + 1) := by
    have heq : ((-1 : F) ^ k / Ring.choose (lam - 1) k) *
          ((-1 : F) ^ k * Ring.choose (lam - 1) k) = 1 := by
      field_simp [hk]
      exact hpow
    rw [← mul_assoc, heq, one_mul]
  rw [← hleft, h']
  ring

end EquationsThirtyAndThirtyOne

section ClassicalLimit

private lemma ring_choose_sub_one_eq (lam : ℝ) (k : ℕ) :
    Ring.choose (lam - 1) k = (1 / (k.factorial : ℝ)) * (descPochhammer ℝ k).eval (lam - 1) := by
  have h := (inv_natCast_mul_descPochhammer_eval_eq_choose k (lam - 1)).symm
  rw [eq_ratCast] at h
  push_cast at h
  exact h

private lemma ring_choose_zero_sub_one (k : ℕ) :
    Ring.choose ((0 : ℝ) - 1) k = (-1 : ℝ) ^ k := by
  rw [ring_choose_sub_one_eq]
  have hdesc : (descPochhammer ℝ k).eval ((0 : ℝ) - 1) = (-1 : ℝ) ^ k * (k.factorial : ℝ) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ, pow_succ]
      push_cast; ring
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hdesc]
  field_simp

private lemma continuous_eval_descPochhammer_sub_one (m : ℕ) :
    Continuous (fun lam : ℝ ↦ (descPochhammer ℝ m).eval (lam - 1)) := by
  induction m with
  | zero =>
    simp only [descPochhammer_zero, Polynomial.eval_one]
    exact continuous_const
  | succ m ih =>
    have hev : (fun lam : ℝ ↦ (descPochhammer ℝ (m + 1)).eval (lam - 1)) =
        fun lam : ℝ ↦ (descPochhammer ℝ m).eval (lam - 1) * (lam - 1 - (m : ℝ)) := by
      ext lam
      simp only [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast]
    rw [hev]
    exact ih.mul ((continuous_id.sub continuous_const).sub continuous_const)

private lemma continuous_ring_choose_sub_one (k : ℕ) :
    Continuous (fun lam : ℝ ↦ Ring.choose (lam - 1) k) := by
  have heq : (fun lam : ℝ ↦ Ring.choose (lam - 1) k) =
      fun lam : ℝ ↦ (1 / (k.factorial : ℝ)) * (descPochhammer ℝ k).eval (lam - 1) := by
    ext lam; exact ring_choose_sub_one_eq lam k
  rw [heq]
  exact continuous_const.mul (continuous_eval_descPochhammer_sub_one k)

/-- Classical limit $\lambda \to 0$ of **Theorem 3** (recovering Conway--Guy's formula `(10)` of
`arXiv:2205.10010`): in $\mathbb{R}$,
$$\lim_{\lambda \to 0} \frac{(-1)^k}{\binom{\lambda - 1}{k}} \binom{n + k}{n}
\big(H_{n + k, \lambda} - H_{k, \lambda}\big)
= \binom{n + k}{n} (H_{n + k} - H_k) = H_n^{(k + 1)}.$$ -/
theorem tendsto_degHyperHarmonic_zero_eq_hyperHarmonic (k n : ℕ) :
    Filter.Tendsto
        (fun lam : ℝ ↦ ((-1 : ℝ) ^ k / Ring.choose (lam - 1) k) *
          ((n + k).choose n : ℝ) * (degHarmonic lam (n + k) - degHarmonic lam k))
        (𝓝 0) (𝓝 (Harmonic.hyperharmonic (k + 1) n : ℝ)) := by
  have hch0 : Ring.choose ((0 : ℝ) - 1) k = (-1 : ℝ) ^ k := ring_choose_zero_sub_one k
  have hch_ne : Ring.choose ((0 : ℝ) - 1) k ≠ 0 := by
    rw [hch0]; exact pow_ne_zero _ (by norm_num)
  have h1 : Filter.Tendsto (fun lam : ℝ ↦ (-1 : ℝ) ^ k / Ring.choose (lam - 1) k) (𝓝 0)
      (𝓝 1) := by
    have ht : Filter.Tendsto (fun lam : ℝ ↦ (-1 : ℝ) ^ k / Ring.choose (lam - 1) k) (𝓝 0)
        (𝓝 ((-1 : ℝ) ^ k / Ring.choose ((0 : ℝ) - 1) k)) :=
      (continuousAt_const.div (continuous_ring_choose_sub_one k).continuousAt hch_ne).tendsto
    have hval : (-1 : ℝ) ^ k / Ring.choose ((0 : ℝ) - 1) k = 1 := by
      rw [hch0, div_self (pow_ne_zero _ (by norm_num))]
    rwa [hval] at ht
  have h2 : Filter.Tendsto
      (fun lam : ℝ ↦ ((n + k).choose n : ℝ) * (degHarmonic lam (n + k) - degHarmonic lam k))
      (𝓝 0) (𝓝 (((n + k).choose n : ℝ) * ((harmonic (n + k) : ℝ) - (harmonic k : ℝ)))) :=
    tendsto_const_nhds.mul ((tendsto_degHarmonic_zero (n + k)).sub (tendsto_degHarmonic_zero k))
  have hlim : (((n + k).choose n : ℝ) * ((harmonic (n + k) : ℝ) - (harmonic k : ℝ))) =
      (Harmonic.hyperharmonic (k + 1) n : ℝ) := by
    have hcg := hyperHarmonic_eq_choose_mul_sub n (Nat.succ_pos k)
    change Harmonic.hyperharmonic (k + 1) n =
        (((n + (k + 1) - 1).choose (k + 1 - 1) : ℚ) *
          (harmonic (n + (k + 1) - 1) - harmonic (k + 1 - 1))) at hcg
    rw [Nat.add_sub_cancel] at hcg
    have hidx : n + (k + 1) - 1 = n + k := by omega
    rw [hidx, ← Nat.choose_symm (by omega : k ≤ n + k), show n + k - k = n by omega] at hcg
    exact_mod_cast hcg.symm
  have hmul : Filter.Tendsto
      (fun lam : ℝ ↦ ((-1 : ℝ) ^ k / Ring.choose (lam - 1) k) *
        ((n + k).choose n : ℝ) * (degHarmonic lam (n + k) - degHarmonic lam k))
      (𝓝 0) (𝓝 (1 * (((n + k).choose n : ℝ) * ((harmonic (n + k) : ℝ) - (harmonic k : ℝ))))) := by
    have ht := h1.mul h2
    refine ht.congr (fun lam ↦ ?_)
    ring
  rwa [one_mul, hlim] at hmul

/-- Pointwise limit $\lim_{\lambda \to 0} H_{n,\lambda}^{(k+1)} = H_n^{(k+1)}$ in $\mathbb{R}$. -/
theorem tendsto_degHyperHarmonic_zero (k n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degHyperHarmonic lam n (k + 1))
      (𝓝 0) (𝓝 (Harmonic.hyperharmonic (k + 1) n : ℝ)) := by
  have hne : Ring.choose ((0 : ℝ) - 1) k ≠ 0 := by
    rw [ring_choose_zero_sub_one]; exact pow_ne_zero _ (by norm_num)
  have hev : (fun lam : ℝ ↦ ((-1 : ℝ) ^ k / Ring.choose (lam - 1) k) *
        ((n + k).choose n : ℝ) * (degHarmonic lam (n + k) - degHarmonic lam k)) =ᶠ[𝓝 0]
      fun lam : ℝ ↦ degHyperHarmonic lam n (k + 1) := by
    have hopen : IsOpen {lam : ℝ | Ring.choose (lam - 1) k ≠ 0} :=
      isOpen_ne_fun (continuous_ring_choose_sub_one k) continuous_const
    filter_upwards [hopen.mem_nhds hne] with lam hlam
    exact (degHyperHarmonic_eq_inv_choose_mul_choose_mul_sub hlam n).symm
  exact (tendsto_degHyperHarmonic_zero_eq_hyperHarmonic k n).congr' hev

end ClassicalLimit

end Papers.arxiv_2205_10010
