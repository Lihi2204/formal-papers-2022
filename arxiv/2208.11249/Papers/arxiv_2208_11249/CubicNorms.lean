module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robson da Silva, James A. Sellers,
   "Elementary Proofs of Infinite Families of Congruences for Merca's Cubic Partitions",
   arXiv:2208.11249, https://arxiv.org/abs/2208.11249, DOI:
   https://doi.org/10.1007/s11139-022-00660-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11249.PsiDissection
public import Papers.arxiv_2208_11249.ThetaDissections

import Mathlib.Algebra.QuadraticAlgebra.Basic
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Cubic Norms and Denominator-Free Reciprocal Dissections

Cubic norm identities for Euler's pentagonal series and Ramanujan's theta functions over any
commutative ring equipped with a primitive cube root of unity $\omega$ satisfying
$\omega^2 + \omega + 1 = 0$, together with their specialization via `QuadraticAlgebra R (-1) (-1)`
to prove the denominator-free forms of the reciprocal $3$-dissections for $\varphi(-q)$ and
$\psi(q)$.

## Main declarations

* `pentagonalSeries_cubic_norm`: $f_1(q) f_1(\omega q) f_1(\omega^2 q) f_9(q) = f_3(q)^4$.
* `expand_two_pentagonalSeries_cubic_norm`:
  $f_2(q) f_2(\omega q) f_2(\omega^2 q) f_{18}(q) = f_6(q)^4$.
* `ramanujanPhi_neg_cubic_norm`:
  $\varphi(-q) \varphi(-\omega q) \varphi(-\omega^2 q) f_6^4 f_9^2 = f_3^8 f_{18}$.
* `ramanujanPsi_cubic_norm`:
  $\psi(q) \psi(\omega q) \psi(\omega^2 q) f_3^4 f_{18}^2 = f_6^8 f_9$.
* `rescale_neg_one_ramanujanPhi_mul_inv_dissect_three`: denominator-free Lemma 1.4 identity over any
  commutative ring `R`.
* `ramanujanPsi_mul_inv_dissect_three`: denominator-free Lemma 1.5 identity over any commutative
  ring `R`.

## Source correspondence

Supports the proofs of Lemmas 1.3, 1.4, and 1.5 in `main.tex` (`arXiv:2208.11249v1`),
lines 164--201.
-/

public section

namespace Papers.arxiv_2208_11249

open PowerSeries
open scoped PowerSeries.WithPiTopology

section CubeRootAlgebra

private lemma cube_eq_one_of_sq_add_add_one {E : Type*} [CommRing E] {w : E}
    (hw : w ^ 2 + w + 1 = 0) : w ^ 3 = 1 := by
  calc w ^ 3 = (w - 1) * (w ^ 2 + w + 1) + 1 := by ring
    _ = 1 := by rw [hw]; ring

private lemma add_sq_eq_neg_one_of_sq_add_add_one {E : Type*} [CommRing E] {w : E}
    (hw : w ^ 2 + w + 1 = 0) : w + w ^ 2 = -1 := by
  calc w + w ^ 2 = (w ^ 2 + w + 1) - 1 := by ring
    _ = -1 := by rw [hw]; ring

private lemma prod_three_sub_of_sq_add_add_one {E : Type*} [CommRing E] {w : E}
    (hw : w ^ 2 + w + 1 = 0) (u : E⟦X⟧) :
    (1 - u) * (1 - C w * u) * (1 - C (w ^ 2) * u) = 1 - u ^ 3 := by
  have hc1 : C w + C (w ^ 2) = -1 := by
    rw [← map_add, add_sq_eq_neg_one_of_sq_add_add_one hw, map_neg, map_one]
  have hc2 : C w * C (w ^ 2) = 1 := by
    rw [← map_mul, ← pow_succ', cube_eq_one_of_sq_add_add_one hw, map_one]
  have h1 : (1 - C w * u) * (1 - C (w ^ 2) * u) =
      1 - (C w + C (w ^ 2)) * u + (C w * C (w ^ 2)) * u ^ 2 := by ring
  rw [mul_assoc, h1, hc1, hc2]
  ring

private lemma bin_norm_of_sq_add_add_one {E : Type*} [CommRing E] {w : E}
    (hw : w ^ 2 + w + 1 = 0) (u v : E⟦X⟧) :
    (u + C w * v) * (u + C (w ^ 2) * v) = u ^ 2 - u * v + v ^ 2 := by
  have h1 : C w + C (w ^ 2) = -1 := by
    rw [← map_add, add_sq_eq_neg_one_of_sq_add_add_one hw, map_neg, map_one]
  have h2 : C w * C (w ^ 2) = 1 := by
    rw [← map_mul, ← pow_succ', cube_eq_one_of_sq_add_add_one hw, map_one]
  calc (u + C w * v) * (u + C (w ^ 2) * v)
      = u ^ 2 + (C w + C (w ^ 2)) * (u * v) + (C w * C (w ^ 2)) * v ^ 2 := by ring
    _ = u ^ 2 - u * v + v ^ 2 := by rw [h1, h2]; ring

private lemma expand_mul_eq {R : Type*} [CommRing R] {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : a * b = c) (f : R⟦X⟧) :
    expand a ha (expand b hb f) = expand c hc f := by
  subst h; exact (expand_mul a ha b hb f).symm

private lemma rescale_expand_three_of_cube_one {E : Type*} [CommRing E] (a : E) (ha : a ^ 3 = 1)
    {k : ℕ} (hk : k ≠ 0) (f : E⟦X⟧) :
    rescale a (expand (3 * k) (mul_ne_zero (NeZero.ne 3) hk) f) =
      expand (3 * k) (mul_ne_zero (NeZero.ne 3) hk) f := by
  rw [expand_mul 3 (NeZero.ne 3) k hk, rescale_expand, ha, rescale_one]
  rfl

private lemma pentagonal_conj_step {E : Type*} [CommRing E] {w : E}
    (hw : w ^ 2 + w + 1 = 0) (k : ℕ) (u : E⟦X⟧) :
    (1 - u) * (1 - C (w ^ k) * u) * (1 - C ((w ^ 2) ^ k) * u) =
      if 3 ∣ k then (1 - u) ^ 3 else 1 - u ^ 3 := by
  have hw3 : w ^ 3 = 1 := cube_eq_one_of_sq_add_add_one hw
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with h0 | h1 | h2
  · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
    rw [ite_eq_left (dvd_mul_right 3 m), pow_mul, hw3, one_pow, map_one, one_mul, ← pow_mul,
      show 2 * (3 * m) = 3 * (2 * m) by ring, pow_mul, hw3, one_pow, map_one, one_mul]
    ring
  · have hnd : ¬ 3 ∣ k := by omega
    rw [ite_eq_right hnd]
    obtain ⟨m, rfl⟩ : ∃ m, k = 3 * m + 1 := ⟨k / 3, by omega⟩
    have hw1 : w ^ (3 * m + 1) = w := by
      rw [pow_add, pow_mul, hw3, one_pow, one_mul, pow_one]
    have hw2 : (w ^ 2) ^ (3 * m + 1) = w ^ 2 := by
      rw [pow_add, ← pow_mul, show 2 * (3 * m) = 3 * (2 * m) by ring, pow_mul, hw3, one_pow,
        one_mul, pow_one]
    rw [hw1, hw2]
    exact prod_three_sub_of_sq_add_add_one hw u
  · have hnd : ¬ 3 ∣ k := by omega
    rw [ite_eq_right hnd]
    obtain ⟨m, rfl⟩ : ∃ m, k = 3 * m + 2 := ⟨k / 3, by omega⟩
    have hw1 : w ^ (3 * m + 2) = w ^ 2 := by
      rw [pow_add, pow_mul, hw3, one_pow, one_mul]
    have hw2 : (w ^ 2) ^ (3 * m + 2) = w := by
      rw [pow_add, ← pow_mul, show 2 * (3 * m) = 3 * (2 * m) by ring, pow_mul, hw3, one_pow,
        one_mul, ← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, hw3, one_mul, pow_one]
    rw [hw1, hw2]
    calc (1 - u) * (1 - C (w ^ 2) * u) * (1 - C w * u)
        = (1 - u) * (1 - C w * u) * (1 - C (w ^ 2) * u) := by ring
      _ = 1 - u ^ 3 := prod_three_sub_of_sq_add_add_one hw u

end CubeRootAlgebra

section CubicNorms

/-- Cubic norm of Euler's pentagonal series:
$f_1(q) f_1(\omega q) f_1(\omega^2 q) f_9(q) = f_3(q)^4$ whenever $\omega^2 + \omega + 1 = 0$. -/
theorem pentagonalSeries_cubic_norm {E : Type*} [CommRing E] {w : E}
    (hw : w ^ 2 + w + 1 = 0) :
    pentagonalSeries E * rescale w (pentagonalSeries E) *
        rescale (w ^ 2) (pentagonalSeries E) * expand 9 (NeZero.ne 9) (pentagonalSeries E) =
      expand 3 (NeZero.ne 3) (pentagonalSeries E) ^ 4 := by
  let : TopologicalSpace E := ⊥
  have : DiscreteTopology E := ⟨rfl⟩
  set P := pentagonalSeries E
  have hd1 : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - (X : E⟦X⟧) ^ (i + 1)) - 1 := fun d ↦
    ⟨d + 1, fun i hi ↦ by rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))⟩
  have hda : ∀ a : E, ∀ d, ∃ B, ∀ i, B ≤ i →
      X ^ (d + 1) ∣ (1 - C (a ^ (i + 1)) * (X : E⟦X⟧) ^ (i + 1)) - 1 :=
    fun a d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)⟩
  have hd12 : ∀ d, ∃ B, ∀ i, B ≤ i →
      X ^ (d + 1) ∣
        (1 - (X : E⟦X⟧) ^ (i + 1)) * (1 - C (w ^ (i + 1)) * X ^ (i + 1)) - 1 :=
    fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [show (1 - (X : E⟦X⟧) ^ (i + 1)) * (1 - C (w ^ (i + 1)) * X ^ (i + 1)) - 1 =
        (X : E⟦X⟧) ^ (i + 1) * (-1 - C (w ^ (i + 1)) + C (w ^ (i + 1)) * X ^ (i + 1)) by ring]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _⟩
  have htriple : P * rescale w P * rescale (w ^ 2) P =
      (∏' n : ℕ, (1 - (X : E⟦X⟧) ^ (3 * (3 * n + 1)))) *
        (∏' n : ℕ, (1 - (X : E⟦X⟧) ^ (3 * (3 * n + 2)))) *
        expand 3 (NeZero.ne 3) P ^ 3 := by
    have hP1 : P = ∏' i : ℕ, (1 - (X : E⟦X⟧) ^ (i + 1)) :=
      (WithPiTopology.tprod_one_sub_X_pow E).symm
    have hP2 : rescale w P =
        ∏' i : ℕ, (1 - C (w ^ (i + 1)) * (X : E⟦X⟧) ^ (i + 1)) := by
      rw [hP1, rescale_tprod (WithPiTopology.hasProd_one_sub_X_pow E).multipliable]
      congr 1; funext i
      rw [map_sub, map_one, map_pow, rescale_X, ← smul_eq_C_mul, smul_pow, smul_eq_C_mul]
    have hP3 : rescale (w ^ 2) P =
        ∏' i : ℕ, (1 - C ((w ^ 2) ^ (i + 1)) * (X : E⟦X⟧) ^ (i + 1)) := by
      rw [hP1, rescale_tprod (WithPiTopology.hasProd_one_sub_X_pow E).multipliable]
      congr 1; funext i
      rw [map_sub, map_one, map_pow, rescale_X, ← smul_eq_C_mul, smul_pow, smul_eq_C_mul]
    have hstep : (fun i : ℕ ↦ (1 - (X : E⟦X⟧) ^ (i + 1)) *
          (1 - C (w ^ (i + 1)) * X ^ (i + 1)) *
          (1 - C ((w ^ 2) ^ (i + 1)) * X ^ (i + 1))) =
        fun i : ℕ ↦ if 3 ∣ i + 1 then (1 - (X : E⟦X⟧) ^ (i + 1)) ^ 3
          else 1 - (X : E⟦X⟧) ^ (3 * (i + 1)) := by
      funext i
      simpa [← pow_mul, mul_comm 3] using pentagonal_conj_step hw (i + 1) ((X : E⟦X⟧) ^ (i + 1))
    have hd_rhs : ∀ d, ∃ B, ∀ i, B ≤ i →
        X ^ (d + 1) ∣
          (if 3 ∣ i + 1 then (1 - (X : E⟦X⟧) ^ (i + 1)) ^ 3
            else 1 - (X : E⟦X⟧) ^ (3 * (i + 1))) - 1 := fun d ↦ ⟨d + 1, fun i hi ↦ by
      split_ifs
      · rw [show (1 - (X : E⟦X⟧) ^ (i + 1)) ^ 3 - 1 =
            (X : E⟦X⟧) ^ (i + 1) * (-3 + 3 * X ^ (i + 1) - (X ^ (i + 1)) ^ 2) by ring]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
      · rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (pow_dvd_pow _ (by omega))⟩
    have hsplit := tprod_eq_prod_range_tprod_mul_add (R := E) (NeZero.ne 3) hd_rhs
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsplit
    have h0 : (∏' n : ℕ, if 3 ∣ 3 * n + 0 + 1 then (1 - (X : E⟦X⟧) ^ (3 * n + 0 + 1)) ^ 3
          else 1 - (X : E⟦X⟧) ^ (3 * (3 * n + 0 + 1))) =
        ∏' n : ℕ, (1 - (X : E⟦X⟧) ^ (3 * (3 * n + 1))) := by
      congr 1; funext n; rw [ite_eq_right (by omega)]
    have h1 : (∏' n : ℕ, if 3 ∣ 3 * n + 1 + 1 then (1 - (X : E⟦X⟧) ^ (3 * n + 1 + 1)) ^ 3
          else 1 - (X : E⟦X⟧) ^ (3 * (3 * n + 1 + 1))) =
        ∏' n : ℕ, (1 - (X : E⟦X⟧) ^ (3 * (3 * n + 2))) := by
      congr 1; funext n; rw [ite_eq_right (by omega)]
    have h2 : (∏' n : ℕ, if 3 ∣ 3 * n + 2 + 1 then (1 - (X : E⟦X⟧) ^ (3 * n + 2 + 1)) ^ 3
          else 1 - (X : E⟦X⟧) ^ (3 * (3 * n + 2 + 1))) =
        expand 3 (NeZero.ne 3) P ^ 3 := by
      have heq : (fun n : ℕ ↦ if 3 ∣ 3 * n + 2 + 1 then (1 - (X : E⟦X⟧) ^ (3 * n + 2 + 1)) ^ 3
            else 1 - (X : E⟦X⟧) ^ (3 * (3 * n + 2 + 1))) =
          fun n : ℕ ↦ expand 3 (NeZero.ne 3) ((1 - (X : E⟦X⟧) ^ (n + 1)) ^ 3) := by
        funext n
        rw [ite_eq_left ⟨n + 1, by omega⟩, map_pow, map_sub, map_one, map_pow, expand_X,
          ← pow_mul, show 3 * (n + 1) = 3 * n + 2 + 1 by omega]
      have hm : Multipliable fun n : ℕ ↦ (1 - (X : E⟦X⟧) ^ (n + 1)) ^ 3 :=
        (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
          rw [show (1 - (X : E⟦X⟧) ^ (i + 1)) ^ 3 - 1 =
              (X : E⟦X⟧) ^ (i + 1) * (-3 + 3 * X ^ (i + 1) - (X ^ (i + 1)) ^ 2) by ring]
          exact dvd_mul_of_dvd_left
            (pow_dvd_pow _ (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega))
            _).multipliable
      have hcube : (∏' n : ℕ, (1 - (X : E⟦X⟧) ^ (n + 1)) ^ 3) = P ^ 3 := by
        have hsq' : (∏' n : ℕ, (1 - (X : E⟦X⟧) ^ (n + 1)) ^ 2) = P ^ 2 := by
          rw [hP1, sq, tprod_mul_tprod hd1 hd1]; congr 1; funext n; ring
        have hd2 : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - (X : E⟦X⟧) ^ (i + 1)) ^ 2 - 1 :=
          fun d ↦ ⟨d + 1, fun i hi ↦ by
            rw [show (1 - (X : E⟦X⟧) ^ (i + 1)) ^ 2 - 1 =
              (X : E⟦X⟧) ^ (i + 1) * (-2 + X ^ (i + 1)) by ring]
            exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _⟩
        rw [pow_succ, ← hsq', hP1, tprod_mul_tprod hd2 hd1]
        congr 1
      rw [heq, ← expand_tprod hm, hcube, map_pow]
    conv_lhs => rw [hP2, hP3, hP1]
    rw [tprod_mul_tprod hd1 (hda w), tprod_mul_tprod hd12 (hda (w ^ 2)), hstep, hsplit, h0, h1, h2]
  have hmod3 : (∏' n : ℕ, (1 - (X : E⟦X⟧) ^ (3 * (3 * n + 1)))) *
      (∏' n : ℕ, (1 - (X : E⟦X⟧) ^ (3 * (3 * n + 2)))) *
      expand 9 (NeZero.ne 9) P = expand 3 (NeZero.ne 3) P := by
    have h := congrArg (expand 3 (NeZero.ne 3)) (tprod_one_sub_mod_three_mul_expand_three (R := E))
    have hm1 : Multipliable fun n : ℕ ↦ (1 - (X : E⟦X⟧) ^ (3 * n + 1)) :=
      (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (pow_dvd_pow _
          (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega))).multipliable
    have hm2 : Multipliable fun n : ℕ ↦ (1 - (X : E⟦X⟧) ^ (3 * n + 2)) :=
      (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (pow_dvd_pow _
          (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega))).multipliable
    rw [map_mul, map_mul, expand_tprod hm1, expand_tprod hm2,
      expand_mul_eq (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl] at h
    convert h using 3 <;> congr 1 <;> funext n <;>
      rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]
  calc P * rescale w P * rescale (w ^ 2) P * expand 9 (NeZero.ne 9) P
      = ((∏' n : ℕ, (1 - (X : E⟦X⟧) ^ (3 * (3 * n + 1)))) *
          (∏' n : ℕ, (1 - (X : E⟦X⟧) ^ (3 * (3 * n + 2)))) *
          expand 9 (NeZero.ne 9) P) * expand 3 (NeZero.ne 3) P ^ 3 := by
        rw [htriple]; ring
    _ = expand 3 (NeZero.ne 3) P ^ 4 := by rw [hmod3]; ring

/-- Cubic norm of $f_2$:
$f_2(q) f_2(\omega q) f_2(\omega^2 q) f_{18}(q) = f_6(q)^4$ whenever $\omega^2 + \omega + 1 = 0$. -/
theorem expand_two_pentagonalSeries_cubic_norm {E : Type*} [CommRing E] {w : E}
    (hw : w ^ 2 + w + 1 = 0) :
    expand 2 (NeZero.ne 2) (pentagonalSeries E) *
        rescale w (expand 2 (NeZero.ne 2) (pentagonalSeries E)) *
        rescale (w ^ 2) (expand 2 (NeZero.ne 2) (pentagonalSeries E)) *
        expand 18 (NeZero.ne 18) (pentagonalSeries E) =
      expand 6 (NeZero.ne 6) (pentagonalSeries E) ^ 4 := by
  set P := pentagonalSeries E
  set E2 := expand 2 (NeZero.ne 2) P
  have hw3 : w ^ 3 = 1 := cube_eq_one_of_sq_add_add_one hw
  have hnorm2 := congrArg (expand 2 (NeZero.ne 2)) (pentagonalSeries_cubic_norm hw)
  rw [map_mul, map_mul, map_mul, map_pow,
    expand_mul_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
    expand_mul_eq (NeZero.ne 2) (NeZero.ne 9) (NeZero.ne 18) rfl] at hnorm2
  have hres2 : expand 2 (NeZero.ne 2) (rescale w P) = rescale (w ^ 2) E2 := by
    have hpow : w = (w ^ 2) ^ 2 := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, hw3, one_mul, pow_one]
    rw [rescale_expand, ← hpow]
  have hres1 : expand 2 (NeZero.ne 2) (rescale (w ^ 2) P) = rescale w E2 := by
    rw [rescale_expand]
  rw [hres2, hres1] at hnorm2
  calc E2 * rescale w E2 * rescale (w ^ 2) E2 * expand 18 (NeZero.ne 18) P
      = E2 * rescale (w ^ 2) E2 * rescale w E2 * expand 18 (NeZero.ne 18) P := by ring
    _ = expand 6 (NeZero.ne 6) P ^ 4 := hnorm2

/-- Cubic norm of $\varphi(-q)$:
$\varphi(-q) \varphi(-\omega q) \varphi(-\omega^2 q) f_6^4 f_9^2 = f_3^8 f_{18}$. -/
theorem ramanujanPhi_neg_cubic_norm {E : Type*} [CommRing E] {w : E}
    (hw : w ^ 2 + w + 1 = 0) :
    rescale (-1 : E) (ramanujanPhi E) * rescale (-w) (ramanujanPhi E) *
        rescale (-w ^ 2) (ramanujanPhi E) *
        expand 6 (NeZero.ne 6) (pentagonalSeries E) ^ 4 *
        expand 9 (NeZero.ne 9) (pentagonalSeries E) ^ 2 =
      expand 3 (NeZero.ne 3) (pentagonalSeries E) ^ 8 *
        expand 18 (NeZero.ne 18) (pentagonalSeries E) := by
  set P := pentagonalSeries E
  set E2 := expand 2 (NeZero.ne 2) P
  set E3 := expand 3 (NeZero.ne 3) P
  set E6 := expand 6 (NeZero.ne 6) P
  set E9 := expand 9 (NeZero.ne 9) P
  set E18 := expand 18 (NeZero.ne 18) P
  set Φ := rescale (-1 : E) (ramanujanPhi E)
  have hP0 : Φ * E2 = P ^ 2 := rescale_neg_one_ramanujanPhi_mul_expand_two E
  have hP1 : rescale (-w) (ramanujanPhi E) * rescale w E2 = rescale w P ^ 2 := by
    have h := congrArg (rescale w) hP0
    simp only [Φ, map_mul, map_pow, rescale_rescale] at h
    rwa [← neg_eq_neg_one_mul] at h
  have hP2 : rescale (-w ^ 2) (ramanujanPhi E) * rescale (w ^ 2) E2 = rescale (w ^ 2) P ^ 2 := by
    have h := congrArg (rescale (w ^ 2)) hP0
    simp only [Φ, map_mul, map_pow, rescale_rescale] at h
    rwa [← neg_eq_neg_one_mul] at h
  have hnorm1 : P * rescale w P * rescale (w ^ 2) P * E9 = E3 ^ 4 :=
    pentagonalSeries_cubic_norm hw
  have hnorm2 : E2 * rescale w E2 * rescale (w ^ 2) E2 * E18 = E6 ^ 4 :=
    expand_two_pentagonalSeries_cubic_norm hw
  have hu2 : IsUnit E2 := isUnit_expand_pentagonalSeries E (NeZero.ne 2)
  have hu : IsUnit (E2 * rescale w E2 * rescale (w ^ 2) E2 * E9 ^ 2 * E18) :=
    (((hu2.mul ((rescale w).isUnit_map hu2)).mul ((rescale (w ^ 2)).isUnit_map hu2)).mul
      ((isUnit_expand_pentagonalSeries E (NeZero.ne 9)).pow 2)).mul
      (isUnit_expand_pentagonalSeries E (NeZero.ne 18))
  refine hu.mul_right_cancel ?_
  calc Φ * rescale (-w) (ramanujanPhi E) * rescale (-w ^ 2) (ramanujanPhi E) * E6 ^ 4 * E9 ^ 2 *
          (E2 * rescale w E2 * rescale (w ^ 2) E2 * E9 ^ 2 * E18)
      = (Φ * E2) * (rescale (-w) (ramanujanPhi E) * rescale w E2) *
          (rescale (-w ^ 2) (ramanujanPhi E) * rescale (w ^ 2) E2) *
          (E6 ^ 4 * E9 ^ 2 * E9 ^ 2 * E18) := by ring
    _ = (P * rescale w P * rescale (w ^ 2) P * E9) ^ 2 * (E6 ^ 4 * E9 ^ 2 * E18) := by
        rw [hP0, hP1, hP2]; ring
    _ = E3 ^ 8 * E6 ^ 4 * E9 ^ 2 * E18 := by rw [hnorm1]; ring
    _ = E3 ^ 8 * E18 * (E2 * rescale w E2 * rescale (w ^ 2) E2 * E18) * E9 ^ 2 := by
        rw [hnorm2]; ring
    _ = E3 ^ 8 * E18 * (E2 * rescale w E2 * rescale (w ^ 2) E2 * E9 ^ 2 * E18) := by ring

/-- Cubic norm of $\psi(q)$:
$\psi(q) \psi(\omega q) \psi(\omega^2 q) f_3^4 f_{18}^2 = f_6^8 f_9$. -/
theorem ramanujanPsi_cubic_norm {E : Type*} [CommRing E] {w : E}
    (hw : w ^ 2 + w + 1 = 0) :
    ramanujanPsi E * rescale w (ramanujanPsi E) * rescale (w ^ 2) (ramanujanPsi E) *
        expand 3 (NeZero.ne 3) (pentagonalSeries E) ^ 4 *
        expand 18 (NeZero.ne 18) (pentagonalSeries E) ^ 2 =
      expand 6 (NeZero.ne 6) (pentagonalSeries E) ^ 8 *
        expand 9 (NeZero.ne 9) (pentagonalSeries E) := by
  set P := pentagonalSeries E
  set E2 := expand 2 (NeZero.ne 2) P
  set E3 := expand 3 (NeZero.ne 3) P
  set E6 := expand 6 (NeZero.ne 6) P
  set E9 := expand 9 (NeZero.ne 9) P
  set E18 := expand 18 (NeZero.ne 18) P
  have hP0 : P * ramanujanPsi E = E2 ^ 2 := pentagonalSeries_mul_ramanujanPsi (R := E)
  have hP1 : rescale w P * rescale w (ramanujanPsi E) = rescale w E2 ^ 2 := by
    have h := congrArg (rescale w) hP0
    simpa [map_mul, map_pow] using h
  have hP2 : rescale (w ^ 2) P * rescale (w ^ 2) (ramanujanPsi E) = rescale (w ^ 2) E2 ^ 2 := by
    have h := congrArg (rescale (w ^ 2)) hP0
    simpa [map_mul, map_pow] using h
  have hnorm1 : P * rescale w P * rescale (w ^ 2) P * E9 = E3 ^ 4 :=
    pentagonalSeries_cubic_norm hw
  have hnorm2 : E2 * rescale w E2 * rescale (w ^ 2) E2 * E18 = E6 ^ 4 :=
    expand_two_pentagonalSeries_cubic_norm hw
  have hu1 : IsUnit P := isUnit_pentagonalSeries E
  have hu : IsUnit (P * rescale w P * rescale (w ^ 2) P * E9) :=
    ((hu1.mul ((rescale w).isUnit_map hu1)).mul ((rescale (w ^ 2)).isUnit_map hu1)).mul
      (isUnit_expand_pentagonalSeries E (NeZero.ne 9))
  refine hu.mul_right_cancel ?_
  calc ramanujanPsi E * rescale w (ramanujanPsi E) * rescale (w ^ 2) (ramanujanPsi E) *
          E3 ^ 4 * E18 ^ 2 * (P * rescale w P * rescale (w ^ 2) P * E9)
      = (P * ramanujanPsi E) * (rescale w P * rescale w (ramanujanPsi E)) *
          (rescale (w ^ 2) P * rescale (w ^ 2) (ramanujanPsi E)) *
          (E3 ^ 4 * E18 ^ 2 * E9) := by ring
    _ = (E2 * rescale w E2 * rescale (w ^ 2) E2 * E18) ^ 2 * (E3 ^ 4 * E9) := by
        rw [hP0, hP1, hP2]; ring
    _ = E6 ^ 8 * E9 * E3 ^ 4 := by rw [hnorm2]; ring
    _ = E6 ^ 8 * E9 * (P * rescale w P * rescale (w ^ 2) P * E9) := by rw [hnorm1]

end CubicNorms

section DenominatorFreeReciprocals

private lemma phi_mul_inv_dissect_of_cube_root {E : Type*} [CommRing E] {w : E}
    (hw : w ^ 2 + w + 1 = 0) :
    rescale (-1) (ramanujanPhi E) *
        (expand 6 (NeZero.ne 6) (pentagonalSeries E) ^ 4 *
            expand 9 (NeZero.ne 9) (pentagonalSeries E) ^ 6 +
          2 * X * expand 3 (NeZero.ne 3) (pentagonalSeries E) *
            expand 6 (NeZero.ne 6) (pentagonalSeries E) ^ 3 *
            expand 9 (NeZero.ne 9) (pentagonalSeries E) ^ 3 *
            expand 18 (NeZero.ne 18) (pentagonalSeries E) ^ 3 +
          4 * X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries E) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries E) ^ 2 *
            expand 18 (NeZero.ne 18) (pentagonalSeries E) ^ 6) =
      expand 3 (NeZero.ne 3) (pentagonalSeries E) ^ 8 *
        expand 18 (NeZero.ne 18) (pentagonalSeries E) ^ 3 := by
  set P := pentagonalSeries E
  set E3 := expand 3 (NeZero.ne 3) P
  set E6 := expand 6 (NeZero.ne 6) P
  set E9 := expand 9 (NeZero.ne 9) P
  set E18 := expand 18 (NeZero.ne 18) P
  have hw3 : w ^ 3 = 1 := cube_eq_one_of_sq_add_add_one hw
  have hw23 : (w ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm 2 3, pow_mul, hw3, one_pow]
  have h1 : rescale (-1) (ramanujanPhi E) * (E6 * E9 * E18) =
      E9 ^ 3 * E6 - 2 * X * E3 * E18 ^ 3 := rescale_neg_one_ramanujanPhi_mul_dissect_three E
  have hfix : ∀ a : E, a ^ 3 = 1 →
      rescale a E3 = E3 ∧ rescale a E6 = E6 ∧ rescale a E9 = E9 ∧ rescale a E18 = E18 :=
    fun a ha ↦ ⟨rescale_expand_three_of_cube_one a ha (NeZero.ne 1) P,
      rescale_expand_three_of_cube_one a ha (NeZero.ne 2) P,
      rescale_expand_three_of_cube_one a ha (NeZero.ne 3) P,
      rescale_expand_three_of_cube_one a ha (NeZero.ne 6) P⟩
  obtain ⟨h3w, h6w, h9w, h18w⟩ := hfix w hw3
  obtain ⟨h3w2, h6w2, h9w2, h18w2⟩ := hfix (w ^ 2) hw23
  have hω1 : rescale (-w) (ramanujanPhi E) * (E6 * E9 * E18) =
      E9 ^ 3 * E6 + C w * (-(2 * X * E3 * E18 ^ 3)) := by
    have h := congrArg (rescale w) h1
    simp only [map_mul, map_sub, map_pow, map_ofNat, rescale_rescale, rescale_X,
      h3w, h6w, h9w, h18w] at h
    rw [← neg_eq_neg_one_mul] at h
    rw [h]; ring
  have hω2 : rescale (-w ^ 2) (ramanujanPhi E) * (E6 * E9 * E18) =
      E9 ^ 3 * E6 + C (w ^ 2) * (-(2 * X * E3 * E18 ^ 3)) := by
    have h := congrArg (rescale (w ^ 2)) h1
    simp only [map_mul, map_sub, map_pow, map_ofNat, rescale_rescale, rescale_X,
      h3w2, h6w2, h9w2, h18w2] at h
    rw [← neg_eq_neg_one_mul, ← map_pow C w 2] at h
    rw [h]; ring
  have hquad : (rescale (-w) (ramanujanPhi E) * (E6 * E9 * E18)) *
        (rescale (-w ^ 2) (ramanujanPhi E) * (E6 * E9 * E18)) =
      E6 ^ 2 * E9 ^ 6 + 2 * X * E3 * E6 * E9 ^ 3 * E18 ^ 3 + 4 * X ^ 2 * E3 ^ 2 * E18 ^ 6 := by
    rw [hω1, hω2, bin_norm_of_sq_add_add_one hw]
    ring
  have hu : IsUnit (E6 ^ 2 * E9 ^ 2 * E18 ^ 2) :=
    (((isUnit_expand_pentagonalSeries E (NeZero.ne 6)).pow 2).mul
      ((isUnit_expand_pentagonalSeries E (NeZero.ne 9)).pow 2)).mul
      ((isUnit_expand_pentagonalSeries E (NeZero.ne 18)).pow 2)
  refine hu.mul_right_cancel ?_
  calc rescale (-1 : E) (ramanujanPhi E) *
          (E6 ^ 4 * E9 ^ 6 + 2 * X * E3 * E6 ^ 3 * E9 ^ 3 * E18 ^ 3 +
            4 * X ^ 2 * E3 ^ 2 * E6 ^ 2 * E18 ^ 6) * (E6 ^ 2 * E9 ^ 2 * E18 ^ 2)
      = rescale (-1 : E) (ramanujanPhi E) *
          (E6 ^ 2 * E9 ^ 6 + 2 * X * E3 * E6 * E9 ^ 3 * E18 ^ 3 +
            4 * X ^ 2 * E3 ^ 2 * E18 ^ 6) * (E6 ^ 4 * E9 ^ 2 * E18 ^ 2) := by ring
    _ = (rescale (-1 : E) (ramanujanPhi E) * rescale (-w) (ramanujanPhi E) *
          rescale (-w ^ 2) (ramanujanPhi E) * E6 ^ 4 * E9 ^ 2) *
          (E6 ^ 2 * E9 ^ 2 * E18 ^ 4) := by
        rw [← hquad]; ring
    _ = (E3 ^ 8 * E18) * (E6 ^ 2 * E9 ^ 2 * E18 ^ 4) := by rw [ramanujanPhi_neg_cubic_norm hw]
    _ = E3 ^ 8 * E18 ^ 3 * (E6 ^ 2 * E9 ^ 2 * E18 ^ 2) := by ring

private lemma psi_mul_inv_dissect_of_cube_root {E : Type*} [CommRing E] {w : E}
    (hw : w ^ 2 + w + 1 = 0) :
    ramanujanPsi E *
        (expand 3 (NeZero.ne 3) (pentagonalSeries E) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries E) ^ 2 *
            expand 9 (NeZero.ne 9) (pentagonalSeries E) ^ 6 -
          X * expand 3 (NeZero.ne 3) (pentagonalSeries E) ^ 3 *
            expand 6 (NeZero.ne 6) (pentagonalSeries E) *
            expand 9 (NeZero.ne 9) (pentagonalSeries E) ^ 3 *
            expand 18 (NeZero.ne 18) (pentagonalSeries E) ^ 3 +
          X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries E) ^ 4 *
            expand 18 (NeZero.ne 18) (pentagonalSeries E) ^ 6) =
      expand 6 (NeZero.ne 6) (pentagonalSeries E) ^ 8 *
        expand 9 (NeZero.ne 9) (pentagonalSeries E) ^ 3 := by
  set P := pentagonalSeries E
  set E3 := expand 3 (NeZero.ne 3) P
  set E6 := expand 6 (NeZero.ne 6) P
  set E9 := expand 9 (NeZero.ne 9) P
  set E18 := expand 18 (NeZero.ne 18) P
  have hw3 : w ^ 3 = 1 := cube_eq_one_of_sq_add_add_one hw
  have hw23 : (w ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm 2 3, pow_mul, hw3, one_pow]
  have h1 : ramanujanPsi E * (E3 * E9 * E18) = E6 * E9 ^ 3 + X * E3 * E18 ^ 3 :=
    ramanujanPsi_mul_three_dissect E
  have hfix : ∀ a : E, a ^ 3 = 1 →
      rescale a E3 = E3 ∧ rescale a E6 = E6 ∧ rescale a E9 = E9 ∧ rescale a E18 = E18 :=
    fun a ha ↦ ⟨rescale_expand_three_of_cube_one a ha (NeZero.ne 1) P,
      rescale_expand_three_of_cube_one a ha (NeZero.ne 2) P,
      rescale_expand_three_of_cube_one a ha (NeZero.ne 3) P,
      rescale_expand_three_of_cube_one a ha (NeZero.ne 6) P⟩
  obtain ⟨h3w, h6w, h9w, h18w⟩ := hfix w hw3
  obtain ⟨h3w2, h6w2, h9w2, h18w2⟩ := hfix (w ^ 2) hw23
  have hω1 : rescale w (ramanujanPsi E) * (E3 * E9 * E18) =
      E6 * E9 ^ 3 + C w * (X * E3 * E18 ^ 3) := by
    have h := congrArg (rescale w) h1
    simp only [map_mul, map_add, map_pow, rescale_X, h3w, h6w, h9w, h18w] at h
    rw [h]; ring
  have hω2 : rescale (w ^ 2) (ramanujanPsi E) * (E3 * E9 * E18) =
      E6 * E9 ^ 3 + C (w ^ 2) * (X * E3 * E18 ^ 3) := by
    have h := congrArg (rescale (w ^ 2)) h1
    simp only [map_mul, map_add, map_pow, rescale_X, h3w2, h6w2, h9w2, h18w2] at h
    rw [← map_pow C w 2] at h
    rw [h]; ring
  have hquad : (rescale w (ramanujanPsi E) * (E3 * E9 * E18)) *
        (rescale (w ^ 2) (ramanujanPsi E) * (E3 * E9 * E18)) =
      E6 ^ 2 * E9 ^ 6 - X * E3 * E6 * E9 ^ 3 * E18 ^ 3 + X ^ 2 * E3 ^ 2 * E18 ^ 6 := by
    rw [hω1, hω2, bin_norm_of_sq_add_add_one hw]
    ring
  have hu : IsUnit (E3 ^ 2 * E9 ^ 2 * E18 ^ 2) :=
    (((isUnit_expand_pentagonalSeries E (NeZero.ne 3)).pow 2).mul
      ((isUnit_expand_pentagonalSeries E (NeZero.ne 9)).pow 2)).mul
      ((isUnit_expand_pentagonalSeries E (NeZero.ne 18)).pow 2)
  refine hu.mul_right_cancel ?_
  calc ramanujanPsi E *
          (E3 ^ 2 * E6 ^ 2 * E9 ^ 6 - X * E3 ^ 3 * E6 * E9 ^ 3 * E18 ^ 3 +
            X ^ 2 * E3 ^ 4 * E18 ^ 6) * (E3 ^ 2 * E9 ^ 2 * E18 ^ 2)
      = ramanujanPsi E *
          (E6 ^ 2 * E9 ^ 6 - X * E3 * E6 * E9 ^ 3 * E18 ^ 3 + X ^ 2 * E3 ^ 2 * E18 ^ 6) *
          (E3 ^ 4 * E9 ^ 2 * E18 ^ 2) := by ring
    _ = (ramanujanPsi E * rescale w (ramanujanPsi E) * rescale (w ^ 2) (ramanujanPsi E) *
          E3 ^ 4 * E18 ^ 2) * (E3 ^ 2 * E9 ^ 4 * E18 ^ 2) := by
        rw [← hquad]; ring
    _ = (E6 ^ 8 * E9) * (E3 ^ 2 * E9 ^ 4 * E18 ^ 2) := by rw [ramanujanPsi_cubic_norm hw]
    _ = E6 ^ 8 * E9 ^ 3 * (E3 ^ 2 * E9 ^ 2 * E18 ^ 2) := by ring

private lemma map_algebraMap_eisenstein_injective (R : Type*) [CommRing R] :
    Function.Injective (PowerSeries.map (algebraMap R (QuadraticAlgebra R (-1) (-1)))) := by
  intro f g hfg
  ext n
  have h := congrArg (fun s ↦ (coeff n s).re) hfg
  simpa only [coeff_map, QuadraticAlgebra.algebraMap_re] using h

private lemma eisenstein_omega_sq_add_add_one (R : Type*) [CommRing R] :
    (QuadraticAlgebra.omega : QuadraticAlgebra R (-1) (-1)) ^ 2 +
      QuadraticAlgebra.omega + 1 = 0 := by
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_neg, map_one]
  ring

private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n
  rw [coeff_map]
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [coeff_pentagonalSeries_eq_zero R h, coeff_pentagonalSeries_eq_zero S h, map_zero]

private lemma map_ramanujanPhi {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (ramanujanPhi R) = ramanujanPhi S := by
  ext n
  rw [coeff_map, coeff_ramanujanPhi, coeff_ramanujanPhi]
  split_ifs
  · exact map_one φ
  · exact map_ofNat φ 2
  · exact map_zero φ

private lemma map_ramanujanPsi {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (ramanujanPsi R) = ramanujanPsi S := by
  ext n
  rw [coeff_map, coeff_ramanujanPsi, coeff_ramanujanPsi]
  dsimp only
  split_ifs <;> simp

private lemma map_expand {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m : ℕ} (hm : m ≠ 0) (f : R⟦X⟧) :
    PowerSeries.map φ (expand m hm f) = expand m hm (PowerSeries.map φ f) := by
  ext n
  by_cases h : m ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_map, coeff_expand_mul, coeff_expand_mul, coeff_map]
  · rw [coeff_map, coeff_expand_of_not_dvd m hm f h, map_zero, coeff_expand_of_not_dvd m hm _ h]

private lemma map_rescale {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : R) (f : R⟦X⟧) :
    PowerSeries.map φ (rescale a f) = rescale (φ a) (PowerSeries.map φ f) := by
  ext n
  rw [coeff_map, coeff_rescale, map_mul, map_pow, coeff_rescale, coeff_map]

/-- Denominator-free $3$-dissection of $1 / \varphi(-q)$ over an arbitrary commutative ring `R`:
$\varphi(-q) (f_6^4 f_9^6 + 2 q f_3 f_6^3 f_9^3 f_{18}^3 + 4 q^2 f_3^2 f_6^2 f_{18}^6) =
f_3^8 f_{18}^3$. -/
theorem rescale_neg_one_ramanujanPhi_mul_inv_dissect_three (R : Type*) [CommRing R] :
    rescale (-1) (ramanujanPhi R) *
        (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 6 +
          2 * X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 +
          4 * X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 6) =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 8 *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 := by
  apply map_algebraMap_eisenstein_injective R
  set φ := algebraMap R (QuadraticAlgebra R (-1) (-1))
  have hφneg : φ (-1) = -1 := by rw [map_neg, map_one]
  have hφ2 : PowerSeries.map φ 2 = 2 := map_ofNat (PowerSeries.map φ) 2
  have hφ4 : PowerSeries.map φ 4 = 4 := map_ofNat (PowerSeries.map φ) 4
  simp only [map_mul, map_add, map_pow, PowerSeries.map_X, map_rescale, hφneg, hφ2, hφ4,
    map_ramanujanPhi, map_expand, map_pentagonalSeries]
  rw [phi_mul_inv_dissect_of_cube_root (eisenstein_omega_sq_add_add_one R)]

/-- Denominator-free $3$-dissection of $1 / \psi(q)$ over an arbitrary commutative ring `R`:
$\psi(q) (f_3^2 f_6^2 f_9^6 - q f_3^3 f_6 f_9^3 f_{18}^3 + q^2 f_3^4 f_{18}^6) = f_6^8 f_9^3$. -/
theorem ramanujanPsi_mul_inv_dissect_three (R : Type*) [CommRing R] :
    ramanujanPsi R *
        (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 6 -
          X * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 +
          X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 6) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 8 *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 := by
  apply map_algebraMap_eisenstein_injective R
  simp only [map_mul, map_add, map_sub, map_pow, PowerSeries.map_X, map_ramanujanPsi, map_expand,
    map_pentagonalSeries]
  exact psi_mul_inv_dissect_of_cube_root (eisenstein_omega_sq_add_add_one R)

end DenominatorFreeReciprocals

end Papers.arxiv_2208_11249
