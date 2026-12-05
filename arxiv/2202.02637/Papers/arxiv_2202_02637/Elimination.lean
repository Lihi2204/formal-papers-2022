module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, D. Mbouna, "Proof of two
   conjectures on Askey-Wilson polynomials", arXiv:2202.02637, https://arxiv.org/abs/2202.02637,
   DOI: https://doi.org/10.1090/proc/16250. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_02637.EliminationIdentities

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp

/-!
# Unconditional Algebraic Elimination for Higher-Order Askey–Wilson Derivatives

This module completes the Section 2 algebraic elimination argument of K. Castillo and D. Mbouna,
*Proof of two conjectures on Askey–Wilson polynomials* (`arXiv:2202.02637`), under standard Lean
axioms over any field `K` of characteristic zero with `r ≠ 0` and `(r ^ 2) ^ m ≠ 1` (`m ≥ 1`).
Combining the elimination identities from `Papers.arxiv_2202_02637.EliminationIdentities` with an
algebraic-closure root-lifting argument and leading-coefficient analysis, we prove unconditionally
that `(elimPolyF, elimPolyG)` at index `n` is scalar-proportional to `(elimPolyF, elimPolyG)` at
index `3` for all `n ≥ 3`, deduce `F_n ≠ 0`, `E_n ≠ 0`, and coprimality of `D_q P_{n-1}^{[k]}` and
`S_q P_{n-1}^{[k]}` for all `n ≥ 3`, and establish the uniform second-order Askey–Wilson equation
for `(P_n^{[k-1]})_{n ≥ 3}`.

## Main declarations

* `Papers.arxiv_2202_02637.elimPoly_not_both_zero`: `elimPolyF` and `elimPolyG` do not vanish
  simultaneously for `m ≥ 2`.
* `Papers.arxiv_2202_02637.elimPoly_proportional_forall`: unconditional scalar proportionality of
  `(elimPolyF, elimPolyG)` at index `n` to index `3` for all `n ≥ 3`.
* `Papers.arxiv_2202_02637.elimPoly_leading_identities`: closed-form identities relating the
  top-degree coefficients of `(elimPolyF, elimPolyG)` to `C_k (n - 1)` and `elimF`.
* `Papers.arxiv_2202_02637.elimF_ne_zero_of_threeTerm`,
  `Papers.arxiv_2202_02637.elimE_ne_zero_of_threeTerm`,
  `Papers.arxiv_2202_02637.isCoprime_awDeriv_awAvg_monicAWDerivSeq`.
* `Papers.arxiv_2202_02637.exists_secondOrder_eq_of_threeTerm`: uniform second-order difference
  equation satisfied by `P_n^{[k-1]}` for all `n ≥ 3` with nonzero eigenvalue parameter.

## Source correspondence

* `main.tex` (Section 2, lines 217–255):
  proportionality of `(f_n, g_n)` (`elimPoly_proportional_forall`), nonvanishing of `F_n` and `E_n`
  (`elimF_ne_zero_of_threeTerm`, `elimE_ne_zero_of_threeTerm`), coprimality of `D_q` and `S_q` on
  `P_{n-1}^{[k]}` (`isCoprime_awDeriv_awAvg_monicAWDerivSeq`), and `\eqref{final}`
  (`exists_secondOrder_eq_of_threeTerm`).

## Formalization Notes

In `main.tex` (`arXiv:2202.02637`, Section 2, lines 217–225 and
243–252), coprimality of `D_q P_n^{[k]}` and `S_q P_n^{[k]}` was asserted from three-term
orthogonality of `(P_n^{[k]})` alone (which fails for `(X - 5/4)(X - 65/16)` at `r = 1/2`), and
index `n` was written in place of `n - 1` (requiring `n ≥ 4` since `deg S_q P_2^{[k]} = 2`). Here
proportionality `(f_n, g_n) = ρ_n (f_{n-1}, g_{n-1})` is proved unconditionally for `n ≥ 4` in both
cases `F_n ≠ 0` and `F_n = 0` using both coupled recurrences, from which `F_n ≠ 0`, `E_n ≠ 0`, and
coprimality at index `n - 1` follow unconditionally for all `n ≥ 3`.
-/

@[expose] public section

namespace Papers.arxiv_2202_02637

open Polynomial
open scoped Polynomial

/-! ### Unconditional Proportionality, Nonvanishing of `F_n` and `E_n`, and Main Elimination -/

section MainElimination

variable {K : Type*} [Field K]

private lemma eval₂_eq_zero_of_dvd {L : Type*} [Field L] (φ : K →+* L) {d p : K[X]}
    (hdvd : d ∣ p) {x : L} (hx : d.eval₂ φ x = 0) : p.eval₂ φ x = 0 := by
  rcases hdvd with ⟨q, rfl⟩; rw [eval₂_mul, hx, zero_mul]

private lemma exists_root_in_algClosure_of_not_isUnit {d : K[X]} (hd : ¬ IsUnit d) :
    ∃ x : AlgebraicClosure K, d.eval₂ (algebraMap K (AlgebraicClosure K)) x = 0 := by
  by_cases hd0 : d = 0
  · exact ⟨0, by simp [hd0]⟩
  have hdeg : (d.map (algebraMap K (AlgebraicClosure K))).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (algebraMap K (AlgebraicClosure K)).injective,
      degree_eq_natDegree hd0]
    intro h0; have hnd : d.natDegree = 0 := by exact_mod_cast h0
    apply hd; rw [eq_C_of_natDegree_eq_zero hnd]
    exact isUnit_C.mpr (Ne.isUnit fun hc0 ↦
      hd0 (by rw [eq_C_of_natDegree_eq_zero hnd, hc0, map_zero]))
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (d.map (algebraMap K (AlgebraicClosure K))) hdeg
  exact ⟨x, by simpa [IsRoot.def, eval_map] using hx⟩

private lemma r_sub_inv_ne_zero {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) : r - r⁻¹ ≠ 0 := by
  intro h; apply hr2
  have hm := congrArg (fun t ↦ r * t) h
  simp only [mul_sub, mul_inv_cancel₀ hr0, mul_zero] at hm; rw [sq]; exact sub_eq_zero.mp hm

variable [CharZero K]

private lemma exists_awCoord_eq_in_algClosed {L : Type*} [Field L] [IsAlgClosed L] [CharZero L]
    (x : L) : ∃ z : L, z ≠ 0 ∧ awCoord z = x := by
  let p : L[X] := X ^ 2 - C (2 * x) * X + 1
  have hsub : (C (2 * x) * X : L[X]).degree < (X ^ 2 : L[X]).degree := by
    rw [degree_X_pow]
    exact (degree_C_mul_X_le _).trans_lt (by rw [← Nat.cast_one, Nat.cast_lt]; norm_num)
  have h1 : (X ^ 2 - C (2 * x) * X : L[X]).degree = 2 := by
    rw [degree_sub_eq_left_of_degree_lt hsub, degree_X_pow]; rfl
  have hdeg : p.degree ≠ 0 := by
    rw [show p = (X ^ 2 - C (2 * x) * X) + 1 from rfl,
      degree_add_eq_left_of_degree_lt (by rw [h1, degree_one]; decide), h1]; decide
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hdeg
  simp only [IsRoot.def, p, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  refine ⟨z, hz0, ?_⟩; rw [awCoord_def]; field_simp [hz0]; linear_combination hz

private lemma eval_awCoord_mul_eq_zero_of_awDeriv_awAvg_eq_zero {L : Type*} [Field L] [CharZero L]
    {r z : L} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (hz0 : z ≠ 0) {q : L[X]}
    (hD : (awDeriv r q).eval (awCoord z) = 0) (hS : (awAvg r q).eval (awCoord z) = 0) :
    q.eval (awCoord (r * z)) = 0 := by
  have h := two_mul_eval_awCoord_mul hr0 hr2 hz0 q
  rw [hD, hS, mul_zero, mul_zero, add_zero] at h; exact (mul_eq_zero.mp h).resolve_left two_ne_zero

private lemma awDeriv_monicAWDerivSeq_step {r : K} (P : ℕ → K[X]) {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) :
    awDeriv r (monicAWDerivSeq r P (k - 1) m) =
      C (awGamma r m) * monicAWDerivSeq r P k (m - 1) := by
  simpa [show m - 1 + 1 = m by omega, show k - 1 + 1 = k by omega] using
    awDeriv_monicAWDerivSeq_succ r P (k - 1) (m - 1)

private lemma awDeriv_second_eq {r : K} (P : ℕ → K[X]) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    awDeriv r (awDeriv r (monicAWDerivSeq r P (k - 1) m)) =
      C (awGamma r m) * awDeriv r (monicAWDerivSeq r P k (m - 1)) := by
  rw [awDeriv_monicAWDerivSeq_step P hk hm, awDeriv_C_mul]

private lemma awAvg_awDeriv_eq {r : K} (P : ℕ → K[X]) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    awAvg r (awDeriv r (monicAWDerivSeq r P (k - 1) m)) =
      C (awGamma r m) * awAvg r (monicAWDerivSeq r P k (m - 1)) := by
  rw [awDeriv_monicAWDerivSeq_step P hk hm, awAvg_C_mul]

private lemma natDegree_awDeriv_monicAWDerivSeq {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {P : ℕ → K[X]}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m) {k m : ℕ} (hm : 1 ≤ m) :
    (awDeriv r (monicAWDerivSeq r P k m)).natDegree = m - 1 := by
  have hd := natDegree_monicAWDerivSeq hr0 hr_pow hP k m
  rw [natDegree_awDeriv (monic_monicAWDerivSeq hr0 hr_pow hP k m).ne_zero (by omega)
    (by rw [hd]; exact awGamma_ne_zero_of_pow hr0 hr_pow hm), hd]

private lemma common_root_not_consecutive_of_threeTerm {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {Q : ℕ → K[X]} {B_k C_k : ℕ → K}
    (hQ0 : Q 0 = 1) (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0)
    (hrec2 : ∀ m, 1 ≤ m →
      X * Q m = Q (m + 1) + C (B_k m) * Q m + C (C_k m) * Q (m - 1))
    (m : ℕ) (p₁ p₂ : K[X])
    (hp₁ : ∀ (φ : K →+* AlgebraicClosure K) (x : AlgebraicClosure K),
      p₁.eval₂ φ x = 0 → (awDeriv r (Q m)).eval₂ φ x = 0 ∧ (awAvg r (Q m)).eval₂ φ x = 0)
    (hp₂ : ∀ (φ : K →+* AlgebraicClosure K) (x : AlgebraicClosure K),
      p₂.eval₂ φ x = 0 →
        (awDeriv r (Q (m + 1))).eval₂ φ x = 0 ∧ (awAvg r (Q (m + 1))).eval₂ φ x = 0) :
    IsCoprime p₁ p₂ := by
  classical
  let d := EuclideanDomain.gcd p₁ p₂
  by_contra hnot
  have hd_not_unit : ¬ IsUnit d := fun ⟨u, hu⟩ ↦ hnot
    ⟨EuclideanDomain.gcdA p₁ p₂ * ↑u⁻¹, EuclideanDomain.gcdB p₁ p₂ * ↑u⁻¹, by
      have hinv : (u : K[X]) * ↑u⁻¹ = 1 := Units.mul_inv u
      rw [hu] at hinv
      linear_combination hinv - ↑u⁻¹ * EuclideanDomain.gcd_eq_gcd_ab p₁ p₂⟩
  let φ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  obtain ⟨x, hx⟩ := exists_root_in_algClosure_of_not_isUnit hd_not_unit
  obtain ⟨z, hz0, rfl⟩ := exists_awCoord_eq_in_algClosed x
  have h1 := hp₁ φ (awCoord z) (eval₂_eq_zero_of_dvd φ (EuclideanDomain.gcd_dvd_left _ _) hx)
  have h2 := hp₂ φ (awCoord z) (eval₂_eq_zero_of_dvd φ (EuclideanDomain.gcd_dvd_right _ _) hx)
  have hφr0 : φ r ≠ 0 := by simpa using φ.injective.ne hr0
  have hφr2 : φ r ^ 2 ≠ 1 := by
    rw [← map_pow, ← map_one φ]; exact φ.injective.ne (by simpa using hr_pow 1 le_rfl)
  have hroot : ∀ k, (awDeriv r (Q k)).eval₂ φ (awCoord z) = 0 →
      (awAvg r (Q k)).eval₂ φ (awCoord z) = 0 → (Q k).eval₂ φ (awCoord (φ r * z)) = 0 :=
    fun k hD hS ↦ by
      rw [← eval_map]
      exact eval_awCoord_mul_eq_zero_of_awDeriv_awAvg_eq_zero hφr0 hφr2 hz0
        (by rw [← map_awDeriv, eval_map]; exact hD) (by rw [← map_awAvg, eval_map]; exact hS)
  have hroot1 := hroot m h1.1 h1.2
  have hroot2 := hroot (m + 1) h2.1 h2.2
  exact not_common_root_consecutive_of_threeTerm φ hQ0 hCk hrec2 m hroot1 hroot2

private lemma isCoprime_awDeriv_awAvg_of_elimF_ne_zero {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) (hFn : elimF r C_rec C_k k n ≠ 0) :
    IsCoprime (awDeriv r (monicAWDerivSeq r P k (n - 1)))
      (awAvg r (monicAWDerivSeq r P k (n - 1))) := by
  classical
  let Q : ℕ → K[X] := monicAWDerivSeq r P k
  let g₁ := EuclideanDomain.gcd (awDeriv r (Q (n - 1))) (awAvg r (Q (n - 1)))
  have hcop : IsCoprime g₁ g₁ := by
    refine common_root_not_consecutive_of_threeTerm hr0 hr_pow
      (monicAWDerivSeq_at_zero hr0 hr_pow hP k) hCk hrec2 (n - 1) g₁ g₁
      (fun φ x hx ↦ ⟨eval₂_eq_zero_of_dvd φ (EuclideanDomain.gcd_dvd_left _ _) hx,
        eval₂_eq_zero_of_dvd φ (EuclideanDomain.gcd_dvd_right _ _) hx⟩)
      (fun φ x hx ↦ ?_)
    have hDq0 : (awDeriv r (monicAWDerivSeq r P k (n - 1))).eval₂ φ x = 0 :=
      eval₂_eq_zero_of_dvd φ (EuclideanDomain.gcd_dvd_left _ _) hx
    have hSq0 : (awAvg r (monicAWDerivSeq r P k (n - 1))).eval₂ φ x = 0 :=
      eval₂_eq_zero_of_dvd φ (EuclideanDomain.gcd_dvd_right _ _) hx
    have hP0 : (monicAWDerivSeq r P (k - 1) n).eval₂ φ x = 0 := by
      have e6 := congrArg (eval₂ φ x) (elim_eq_six hr0 hr_pow hP hrec1 hk hn hrec2)
      rw [awDeriv_second_eq P hk (m := n) (by omega),
        awAvg_awDeriv_eq P hk (m := n) (by omega)] at e6
      simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_zero, hDq0, hSq0, mul_zero, zero_add] at e6
      have hc0 : awGamma r k / awGamma r (n - 1) * elimETilde r k n * C_k (n - 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (div_ne_zero (awGamma_ne_zero_of_pow hr0 hr_pow hk)
          (awGamma_ne_zero_of_pow hr0 hr_pow (m := n - 1) (by omega)))
          (elimETilde_ne_zero hr0 hr_pow hk (n := n) (by omega))) (hCk (n - 1) (by omega))
      exact (mul_eq_zero.mp e6).resolve_left (by rw [← map_zero φ]; exact φ.injective.ne hc0)
    have hγn1 := awGamma_ne_zero_of_pow hr0 hr_pow (m := n + 1) (by omega)
    have hFγ : φ (elimF r C_rec C_k k n) * φ (awGamma r (n + 1)) ≠ 0 := mul_ne_zero
      (by rw [← map_zero φ]; exact φ.injective.ne hFn)
      (by rw [← map_zero φ]; exact φ.injective.ne hγn1)
    refine ⟨?_, ?_⟩
    · have e3b := congrArg (eval₂ φ x) (elim_eq_three_b hr0 hr_pow hP hrec1 hk hn hrec2)
      rw [awDeriv_second_eq P hk (m := n) (by omega), awAvg_awDeriv_eq P hk (m := n) (by omega),
        awDeriv_second_eq P hk (m := n + 1) (by omega), Nat.add_sub_cancel] at e3b
      simp only [eval₂_add, eval₂_mul, eval₂_C, hDq0, hSq0, mul_zero, add_zero] at e3b
      rw [show n - 1 + 1 = n by omega]
      exact (mul_eq_zero.mp (by linear_combination -e3b : φ (elimF r C_rec C_k k n) *
        φ (awGamma r (n + 1)) * (awDeriv r (monicAWDerivSeq r P k n)).eval₂ φ x = 0)).resolve_left
        hFγ
    · have e3 := congrArg (eval₂ φ x) (elim_eq_three hr0 hr_pow hP hrec1 hk hn hrec2)
      rw [awDeriv_second_eq P hk (m := n) (by omega), awAvg_awDeriv_eq P hk (m := n) (by omega),
        awAvg_awDeriv_eq P hk (m := n + 1) (by omega), Nat.add_sub_cancel] at e3
      simp only [eval₂_add, eval₂_mul, eval₂_C, hDq0, hSq0, hP0, mul_zero, add_zero] at e3
      rw [show n - 1 + 1 = n by omega]
      exact (mul_eq_zero.mp (by linear_combination -e3 : φ (elimF r C_rec C_k k n) *
        φ (awGamma r (n + 1)) * (awAvg r (monicAWDerivSeq r P k n)).eval₂ φ x = 0)).resolve_left
        hFγ
  rcases hcop with ⟨a, b, hab⟩
  have hu : g₁ * (a + b) = 1 := by linear_combination hab
  refine ⟨EuclideanDomain.gcdA (awDeriv r (Q (n - 1))) (awAvg r (Q (n - 1))) * (a + b),
    EuclideanDomain.gcdB (awDeriv r (Q (n - 1))) (awAvg r (Q (n - 1))) * (a + b), ?_⟩
  linear_combination hu -
    (a + b) * EuclideanDomain.gcd_eq_gcd_ab (awDeriv r (Q (n - 1))) (awAvg r (Q (n - 1)))

/-- For every `k ≥ 1` and `m ≥ 2`, the elimination polynomials `elimPolyF` and `elimPolyG` at index
`m` do not vanish simultaneously when `C_k` is nonzero for positive indices. -/
theorem elimPoly_not_both_zero {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    ¬ (elimPolyF r B C_rec B_k C_k k m = 0 ∧ elimPolyG r B C_rec B_k C_k k m = 0) := by
  intro ⟨hf0, hg0⟩
  have h6 := elim_eq_six hr0 hr_pow hP hrec1 hk hm hrec2
  rw [hf0, hg0, zero_mul, zero_mul, zero_add, zero_add] at h6
  exact (monic_monicAWDerivSeq hr0 hr_pow hP (k - 1) m).ne_zero ((mul_eq_zero.mp h6).resolve_left
    (by simpa using mul_ne_zero (mul_ne_zero (div_ne_zero (awGamma_ne_zero_of_pow hr0 hr_pow hk)
      (awGamma_ne_zero_of_pow hr0 hr_pow (by omega)))
      (elimETilde_ne_zero hr0 hr_pow hk (by omega))) (hCk (m - 1) (by omega))))

private lemma elimPoly_proportional_of_elimF_ne_zero {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 4 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) (hFn : elimF r C_rec C_k k n ≠ 0) :
    elimE r C_rec C_k k (n - 1) ≠ 0 ∧
      ∃ ρ : K, ρ ≠ 0 ∧
        elimPolyF r B C_rec B_k C_k k n = C ρ * elimPolyF r B C_rec B_k C_k k (n - 1) ∧
        elimPolyG r B C_rec B_k C_k k n = C ρ * elimPolyG r B C_rec B_k C_k k (n - 1) := by
  let Q : ℕ → K[X] := monicAWDerivSeq r P k
  have hγn := awGamma_ne_zero_of_pow hr0 hr_pow (show 1 ≤ n by omega)
  have hγnm1 := awGamma_ne_zero_of_pow hr0 hr_pow (show 1 ≤ n - 1 by omega)
  have hD_deg : (awDeriv r (Q (n - 1))).natDegree = n - 2 :=
    by rw [natDegree_awDeriv_monicAWDerivSeq hr0 hr_pow hP (by omega)]; omega
  have hS_deg : (awAvg r (Q (n - 1))).natDegree = n - 1 := by
    have hd := natDegree_monicAWDerivSeq hr0 hr_pow hP k (n - 1)
    rw [natDegree_awAvg (monic_monicAWDerivSeq hr0 hr_pow hP k (n - 1)).ne_zero
      (by rw [hd]; exact awDelta_ne_zero_of_pow hr0 hr_pow _), hd]
  have hcop : IsCoprime (awDeriv r (Q (n - 1))) (awAvg r (Q (n - 1))) :=
    isCoprime_awDeriv_awAvg_of_elimF_ne_zero hr0 hr_pow hP hrec1 hk (by omega) hrec2 hCk hFn
  let cn := awGamma r k / awGamma r (n - 1) * elimETilde r k n * C_k (n - 1)
  let dn := awGamma r k / awGamma r (n + 1) * elimE r C_rec C_k k (n - 1)
  have hcn_ne : cn ≠ 0 := mul_ne_zero (mul_ne_zero (div_ne_zero
    (awGamma_ne_zero_of_pow hr0 hr_pow hk) hγnm1) (elimETilde_ne_zero hr0 hr_pow hk (by omega)))
    (hCk (n - 1) (by omega))
  let pA := C dn * elimPolyF r B C_rec B_k C_k k n - C cn * elimPolyF r B C_rec B_k C_k k (n - 1)
  let pB := C dn * elimPolyG r B C_rec B_k C_k k n - C cn * elimPolyG r B C_rec B_k C_k k (n - 1)
  have hAB : pA * awDeriv r (Q (n - 1)) = -pB * awAvg r (Q (n - 1)) := by
    have h6 := elim_eq_six hr0 hr_pow hP hrec1 hk (show 2 ≤ n by omega) hrec2
    have h7 := elim_eq_seven hr0 hr_pow hP hrec1 hk (show 2 ≤ n - 1 by omega) hrec2
    rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at h7
    rw [awDeriv_second_eq P hk (m := n) (by omega),
      awAvg_awDeriv_eq P hk (m := n) (by omega)] at h6 h7
    have hcomb : C (awGamma r n) * (pA * awDeriv r (Q (n - 1)) + pB * awAvg r (Q (n - 1))) = 0 := by
      dsimp only [pA, pB, Q]; linear_combination C dn * h6 - C cn * h7
    exact by linear_combination (mul_eq_zero.mp hcomb).resolve_left (by simp [hγn])
  have hA_deg : pA.natDegree ≤ 2 := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_elimPolyF_le _ _ _ _ _ _ _))
    ((natDegree_C_mul_le _ _).trans (natDegree_elimPolyF_le _ _ _ _ _ _ _)))
  have hB_deg : pB.natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_elimPolyG_le _ _ _ _ _ _ _))
    ((natDegree_C_mul_le _ _).trans (natDegree_elimPolyG_le _ _ _ _ _ _ _)))
  have hA0 : pA = 0 := by_contra fun hne ↦ by
    have hle := natDegree_le_of_dvd (hcop.symm.dvd_of_dvd_mul_right ⟨-pB, by
      linear_combination hAB⟩) hne; rw [hS_deg] at hle; omega
  have hB0 : pB = 0 := by_contra fun hne ↦ by
    have hle := natDegree_le_of_dvd (hcop.dvd_of_dvd_mul_right ⟨-pA, by
      linear_combination hAB⟩) hne; rw [hD_deg] at hle; omega
  have hdn_ne : dn ≠ 0 := fun hdn0 ↦
    elimPoly_not_both_zero hr0 hr_pow hP hrec1 hk (show 2 ≤ n - 1 by omega) hrec2 hCk
      ⟨by simpa [pA, hdn0, hcn_ne] using hA0, by simpa [pB, hdn0, hcn_ne] using hB0⟩
  have hdiv : ∀ {p q : K[X]}, C dn * p - C cn * q = 0 → p = C (cn / dn) * q := fun {p q} h ↦ by
    rw [← one_mul p, ← map_one C, ← inv_mul_cancel₀ hdn_ne, map_mul, mul_assoc,
      sub_eq_zero.mp h, ← mul_assoc, ← map_mul, div_eq_inv_mul]
  exact ⟨fun h0 ↦ hdn_ne (by simp [dn, h0]), cn / dn, div_ne_zero hcn_ne hdn_ne, hdiv hA0, hdiv hB0⟩

private lemma elimPoly_proportional_of_elimF_eq_zero {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 4 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) (hFn : elimF r C_rec C_k k n = 0) :
    elimE r C_rec C_k k (n - 1) ≠ 0 ∧
      ∃ ρ : K, ρ ≠ 0 ∧
        elimPolyF r B C_rec B_k C_k k n = C ρ * elimPolyF r B C_rec B_k C_k k (n - 1) ∧
        elimPolyG r B C_rec B_k C_k k n = C ρ * elimPolyG r B C_rec B_k C_k k (n - 1) := by
  classical
  let Q : ℕ → K[X] := monicAWDerivSeq r P k
  have hr2 : r ^ 2 ≠ 1 := by simpa using hr_pow 1 le_rfl
  have hγn := awGamma_ne_zero_of_pow hr0 hr_pow (show 1 ≤ n by omega)
  have hγnm1 := awGamma_ne_zero_of_pow hr0 hr_pow (show 1 ≤ n - 1 by omega)
  have hγn1 := awGamma_ne_zero_of_pow hr0 hr_pow (show 1 ≤ n + 1 by omega)
  have hEt_n := elimETilde_ne_zero hr0 hr_pow hk (show 1 ≤ n by omega)
  have hEt_nm1 := elimETilde_ne_zero hr0 hr_pow hk (show 1 ≤ n - 1 by omega)
  have hD_deg : (awDeriv r (Q (n - 1))).natDegree = n - 2 := by
    rw [natDegree_awDeriv_monicAWDerivSeq hr0 hr_pow hP (by omega)]; omega
  have hD_ne : awDeriv r (Q (n - 1)) ≠ 0 := awDeriv_ne_zero
    (monic_monicAWDerivSeq hr0 hr_pow hP k (n - 1)).ne_zero
    (by rw [natDegree_monicAWDerivSeq hr0 hr_pow hP k (n - 1)]; omega)
    (by rw [natDegree_monicAWDerivSeq hr0 hr_pow hP k (n - 1)]; exact hγnm1)
  have h3a_prev := elim_eq_three_a hr0 hr_pow hP hrec1 hk (show 1 ≤ n - 1 by omega) hrec2
  rw [show n - 1 + 1 = n by omega, hFn, map_zero, zero_mul] at h3a_prev
  rw [awDeriv_second_eq P hk (m := n) (by omega),
    awAvg_awDeriv_eq P hk (m := n) (by omega)] at h3a_prev
  have hrel_prev : elimDTilde r B B_k k (n - 1) * awDeriv r (Q (n - 1)) =
      C (elimETilde r k (n - 1)) * awAvg r (Q (n - 1)) :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h3a_prev :
      C (awGamma r n) * (elimDTilde r B B_k k (n - 1) * awDeriv r (Q (n - 1)) -
        C (elimETilde r k (n - 1)) * awAvg r (Q (n - 1))) = 0)).resolve_left (by simp [hγn]))
  have hdvd_scale : ∀ {a : K} {p q : K[X]}, a ≠ 0 → C a * p = q * awDeriv r (Q (n - 1)) →
      awDeriv r (Q (n - 1)) ∣ p := fun {a p q} ha hpq ↦ ⟨C a⁻¹ * q, by
    rw [← one_mul p, ← map_one C, ← inv_mul_cancel₀ ha, map_mul, mul_assoc, hpq]; ring⟩
  have hD_dvd_S : awDeriv r (Q (n - 1)) ∣ awAvg r (Q (n - 1)) :=
    hdvd_scale hEt_nm1 hrel_prev.symm
  have hdvd1 : awDeriv r (Q (n - 1)) ∣
      elimDTilde r B B_k k n * awDeriv r (Q n) - C (elimETilde r k n) * awAvg r (Q n) := by
    have h3a_n := elim_eq_three_a hr0 hr_pow hP hrec1 hk (show 1 ≤ n by omega) hrec2
    rw [awDeriv_second_eq P hk (m := n + 1) (by omega),
      awAvg_awDeriv_eq P hk (m := n + 1) (by omega),
      awDeriv_second_eq P hk (m := n) (by omega), Nat.add_sub_cancel] at h3a_n
    exact hdvd_scale (q := C (elimF r C_rec C_k k (n + 1)) * C (awGamma r n)) hγn1
      (by linear_combination h3a_n)
  have hdvd2 : awDeriv r (Q (n - 1)) ∣ elimD r B C_rec B_k C_k k (n - 1) * awDeriv r (Q (n - 2)) +
      C (elimE r C_rec C_k k (n - 1)) * awAvg r (Q (n - 2)) := by
    have h3b_p := elim_eq_three_b hr0 hr_pow hP hrec1 hk (show 2 ≤ n - 1 by omega) hrec2
    rw [show n - 1 + 1 = n by omega, awDeriv_second_eq P hk (m := n - 1) (by omega),
      awAvg_awDeriv_eq P hk (m := n - 1) (by omega), awDeriv_second_eq P hk (m := n) (by omega),
      show n - 1 - 1 = n - 2 by omega] at h3b_p
    exact hdvd_scale (q := C (elimF r C_rec C_k k (n - 1)) * C (awGamma r n)) hγnm1
      (by linear_combination h3b_p)
  have hrec_Q : X * Q (n - 1) =
      Q n + C (B_k (n - 1)) * Q (n - 1) + C (C_k (n - 1)) * Q (n - 2) := by
    have h := hrec2 (n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at h
  have hdvd_recD : awDeriv r (Q (n - 1)) ∣
      awDeriv r (Q n) + C (C_k (n - 1)) * awDeriv r (Q (n - 2)) := by
    have hD := congrArg (awDeriv r) hrec_Q
    simp only [awDeriv_X_mul hr0 hr2, map_add, awDeriv_C_mul] at hD
    rw [show awDeriv r (Q n) + C (C_k (n - 1)) * awDeriv r (Q (n - 2)) = awAvg r (Q (n - 1)) +
        (C (awAlpha r) * X - C (B_k (n - 1))) * awDeriv r (Q (n - 1)) by linear_combination -hD]
    exact dvd_add hD_dvd_S (dvd_mul_left _ _)
  have hdvd_recS : awDeriv r (Q (n - 1)) ∣
      awAvg r (Q n) + C (C_k (n - 1)) * awAvg r (Q (n - 2)) := by
    have hS := congrArg (awAvg r) hrec_Q
    simp only [awAvg_X_mul hr0 hr2, map_add, awAvg_C_mul] at hS
    rw [show awAvg r (Q n) + C (C_k (n - 1)) * awAvg r (Q (n - 2)) =
        awU2 r * awDeriv r (Q (n - 1)) +
        (C (awAlpha r) * X - C (B_k (n - 1))) * awAvg r (Q (n - 1)) by linear_combination -hS]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hD_dvd_S _)
  have hdvd4 : awDeriv r (Q (n - 1)) ∣ elimDTilde r B B_k k n * awDeriv r (Q (n - 2)) -
      C (elimETilde r k n) * awAvg r (Q (n - 2)) := by
    rcases dvd_sub (dvd_sub (dvd_mul_of_dvd_right hdvd_recD (elimDTilde r B B_k k n))
        (dvd_mul_of_dvd_right hdvd_recS (C (elimETilde r k n)))) hdvd1 with ⟨w, hw⟩
    exact hdvd_scale (q := w) (hCk (n - 1) (by omega)) (by rw [mul_comm w, ← hw]; ring)
  let H := C (elimETilde r k n) * elimD r B C_rec B_k C_k k (n - 1) +
    C (elimE r C_rec C_k k (n - 1)) * elimDTilde r B B_k k n
  let g2 := EuclideanDomain.gcd (awDeriv r (Q (n - 2))) (awAvg r (Q (n - 2)))
  have hcop_g2 : IsCoprime (awDeriv r (Q (n - 1))) g2 :=
    (common_root_not_consecutive_of_threeTerm hr0 hr_pow (monicAWDerivSeq_at_zero hr0 hr_pow hP k)
      hCk hrec2 (n - 2) g2 (awDeriv r (Q (n - 1)))
      (fun φ x hx ↦ ⟨eval₂_eq_zero_of_dvd φ (EuclideanDomain.gcd_dvd_left _ _) hx,
        eval₂_eq_zero_of_dvd φ (EuclideanDomain.gcd_dvd_right _ _) hx⟩)
      (fun φ x hx ↦ by
        rw [show n - 2 + 1 = n - 1 by omega]
        exact ⟨hx, eval₂_eq_zero_of_dvd φ hD_dvd_S hx⟩)).symm
  have hdvd_Hg2 : awDeriv r (Q (n - 1)) ∣ H * g2 := by
    have hHD : awDeriv r (Q (n - 1)) ∣ H * awDeriv r (Q (n - 2)) := by
      rw [show H * awDeriv r (Q (n - 2)) =
          C (elimETilde r k n) * (elimD r B C_rec B_k C_k k (n - 1) * awDeriv r (Q (n - 2)) +
              C (elimE r C_rec C_k k (n - 1)) * awAvg r (Q (n - 2))) +
            C (elimE r C_rec C_k k (n - 1)) * (elimDTilde r B B_k k n * awDeriv r (Q (n - 2)) -
              C (elimETilde r k n) * awAvg r (Q (n - 2))) by simp only [H]; ring]
      exact dvd_add (dvd_mul_of_dvd_right hdvd2 _) (dvd_mul_of_dvd_right hdvd4 _)
    have hHS : awDeriv r (Q (n - 1)) ∣ H * awAvg r (Q (n - 2)) := by
      rw [show H * awAvg r (Q (n - 2)) =
          elimDTilde r B B_k k n * (elimD r B C_rec B_k C_k k (n - 1) * awDeriv r (Q (n - 2)) +
              C (elimE r C_rec C_k k (n - 1)) * awAvg r (Q (n - 2))) -
            elimD r B C_rec B_k C_k k (n - 1) * (elimDTilde r B B_k k n * awDeriv r (Q (n - 2)) -
              C (elimETilde r k n) * awAvg r (Q (n - 2))) by simp only [H]; ring]
      exact dvd_sub (dvd_mul_of_dvd_right hdvd2 _) (dvd_mul_of_dvd_right hdvd4 _)
    have hbez := congrArg (H * ·)
      (EuclideanDomain.gcd_eq_gcd_ab (awDeriv r (Q (n - 2))) (awAvg r (Q (n - 2))))
    change H * g2 = _ at hbez; rw [hbez, mul_add, ← mul_assoc, ← mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_left hHD _) (dvd_mul_of_dvd_left hHS _)
  have hH_deg : H.natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_elimD_le _ _ _ _ _ _ _))
    ((natDegree_C_mul_le _ _).trans (natDegree_elimDTilde_le _ _ _ _ _)))
  have hH0 : H = 0 := by_contra fun hne ↦ by
    have hle := natDegree_le_of_dvd (hcop_g2.dvd_of_dvd_mul_right hdvd_Hg2) hne
    rw [hD_deg] at hle; omega
  have hDn_rel : C (elimETilde r k (n - 1)) * elimD r B C_rec B_k C_k k n +
      C (elimE r C_rec C_k k n) * elimDTilde r B B_k k (n - 1) = 0 := by
    have h3b_n := elim_eq_three_b hr0 hr_pow hP hrec1 hk (show 2 ≤ n by omega) hrec2
    rw [hFn, map_zero, zero_mul, awDeriv_second_eq P hk (m := n) (by omega),
      awAvg_awDeriv_eq P hk (m := n) (by omega)] at h3b_n
    have h0 : C (awGamma r n) * (elimD r B C_rec B_k C_k k n * awDeriv r (Q (n - 1)) +
        C (elimE r C_rec C_k k n) * awAvg r (Q (n - 1))) = 0 := by linear_combination h3b_n
    have h1 := (mul_eq_zero.mp h0).resolve_left (by simp [hγn])
    have h3 : (C (elimETilde r k (n - 1)) * elimD r B C_rec B_k C_k k n +
        C (elimE r C_rec C_k k n) * elimDTilde r B B_k k (n - 1)) * awDeriv r (Q (n - 1)) = 0 := by
      linear_combination C (elimETilde r k (n - 1)) * h1 + C (elimE r C_rec C_k k n) * hrel_prev
    exact (mul_eq_zero.mp h3).resolve_right hD_ne
  have hD_solve : ∀ {a b : K} {p q : K[X]}, a ≠ 0 → C a * p + C b * q = 0 → p = -C (b / a) * q :=
    fun {a b p q} ha hpq ↦ by
      rw [← one_mul p, ← map_one C, ← inv_mul_cancel₀ ha, map_mul, mul_assoc,
        show C a * p = -C b * q by linear_combination hpq, div_eq_inv_mul, map_mul]; ring
  have hD_n_eq := hD_solve hEt_nm1 hDn_rel
  have hD_nm1_eq := hD_solve hEt_n hH0
  have hEn_ne : elimE r C_rec C_k k n ≠ 0 := fun h0 ↦ elimPoly_not_both_zero hr0 hr_pow hP hrec1 hk
    (show 2 ≤ n by omega) hrec2 hCk
    ⟨by rw [elimPolyF_def, hD_n_eq, h0, hFn]; simp, by rw [elimPolyG_def, hD_n_eq, h0]; simp⟩
  have hEnm1_ne : elimE r C_rec C_k k (n - 1) ≠ 0 := fun h0 ↦ elimPoly_not_both_zero hr0 hr_pow hP
    hrec1 hk (show 2 ≤ n - 1 by omega) hrec2 hCk
    ⟨by rw [elimPolyF_def, hD_nm1_eq, h0, show n - 1 + 1 = n by omega, hFn]; simp,
     by rw [elimPolyG_def, hD_nm1_eq, h0]; simp⟩
  let ρ := (elimE r C_rec C_k k n * elimETilde r k n) /
    (elimE r C_rec C_k k (n - 1) * elimETilde r k (n - 1))
  have hρ_ne : ρ ≠ 0 := div_ne_zero (mul_ne_zero hEn_ne hEt_n) (mul_ne_zero hEnm1_ne hEt_nm1)
  refine ⟨hEnm1_ne, ρ, hρ_ne, ?_, ?_⟩
  · have hC1 : elimE r C_rec C_k k n * elimETilde r k n =
        ρ * (elimE r C_rec C_k k (n - 1) * elimETilde r k (n - 1)) := by
      simp only [ρ]; field_simp [hEnm1_ne, hEt_nm1]
    have hC2 : elimE r C_rec C_k k n / elimETilde r k (n - 1) =
        ρ * (elimE r C_rec C_k k (n - 1) / elimETilde r k n) := by
      simp only [ρ]; field_simp [hEnm1_ne, hEt_nm1, hEt_n]
    rw [elimPolyF_def, elimPolyF_def, show n - 1 + 1 = n by omega, hFn, zero_mul, mul_zero,
      map_zero, add_zero, add_zero, hD_n_eq, hD_nm1_eq, hC1, hC2]
    simp only [map_mul]; ring
  · have hC1 : elimETilde r k n * (elimE r C_rec C_k k n / elimETilde r k (n - 1)) =
        ρ * elimE r C_rec C_k k (n - 1) := by simp only [ρ]; field_simp [hEnm1_ne, hEt_nm1]
    have hC2 : elimE r C_rec C_k k n =
        ρ * (elimETilde r k (n - 1) * (elimE r C_rec C_k k (n - 1) / elimETilde r k n)) := by
      simp only [ρ]; field_simp [hEnm1_ne, hEt_nm1, hEt_n]
    rw [elimPolyG_def, elimPolyG_def, hD_n_eq, hD_nm1_eq]
    simp only [mul_neg, neg_mul]
    rw [← mul_assoc (C (elimETilde r k n)), ← map_mul, hC1, hC2]
    simp only [map_mul]; ring

private lemma elimPoly_proportional_step {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 4 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    elimE r C_rec C_k k (n - 1) ≠ 0 ∧
      ∃ ρ : K, ρ ≠ 0 ∧
        elimPolyF r B C_rec B_k C_k k n = C ρ * elimPolyF r B C_rec B_k C_k k (n - 1) ∧
        elimPolyG r B C_rec B_k C_k k n = C ρ * elimPolyG r B C_rec B_k C_k k (n - 1) := by
  classical
  by_cases hFn : elimF r C_rec C_k k n ≠ 0
  · exact elimPoly_proportional_of_elimF_ne_zero hr0 hr_pow hP hrec1 hk hn hrec2 hCk hFn
  · push Not at hFn
    exact elimPoly_proportional_of_elimF_eq_zero hr0 hr_pow hP hrec1 hk hn hrec2 hCk hFn

/-- Unconditional proportionality of `(elimPolyF, elimPolyG)` at every index `n ≥ 3` to index `3`
with a nonzero scalar multiplier `ρ : K`. -/
theorem elimPoly_proportional_forall {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k : ℕ} (hk : 1 ≤ k)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    ∀ n, 3 ≤ n → ∃ ρ : K, ρ ≠ 0 ∧
      elimPolyF r B C_rec B_k C_k k n = C ρ * elimPolyF r B C_rec B_k C_k k 3 ∧
      elimPolyG r B C_rec B_k C_k k n = C ρ * elimPolyG r B C_rec B_k C_k k 3 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, one_ne_zero, by simp, by simp⟩
  | succ m hm ih =>
    rcases ih with ⟨ρ₁, hρ₁, hf₁, hg₁⟩
    obtain ⟨_, ρ₂, hρ₂, hf₂, hg₂⟩ := elimPoly_proportional_step hr0 hr_pow hP hrec1 hk
      (show 4 ≤ m + 1 by omega) hrec2 hCk
    rw [Nat.add_sub_cancel] at hf₂ hg₂
    exact ⟨ρ₂ * ρ₁, mul_ne_zero hρ₂ hρ₁, by rw [hf₂, hf₁, ← mul_assoc, ← map_mul],
      by rw [hg₂, hg₁, ← mul_assoc, ← map_mul]⟩

private lemma half_sub_mul_awGamma_add_awDelta {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (m : ℕ) :
    (r - r⁻¹) / 2 * awGamma r m + awDelta r m = r ^ m := by
  rw [awGamma_def, awDelta_def]; field_simp [r_sub_inv_ne_zero hr0 hr2]; ring

private lemma awDelta_sub_half_sub_mul_awGamma {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (m : ℕ) :
    awDelta r m - (r - r⁻¹) / 2 * awGamma r m = r⁻¹ ^ m := by
  rw [awGamma_def, awDelta_def]; field_simp [r_sub_inv_ne_zero hr0 hr2]; ring

/-- Closed-form linear combinations of the degree-`2` coefficient of `elimPolyF` and degree-`1`
coefficient of `elimPolyG` at index `n ≥ 2` in terms of `C_k (n - 1)` and `elimF`. -/
theorem elimPoly_leading_identities {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) (B C_rec B_k C_k : ℕ → K)
    {k n : ℕ} (hn : 2 ≤ n) :
    let a2 := (elimPolyF r B C_rec B_k C_k k n).coeff 2
    let b1 := (elimPolyG r B C_rec B_k C_k k n).coeff 1
    let Ap := a2 / (r - r⁻¹) + b1 / 2
    let Am := -a2 / (r - r⁻¹) + b1 / 2
    r ^ (n - 1) * Ap + r⁻¹ ^ (n - 1) * Am =
      -(awGamma r k * elimETilde r k n / awGamma r n) * (C_k (n - 1) / awGamma r (n - 1)) ∧
    r ^ (2 * n - 1) * Ap + r⁻¹ ^ (2 * n - 1) * Am =
      -(awGamma r (n + 1) * elimETilde r k n / awGamma r n) * elimF r C_rec C_k k n := by
  have hr2 : r ^ 2 ≠ 1 := by simpa using hr_pow 1 le_rfl
  have hsub := r_sub_inv_ne_zero hr0 hr2
  have hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0 := fun _ hm ↦ awGamma_ne_zero_of_pow hr0 hr_pow hm
  have hγn := hγ n (by omega); have hγn1 := hγ (n + 1) (by omega)
  have hγn2 := hγ (n + 2) (by omega)
  set U := C_k (n - 1) / awGamma r (n - 1)
  set V := C_rec (n + k - 1) / awGamma r (n + k - 1)
  set d1 := awDelta r (k + 1) * U - awAlpha r * V
  set dt1 := awDelta r n * awGamma r k / (awGamma r (n + 1) * awGamma r (n + 2))
  set En := elimE r C_rec C_k k n
  set Etn := elimETilde r k n
  have ha2 : (elimPolyF r B C_rec B_k C_k k n).coeff 2 =
      En * Etn * (awAlpha r ^ 2 - 1) - d1 * dt1 := by
    have hmul2 : ∀ a b c d : K, ((C a * X + C b) * (C c * X + C d)).coeff 2 = a * c :=
      fun a b c d ↦ by
        rw [show (C a * X + C b) * (C c * X + C d) = C (a * c) * X ^ 2 + C (a * d + b * c) * X +
          C (b * d) by simp only [map_add, map_mul]; ring, coeff_add, coeff_add, coeff_C_mul,
          coeff_X_pow_self, coeff_C_mul, coeff_X, coeff_C]; simp
    have hU2_2 : (C (awAlpha r ^ 2 - 1) * (X ^ 2 - 1 : K[X])).coeff 2 = awAlpha r ^ 2 - 1 := by
      rw [mul_sub, mul_one, coeff_sub, coeff_C_mul, coeff_X_pow_self, coeff_C]; simp
    have hC2 : (C (elimF r C_rec C_k k n * elimF r C_rec C_k k (n + 1)) : K[X]).coeff 2 = 0 := by
      simp
    rw [elimPolyF_def, elimD_def, elimDTilde_def, awU2_def, coeff_add, coeff_sub, coeff_C_mul,
      hU2_2, hmul2, hC2]
    simp only [En, elimE_def, d1, dt1, Etn, elimETilde_def, U, V]; ring
  have hb1 : (elimPolyG r B C_rec B_k C_k k n).coeff 1 = Etn * d1 - En * dt1 := by
    rw [elimPolyG_def, elimD_def, elimDTilde_def]
    simp only [coeff_sub, coeff_C_mul, coeff_add, coeff_mul_X, coeff_C,
      show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, add_zero, Etn, En, elimE_def, d1, dt1, U, V]; ring
  have hdt1 : dt1 = (awDelta r n / awGamma r n) * Etn := by
    simp only [dt1, Etn, elimETilde_def]; field_simp [hγn, hγn1, hγn2]
  have hEn_val : En = awGamma r (k + 1) * U - V := by simp only [En, elimE_def, U, V]; ring
  have hrin : r⁻¹ ^ n * r = r⁻¹ ^ (n - 1) := by
    rw [← mul_pow_sub_one (by omega) r⁻¹, mul_comm r⁻¹ _, mul_assoc, inv_mul_cancel₀ hr0, mul_one]
  have hrn : r ^ n * r⁻¹ = r ^ (n - 1) := by
    rw [← mul_pow_sub_one (by omega) r, mul_comm r _, mul_assoc, mul_inv_cancel₀ hr0, mul_one]
  have hAp : (En * Etn * (awAlpha r ^ 2 - 1) - d1 * dt1) / (r - r⁻¹) +
      (Etn * d1 - En * dt1) / 2 =
      Etn / (awGamma r n * (r - r⁻¹)) * r⁻¹ ^ (n - 1) * (-r ^ k * U + V) := by
    have hR : r⁻¹ ^ (n - 1) * (-r ^ k * U + V) =
        -(awDelta r n - (r - r⁻¹) / 2 * awGamma r n) *
            ((r - r⁻¹) / 2 * awGamma r (k + 1) + awDelta r (k + 1)) * U +
          (awDelta r n - (r - r⁻¹) / 2 * awGamma r n) * r * V := by
      rw [awDelta_sub_half_sub_mul_awGamma hr0 hr2 n,
        half_sub_mul_awGamma_add_awDelta hr0 hr2 (k + 1), pow_succ r k, ← hrin]; ring
    apply mul_left_cancel₀ (mul_ne_zero hγn hsub)
    dsimp only [d1]; rw [mul_assoc _ _ (-r ^ k * U + V), hR, hdt1,
      awAlpha_sq_sub_one hr0, hEn_val, awAlpha_def]
    field_simp [hsub, hγn]; ring
  have hAm : -(En * Etn * (awAlpha r ^ 2 - 1) - d1 * dt1) / (r - r⁻¹) +
      (Etn * d1 - En * dt1) / 2 =
      Etn / (awGamma r n * (r - r⁻¹)) * r ^ (n - 1) * (r⁻¹ ^ k * U - V) := by
    have hR : r ^ (n - 1) * (r⁻¹ ^ k * U - V) =
        ((r - r⁻¹) / 2 * awGamma r n + awDelta r n) *
            (awDelta r (k + 1) - (r - r⁻¹) / 2 * awGamma r (k + 1)) * U -
          ((r - r⁻¹) / 2 * awGamma r n + awDelta r n) * r⁻¹ * V := by
      rw [half_sub_mul_awGamma_add_awDelta hr0 hr2 n,
        awDelta_sub_half_sub_mul_awGamma hr0 hr2 (k + 1), pow_succ r⁻¹ k, ← hrn]; ring
    apply mul_left_cancel₀ (mul_ne_zero hγn hsub)
    dsimp only [d1]; rw [mul_assoc _ _ (r⁻¹ ^ k * U - V), hR, hdt1,
      awAlpha_sq_sub_one hr0, hEn_val, awAlpha_def]
    field_simp [hsub, hγn]; ring
  dsimp only; rw [ha2, hb1, hAp, hAm]
  have h1 : r ^ (n - 1) * r⁻¹ ^ (n - 1) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr0, one_pow]
  have h2 : r⁻¹ ^ (n - 1) * r ^ (n - 1) = 1 := by rw [mul_comm, h1]
  constructor
  · rw [awGamma_def r k]; field_simp [hsub, hγn]
    linear_combination (Etn * (-r ^ k * U + V)) * h1 + (Etn * (r⁻¹ ^ k * U - V)) * h2
  · rw [show 2 * n - 1 = (n - 1) + n by omega, pow_add, pow_add, elimF_def,
      awGamma_def r (n + k), pow_add, pow_add]
    have hF_rw : (r ^ n * r ^ k - r⁻¹ ^ n * r⁻¹ ^ k) / (r - r⁻¹) /
          (awGamma r (n + 1) * awGamma r (n - 1)) * C_k (n - 1) -
        awGamma r n / (awGamma r (n + 1) * awGamma r (n + k - 1)) * C_rec (n + k - 1) =
        (r ^ n * r ^ k - r⁻¹ ^ n * r⁻¹ ^ k) / (r - r⁻¹) / awGamma r (n + 1) * U -
          awGamma r n / awGamma r (n + 1) * V := by simp only [U, V]; ring
    have h_lhs :
        r ^ (n - 1) * r ^ n *
            (Etn / (awGamma r n * (r - r⁻¹)) * r⁻¹ ^ (n - 1) * (-r ^ k * U + V)) +
          r⁻¹ ^ (n - 1) * r⁻¹ ^ n *
            (Etn / (awGamma r n * (r - r⁻¹)) * r ^ (n - 1) * (r⁻¹ ^ k * U - V)) =
          Etn / (awGamma r n * (r - r⁻¹)) *
            (r ^ n * (-r ^ k * U + V) + r⁻¹ ^ n * (r⁻¹ ^ k * U - V)) := by
      linear_combination (r ^ n * Etn / (awGamma r n * (r - r⁻¹)) * (-r ^ k * U + V)) * h1 +
        (r⁻¹ ^ n * Etn / (awGamma r n * (r - r⁻¹)) * (r⁻¹ ^ k * U - V)) * h2
    rw [hF_rw, h_lhs, awGamma_def r n]
    have hγn' : (r ^ n - r⁻¹ ^ n) / (r - r⁻¹) ≠ 0 := by rwa [← awGamma_def]
    field_simp [hsub, hγn', hγn1]; ring

/-- Unconditional nonvanishing of `elimF r C_rec C_k k n` for every `k ≥ 1` and `n ≥ 3`. -/
theorem elimF_ne_zero_of_threeTerm {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    elimF r C_rec C_k k n ≠ 0 := by
  intro hFn0
  obtain ⟨ρ₁, hρ₁, hf₁, hg₁⟩ :=
    elimPoly_proportional_forall hr0 hr_pow hP hrec1 hk hrec2 hCk n hn
  obtain ⟨ρ₂, hρ₂, hf₂, hg₂⟩ :=
    elimPoly_proportional_forall hr0 hr_pow hP hrec1 hk hrec2 hCk (2 * n) (by omega)
  have hF_id :=
    (elimPoly_leading_identities hr0 hr_pow B C_rec B_k C_k (k := k) (by omega : 2 ≤ n)).2
  rw [hFn0, mul_zero] at hF_id
  have hu_id :=
    (elimPoly_leading_identities hr0 hr_pow B C_rec B_k C_k (k := k) (by omega : 2 ≤ 2 * n)).1
  rw [show elimPolyF r B C_rec B_k C_k k (2 * n) = C (ρ₂ / ρ₁) * elimPolyF r B C_rec B_k C_k k n by
      rw [hf₂, hf₁, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hρ₁],
    show elimPolyG r B C_rec B_k C_k k (2 * n) = C (ρ₂ / ρ₁) * elimPolyG r B C_rec B_k C_k k n by
      rw [hg₂, hg₁, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hρ₁],
    coeff_C_mul, coeff_C_mul] at hu_id
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero
    (mul_ne_zero (awGamma_ne_zero_of_pow hr0 hr_pow hk)
      (elimETilde_ne_zero hr0 hr_pow hk (n := 2 * n) (by omega)))
    (awGamma_ne_zero_of_pow hr0 hr_pow (m := 2 * n) (by omega))))
    (div_ne_zero (hCk (2 * n - 1) (by omega))
      (awGamma_ne_zero_of_pow hr0 hr_pow (m := 2 * n - 1) (by omega)))
    (by linear_combination -hu_id + (ρ₂ / ρ₁) * hF_id)

/-- Unconditional nonvanishing of `elimE r C_rec C_k k n` for every `k ≥ 1` and `n ≥ 3`. -/
theorem elimE_ne_zero_of_threeTerm {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    elimE r C_rec C_k k n ≠ 0 := by
  simpa [Nat.add_sub_cancel] using
    (elimPoly_proportional_step hr0 hr_pow hP hrec1 hk (show 4 ≤ n + 1 by omega) hrec2 hCk).1

/-- Unconditional coprimality of `D_q P_{n-1}^{[k]}` and `S_q P_{n-1}^{[k]}` for all `k ≥ 1` and
`n ≥ 3`. -/
theorem isCoprime_awDeriv_awAvg_monicAWDerivSeq {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    IsCoprime (awDeriv r (monicAWDerivSeq r P k (n - 1)))
      (awAvg r (monicAWDerivSeq r P k (n - 1))) :=
  isCoprime_awDeriv_awAvg_of_elimF_ne_zero hr0 hr_pow hP hrec1 hk (by omega) hrec2 hCk
    (elimF_ne_zero_of_threeTerm hr0 hr_pow hP hrec1 hk hn hrec2 hCk)

/-- If `(P_n)` and `(P_n^{[k]})` (`k ≥ 1`) are monic polynomial sequences satisfying three-term
recurrences with nonzero off-diagonal coefficients `C_k m ≠ 0` (`m ≥ 1`) over any field `K` of
characteristic zero with `r ≠ 0` and `(r ^ 2) ^ m ≠ 1` (`m ≥ 1`), then there exist fixed
polynomials `f, g : K[X]` of degrees at most `2` and `1` respectively, not simultaneously zero, and
scalars `lam : ℕ → K`, such that for every `n ≥ 3`, `lam n ≠ 0` and
`f * D_q^2 P_n^{[k-1]} + g * S_q D_q P_n^{[k-1]} + C (lam n) * P_n^{[k-1]} = 0`. -/
theorem exists_secondOrder_eq_of_threeTerm {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {P : ℕ → K[X]} {B C_rec B_k C_k : ℕ → K}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec1 : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    {k : ℕ} (hk : 1 ≤ k)
    (hrec2 : ∀ m, 1 ≤ m →
      X * monicAWDerivSeq r P k m =
        monicAWDerivSeq r P k (m + 1) + C (B_k m) * monicAWDerivSeq r P k m +
          C (C_k m) * monicAWDerivSeq r P k (m - 1))
    (hCk : ∀ m, 1 ≤ m → C_k m ≠ 0) :
    ∃ (f g : K[X]) (lam : ℕ → K),
      f.natDegree ≤ 2 ∧
      g.natDegree ≤ 1 ∧
      (f ≠ 0 ∨ g ≠ 0) ∧
      ∀ n, 3 ≤ n →
        lam n ≠ 0 ∧
        f * awDeriv r (awDeriv r (monicAWDerivSeq r P (k - 1) n)) +
          g * awAvg r (awDeriv r (monicAWDerivSeq r P (k - 1) n)) +
          C (lam n) * monicAWDerivSeq r P (k - 1) n = 0 := by
  classical
  have hprop := elimPoly_proportional_forall hr0 hr_pow hP hrec1 hk hrec2 hCk
  let f := elimPolyF r B C_rec B_k C_k k 3
  let g := elimPolyG r B C_rec B_k C_k k 3
  let ρ : ℕ → K := fun n ↦ if h : 3 ≤ n then (hprop n h).choose else 1
  let lam : ℕ → K := fun n ↦
    (awGamma r k / awGamma r (n - 1) * elimETilde r k n * C_k (n - 1)) / ρ n
  have hfg_ne : f ≠ 0 ∨ g ≠ 0 := or_iff_not_and_not.mpr (by
    simpa only [not_not] using elimPoly_not_both_zero hr0 hr_pow hP hrec1 hk
      (show 2 ≤ 3 by omega) hrec2 hCk)
  refine ⟨f, g, lam, natDegree_elimPolyF_le _ _ _ _ _ _ _, natDegree_elimPolyG_le _ _ _ _ _ _ _,
    hfg_ne, fun n hn ↦ ?_⟩
  have hspec := (hprop n hn).choose_spec
  have hρ_eq : ρ n = (hprop n hn).choose := dite_eq_left hn
  have hρ_ne : ρ n ≠ 0 := hρ_eq ▸ hspec.1
  refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (awGamma_ne_zero_of_pow hr0 hr_pow hk)
    (awGamma_ne_zero_of_pow hr0 hr_pow (by omega))) (elimETilde_ne_zero hr0 hr_pow hk (by omega)))
    (hCk (n - 1) (by omega))) hρ_ne, ?_⟩
  have h6 := elim_eq_six hr0 hr_pow hP hrec1 hk (show 2 ≤ n by omega) hrec2
  have hfn : elimPolyF r B C_rec B_k C_k k n = C (ρ n) * f := hρ_eq ▸ hspec.2.1
  have hgn : elimPolyG r B C_rec B_k C_k k n = C (ρ n) * g := hρ_eq ▸ hspec.2.2
  rw [hfn, hgn] at h6
  have hClam : C (ρ n) * C (lam n) = C (awGamma r k / awGamma r (n - 1) * elimETilde r k n *
      C_k (n - 1)) := by rw [← map_mul]; congr 1; simp only [lam]; exact mul_div_cancel₀ _ hρ_ne
  exact (mul_eq_zero.mp (by linear_combination h6 + hClam * monicAWDerivSeq r P (k - 1) n :
    C (ρ n) * (f * awDeriv r (awDeriv r (monicAWDerivSeq r P (k - 1) n)) +
      g * awAvg r (awDeriv r (monicAWDerivSeq r P (k - 1) n)) +
      C (lam n) * monicAWDerivSeq r P (k - 1) n) = 0)).resolve_left (by simp [hρ_ne])

end MainElimination

end Papers.arxiv_2202_02637
