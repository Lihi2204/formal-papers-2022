module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kyle Hammer, Kevin McGown, and Skip Moses, "Euclidean rings of $S$-integers in complex quadratic
fields", arXiv:2203.15223 (v1), https://arxiv.org/abs/2203.15223. Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2203_15223.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Prime Obstructions to $S$-Norm-Euclideanity

Formalization of the obstruction ("only if") direction of the single-prime $S$-norm-Euclidean
classification for complex quadratic fields $K = \mathbb{Q}(\sqrt{-d})$ with $S = \{p\}$,
following Section 4 of Hammer, McGown, and Moses (`arXiv:2203.15223v1`).

## Main declarations

- `not_isSNormEuclidean_singleton_odd_of_neg_mod_four_ne_one`: for squarefree
  $d \ge 3$ with $-d \not\equiv 1 \pmod{4}$ and odd prime $p$ with $(-d / p) \neq 1$, $K$ is not
  $\{p\}$-norm-Euclidean.
- `not_isSNormEuclidean_singleton_odd_of_neg_mod_four_eq_one`: for squarefree
  $d \ge 15$ with $-d \equiv 1 \pmod{4}$ and odd prime $p$ with $(-d / p) \neq 1$ and
  $(d, p) \notin \{(15, 3), (15, 5), (35, 5), (35, 7)\}$, $K$ is not $\{p\}$-norm-Euclidean.
- `mem_list_of_isSNormEuclidean_singleton_ge_eleven`,
  `mem_list_of_isSNormEuclidean_singleton_three`,
  `mem_list_of_isSNormEuclidean_singleton_five`,
  `mem_list_of_isSNormEuclidean_singleton_seven`: finite candidate lists for
  squarefree $d > 0$ when $K$ is $\{p\}$-norm-Euclidean with $p \ge 11$ or $p \in \{3, 5, 7\}$
  and $(-d / p) \neq 1$.
- `not_isSNormEuclidean_two_of_neg_mod_four_ne_one_ge_seventeen`,
  `not_isSNormEuclidean_fourteen_two`,
  `not_isSNormEuclidean_two_of_neg_mod_four_eq_one_ge_thirtyFive`,
  `not_isSNormEuclidean_thirteen_two`: obstructions for $S = \{2\}$ when
  $-d \not\equiv 1 \pmod{8}$.
- `mem_list_of_isSNormEuclidean_singleton_two`: finite candidate list
  $d \in \{1, 2, 3, 5, 6, 10, 11, 19\}$ for squarefree $d > 0$ with $-d \not\equiv 1 \pmod{8}$
  when $K$ is $\{2\}$-norm-Euclidean.

## Source correspondence

- `S_Euclidean_paper_arxiv.tex` (`arXiv:2203.15223v1`):
  - , :
    `not_isSNormEuclidean_singleton_odd_of_neg_mod_four_ne_one`,
    `not_isSNormEuclidean_singleton_odd_of_neg_mod_four_eq_one`,
    `mem_list_of_isSNormEuclidean_singleton_ge_eleven`,
    `mem_list_of_isSNormEuclidean_singleton_three`,
    `mem_list_of_isSNormEuclidean_singleton_five`,
    `mem_list_of_isSNormEuclidean_singleton_seven`.
  - , , , :
    `not_isSNormEuclidean_two_of_neg_mod_four_ne_one_ge_seventeen`,
    `not_isSNormEuclidean_fourteen_two`,
    `not_isSNormEuclidean_two_of_neg_mod_four_eq_one_ge_thirtyFive`,
    `not_isSNormEuclidean_thirteen_two`,
    `mem_list_of_isSNormEuclidean_singleton_two`.

## Formalization Notes

- In Section 4, proof of  ($p = 2$, case $d = 13$ with $\xi_0 = w / 3$), the display
  writes $6^2$ in the denominator of $N(\alpha - \xi_0)$ (a holdover from an unreduced fraction;
  the subsequent line correctly uses $3^2 = 9$ to obtain $13 / 9 \ge 1$), and two lines later writes
  $(3^3 + 13) / 18 \ge 1$ for the ramified bound when $3 \mid A$ and $A \neq 0$, where the exact
  square bound is $(3^2 + 13) / 18 = 22 / 18 \ge 1$. Neither slip affects the conclusion
  `not_isSNormEuclidean_thirteen_two`.
-/

@[expose] public section

namespace Papers.arxiv_2203_15223

open QuadraticAlgebra
open scoped Papers.arxiv_2203_15223

/-- Typeclass witness that `5` is prime, enabling `legendreSym 5`. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Typeclass witness that `7` is prime, enabling `legendreSym 7`. -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-! ### Prime-stripping, prime-power extraction, and $S$-norm reduction helpers -/

private lemma not_squarefree_of_prime_sq_dvd {p d : ℕ} (hp : p.Prime) (hd : p * p ∣ d) :
    ¬ Squarefree d :=
  fun hsf ↦ hp.not_isUnit (hsf p hd)

private lemma intCast_eq_natCast_natAbs {z : ℤ} (hz : 0 ≤ z) : (z : ℚ) = (z.natAbs : ℚ) := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg hz]

private lemma stripPrimes_singleton_eq_self {p N : ℕ} (hpN : ¬ p ∣ N) :
    natStripPrimes {p} N = N :=
  natStripPrimes_eq_self_of_forall_not_dvd fun _ hq _ ↦ (Finset.mem_singleton.mp hq) ▸ hpN

private lemma mul_stripPrimes_singleton_of_dvd_of_not_sq_dvd {p N : ℕ} (hp : p.Prime)
    (hpN : p ∣ N) (hp2N : ¬ p ^ 2 ∣ N) :
    p * natStripPrimes {p} N = N := by
  obtain ⟨k, rfl⟩ := hpN
  have hpk : ¬ p ∣ k := by
    rintro ⟨j, rfl⟩
    exact hp2N ⟨j, by ring⟩
  rw [natStripPrimes_mul, natStripPrimes_of_prime_mem hp (Finset.mem_singleton_self p),
    stripPrimes_singleton_eq_self hpk, one_mul]

private lemma exists_pow_mul_not_both_dvd {p : ℕ} (hp : p.Prime) (u v : ℤ) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∃ (m : ℕ) (A B : ℤ),
      u = (p : ℤ) ^ m * A ∧ v = (p : ℤ) ^ m * B ∧ ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B) := by
  suffices ∀ (k : ℕ) (u v : ℤ), u.natAbs + v.natAbs = k → (u ≠ 0 ∨ v ≠ 0) →
      ∃ (m : ℕ) (A B : ℤ),
        u = (p : ℤ) ^ m * A ∧ v = (p : ℤ) ^ m * B ∧ ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B) from
    this (u.natAbs + v.natAbs) u v rfl huv
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u v hk huv
    by_cases hboth : (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v
    · rcases hboth with ⟨⟨u', rfl⟩, ⟨v', rfl⟩⟩
      have huv' : u' ≠ 0 ∨ v' ≠ 0 := huv.imp right_ne_zero_of_mul right_ne_zero_of_mul
      have hpos' : 0 < u'.natAbs + v'.natAbs := by
        rcases huv' with hu' | hv'
        · exact Nat.add_pos_left (Int.natAbs_pos.mpr hu') _
        · exact Nat.add_pos_right _ (Int.natAbs_pos.mpr hv')
      have hk_eq : p * (u'.natAbs + v'.natAbs) = k := by
        rw [← hk, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_add]
      have hlt : u'.natAbs + v'.natAbs < k := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      obtain ⟨m, A, B, hu', hv', hAB⟩ := ih _ hlt u' v' rfl huv'
      exact ⟨m + 1, A, B, by rw [hu', pow_succ']; ring, by rw [hv', pow_succ']; ring, hAB⟩
    · exact ⟨0, u, v, by simp, by simp, hboth⟩

private lemma not_isSNormEuclidean_singleton_of_forall {d p : ℕ} (hp : p.Prime)
    (ξ₀ : QuadraticAlgebra ℚ (-(d : ℚ)) 0)
    (h : ∀ (a b : ℤ) (n : ℕ),
      1 ≤ sNorm d {p} (((a : _) + (b : _) * intGen d) / ((p ^ n : ℕ) : _) - ξ₀)) :
    ¬ IsSNormEuclidean d {p} := by
  intro hE
  obtain ⟨α, hα, hlt⟩ := isSNormEuclidean_iff.mp hE ξ₀
  obtain ⟨a, b, c, hc, rfl⟩ := mem_sIntSubring_iff.mp hα
  obtain ⟨n, rfl⟩ := (mem_sProdSubmonoid_singleton_iff hp).mp hc
  have hle := h a b n
  have hneg : ξ₀ - ((a : _) + (b : _) * intGen d) / ((p ^ n : ℕ) : _) =
      -(((a : _) + (b : _) * intGen d) / ((p ^ n : ℕ) : _) - ξ₀) := by ring
  rw [hneg, sNorm_neg] at hlt
  linarith

private lemma sq_mul_sNorm_sub_eq {d p q : ℕ} [NeZero d] (hp : p.Prime) (hq0 : q ≠ 0)
    (hpq : ¬ p ∣ q) {x₀ y₀ a b A B : ℤ} {n m : ℕ}
    (hu : (q : ℤ) * a - x₀ * (p : ℤ) ^ n = (p : ℤ) ^ m * A)
    (hv : (q : ℤ) * b - y₀ * (p : ℤ) ^ n = (p : ℤ) ^ m * B) :
    (q : ℚ) ^ 2 *
        sNorm d {p}
          (((a : _) + (b : _) * intGen d) / ((p ^ n : ℕ) : _) -
            ((x₀ : _) + (y₀ : _) * intGen d) / (q : _)) =
      sNorm d {p} ((A : _) + (B : _) * intGen d) := by
  let K := QuadraticAlgebra ℚ (-(d : ℚ)) 0
  have hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hpnK : ((p ^ n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n hp.ne_zero)
  have huK : (q : K) * (a : K) - (x₀ : K) * ((p ^ n : ℕ) : K) = ((p ^ m : ℕ) : K) * (A : K) := by
    exact_mod_cast hu
  have hvK : (q : K) * (b : K) - (y₀ : K) * ((p ^ n : ℕ) : K) = ((p ^ m : ℕ) : K) * (B : K) := by
    exact_mod_cast hv
  have hK : (q : K) * ((p ^ n : ℕ) : K) *
      (((a : K) + (b : K) * intGen d) / ((p ^ n : ℕ) : K) -
        ((x₀ : K) + (y₀ : K) * intGen d) / (q : K)) =
      ((p ^ m : ℕ) : K) * ((A : K) + (B : K) * intGen d) := by
    calc (q : K) * ((p ^ n : ℕ) : K) *
          (((a : K) + (b : K) * intGen d) / ((p ^ n : ℕ) : K) -
            ((x₀ : K) + (y₀ : K) * intGen d) / (q : K))
        = (q : K) * (((p ^ n : ℕ) : K) * (((a : K) + (b : K) * intGen d) / ((p ^ n : ℕ) : K))) -
            ((p ^ n : ℕ) : K) * ((q : K) * (((x₀ : K) + (y₀ : K) * intGen d) / (q : K))) := by
          ring
      _ = (q : K) * ((a : K) + (b : K) * intGen d) -
            ((p ^ n : ℕ) : K) * ((x₀ : K) + (y₀ : K) * intGen d) := by
          rw [mul_div_cancel₀ _ hpnK, mul_div_cancel₀ _ hqK]
      _ = ((p ^ m : ℕ) : K) * ((A : K) + (B : K) * intGen d) := by
          linear_combination huK + intGen d * hvK
  have hsn := congrArg (sNorm d {p}) hK
  have hpn_sn : sNorm d {p} ((p ^ n : ℕ) : K) = 1 :=
    sNorm_natCast_of_mem_sProdSubmonoid
      (pow_mem_sProdSubmonoid (Finset.mem_singleton_self p) hp n)
  have hpm_sn : sNorm d {p} ((p ^ m : ℕ) : K) = 1 :=
    sNorm_natCast_of_mem_sProdSubmonoid
      (pow_mem_sProdSubmonoid (Finset.mem_singleton_self p) hp m)
  have hq_sn : sNorm d {p} (q : K) = (q : ℚ) ^ 2 := by
    have hnq : Algebra.norm ℚ (q : K) = ((q ^ 2 : ℕ) : ℚ) := by
      rw [norm_eq_re_sq_add_im_sq, re_natCast, im_natCast]
      simp
    rw [sNorm_def, hnq, ratStripPrimes_natCast, natStripPrimes_pow,
      stripPrimes_singleton_eq_self hpq, Nat.cast_pow]
  rw [sNorm_mul, sNorm_mul, sNorm_mul, hq_sn, hpn_sn, hpm_sn, mul_one, one_mul] at hsn
  exact hsn

private lemma one_le_sNorm_sub_of_neg_mod_four_ne_one {d p q : ℕ} [NeZero d] (hp : p.Prime)
    (hq0 : q ≠ 0) (hpq : ¬ p ∣ q) (hd4 : (-(d : ℤ)) % 4 ≠ 1) {x₀ y₀ a b A B : ℤ} {n m : ℕ}
    (hu : (q : ℤ) * a - x₀ * (p : ℤ) ^ n = (p : ℤ) ^ m * A)
    (hv : (q : ℤ) * b - y₀ * (p : ℤ) ^ n = (p : ℤ) ^ m * B)
    (hbound : q ^ 2 ≤ natStripPrimes {p} (A ^ 2 + (d : ℤ) * B ^ 2).natAbs) :
    1 ≤ sNorm d {p}
      (((a : _) + (b : _) * intGen d) / ((p ^ n : ℕ) : _) -
        ((x₀ : _) + (y₀ : _) * intGen d) / (q : _)) := by
  have hmul := sq_mul_sNorm_sub_eq (d := d) hp hq0 hpq hu hv
  have hnn : 0 ≤ A ^ 2 + (d : ℤ) * B ^ 2 := by positivity
  have hnorm : Algebra.norm ℚ ((A : QuadraticAlgebra ℚ (-(d : ℚ)) 0) + (B : _) * intGen d) =
      (((A ^ 2 + (d : ℤ) * B ^ 2).natAbs : ℕ) : ℚ) := by
    rw [norm_int_add_mul_intGen_of_neg_mod_four_ne_one hd4]
    exact intCast_eq_natCast_natAbs hnn
  have hsAB : sNorm d {p} ((A : QuadraticAlgebra ℚ (-(d : ℚ)) 0) + (B : _) * intGen d) =
      (natStripPrimes {p} (A ^ 2 + (d : ℤ) * B ^ 2).natAbs : ℚ) := by
    rw [sNorm_def, hnorm, ratStripPrimes_natCast]
  rw [hsAB] at hmul
  have hq2_pos : (0 : ℚ) < (q : ℚ) ^ 2 := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)) 2
  have hleQ : (q : ℚ) ^ 2 ≤ (natStripPrimes {p} (A ^ 2 + (d : ℤ) * B ^ 2).natAbs : ℚ) := by
    exact_mod_cast hbound
  nlinarith

/-! ### Part 1: Odd prime $p$ with `legendreSym p (-(d : ℤ)) ≠ 1` -/

private lemma quadForm_stripPrimes_lower_bound {d p : ℕ} [Fact p.Prime] (hsf : Squarefree d)
    (hleg : legendreSym p (-(d : ℤ)) ≠ 1) {X Y : ℤ} (hX : X ≠ 0) (hY : Y ≠ 0)
    (hXY : ¬ ((p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y)) :
    1 + d ≤ natStripPrimes {p} (X ^ 2 + (d : ℤ) * Y ^ 2).natAbs ∨
      (p ∣ d ∧ p ^ 2 + d ≤ p * natStripPrimes {p} (X ^ 2 + (d : ℤ) * Y ^ 2).natAbs) := by
  have hp : p.Prime := Fact.out
  set Q : ℤ := X ^ 2 + (d : ℤ) * Y ^ 2
  have hX2 : 1 ≤ X ^ 2 := by nlinarith [sq_pos_of_ne_zero hX]
  have hY2 : 1 ≤ Y ^ 2 := by nlinarith [sq_pos_of_ne_zero hY]
  have hQ_ge : 1 + (d : ℤ) ≤ Q := by nlinarith
  have hQ_nn : 0 ≤ Q := by linarith
  have hQ_abs : (Q.natAbs : ℤ) = Q := Int.natAbs_of_nonneg hQ_nn
  have h1d : 1 + d ≤ Q.natAbs := by omega
  by_cases hpd : p ∣ d
  · by_cases hpQ : p ∣ Q.natAbs
    · right
      refine ⟨hpd, ?_⟩
      have hpQZ : (p : ℤ) ∣ Q := hQ_abs ▸ Int.natCast_dvd_natCast.mpr hpQ
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hpX : (p : ℤ) ∣ X := by
        have hdY : (p : ℤ) ∣ (d : ℤ) * Y ^ 2 :=
          dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpd) _
        exact hp_int.dvd_of_dvd_pow ((dvd_add_left hdY).mp hpQZ)
      have hpY : ¬ (p : ℤ) ∣ Y := fun h ↦ hXY ⟨hpX, h⟩
      have hp2Q : ¬ p ^ 2 ∣ Q.natAbs := by
        intro hp2
        have hp2Z : ((p : ℤ) ^ 2) ∣ Q := by
          have hcast : (((p ^ 2 : ℕ) : ℤ)) = (p : ℤ) ^ 2 := by push_cast; rfl
          rw [← hcast, ← hQ_abs]
          exact Int.natCast_dvd_natCast.mpr hp2
        have hp2X : (p : ℤ) ^ 2 ∣ X ^ 2 := pow_dvd_pow_of_dvd hpX 2
        have hp2dY : (p : ℤ) ^ 2 ∣ (d : ℤ) * Y ^ 2 := (dvd_add_right hp2X).mp hp2Z
        obtain ⟨d', rfl⟩ := hpd
        have hdiv1 : (p : ℤ) ∣ (d' : ℤ) * Y ^ 2 := by
          apply (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)).mp
          simpa [sq, mul_assoc] using hp2dY
        rcases hp_int.dvd_or_dvd hdiv1 with hpd' | hpY2
        · obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.mp hpd'
          exact hp.not_isUnit (hsf p ⟨k, by rw [hk]; ring⟩)
        · exact hpY (hp_int.dvd_of_dvd_pow hpY2)
      obtain ⟨X', rfl⟩ := hpX
      have hX'0 : X' ≠ 0 := right_ne_zero_of_mul hX
      have hX'2 : 1 ≤ X' ^ 2 := by nlinarith [sq_pos_of_ne_zero hX'0]
      have hQ_p2 : (((p ^ 2 + d : ℕ) : ℤ)) ≤ (Q.natAbs : ℤ) := by
        rw [hQ_abs]
        push_cast
        change (p : ℤ) ^ 2 + (d : ℤ) ≤ ((p : ℤ) * X') ^ 2 + (d : ℤ) * Y ^ 2
        nlinarith
      have hQ_nat : p ^ 2 + d ≤ Q.natAbs := Int.ofNat_le.mp hQ_p2
      rwa [mul_stripPrimes_singleton_of_dvd_of_not_sq_dvd hp hpQ hp2Q]
    · left
      rwa [stripPrimes_singleton_eq_self hpQ]
  · left
    have hpQ : ¬ p ∣ Q.natAbs := by
      intro hpQ
      have hpQZ : (p : ℤ) ∣ X ^ 2 - (-(d : ℤ)) * Y ^ 2 := by
        have h1 : (p : ℤ) ∣ Q := hQ_abs ▸ Int.natCast_dvd_natCast.mpr hpQ
        simpa [Q, sub_neg_eq_add] using h1
      have hd_ne : ((-(d : ℤ) : ℤ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg, Int.natCast_dvd_natCast]
        exact hpd
      have hleg_neg : legendreSym p (-(d : ℤ)) = -1 :=
        (legendreSym.eq_neg_one_iff_not_one p hd_ne).mpr hleg
      exact hXY (legendreSym.prime_dvd_of_eq_neg_one hleg_neg hpQZ)
    rwa [stripPrimes_singleton_eq_self hpQ]

private lemma odd_prime_pow_mod_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) :
    ((p : ℤ) ^ n) % 2 = 1 := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Int.mul_emod, ih]
    omega

private lemma exists_odd_prime_pow_decomp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a b : ℤ) (n : ℕ) :
    ∃ (m : ℕ) (A B : ℤ),
      (2 : ℤ) * a - 1 * (p : ℤ) ^ n = (p : ℤ) ^ m * A ∧
      (2 : ℤ) * b - 1 * (p : ℤ) ^ n = (p : ℤ) ^ m * B ∧
      A ≠ 0 ∧ B ≠ 0 ∧ ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B) := by
  have hpn_mod := odd_prime_pow_mod_two hp hp2 n
  have hu0 : (2 : ℤ) * a - 1 * (p : ℤ) ^ n ≠ 0 := by omega
  have hv0 : (2 : ℤ) * b - 1 * (p : ℤ) ^ n ≠ 0 := by omega
  obtain ⟨m, A, B, hu, hv, hAB⟩ :=
    exists_pow_mul_not_both_dvd hp ((2 : ℤ) * a - 1 * (p : ℤ) ^ n)
      ((2 : ℤ) * b - 1 * (p : ℤ) ^ n) (Or.inl hu0)
  exact ⟨m, A, B, hu, hv, right_ne_zero_of_mul (hu ▸ hu0), right_ne_zero_of_mul (hv ▸ hv0), hAB⟩

/-- For squarefree `d ≥ 3` with `-(d : ℤ) % 4 ≠ 1` and an odd prime `p` with
`legendreSym p (-(d : ℤ)) ≠ 1`, `QuadraticAlgebra ℚ (-(d : ℚ)) 0` is not `{p}`-norm-Euclidean. -/
theorem not_isSNormEuclidean_singleton_odd_of_neg_mod_four_ne_one {d p : ℕ} [NeZero d]
    [Fact p.Prime] (hsf : Squarefree d) (hp2 : p ≠ 2) (hleg : legendreSym p (-(d : ℤ)) ≠ 1)
    (hd4 : (-(d : ℤ)) % 4 ≠ 1) (hd3 : 3 ≤ d) : ¬ IsSNormEuclidean d {p} := by
  have hp : p.Prime := Fact.out
  have hp2_not_dvd : ¬ p ∣ 2 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  refine not_isSNormEuclidean_singleton_of_forall hp
    (((1 : _) + (1 : _) * intGen d) / ((2 : ℕ) : _)) fun a b n ↦ ?_
  obtain ⟨m, A, B, hu, hv, hA0, hB0, hAB⟩ := exists_odd_prime_pow_decomp hp hp2 a b n
  refine one_le_sNorm_sub_of_neg_mod_four_ne_one hp (by decide) hp2_not_dvd hd4 hu hv ?_
  rcases quadForm_stripPrimes_lower_bound hsf hleg hA0 hB0 hAB with h1 | ⟨_, h2⟩
  · omega
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have h4p : 4 * p ≤ p ^ 2 + d := by
      have hsq : 1 ≤ ((p : ℤ) - 2) ^ 2 := by nlinarith
      have hZ : 4 * (p : ℤ) ≤ (p : ℤ) ^ 2 + (d : ℤ) := by linarith
      exact_mod_cast hZ
    nlinarith

private lemma sixteen_mul_le_sq_add_of_not_exc {d p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hsf : Squarefree d) (hd4 : (-(d : ℤ)) % 4 = 1) (hd15 : 15 ≤ d) (hpd : p ∣ d)
    (hexc : (d, p) ∉ ({(15, 3), (15, 5), (35, 5), (35, 7)} : Finset (ℕ × ℕ))) :
    16 * p ≤ p ^ 2 + d := by
  by_contra! hlt
  have hp16 : p < 16 := by nlinarith
  obtain ⟨k, rfl⟩ := hpd
  have hpk16 : p + k < 16 := by nlinarith [hp.pos]
  have hp_cases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    have hp2_le := hp.two_le
    have hn4 : p ≠ 4 := fun h ↦ (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    have hn6 : p ≠ 6 := fun h ↦ (by decide : ¬ Nat.Prime 6) (h ▸ hp)
    have hn8 : p ≠ 8 := fun h ↦ (by decide : ¬ Nat.Prime 8) (h ▸ hp)
    have hn9 : p ≠ 9 := fun h ↦ (by decide : ¬ Nat.Prime 9) (h ▸ hp)
    have hn10 : p ≠ 10 := fun h ↦ (by decide : ¬ Nat.Prime 10) (h ▸ hp)
    have hn12 : p ≠ 12 := fun h ↦ (by decide : ¬ Nat.Prime 12) (h ▸ hp)
    have hn14 : p ≠ 14 := fun h ↦ (by decide : ¬ Nat.Prime 14) (h ▸ hp)
    have hn15 : p ≠ 15 := fun h ↦ (by decide : ¬ Nat.Prime 15) (h ▸ hp)
    omega
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl
  · have hk : k = 5 ∨ k = 9 := by omega
    rcases hk with rfl | rfl
    · exact hexc (by decide)
    · exact not_squarefree_of_prime_sq_dvd Nat.prime_three ⟨3, rfl⟩ hsf
  · have hk : k = 3 ∨ k = 7 := by omega
    rcases hk with rfl | rfl <;> exact hexc (by decide)
  · have hk : k = 5 := by omega
    subst hk
    exact hexc (by decide)
  · omega
  · omega

/-- For squarefree `d ≥ 15` with `-(d : ℤ) % 4 = 1` and an odd prime `p` satisfying
`legendreSym p (-(d : ℤ)) ≠ 1` and `(d, p) ∉ {(15, 3), (15, 5), (35, 5), (35, 7)}`,
`QuadraticAlgebra ℚ (-(d : ℚ)) 0` is not `{p}`-norm-Euclidean. -/
theorem not_isSNormEuclidean_singleton_odd_of_neg_mod_four_eq_one {d p : ℕ} [NeZero d]
    [Fact p.Prime] (hsf : Squarefree d) (hp2 : p ≠ 2) (hleg : legendreSym p (-(d : ℤ)) ≠ 1)
    (hd4 : (-(d : ℤ)) % 4 = 1) (hd15 : 15 ≤ d)
    (hexc : (d, p) ∉ ({(15, 3), (15, 5), (35, 5), (35, 7)} : Finset (ℕ × ℕ))) :
    ¬ IsSNormEuclidean d {p} := by
  have hp : p.Prime := Fact.out
  have hp2_not_dvd : ¬ p ∣ 2 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  refine not_isSNormEuclidean_singleton_of_forall hp
    (((1 : _) + (1 : _) * intGen d) / ((2 : ℕ) : _)) fun a b n ↦ ?_
  have hpn_mod := odd_prime_pow_mod_two hp hp2 n
  obtain ⟨m, A, B, hu, hv, _, hB0, hAB⟩ := exists_odd_prime_pow_decomp hp hp2 a b n
  have h2AB0 : 2 * A + B ≠ 0 := by
    have hmul_eq : (p : ℤ) ^ m * (2 * A + B) = 4 * a + 2 * b - 3 * (p : ℤ) ^ n := by
      linear_combination 2 * hu.symm + hv.symm
    have hodd : 4 * a + 2 * b - 3 * (p : ℤ) ^ n ≠ 0 := by omega
    exact right_ne_zero_of_mul (hmul_eq.symm ▸ hodd)
  have h2AB_dvd : ¬ ((p : ℤ) ∣ 2 * A + B ∧ (p : ℤ) ∣ B) := by
    rintro ⟨h1, h2⟩
    have hp2A : (p : ℤ) ∣ 2 * A := by
      have hsub := dvd_sub h1 h2
      simpa using hsub
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hp2A with hp2Z | hpA
    · exact hp2_not_dvd (Int.natCast_dvd_natCast.mp hp2Z)
    · exact hAB ⟨hpA, h2⟩
  have hmul := sq_mul_sNorm_sub_eq (d := d) hp (by decide : 2 ≠ 0) hp2_not_dvd hu hv
  have hM_nn : 0 ≤ (2 * A + B) ^ 2 + (d : ℤ) * B ^ 2 := by positivity
  have hnorm : Algebra.norm ℚ ((A : QuadraticAlgebra ℚ (-(d : ℚ)) 0) + (B : _) * intGen d) =
      (((2 * A + B) ^ 2 + (d : ℤ) * B ^ 2).natAbs : ℚ) / (4 : ℚ) := by
    have h4 := four_mul_norm_int_add_mul_intGen_of_neg_mod_four_eq_one hd4 A B
    have hM_eq := intCast_eq_natCast_natAbs hM_nn
    linarith
  have hstrip4 : ratStripPrimes {p} (4 : ℚ) = 4 := by
    have h4 : (4 : ℚ) = ((2 ^ 2 : ℕ) : ℚ) := by norm_num
    rw [h4, ratStripPrimes_natCast, natStripPrimes_pow, stripPrimes_singleton_eq_self hp2_not_dvd]
  have hsAB : sNorm d {p} ((A : QuadraticAlgebra ℚ (-(d : ℚ)) 0) + (B : _) * intGen d) =
      (natStripPrimes {p} ((2 * A + B) ^ 2 + (d : ℤ) * B ^ 2).natAbs : ℚ) / 4 := by
    rw [sNorm_def, hnorm, ratStripPrimes_div, ratStripPrimes_natCast, hstrip4]
  rw [hsAB] at hmul
  have h16 : 16 ≤ natStripPrimes {p} ((2 * A + B) ^ 2 + (d : ℤ) * B ^ 2).natAbs := by
    rcases quadForm_stripPrimes_lower_bound hsf hleg h2AB0 hB0 h2AB_dvd with h1 | ⟨hpd, h2⟩
    · linarith
    · have h16p := sixteen_mul_le_sq_add_of_not_exc hp hp2 hsf hd4 hd15 hpd hexc
      nlinarith [hp.pos]
  have h16Q : (16 : ℚ) ≤ (natStripPrimes {p} ((2 * A + B) ^ 2 + (d : ℤ) * B ^ 2).natAbs : ℚ) := by
    exact_mod_cast h16
  linarith

private lemma mem_base_or_exc_of_isSNormEuclidean_singleton_odd {d p : ℕ} [NeZero d]
    [Fact p.Prime] (hsf : Squarefree d) (hp2 : p ≠ 2) (hleg : legendreSym p (-(d : ℤ)) ≠ 1)
    (hE : IsSNormEuclidean d {p}) :
    d ∈ ({1, 2, 3, 7, 11} : Finset ℕ) ∨
      (d, p) ∈ ({(15, 3), (15, 5), (35, 5), (35, 7)} : Finset (ℕ × ℕ)) := by
  have hd0 : 0 < d := NeZero.pos d
  by_cases hd4 : (-(d : ℤ)) % 4 = 1
  · by_cases hd15 : 15 ≤ d
    · right
      by_contra hexc
      exact not_isSNormEuclidean_singleton_odd_of_neg_mod_four_eq_one hsf hp2 hleg hd4 hd15 hexc hE
    · left
      have hd_cases : d = 3 ∨ d = 7 ∨ d = 11 := by omega
      rcases hd_cases with rfl | rfl | rfl <;> decide
  · left
    by_cases hd3 : 3 ≤ d
    · exact absurd hE
        (not_isSNormEuclidean_singleton_odd_of_neg_mod_four_ne_one hsf hp2 hleg hd4 hd3)
    · have hd_cases : d = 1 ∨ d = 2 := by omega
      rcases hd_cases with rfl | rfl <;> decide

private lemma legendreSym_three_neg_two : legendreSym 3 (-(2 : ℤ)) = 1 :=
  (legendreSym.eq_one_iff 3 (by decide)).mpr ⟨1, by decide⟩

private lemma legendreSym_five_neg_one : legendreSym 5 (-(1 : ℤ)) = 1 :=
  (legendreSym.eq_one_iff 5 (by decide)).mpr ⟨2, by decide⟩

private lemma legendreSym_five_neg_eleven : legendreSym 5 (-(11 : ℤ)) = 1 :=
  (legendreSym.eq_one_iff 5 (by decide)).mpr ⟨2, by decide⟩

private lemma legendreSym_seven_neg_three : legendreSym 7 (-(3 : ℤ)) = 1 :=
  (legendreSym.eq_one_iff 7 (by decide)).mpr ⟨2, by decide⟩

/-- For squarefree `d > 0` and a prime `p ≥ 11` with `legendreSym p (-(d : ℤ)) ≠ 1`, if
`QuadraticAlgebra ℚ (-(d : ℚ)) 0` is `{p}`-norm-Euclidean then `d ∈ {1, 2, 3, 7, 11}`. -/
theorem mem_list_of_isSNormEuclidean_singleton_ge_eleven {d p : ℕ} [NeZero d] [Fact p.Prime]
    (hsf : Squarefree d) (hp11 : 11 ≤ p) (hleg : legendreSym p (-(d : ℤ)) ≠ 1)
    (hE : IsSNormEuclidean d {p}) : d ∈ ({1, 2, 3, 7, 11} : Finset ℕ) := by
  rcases mem_base_or_exc_of_isSNormEuclidean_singleton_odd hsf (by omega) hleg hE with h | hexc
  · exact h
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hexc
    omega

/-- For squarefree `d > 0` with `legendreSym 3 (-(d : ℤ)) ≠ 1`, if
`QuadraticAlgebra ℚ (-(d : ℚ)) 0` is `{3}`-norm-Euclidean then `d ∈ {1, 3, 7, 11, 15}`. -/
theorem mem_list_of_isSNormEuclidean_singleton_three {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hleg : legendreSym 3 (-(d : ℤ)) ≠ 1) (hE : IsSNormEuclidean d {3}) :
    d ∈ ({1, 3, 7, 11, 15} : Finset ℕ) := by
  rcases mem_base_or_exc_of_isSNormEuclidean_singleton_odd hsf (by decide) hleg hE with h | hexc
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · decide
    · exact absurd legendreSym_three_neg_two hleg
    · decide
    · decide
    · decide
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hexc
    have hd15 : d = 15 := by omega
    subst hd15
    decide

/-- For squarefree `d > 0` with `legendreSym 5 (-(d : ℤ)) ≠ 1`, if
`QuadraticAlgebra ℚ (-(d : ℚ)) 0` is `{5}`-norm-Euclidean then `d ∈ {2, 3, 7, 15, 35}`. -/
theorem mem_list_of_isSNormEuclidean_singleton_five {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hleg : legendreSym 5 (-(d : ℤ)) ≠ 1) (hE : IsSNormEuclidean d {5}) :
    d ∈ ({2, 3, 7, 15, 35} : Finset ℕ) := by
  rcases mem_base_or_exc_of_isSNormEuclidean_singleton_odd hsf (by decide) hleg hE with h | hexc
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact absurd legendreSym_five_neg_one hleg
    · decide
    · decide
    · decide
    · exact absurd legendreSym_five_neg_eleven hleg
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hexc
    have hd_cases : d = 15 ∨ d = 35 := by omega
    rcases hd_cases with rfl | rfl <;> decide

/-- For squarefree `d > 0` with `legendreSym 7 (-(d : ℤ)) ≠ 1`, if
`QuadraticAlgebra ℚ (-(d : ℚ)) 0` is `{7}`-norm-Euclidean then `d ∈ {1, 2, 7, 11, 35}`. -/
theorem mem_list_of_isSNormEuclidean_singleton_seven {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hleg : legendreSym 7 (-(d : ℤ)) ≠ 1) (hE : IsSNormEuclidean d {7}) :
    d ∈ ({1, 2, 7, 11, 35} : Finset ℕ) := by
  rcases mem_base_or_exc_of_isSNormEuclidean_singleton_odd hsf (by decide) hleg hE with h | hexc
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact absurd legendreSym_seven_neg_three hleg
    · decide
    · decide
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hexc
    have hd35 : d = 35 := by omega
    subst hd35
    decide

/-! ### Part 2: Prime $p = 2$ with `-(d : ℤ) % 8 ≠ 1` -/

private lemma three_mul_sub_two_pow_ne_zero (c : ℤ) (n : ℕ) :
    3 * c - (2 : ℤ) ^ n ≠ 0 := by
  intro h
  have hdvdZ : (3 : ℤ) ∣ (2 : ℤ) ^ n := ⟨c, by linarith⟩
  have hdvdN : 3 ∣ 2 ^ n := by exact_mod_cast hdvdZ
  have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hdvdN
  omega

private lemma exists_two_pow_decomp_three (a b : ℤ) (n : ℕ) :
    ∃ (m : ℕ) (A B : ℤ),
      ((3 : ℕ) : ℤ) * a - 1 * ((2 : ℕ) : ℤ) ^ n = ((2 : ℕ) : ℤ) ^ m * A ∧
      ((3 : ℕ) : ℤ) * b - 1 * ((2 : ℕ) : ℤ) ^ n = ((2 : ℕ) : ℤ) ^ m * B ∧
      A ≠ 0 ∧ B ≠ 0 ∧ ¬ (((2 : ℕ) : ℤ) ∣ A ∧ ((2 : ℕ) : ℤ) ∣ B) := by
  have hu0 : ((3 : ℕ) : ℤ) * a - 1 * ((2 : ℕ) : ℤ) ^ n ≠ 0 := by
    simpa using three_mul_sub_two_pow_ne_zero a n
  have hv0 : ((3 : ℕ) : ℤ) * b - 1 * ((2 : ℕ) : ℤ) ^ n ≠ 0 := by
    simpa using three_mul_sub_two_pow_ne_zero b n
  obtain ⟨m, A, B, hu, hv, hAB⟩ :=
    exists_pow_mul_not_both_dvd Nat.prime_two (((3 : ℕ) : ℤ) * a - 1 * ((2 : ℕ) : ℤ) ^ n)
      (((3 : ℕ) : ℤ) * b - 1 * ((2 : ℕ) : ℤ) ^ n) (Or.inl hu0)
  exact ⟨m, A, B, hu, hv, right_ne_zero_of_mul (hu ▸ hu0), right_ne_zero_of_mul (hv ▸ hv0), hAB⟩

private lemma sq_emod_four_of_emod_two (X : ℤ) :
    X ^ 2 % 4 = if X % 2 = 0 then 0 else 1 := by
  set q := X / 2
  rcases Int.emod_two_eq_zero_or_one X with h0 | h1
  · simp only [h0, ↓reduceIte]
    have hX : X = 2 * q := by omega
    have hX2 : X ^ 2 = 4 * q ^ 2 := by rw [hX]; ring
    omega
  · simp only [h1, one_ne_zero, ↓reduceIte]
    have hX : X = 2 * q + 1 := by omega
    have hX2 : X ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hX]; ring
    omega

private lemma not_four_dvd_sq_add_mul_sq {d : ℕ} (hd_not4 : ¬ 4 ∣ d)
    (hd4 : (-(d : ℤ)) % 4 ≠ 1) {A B : ℤ} (hAB : ¬ ((2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B)) :
    ¬ 2 ^ 2 ∣ (A ^ 2 + (d : ℤ) * B ^ 2).natAbs := by
  intro h4
  have hnn : 0 ≤ A ^ 2 + (d : ℤ) * B ^ 2 := by positivity
  have h4Z : (4 : ℤ) ∣ A ^ 2 + (d : ℤ) * B ^ 2 := by
    have hcast : (((2 ^ 2 : ℕ) : ℤ)) = 4 := rfl
    rw [← hcast, ← Int.natAbs_of_nonneg hnn]
    exact Int.natCast_dvd_natCast.mpr h4
  have hd_mod : (d : ℤ) % 4 = 1 ∨ (d : ℤ) % 4 = 2 := by omega
  have hmod0 : (A ^ 2 + (d : ℤ) * B ^ 2) % 4 = 0 := Int.emod_eq_zero_of_dvd h4Z
  rw [Int.add_emod, Int.mul_emod, sq_emod_four_of_emod_two A, sq_emod_four_of_emod_two B] at hmod0
  rcases Int.emod_two_eq_zero_or_one A with hA | hA <;>
    rcases Int.emod_two_eq_zero_or_one B with hB | hB
  · exact hAB ⟨Int.dvd_of_emod_eq_zero hA, Int.dvd_of_emod_eq_zero hB⟩
  · simp only [hA, hB, ↓reduceIte, one_ne_zero] at hmod0
    omega
  · simp only [hA, hB, ↓reduceIte, one_ne_zero] at hmod0
    omega
  · simp only [hA, hB, ↓reduceIte, one_ne_zero] at hmod0
    omega

/-- For squarefree `d ≥ 17` with `-(d : ℤ) % 4 ≠ 1`, `QuadraticAlgebra ℚ (-(d : ℚ)) 0` is not
`{2}`-norm-Euclidean. -/
theorem not_isSNormEuclidean_two_of_neg_mod_four_ne_one_ge_seventeen {d : ℕ} [NeZero d]
    (hsf : Squarefree d) (hd4 : (-(d : ℤ)) % 4 ≠ 1) (hd17 : 17 ≤ d) :
    ¬ IsSNormEuclidean d {2} := by
  refine not_isSNormEuclidean_singleton_of_forall Nat.prime_two
    (((1 : _) + (1 : _) * intGen d) / ((3 : ℕ) : _)) fun a b n ↦ ?_
  obtain ⟨m, A, B, hu, hv, hA0, hB0, hAB⟩ := exists_two_pow_decomp_three a b n
  refine one_le_sNorm_sub_of_neg_mod_four_ne_one Nat.prime_two (by decide) (by decide) hd4 hu hv ?_
  set N := (A ^ 2 + (d : ℤ) * B ^ 2).natAbs
  have h18 : 18 ≤ N := by
    have hA2 : 1 ≤ A ^ 2 := by nlinarith [sq_pos_of_ne_zero hA0]
    have hB2 : 1 ≤ B ^ 2 := by nlinarith [sq_pos_of_ne_zero hB0]
    have hZ : 18 ≤ A ^ 2 + (d : ℤ) * B ^ 2 := by nlinarith
    omega
  have hd_not4 : ¬ 4 ∣ d := fun ⟨k, hk⟩ ↦ Nat.prime_two.not_isUnit (hsf 2 ⟨k, by omega⟩)
  have hnot4 := not_four_dvd_sq_add_mul_sq hd_not4 hd4 hAB
  by_cases h2 : 2 ∣ N
  · have hmul := mul_stripPrimes_singleton_of_dvd_of_not_sq_dvd Nat.prime_two h2 hnot4
    linarith
  · rw [stripPrimes_singleton_eq_self h2]
    linarith

/-- `QuadraticAlgebra ℚ (-14) 0` is not `{2}`-norm-Euclidean. -/
theorem not_isSNormEuclidean_fourteen_two : ¬ IsSNormEuclidean 14 {2} := by
  have hd4 : (-(14 : ℤ)) % 4 ≠ 1 := by decide
  refine not_isSNormEuclidean_singleton_of_forall Nat.prime_two
    (((1 : _) + (1 : _) * intGen 14) / ((3 : ℕ) : _)) fun a b n ↦ ?_
  obtain ⟨m, A, B, hu, hv, hA0, hB0, hAB⟩ := exists_two_pow_decomp_three a b n
  refine one_le_sNorm_sub_of_neg_mod_four_ne_one Nat.prime_two (by decide) (by decide) hd4 hu hv ?_
  have hB2 : 1 ≤ B ^ 2 := by nlinarith [sq_pos_of_ne_zero hB0]
  have hnn : 0 ≤ A ^ 2 + ((14 : ℕ) : ℤ) * B ^ 2 := by positivity
  have habs : ((A ^ 2 + ((14 : ℕ) : ℤ) * B ^ 2).natAbs : ℤ) = A ^ 2 + ((14 : ℕ) : ℤ) * B ^ 2 :=
    Int.natAbs_of_nonneg hnn
  have hnot4 := not_four_dvd_sq_add_mul_sq (d := 14) (by decide) hd4 hAB
  by_cases h2 : 2 ∣ (A ^ 2 + ((14 : ℕ) : ℤ) * B ^ 2).natAbs
  · have h2Z : (2 : ℤ) ∣ A ^ 2 + 14 * B ^ 2 := by
      have h1 : (2 : ℤ) ∣ A ^ 2 + ((14 : ℕ) : ℤ) * B ^ 2 :=
        habs ▸ Int.natCast_dvd_natCast.mpr h2
      simpa using h1
    have h2A2 : (2 : ℤ) ∣ A ^ 2 := (dvd_add_left ⟨7 * B ^ 2, by ring⟩).mp h2Z
    obtain ⟨A', hA'⟩ := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2A2
    have hA'0 : A' ≠ 0 := right_ne_zero_of_mul (hA' ▸ hA0)
    have hA'2 : 1 ≤ A' ^ 2 := by nlinarith [sq_pos_of_ne_zero hA'0]
    have h18Z : (18 : ℤ) ≤ ((A ^ 2 + ((14 : ℕ) : ℤ) * B ^ 2).natAbs : ℤ) := by
      rw [habs, hA']
      push_cast
      nlinarith
    have h18 : 18 ≤ (A ^ 2 + ((14 : ℕ) : ℤ) * B ^ 2).natAbs := Int.ofNat_le.mp h18Z
    have hmul := mul_stripPrimes_singleton_of_dvd_of_not_sq_dvd Nat.prime_two h2 hnot4
    linarith
  · rw [stripPrimes_singleton_eq_self h2]
    have hA2 : 1 ≤ A ^ 2 := by nlinarith [sq_pos_of_ne_zero hA0]
    have h15Z : (15 : ℤ) ≤ ((A ^ 2 + ((14 : ℕ) : ℤ) * B ^ 2).natAbs : ℤ) := by
      rw [habs]; push_cast; linarith
    have h15 : 15 ≤ (A ^ 2 + ((14 : ℕ) : ℤ) * B ^ 2).natAbs := Int.ofNat_le.mp h15Z
    linarith

/-- For `d ≥ 35` with `-(d : ℤ) % 4 = 1` and `-(d : ℤ) % 8 ≠ 1`,
`QuadraticAlgebra ℚ (-(d : ℚ)) 0` is not `{2}`-norm-Euclidean. -/
theorem not_isSNormEuclidean_two_of_neg_mod_four_eq_one_ge_thirtyFive {d : ℕ} [NeZero d]
    (hd4 : (-(d : ℤ)) % 4 = 1) (hd8 : (-(d : ℤ)) % 8 ≠ 1) (hd35 : 35 ≤ d) :
    ¬ IsSNormEuclidean d {2} := by
  refine not_isSNormEuclidean_singleton_of_forall Nat.prime_two
    (((1 : _) + (1 : _) * intGen d) / ((3 : ℕ) : _)) fun a b n ↦ ?_
  obtain ⟨m, A, B, hu, hv, hA0, hB0, hAB⟩ := exists_two_pow_decomp_three a b n
  have hmul := sq_mul_sNorm_sub_eq (d := d) Nat.prime_two (by decide : 3 ≠ 0) (by decide) hu hv
  set k : ℤ := ((d : ℤ) + 1) / 4
  set L_int : ℤ := A ^ 2 + A * B + k * B ^ 2
  have h4k : 4 * k = (d : ℤ) + 1 := by omega
  have hk2 : k % 2 = 1 := by omega
  have h4L : 4 * L_int = (2 * A + B) ^ 2 + (d : ℤ) * B ^ 2 := by
    dsimp only [L_int]
    linear_combination B ^ 2 * h4k
  have h36 : 36 ≤ 4 * L_int := by
    rw [h4L]
    by_cases h2AB : 2 * A + B = 0
    · have hB_eq : B = -2 * A := by linarith
      have hA2 : 1 ≤ A ^ 2 := by nlinarith [sq_pos_of_ne_zero hA0]
      have hB2 : 4 ≤ B ^ 2 := by rw [hB_eq]; nlinarith
      nlinarith
    · have h1 : 1 ≤ (2 * A + B) ^ 2 := by nlinarith [sq_pos_of_ne_zero h2AB]
      have hB2 : 1 ≤ B ^ 2 := by nlinarith [sq_pos_of_ne_zero hB0]
      nlinarith
  have hL9 : 9 ≤ L_int := by omega
  have hL_nn : 0 ≤ L_int := by omega
  have hL_abs : (L_int.natAbs : ℤ) = L_int := Int.natAbs_of_nonneg hL_nn
  have hL_odd : ¬ 2 ∣ L_int.natAbs := by
    intro h2
    have h2Z : (2 : ℤ) ∣ L_int := hL_abs ▸ Int.natCast_dvd_natCast.mpr h2
    have hmod0 : L_int % 2 = 0 := Int.emod_eq_zero_of_dvd h2Z
    set qA := A / 2
    set qB := B / 2
    set qk := k / 2
    have hk_eq : k = 2 * qk + 1 := by omega
    rcases Int.emod_two_eq_zero_or_one A with hA | hA <;>
      rcases Int.emod_two_eq_zero_or_one B with hB | hB
    · exact hAB ⟨Int.dvd_of_emod_eq_zero hA, Int.dvd_of_emod_eq_zero hB⟩
    · have hA_eq : A = 2 * qA := by omega
      have hB_eq : B = 2 * qB + 1 := by omega
      have hL_eq : L_int = 2 * (2 * qA ^ 2 + 2 * qA * qB + qA + 4 * qk * qB ^ 2 + 4 * qk * qB +
          qk + 2 * qB ^ 2 + 2 * qB) + 1 := by
        dsimp only [L_int]
        rw [hA_eq, hB_eq, hk_eq]
        ring
      omega
    · have hA_eq : A = 2 * qA + 1 := by omega
      have hB_eq : B = 2 * qB := by omega
      have hL_eq : L_int = 2 * (2 * qA ^ 2 + 2 * qA + 2 * qA * qB + qB + 2 * k * qB ^ 2) + 1 := by
        dsimp only [L_int]
        rw [hA_eq, hB_eq]
        ring
      omega
    · have hA_eq : A = 2 * qA + 1 := by omega
      have hB_eq : B = 2 * qB + 1 := by omega
      have hL_eq : L_int = 2 * (2 * qA ^ 2 + 3 * qA + 2 * qA * qB + qB + 4 * qk * qB ^ 2 +
          4 * qk * qB + qk + 2 * qB ^ 2 + 2 * qB + 1) + 1 := by
        dsimp only [L_int]
        rw [hA_eq, hB_eq, hk_eq]
        ring
      omega
  have hnorm : Algebra.norm ℚ ((A : QuadraticAlgebra ℚ (-(d : ℚ)) 0) + (B : _) * intGen d) =
      ((L_int.natAbs : ℕ) : ℚ) := by
    rw [norm_int_add_mul_intGen_of_neg_mod_four_eq_one hd4]
    exact intCast_eq_natCast_natAbs hL_nn
  have hsAB : sNorm d {2} ((A : QuadraticAlgebra ℚ (-(d : ℚ)) 0) + (B : _) * intGen d) =
      (L_int.natAbs : ℚ) := by
    rw [sNorm_def, hnorm, ratStripPrimes_natCast, stripPrimes_singleton_eq_self hL_odd]
  rw [hsAB] at hmul
  have h9Q : (9 : ℚ) ≤ (L_int.natAbs : ℚ) := by
    have : 9 ≤ L_int.natAbs := by omega
    exact_mod_cast this
  linarith

/-- `QuadraticAlgebra ℚ (-13) 0` is not `{2}`-norm-Euclidean. -/
theorem not_isSNormEuclidean_thirteen_two : ¬ IsSNormEuclidean 13 {2} := by
  have hd4 : (-(13 : ℤ)) % 4 ≠ 1 := by decide
  refine not_isSNormEuclidean_singleton_of_forall Nat.prime_two
    (((0 : _) + (1 : _) * intGen 13) / ((3 : ℕ) : _)) fun a b n ↦ ?_
  have hv0 : ((3 : ℕ) : ℤ) * b - 1 * ((2 : ℕ) : ℤ) ^ n ≠ 0 := by
    simpa using three_mul_sub_two_pow_ne_zero b n
  obtain ⟨m, A, B, hu, hv, hAB⟩ :=
    exists_pow_mul_not_both_dvd Nat.prime_two (((3 : ℕ) : ℤ) * a - 0 * ((2 : ℕ) : ℤ) ^ n)
      (((3 : ℕ) : ℤ) * b - 1 * ((2 : ℕ) : ℤ) ^ n) (Or.inr hv0)
  have hB0 : B ≠ 0 := right_ne_zero_of_mul (hv ▸ hv0)
  refine one_le_sNorm_sub_of_neg_mod_four_ne_one Nat.prime_two (by decide) (by decide) hd4 hu hv ?_
  have hB2 : 1 ≤ B ^ 2 := by nlinarith [sq_pos_of_ne_zero hB0]
  have hnn : 0 ≤ A ^ 2 + ((13 : ℕ) : ℤ) * B ^ 2 := by positivity
  have habs : ((A ^ 2 + ((13 : ℕ) : ℤ) * B ^ 2).natAbs : ℤ) = A ^ 2 + ((13 : ℕ) : ℤ) * B ^ 2 :=
    Int.natAbs_of_nonneg hnn
  have hnot4 := not_four_dvd_sq_add_mul_sq (d := 13) (by decide) hd4 hAB
  have h3A : (3 : ℤ) ∣ A := by
    have hcopN : Nat.Coprime 3 (2 ^ m) :=
      ((Nat.coprime_primes Nat.prime_three Nat.prime_two).mpr (by decide)).pow_right m
    have hcopZ : IsCoprime (3 : ℤ) ((2 : ℤ) ^ m) := by
      have hcast : ((2 ^ m : ℕ) : ℤ) = (2 : ℤ) ^ m := by push_cast; rfl
      rw [← hcast]
      exact Nat.Coprime.isCoprime hcopN
    have hu_clean : (2 : ℤ) ^ m * A = 3 * a := by
      have hu' : (3 : ℤ) * a - 0 * (2 : ℤ) ^ n = (2 : ℤ) ^ m * A := by simpa using hu
      linarith
    exact hcopZ.dvd_of_dvd_mul_left ⟨a, hu_clean⟩
  by_cases h2 : 2 ∣ (A ^ 2 + ((13 : ℕ) : ℤ) * B ^ 2).natAbs
  · have h2Z : (2 : ℤ) ∣ A ^ 2 + 13 * B ^ 2 := by
      have h1 : (2 : ℤ) ∣ A ^ 2 + ((13 : ℕ) : ℤ) * B ^ 2 :=
        habs ▸ Int.natCast_dvd_natCast.mpr h2
      simpa using h1
    have hA_odd : ¬ (2 : ℤ) ∣ A := by
      intro h2A
      have h2A2 : (2 : ℤ) ∣ A ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left h2A A
      have h2_13B2 : (2 : ℤ) ∣ 13 * B ^ 2 := (dvd_add_right h2A2).mp h2Z
      have hp2_int : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
      rcases hp2_int.dvd_or_dvd h2_13B2 with h2_13 | h2B2
      · omega
      · exact hAB ⟨h2A, hp2_int.dvd_of_dvd_pow h2B2⟩
    have hA0 : A ≠ 0 := fun h0 ↦ hA_odd (h0 ▸ dvd_zero 2)
    obtain ⟨A', hA'⟩ := h3A
    have hA'0 : A' ≠ 0 := right_ne_zero_of_mul (hA' ▸ hA0)
    have hA'2 : 1 ≤ A' ^ 2 := by nlinarith [sq_pos_of_ne_zero hA'0]
    have h22Z : (22 : ℤ) ≤ ((A ^ 2 + ((13 : ℕ) : ℤ) * B ^ 2).natAbs : ℤ) := by
      rw [habs, hA']
      push_cast
      nlinarith
    have h22 : 22 ≤ (A ^ 2 + ((13 : ℕ) : ℤ) * B ^ 2).natAbs := Int.ofNat_le.mp h22Z
    have hmul := mul_stripPrimes_singleton_of_dvd_of_not_sq_dvd Nat.prime_two h2 hnot4
    linarith
  · rw [stripPrimes_singleton_eq_self h2]
    have h13Z : (13 : ℤ) ≤ ((A ^ 2 + ((13 : ℕ) : ℤ) * B ^ 2).natAbs : ℤ) := by
      rw [habs]; push_cast; nlinarith [sq_nonneg A]
    have h13 : 13 ≤ (A ^ 2 + ((13 : ℕ) : ℤ) * B ^ 2).natAbs := Int.ofNat_le.mp h13Z
    linarith

/-- For squarefree `d > 0` with `-(d : ℤ) % 8 ≠ 1`, if `QuadraticAlgebra ℚ (-(d : ℚ)) 0` is
`{2}`-norm-Euclidean then `d ∈ {1, 2, 3, 5, 6, 10, 11, 19}`. -/
theorem mem_list_of_isSNormEuclidean_singleton_two {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd8 : (-(d : ℤ)) % 8 ≠ 1) (hE : IsSNormEuclidean d {2}) :
    d ∈ ({1, 2, 3, 5, 6, 10, 11, 19} : Finset ℕ) := by
  have hd0 : 0 < d := NeZero.pos d
  by_cases hd4 : (-(d : ℤ)) % 4 = 1
  · by_cases hd35 : 35 ≤ d
    · exact absurd hE
        (not_isSNormEuclidean_two_of_neg_mod_four_eq_one_ge_thirtyFive hd4 hd8 hd35)
    · have hd_cases : d = 3 ∨ d = 11 ∨ d = 19 ∨ d = 27 := by omega
      rcases hd_cases with rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · exact absurd hsf (not_squarefree_of_prime_sq_dvd Nat.prime_three ⟨3, rfl⟩)
  · by_cases hd17 : 17 ≤ d
    · exact absurd hE
        (not_isSNormEuclidean_two_of_neg_mod_four_ne_one_ge_seventeen hsf hd4 hd17)
    · have hd_cases : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨
          d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 16 := by omega
      rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · exact absurd hsf (not_squarefree_of_prime_sq_dvd Nat.prime_two ⟨1, rfl⟩)
      · decide
      · decide
      · exact absurd hsf (not_squarefree_of_prime_sq_dvd Nat.prime_two ⟨2, rfl⟩)
      · exact absurd hsf (not_squarefree_of_prime_sq_dvd Nat.prime_three ⟨1, rfl⟩)
      · decide
      · exact absurd hsf (not_squarefree_of_prime_sq_dvd Nat.prime_two ⟨3, rfl⟩)
      · exact absurd hE not_isSNormEuclidean_thirteen_two
      · exact absurd hE not_isSNormEuclidean_fourteen_two
      · exact absurd hsf (not_squarefree_of_prime_sq_dvd Nat.prime_two ⟨4, rfl⟩)

end Papers.arxiv_2203_15223
