module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kaleyski, Kjetil Nesheim,
   Pantelimon Stănică, "An infinite family of 0-APN monomials with two parameters",
   arXiv:2211.13485 (v2), https://arxiv.org/abs/2211.13485. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13485.WelchKasami

import Mathlib.Tactic.LinearCombination

/-!
# Cyclotomic Equivalence of Kasami Inverses to Two-Parameter Exponents

Characterizes when the multiplicative inverse modulo $2^n - 1$ of the Kasami APN exponent
$K_t = 2^{2t} - 2^t + 1$ ($\gcd(n, t) = 1$) lies in the $2$-cyclotomic coset of a two-parameter
exponent $e(l, i) = \sum_{j=0}^{l-1} 2^{ji}$, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.13485».coprime_kasamiExp_two_pow_sub_one`: for odd $n$ and $\gcd(n, t) = 1$,
  the Kasami exponent $K_t = 2^{2t} - 2^t + 1$ is coprime to $2^n - 1$.
* `Papers.«arxiv-2211.13485».kasamiExp_one_inv_mem_cyclotomicCoset`,
  `Papers.«arxiv-2211.13485».kasamiExp_sub_one_inv_mem_cyclotomicCoset`,
  `Papers.«arxiv-2211.13485».cyclotomicCoset_kasamiExp_one_inv_eq`: for odd $n \ge 3$, both
  $K_1^{-1}$ and $K_{n-1}^{-1}$ belong to the $2$-cyclotomic coset of $e((n + 1)/2, 2)$ modulo
  $2^n - 1$, so $K_1^{-1}$ and $K_{n-1}^{-1}$ share the same $2$-cyclotomic coset.
* `Papers.«arxiv-2211.13485».kasamiExp_mul_expFamily_ne_two_pow`,
  `Papers.«arxiv-2211.13485».not_mem_cyclotomicCoset_kasamiExp_inv`: for odd $n > 5$,
  $\gcd(n, t) = 1$, $1 < t < n - 1$, and $0 < i < n$, $e(l, i)$ never lies in the
  $2$-cyclotomic coset of $K_t^{-1}$ modulo $2^n - 1$.
* `Papers.«arxiv-2211.13485».exists_expFamily_mem_cyclotomicCoset_kasamiExp_inv_iff`,
  `Papers.«arxiv-2211.13485».not_isCyclotomicEquivalent_kasamiExp`: complete biconditional
  characterizing when $K_t^{-1}$ lies in the $2$-cyclotomic coset of some $e(l, i)$ ($0 < l, i < n$)
  for odd $n > 5$ and $0 < t < n$ with $\gcd(n, t) = 1$, and full cyclotomic inequivalence of $K_t$
  and $e(l, i)$ for all $t > 2$, $2t < n$, $\gcd(t, n) = 1$, and $\gcd(i, n) \le 2$.
* `Papers.«arxiv-2211.13485».kasamiExp_five_representations`: explicit $e(l, k)$ representations
  of the $n = 5$ exponents $5, 7, 9$, and $25 \bmod 31$.
* `Papers.«arxiv-2211.13485».three_dvd_gcd_kasamiExp_of_even`,
  `Papers.«arxiv-2211.13485».not_coprime_kasamiExp_even_witness`,
  `Papers.«arxiv-2211.13485».kasamiExp_inv_five_counterexample`,
  `Papers.«arxiv-2211.13485».kasamiExp_inv_swapped_pair_counterexample`: counterexamples
  witnessing the necessity of odd $n$, $n > 5$, and the unswapped parameter pair
  $((n + 1)/2, 2)$.

## Source correspondence

* `main.tex` (`arXiv:2211.13485v2`):
  * Section 4.3, `\label{propKasami_inv}` (`main.tex:829-1229`) — Cyclotomic equivalence of the
    inverse Kasami exponent $K_t^{-1}$ to $e(l, i)$ via four-term power-of-two multiset
    compression modulo $2^n - 1$.
  * Section 4.3 (`main.tex:1231-1232`) — Small-dimension $n = 3$ and $n = 5$ representations.

## Formalization notes

* `\label{propKasami_inv}` (`main.tex:832-835`) writes $K_t = 2^{2t} + 2^t - 1$ in the theorem
  statement (corrected to $K_t = 2^{2t} - 2^t + 1$ at `main.tex:837`), omits the standing
  hypotheses that $n$ is odd and $n > 5$ (used explicitly in the proof at `main.tex:862, 887,
  904, 961, 1118, 1171, 1191` and noted in `main.tex:1231-1232`), and writes the swapped parameter
  pair $(2, (n + 1)/2)$ in the theorem statement (`main.tex:834`) whereas the proof
  (`main.tex:842-848`) establishes $((n + 1)/2, 2)$:
  * For even $n > 0$ with $\gcd(n, t) = 1$, $K_t$ is never invertible modulo $2^n - 1$ because
    $3 \mid \gcd(K_t, 2^n - 1)$ (`three_dvd_gcd_kasamiExp_of_even`,
    `not_coprime_kasamiExp_even_witness`).
  * At odd $n = 5$ and $t = 2 \notin \{1, 4\}$, $K_2 = 13$ has $K_2^{-1} \equiv 12 \pmod{31}$ in
    the $2$-cyclotomic coset of $e(2, 1) = 3$ (`kasamiExp_inv_five_counterexample`).
  * At $(n, t) = (5, 1)$, $e(2, (5 + 1)/2) = e(2, 3) = 9$ does not belong to the $2$-cyclotomic
    coset of $K_1^{-1} = 3^{-1}$ modulo $31$ (`kasamiExp_inv_swapped_pair_counterexample`).
-/

public section

namespace Papers.arxiv_2211_13485

/-! ### Kasami coprimality for odd $n$ and boundary cases $t = 1$, $t = n - 1$ -/

private theorem two_pow_self_eq_one_zmod (n : ℕ) : (2 : ZMod (2 ^ n - 1)) ^ n = 1 := by
  have hsub : ((2 ^ n - 1 : ℕ) : ZMod (2 ^ n - 1)) = 0 := ZMod.natCast_self _
  rwa [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    sub_eq_zero] at hsub

private theorem kasamiExp_dvd_two_pow_six_mul_sub_one (t : ℕ) :
    kasamiExp t ∣ 2 ^ (6 * t) - 1 := by
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow (n := t))
  have h2t : 2 ^ (2 * t) = (y + 1) ^ 2 := by rw [mul_comm 2 t, pow_mul, hy]
  have h6t : 2 ^ (6 * t) = (y + 1) ^ 6 := by rw [mul_comm 6 t, pow_mul, hy]
  have hkas : kasamiExp t = y ^ 2 + y + 1 := by
    rw [kasamiExp_def, h2t, hy]
    have hsq : (y + 1) ^ 2 = (y ^ 2 + y) + (y + 1) := by ring
    omega
  refine ⟨(y ^ 3 + 3 * y ^ 2 + 3 * y) * (y + 2), ?_⟩
  rw [h6t, hkas]
  have hpoly : (y + 1) ^ 6 =
      (y ^ 2 + y + 1) * ((y ^ 3 + 3 * y ^ 2 + 3 * y) * (y + 2)) + 1 := by ring
  omega

/-- For odd $n$ and $\gcd(n, t) = 1$, the Kasami exponent $K_t = 2^{2t} - 2^t + 1$ is coprime to
$2^n - 1$. -/
theorem coprime_kasamiExp_two_pow_sub_one {n t : ℕ} (hn : Odd n) (hcop : Nat.Coprime n t) :
    Nat.Coprime (kasamiExp t) (2 ^ n - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd (kasamiExp t) (2 ^ n - 1)
  have hg_dvd6 : g ∣ 2 ^ (6 * t) - 1 :=
    (Nat.gcd_dvd_left _ _).trans (kasamiExp_dvd_two_pow_six_mul_sub_one t)
  have hg_dvd_gcd : g ∣ Nat.gcd (2 ^ (6 * t) - 1) (2 ^ n - 1) :=
    Nat.dvd_gcd hg_dvd6 (Nat.gcd_dvd_right _ _)
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg_dvd_gcd
  have hcop2 : Nat.Coprime 2 n :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hn with ⟨m, rfl⟩; omega)
  have hgcd_eq : Nat.gcd (6 * t) n = Nat.gcd 3 n := by
    calc
      Nat.gcd (6 * t) n = Nat.gcd 6 n := hcop.symm.gcd_mul_right_cancel 6
      _ = Nat.gcd (2 * 3) n := rfl
      _ = Nat.gcd 3 n := hcop2.gcd_mul_left_cancel 3
  rw [hgcd_eq] at hg_dvd_gcd
  rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_left 3 n) with h1 | h3
  · rw [h1] at hg_dvd_gcd
    exact Nat.dvd_one.mp hg_dvd_gcd
  · have h3n : 3 ∣ n := h3 ▸ Nat.gcd_dvd_right 3 n
    have hnot3t : ¬ 3 ∣ t := fun h3t ↦ by
      have hd : 3 ∣ Nat.gcd n t := Nat.dvd_gcd h3n h3t
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hd
      omega
    rw [h3] at hg_dvd_gcd
    change g ∣ 7 at hg_dvd_gcd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hg_dvd_gcd with hg1 | hg7
    · exact hg1
    · exfalso
      have h7k : 7 ∣ kasamiExp t := hg7 ▸ Nat.gcd_dvd_left (kasamiExp t) (2 ^ n - 1)
      have hz0 : ((kasamiExp t : ℕ) : ZMod 7) = 0 := (ZMod.natCast_eq_zero_iff _ 7).mpr h7k
      have hle : 2 ^ t ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [kasamiExp_def, Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one] at hz0
      have hpow7 : (2 : ZMod 7) ^ t = (2 : ZMod 7) ^ (t % 3) := by
        conv_lhs => rw [← Nat.div_add_mod t 3]
        rw [pow_add, pow_mul, show (2 : ZMod 7) ^ 3 = 1 by decide, one_pow, one_mul]
      have hpow7_2 : (2 : ZMod 7) ^ (2 * t) = ((2 : ZMod 7) ^ (t % 3)) ^ 2 := by
        rw [mul_comm 2 t, pow_mul, hpow7]
      rw [hpow7_2, hpow7] at hz0
      have hrem : t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hrem with hr | hr <;> rw [hr] at hz0 <;> revert hz0 <;> decide

/-- For odd $n \ge 3$, $e((n + 1)/2, 2)$ belongs to the $2$-cyclotomic coset of $K_1^{-1}$ modulo
$2^n - 1$. -/
theorem kasamiExp_one_inv_mem_cyclotomicCoset {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    (expFamily ((n + 1) / 2) 2 : ZMod (2 ^ n - 1)) ∈
      ZMod.cyclotomicCoset (2 ^ n - 1) 2 ((kasamiExp 1 : ZMod (2 ^ n - 1))⁻¹) := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3
  let _ : NeZero (2 ^ n - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hn_pos.ne')⟩
  have hk1 : kasamiExp 1 = goldExp 1 := by rw [kasamiExp_def, goldExp_def]; decide
  have hmul : (kasamiExp 1 : ZMod (2 ^ n - 1)) *
      (expFamily ((n + 1) / 2) 2 : ZMod (2 ^ n - 1)) = 1 := by
    rw [hk1]
    simpa using goldExp_mul_expFamily_eq_one hn (Nat.coprime_one_right n)
  have hu : IsUnit (kasamiExp 1 : ZMod (2 ^ n - 1)) :=
    isUnit_of_mul_isUnit_left (hmul.symm ▸ isUnit_one)
  have heq : (expFamily ((n + 1) / 2) 2 : ZMod (2 ^ n - 1)) =
      (kasamiExp 1 : ZMod (2 ^ n - 1))⁻¹ := by
    calc
      (expFamily ((n + 1) / 2) 2 : ZMod (2 ^ n - 1))
        = (kasamiExp 1 : ZMod (2 ^ n - 1))⁻¹ *
            ((kasamiExp 1 : ZMod (2 ^ n - 1)) *
              (expFamily ((n + 1) / 2) 2 : ZMod (2 ^ n - 1))) := by
          rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
      _ = (kasamiExp 1 : ZMod (2 ^ n - 1))⁻¹ := by rw [hmul, mul_one]
  rw [heq]
  exact ZMod.self_mem_cyclotomicCoset _ _ _

/-- For odd $n \ge 3$, $e((n + 1)/2, 2)$ belongs to the $2$-cyclotomic coset of $K_{n-1}^{-1}$
modulo $2^n - 1$. -/
theorem kasamiExp_sub_one_inv_mem_cyclotomicCoset {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    (expFamily ((n + 1) / 2) 2 : ZMod (2 ^ n - 1)) ∈
      ZMod.cyclotomicCoset (2 ^ n - 1) 2 ((kasamiExp (n - 1) : ZMod (2 ^ n - 1))⁻¹) := by
  have hn_pos : 0 < n := by omega
  let _ : NeZero (2 ^ n - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hn_pos.ne')⟩
  have hle : 2 ^ (n - 1) ≤ 2 ^ (2 * (n - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2n : (2 : ZMod (2 ^ n - 1)) ^ n = 1 := two_pow_self_eq_one_zmod n
  have hkas_zmod : (kasamiExp (n - 1) : ZMod (2 ^ n - 1)) =
      (goldExp 1 : ZMod (2 ^ n - 1)) * (2 : ZMod (2 ^ n - 1)) ^ (n - 2) := by
    rw [kasamiExp_def, goldExp_def, Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
    have hp1 : (2 : ZMod (2 ^ n - 1)) ^ (2 * (n - 1)) = (2 : ZMod (2 ^ n - 1)) ^ (n - 2) := by
      rw [show 2 * (n - 1) = n + (n - 2) by omega, pow_add, h2n, one_mul]
    have hp2 : (2 : ZMod (2 ^ n - 1)) ^ (n - 1) = 2 * (2 : ZMod (2 ^ n - 1)) ^ (n - 2) := by
      rw [show n - 1 = 1 + (n - 2) by omega, pow_add, pow_one]
    have hp0 : (1 : ZMod (2 ^ n - 1)) = 4 * (2 : ZMod (2 ^ n - 1)) ^ (n - 2) := by
      have hn2 : (2 : ZMod (2 ^ n - 1)) ^ n = (2 : ZMod (2 ^ n - 1)) ^ (2 + (n - 2)) :=
        congrArg _ (by omega)
      rw [← h2n, hn2, pow_add]
      ring
    rw [hp1, hp2, hp0]
    push_cast
    ring
  have hmul : (kasamiExp (n - 1) : ZMod (2 ^ n - 1)) *
      (expFamily ((n + 1) / 2) 2 : ZMod (2 ^ n - 1)) = (2 : ZMod (2 ^ n - 1)) ^ (n - 2) := by
    have hg1 : (goldExp 1 : ZMod (2 ^ n - 1)) *
        (expFamily ((n + 1) / 2) 2 : ZMod (2 ^ n - 1)) = 1 := by
      simpa using goldExp_mul_expFamily_eq_one hn (Nat.coprime_one_right n)
    calc
      (kasamiExp (n - 1) : ZMod (2 ^ n - 1)) * (expFamily ((n + 1) / 2) 2 : ZMod (2 ^ n - 1))
        = ((goldExp 1 : ZMod (2 ^ n - 1)) * (expFamily ((n + 1) / 2) 2 : ZMod (2 ^ n - 1))) *
            (2 : ZMod (2 ^ n - 1)) ^ (n - 2) := by rw [hkas_zmod]; ring
      _ = (2 : ZMod (2 ^ n - 1)) ^ (n - 2) := by rw [hg1, one_mul]
  have hcop_n1 : Nat.Coprime n (n - 1) := by
    rw [show n = (n - 1) + 1 by omega]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hu : IsUnit (kasamiExp (n - 1) : ZMod (2 ^ n - 1)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (coprime_kasamiExp_two_pow_sub_one hn hcop_n1)
  refine ZMod.mem_cyclotomicCoset.mpr ⟨n - 2, ?_⟩
  rw [Nat.cast_ofNat, ← hmul, ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]

/-- For odd $n \ge 3$, $K_1^{-1}$ and $K_{n-1}^{-1}$ generate the same $2$-cyclotomic coset modulo
$2^n - 1$. -/
theorem cyclotomicCoset_kasamiExp_one_inv_eq {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    ZMod.cyclotomicCoset (2 ^ n - 1) 2 ((kasamiExp 1 : ZMod (2 ^ n - 1))⁻¹) =
      ZMod.cyclotomicCoset (2 ^ n - 1) 2 ((kasamiExp (n - 1) : ZMod (2 ^ n - 1))⁻¹) := by
  have hn_pos : 0 < n := by omega
  let _ : NeZero (2 ^ n - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hn_pos.ne')⟩
  have hcop2 : Nat.Coprime 2 (2 ^ n - 1) := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hdvd
    have hpow : 2 ∣ 2 ^ n := dvd_pow_self 2 hn_pos.ne'
    have h1 : 2 ∣ 2 ^ n - (2 ^ n - 1) := Nat.dvd_sub hpow hdvd
    have hge : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [show 2 ^ n - (2 ^ n - 1) = 1 by omega] at h1
    omega
  have h1 := ZMod.cyclotomicCoset_eq_of_mem hcop2
    (kasamiExp_one_inv_mem_cyclotomicCoset hn hn3)
  have h2 := ZMod.cyclotomicCoset_eq_of_mem hcop2
    (kasamiExp_sub_one_inv_mem_cyclotomicCoset hn hn3)
  exact h1.symm.trans h2

/-! ### Four-element multiset exclusion over `ZMod n` for $1 < t < n - 1$ -/

private theorem pair_eq_iff {R : Type*} {a b c d : R} :
    ({a, b} : Multiset R) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    change a ::ₘ b ::ₘ 0 = c ::ₘ d ::ₘ 0 at h
    have ha : a ∈ (c ::ₘ d ::ₘ 0 : Multiset R) := h ▸ Multiset.mem_cons_self a (b ::ₘ 0)
    rcases Multiset.mem_cons.mp ha with rfl | had
    · exact Or.inl ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right a).mp h)⟩
    · obtain rfl := Multiset.mem_singleton.mp had
      rw [Multiset.cons_swap c a 0] at h
      exact Or.inr ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right a).mp h)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · change a ::ₘ b ::ₘ 0 = b ::ₘ a ::ₘ 0
      exact Multiset.cons_swap a b 0

private theorem triple_eq_of_eq {R : Type*} {a b c x y z : R}
    (h : ({a, b, c} : Multiset R) = {x, y, z}) :
    (a = x ∧ ({b, c} : Multiset R) = {y, z}) ∨
    (a = y ∧ ({b, c} : Multiset R) = {x, z}) ∨
    (a = z ∧ ({b, c} : Multiset R) = {x, y}) := by
  change a ::ₘ b ::ₘ {c} = x ::ₘ y ::ₘ {z} at h
  have ha : a ∈ (x ::ₘ y ::ₘ {z} : Multiset R) := h ▸ Multiset.mem_cons_self a (b ::ₘ {c})
  rcases Multiset.mem_cons.mp ha with rfl | hayz
  · exact Or.inl ⟨rfl, (Multiset.cons_inj_right a).mp h⟩
  · rcases Multiset.mem_cons.mp hayz with rfl | haz
    · rw [Multiset.cons_swap x a {z}] at h
      exact Or.inr (Or.inl ⟨rfl, (Multiset.cons_inj_right a).mp h⟩)
    · obtain rfl := Multiset.mem_singleton.mp haz
      have hswap : (x ::ₘ y ::ₘ {a} : Multiset R) = a ::ₘ x ::ₘ {y} :=
        (congrArg (x ::ₘ ·) (Multiset.cons_swap y a 0)).trans (Multiset.cons_swap x a {y})
      rw [hswap] at h
      exact Or.inr (Or.inr ⟨rfl, (Multiset.cons_inj_right a).mp h⟩)

private theorem quad_eq_of_eq {R : Type*} {a b c d x y z w : R}
    (h : ({a, b, c, d} : Multiset R) = {x, y, z, w}) :
    (a = x ∧ ({b, c, d} : Multiset R) = {y, z, w}) ∨
    (a = y ∧ ({b, c, d} : Multiset R) = {x, z, w}) ∨
    (a = z ∧ ({b, c, d} : Multiset R) = {x, y, w}) ∨
    (a = w ∧ ({b, c, d} : Multiset R) = {x, y, z}) := by
  change a ::ₘ b ::ₘ c ::ₘ {d} = x ::ₘ y ::ₘ z ::ₘ {w} at h
  have ha : a ∈ (x ::ₘ y ::ₘ z ::ₘ {w} : Multiset R) :=
    h ▸ Multiset.mem_cons_self a (b ::ₘ c ::ₘ {d})
  rcases Multiset.mem_cons.mp ha with rfl | h1
  · exact Or.inl ⟨rfl, (Multiset.cons_inj_right a).mp h⟩
  · rcases Multiset.mem_cons.mp h1 with rfl | h2
    · rw [Multiset.cons_swap x a (z ::ₘ {w})] at h
      exact Or.inr (Or.inl ⟨rfl, (Multiset.cons_inj_right a).mp h⟩)
    · rcases Multiset.mem_cons.mp h2 with rfl | h3
      · have hswap : (x ::ₘ y ::ₘ a ::ₘ {w} : Multiset R) = a ::ₘ x ::ₘ y ::ₘ {w} :=
          (congrArg (x ::ₘ ·) (Multiset.cons_swap y a {w})).trans
            (Multiset.cons_swap x a (y ::ₘ {w}))
        rw [hswap] at h
        exact Or.inr (Or.inr (Or.inl ⟨rfl, (Multiset.cons_inj_right a).mp h⟩))
      · obtain rfl := Multiset.mem_singleton.mp h3
        have hs1 : (y ::ₘ z ::ₘ {a} : Multiset R) = a ::ₘ y ::ₘ {z} :=
          (congrArg (y ::ₘ ·) (Multiset.cons_swap z a 0)).trans (Multiset.cons_swap y a {z})
        have hs2 : (x ::ₘ y ::ₘ z ::ₘ {a} : Multiset R) = a ::ₘ x ::ₘ y ::ₘ {z} :=
          (congrArg (x ::ₘ ·) hs1).trans (Multiset.cons_swap x a (y ::ₘ {z}))
        rw [hs2] at h
        exact Or.inr (Or.inr (Or.inr ⟨rfl, (Multiset.cons_inj_right a).mp h⟩))

private theorem triple_dup_cases {R : Type*} {a b c u s : R}
    (h : ({a, b, c} : Multiset R) = {u, u, s}) :
    (u = a ∧ u = b ∧ c = s) ∨ (u = a ∧ u = c ∧ b = s) ∨ (u = b ∧ u = c ∧ a = s) := by
  rcases triple_eq_of_eq h.symm with ⟨hu, hp⟩ | ⟨hu, hp⟩ | ⟨hu, hp⟩
  · rcases pair_eq_iff.mp hp with ⟨hu2, hs⟩ | ⟨hu2, hs⟩
    · exact Or.inl ⟨hu, hu2, hs.symm⟩
    · exact Or.inr (Or.inl ⟨hu, hu2, hs.symm⟩)
  · rcases pair_eq_iff.mp hp with ⟨hu2, hs⟩ | ⟨hu2, hs⟩
    · exact Or.inl ⟨hu2, hu, hs.symm⟩
    · exact Or.inr (Or.inr ⟨hu, hu2, hs.symm⟩)
  · rcases pair_eq_iff.mp hp with ⟨hu2, hs⟩ | ⟨hu2, hs⟩
    · exact Or.inr (Or.inl ⟨hu2, hu, hs.symm⟩)
    · exact Or.inr (Or.inr ⟨hu2, hu, hs.symm⟩)

private theorem quad_dup_of_ne_ne {R : Type*} {a b c d u p q : R}
    (h : ({a, b, c, d} : Multiset R) = {u, u, p, q}) (ha : a ≠ u) (hb : b ≠ u) :
    c = u ∧ d = u ∧ ({a, b} : Multiset R) = {p, q} := by
  rcases quad_eq_of_eq h.symm with ⟨hu, ht⟩ | ⟨hu, ht⟩ | ⟨hu, ht⟩ | ⟨hu, ht⟩
  · exact False.elim (ha hu.symm)
  · exact False.elim (hb hu.symm)
  · rcases triple_eq_of_eq ht with ⟨hu2, _⟩ | ⟨hu2, _⟩ | ⟨hu2, hp⟩
    · exact False.elim (ha hu2.symm)
    · exact False.elim (hb hu2.symm)
    · exact ⟨hu.symm, hu2.symm, hp.symm⟩
  · rcases triple_eq_of_eq ht with ⟨hu2, _⟩ | ⟨hu2, _⟩ | ⟨hu2, hp⟩
    · exact False.elim (ha hu2.symm)
    · exact False.elim (hb hu2.symm)
    · exact ⟨hu2.symm, hu.symm, hp.symm⟩

private theorem quad_cancel_dup {R : Type*} {a b c d u p q : R}
    (h : ({a, b, c, d} : Multiset R) = {u, u, p, q}) (ha : a = u) (hb : b = u) :
    ({c, d} : Multiset R) = {p, q} := by
  rw [ha, hb] at h
  change u ::ₘ u ::ₘ c ::ₘ {d} = u ::ₘ u ::ₘ p ::ₘ {q} at h
  exact (Multiset.cons_inj_right u).mp ((Multiset.cons_inj_right u).mp h)

private theorem quad_perm_12 {R : Type*} (a b c d : R) :
    ({a, b, c, d} : Multiset R) = {a, c, b, d} := by
  change a ::ₘ b ::ₘ c ::ₘ {d} = a ::ₘ c ::ₘ b ::ₘ {d}
  exact congrArg (a ::ₘ ·) (Multiset.cons_swap b c {d})

private theorem quad_perm_201 {R : Type*} (a b c d : R) :
    ({a, b, c, d} : Multiset R) = {c, a, b, d} := by
  change a ::ₘ b ::ₘ c ::ₘ {d} = c ::ₘ a ::ₘ b ::ₘ {d}
  exact (congrArg (a ::ₘ ·) (Multiset.cons_swap b c {d})).trans
    (Multiset.cons_swap a c (b ::ₘ {d}))

private theorem quad_perm_120 {R : Type*} (a b c d : R) :
    ({a, b, c, d} : Multiset R) = {b, c, a, d} := by
  change a ::ₘ b ::ₘ c ::ₘ {d} = b ::ₘ c ::ₘ a ::ₘ {d}
  exact (Multiset.cons_swap a b (c ::ₘ {d})).trans
    (congrArg (b ::ₘ ·) (Multiset.cons_swap a c {d}))

private theorem quad_perm_210 {R : Type*} (a b c d : R) :
    ({a, b, c, d} : Multiset R) = {c, b, a, d} := by
  change a ::ₘ b ::ₘ c ::ₘ {d} = c ::ₘ b ::ₘ a ::ₘ {d}
  exact (quad_perm_120 a b c d).trans (Multiset.cons_swap b c (a ::ₘ {d}))

private theorem natCast_ne_zero_of_pos_lt {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ((k : ℕ) : ZMod n) ≠ 0 :=
  fun h ↦ Nat.not_dvd_of_pos_of_lt hk0 hkn ((ZMod.natCast_eq_zero_iff k n).mp h)

private theorem mul_unit_ne_zero {n : ℕ} {c τ : ZMod n} (hc : c ≠ 0) (hτ : IsUnit τ) :
    c * τ ≠ 0 :=
  fun h ↦ hc (hτ.mul_left_eq_zero.mp h)

private theorem small_zmod_ne_zero {n : ℕ} (hn7 : 7 ≤ n) {τ : ZMod n} (hτ_unit : IsUnit τ) :
    (1 : ZMod n) ≠ 0 ∧ (2 : ZMod n) ≠ 0 ∧ (3 : ZMod n) ≠ 0 ∧
    (4 : ZMod n) ≠ 0 ∧ (5 : ZMod n) ≠ 0 ∧ (6 : ZMod n) ≠ 0 ∧
    τ ≠ 0 ∧ 2 * τ ≠ 0 ∧ 3 * τ ≠ 0 ∧ 4 * τ ≠ 0 := by
  have h1 : (1 : ZMod n) ≠ 0 := by
    rw [← Nat.cast_one]; exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have h2 : (2 : ZMod n) ≠ 0 := by
    rw [← Nat.cast_ofNat]; exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have h3 : (3 : ZMod n) ≠ 0 := by
    rw [← Nat.cast_ofNat]; exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have h4 : (4 : ZMod n) ≠ 0 := by
    rw [← Nat.cast_ofNat]; exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have h5 : (5 : ZMod n) ≠ 0 := by
    rw [← Nat.cast_ofNat]; exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have h6 : (6 : ZMod n) ≠ 0 := by
    rw [← Nat.cast_ofNat]; exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hτ0 : τ ≠ 0 := by simpa using mul_unit_ne_zero h1 hτ_unit
  exact ⟨h1, h2, h3, h4, h5, h6, hτ0, mul_unit_ne_zero h2 hτ_unit,
    mul_unit_ne_zero h3 hτ_unit, mul_unit_ne_zero h4 hτ_unit⟩

private theorem y_triple_dup_cases {n : ℕ} {τ ρ v s : ZMod n} (h2τ : 2 * τ ≠ 0)
    (h : ({2 * τ, τ + ρ, 0} : Multiset (ZMod n)) = {v, v, s}) :
    (ρ = τ ∧ v = 2 * τ ∧ s = 0) ∨ (ρ = -τ ∧ v = 0 ∧ s = 2 * τ) := by
  rcases triple_dup_cases h with ⟨hv1, hv2, hs⟩ | ⟨hv1, hv2, _⟩ | ⟨hv1, hv2, hs⟩
  · exact Or.inl ⟨by linear_combination hv1 - hv2, hv1, hs.symm⟩
  · exact False.elim (h2τ (hv1.symm.trans hv2))
  · exact Or.inr ⟨by linear_combination hv2 - hv1, hv2, hs.symm⟩

private theorem x_triple_dup_cases {n : ℕ} {τ ρ u s : ZMod n} (h2τ : 2 * τ ≠ 0)
    (h : ({2 * τ + ρ, ρ, τ} : Multiset (ZMod n)) = {u, u, s}) :
    (ρ = -τ ∧ u = τ ∧ s = -τ) ∨ (ρ = τ ∧ u = τ ∧ s = 3 * τ) := by
  rcases triple_dup_cases h with ⟨hu1, hu2, _⟩ | ⟨hu1, hu2, hs⟩ | ⟨hu1, hu2, hs⟩
  · exact False.elim (h2τ (by linear_combination hu2 - hu1))
  · have hρ : ρ = -τ := by linear_combination hu2 - hu1
    exact Or.inl ⟨hρ, hu2, by linear_combination -hs + hρ⟩
  · have hρ : ρ = τ := by linear_combination hu2 - hu1
    exact Or.inr ⟨hρ, hu2, by linear_combination -hs + hρ⟩

private theorem kasami_four_multiset_ne {n : ℕ} (hn7 : 7 ≤ n)
    (τ ρ α ι : ZMod n) (hτ_unit : IsUnit τ) (hρ : ρ ≠ 0) :
    ({2 * τ + ρ, ρ, τ, α} : Multiset (ZMod n)) ≠ {2 * τ, τ + ρ, α + ι, 0} := by
  obtain ⟨_, _, _, _, _, _, hτ0, _, _, h4τ⟩ := small_zmod_ne_zero hn7 hτ_unit
  intro hEq
  rw [quad_perm_201 (2 * τ + ρ) ρ τ α] at hEq
  rcases quad_eq_of_eq hEq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ht⟩ | ⟨h, _⟩
  · exact hτ0 (by linear_combination -h)
  · exact hρ (by linear_combination -h)
  · rcases triple_eq_of_eq ht.symm with ⟨h2, _⟩ | ⟨h2, hp⟩ | ⟨_, hp⟩
    · exact hρ (by linear_combination -h2)
    · rcases pair_eq_iff.mp hp with ⟨h3, _⟩ | ⟨_, h3⟩
      · exact hτ0 (by linear_combination -h3)
      · exact h4τ (by linear_combination h2 - h3)
    · rcases pair_eq_iff.mp hp with ⟨_, h3⟩ | ⟨h3, _⟩
      · exact hρ h3.symm
      · exact hτ0 (by linear_combination h3)
  · exact hτ0 h

private theorem not_kasami_four_multiset_case2_sub {n : ℕ} (hn7 : 7 ≤ n)
    (τ ρ α w u v : ZMod n) (hτ_unit : IsUnit τ) (hτ1 : τ ≠ 1) (hτ_neg1 : τ ≠ -1)
    (hρ : ρ ≠ 0) (hvα : v ≠ α)
    (hX : ({2 * τ + ρ, ρ, τ, α} : Multiset (ZMod n)) = {w, u, u, v + 1})
    (ht : ({2 * τ, τ + ρ, 0} : Multiset (ZMod n)) = {w, v, u + 1}) : False := by
  obtain ⟨h10, _, _, _, _, _, hτ0, h2τ, h3τ, _⟩ := small_zmod_ne_zero hn7 hτ_unit
  rcases triple_eq_of_eq ht.symm with ⟨hw, hp⟩ | ⟨hw, hp⟩ | ⟨hw, hp⟩
  · -- w = 2 * τ, {v, u + 1} = {τ + ρ, 0}
    rcases quad_eq_of_eq hX.symm with ⟨hwx, _⟩ | ⟨hwx, htx⟩ | ⟨hwx, _⟩ | ⟨hwx, htx⟩
    · exact hρ (by linear_combination -hwx + hw)
    · have hρ2 : ρ = 2 * τ := by linear_combination -hwx + hw
      have htx' : ({4 * τ, τ, α} : Multiset (ZMod n)) = {u, u, v + 1} := by
        have hp1 : 2 * τ + ρ = 4 * τ := by linear_combination hρ2
        rw [← hp1]
        exact htx.symm
      rcases triple_dup_cases htx' with ⟨hu1, hu2, _⟩ | ⟨hu1, _, hv1⟩ | ⟨hu1, _, hv1⟩
      · exact h3τ (by linear_combination -hu1 + hu2)
      · rcases pair_eq_iff.mp hp with ⟨hv2, hu3⟩ | ⟨_, hu3⟩
        · exact h10 (by linear_combination hu1 - 2 * hv1 - 2 * hv2 - hu3 - 2 * hρ2)
        · exact hτ_neg1 (by linear_combination -hu1 + hu3 + hρ2)
      · rcases pair_eq_iff.mp hp with ⟨_, hu3⟩ | ⟨hv2, hu3⟩
        · exact hτ_neg1 (by linear_combination -hu1 + hu3)
        · exact h10 (by linear_combination hv1 - 2 * hu1 + 2 * hu3 + 2 * hρ2 + hv2)
    · exact hτ0 (by linear_combination hwx - hw)
    · rcases x_triple_dup_cases h2τ htx.symm with ⟨hρτ, hu, _⟩ | ⟨hρτ, hu, _⟩
      · rcases pair_eq_iff.mp hp with ⟨_, hu3⟩ | ⟨_, hu3⟩
        · exact hτ_neg1 (by linear_combination -hu + hu3)
        · exact hτ_neg1 (by linear_combination -hu + hu3 + hρτ)
      · rcases pair_eq_iff.mp hp with ⟨hv2, _⟩ | ⟨_, hu3⟩
        · exact hvα (by linear_combination hv2 + hρτ + hwx - hw)
        · exact hτ1 (by linear_combination hu - hu3 - hρτ)
  · -- w = τ + ρ, {v, u + 1} = {2 * τ, 0}
    rcases quad_eq_of_eq hX.symm with ⟨hwx, _⟩ | ⟨hwx, _⟩ | ⟨hwx, _⟩ | ⟨hwx, htx⟩
    · exact hτ0 (by linear_combination -hwx + hw)
    · exact hτ0 (by linear_combination hwx - hw)
    · exact hρ (by linear_combination hwx - hw)
    · rcases x_triple_dup_cases h2τ htx.symm with ⟨hρτ, hu, _⟩ | ⟨hρτ, hu, _⟩
      · rcases pair_eq_iff.mp hp with ⟨_, hu3⟩ | ⟨hv2, _⟩
        · exact hτ_neg1 (by linear_combination -hu + hu3)
        · exact hvα (by linear_combination hv2 - hρτ + hwx - hw)
      · rcases pair_eq_iff.mp hp with ⟨hv2, _⟩ | ⟨_, hu3⟩
        · exact hvα (by linear_combination hv2 - hρτ + hwx - hw)
        · exact hτ1 (by linear_combination hu - hu3)
  · -- w = 0, {v, u + 1} = {2 * τ, τ + ρ}
    rcases quad_eq_of_eq hX.symm with ⟨hwx, htx⟩ | ⟨hwx, _⟩ | ⟨hwx, _⟩ | ⟨hwx, htx⟩
    · have hρ2 : ρ = -2 * τ := by linear_combination -hwx + hw
      have htx' : ({-2 * τ, τ, α} : Multiset (ZMod n)) = {u, u, v + 1} := by
        rw [← hρ2]
        exact htx.symm
      rcases triple_dup_cases htx' with ⟨hu1, hu2, _⟩ | ⟨hu1, _, hv1⟩ | ⟨hu1, _, hv1⟩
      · exact h3τ (by linear_combination hu1 - hu2)
      · rcases pair_eq_iff.mp hp with ⟨_, hu3⟩ | ⟨hv2, hu3⟩
        · exact hτ1 (by linear_combination hu1 - hu3 - hρ2)
        · exact h10 (by linear_combination hu1 - 2 * hv1 - 2 * hv2 - hu3 - 2 * hρ2)
      · rcases pair_eq_iff.mp hp with ⟨hv2, hu3⟩ | ⟨_, hu3⟩
        · exact h10 (by linear_combination -2 * hu1 + hv1 + hv2 + 2 * hu3 + 2 * hρ2)
        · exact hτ1 (by linear_combination hu1 - hu3)
    · exact hρ (hwx.symm.trans hw)
    · exact hτ0 (hwx.symm.trans hw)
    · rcases x_triple_dup_cases h2τ htx.symm with ⟨hρτ, hu, _⟩ | ⟨hρτ, hu, _⟩
      · rcases pair_eq_iff.mp hp with ⟨_, hu3⟩ | ⟨hv2, _⟩
        · exact hτ_neg1 (by linear_combination -hu + hu3 + hρτ)
        · exact hvα (by linear_combination hv2 + hρτ + hwx - hw)
      · rcases pair_eq_iff.mp hp with ⟨_, hu3⟩ | ⟨_, hu3⟩
        · exact hτ1 (by linear_combination hu - hu3 - hρτ)
        · exact hτ1 (by linear_combination hu - hu3)

private theorem not_kasami_four_multiset_case2 {n : ℕ} (hn7 : 7 ≤ n)
    (τ ρ α ι : ZMod n) (hτ_unit : IsUnit τ) (hτ1 : τ ≠ 1) (hτ_neg1 : τ ≠ -1)
    (hρ : ρ ≠ 0) (hι : ι ≠ 0) :
    ¬ ∃ w u v : ZMod n,
      ({2 * τ + ρ, ρ, τ, α} : Multiset (ZMod n)) = {w, u, u, v + 1} ∧
      ({2 * τ, τ + ρ, α + ι, 0} : Multiset (ZMod n)) = {w, v, v, u + 1} := by
  obtain ⟨_, _, _, _, _, _, hτ0, h2τ, h3τ, _⟩ := small_zmod_ne_zero hn7 hτ_unit
  rintro ⟨w, u, v, hX, hY⟩
  have hY' : ({α + ι, 2 * τ, τ + ρ, 0} : Multiset (ZMod n)) = {w, v, v, u + 1} :=
    (quad_perm_201 (2 * τ) (τ + ρ) (α + ι) 0).symm.trans hY
  have hX_dup : ({2 * τ + ρ, ρ, τ, α} : Multiset (ZMod n)) = {u, u, w, v + 1} :=
    hX.trans (quad_perm_120 w u u (v + 1))
  rcases quad_eq_of_eq hY' with ⟨_, ht⟩ | ⟨hβ, ht⟩ | ⟨hβ, ht⟩ | ⟨_, ht⟩
  · -- Subcase 2A: α + ι = w, {2*τ, τ + ρ, 0} = {v, v, u + 1}
    rcases y_triple_dup_cases h2τ ht with ⟨hρτ, hv, hu1⟩ | ⟨hρτ, hv, hu1⟩
    · have hu : u = -1 := by linear_combination hu1
      have hX1 : ({τ, τ, 3 * τ, α} : Multiset (ZMod n)) = {u, u, w, v + 1} := by
        have hp : 2 * τ + ρ = 3 * τ := by linear_combination hρτ
        rw [hp, hρτ, quad_perm_120 (3 * τ) τ τ α] at hX_dup
        exact hX_dup
      have htu : τ ≠ u := fun h ↦ hτ_neg1 (h.trans hu)
      obtain ⟨_, _, hp⟩ := quad_dup_of_ne_ne hX1 htu htu
      rcases pair_eq_iff.mp hp with ⟨_, h2⟩ | ⟨h2, _⟩
      · exact hτ_neg1 (by linear_combination -h2 - hv)
      · exact hτ_neg1 (by linear_combination -h2 - hv)
    · have hu : u = 2 * τ - 1 := by linear_combination hu1
      have hX1 : ({τ, τ, -τ, α} : Multiset (ZMod n)) = {u, u, w, v + 1} := by
        have hp : 2 * τ + ρ = τ := by linear_combination hρτ
        rw [hp, hρτ, quad_perm_12 τ (-τ) τ α] at hX_dup
        exact hX_dup
      have htu : τ ≠ u := fun h ↦ hτ1 (by linear_combination -h - hu)
      obtain ⟨_, _, hp⟩ := quad_dup_of_ne_ne hX1 htu htu
      rcases pair_eq_iff.mp hp with ⟨_, h2⟩ | ⟨h2, _⟩
      · exact hτ1 (by linear_combination h2 + hv)
      · exact hτ1 (by linear_combination h2 + hv)
  · exact not_kasami_four_multiset_case2_sub hn7 τ ρ α w u v hτ_unit hτ1 hτ_neg1 hρ
      (fun h ↦ hι (by linear_combination hβ + h)) hX ht
  · exact not_kasami_four_multiset_case2_sub hn7 τ ρ α w u v hτ_unit hτ1 hτ_neg1 hρ
      (fun h ↦ hι (by linear_combination hβ + h)) hX ht
  · -- Subcase 2B: α + ι = u + 1, {2*τ, τ + ρ, 0} = {w, v, v}
    have ht' : ({2 * τ, τ + ρ, 0} : Multiset (ZMod n)) = {v, v, w} := by
      change (2 * τ) ::ₘ (τ + ρ) ::ₘ {0} = v ::ₘ v ::ₘ {w}
      exact ht.trans ((Multiset.cons_swap w v {v}).trans
        (congrArg (v ::ₘ ·) (Multiset.cons_swap w v 0)))
    rcases y_triple_dup_cases h2τ ht' with ⟨hρτ, hv, hw⟩ | ⟨hρτ, hv, hw⟩
    · rcases quad_eq_of_eq hX.symm with ⟨hwx, _⟩ | ⟨hwx, _⟩ | ⟨hwx, _⟩ | ⟨_, htx⟩
      · exact h3τ (by linear_combination -hwx + hw - hρτ)
      · exact hτ0 (by linear_combination -hwx + hw - hρτ)
      · exact hτ0 (by linear_combination -hwx + hw)
      · rcases x_triple_dup_cases h2τ htx.symm with ⟨hρ2, _, _⟩ | ⟨_, _, hs⟩
        · exact h2τ (by linear_combination -hρτ + hρ2)
        · exact hτ1 (by linear_combination -hs + hv)
    · rcases quad_eq_of_eq hX.symm with ⟨hwx, _⟩ | ⟨hwx, _⟩ | ⟨hwx, _⟩ | ⟨_, htx⟩
      · exact hτ0 (by linear_combination hwx - hw + hρτ)
      · exact h3τ (by linear_combination hwx - hw + hρτ)
      · exact hτ0 (by linear_combination hwx - hw)
      · rcases x_triple_dup_cases h2τ htx.symm with ⟨_, _, hs⟩ | ⟨hρ2, _, _⟩
        · exact hτ_neg1 (by linear_combination hs - hv)
        · exact h2τ (by linear_combination hρτ - hρ2)

private theorem not_kasami_four_multiset_case3_sub {n : ℕ} (hn7 : 7 ≤ n)
    (τ ρ α u v : ZMod n) (hτ_unit : IsUnit τ) (hτ1 : τ ≠ 1) (hτ_neg1 : τ ≠ -1)
    (hX : ({2 * τ + ρ, ρ, τ, α} : Multiset (ZMod n)) = {u, u, u + 1, v + 2})
    (ht : ({2 * τ, τ + ρ, 0} : Multiset (ZMod n)) = {v, v + 1, u + 2}) : False := by
  obtain ⟨h10, h20, h30, h40, h50, h60, hτ0, _, _, _⟩ := small_zmod_ne_zero hn7 hτ_unit
  have ht0 : ({0, 2 * τ, τ + ρ} : Multiset (ZMod n)) = {v, v + 1, u + 2} := by
    change 0 ::ₘ (2 * τ) ::ₘ {τ + ρ} = v ::ₘ (v + 1) ::ₘ {u + 2}
    have hs : ((2 * τ) ::ₘ (τ + ρ) ::ₘ {0} : Multiset (ZMod n)) = 0 ::ₘ (2 * τ) ::ₘ {τ + ρ} :=
      (congrArg ((2 * τ) ::ₘ ·) (Multiset.cons_swap (τ + ρ) 0 0)).trans
        (Multiset.cons_swap (2 * τ) 0 {τ + ρ})
    exact hs.symm.trans ht
  rcases triple_eq_of_eq ht0 with ⟨hz, hp⟩ | ⟨hz, hp⟩ | ⟨hz, hp⟩
  · -- v = 0, {2 * τ, τ + ρ} = {1, u + 2}
    rcases pair_eq_iff.mp hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · have hp1' : 2 * τ = 1 := by linear_combination hp1 - hz
      have ha_ne : 2 * τ + ρ ≠ u := fun h ↦ h50 (by linear_combination 2 * h - hp1' - 2 * hp2)
      have hb_ne : ρ ≠ u := fun h ↦ h30 (by linear_combination 2 * h + hp1' - 2 * hp2)
      obtain ⟨_, _, hpq⟩ := quad_dup_of_ne_ne hX ha_ne hb_ne
      rcases pair_eq_iff.mp hpq with ⟨hq1, _⟩ | ⟨_, hq2⟩
      · exact h30 (by linear_combination 2 * hq1 - hp1' - 2 * hp2)
      · exact hτ1 (by linear_combination -hq2 + hp2)
    · have hp2' : τ + ρ = 1 := by linear_combination hp2 - hz
      by_cases ha : 2 * τ + ρ = u
      · have hτ3 : τ = 3 := by linear_combination -ha + hp1 + hp2'
        have hX' : ({ρ, τ, 2 * τ + ρ, α} : Multiset (ZMod n)) = {4, 4, 5, 2} := by
          have hu4 : u = 4 := by linear_combination -hp1 + 2 * hτ3
          have hv2 : v + 2 = 2 := by linear_combination -hz
          have hu5 : u + 1 = 5 := by linear_combination hu4
          rw [← quad_perm_120 (2 * τ + ρ) ρ τ α, hX, hu5, hu4, hv2]
        have hr_ne : ρ ≠ 4 := fun h ↦ h60 (by linear_combination -h - hτ3 + hp2')
        have ht_ne : τ ≠ 4 := fun h ↦ h10 (by linear_combination hτ3 - h)
        obtain ⟨_, _, hpq⟩ := quad_dup_of_ne_ne hX' hr_ne ht_ne
        rcases pair_eq_iff.mp hpq with ⟨_, hq2⟩ | ⟨_, hq2⟩
        · exact h10 (by linear_combination hq2 - hτ3)
        · exact h20 (by linear_combination hτ3 - hq2)
      · by_cases hc : τ = u
        · have hτ2 : τ = 2 := by linear_combination -hc + hp1
          have hu2 : u = 2 := by linear_combination -hp1 + 2 * hτ2
          have hX' : ({2 * τ + ρ, ρ, τ, α} : Multiset (ZMod n)) = {2, 2, 3, 2} := by
            have hv2 : v + 2 = 2 := by linear_combination -hz
            have hu3 : u + 1 = 3 := by linear_combination hu2
            rwa [hu3, hu2, hv2] at hX
          have ha2 : 2 * τ + ρ ≠ 2 := hu2 ▸ ha
          have hr_ne : ρ ≠ 2 := fun h ↦ h30 (by linear_combination -h - hτ2 + hp2')
          obtain ⟨_, _, hpq⟩ := quad_dup_of_ne_ne hX' ha2 hr_ne
          rcases pair_eq_iff.mp hpq with ⟨_, hq2⟩ | ⟨hq1, _⟩
          · exact hr_ne hq2
          · exact ha2 hq1
        · rw [quad_perm_12 (2 * τ + ρ) ρ τ α] at hX
          obtain ⟨_, _, hpq⟩ := quad_dup_of_ne_ne hX ha hc
          rcases pair_eq_iff.mp hpq with ⟨_, hq2⟩ | ⟨hq1, _⟩
          · exact hc (by linear_combination -hq2 + hp1 + hz)
          · exact hτ1 (by linear_combination hq1 - hp2' - hz)
  · -- v = -1, {2 * τ, τ + ρ} = {v, u + 2}
    rcases pair_eq_iff.mp hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · have ha_ne : 2 * τ + ρ ≠ u := fun h ↦ hτ1 (by linear_combination -h + hp1 + hp2 - hz)
      have hb_ne : ρ ≠ u := fun h ↦ h50 (by linear_combination 2 * h + hp1 - 2 * hp2 - hz)
      obtain ⟨hcu, _, hpq⟩ := quad_dup_of_ne_ne hX ha_ne hb_ne
      rcases pair_eq_iff.mp hpq with ⟨_, hq2⟩ | ⟨_, hq2⟩
      · exact h10 (by linear_combination hq2 + hcu - hp2 - hz)
      · exact hτ1 (by linear_combination -hq2 + hp2)
    · have ha_ne : 2 * τ + ρ ≠ u := fun h ↦ hτ1 (by linear_combination -h + hp1 + hp2 - hz)
      by_cases hc : τ = u
      · have hτ2 : τ = 2 := by linear_combination -hc + hp1
        have hu2 : u = 2 := by linear_combination -hp1 + 2 * hτ2
        have hX' : ({2 * τ + ρ, ρ, τ, α} : Multiset (ZMod n)) = {2, 2, 3, 1} := by
          have hv1 : v + 2 = 1 := by linear_combination -hz
          have hu3 : u + 1 = 3 := by linear_combination hu2
          rwa [hu3, hu2, hv1] at hX
        have ha2 : 2 * τ + ρ ≠ 2 := hu2 ▸ ha_ne
        have hr_ne : ρ ≠ 2 := fun h ↦ h50 (by linear_combination -h - hτ2 + hp2 - hz)
        obtain ⟨_, _, hpq⟩ := quad_dup_of_ne_ne hX' ha2 hr_ne
        rcases pair_eq_iff.mp hpq with ⟨hq1, _⟩ | ⟨_, hq2⟩
        · exact h20 (by linear_combination -hq1 + hτ2 + hp2 - hz)
        · exact h60 (by linear_combination -hq2 - hτ2 + hp2 - hz)
      · rw [quad_perm_12 (2 * τ + ρ) ρ τ α] at hX
        obtain ⟨_, _, hpq⟩ := quad_dup_of_ne_ne hX ha_ne hc
        rcases pair_eq_iff.mp hpq with ⟨_, hq2⟩ | ⟨hq1, _⟩
        · exact hτ1 (by linear_combination hq2 - hz)
        · exact hc (by linear_combination -hq1 + hp1 + hp2)
  · -- u = -2, {2 * τ, τ + ρ} = {v, v + 1}
    have hu : u = -2 := by linear_combination -hz
    rcases pair_eq_iff.mp hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · have hρ1 : ρ = τ + 1 := by linear_combination hp2 - hp1
      by_cases hc : τ = u
      · have hτ_m2 : τ = -2 := hc.trans hu
        have hX' : ({2 * τ + ρ, ρ, τ, α} : Multiset (ZMod n)) = {-2, -2, -1, -2} := by
          have hv2 : v + 2 = -2 := by linear_combination -hp1 + 2 * hτ_m2
          have hu1 : u + 1 = -1 := by linear_combination hu
          rwa [hu1, hu, hv2] at hX
        have ha_ne : 2 * τ + ρ ≠ -2 := fun h ↦ h30 (by linear_combination -h + hρ1 + 3 * hτ_m2)
        have hb_ne : ρ ≠ -2 := fun h ↦ h10 (by linear_combination h - hρ1 - hτ_m2)
        obtain ⟨_, _, hpq⟩ := quad_dup_of_ne_ne hX' ha_ne hb_ne
        rcases pair_eq_iff.mp hpq with ⟨_, hq2⟩ | ⟨hq1, _⟩
        · exact hb_ne hq2
        · exact ha_ne hq1
      · by_cases hb : ρ = u
        · have hτ_m3 : τ = -3 := by linear_combination -hρ1 + hb + hu
          rw [quad_perm_210 (2 * τ + ρ) ρ τ α] at hX
          rcases quad_eq_of_eq hX with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact hc h
          · exact hc h
          · exact h20 (by linear_combination -h + hτ_m3 - hu)
          · exact h10 (by linear_combination h - hp1 + hτ_m3)
        · rw [quad_perm_120 (2 * τ + ρ) ρ τ α] at hX
          obtain ⟨_, _, hpq⟩ := quad_dup_of_ne_ne hX hb hc
          rcases pair_eq_iff.mp hpq with ⟨hq1, _⟩ | ⟨_, hq2⟩
          · exact hc (by linear_combination hq1 - hρ1)
          · exact hτ_neg1 (by linear_combination hq2 + hu)
    · have hρ1 : ρ = τ - 1 := by linear_combination hp2 - hp1
      have hb_ne : ρ ≠ u := fun h ↦ hτ_neg1 (by linear_combination h - hρ1 + hu)
      by_cases hc : τ = u
      · have hτ_m2 : τ = -2 := hc.trans hu
        have hX' : ({2 * τ + ρ, ρ, τ, α} : Multiset (ZMod n)) = {-2, -2, -1, -3} := by
          have hv2 : v + 2 = -3 := by linear_combination -hp1 + 2 * hτ_m2
          have hu1 : u + 1 = -1 := by linear_combination hu
          rwa [hu1, hu, hv2] at hX
        have ha_ne : 2 * τ + ρ ≠ -2 := fun h ↦ h50 (by linear_combination -h + hρ1 + 3 * hτ_m2)
        have hb_ne' : ρ ≠ -2 := hu ▸ hb_ne
        obtain ⟨_, _, hpq⟩ := quad_dup_of_ne_ne hX' ha_ne hb_ne'
        rcases pair_eq_iff.mp hpq with ⟨hq1, _⟩ | ⟨hq1, _⟩
        · exact h60 (by linear_combination -hq1 + hρ1 + 3 * hτ_m2)
        · exact h40 (by linear_combination -hq1 + hρ1 + 3 * hτ_m2)
      · rw [quad_perm_120 (2 * τ + ρ) ρ τ α] at hX
        obtain ⟨_, _, hpq⟩ := quad_dup_of_ne_ne hX hb_ne hc
        rcases pair_eq_iff.mp hpq with ⟨hq1, _⟩ | ⟨_, hq2⟩
        · exact hτ0 (by linear_combination hq1 - hρ1 + hu)
        · exact hτ_neg1 (by linear_combination hq2 + hu)

private theorem not_kasami_four_multiset_case3 {n : ℕ} (hn7 : 7 ≤ n)
    (τ ρ α ι : ZMod n) (hτ_unit : IsUnit τ) (hτ1 : τ ≠ 1) (hτ_neg1 : τ ≠ -1) :
    ¬ ∃ u v : ZMod n,
      ({2 * τ + ρ, ρ, τ, α} : Multiset (ZMod n)) = {u, u, u + 1, v + 2} ∧
      ({2 * τ, τ + ρ, α + ι, 0} : Multiset (ZMod n)) = {v, v, v + 1, u + 2} := by
  obtain ⟨_, h20, h30, h40, h50, _, _, h2τ, _, _⟩ := small_zmod_ne_zero hn7 hτ_unit
  rintro ⟨u, v, hX, hY⟩
  have hY' : ({α + ι, 2 * τ, τ + ρ, 0} : Multiset (ZMod n)) = {v, v, v + 1, u + 2} :=
    (quad_perm_201 (2 * τ) (τ + ρ) (α + ι) 0).symm.trans hY
  rcases quad_eq_of_eq hY' with ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨_, ht⟩
  · exact not_kasami_four_multiset_case3_sub hn7 τ ρ α u v hτ_unit hτ1 hτ_neg1 hX ht
  · exact not_kasami_four_multiset_case3_sub hn7 τ ρ α u v hτ_unit hτ1 hτ_neg1 hX ht
  · -- Subcase 3B: {2 * τ, τ + ρ, 0} = {v, v, u + 2}
    rcases y_triple_dup_cases h2τ ht with ⟨hρτ, hv, hu2⟩ | ⟨hρτ, hv, hu2⟩
    · have hu : u = -2 := by linear_combination hu2
      by_cases htu : τ = u
      · have hτ_m2 : τ = -2 := htu.trans hu
        rw [quad_perm_210 (2 * τ + ρ) ρ τ α] at hX
        rcases pair_eq_iff.mp (quad_cancel_dup hX htu (hρτ.trans htu)) with ⟨hq1, _⟩ | ⟨hq1, _⟩
        · exact h50 (by linear_combination -hq1 + hρτ + 3 * htu + 2 * hu)
        · exact h40 (by linear_combination -hq1 + hρτ + 3 * htu + 3 * hu - hv - 2 * hτ_m2)
      · rw [quad_perm_120 (2 * τ + ρ) ρ τ α] at hX
        obtain ⟨_, _, hpq⟩ := quad_dup_of_ne_ne hX (hρτ.symm ▸ htu) htu
        rcases pair_eq_iff.mp hpq with ⟨hq1, _⟩ | ⟨_, hq2⟩
        · exact hτ_neg1 (by linear_combination hq1 - hρτ + hu)
        · exact hτ_neg1 (by linear_combination hq2 + hu)
    · have hu : u = 2 * τ - 2 := by linear_combination hu2
      have hp : 2 * τ + ρ = τ := by linear_combination hρτ
      rw [quad_perm_12 (2 * τ + ρ) ρ τ α, hp] at hX
      by_cases htu : τ = u
      · have hτ2 : τ = 2 := by linear_combination -htu - hu
        rcases pair_eq_iff.mp (quad_cancel_dup hX htu htu) with ⟨hq1, _⟩ | ⟨hq1, _⟩
        · exact h50 (by linear_combination -hq1 + hρτ - hu - 3 * hτ2)
        · exact h40 (by linear_combination -hq1 + hρτ - hv - hτ2)
      · obtain ⟨_, _, hpq⟩ := quad_dup_of_ne_ne hX htu htu
        rcases pair_eq_iff.mp hpq with ⟨_, hq2⟩ | ⟨hq1, _⟩
        · exact htu (by linear_combination -hq2 - hv - hu)
        · exact htu (by linear_combination -hq1 - hv - hu)
  · -- Subcase 3A: {2 * τ, τ + ρ, 0} = {v, v, v + 1}
    rcases y_triple_dup_cases h2τ ht with ⟨hρτ, hv, hv1⟩ | ⟨hρτ, hv, hv1⟩
    · have h2τ_m1 : 2 * τ = -1 := by linear_combination -hv + hv1
      rw [quad_perm_120 (2 * τ + ρ) ρ τ α] at hX
      by_cases htu : τ = u
      · rcases pair_eq_iff.mp (quad_cancel_dup hX (hρτ.trans htu) htu) with ⟨hq1, _⟩ | ⟨hq1, _⟩
        · exact h20 (by linear_combination -hq1 + hρτ + htu + h2τ_m1)
        · exact h50 (by linear_combination -2 * hq1 + 2 * hρτ - 2 * hv1 + 3 * h2τ_m1)
      · obtain ⟨_, _, hpq⟩ := quad_dup_of_ne_ne hX (hρτ.symm ▸ htu) htu
        rcases pair_eq_iff.mp hpq with ⟨_, hq2⟩ | ⟨hq1, _⟩
        · exact hτ1 (by linear_combination hq2 + hv1)
        · exact hτ1 (by linear_combination hq1 - hρτ + hv1)
    · have h2τ_1 : 2 * τ = 1 := by linear_combination hv - hv1
      have hp : 2 * τ + ρ = τ := by linear_combination hρτ
      rw [quad_perm_12 (2 * τ + ρ) ρ τ α, hp] at hX
      by_cases htu : τ = u
      · rcases pair_eq_iff.mp (quad_cancel_dup hX htu htu) with ⟨hq1, _⟩ | ⟨hq1, _⟩
        · exact h20 (by linear_combination -hq1 + hρτ + htu - h2τ_1)
        · exact h50 (by linear_combination -2 * hq1 + 2 * hρτ - 2 * hv - h2τ_1)
      · obtain ⟨_, _, hpq⟩ := quad_dup_of_ne_ne hX htu htu
        rcases pair_eq_iff.mp hpq with ⟨_, hq2⟩ | ⟨hq1, _⟩
        · exact h30 (by linear_combination -2 * hq2 - 2 * hv + h2τ_1)
        · exact h30 (by linear_combination -2 * hq1 - 2 * hv + h2τ_1)

private theorem not_kasami_four_multiset_eq {n : ℕ} (hn7 : 7 ≤ n)
    (τ ρ α ι : ZMod n) (hτ_unit : IsUnit τ) (hτ1 : τ ≠ 1) (hτ_neg1 : τ ≠ -1)
    (hρ : ρ ≠ 0) (hι : ι ≠ 0) :
    let X : Multiset (ZMod n) := {2 * τ + ρ, ρ, τ, α}
    let Y : Multiset (ZMod n) := {2 * τ, τ + ρ, α + ι, 0}
    X ≠ Y ∧
    (¬ ∃ w u v : ZMod n, X = {w, u, u, v + 1} ∧ Y = {w, v, v, u + 1}) ∧
    (¬ ∃ u v : ZMod n, X = {u, u, u + 1, v + 2} ∧ Y = {v, v, v + 1, u + 2}) :=
  ⟨kasami_four_multiset_ne hn7 τ ρ α ι hτ_unit hρ,
   not_kasami_four_multiset_case2 hn7 τ ρ α ι hτ_unit hτ1 hτ_neg1 hρ hι,
   not_kasami_four_multiset_case3 hn7 τ ρ α ι hτ_unit hτ1 hτ_neg1⟩

/-! ### Inequivalence of $K_t^{-1}$ and $e(l, i)$ for $1 < t < n - 1$ -/

private theorem two_pow_eq_two_pow_val_zmod {n : ℕ} (m : ℕ) (x : ZMod n)
    (hx : ((m : ℕ) : ZMod n) = x) :
    (2 : ZMod (2 ^ n - 1)) ^ m = (2 : ZMod (2 ^ n - 1)) ^ x.val := by
  have hval : x.val = m % n := by rw [← hx, ZMod.val_natCast]
  rw [hval]
  conv_lhs => rw [← Nat.div_add_mod m n]
  rw [pow_add, pow_mul, two_pow_self_eq_one_zmod n, one_pow, one_mul]

/-- For odd $n > 5$, $\gcd(n, t) = 1$, $1 < t < n - 1$, and $0 < i < n$, the product
$K_t \cdot e(l, i)$ is never congruent to a power of $2$ modulo $2^n - 1$. -/
theorem kasamiExp_mul_expFamily_ne_two_pow {n t i : ℕ} (hn : Odd n) (hn5 : 5 < n)
    (hcop : Nat.Coprime n t) (ht1 : 1 < t) (htn : t < n - 1)
    (hi0 : 0 < i) (hi : i < n) (l a : ℕ) :
    (kasamiExp t : ZMod (2 ^ n - 1)) * (expFamily l i : ZMod (2 ^ n - 1)) ≠
      (2 : ZMod (2 ^ n - 1)) ^ a := by
  have hn7 : 7 ≤ n := by rcases hn with ⟨m, rfl⟩; omega
  have hn_pos : 0 < n := by omega
  let _ : NeZero n := ⟨hn_pos.ne'⟩
  let _ : NeZero (2 ^ n - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hn_pos.ne')⟩
  intro hmul
  set a' := a % n
  have ha' : (2 : ZMod (2 ^ n - 1)) ^ a = (2 : ZMod (2 ^ n - 1)) ^ a' := by
    conv_lhs => rw [← Nat.div_add_mod a n]
    rw [pow_add, pow_mul, two_pow_self_eq_one_zmod n, one_pow, one_mul]
  rw [ha'] at hmul
  have hmul_sub : (kasamiExp t : ZMod (2 ^ n - 1)) *
      (((2 ^ (l * i) - 1 : ℕ) : ZMod (2 ^ n - 1))) =
      (2 : ZMod (2 ^ n - 1)) ^ a' * (((2 ^ i - 1 : ℕ) : ZMod (2 ^ n - 1))) := by
    rw [← two_pow_sub_one_mul_expFamily l i, Nat.cast_mul, ← mul_assoc,
      mul_comm (kasamiExp t : ZMod (2 ^ n - 1)), mul_assoc, hmul, mul_comm]
  set r := (l * i) % n
  have hr_pow : (2 : ZMod (2 ^ n - 1)) ^ (l * i) = (2 : ZMod (2 ^ n - 1)) ^ r := by
    conv_lhs => rw [← Nat.div_add_mod (l * i) n]
    rw [pow_add, pow_mul, two_pow_self_eq_one_zmod n, one_pow, one_mul]
  have hr_ne : r ≠ 0 := by
    intro hr0
    have hlhs0 : (((2 ^ (l * i) - 1 : ℕ) : ZMod (2 ^ n - 1))) = 0 := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        hr_pow, hr0, pow_zero, sub_self]
    rw [hlhs0, mul_zero] at hmul_sub
    have hpow_n : (2 : ZMod (2 ^ n - 1)) ^ a' * (2 : ZMod (2 ^ n - 1)) ^ (n - a') = 1 := by
      rw [← pow_add, show a' + (n - a') = n by have := Nat.mod_lt a hn_pos; omega,
        two_pow_self_eq_one_zmod n]
    have hu_pow : IsUnit ((2 : ZMod (2 ^ n - 1)) ^ a') :=
      isUnit_of_mul_isUnit_left (hpow_n.symm ▸ isUnit_one)
    have hi_zero : (((2 ^ i - 1 : ℕ) : ZMod (2 ^ n - 1))) = 0 :=
      hu_pow.mul_right_eq_zero.mp hmul_sub.symm
    have hdvd : 2 ^ n - 1 ∣ 2 ^ i - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hi_zero
    have hpos_i : 0 < 2 ^ i - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hi0.ne')
    have hlt_i : 2 ^ i - 1 < 2 ^ n - 1 := by
      have hp : 2 ^ i < 2 ^ n := Nat.pow_lt_pow_right (by omega) hi
      have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      omega
    exact Nat.not_dvd_of_pos_of_lt hpos_i hlt_i hdvd
  have hle_t : 2 ^ t ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
  have hfour_zmod :
      (2 : ZMod (2 ^ n - 1)) ^ (2 * t + r) + (2 : ZMod (2 ^ n - 1)) ^ r +
        (2 : ZMod (2 ^ n - 1)) ^ t + (2 : ZMod (2 ^ n - 1)) ^ a' =
      (2 : ZMod (2 ^ n - 1)) ^ (2 * t) + (2 : ZMod (2 ^ n - 1)) ^ (t + r) +
        (2 : ZMod (2 ^ n - 1)) ^ (a' + i) + 1 := by
    rw [kasamiExp_def, Nat.cast_add, Nat.cast_sub hle_t, Nat.cast_sub Nat.one_le_two_pow,
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, hr_pow] at hmul_sub
    rw [pow_add, pow_add, pow_add]
    linear_combination hmul_sub
  let τ : ZMod n := t
  let ρ : ZMod n := r
  let α : ZMod n := a'
  let ι : ZMod n := i
  let X : Multiset (ZMod n) := {2 * τ + ρ, ρ, τ, α}
  let Y : Multiset (ZMod n) := {2 * τ, τ + ρ, α + ι, 0}
  have hcong : (X.map fun x : ZMod n ↦ 2 ^ x.val).sum ≡
      (Y.map fun y : ZMod n ↦ 2 ^ y.val).sum [MOD 2 ^ n - 1] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    dsimp only [X, Y]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, ZMod.val_zero, pow_zero, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [← two_pow_eq_two_pow_val_zmod (2 * t + r) (2 * τ + ρ) (by simp [τ, ρ]),
      ← two_pow_eq_two_pow_val_zmod r ρ rfl,
      ← two_pow_eq_two_pow_val_zmod t τ rfl,
      ← two_pow_eq_two_pow_val_zmod a' α rfl,
      ← two_pow_eq_two_pow_val_zmod (2 * t) (2 * τ) (by simp [τ]),
      ← two_pow_eq_two_pow_val_zmod (t + r) (τ + ρ) (by simp [τ, ρ]),
      ← two_pow_eq_two_pow_val_zmod (a' + i) (α + ι) (by simp [α, ι])]
    simpa [add_assoc] using hfour_zmod
  have hτ_unit : IsUnit τ := (ZMod.isUnit_iff_coprime t n).mpr hcop.symm
  have hτ1 : τ ≠ 1 := by
    intro h
    have hsub : (((t - 1 : ℕ) : ZMod n)) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      exact sub_eq_zero.mpr h
    exact natCast_ne_zero_of_pos_lt (by omega) (by omega) hsub
  have hτ_neg1 : τ ≠ -1 := by
    intro h
    have hadd : (((t + 1 : ℕ) : ZMod n)) = 0 := by
      rw [Nat.cast_add, Nat.cast_one]
      linear_combination h
    exact natCast_ne_zero_of_pos_lt (by omega) (by omega) hadd
  have hρ : ρ ≠ 0 := natCast_ne_zero_of_pos_lt (Nat.pos_of_ne_zero hr_ne) (Nat.mod_lt _ hn_pos)
  have hι : ι ≠ 0 := natCast_ne_zero_of_pos_lt hi0 hi
  obtain ⟨hne1, hne2, hne3⟩ :=
    not_kasami_four_multiset_eq hn7 τ ρ α ι hτ_unit hτ1 hτ_neg1 hρ hι
  rcases (four_multiset_two_pow_sum_modEq_iff (by omega) X Y (by simp [X]) (by simp [Y])).mp
      hcong with h1 | h2 | h3
  · exact hne1 h1
  · exact hne2 h2
  · exact hne3 h3

/-- For odd $n > 5$, $\gcd(n, t) = 1$, $1 < t < n - 1$, and $0 < i < n$, $e(l, i)$ never belongs
to the $2$-cyclotomic coset of $K_t^{-1}$ modulo $2^n - 1$. -/
theorem not_mem_cyclotomicCoset_kasamiExp_inv {n t l i : ℕ} (hn : Odd n) (hn5 : 5 < n)
    (hcop : Nat.Coprime n t) (ht1 : 1 < t) (htn : t < n - 1)
    (hi0 : 0 < i) (hi : i < n) :
    (expFamily l i : ZMod (2 ^ n - 1)) ∉
      ZMod.cyclotomicCoset (2 ^ n - 1) 2 ((kasamiExp t : ZMod (2 ^ n - 1))⁻¹) := by
  have hn_pos : 0 < n := by omega
  let _ : NeZero (2 ^ n - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hn_pos.ne')⟩
  intro hmem
  rcases ZMod.mem_cyclotomicCoset.mp hmem with ⟨a, ha⟩
  have hu : IsUnit (kasamiExp t : ZMod (2 ^ n - 1)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (coprime_kasamiExp_two_pow_sub_one hn hcop)
  refine kasamiExp_mul_expFamily_ne_two_pow hn hn5 hcop ht1 htn hi0 hi l a ?_
  rw [ha, Nat.cast_ofNat, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]

/-! ### Complete biconditional, small-$n$ representations, and counterexamples -/

/-- For odd $n > 5$ and $0 < t < n$ with $\gcd(n, t) = 1$, the $2$-cyclotomic coset of $K_t^{-1}$
modulo $2^n - 1$ contains some $e(l, i)$ with $0 < l < n$ and $0 < i < n$ if and only if $t = 1$
or $t = n - 1$. -/
theorem exists_expFamily_mem_cyclotomicCoset_kasamiExp_inv_iff {n t : ℕ}
    (hn : Odd n) (hn5 : 5 < n) (ht0 : 0 < t) (htn : t < n) (hcop : Nat.Coprime n t) :
    (∃ l i : ℕ, 0 < l ∧ l < n ∧ 0 < i ∧ i < n ∧
      (expFamily l i : ZMod (2 ^ n - 1)) ∈
        ZMod.cyclotomicCoset (2 ^ n - 1) 2 ((kasamiExp t : ZMod (2 ^ n - 1))⁻¹)) ↔
    (t = 1 ∨ t = n - 1) := by
  constructor
  · rintro ⟨l, i, _, _, hi0, hi, hmem⟩
    by_contra hnot
    exact not_mem_cyclotomicCoset_kasamiExp_inv hn hn5 hcop (by omega) (by omega) hi0 hi hmem
  · rintro (rfl | rfl)
    · exact ⟨(n + 1) / 2, 2, by omega, by omega, by omega, by omega,
        kasamiExp_one_inv_mem_cyclotomicCoset hn (by omega)⟩
    · exact ⟨(n + 1) / 2, 2, by omega, by omega, by omega, by omega,
        kasamiExp_sub_one_inv_mem_cyclotomicCoset hn (by omega)⟩

/-- Explicit representations of $5$, $7$, $9$, and $25 \bmod 31$ in the $e(l, k)$ family at
$n = 5$. -/
theorem kasamiExp_five_representations :
    5 = expFamily 2 2 ∧
    7 = expFamily 3 1 ∧
    9 = expFamily 2 3 ∧
    25 ≡ expFamily 3 4 [MOD 2 ^ 5 - 1] := by
  rw [expFamily_succ_left 1 2, expFamily_one_left,
    expFamily_succ_left 2 1, expFamily_succ_left 1 1, expFamily_one_left,
    expFamily_succ_left 1 3, expFamily_one_left,
    expFamily_succ_left 2 4, expFamily_succ_left 1 4, expFamily_one_left]
  decide

/-- For every even $n > 0$ and $\gcd(n, t) = 1$, $3$ divides $\gcd(K_t, 2^n - 1)$, so $K_t$ is
not invertible modulo $2^n - 1$. -/
theorem three_dvd_gcd_kasamiExp_of_even {n t : ℕ} (hn0 : 0 < n) (hn : Even n)
    (hcop : Nat.Coprime n t) :
    3 ∣ Nat.gcd (kasamiExp t) (2 ^ n - 1) := by
  rcases even_iff_two_dvd.mp hn with ⟨m, rfl⟩
  have ht_odd : Odd t := by
    rw [Nat.odd_iff]
    by_contra hmod
    have h2t : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
    have hd : 2 ∣ Nat.gcd (2 * m) t := Nat.dvd_gcd (dvd_mul_right 2 m) h2t
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hd
    omega
  rcases ht_odd with ⟨k, rfl⟩
  refine Nat.dvd_gcd ?_ ?_
  · rw [← ZMod.natCast_eq_zero_iff]
    have hle : 2 ^ (2 * k + 1) ≤ 2 ^ (2 * (2 * k + 1)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [kasamiExp_def, Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
    have hp1 : (2 : ZMod 3) ^ (2 * k + 1) = 2 := by
      rw [pow_add, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul, pow_one]
    have hp2 : (2 : ZMod 3) ^ (2 * (2 * k + 1)) = 1 := by
      rw [pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
    rw [hp2, hp1]
    decide
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow,
      sub_self]

/-- Counterexample for even extension degree $n = 4, t = 1$: $\gcd(4, 1) = 1$, yet $K_1 = 3$ is
not coprime to $2^4 - 1 = 15$. -/
theorem not_coprime_kasamiExp_even_witness :
    Nat.Coprime 4 1 ∧ ¬ Nat.Coprime (kasamiExp 1) (2 ^ 4 - 1) := by
  refine ⟨Nat.coprime_one_right 4, ?_⟩
  rw [kasamiExp_def]
  decide

/-- Counterexample at odd $n = 5$ and $t = 2 \notin \{1, 4\}$: $\gcd(5, 2) = 1$, yet
$e(2, 1) = 3$ lies in the $2$-cyclotomic coset of $K_2^{-1} = 13^{-1}$ modulo $2^5 - 1 = 31$. -/
theorem kasamiExp_inv_five_counterexample :
    Odd 5 ∧ Nat.Coprime 5 2 ∧ (2 : ℕ) ≠ 1 ∧ (2 : ℕ) ≠ 5 - 1 ∧
      (expFamily 2 1 : ZMod (2 ^ 5 - 1)) ∈
        ZMod.cyclotomicCoset (2 ^ 5 - 1) 2 ((kasamiExp 2 : ZMod (2 ^ 5 - 1))⁻¹) := by
  refine ⟨⟨2, rfl⟩, by decide, by decide, by decide, ?_⟩
  rw [expFamily_succ_left 1 1, expFamily_one_left, kasamiExp_def]
  change (3 : ZMod 31) ∈ ZMod.cyclotomicCoset 31 2 ((13 : ZMod 31)⁻¹)
  have hu : IsUnit (13 : ZMod 31) := (ZMod.isUnit_iff_coprime 13 31).mpr (by decide)
  have hmul : (13 : ZMod 31) * 3 = (2 : ZMod 31) ^ 3 := by decide
  refine ZMod.mem_cyclotomicCoset.mpr ⟨3, ?_⟩
  rw [Nat.cast_ofNat, ← hmul, ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]

/-- Counterexample to the parameter-swapped pair $(2, (n + 1)/2)$ at $(n, t) = (5, 1)$:
$e(2, (5 + 1)/2) = e(2, 3) = 9$ does not belong to the $2$-cyclotomic coset of $K_1^{-1}$ modulo
$2^5 - 1 = 31$. -/
theorem kasamiExp_inv_swapped_pair_counterexample :
    Odd 5 ∧ Nat.Coprime 5 1 ∧
      (expFamily 2 ((5 + 1) / 2) : ZMod (2 ^ 5 - 1)) ∉
        ZMod.cyclotomicCoset (2 ^ 5 - 1) 2 ((kasamiExp 1 : ZMod (2 ^ 5 - 1))⁻¹) := by
  refine ⟨⟨2, rfl⟩, Nat.coprime_one_right 5, ?_⟩
  rw [show (5 + 1) / 2 = 3 by omega, expFamily_succ_left 1 3, expFamily_one_left, kasamiExp_def]
  change (9 : ZMod 31) ∉ ZMod.cyclotomicCoset 31 2 ((3 : ZMod 31)⁻¹)
  rintro hmem
  rcases ZMod.mem_cyclotomicCoset.mp hmem with ⟨a, ha⟩
  have hu : IsUnit (3 : ZMod 31) := (ZMod.isUnit_iff_coprime 3 31).mpr (by decide)
  have hprod : (27 : ZMod 31) = (2 : ZMod 31) ^ a := by
    calc
      (27 : ZMod 31) = 3 * 9 := by decide
      _ = 3 * ((3 : ZMod 31)⁻¹ * (2 : ZMod 31) ^ a) := by rw [ha, Nat.cast_ofNat]
      _ = (2 : ZMod 31) ^ a := by rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
  have hpow5 : (2 : ZMod 31) ^ a = (2 : ZMod 31) ^ (a % 5) := by
    conv_lhs => rw [← Nat.div_add_mod a 5]
    rw [pow_add, pow_mul, show (2 : ZMod 31) ^ 5 = 1 by decide, one_pow, one_mul]
  obtain ⟨i, hi⟩ : ∃ i : Fin 5, a % 5 = i.val := ⟨⟨a % 5, Nat.mod_lt a (by omega)⟩, rfl⟩
  rw [hpow5, hi] at hprod
  revert hprod
  fin_cases i <;> decide

/-- For $t > 2$, $2t < n$, $\gcd(t, n) = 1$, and any $l, i \in \mathbb{N}$ with
$\gcd(i, n) \le 2$, the Kasami exponent $K_t = 2^{2t} - 2^t + 1$ is never cyclotomic equivalent
modulo $2^n - 1$ to $e(l, i)$. -/
theorem not_isCyclotomicEquivalent_kasamiExp {t n l i : ℕ} (ht : 2 < t) (htn : 2 * t < n)
    (hcop_t : Nat.Coprime t n) (hi : Nat.gcd i n ≤ 2) :
    ¬ IsCyclotomicEquivalent n (kasamiExp t) (expFamily l i) := by
  have hn_pos : 0 < n := by omega
  rw [isCyclotomicEquivalent_def]
  rintro (hdirect | ⟨hcop_k, hinv⟩)
  · exact not_inSameCyclotomicCoset_kasamiExp_all ht htn hcop_t hi hdirect
  · rcases Nat.even_or_odd n with heven | hodd
    · have h3 := three_dvd_gcd_kasamiExp_of_even hn_pos heven hcop_t.symm
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop_k] at h3
      omega
    · set i' := i % n
      have hi' : i' < n := Nat.mod_lt i hn_pos
      have hi'_pos : 0 < i' := by
        rcases Nat.eq_zero_or_pos i' with h0 | hp
        · have hdvd : n ∣ i := Nat.dvd_of_mod_eq_zero h0
          have hg : Nat.gcd i n = n := Nat.gcd_eq_right hdvd
          omega
        · exact hp
      have hcast : (expFamily l i : ZMod (2 ^ n - 1)) =
          (expFamily l i' : ZMod (2 ^ n - 1)) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (expFamily_step_mod_modEq n l i)
      rw [hcast] at hinv
      exact not_mem_cyclotomicCoset_kasamiExp_inv hodd (by omega) hcop_t.symm
        (by omega) (by omega) hi'_pos hi' hinv

end Papers.arxiv_2211_13485

end
