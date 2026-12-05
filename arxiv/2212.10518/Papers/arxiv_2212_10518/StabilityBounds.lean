module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ayad, Boualem Benseba, Mohamed
   Madi, "Stability of binomials over finite fields", arXiv:2212.10518 (v1),
   https://arxiv.org/abs/2212.10518v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10518.OrbitCriterion

import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom

/-!
# Extension Invariance, Coset Bounds, Odd Sign Symmetry, and Non-Monic Binomials

This module formalizes the structural consequences of the orbit stability criterion in Section 4
(and the Section 1 iterate-reducibility bound) of Mohamed Ayad, Boualem Benseba, and Mohamed Madi,
*"Stability of binomials over finite fields"* (`arXiv:2212.10518v1`), under standard Lean axioms:

1. **Extension invariance of binomial stability**: for $f(X) = X^d - a \in K[X]$ ($d \ge 1$,
   $4 \nmid d$) over a finite field $K$ and a finite extension $F / K$ whose degree satisfies
   $[F : K] \bmod l = 1$ for every prime $l \mid d$, $f$ is dynamically stable over $K$ if and only
   if $f$ is dynamically stable over $F$.
2. **Coset-pigeonhole upper bound on $m_0$ and finite-prefix stability test**: for $a \in F$ and
   $\delta = \gcd(|F| - 1, d)$, if $P_1(a), \dots, P_{(|F| - 1)/\delta + 1}(a)$ are nonzero, the
   quotient $F^\times / (F^\times)^{(|F| - 1)/\delta}$ has cardinality $(|F| - 1)/\delta$, forcing a
   coset collision $P_j(a) \equiv P_i(a) \pmod{(F^\times)^{(|F| - 1)/\delta}}$ with
   $1 \le i < j \le (|F| - 1)/\delta + 1$, hence $P_j(a)^d = P_i(a)^d$, $P_{j+1}(a) = P_{i+1}(a)$,
   and $m_0 \le (|F| - 1)/\delta + 2$. Consequently:
   - if $(X^d - a)^{[1]}, \dots, (X^d - a)^{[(|F| - 1)/\delta + 1]}$ are irreducible over $F$
     ($d \ge 2$, $4 \nmid d$, $a \neq 0$), then $X^d - a$ is dynamically stable over $F$ (both under
     the paper's explicit $P_n(a) \neq 0$ hypothesis and unconditionally since irreducibility of
     $X^d - a$ already precludes $P_n(a) = 0$ for all $n \ge 1$);
   - if $X^d - a$ is not dynamically stable over $F$ and $r_0 \ge 1$ is minimal with
     $(X^d - a)^{[r_0]}$ reducible, then $r_0 \le m_0 - 1$ (and $r_0 \le (|F| - 1)/\delta + 1$
     whenever $X^d - a$ is itself irreducible);
   - over $\mathbb{F}_7$, both examples $(d, a) = (2, -2)$ ($m_0 = 5$) and $(d, a) = (3, 2)$
     ($m_0 = 4$) achieve equality $m_0 = (q - 1)/\delta + 2$.
3. **Odd-degree sign invariance**: when $d$ is odd, $X^d - a$ is dynamically stable over $F$ if and
   only if $X^d + a$ is dynamically stable over $F$.
4. **Non-monic binomials $g(X) = b X^d - c$**:
   - if some prime $l \mid d$ does not divide $|F| - 1$, then $b X^d - c$ ($b, c \neq 0$) is
     reducible over $F$;
   - linear scaling $g(X) = \lambda^{-1} ((\lambda X)^d - a)$ exists for some
     $a, \lambda \in F^\times$ if and only if $b \in (F^\times)^{d - 1}$ (which holds for every
     $b \in F^\times$ whenever $\gcd(d - 1, |F| - 1) = 1$, whereas assuming only that every prime
     factor of $d$ divides $|F| - 1$ is insufficient, as witnessed by
     $3 X^3 - 1 \in \mathbb{F}_7[X]$ where $3 \mid 6$ but $3 \notin (\mathbb{F}_7^\times)^2$);
     whenever such scaling exists, dynamical stability of $g$ is equivalent to dynamical stability
     of $X^d - a$.

## Main declarations

* `Papers.arxiv_2212_10518.isDynamicallyStable_map_X_pow_sub_C_iff_of_finrank_mod_eq_one`:
  extension invariance of dynamical stability under $[F : K] \bmod l = 1$ for primes $l \mid d$.
* `Papers.arxiv_2212_10518.firstRepeatEnd_le_card_sub_one_div_gcd_add_two`,
  `Papers.arxiv_2212_10518.firstRepeatEnd_le_card_sub_one_div_gcd_add_two_of_irreducible`:
  coset-pigeonhole bound $m_0 \le (|F| - 1)/\gcd(|F| - 1, d) + 2$.
* `Papers.arxiv_2212_10518.isDynamicallyStable_X_pow_sub_C_of_irreducible_le`,
  `Papers.arxiv_2212_10518.isDynamicallyStable_X_pow_sub_C_of_orbit_ne_zero_and_irreducible_le`,
  `Papers.arxiv_2212_10518.first_reducible_iterate_le_firstRepeatEnd_sub_one`,
  `Papers.arxiv_2212_10518.first_reducible_iterate_le_card_sub_one_div_gcd_add_one`:
  finite-prefix stability test and upper bound on the first reducible iterate $r_0$.
* `Papers.arxiv_2212_10518.firstRepeatEnd_two_neg_two_zmod_seven`,
  `Papers.arxiv_2212_10518.firstRepeatEnd_three_two_zmod_seven`:
  sharpness witnesses over $\mathbb{F}_7$ reaching $m_0 = (q - 1)/\delta + 2$.
* `Papers.arxiv_2212_10518.isDynamicallyStable_X_pow_sub_C_iff_add_of_odd`:
  equivalence of stability of $X^d - a$ and $X^d + a$ for odd $d$.
* `Papers.arxiv_2212_10518.not_irreducible_C_mul_X_pow_sub_C_of_not_dvd`,
  `Papers.arxiv_2212_10518.exists_linear_conj_X_pow_sub_C_iff`,
  `Papers.arxiv_2212_10518.exists_linear_conj_X_pow_sub_C_of_coprime`,
  `Papers.arxiv_2212_10518.exists_nonmonic_binomial_not_conjugate_zmod_seven`:
  reducibility and linear-conjugation characterization (plus $\mathbb{F}_7$ counterexample) for
  non-monic binomials $b X^d - c$.

## Source correspondence

* `main.tex` (`arXiv:2212.10518v1`):
  - Section 1, line 117 ($m_0 \le (q - 1)/\delta + 2$ and $r_0 \le m_0 - 1 \le (q - 1)/\delta + 1$):
    `firstRepeatEnd_le_card_sub_one_div_gcd_add_two`,
    `first_reducible_iterate_le_firstRepeatEnd_sub_one`,
    `first_reducible_iterate_le_card_sub_one_div_gcd_add_one`.
  - Section 4, Corollary 4.4 (lines 522--527):
    `isDynamicallyStable_map_X_pow_sub_C_iff_of_finrank_mod_eq_one`.
  - Section 4, Theorem 4.5 (lines 529--535):
    `isDynamicallyStable_X_pow_sub_C_of_orbit_ne_zero_and_irreducible_le`,
    `isDynamicallyStable_X_pow_sub_C_of_irreducible_le`.
  - Section 4, Remark 4.6 (lines 536--541):
    `firstRepeatEnd_two_neg_two_zmod_seven`, `firstRepeatEnd_three_two_zmod_seven`.
  - Section 4, Corollary 4.7 (lines 543--547):
    `isDynamicallyStable_X_pow_sub_C_iff_add_of_odd`.
  - Section 4, Proposition 4.9 (lines 554--558):
    `not_irreducible_C_mul_X_pow_sub_C_of_not_dvd`,
    `exists_linear_conj_X_pow_sub_C_iff`,
    `exists_linear_conj_X_pow_sub_C_of_coprime`,
    `exists_nonmonic_binomial_not_conjugate_zmod_seven`.

## Formalization Notes

* **Section 4, Proposition 4.9 (`main.tex` lines 554--556, `arXiv:2212.10518v1`)**: Proposition 4.9
  asserts that if every prime factor of $d$ divides $q - 1$, then for every $g(x) = b x^d - c$ with
  $b, c \in \mathbb{F}_q^\times$ there exist $a, \lambda \in \mathbb{F}_q^\times$ such that
  $g(x) = \lambda^{-1}((\lambda x)^d - a)$, arguing in the proof on line 556 that
  *"Since $\gcd(d - 1, q - 1) = 1$, then the first equation [$b = \lambda^{d - 1}$] determines
  $\lambda$."* However, every prime factor of $d$ dividing $q - 1$ only forces $\gcd(d, d - 1) = 1$,
  not $\gcd(d - 1, q - 1) = 1$: over $\mathbb{F}_7$ ($q - 1 = 6$) with $d = 3$ (whose unique prime
  factor $3$ divides $6$), $d - 1 = 2$ shares the factor $2$ with $q - 1 = 6$, and for $b = 3$,
  $c = 1$ no $\lambda \in \mathbb{F}_7^\times$ satisfies $\lambda^2 = 3$
  (`exists_nonmonic_binomial_not_conjugate_zmod_seven`). The exact necessary and sufficient
  condition is $b \in (F^\times)^{d - 1}$ (`exists_linear_conj_X_pow_sub_C_iff`), which holds for
  every $b \in F^\times$ under the proof's coprimality condition $\gcd(d - 1, |F| - 1) = 1$
  (`exists_linear_conj_X_pow_sub_C_of_coprime`).
-/

public section

namespace Papers.arxiv_2212_10518

open Polynomial

/-! ### 1. Extension Invariance of Binomial Dynamical Stability -/

section ExtensionInvariance

/-- For a field extension $F / K$ with $F$ finite, any $d \ge 1$ with $4 \nmid d$, and any
$a \in K$, if $[F : K] \bmod l = 1$ for every prime $l \mid d$, then $X^d - a \in K[X]$ is
dynamically stable over $K$ if and only if $X^d - \mathrm{algebraMap}\,K\,F\,a \in F[X]$ is
dynamically stable over $F$. -/
theorem isDynamicallyStable_map_X_pow_sub_C_iff_of_finrank_mod_eq_one
    {K F : Type*} [Field K] [Field F] [Finite F] [Algebra K F]
    {d : ℕ} (hd : 1 ≤ d) (hd4 : ¬ 4 ∣ d) (a : K)
    (hδ : ∀ l : ℕ, l.Prime → l ∣ d → Module.finrank K F % l = 1) :
    (X ^ d - C a : K[X]).IsDynamicallyStable ↔
      (X ^ d - C (algebraMap K F a) : F[X]).IsDynamicallyStable := by
  have : Finite K := Finite.of_injective _ (algebraMap K F).injective
  have hmap : ((X ^ d - C a : K[X]).map (algebraMap K F)) = X ^ d - C (algebraMap K F a) := by
    simp
  refine ⟨fun hK ↦ ?_, fun hF ↦ (hmap ▸ hF).of_map (algebraMap K F)⟩
  rcases eq_or_ne d 1 with rfl | hd_ne1
  · rw [pow_one, Polynomial.isDynamicallyStable_iff]
    intro n
    have hdeg_lin : ∀ k : ℕ,
        ((X - C (algebraMap K F a) : F[X]).polyIterate k).degree = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hnat : ((X - C (algebraMap K F a) : F[X]).polyIterate k).natDegree = 1 :=
          natDegree_eq_of_degree_eq_some ih
        have hne : ((X - C (algebraMap K F a) : F[X]).polyIterate k) ≠ 0 := by
          intro h0
          rw [h0, degree_zero] at ih
          exact absurd ih (by decide)
        have hnat_succ :
            ((X - C (algebraMap K F a) : F[X]).polyIterate (k + 1)).natDegree = 1 := by
          rw [polyIterate_succ, natDegree_comp, hnat, mul_one]
          exact natDegree_X_sub_C (algebraMap K F a)
        have hne_succ : ((X - C (algebraMap K F a) : F[X]).polyIterate (k + 1)) ≠ 0 := by
          intro h0
          rw [h0, natDegree_zero] at hnat_succ
          omega
        rw [degree_eq_natDegree hne_succ, hnat_succ, Nat.cast_one]
    exact irreducible_of_degree_eq_one (hdeg_lin n)
  · have hd2 : 2 ≤ d := by omega
    rw [isDynamicallyStable_X_pow_sub_C_iff_forall_lt_firstRepeatEnd hd2 hd4]
    intro l hl hld k hk1 _ y hy
    have hirrK : Irreducible (X ^ d - C a : K[X]) := hK.irreducible
    have hlq : l ∣ Nat.card K - 1 :=
      prime_dvd_card_sub_one_of_irreducible_X_pow_sub_C hirrK hl hld
    have hy_map : ∃ z : F, z ^ l = algebraMap K F (binomialOrbit d a k) :=
      ⟨y, by simpa only [map_binomialOrbit] using hy⟩
    rcases (exists_pow_eq_iff_of_finrank_mod_eq_one hl hlq (hδ l hl hld)
        (binomialOrbit d a k)).mpr hy_map with ⟨x, hx⟩
    exact not_irreducible_polyIterate_of_pow_eq_binomialOrbit hd2 hd4 hk1 hl hld ⟨x, hx⟩
      (hK.irreducible_polyIterate k)

end ExtensionInvariance

/-! ### 2. Coset-Pigeonhole Repeat Bound and Finite-Prefix Stability Criterion -/

section CosetBound

/-- Over a finite field $F$, for any $d \in \mathbb{N}$ and $\delta = \gcd(|F| - 1, d)$, if
$P_1(a), \dots, P_{(|F| - 1)/\delta + 1}(a)$ are all nonzero in $F$, then the minimal repeat index
`firstRepeatEnd d a` satisfies
`firstRepeatEnd d a ≤ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) d + 2`. -/
theorem firstRepeatEnd_le_card_sub_one_div_gcd_add_two {F : Type*} [Field F] [Finite F]
    {d : ℕ} {a : F}
    (h_ne : ∀ k : ℕ, 1 ≤ k → k ≤ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) d + 1 →
      binomialOrbit d a k ≠ 0) :
    firstRepeatEnd d a ≤ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) d + 2 := by
  classical
  cases nonempty_fintype F
  set q1 := Nat.card F - 1
  set δ := Nat.gcd q1 d
  set m := q1 / δ
  have hq_gt : 1 < Nat.card F := Finite.one_lt_card
  have hq1_pos : 0 < q1 := by omega
  have hδ_dvd_q1 : δ ∣ q1 := Nat.gcd_dvd_left q1 d
  have hδ_dvd_d : δ ∣ d := Nat.gcd_dvd_right q1 d
  have hδ_pos : 0 < δ := Nat.gcd_pos_of_pos_left d hq1_pos
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hq1_pos hδ_dvd_q1) hδ_pos
  have hm_dvd_q1 : m ∣ q1 := ⟨δ, (Nat.div_mul_cancel hδ_dvd_q1).symm⟩
  let H : Subgroup Fˣ := (powMonoidHom m : Fˣ →* Fˣ).range
  have hcard_units : Nat.card Fˣ = q1 := Nat.card_units F
  have hcard_H : Nat.card H = δ := by
    have hrange := IsCyclic.card_powMonoidHom_range (G := Fˣ) m
    rw [hcard_units, Nat.gcd_eq_right hm_dvd_q1] at hrange
    have hdiv : q1 / m = δ := by
      rcases hδ_dvd_q1 with ⟨t, ht⟩
      have ht_eq : m = t := by
        dsimp [m]
        rw [ht, Nat.mul_div_right t hδ_pos]
      have ht_pos : 0 < t := ht_eq ▸ hm_pos
      rw [ht, ht_eq, mul_comm, Nat.mul_div_right δ ht_pos]
    exact hrange.trans hdiv
  have hcard_quot : Nat.card (Fˣ ⧸ H) = m := by
    have hmul := Subgroup.card_mul_index H
    have hidx : H.index = Nat.card (Fˣ ⧸ H) := Subgroup.index_eq_card H
    rw [hidx, hcard_H, hcard_units] at hmul
    have hq1_eq : q1 = δ * m := (Nat.mul_div_cancel' hδ_dvd_q1).symm
    exact Nat.eq_of_mul_eq_mul_left hδ_pos (hmul.trans hq1_eq)
  let _ : Fintype (Fˣ ⧸ H) := Fintype.ofFinite (Fˣ ⧸ H)
  let u : Fin (m + 1) → Fˣ := fun i ↦
    Units.mk0 (binomialOrbit d a (i.1 + 1)) (h_ne (i.1 + 1) (Nat.succ_pos _) (by omega))
  let g : Fin (m + 1) → Fˣ ⧸ H := fun i ↦ QuotientGroup.mk (u i)
  have hlt_card : Fintype.card (Fˣ ⧸ H) < Fintype.card (Fin (m + 1)) := by
    rw [← Nat.card_eq_fintype_card, hcard_quot, Fintype.card_fin]
    exact Nat.lt_succ_self m
  obtain ⟨i, j, hij, heq_coset⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt_card
  have hpow_eq_of_coset : ∀ x y : Fin (m + 1), g x = g y →
      binomialOrbit d a (x.1 + 2) = binomialOrbit d a (y.1 + 2) := by
    intro x y hxy
    have hmem : (u x)⁻¹ * u y ∈ H := QuotientGroup.eq.mp hxy
    rcases hmem with ⟨c, hc⟩
    dsimp [powMonoidHom] at hc
    have hpow_one : (c ^ m) ^ d = 1 := by
      rcases hδ_dvd_d with ⟨k, hk⟩
      have hexp : m * d = q1 * k := by
        calc m * d = m * (δ * k) := by rw [hk]
          _ = (m * δ) * k := by ring
          _ = q1 * k := by rw [Nat.div_mul_cancel hδ_dvd_q1]
      rw [← pow_mul, hexp, pow_mul, ← hcard_units, pow_card_eq_one', one_pow]
    have huy : u y = u x * c ^ m := by
      rw [hc, mul_inv_cancel_left]
    have hpow_u : (u y) ^ d = (u x) ^ d := by
      rw [huy, mul_pow, hpow_one, mul_one]
    have hval_pow : binomialOrbit d a (y.1 + 1) ^ d = binomialOrbit d a (x.1 + 1) ^ d := by
      simpa [u] using congrArg Units.val hpow_u
    rw [binomialOrbit_succ_succ, binomialOrbit_succ_succ, hval_pow]
  rcases lt_trichotomy i.1 j.1 with hij_lt | hij_eq | hji_lt
  · have hrep := hpow_eq_of_coset i j heq_coset
    have hle := firstRepeatEnd_le_of_eq d a (show 1 ≤ i.1 + 2 by omega)
      (show i.1 + 2 < j.1 + 2 by omega) hrep
    omega
  · exact absurd (Fin.ext hij_eq) hij
  · have hrep := hpow_eq_of_coset j i heq_coset.symm
    have hle := firstRepeatEnd_le_of_eq d a (show 1 ≤ j.1 + 2 by omega)
      (show j.1 + 2 < i.1 + 2 by omega) hrep
    omega

/-- Over any field $F$, if $d \ge 2$ with $4 \nmid d$ and $X^d - a$ is irreducible over $F$, then
$P_n(a) \neq 0$ for every $n \ge 1$, so over a finite field $F$ the coset-pigeonhole bound
`firstRepeatEnd d a ≤ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) d + 2` holds automatically. -/
theorem firstRepeatEnd_le_card_sub_one_div_gcd_add_two_of_irreducible
    {F : Type*} [Field F] [Finite F] {d : ℕ} (hd : 2 ≤ d) (hd4 : ¬ 4 ∣ d) {a : F}
    (hirr : Irreducible (X ^ d - C a)) :
    firstRepeatEnd d a ≤ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) d + 2 := by
  apply firstRepeatEnd_le_card_sub_one_div_gcd_add_two
  intro k hk1 _ h0
  rcases eq_or_ne k 1 with rfl | hk_ne1
  · rw [binomialOrbit_one] at h0
    subst h0
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    exact ((irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4).mp hirr) p hp hp_dvd 0
      (zero_pow hp.ne_zero)
  · exact not_irreducible_X_pow_sub_C_of_binomialOrbit_eq_zero hd hd4 (by omega) h0 hirr

/-- Over a finite field $F$, let $d \ge 2$ with $4 \nmid d$, $a \in F$, and
$\delta = \gcd(|F| - 1, d)$. If $(X^d - a)^{[k]}$ is irreducible over $F$ for every
$1 \le k \le (|F| - 1) / \delta + 1$, then $X^d - a$ is dynamically stable over $F$. -/
theorem isDynamicallyStable_X_pow_sub_C_of_irreducible_le {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : 2 ≤ d) (hd4 : ¬ 4 ∣ d) {a : F}
    (hirr : ∀ k : ℕ, 1 ≤ k → k ≤ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) d + 1 →
      Irreducible ((X ^ d - C a : F[X]).polyIterate k)) :
    (X ^ d - C a : F[X]).IsDynamicallyStable := by
  have hirr1 : Irreducible (X ^ d - C a) := by
    simpa only [polyIterate_one] using hirr 1 le_rfl (Nat.le_add_left 1 _)
  have hm0_le : firstRepeatEnd d a ≤ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) d + 2 :=
    firstRepeatEnd_le_card_sub_one_div_gcd_add_two_of_irreducible hd hd4 hirr1
  rw [isDynamicallyStable_X_pow_sub_C_iff_forall_lt_firstRepeatEnd hd hd4]
  intro l hl hld k hk1 hk2 b hb
  exact not_irreducible_polyIterate_of_pow_eq_binomialOrbit hd hd4 hk1 hl hld ⟨b, hb⟩
    (hirr k hk1 (by omega))

/-- Source-hypothesis form of the finite-prefix stability test: if $d \ge 2$ with $4 \nmid d$,
$P_n(a) \neq 0$ for every $n \ge 1$, and $(X^d - a)^{[k]}$ is irreducible over $F$ for every
$1 \le k \le (|F| - 1) / \delta + 1$ ($\delta = \gcd(|F| - 1, d)$), then $X^d - a$ is dynamically
stable over $F$. -/
theorem isDynamicallyStable_X_pow_sub_C_of_orbit_ne_zero_and_irreducible_le
    {F : Type*} [Field F] [Finite F] {d : ℕ} (hd : 2 ≤ d) (hd4 : ¬ 4 ∣ d)
    {a : F} (horbit : ∀ n : ℕ, 1 ≤ n → binomialOrbit d a n ≠ 0)
    (hirr : ∀ k : ℕ, 1 ≤ k → k ≤ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) d + 1 →
      Irreducible ((X ^ d - C a : F[X]).polyIterate k)) :
    (X ^ d - C a : F[X]).IsDynamicallyStable := by
  have hm0_le : firstRepeatEnd d a ≤ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) d + 2 :=
    firstRepeatEnd_le_card_sub_one_div_gcd_add_two fun k hk1 _ ↦ horbit k hk1
  rw [isDynamicallyStable_X_pow_sub_C_iff_forall_lt_firstRepeatEnd hd hd4]
  intro l hl hld k hk1 hk2 b hb
  exact not_irreducible_polyIterate_of_pow_eq_binomialOrbit hd hd4 hk1 hl hld ⟨b, hb⟩
    (hirr k hk1 (by omega))

/-- If $d \ge 2$ with $4 \nmid d$ and $r_0$ is an iterate index such that $(X^d - a)^{[k]}$ is
irreducible for all $1 \le k < r_0$ while $(X^d - a)^{[r_0]}$ is reducible over a finite field $F$,
then $1 \le r_0$ and $r_0 \le \mathrm{firstRepeatEnd}\,d\,a - 1$. -/
theorem first_reducible_iterate_le_firstRepeatEnd_sub_one {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : 2 ≤ d) (hd4 : ¬ 4 ∣ d) {a : F} {r₀ : ℕ}
    (hirr_lt : ∀ k : ℕ, 1 ≤ k → k < r₀ → Irreducible ((X ^ d - C a : F[X]).polyIterate k))
    (hred : ¬ Irreducible ((X ^ d - C a : F[X]).polyIterate r₀)) :
    1 ≤ r₀ ∧ r₀ ≤ firstRepeatEnd d a - 1 := by
  have hr₀1 : 1 ≤ r₀ := by
    rcases eq_or_ne r₀ 0 with rfl | hne0
    · exact absurd irreducible_X (by simpa only [polyIterate_zero] using hred)
    · omega
  refine ⟨hr₀1, ?_⟩
  by_contra hgt
  have hstab : (X ^ d - C a : F[X]).IsDynamicallyStable := by
    rw [isDynamicallyStable_X_pow_sub_C_iff_forall_lt_firstRepeatEnd hd hd4]
    intro l hl hld k hk1 hk2 b hb
    exact not_irreducible_polyIterate_of_pow_eq_binomialOrbit hd hd4 hk1 hl hld ⟨b, hb⟩
      (hirr_lt k hk1 (by omega))
  exact hred (hstab.irreducible_polyIterate r₀)

/-- If $d \ge 2$ with $4 \nmid d$, $X^d - a$ is irreducible over a finite field $F$, and $r_0 \ge 2$
is the smallest integer with $(X^d - a)^{[r_0]}$ reducible, then
$r_0 \le \mathrm{firstRepeatEnd}\,d\,a - 1 \le (|F| - 1) / \gcd(|F| - 1, d) + 1$. -/
theorem first_reducible_iterate_le_card_sub_one_div_gcd_add_one {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : 2 ≤ d) (hd4 : ¬ 4 ∣ d) {a : F} {r₀ : ℕ} (hr₀ : 2 ≤ r₀)
    (hirr_lt : ∀ k : ℕ, 1 ≤ k → k < r₀ → Irreducible ((X ^ d - C a : F[X]).polyIterate k))
    (hred : ¬ Irreducible ((X ^ d - C a : F[X]).polyIterate r₀)) :
    r₀ ≤ firstRepeatEnd d a - 1 ∧
      firstRepeatEnd d a - 1 ≤ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) d + 1 := by
  have hirr1 : Irreducible (X ^ d - C a) := by
    simpa only [polyIterate_one] using hirr_lt 1 le_rfl (by omega)
  have h1 := (first_reducible_iterate_le_firstRepeatEnd_sub_one hd hd4 hirr_lt hred).2
  have h2 := firstRepeatEnd_le_card_sub_one_div_gcd_add_two_of_irreducible hd hd4 hirr1
  exact ⟨h1, by omega⟩

end CosetBound

/-! ### 3. Sharpness Examples for the Repeat Bound over $\mathbb{F}_7$ -/

section SharpnessZModSeven

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- First sharpness example over $\mathbb{F}_7$ (`ZMod 7`) with $d = 2$ and $a = -2$:
$P_1(-2) = -2$, $P_2(-2) = -1$, $P_3(-2) = 3$, $P_4(-2) = -3$, $P_5(-2) = -3$, so
`firstRepeatStart 2 (-2 : ZMod 7) = 4` and
`firstRepeatEnd 2 (-2 : ZMod 7) = 5 = (7 - 1) / gcd(7 - 1, 2) + 2`. -/
theorem firstRepeatEnd_two_neg_two_zmod_seven :
    binomialOrbit 2 (-2 : ZMod 7) 1 = -2 ∧
      binomialOrbit 2 (-2 : ZMod 7) 2 = -1 ∧
      binomialOrbit 2 (-2 : ZMod 7) 3 = 3 ∧
      binomialOrbit 2 (-2 : ZMod 7) 4 = -3 ∧
      binomialOrbit 2 (-2 : ZMod 7) 5 = -3 ∧
      firstRepeatStart 2 (-2 : ZMod 7) = 4 ∧
      firstRepeatEnd 2 (-2 : ZMod 7) = 5 ∧
      firstRepeatEnd 2 (-2 : ZMod 7) =
        (Nat.card (ZMod 7) - 1) / Nat.gcd (Nat.card (ZMod 7) - 1) 2 + 2 := by
  have hp1 : binomialOrbit 2 (-2 : ZMod 7) 1 = -2 := by simp
  have hp2 : binomialOrbit 2 (-2 : ZMod 7) 2 = -1 := by
    rw [binomialOrbit_succ_succ, hp1]
    decide
  have hp3 : binomialOrbit 2 (-2 : ZMod 7) 3 = 3 := by
    rw [binomialOrbit_succ_succ, hp2]
    decide
  have hp4 : binomialOrbit 2 (-2 : ZMod 7) 4 = -3 := by
    rw [binomialOrbit_succ_succ, hp3]
    decide
  have hp5 : binomialOrbit 2 (-2 : ZMod 7) 5 = -3 := by
    rw [binomialOrbit_succ_succ, hp4]
    decide
  have hne12 : binomialOrbit 2 (-2 : ZMod 7) 1 ≠ binomialOrbit 2 (-2 : ZMod 7) 2 := by
    rw [hp1, hp2]; decide
  have hne13 : binomialOrbit 2 (-2 : ZMod 7) 1 ≠ binomialOrbit 2 (-2 : ZMod 7) 3 := by
    rw [hp1, hp3]; decide
  have hne14 : binomialOrbit 2 (-2 : ZMod 7) 1 ≠ binomialOrbit 2 (-2 : ZMod 7) 4 := by
    rw [hp1, hp4]; decide
  have hne23 : binomialOrbit 2 (-2 : ZMod 7) 2 ≠ binomialOrbit 2 (-2 : ZMod 7) 3 := by
    rw [hp2, hp3]; decide
  have hne24 : binomialOrbit 2 (-2 : ZMod 7) 2 ≠ binomialOrbit 2 (-2 : ZMod 7) 4 := by
    rw [hp2, hp4]; decide
  have hne34 : binomialOrbit 2 (-2 : ZMod 7) 3 ≠ binomialOrbit 2 (-2 : ZMod 7) 4 := by
    rw [hp3, hp4]; decide
  have hm0_le : firstRepeatEnd 2 (-2 : ZMod 7) ≤ 5 :=
    firstRepeatEnd_le_of_eq 2 (-2 : ZMod 7) (by omega : 1 ≤ 4) (by omega : 4 < 5)
      (hp4.trans hp5.symm)
  have hm0_ge : 5 ≤ firstRepeatEnd 2 (-2 : ZMod 7) := by
    by_contra hlt
    have hn0_ge1 := (firstRepeatStart_spec 2 (-2 : ZMod 7)).1
    have hn0_lt := firstRepeatStart_lt_firstRepeatEnd 2 (-2 : ZMod 7)
    have heq := binomialOrbit_firstRepeatStart_eq_firstRepeatEnd 2 (-2 : ZMod 7)
    rcases (show firstRepeatEnd 2 (-2 : ZMod 7) = 2 ∨
        firstRepeatEnd 2 (-2 : ZMod 7) = 3 ∨
        firstRepeatEnd 2 (-2 : ZMod 7) = 4 by omega) with hm2 | hm3 | hm4
    · have hn1 : firstRepeatStart 2 (-2 : ZMod 7) = 1 := by omega
      rw [hn1, hm2] at heq
      exact hne12 heq
    · rcases (show firstRepeatStart 2 (-2 : ZMod 7) = 1 ∨
          firstRepeatStart 2 (-2 : ZMod 7) = 2 by omega) with hn1 | hn2
      · rw [hn1, hm3] at heq; exact hne13 heq
      · rw [hn2, hm3] at heq; exact hne23 heq
    · rcases (show firstRepeatStart 2 (-2 : ZMod 7) = 1 ∨
          firstRepeatStart 2 (-2 : ZMod 7) = 2 ∨
          firstRepeatStart 2 (-2 : ZMod 7) = 3 by omega) with hn1 | hn2 | hn3
      · rw [hn1, hm4] at heq; exact hne14 heq
      · rw [hn2, hm4] at heq; exact hne24 heq
      · rw [hn3, hm4] at heq; exact hne34 heq
  have hm0 : firstRepeatEnd 2 (-2 : ZMod 7) = 5 := le_antisymm hm0_le hm0_ge
  have hn0 : firstRepeatStart 2 (-2 : ZMod 7) = 4 := by
    have hn0_le : firstRepeatStart 2 (-2 : ZMod 7) ≤ 4 :=
      firstRepeatStart_min 2 (-2 : ZMod 7) (by omega) (by omega : 4 < 5) (hp4.trans hp5.symm)
    have hn0_ge1 := (firstRepeatStart_spec 2 (-2 : ZMod 7)).1
    have heq := binomialOrbit_firstRepeatStart_eq_firstRepeatEnd 2 (-2 : ZMod 7)
    rw [hm0, hp5] at heq
    rcases (show firstRepeatStart 2 (-2 : ZMod 7) = 1 ∨
        firstRepeatStart 2 (-2 : ZMod 7) = 2 ∨
        firstRepeatStart 2 (-2 : ZMod 7) = 3 ∨
        firstRepeatStart 2 (-2 : ZMod 7) = 4 by omega) with hn1 | hn2 | hn3 | hn4
    · rw [hn1] at heq; exact (hne14 (heq.trans hp4.symm)).elim
    · rw [hn2] at heq; exact (hne24 (heq.trans hp4.symm)).elim
    · rw [hn3] at heq; exact (hne34 (heq.trans hp4.symm)).elim
    · exact hn4
  refine ⟨hp1, hp2, hp3, hp4, hp5, hn0, hm0, ?_⟩
  rw [hm0, Nat.card_zmod]
  decide

/-- Second sharpness example over $\mathbb{F}_7$ (`ZMod 7`) with $d = 3$ and $a = 2$:
$P_1(2) = 2$, $P_2(2) = 3$, $P_3(2) = 1$, $P_4(2) = 3$, so
`firstRepeatStart 3 (2 : ZMod 7) = 2` and
`firstRepeatEnd 3 (2 : ZMod 7) = 4 = (7 - 1) / gcd(7 - 1, 3) + 2`. -/
theorem firstRepeatEnd_three_two_zmod_seven :
    binomialOrbit 3 (2 : ZMod 7) 1 = 2 ∧
      binomialOrbit 3 (2 : ZMod 7) 2 = 3 ∧
      binomialOrbit 3 (2 : ZMod 7) 3 = 1 ∧
      binomialOrbit 3 (2 : ZMod 7) 4 = 3 ∧
      firstRepeatStart 3 (2 : ZMod 7) = 2 ∧
      firstRepeatEnd 3 (2 : ZMod 7) = 4 ∧
      firstRepeatEnd 3 (2 : ZMod 7) =
        (Nat.card (ZMod 7) - 1) / Nat.gcd (Nat.card (ZMod 7) - 1) 3 + 2 := by
  have hp1 : binomialOrbit 3 (2 : ZMod 7) 1 = 2 := by simp
  have hp2 : binomialOrbit 3 (2 : ZMod 7) 2 = 3 := by
    rw [binomialOrbit_succ_succ, hp1]
    decide
  have hp3 : binomialOrbit 3 (2 : ZMod 7) 3 = 1 := by
    rw [binomialOrbit_succ_succ, hp2]
    decide
  have hp4 : binomialOrbit 3 (2 : ZMod 7) 4 = 3 := by
    rw [binomialOrbit_succ_succ, hp3]
    decide
  have hne12 : binomialOrbit 3 (2 : ZMod 7) 1 ≠ binomialOrbit 3 (2 : ZMod 7) 2 := by
    rw [hp1, hp2]; decide
  have hne13 : binomialOrbit 3 (2 : ZMod 7) 1 ≠ binomialOrbit 3 (2 : ZMod 7) 3 := by
    rw [hp1, hp3]; decide
  have hne23 : binomialOrbit 3 (2 : ZMod 7) 2 ≠ binomialOrbit 3 (2 : ZMod 7) 3 := by
    rw [hp2, hp3]; decide
  have hm0_le : firstRepeatEnd 3 (2 : ZMod 7) ≤ 4 :=
    firstRepeatEnd_le_of_eq 3 (2 : ZMod 7) (by omega : 1 ≤ 2) (by omega : 2 < 4)
      (hp2.trans hp4.symm)
  have hm0_ge : 4 ≤ firstRepeatEnd 3 (2 : ZMod 7) := by
    by_contra hlt
    have hn0_ge1 := (firstRepeatStart_spec 3 (2 : ZMod 7)).1
    have hn0_lt := firstRepeatStart_lt_firstRepeatEnd 3 (2 : ZMod 7)
    have heq := binomialOrbit_firstRepeatStart_eq_firstRepeatEnd 3 (2 : ZMod 7)
    rcases (show firstRepeatEnd 3 (2 : ZMod 7) = 2 ∨
        firstRepeatEnd 3 (2 : ZMod 7) = 3 by omega) with hm2 | hm3
    · have hn1 : firstRepeatStart 3 (2 : ZMod 7) = 1 := by omega
      rw [hn1, hm2] at heq
      exact hne12 heq
    · rcases (show firstRepeatStart 3 (2 : ZMod 7) = 1 ∨
          firstRepeatStart 3 (2 : ZMod 7) = 2 by omega) with hn1 | hn2
      · rw [hn1, hm3] at heq; exact hne13 heq
      · rw [hn2, hm3] at heq; exact hne23 heq
  have hm0 : firstRepeatEnd 3 (2 : ZMod 7) = 4 := le_antisymm hm0_le hm0_ge
  have hn0 : firstRepeatStart 3 (2 : ZMod 7) = 2 := by
    have hn0_le : firstRepeatStart 3 (2 : ZMod 7) ≤ 2 :=
      firstRepeatStart_min 3 (2 : ZMod 7) (by omega) (by omega : 2 < 4) (hp2.trans hp4.symm)
    have hn0_ge1 := (firstRepeatStart_spec 3 (2 : ZMod 7)).1
    have heq := binomialOrbit_firstRepeatStart_eq_firstRepeatEnd 3 (2 : ZMod 7)
    rw [hm0, hp4] at heq
    rcases (show firstRepeatStart 3 (2 : ZMod 7) = 1 ∨
        firstRepeatStart 3 (2 : ZMod 7) = 2 by omega) with hn1 | hn2
    · rw [hn1] at heq; exact (hne12 (heq.trans hp2.symm)).elim
    · exact hn2
  refine ⟨hp1, hp2, hp3, hp4, hn0, hm0, ?_⟩
  rw [hm0, Nat.card_zmod]
  decide

end SharpnessZModSeven

/-! ### 4. Sign Symmetry for Odd-Degree Binomials -/

section OddSignSymmetry

/-- Over any field $K$, when $d$ is odd, $X^d - a \in K[X]$ is dynamically stable over $K$ if and
only if $X^d + a \in K[X]$ is dynamically stable over $K$ (proved via linear conjugation by
$u(X) = -X$, and matching the odd-degree orbit identity $P_n(-a) = -P_n(a)$). -/
theorem isDynamicallyStable_X_pow_sub_C_iff_add_of_odd {K : Type*} [Field K]
    {d : ℕ} (hd : Odd d) (a : K) :
    (X ^ d - C a : K[X]).IsDynamicallyStable ↔ (X ^ d + C a : K[X]).IsDynamicallyStable := by
  have hneg_one : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hconj : C (-1 : K)⁻¹ * (X ^ d - C a : K[X]).comp (C (-1 : K) * X) = X ^ d + C a := by
    have hpow : (C (-1 : K) * X : K[X]) ^ d = -(X ^ d) := by
      rw [mul_pow, ← C_pow, hd.neg_one_pow, map_neg, map_one, neg_one_mul]
    rw [sub_comp, pow_comp, X_comp, C_comp, hpow, inv_neg, inv_one, map_neg, map_one]
    ring
  rw [← hconj]
  exact (isDynamicallyStable_C_inv_mul_comp_C_mul_X_iff (X ^ d - C a) hneg_one).symm

end OddSignSymmetry

/-! ### 5. Non-Monic Binomials $g(X) = b X^d - c$ -/

section NonMonicBinomials

/-- Over a finite field $F$, let $g(X) = b X^d - c \in F[X]$ with $b \neq 0$, $c \in F$, and
$d \ge 2$. If there exists a prime factor $l \mid d$ such that $l \nmid |F| - 1$, then $g(X)$ is
reducible over $F$. -/
theorem not_irreducible_C_mul_X_pow_sub_C_of_not_dvd {F : Type*} [Field F] [Finite F]
    {d : ℕ} {b : F} (hb : b ≠ 0) (c : F)
    {l : ℕ} (hl : l.Prime) (hld : l ∣ d) (hlq : ¬ l ∣ Nat.card F - 1) :
    ¬ Irreducible (C b * X ^ d - C c : F[X]) := by
  intro hirr
  have hunit : IsUnit (C b⁻¹ : F[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hb))
  have hassoc : Associated (C b * X ^ d - C c : F[X]) (X ^ d - C (c * b⁻¹) : F[X]) := by
    refine ⟨hunit.unit, ?_⟩
    rw [IsUnit.unit_spec, mul_comm _ (C b⁻¹), mul_sub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hb,
      map_one, one_mul, ← C_mul, mul_comm b⁻¹ c]
  have hirr_monic : Irreducible (X ^ d - C (c * b⁻¹) : F[X]) := hassoc.irreducible hirr
  exact hlq (prime_dvd_card_sub_one_of_irreducible_X_pow_sub_C hirr_monic hl hld)

/-- Algebraic characterization of linear conjugation of a non-monic binomial $g(X) = b X^d - c$
($b \in F$, $c \neq 0$, $d \ge 1$) to a monic binomial $f(X) = X^d - a$ via $u(X) = \lambda X$:
1. For $\lambda, a \in F^\times$, $b X^d - c = \lambda^{-1} ((\lambda X)^d - a)$ holds if and only
   if $b = \lambda^{d - 1}$ and $c = a \lambda^{-1}$ (which in particular requires $b \neq 0$), and
   whenever this holds, $g$ is dynamically stable over $F$ if and only if $X^d - a$ is dynamically
   stable over $F$.
2. Consequently, such $a, \lambda \in F^\times$ exist if and only if $b \in (F^\times)^{d - 1}$. -/
theorem exists_linear_conj_X_pow_sub_C_iff {F : Type*} [Field F]
    {d : ℕ} (hd : 1 ≤ d) (b : F) {c : F} (hc : c ≠ 0) :
    ((∃ a u : F, a ≠ 0 ∧ u ≠ 0 ∧
        (C b * X ^ d - C c : F[X]) = C u⁻¹ * (X ^ d - C a : F[X]).comp (C u * X)) ↔
      ∃ u : Fˣ, ((u ^ (d - 1) : Fˣ) : F) = b) ∧
    (∀ a u : F, u ≠ 0 →
      (C b * X ^ d - C c : F[X]) = C u⁻¹ * (X ^ d - C a : F[X]).comp (C u * X) →
      ((C b * X ^ d - C c : F[X]).IsDynamicallyStable ↔
        (X ^ d - C a : F[X]).IsDynamicallyStable)) := by
  have hcomp_eq : ∀ a u : F, u ≠ 0 →
      C u⁻¹ * (X ^ d - C a : F[X]).comp (C u * X) = C (u ^ (d - 1)) * X ^ d - C (a * u⁻¹) := by
    intro a u hu
    have hu_pow : u⁻¹ * u ^ d = u ^ (d - 1) := by
      rcases Nat.exists_eq_add_of_le' hd with ⟨k, rfl⟩
      rw [Nat.add_sub_cancel, pow_succ', ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
    rw [sub_comp, pow_comp, X_comp, C_comp, mul_pow, ← C_pow, mul_sub, ← mul_assoc, ← C_mul,
      hu_pow, ← C_mul, mul_comm u⁻¹ a]
  refine ⟨⟨?_, ?_⟩, fun a u hu hEq ↦ by
    rw [hEq]
    exact isDynamicallyStable_C_inv_mul_comp_C_mul_X_iff (X ^ d - C a) hu⟩
  · rintro ⟨a, u, _, hu, hEq⟩
    rw [hcomp_eq a u hu] at hEq
    have hcoeff := congrArg (fun p : F[X] ↦ p.coeff d) hEq
    have hd_ne0 : d ≠ 0 := by omega
    simp only [coeff_sub, coeff_C_mul, coeff_X_pow, ite_true, coeff_C, hd_ne0, ite_false, mul_one,
      sub_zero] at hcoeff
    exact ⟨Units.mk0 u hu, by simpa using hcoeff.symm⟩
  · rintro ⟨u, hu_pow⟩
    refine ⟨c * (u : F), (u : F), mul_ne_zero hc u.ne_zero, u.ne_zero, ?_⟩
    rw [hcomp_eq (c * (u : F)) (u : F) u.ne_zero]
    have hb_eq : (u : F) ^ (d - 1) = b := by simpa using hu_pow
    have hc_eq : c * (u : F) * (u : F)⁻¹ = c := mul_inv_cancel_right₀ u.ne_zero c
    rw [hb_eq, hc_eq]

/-- Over a finite field $F$, if $d \ge 1$ satisfies $\gcd(d - 1, |F| - 1) = 1$, then for every
$b \neq 0$ and $c \neq 0$ in $F$ there exist $a \neq 0$ and $\lambda \neq 0$ in $F$ such that
$b X^d - c = \lambda^{-1} ((\lambda X)^d - a)$ and $b X^d - c$ is dynamically stable over $F$ if
and only if $X^d - a$ is dynamically stable over $F$. -/
theorem exists_linear_conj_X_pow_sub_C_of_coprime {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime (d - 1) (Nat.card F - 1))
    {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ a u : F, a ≠ 0 ∧ u ≠ 0 ∧
      (C b * X ^ d - C c : F[X]) = C u⁻¹ * (X ^ d - C a : F[X]).comp (C u * X) ∧
      ((C b * X ^ d - C c : F[X]).IsDynamicallyStable ↔
        (X ^ d - C a : F[X]).IsDynamicallyStable) := by
  have hmemb : Units.mk0 b hb ∈ (powMonoidHom (d - 1) : Fˣ →* Fˣ).range := by
    rw [IsCyclic.mem_range_powMonoidHom_iff, Nat.card_units, Nat.gcd_comm, hcop.gcd_eq_one,
      Nat.div_one, ← Nat.card_units]
    exact pow_card_eq_one'
  rcases hmemb with ⟨u, hu⟩
  have hchar := exists_linear_conj_X_pow_sub_C_iff hd b hc
  rcases hchar.1.mpr ⟨u, by simpa [powMonoidHom] using congrArg Units.val hu⟩ with
    ⟨a, lam, ha, hlam, hEq⟩
  exact ⟨a, lam, ha, hlam, hEq, hchar.2 a lam hlam hEq⟩

/-- Counterexample on $F = \mathbb{F}_7$ (`ZMod 7`) with $d = 3$, $b = 3$, $c = 1$: every prime
factor of $d = 3$ divides $|\mathbb{F}_7| - 1 = 6$ (and $4 \nmid 3$), yet $3 \notin
(\mathbb{F}_7^\times)^2$, so no $a, \lambda \in \mathbb{F}_7^\times$ satisfy
$3 X^3 - 1 = \lambda^{-1} ((\lambda X)^3 - a)$. -/
theorem exists_nonmonic_binomial_not_conjugate_zmod_seven :
    2 ≤ (3 : ℕ) ∧ ¬ 4 ∣ (3 : ℕ) ∧
      (∀ l : ℕ, l.Prime → l ∣ 3 → l ∣ Nat.card (ZMod 7) - 1) ∧
      (3 : ZMod 7) ≠ 0 ∧ (1 : ZMod 7) ≠ 0 ∧
      ¬ ∃ a u : ZMod 7, a ≠ 0 ∧ u ≠ 0 ∧
        (C (3 : ZMod 7) * X ^ 3 - C (1 : ZMod 7) : (ZMod 7)[X]) =
          C u⁻¹ * (X ^ 3 - C a : (ZMod 7)[X]).comp (C u * X) := by
  have hb : (3 : ZMod 7) ≠ 0 := by decide
  have hc : (1 : ZMod 7) ≠ 0 := by decide
  have hno_sq : ∀ u : ZMod 7, u ^ 2 ≠ 3 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨by omega, by omega, ?_, hb, hc, ?_⟩
  · intro l hl hld
    have hl3 : l = 3 := by
      rcases (Nat.prime_three.dvd_iff_eq hl.ne_one).mp hld with rfl
      rfl
    rw [hl3, Nat.card_zmod]
    decide
  · rw [(exists_linear_conj_X_pow_sub_C_iff (by omega : 1 ≤ 3) (3 : ZMod 7) hc).1]
    rintro ⟨u, hu⟩
    exact hno_sq (u : ZMod 7) (by simpa using hu)

end NonMonicBinomials

end Papers.arxiv_2212_10518
