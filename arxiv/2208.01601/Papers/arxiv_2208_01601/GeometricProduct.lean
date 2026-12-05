module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael E. Zieve,
"A note on the paper arXiv:2207.13335", arXiv:2208.01601 (v1),
https://arxiv.org/abs/2208.01601. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.Finite.GaloisField

import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Geometric-Sum Factor Collapse and Permutations on the Unit Circle

Over a finite field $F$ of square cardinality $|F| = q^2$, the subgroup $\mu_{q + 1}$ of
$(q + 1)$-th roots of unity carries the Frobenius conjugation $u \mapsto u^q = u^{-1}$. For any
nonnegative integers $s, t \in \mathbb{N}$, a geometric-sum polynomial
$P_{s, t}(X) = \sum_{j = 0}^s X^{j t}$ transforms under Frobenius conjugation on $\mu_{q + 1}$ by
$P_{s, t}(u)^q = u^{-s t} P_{s, t}(u)$. Consequently, whenever $P_{s, t}(u) \neq 0$, its
$(q - 1)$-st power collapses on $\mu_{q + 1}$ to the pure monomial $u^{-s t}$.

This module establishes the conjugate-collapse identity, the arithmetic criterion for $P_{s, t}$
to have no zeros on $\mu_{q + 1}$, and the resulting equivalence for a product
$B(X) = A(X) \prod_{i = 1}^m \sum_{j = 0}^{s_i} X^{j t_i}$ to induce a permutation
$u \mapsto u^r B(u)^{q - 1}$ of $\mu_{q + 1}$, together with its `LaurentPolynomial.smeval`
formulation on `rootsOfUnity (q + 1) F`, its concrete specialization to
`GaloisField p (2 * k)`, and unconditional sharpness witnesses showing the necessity of both
coprimality hypotheses.

## Main declarations

- `Papers.arxiv_2208_01601.eval_geomSum_pow_eq_zpow_of_mem_unitCircle`: on $|F| = q^2$, if
  $u^{q + 1} = 1$ and $\sum_{j = 0}^s u^{j t} \neq 0$, then
  $(\sum_{j = 0}^s u^{j t})^{q - 1} = u^{-s t}$.
- `Papers.arxiv_2208_01601.forall_eval_geomSum_ne_zero_on_unitCircle_iff`: on $|F| = q^2$, the
  geometric sum $\sum_{j = 0}^s X^{j t}$ vanishes nowhere on $\{u \in F \mid u^{q + 1} = 1\}$ if
  and only if $\gcd(s + 1, q) = 1$ and $\gcd((q + 1) / \gcd(t, q + 1), s + 1) = 1$.
- `Papers.arxiv_2208_01601.bijOn_zpow_mul_prod_geomSum_pow_iff`: characterization of when
  $u \mapsto u^r (A(u) \prod_{i = 1}^m \sum_{j = 0}^{s_i} u^{j t_i})^{q - 1}$ permutes
  $\{u \in F \mid u^{q + 1} = 1\}$ in terms of the monomial-shifted map
  $u \mapsto u^{r - \sum_{i = 1}^m s_i t_i} A(u)^{q - 1}$ and indexwise coprimality.
- `Papers.arxiv_2208_01601.bijOn_smeval_prod_geomSum_pow_iff`: equivalent Laurent-polynomial
  formulation via `LaurentPolynomial.smeval` on `rootsOfUnity (q + 1) F`.
- `Papers.arxiv_2208_01601.bijOn_zpow_mul_prod_geomSum_pow_iff_galoisField`: specialization to
  `GaloisField p (2 * k)` with $q = p^k$ for $k > 0$.
- `Papers.arxiv_2208_01601.bijOn_cube_mul_geomSum_two_pow_three_four`: concrete positive
  instance on `GaloisField 2 (2 * 2)` ($\mathbb{F}_{16}$, $q = 4$).
- `Papers.arxiv_2208_01601.not_bijOn_zpow_mul_geomSum_pow_of_not_coprime_base`,
  `Papers.arxiv_2208_01601.not_bijOn_zpow_mul_geomSum_pow_of_not_coprime_div_gcd`: unconditional
  sharpness counterexamples on `GaloisField 2 2` ($\mathbb{F}_4$, $q = 2$) demonstrating the
  independent necessity of each coprimality condition.

## Source correspondence

- `main.tex`:
  - : `Papers.arxiv_2208_01601.eval_geomSum_pow_eq_zpow_of_mem_unitCircle`,
    `Papers.arxiv_2208_01601.forall_eval_geomSum_ne_zero_on_unitCircle_iff`,
    `Papers.arxiv_2208_01601.bijOn_zpow_mul_prod_geomSum_pow_iff`,
    `Papers.arxiv_2208_01601.bijOn_smeval_prod_geomSum_pow_iff`,
    `Papers.arxiv_2208_01601.bijOn_zpow_mul_prod_geomSum_pow_iff_galoisField`,
    `Papers.arxiv_2208_01601.bijOn_cube_mul_geomSum_two_pow_three_four`,
    `Papers.arxiv_2208_01601.not_bijOn_zpow_mul_geomSum_pow_of_not_coprime_base`,
    `Papers.arxiv_2208_01601.not_bijOn_zpow_mul_geomSum_pow_of_not_coprime_div_gcd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01601

open Finset Polynomial

section Helpers

variable {F : Type*} [Field F] [Finite F] {q : ℕ}

private lemma two_le_of_natCard_eq_sq (hq : Nat.card F = q ^ 2) : 2 ≤ q := by
  have hlt : 1 < Nat.card F := Finite.one_lt_card
  rw [hq] at hlt
  by_contra! hle
  interval_cases q <;> simp at hlt

private lemma exists_ringChar_pow_eq_of_natCard_eq_sq (hq : Nat.card F = q ^ 2) :
    ∃ k : ℕ, 0 < k ∧ q = ringChar F ^ k := by
  let _ := Fintype.ofFinite F
  obtain ⟨d, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hpow : ringChar F ^ (d : ℕ) = q ^ 2 := by
    rw [← hcard, ← Nat.card_eq_fintype_card, hq]
  have hdvd : q ∣ ringChar F ^ (d : ℕ) := ⟨q, hpow.trans (sq q)⟩
  obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  refine ⟨k, ?_, hk_eq⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [pow_zero] at hk_eq
    omega
  · exact hk_pos

private lemma pow_q_ringHom_exists (hq : Nat.card F = q ^ 2) :
    ∃ φ : F →+* F, ∀ x : F, φ x = x ^ q := by
  obtain ⟨k, _, hk⟩ := exists_ringChar_pow_eq_of_natCard_eq_sq hq
  have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  refine ⟨iterateFrobenius F (ringChar F) k, fun x ↦ ?_⟩
  rw [iterateFrobenius_def, ← hk]

private lemma natCast_ne_zero_iff_coprime_of_natCard_eq_sq (hq : Nat.card F = q ^ 2) (n : ℕ) :
    (n : F) ≠ 0 ↔ n.Coprime q := by
  obtain ⟨k, hk, hqk⟩ := exists_ringChar_pow_eq_of_natCard_eq_sq hq
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  rw [hqk, Nat.coprime_pow_right_iff hk, Nat.coprime_comm, hp.coprime_iff_not_dvd, Ne,
    ringChar.spec]

end Helpers

section FieldHelpers

variable {F : Type*} [Field F] {q : ℕ}

private lemma ne_zero_of_pow_succ_eq_one {u : F} (hu : u ^ (q + 1) = 1) : u ≠ 0 := by
  rintro rfl
  rw [zero_pow (Nat.succ_ne_zero q)] at hu
  exact zero_ne_one hu

private lemma eval_geomSum_eq_sum_pow (s t : ℕ) (u : F) :
    (∑ j ∈ Finset.range (s + 1), (X : F[X]) ^ (j * t)).eval u =
      ∑ j ∈ Finset.range (s + 1), (u ^ t) ^ j := by
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_pow, eval_X, mul_comm, pow_mul]

private lemma prod_zpow_eq_zpow_sum {ι : Type*} (I : Finset ι) {u : F} (hu : u ≠ 0)
    (e : ι → ℤ) : (∏ i ∈ I, u ^ e i) = u ^ (∑ i ∈ I, e i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hu, ih]

end FieldHelpers

/-- Over a finite field $F$ of cardinality $|F| = q^2$, if $u \in F$ satisfies $u^{q + 1} = 1$
and the geometric sum $\sum_{j = 0}^s u^{j t}$ is nonzero, then raising that sum to the
$(q - 1)$-st power yields $u^{-s t}$. -/
theorem eval_geomSum_pow_eq_zpow_of_mem_unitCircle
    {F : Type*} [Field F] [Finite F] {q : ℕ} (hq : Nat.card F = q ^ 2) (s t : ℕ) {u : F}
    (hu : u ^ (q + 1) = 1)
    (hne : (∑ j ∈ Finset.range (s + 1), (X : F[X]) ^ (j * t)).eval u ≠ 0) :
    ((∑ j ∈ Finset.range (s + 1), (X : F[X]) ^ (j * t)).eval u) ^ (q - 1) =
      u ^ (-((s * t : ℕ) : ℤ)) := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hu0 : u ≠ 0 := ne_zero_of_pow_succ_eq_one hu
  have huq : u ^ q = u⁻¹ := eq_inv_of_mul_eq_one_left (by rwa [← pow_succ])
  obtain ⟨φ, hφ⟩ := pow_q_ringHom_exists hq
  set S : F := (∑ j ∈ Finset.range (s + 1), (X : F[X]) ^ (j * t)).eval u
  have hS_sum : S = ∑ j ∈ Finset.range (s + 1), u ^ (j * t) := by
    simp only [S, eval_finsetSum, eval_pow, eval_X]
  have hSq : S ^ q = ∑ j ∈ Finset.range (s + 1), u⁻¹ ^ (j * t) := by
    rw [← hφ S, hS_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_pow, hφ u, huq]
  have hmul : u ^ (s * t) * S ^ q = S := by
    rw [hSq, Finset.mul_sum]
    have hterm :
        ∑ j ∈ Finset.range (s + 1), u ^ (s * t) * u⁻¹ ^ (j * t) =
          ∑ j ∈ Finset.range (s + 1), u ^ ((s + 1 - 1 - j) * t) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsplit : s * t = (s - j) * t + j * t := by
        rw [← add_mul, Nat.sub_add_cancel hjle]
      rw [Nat.add_sub_cancel, hsplit, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hu0,
        one_pow, mul_one]
    rw [hterm, Finset.sum_range_reflect (fun k ↦ u ^ (k * t)) (s + 1), ← hS_sum]
  have hq_split : S ^ q = S ^ (q - 1) * S := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q), pow_succ]
  have hcancel : u ^ (s * t) * S ^ (q - 1) = 1 := by
    apply mul_right_cancel₀ hne
    rw [mul_assoc, ← hq_split, hmul, one_mul]
  rw [zpow_neg, zpow_natCast]
  exact eq_inv_of_mul_eq_one_right hcancel

/-- Over a finite field $F$ of cardinality $|F| = q^2$, the geometric sum
$\sum_{j = 0}^s X^{j t} \in F[X]$ has no root on $\{u \in F \mid u^{q + 1} = 1\}$ if and only if
$s + 1$ is coprime to $q$ and $(q + 1) / \gcd(t, q + 1)$ is coprime to $s + 1$. -/
theorem forall_eval_geomSum_ne_zero_on_unitCircle_iff
    {F : Type*} [Field F] [Finite F] {q : ℕ} (hq : Nat.card F = q ^ 2) (s t : ℕ) :
    (∀ u : F, u ^ (q + 1) = 1 →
      (∑ j ∈ Finset.range (s + 1), (X : F[X]) ^ (j * t)).eval u ≠ 0) ↔
      (s + 1).Coprime q ∧ ((q + 1) / t.gcd (q + 1)).Coprime (s + 1) := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  set g := t.gcd (q + 1)
  set d := (q + 1) / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right t (Nat.succ_pos q)
  have hd_mul : g * d = q + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right t (q + 1))
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · rw [hd0, mul_zero] at hd_mul
      omega
    · exact hd_pos
  refine ⟨fun hall ↦ ?_, fun ⟨hcop_q, hcop_d⟩ u hu ↦ ?_⟩
  · have h1 : ((s + 1 : ℕ) : F) ≠ 0 := by
      have hu1 := hall 1 (one_pow (q + 1))
      rwa [eval_geomSum_eq_sum_pow, one_pow, one_geom_sum] at hu1
    refine ⟨(natCast_ne_zero_iff_coprime_of_natCard_eq_sq hq (s + 1)).mp h1, ?_⟩
    by_contra hnot_cop
    set c := d.gcd (s + 1)
    have hc_pos : 0 < c := Nat.gcd_pos_of_pos_right d (Nat.succ_pos s)
    have hc_ne1 : c ≠ 1 := by
      rwa [Nat.coprime_iff_gcd_eq_one] at hnot_cop
    have hc_gt1 : 1 < c := by omega
    have hdvd_card : q + 1 ∣ Nat.card F - 1 := by
      rw [hq]
      refine ⟨q - 1, ?_⟩
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
      ring
    obtain ⟨ζ, hζ⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := F) hdvd_card
    have hζt : IsPrimitiveRoot (ζ ^ t) d := by
      have hraw := hζ.pow_div_gcd t (by rw [Nat.gcd_comm]; exact hg_pos.ne')
      simpa only [Nat.gcd_comm (q + 1) t] using hraw
    have hc_dvd_d : c ∣ d := Nat.gcd_dvd_left d (s + 1)
    have hdc_dvd : d / c ∣ d := Nat.div_dvd_of_dvd hc_dvd_d
    have hdc_ne0 : d / c ≠ 0 := by
      intro h0
      have hmul_dc : c * (d / c) = d := Nat.mul_div_cancel' hc_dvd_d
      rw [h0, mul_zero] at hmul_dc
      omega
    have hd_div_dc : d / (d / c) = c := Nat.div_div_self hc_dvd_d hd_pos.ne'
    let u : F := ζ ^ (d / c)
    have hu_mem : u ^ (q + 1) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hut_prim : IsPrimitiveRoot (u ^ t) c := by
      have hpow_comm : u ^ t = (ζ ^ t) ^ (d / c) := by
        simp only [u, ← pow_mul, mul_comm]
      have hprim := hζt.pow_of_dvd hdc_ne0 hdc_dvd
      rwa [← hpow_comm, hd_div_dc] at hprim
    have hut_ne1 : u ^ t ≠ 1 := hut_prim.ne_one hc_gt1
    have hut_pow : (u ^ t) ^ (s + 1) = 1 := by
      obtain ⟨m, hm⟩ := Nat.gcd_dvd_right d (s + 1)
      rw [hm, pow_mul, hut_prim.pow_eq_one, one_pow]
    have hzero : (∑ j ∈ Finset.range (s + 1), (X : F[X]) ^ (j * t)).eval u = 0 := by
      rw [eval_geomSum_eq_sum_pow]
      have hgm := geom_sum_mul (u ^ t) (s + 1)
      rw [hut_pow, sub_self] at hgm
      exact (mul_eq_zero.mp hgm).resolve_right (sub_ne_zero.mpr hut_ne1)
    exact hall u hu_mem hzero
  · rw [eval_geomSum_eq_sum_pow]
    by_cases hw : u ^ t = 1
    · rw [hw, one_geom_sum]
      exact (natCast_ne_zero_iff_coprime_of_natCard_eq_sq hq (s + 1)).mpr hcop_q
    · intro hsum0
      have hws : (u ^ t) ^ (s + 1) = 1 := by
        have hgm := geom_sum_mul (u ^ t) (s + 1)
        rw [hsum0, zero_mul] at hgm
        exact sub_eq_zero.mp hgm.symm
      have hwd : (u ^ t) ^ d = 1 := by
        obtain ⟨a, ha⟩ := Nat.gcd_dvd_left t (q + 1)
        have htd : t * d = (q + 1) * a := by
          calc t * d = (g * a) * d := by rw [← ha]
            _ = (g * d) * a := by ring
            _ = (q + 1) * a := by rw [hd_mul]
        rw [← pow_mul, htd, pow_mul, hu, one_pow]
      have hwgcd : (u ^ t) ^ (d.gcd (s + 1)) = 1 :=
        pow_gcd_eq_one.mpr ⟨hwd, hws⟩
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop_d, pow_one] at hwgcd
      exact hw hwgcd

private lemma eqOn_zpow_mul_prod_geomSum_pow
    {F : Type*} [Field F] [Finite F] {q m : ℕ} (hq : Nat.card F = q ^ 2)
    (r : ℤ) (s t : Fin m → ℕ) (A : F[X])
    (hall : ∀ i : Fin m, ∀ u : F, u ^ (q + 1) = 1 →
      (∑ j ∈ Finset.range (s i + 1), (X : F[X]) ^ (j * t i)).eval u ≠ 0) :
    Set.EqOn
      (fun u : F ↦
        u ^ r *
          ((A * ∏ i : Fin m, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i)).eval u) ^ (q - 1))
      (fun u : F ↦ u ^ (r - ↑(∑ i : Fin m, s i * t i)) * (A.eval u) ^ (q - 1))
      {u : F | u ^ (q + 1) = 1} := by
  intro u hu
  have hu0 : u ≠ 0 := ne_zero_of_pow_succ_eq_one hu
  dsimp only
  rw [eval_mul, eval_prod, mul_pow, ← Finset.prod_pow]
  have hprod :
      (∏ i : Fin m,
          ((∑ j ∈ Finset.range (s i + 1), (X : F[X]) ^ (j * t i)).eval u) ^ (q - 1)) =
        u ^ (-(↑(∑ i : Fin m, s i * t i) : ℤ)) := by
    have hcongr :
        (∏ i : Fin m,
            ((∑ j ∈ Finset.range (s i + 1), (X : F[X]) ^ (j * t i)).eval u) ^ (q - 1)) =
          ∏ i : Fin m, u ^ (-((s i * t i : ℕ) : ℤ)) :=
      Finset.prod_congr rfl fun i _ ↦
        eval_geomSum_pow_eq_zpow_of_mem_unitCircle hq (s i) (t i) hu (hall i u hu)
    rw [hcongr, prod_zpow_eq_zpow_sum Finset.univ hu0, Finset.sum_neg_distrib, Nat.cast_sum]
  rw [hprod, sub_eq_add_neg, zpow_add₀ hu0]
  ring

/-- Over a finite field $F$ of cardinality $|F| = q^2$, let $r \in \mathbb{Z}$, let
$s, t : \mathrm{Fin}\,m \to \mathbb{N}$, and let $A \in F[X]$. Writing
$B(X) = A(X) \prod_{i = 1}^m \sum_{j = 0}^{s_i} X^{j t_i}$, the map
$u \mapsto u^r B(u)^{q - 1}$ permutes $\{u \in F \mid u^{q + 1} = 1\}$ if and only if
$u \mapsto u^{r - \sum_{i = 1}^m s_i t_i} A(u)^{q - 1}$ permutes
$\{u \in F \mid u^{q + 1} = 1\}$ and, for every $i$, $\gcd(s_i + 1, q) = 1$ and
$(q + 1) / \gcd(t_i, q + 1)$ is coprime to $s_i + 1$. -/
theorem bijOn_zpow_mul_prod_geomSum_pow_iff
    {F : Type*} [Field F] [Finite F] {q m : ℕ} (hq : Nat.card F = q ^ 2)
    (r : ℤ) (s t : Fin m → ℕ) (A : F[X]) :
    Set.BijOn
      (fun u : F ↦
        u ^ r *
          ((A * ∏ i : Fin m, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i)).eval u) ^ (q - 1))
      {u : F | u ^ (q + 1) = 1} {u : F | u ^ (q + 1) = 1} ↔
      Set.BijOn
        (fun u : F ↦ u ^ (r - ↑(∑ i : Fin m, s i * t i)) * (A.eval u) ^ (q - 1))
        {u : F | u ^ (q + 1) = 1} {u : F | u ^ (q + 1) = 1} ∧
        ∀ i : Fin m, (s i + 1).Coprime q ∧ ((q + 1) / (t i).gcd (q + 1)).Coprime (s i + 1) := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  refine ⟨fun hbij ↦ ?_, fun ⟨hbij, hcop⟩ ↦ ?_⟩
  · have hall : ∀ i : Fin m, ∀ u : F, u ^ (q + 1) = 1 →
        (∑ j ∈ Finset.range (s i + 1), (X : F[X]) ^ (j * t i)).eval u ≠ 0 := by
      intro i u hu
      have hmem :
          (u ^ r *
              ((A * ∏ i : Fin m, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i)).eval u) ^
                (q - 1)) ^
            (q + 1) = 1 :=
        hbij.mapsTo hu
      have hval_ne :
          u ^ r *
              ((A * ∏ i : Fin m, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i)).eval u) ^
                (q - 1) ≠ 0 :=
        ne_zero_of_pow_succ_eq_one hmem
      have hpow_ne :
          ((A * ∏ i : Fin m, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i)).eval u) ^
            (q - 1) ≠ 0 :=
        right_ne_zero_of_mul hval_ne
      have heval_ne :
          (A * ∏ i : Fin m, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i)).eval u ≠ 0 := by
        intro h0
        apply hpow_ne
        rw [h0, zero_pow (by omega : q - 1 ≠ 0)]
      rw [eval_mul, eval_prod] at heval_ne
      exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul heval_ne) i (Finset.mem_univ i)
    refine ⟨hbij.congr (eqOn_zpow_mul_prod_geomSum_pow hq r s t A hall), fun i ↦ ?_⟩
    exact (forall_eval_geomSum_ne_zero_on_unitCircle_iff hq (s i) (t i)).mp (hall i)
  · have hall : ∀ i : Fin m, ∀ u : F, u ^ (q + 1) = 1 →
        (∑ j ∈ Finset.range (s i + 1), (X : F[X]) ^ (j * t i)).eval u ≠ 0 := fun i ↦
      (forall_eval_geomSum_ne_zero_on_unitCircle_iff hq (s i) (t i)).mpr (hcop i)
    exact hbij.congr (eqOn_zpow_mul_prod_geomSum_pow hq r s t A hall).symm

private lemma image_val_rootsOfUnity_eq_unitCircle {F : Type*} [Field F] (n : ℕ) [NeZero n] :
    Units.val '' (rootsOfUnity n F : Set Fˣ) = {u : F | u ^ n = 1} := by
  ext x
  simp only [Set.mem_image, SetLike.mem_coe, mem_rootsOfUnity', Set.mem_ofPred_eq]
  refine ⟨fun ⟨u, hu, hval⟩ ↦ hval ▸ hu, fun hx ↦ ⟨(rootsOfUnity.mkOfPowEq x hx : Fˣ), hx, rfl⟩⟩

private lemma smeval_T_mul_toLaurent_pow_eq {F : Type*} [Field F] (v : ℤ) (P : F[X]) (d : ℕ)
    (u : Fˣ) :
    (LaurentPolynomial.T v * P.toLaurent ^ d).smeval u = (u : F) ^ v * (P.eval (u : F)) ^ d := by
  rw [← LaurentPolynomial.eval₂_eq_smeval, map_mul, map_pow, LaurentPolynomial.eval₂_T,
    LaurentPolynomial.eval₂_toLaurent, Algebra.algebraMap_self, Polynomial.eval₂_id,
    Units.val_zpow_eq_zpow_val]

private lemma bijOn_smeval_T_mul_toLaurent_pow_iff {F : Type*} [Field F] (q : ℕ) (v : ℤ)
    (P : F[X]) :
    Set.BijOn
      (LaurentPolynomial.T v * P.toLaurent ^ (q - 1)).smeval
      (rootsOfUnity (q + 1) F : Set Fˣ)
      (Units.val '' (rootsOfUnity (q + 1) F : Set Fˣ)) ↔
      Set.BijOn
        (fun u : F ↦ u ^ v * (P.eval u) ^ (q - 1))
        {u : F | u ^ (q + 1) = 1} {u : F | u ^ (q + 1) = 1} := by
  let S : Set Fˣ := (rootsOfUnity (q + 1) F : Set Fˣ)
  have hSU : Units.val '' S = {u : F | u ^ (q + 1) = 1} :=
    image_val_rootsOfUnity_eq_unitCircle (q + 1)
  let f : F → F := fun u ↦ u ^ v * (P.eval u) ^ (q - 1)
  have hfn : (LaurentPolynomial.T v * P.toLaurent ^ (q - 1)).smeval = f ∘ Units.val := by
    ext u
    exact smeval_T_mul_toLaurent_pow_eq v P (q - 1) u
  have hbij_img :
      Set.BijOn (f ∘ Units.val) S (Units.val '' S) ↔
        Set.BijOn f (Units.val '' S) (Units.val '' S) := by
    have hval : Set.BijOn (Units.val : Fˣ → F) S (Units.val '' S) :=
      Units.val_injective.injOn.bijOn_image
    refine ⟨fun hcomp ↦ ⟨?_, ?_, ?_⟩, fun hf ↦ hf.comp hval⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact hcomp.mapsTo hu
    · rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ heq
      exact congrArg Units.val (hcomp.injOn hu₁ hu₂ heq)
    · intro y hy
      obtain ⟨u, hu, hfu⟩ := hcomp.surjOn hy
      exact ⟨(u : F), ⟨u, hu, rfl⟩, hfu⟩
  change Set.BijOn _ S (Units.val '' S) ↔ _
  rw [hfn, hbij_img, hSU]

/-- Laurent-polynomial formulation via `LaurentPolynomial.smeval` on `rootsOfUnity (q + 1) F`:
for $|F| = q^2$, $r \in \mathbb{Z}$, $s, t : \mathrm{Fin}\,m \to \mathbb{N}$, and $A \in F[X]$,
evaluating $T^r B(T)^{q - 1}$ with $B(X) = A(X) \prod_{i = 1}^m \sum_{j = 0}^{s_i} X^{j t_i}$
bijects `rootsOfUnity (q + 1) F` onto its underlying set in $F$ if and only if
$T^{r - \sum_{i = 1}^m s_i t_i} A(T)^{q - 1}$ does so and each factor satisfies both coprimality
conditions. -/
theorem bijOn_smeval_prod_geomSum_pow_iff
    {F : Type*} [Field F] [Finite F] {q m : ℕ} (hq : Nat.card F = q ^ 2)
    (r : ℤ) (s t : Fin m → ℕ) (A : F[X]) :
    Set.BijOn
      (LaurentPolynomial.T r *
        (A * ∏ i : Fin m, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i)).toLaurent ^
          (q - 1)).smeval
      (rootsOfUnity (q + 1) F : Set Fˣ)
      (Units.val '' (rootsOfUnity (q + 1) F : Set Fˣ)) ↔
      Set.BijOn
        (LaurentPolynomial.T (r - ((∑ i : Fin m, s i * t i : ℕ) : ℤ)) *
          A.toLaurent ^ (q - 1)).smeval
        (rootsOfUnity (q + 1) F : Set Fˣ)
        (Units.val '' (rootsOfUnity (q + 1) F : Set Fˣ)) ∧
        ∀ i : Fin m, (s i + 1).Coprime q ∧ ((q + 1) / (t i).gcd (q + 1)).Coprime (s i + 1) := by
  rw [bijOn_smeval_T_mul_toLaurent_pow_iff, bijOn_smeval_T_mul_toLaurent_pow_iff]
  exact bijOn_zpow_mul_prod_geomSum_pow_iff hq r s t A

/-- Concrete specialization of
`Papers.arxiv_2208_01601.bijOn_zpow_mul_prod_geomSum_pow_iff` to `GaloisField p (2 * k)`
($|F| = p^{2 k} = q^2$ with $q = p^k$, $k > 0$). -/
theorem bijOn_zpow_mul_prod_geomSum_pow_iff_galoisField
    {p k m : ℕ} [Fact p.Prime] (hk : 0 < k)
    (r : ℤ) (s t : Fin m → ℕ) (A : (GaloisField p (2 * k))[X]) :
    Set.BijOn
      (fun u : GaloisField p (2 * k) ↦
        u ^ r *
          ((A * ∏ i : Fin m, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i)).eval u) ^
            (p ^ k - 1))
      {u : GaloisField p (2 * k) | u ^ (p ^ k + 1) = 1}
      {u : GaloisField p (2 * k) | u ^ (p ^ k + 1) = 1} ↔
      Set.BijOn
        (fun u : GaloisField p (2 * k) ↦
          u ^ (r - ↑(∑ i : Fin m, s i * t i)) * (A.eval u) ^ (p ^ k - 1))
        {u : GaloisField p (2 * k) | u ^ (p ^ k + 1) = 1}
        {u : GaloisField p (2 * k) | u ^ (p ^ k + 1) = 1} ∧
        ∀ i : Fin m,
          (s i + 1).Coprime (p ^ k) ∧
            ((p ^ k + 1) / (t i).gcd (p ^ k + 1)).Coprime (s i + 1) := by
  have hcard : Nat.card (GaloisField p (2 * k)) = (p ^ k) ^ 2 := by
    rw [GaloisField.card p (2 * k) (by omega), mul_comm, pow_mul]
  exact bijOn_zpow_mul_prod_geomSum_pow_iff hcard r s t A

private lemma bijOn_zpow_one_eval_one {F : Type*} [Field F] (n e : ℕ) :
    Set.BijOn
      (fun u : F ↦ u ^ (1 : ℤ) * ((1 : F[X]).eval u) ^ e)
      {u : F | u ^ n = 1} {u : F | u ^ n = 1} := by
  refine (Set.bijOn_id {u : F | u ^ n = 1}).congr fun u _ ↦ ?_
  simp

/-- Concrete positive witness on `GaloisField 2 (2 * 2)` ($\mathbb{F}_{16}$, $q = 4$, $q + 1 = 5$):
with $m = 1$, $s_0 = 2$, $t_0 = 1$, $r = 3$, and $A = 1$, both coprimality conditions
($\gcd(3, 4) = 1$ and $\gcd(5, 3) = 1$) hold and $u \mapsto u^3 (1 + u + u^2)^3$ permutes the
$5$-th roots of unity in $\mathbb{F}_{16}$. -/
theorem bijOn_cube_mul_geomSum_two_pow_three_four :
    let s : Fin 1 → ℕ := fun _ ↦ 2
    let t : Fin 1 → ℕ := fun _ ↦ 1
    Set.BijOn
      (fun u : GaloisField 2 (2 * 2) ↦
        u ^ (3 : ℤ) *
          (((1 : (GaloisField 2 (2 * 2))[X]) *
              ∏ i : Fin 1, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i)).eval u) ^
            (2 ^ 2 - 1))
      {u : GaloisField 2 (2 * 2) | u ^ (2 ^ 2 + 1) = 1}
      {u : GaloisField 2 (2 * 2) | u ^ (2 ^ 2 + 1) = 1} := by
  intro s t
  rw [bijOn_zpow_mul_prod_geomSum_pow_iff_galoisField (Nat.succ_pos 1) 3 s t 1]
  refine ⟨?_, by decide⟩
  simpa [s, t] using bijOn_zpow_one_eval_one (F := GaloisField 2 (2 * 2)) 5 3

/-- Sharpness of the condition $\gcd(s_i + 1, q) = 1$: on `GaloisField 2 2` ($\mathbb{F}_4$,
$q = 2$, $q + 1 = 3$), taking $m = 1$, $s_0 = 1$, $t_0 = 1$, $r = 2$, and $A = 1$ satisfies both
the reduced permutation condition ($u \mapsto u^{2 - 1} \cdot 1 = u$ permutes $\mu_3$) and the
second coprimality condition ($\gcd(3 / \gcd(1, 3), 2) = \gcd(3, 2) = 1$), yet
$\gcd(s_0 + 1, q) = \gcd(2, 2) \neq 1$ and $u \mapsto u^2 (1 + u)$ fails to permute $\mu_3$
(since $1 + 1 = 0$ at $u = 1$). -/
theorem not_bijOn_zpow_mul_geomSum_pow_of_not_coprime_base :
    let s : Fin 1 → ℕ := fun _ ↦ 1
    let t : Fin 1 → ℕ := fun _ ↦ 1
    Set.BijOn
      (fun u : GaloisField 2 2 ↦
        u ^ ((2 : ℤ) - ↑(∑ i : Fin 1, s i * t i)) *
          ((1 : (GaloisField 2 2)[X]).eval u) ^ (2 - 1))
      {u : GaloisField 2 2 | u ^ (2 + 1) = 1}
      {u : GaloisField 2 2 | u ^ (2 + 1) = 1} ∧
      (∀ i : Fin 1, ((2 + 1) / (t i).gcd (2 + 1)).Coprime (s i + 1)) ∧
      ¬ Set.BijOn
        (fun u : GaloisField 2 2 ↦
          u ^ (2 : ℤ) *
            (((1 : (GaloisField 2 2)[X]) *
                ∏ i : Fin 1, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i)).eval u) ^ (2 - 1))
        {u : GaloisField 2 2 | u ^ (2 + 1) = 1}
        {u : GaloisField 2 2 | u ^ (2 + 1) = 1} := by
  intro s t
  refine ⟨?_, by decide, fun hbij ↦ ?_⟩
  · simpa [s, t] using bijOn_zpow_one_eval_one (F := GaloisField 2 2) 3 1
  · have hcard : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 two_ne_zero
    have hcop := ((bijOn_zpow_mul_prod_geomSum_pow_iff hcard 2 s t 1).mp hbij).2 0
    exact absurd hcop.1 (by decide)

/-- Sharpness of the condition $\gcd((q + 1) / \gcd(t_i, q + 1), s_i + 1) = 1$: on
`GaloisField 2 2` ($\mathbb{F}_4$, $q = 2$, $q + 1 = 3$), taking $m = 1$, $s_0 = 2$, $t_0 = 1$,
$r = 3$, and $A = 1$ satisfies both the reduced permutation condition
($u \mapsto u^{3 - 2} \cdot 1 = u$ permutes $\mu_3$) and the first coprimality condition
($\gcd(s_0 + 1, q) = \gcd(3, 2) = 1$), yet
$\gcd((q + 1) / \gcd(t_0, q + 1), s_0 + 1) = \gcd(3, 3) \neq 1$ and
$u \mapsto u^3 (1 + u + u^2)$ fails to permute $\mu_3$ (vanishing on $\mu_3 \setminus \{1\}$). -/
theorem not_bijOn_zpow_mul_geomSum_pow_of_not_coprime_div_gcd :
    let s : Fin 1 → ℕ := fun _ ↦ 2
    let t : Fin 1 → ℕ := fun _ ↦ 1
    Set.BijOn
      (fun u : GaloisField 2 2 ↦
        u ^ ((3 : ℤ) - ↑(∑ i : Fin 1, s i * t i)) *
          ((1 : (GaloisField 2 2)[X]).eval u) ^ (2 - 1))
      {u : GaloisField 2 2 | u ^ (2 + 1) = 1}
      {u : GaloisField 2 2 | u ^ (2 + 1) = 1} ∧
      (∀ i : Fin 1, (s i + 1).Coprime 2) ∧
      ¬ Set.BijOn
        (fun u : GaloisField 2 2 ↦
          u ^ (3 : ℤ) *
            (((1 : (GaloisField 2 2)[X]) *
                ∏ i : Fin 1, ∑ j ∈ Finset.range (s i + 1), X ^ (j * t i)).eval u) ^ (2 - 1))
        {u : GaloisField 2 2 | u ^ (2 + 1) = 1}
        {u : GaloisField 2 2 | u ^ (2 + 1) = 1} := by
  intro s t
  refine ⟨?_, by decide, fun hbij ↦ ?_⟩
  · simpa [s, t] using bijOn_zpow_one_eval_one (F := GaloisField 2 2) 3 1
  · have hcard : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 two_ne_zero
    have hcop := ((bijOn_zpow_mul_prod_geomSum_pow_iff hcard 3 s t 1).mp hbij).2 0
    exact absurd hcop.2 (by decide)

end Papers.arxiv_2208_01601
