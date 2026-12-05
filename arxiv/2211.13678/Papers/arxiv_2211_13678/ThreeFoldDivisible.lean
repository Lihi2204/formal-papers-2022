module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Peter Pal Pach, "On sumsets of
   nonbases of maximum size", arXiv:2211.13678, https://arxiv.org/abs/2211.13678, DOI:
   https://doi.org/10.1016/j.ejc.2023.103835. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2211_13678.CriticalNumbers
import Mathlib.Algebra.BigOperators.Fin

/-!
# Three-Fold Sumsets When $n$ Has a $2 \bmod 3$ Prime Divisor or $3 \mid n$

This module formalizes Theorems 4.2 and 4.3 (with Claims 1–5) from Section 4 of Béla Bajnok and
Péter Pál Pach, *On sumsets of nonbases of maximum size* (`arXiv:2211.13678`), determining the
$3$-fold sumset spectrum $S(G, 3)$ (`maxHIncompleteSumsetSizes G 3`) of a finite additive abelian
group $G$ of order $n$ when $n$ has a prime divisor $p \equiv 2 \pmod 3$ or when $3 \mid n$ and no
prime divisor of $n$ is congruent to $2 \pmod 3$.

## Main declarations

- `Papers.arxiv_2211_13678.thm_three_sumset_exists_prime_two_mod_three`: $S(G, 3) = \{n - n / p\}$
  when $p$ is the least prime divisor of $n$ with $p \equiv 2 \pmod 3$.
- `Papers.arxiv_2211_13678.claim1_three_dvd` .. `Papers.arxiv_2211_13678.claim5_three_dvd`:
  Claims 1–5 classifying $S(G, 3)$ when $3 \mid n$ and no prime $p \mid n$ has $p \equiv 2 \pmod 3$.
- `Papers.arxiv_2211_13678.thm_three_sumset_three_dvd_no_two_mod_three`: complete formula for
  $S(G, 3)$ in terms of divisors $d \mid n$ and `padicValNat 3`.

## Source correspondence

- Section 4 (`arXiv:2211.13678`, lines 422–436): Theorem 4.2.
- Section 4 (`arXiv:2211.13678`, lines 442–519): Theorem 4.3 and Claims 1–5.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2211_13678

/-! ### 1. Least Prime Divisor $p \equiv 2 \pmod 3$ -/

section ExistsPrimeTwoModThree

/-- If a finite additive abelian group `G` of order `n = Fintype.card G` has a prime divisor
congruent to `2 mod 3` and `p` is the smallest such prime divisor, then
`maxHIncompleteSumsetSizes G 3 = {n - n / p}`. -/
theorem thm_three_sumset_exists_prime_two_mod_three {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ Fintype.card G) (hp_mod : p % 3 = 2)
    (hleast : ∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q % 3 = 2 → p ≤ q) :
    maxHIncompleteSumsetSizes G 3 = {Fintype.card G - Fintype.card G / p} := by
  classical
  have hn_pos : 0 < Fintype.card G := Fintype.card_pos
  have hn_ge2 : 2 ≤ Fintype.card G := le_trans hp.two_le (Nat.le_of_dvd hn_pos hp_dvd)
  have hp1_dvd3 : 3 ∣ p + 1 := by omega
  have hcrit := hCriticalNumber_three_of_least_prime_two_mod_three hp hp_dvd hp_mod hleast
  have hsub : ∀ m ∈ maxHIncompleteSumsetSizes G 3, m = Fintype.card G - Fintype.card G / p := by
    intro m hm
    obtain ⟨A, hinc, hmax, rfl⟩ := mem_maxHIncompleteSumsetSizes_iff.mp hm
    let H := AddAction.stabilizer G (3 • A); let K := (3 • A).addStabilizer
    let d := Fintype.card (G ⧸ H)
    let k₁ := #(A.image (QuotientAddGroup.mk' H))
    let k₂ := #((3 • A).image (QuotientAddGroup.mk' H))
    have hlem : A + K = A ∧ (3 • A) + K = 3 • A ∧ #A = k₁ * #K ∧ #(3 • A) = k₂ * #K ∧
        Fintype.card G = d * #K ∧ 3 * k₁ - 3 + 1 ≤ k₂ ∧ k₂ < d :=
      lemma_k2_ge (by omega : 1 ≤ 3) hinc hmax
    rcases hlem with ⟨_, _, hcardA, hcard3A, hcardG, hk2_ge, hk2_lt⟩
    rw [hcrit, Nat.add_sub_cancel] at hmax
    have hK_pos : 0 < #K := Nat.pos_of_mul_pos_left (by omega : 0 < d * #K)
    have hd_pos : 0 < d := Fintype.card_pos
    have hrel : (p + 1) * d = 3 * p * k₁ := (Nat.eq_of_mul_eq_mul_right hK_pos <| by
      calc (3 * p * k₁) * #K = 3 * p * #A := by rw [hcardA]; ring
        _ = (p + 1) * Fintype.card G := by
            rw [hmax]; exact Nat.mul_div_cancel' (mul_dvd_mul hp1_dvd3 hp_dvd)
        _ = ((p + 1) * d) * #K := by rw [hcardG]; ring).symm
    obtain ⟨q, hd_eq⟩ :=
      (by simp : Nat.Coprime p (p + 1)).dvd_of_dvd_mul_left ⟨3 * k₁, by rw [hrel]; ring⟩
    have hq_pos : 1 ≤ q := Nat.pos_of_mul_pos_left (hd_eq ▸ hd_pos)
    have h3k1 : 3 * k₁ = d + q := by
      have hmul_p : p * (3 * k₁) = p * ((p + 1) * q) := by
        calc p * (3 * k₁) = 3 * p * k₁ := by ring
          _ = p * ((p + 1) * q) := by rw [← hrel, hd_eq]; ring
      calc 3 * k₁ = (p + 1) * q := Nat.eq_of_mul_eq_mul_left hp.pos hmul_p
        _ = d + q := by rw [hd_eq]; ring
    have hd_ge2 : 2 ≤ d :=
      hd_eq ▸ le_trans (by have := hp.two_le; omega : 2 ≤ p * 1) (Nat.mul_le_mul_left p hq_pos)
    have hq_eq1 : q = 1 := by omega
    have hd_eq_p : d = p := by rw [hd_eq, hq_eq1, mul_one]
    rw [hcard3A, show k₂ = p - 1 by omega,
      show #K = Fintype.card G / p by rw [hcardG, hd_eq_p, Nat.mul_div_cancel_left _ hp.pos],
      Nat.sub_mul, one_mul, Nat.mul_div_cancel' hp_dvd]
  obtain ⟨m₀, hm₀⟩ := maxHIncompleteSumsetSizes_nonempty hn_ge2 (by omega : 1 ≤ 3)
  have hm₀_eq := hsub m₀ hm₀
  ext m; simp only [Finset.mem_singleton]
  exact ⟨hsub m, fun hm ↦ hm ▸ hm₀_eq ▸ hm₀⟩

end ExistsPrimeTwoModThree

/-! ### 2. Divisible by $3$ with No $2 \bmod 3$ Prime Divisors (Claims 1–5 and Theorem 4.3) -/

section ThreeDvdNoTwoModThree

private lemma odd_of_no_prime_two_mod_three {n : ℕ}
    (hno2 : ∀ p : ℕ, p.Prime → p ∣ n → p % 3 ≠ 2) : Odd n := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact absurd (by decide : 2 % 3 = 2) (hno2 2 Nat.prime_two (even_iff_two_dvd.mp heven))
  · exact hodd

private lemma image_nsmul_addMonoidHom {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
    [DecidableEq G] [DecidableEq Q] (φ : G →+ Q) (h : ℕ) (A : Finset G) :
    (h • A).image φ = h • (A.image φ) := by
  induction h with
  | zero => ext x; simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, Finset.image_add, ih]

private lemma div_mul_div_three {n d : ℕ} (hd_dvd : d ∣ n) (hd3 : 3 ∣ d) (hd_pos : 0 < d) :
    (n / d) * (d / 3) = n / 3 := by
  obtain ⟨q, rfl⟩ := hd_dvd; obtain ⟨m, rfl⟩ := hd3
  rw [Nat.mul_div_cancel_left q hd_pos, Nat.mul_div_cancel_left m (by omega : 0 < 3),
    show 3 * m * q = 3 * (q * m) by ring, Nat.mul_div_cancel_left _ (by omega : 0 < 3)]

private lemma mem_three_sumset_of_surjective {G Q : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    (hno2 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p % 3 ≠ 2)
    (φ : G →+ Q) (hφ : Function.Surjective φ) {d c : ℕ} (hQ : Fintype.card Q = d)
    (hd_dvd : d ∣ Fintype.card G) (hd3 : 3 ∣ d) (hc1 : 1 ≤ c) {B : Finset Q}
    (hB : #B = d / 3) (h3B : #(3 • B) = d - c) :
    Fintype.card G - c * (Fintype.card G / d) ∈ maxHIncompleteSumsetSizes G 3 := by
  classical
  have hn_pos : 0 < Fintype.card G := Fintype.card_pos
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn_pos
  have hpre := lemma_surjective_preimage φ hφ (by omega : 1 ≤ 3) B
  let A : Finset G := Finset.univ.filter (fun g ↦ φ g ∈ B)
  have hA_card : #A = Fintype.card G / 3 := by
    rw [hpre.2.1, hQ, hB, div_mul_div_three hd_dvd hd3 hd_pos]
  have h3A_card : #(3 • A) = Fintype.card G - c * (Fintype.card G / d) := by
    rw [hpre.2.2, hQ, h3B, mul_comm, Nat.sub_mul, Nat.mul_div_cancel' hd_dvd]
  have hpos_sub : 1 ≤ c * (Fintype.card G / d) :=
    Nat.mul_pos hc1 (Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd) hd_pos)
  have hAne : A.Nonempty := Finset.card_pos.mp (by
    rw [hA_card]; have := le_trans (Nat.le_of_dvd hd_pos hd3) (Nat.le_of_dvd hn_pos hd_dvd); omega)
  have hinc : IsHIncomplete 3 A := by rw [isHIncomplete_iff_card_lt hAne, h3A_card]; omega
  exact mem_maxHIncompleteSumsetSizes_iff.mpr ⟨A, hinc, by
    rw [hCriticalNumber_three_of_no_prime_two_mod_three hno2, Nat.add_sub_cancel, hA_card],
    h3A_card⟩

private lemma three_pow_dvd_iff_le_padicValNat {k m : ℕ} (hm : m ≠ 0) :
    3 ^ k ∣ m ↔ k ≤ padicValNat 3 m := by
  rw [Nat.padicValNat_def]; exact Nat.pow_dvd_iff_le_multiplicity (by decide) hm

private lemma one_le_padicValNat_three_iff {m : ℕ} (hm : m ≠ 0) :
    1 ≤ padicValNat 3 m ↔ 3 ∣ m := by
  rw [← three_pow_dvd_iff_le_padicValNat hm, pow_one]

private lemma padicValNat_three_dvd_le {a b : ℕ} (hb : b ≠ 0) (hdvd : a ∣ b) :
    padicValNat 3 a ≤ padicValNat 3 b := by
  have ha : a ≠ 0 := fun ha0 ↦ hb (zero_dvd_iff.mp (ha0 ▸ hdvd))
  exact (three_pow_dvd_iff_le_padicValNat hb).mp
    (((three_pow_dvd_iff_le_padicValNat ha).mpr le_rfl).trans hdvd)

private lemma exists_eq_three_pow_mul_not_dvd {d : ℕ} (hd : d ≠ 0) :
    ∃ u : ℕ, d = 3 ^ padicValNat 3 d * u ∧ 0 < u ∧ ¬ 3 ∣ u := by
  let u := d.divMaxPow 3
  have hmul : 3 ^ padicValNat 3 d * u = d := by
    rw [mul_comm]; exact Nat.divMaxPow_mul_pow_padicValNat 3 d
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 ↦ hd (by rw [← hmul, hu0, mul_zero])
  refine ⟨u, hmul.symm, hu_pos, fun ⟨w, hw⟩ ↦ ?_⟩
  have hdvd_succ : 3 ^ (padicValNat 3 d + 1) ∣ d := ⟨w, by
    calc d = 3 ^ padicValNat 3 d * (3 * w) := hmul.symm.trans (by rw [hw])
      _ = 3 ^ (padicValNat 3 d + 1) * w := by rw [pow_succ, mul_assoc]⟩
  have := (three_pow_dvd_iff_le_padicValNat hd).mp hdvd_succ; omega

private lemma dvd_div_three_of_dvd_of_padicValNat_lt {k d : ℕ} (hd : d ≠ 0)
    (hk_dvd : k ∣ d) (hlt : padicValNat 3 k < padicValNat 3 d) :
    k ∣ d / 3 := by
  obtain ⟨u, hd_eq, _, _⟩ := exists_eq_three_pow_mul_not_dvd hd
  obtain ⟨s, hk_eq, _, hs_not3⟩ :=
    exists_eq_three_pow_mul_not_dvd (fun hk0 ↦ hd (zero_dvd_iff.mp (hk0 ▸ hk_dvd)))
  set v := padicValNat 3 d; set w := padicValNat 3 k
  have hd_split : d = 3 ^ w * (3 ^ (v - w) * u) := by
    rw [hd_eq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
  have hs_dvd_mul : s ∣ 3 ^ (v - w) * u :=
    Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 3 ^ w) (by rwa [← hk_eq, ← hd_split])
  have hs_dvd_u : s ∣ u :=
    (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hs_not3).symm.pow_right
      (v - w)).dvd_of_dvd_mul_left hs_dvd_mul
  have hd3 : d = 3 * (3 ^ (v - 1) * u) := by
    calc d = 3 ^ (v - 1 + 1) * u := by rw [Nat.sub_add_cancel (by omega : 1 ≤ v)]; exact hd_eq
      _ = 3 * (3 ^ (v - 1) * u) := by rw [pow_succ]; ring
  rw [hd3, Nat.mul_div_cancel_left _ (by omega : 0 < 3), hk_eq]
  exact mul_dvd_mul (Nat.pow_dvd_pow 3 (by omega : w ≤ v - 1)) hs_dvd_u

private lemma exists_fin_prod_dvd_factorization {s : ℕ} {m : Fin s → ℕ} (hm : ∀ k, 0 < m k)
    {u : ℕ} (hu_pos : 0 < u) (hu_dvd : u ∣ ∏ k : Fin s, m k) :
    ∃ f : Fin s → ℕ, (∀ k, 0 < f k) ∧ (∀ k, f k ∣ m k) ∧ ∏ k, f k = u := by
  induction s generalizing u with
  | zero =>
    rw [Fin.prod_univ_zero] at hu_dvd
    exact ⟨Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, by simp [Nat.eq_one_of_dvd_one hu_dvd]⟩
  | succ s ih =>
    rw [Fin.prod_univ_succ] at hu_dvd
    let g := Nat.gcd u (m 0)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (m 0) hu_pos
    have hu_eq : u = g * (u / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u (m 0))).symm
    have hm0_eq : m 0 = g * (m 0 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u (m 0))).symm
    have hu'_pos : 0 < u / g := Nat.pos_of_mul_pos_left (hu_eq ▸ hu_pos)
    have hcop : Nat.Coprime (u / g) (m 0 / g) := by
      rw [Nat.Coprime]; refine Nat.eq_of_mul_eq_mul_right hg_pos ?_
      calc Nat.gcd (u / g) (m 0 / g) * g
          = Nat.gcd (g * (u / g)) (g * (m 0 / g)) := by
              rw [mul_comm g (u / g), mul_comm g (m 0 / g), Nat.gcd_mul_right]
        _ = 1 * g := by rw [← hu_eq, ← hm0_eq, one_mul]
    have hu'_dvd : u / g ∣ ∏ i : Fin s, m i.succ :=
      hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg_pos
        (by rw [← hu_eq, ← mul_assoc, ← hm0_eq]; exact hu_dvd))
    obtain ⟨ft, hft_pos, hft_dvd, hft_prod⟩ := ih (fun i ↦ hm i.succ) hu'_pos hu'_dvd
    refine ⟨Fin.cons g ft, Fin.cases hg_pos hft_pos,
      Fin.cases (Nat.gcd_dvd_right u (m 0)) hft_dvd, ?_⟩
    rw [Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, hft_prod, ← hu_eq]

private lemma stabilizer_quotient_of_three_dvd {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (h3 : 3 ∣ Fintype.card G)
    (hno2 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p % 3 ≠ 2)
    {A : Finset G} (hinc : IsHIncomplete 3 A) (hmax : #A = hCriticalNumber G 3 - 1)
    [DecidableEq (G ⧸ AddAction.stabilizer G (3 • A))] :
    let H := AddAction.stabilizer G (3 • A); let K := (3 • A).addStabilizer
    let δ := Fintype.card (G ⧸ H); let k₁ := #(A.image (QuotientAddGroup.mk' H))
    let k₂ := #((3 • A).image (QuotientAddGroup.mk' H))
    0 < #K ∧ #A = Fintype.card G / 3 ∧ Fintype.card G = δ * #K ∧ #K = Fintype.card G / δ ∧
      #(3 • A) = k₂ * #K ∧ δ = 3 * k₁ ∧ δ - 2 ≤ k₂ ∧ k₂ < δ := by
  intro H K δ k₁ k₂
  have hA_card : #A = Fintype.card G / 3 := by
    rw [hmax, hCriticalNumber_three_of_no_prime_two_mod_three hno2, Nat.add_sub_cancel]
  have hlem : A + K = A ∧ (3 • A) + K = 3 • A ∧ #A = k₁ * #K ∧ #(3 • A) = k₂ * #K ∧
      Fintype.card G = δ * #K ∧ 3 * k₁ - 3 + 1 ≤ k₂ ∧ k₂ < δ :=
    lemma_k2_ge (by omega : 1 ≤ 3) hinc hmax
  rcases hlem with ⟨_, _, hcardA, hcard3A, hcardG, hk2_ge, hk2_lt⟩
  have hn_pos : 0 < Fintype.card G := Fintype.card_pos
  have hK_pos : 0 < #K := Nat.pos_of_mul_pos_left (by omega : 0 < δ * #K)
  have hK_eq : #K = Fintype.card G / δ := by
    rw [hcardG, Nat.mul_div_cancel_left _ Fintype.card_pos]
  have hδ_eq : δ = 3 * k₁ := Nat.eq_of_mul_eq_mul_right hK_pos <| by
    calc δ * #K = 3 * (Fintype.card G / 3) := hcardG.symm.trans (Nat.mul_div_cancel' h3).symm
      _ = (3 * k₁) * #K := by rw [← hA_card, hcardA]; ring
  exact ⟨hK_pos, hA_card, hcardG, hK_eq, hcard3A, hδ_eq, by omega, hk2_lt⟩

/-- If `3 ∣ Fintype.card G` and `Fintype.card G` has no prime divisors congruent to `2 mod 3`,
then every `m ∈ maxHIncompleteSumsetSizes G 3` equals `n - n / d` or `n - 2 * (n / d)` for some
divisor `d ∣ n` with `3 ∣ d` (`n = Fintype.card G`). -/
theorem claim1_three_dvd {G : Type*} [AddCommGroup G] [Fintype G]
    (h3 : 3 ∣ Fintype.card G)
    (hno2 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p % 3 ≠ 2)
    {m : ℕ} (hm : m ∈ maxHIncompleteSumsetSizes G 3) :
    ∃ d : ℕ, d ∣ Fintype.card G ∧ 3 ∣ d ∧
      (m = Fintype.card G - Fintype.card G / d ∨
        m = Fintype.card G - 2 * (Fintype.card G / d)) := by
  classical
  obtain ⟨A, hinc, hmax, rfl⟩ := mem_maxHIncompleteSumsetSizes_iff.mp hm
  rcases stabilizer_quotient_of_three_dvd h3 hno2 hinc hmax with
    ⟨_, _, hcardG, hK_eq, hcard3A, hd_eq, hk2_ge, hk2_lt⟩
  set d := Fintype.card (G ⧸ AddAction.stabilizer G (3 • A))
  set k₂ := #((3 • A).image (QuotientAddGroup.mk' (AddAction.stabilizer G (3 • A))))
  refine ⟨d, ⟨_, hcardG⟩, ⟨_, hd_eq⟩, ?_⟩
  rcases (show k₂ = d - 1 ∨ k₂ = d - 2 by omega) with hk2_1 | hk2_2
  · exact Or.inl (by rw [hcard3A, hk2_1, Nat.sub_mul, one_mul, ← hcardG, hK_eq])
  · exact Or.inr (by rw [hcard3A, hk2_2, Nat.sub_mul, ← hcardG, hK_eq])

private lemma exists_subset_card_div_three_nsmul_pred {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] {d : ℕ} (hK_card : Fintype.card K = d) (hd3 : 3 ∣ d) (hd9 : 9 ≤ d) :
    ∃ B : Finset K, #B = d / 3 ∧ #(3 • B) = d - 1 := by
  classical
  obtain ⟨H, hKH_idx, hH_nat⟩ := exists_addSubgroup_index_eq_of_dvd (G := K) (hK_card ▸ hd3)
  have hKH_card : Fintype.card (K ⧸ H) = 3 := by rwa [← Nat.card_eq_fintype_card]
  have hH_card : Fintype.card H = d / 3 := by rw [← Nat.card_eq_fintype_card, hH_nat, hK_card]
  let π := QuotientAddGroup.mk' H
  let Hset : Finset K := (Finset.univ : Finset H).image H.subtype
  have hHset_mem : ∀ x : K, x ∈ Hset ↔ x ∈ H := fun x ↦ by
    simp only [Hset, Finset.mem_image, Finset.mem_univ, true_and, AddSubgroup.coe_subtype,
      Subtype.exists, exists_prop, exists_eq_right]
  have hHset_card : #Hset = d / 3 := by
    rw [Finset.card_image_of_injective _ (AddSubgroup.subtype_injective H), Finset.card_univ,
      hH_card]
  let S₀ : Finset H := Finset.univ.erase 0; let S : Finset K := S₀.image H.subtype
  have hS₀_card : #S₀ = d / 3 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hH_card]
  have hS_card : #S = d / 3 - 1 :=
    (Finset.card_image_of_injective _ (AddSubgroup.subtype_injective H)).trans hS₀_card
  have hS_mem : ∀ x : K, x ∈ S ↔ x ≠ 0 ∧ x ∈ H := fun x ↦
    ⟨fun hx ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨fun h0 ↦ (Finset.mem_erase.mp ha).1 (Subtype.ext h0), a.2⟩,
     fun ⟨hne, hx⟩ ↦ Finset.mem_image.mpr ⟨⟨x, hx⟩,
      Finset.mem_erase.mpr ⟨fun h0 ↦ hne (congrArg Subtype.val h0), Finset.mem_univ _⟩, rfl⟩⟩
  have hSS : S + S = Hset := by
    rw [← Finset.image_add, add_eq_univ_of_card_add_card_gt (by rw [hH_card, hS₀_card]; omega)]
  have hHS : Hset + S = Hset := by
    rw [← Finset.image_add,
      add_eq_univ_of_card_add_card_gt (by rw [Finset.card_univ, hH_card, hS₀_card]; omega)]
  obtain ⟨g₀, hg₀_not_Hset⟩ : ∃ g₀ : K, g₀ ∉ Hset := by
    by_contra hall; push Not at hall
    have := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
    rw [hHset_card, Finset.card_univ, hK_card] at this; omega
  let q : K ⧸ H := π g₀
  have hq_ne0 : q ≠ 0 := fun hq0 ↦
    hg₀_not_Hset ((hHset_mem g₀).mpr ((QuotientAddGroup.eq_zero_iff g₀).mp hq0))
  have h3q : 3 • q = 0 := by rw [← hKH_card]; exact card_nsmul_eq_zero
  have h2q_ne0 : 2 • q ≠ 0 := fun h2q ↦ hq_ne0 <| by
    rw [show q = 3 • q - 2 • q by rw [succ_nsmul, two_nsmul]; abel, h3q, h2q, sub_zero]
  have hq_ne_2q : q ≠ 2 • q := fun hq2 ↦ hq_ne0 <| by
    rw [show q = 2 • q - q by rw [two_nsmul]; abel, ← hq2, sub_self]
  have hcosets_univ : ({0, q, 2 • q} : Finset (K ⧸ H)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have h0_not : (0 : K ⧸ H) ∉ ({q, 2 • q} : Finset (K ⧸ H)) := by
      simp [hq_ne0.symm, h2q_ne0.symm]
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_pair hq_ne_2q, hKH_card]
  let B : Finset K := S ∪ {g₀}
  have hg₀_not_S : g₀ ∉ S := fun hgS ↦ hg₀_not_Hset ((hHset_mem g₀).mpr ((hS_mem g₀).mp hgS).2)
  have hB_card : #B = d / 3 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hg₀_not_S),
      Finset.card_singleton, hS_card]; omega
  have h3g₀_Hset : 3 • g₀ ∈ Hset :=
    (hHset_mem _).mpr ((QuotientAddGroup.eq_zero_iff _).mp (by change π _ = 0; rw [map_nsmul, h3q]))
  have h3B_decomp : 3 • B = Hset ∪ (Hset + {g₀}) ∪ (S + {2 • g₀}) := by
    have h2B : 2 • B = Hset ∪ (S + {g₀}) ∪ {2 • g₀} := by
      rw [two_nsmul, Finset.union_add, Finset.add_union, Finset.add_union, hSS,
        add_comm ({g₀} : Finset K) S, Finset.singleton_add_singleton, ← two_nsmul]; ext x; simp
    rw [succ_nsmul, h2B, Finset.union_add, Finset.union_add, Finset.add_union, Finset.add_union,
      Finset.add_union, hHS, add_right_comm S {g₀} S, hSS, add_comm ({2 • g₀} : Finset K) S,
      add_assoc S {g₀} {g₀}, Finset.singleton_add_singleton, ← two_nsmul,
      Finset.singleton_add_singleton, ← succ_nsmul]
    ext x; simp only [Finset.mem_union, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with (((hx | hx) | (hx | hx)) | (hx | rfl))
      exacts [Or.inl (Or.inl hx), Or.inl (Or.inr hx), Or.inl (Or.inr hx), Or.inr hx, Or.inr hx,
        Or.inl (Or.inl h3g₀_Hset)]
    · rcases h with ((hx | hx) | hx)
      exacts [Or.inl (Or.inl (Or.inl hx)), Or.inl (Or.inl (Or.inr hx)),
        Or.inl (Or.inr (Or.inr hx))]
  have h3B_eq : 3 • B = Finset.univ.erase (2 • g₀) := by
    rw [h3B_decomp]; ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ((hx | hx) | hx) rfl
      · have h0 : π (2 • g₀) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ((hHset_mem _).mp hx)
        rw [map_nsmul] at h0; exact h2q_ne0 h0
      · obtain ⟨h, hh, g, hg, heq⟩ := Finset.mem_add.mp hx
        rw [Finset.mem_singleton.mp hg] at heq
        have hπh : π h = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ((hHset_mem _).mp hh)
        have hπeq := congrArg π heq
        rw [map_add, hπh, zero_add, map_nsmul] at hπeq; exact hq_ne_2q hπeq
      · obtain ⟨s, hs, g, hg, heq⟩ := Finset.mem_add.mp hx
        rw [Finset.mem_singleton.mp hg] at heq
        exact ((hS_mem s).mp hs).1 (by rw [← add_sub_cancel_right s (2 • g₀), heq, sub_self])
    · intro hx_ne
      have hπx : π x ∈ ({0, q, 2 • q} : Finset (K ⧸ H)) := hcosets_univ.symm ▸ Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hπx
      rcases hπx with h0 | h1 | h2
      · exact Or.inl (Or.inl ((hHset_mem x).mpr ((QuotientAddGroup.eq_zero_iff x).mp h0)))
      · exact Or.inl (Or.inr (Finset.mem_add.mpr ⟨x - g₀, (hHset_mem _).mpr
          ((QuotientAddGroup.eq_zero_iff _).mp (by change π _ = 0; rw [map_sub, h1, sub_self])),
          g₀, Finset.mem_singleton_self g₀, sub_add_cancel x g₀⟩))
      · exact Or.inr (Finset.mem_add.mpr ⟨x - 2 • g₀, (hS_mem _).mpr ⟨sub_ne_zero.mpr hx_ne,
          (QuotientAddGroup.eq_zero_iff _).mp
            (by change π _ = 0; rw [map_sub, map_nsmul, h2, sub_self])⟩,
          2 • g₀, Finset.mem_singleton_self _, sub_add_cancel x (2 • g₀)⟩)
  exact ⟨B, hB_card, by
    rw [h3B_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hK_card]⟩

/-- If `Fintype.card G` has no prime divisors congruent to `2 mod 3` and `d` is a divisor of
`Fintype.card G` satisfying `3 ∣ d` and `d ≠ 3`, then
`Fintype.card G - Fintype.card G / d ∈ maxHIncompleteSumsetSizes G 3`. -/
theorem claim2_three_dvd {G : Type*} [AddCommGroup G] [Fintype G]
    (hno2 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p % 3 ≠ 2)
    {d : ℕ} (hd_dvd : d ∣ Fintype.card G) (hd3 : 3 ∣ d) (hd_ne3 : d ≠ 3) :
    Fintype.card G - Fintype.card G / d ∈ maxHIncompleteSumsetSizes G 3 := by
  classical
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd Fintype.card_pos
  have hodd_d : Odd d := (odd_of_no_prime_two_mod_three hno2).of_dvd_nat hd_dvd
  have hd9 : 9 ≤ d := by obtain ⟨m, rfl⟩ := hd3; obtain ⟨t, ht⟩ := hodd_d; omega
  obtain ⟨N, hN_idx, _⟩ := exists_addSubgroup_index_eq_of_dvd hd_dvd
  have hQN_card : Fintype.card (G ⧸ N) = d := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨B, hB_card, h3B_card⟩ := exists_subset_card_div_three_nsmul_pred hQN_card hd3 hd9
  simpa only [one_mul] using mem_three_sumset_of_surjective hno2 (QuotientAddGroup.mk' N)
    (QuotientAddGroup.mk'_surjective N) hQN_card hd_dvd hd3 (le_refl 1) hB_card h3B_card

/-- If `3 ∣ Fintype.card G` and `Fintype.card G` has no prime divisors congruent to `2 mod 3`,
then `2 * (Fintype.card G / 3) ∉ maxHIncompleteSumsetSizes G 3`. -/
theorem claim3_three_dvd {G : Type*} [AddCommGroup G] [Fintype G]
    (h3 : 3 ∣ Fintype.card G)
    (hno2 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p % 3 ≠ 2) :
    2 * (Fintype.card G / 3) ∉ maxHIncompleteSumsetSizes G 3 := by
  classical
  intro hm
  obtain ⟨A, hinc, hmax, h3A_eq⟩ := mem_maxHIncompleteSumsetSizes_iff.mp hm
  rcases stabilizer_quotient_of_three_dvd h3 hno2 hinc hmax with
    ⟨hK_pos, _, hcardG, _, hcard3A, hd_eq, hk2_ge, _⟩
  let H := AddAction.stabilizer G (3 • A); set d := Fintype.card (G ⧸ H)
  set k₁ := #(A.image (QuotientAddGroup.mk' H))
  set k₂ := #((3 • A).image (QuotientAddGroup.mk' H))
  have h3k2_eq : 3 * k₂ = 2 * d := Nat.eq_of_mul_eq_mul_right hK_pos <| by
    calc (3 * k₂) * #(3 • A).addStabilizer = 2 * (3 * (Fintype.card G / 3)) := by
          rw [mul_assoc, ← hcard3A, h3A_eq]; ring
      _ = (2 * d) * #(3 • A).addStabilizer := by rw [Nat.mul_div_cancel' h3, hcardG]; ring
  have hd_odd : Odd d := (odd_of_no_prime_two_mod_three hno2).of_dvd_nat ⟨_, hcardG⟩
  have hd_pos : 0 < d := Fintype.card_pos
  have hd_eq3 : d = 3 := by obtain ⟨t, ht⟩ := hd_odd; omega
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (by omega : k₁ = 1)
  have hk2_eq1 : k₂ = 1 := by
    change #((3 • A).image (QuotientAddGroup.mk' H)) = 1
    rw [image_nsmul_addMonoidHom (QuotientAddGroup.mk' H) 3 A, hq, succ_nsmul, two_nsmul]; simp
  omega

private lemma vadd_eq_self_of_addOrderOf_dvd_card_of_sdiff_le_one {G' : Type*} [AddCommGroup G']
    [Finite G'] [DecidableEq G'] {ℓ : G'} {S : Finset G'}
    (hk_pos : 0 < addOrderOf ℓ) (hk_dvd : addOrderOf ℓ ∣ #S)
    (hsdiff : #(S \ (ℓ +ᵥ S)) ≤ 1) : ℓ +ᵥ S = S := by
  classical
  let _ : Fintype G' := Fintype.ofFinite G'
  by_contra hne
  have hsdiff_ne : (S \ (ℓ +ᵥ S)).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
    hne (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      (by rw [Finset.card_vadd_finset])).symm
  obtain ⟨a₀, ha₀_eq⟩ :=
    Finset.card_eq_one.mp (le_antisymm hsdiff (Finset.card_pos.mpr hsdiff_ne))
  have ha₀_mem : a₀ ∈ S \ (ℓ +ᵥ S) := ha₀_eq ▸ Finset.mem_singleton_self a₀
  have hmem_vadd_iff : ∀ z : G', z ∈ ℓ +ᵥ S ↔ z - ℓ ∈ S := fun z ↦ by
    rw [Finset.mem_vadd_finset]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ by simpa [add_sub_cancel_left] using hw,
      fun hz ↦ ⟨z - ℓ, hz, add_sub_cancel ℓ z⟩⟩
  have ha₀_sub_not : a₀ - ℓ ∉ S :=
    fun h ↦ (Finset.mem_sdiff.mp ha₀_mem).2 ((hmem_vadd_iff a₀).mpr h)
  have hstep : ∀ z ∈ S, z ≠ a₀ → z - ℓ ∈ S := fun z hz hzne ↦ by
    by_contra hnot
    exact hzne (Finset.mem_singleton.mp
      (ha₀_eq ▸ Finset.mem_sdiff.mpr ⟨hz, fun hv ↦ hnot ((hmem_vadd_iff z).mp hv)⟩))
  set k := addOrderOf ℓ; let L : AddSubgroup G' := AddSubgroup.zmultiples ℓ
  let πL := QuotientAddGroup.mk' L
  have hπL_ℓ : πL ℓ = 0 := (QuotientAddGroup.eq_zero_iff ℓ).mpr (AddSubgroup.mem_zmultiples ℓ)
  have hcoset_card : ∀ q : G' ⧸ L, #(Finset.univ.filter (fun z : G' ↦ πL z = q)) = k := fun q ↦ by
    have hphi := (lemma_phi_inverse L (by omega : 1 ≤ 1) ({q} : Finset (G' ⧸ L))).1
    simp only [Finset.mem_singleton, Finset.card_singleton, mul_one] at hphi
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L
    rw [Nat.card_eq_fintype_card, Nat.card_zmultiples ℓ] at hlag
    rw [hphi, hlag,
      Nat.mul_div_cancel_left _ (Nat.pos_of_mul_pos_right (hlag ▸ Fintype.card_pos))]
  let fiber : G' ⧸ L → Finset G' := fun q ↦ S.filter (fun z ↦ πL z = q)
  have hfiber_dvd : ∀ q : G' ⧸ L, q ≠ πL a₀ → k ∣ #(fiber q) := fun q hq_ne ↦ by
    by_cases hne_q : (fiber q).Nonempty
    · obtain ⟨z₀, hz₀⟩ := hne_q
      have hz₀_π : πL z₀ = q := (Finset.mem_filter.mp hz₀).2
      have hiter : ∀ t : ℕ, z₀ - t • ℓ ∈ fiber q := fun t ↦ by
        induction t with
        | zero => simpa using hz₀
        | succ t iht =>
          refine Finset.mem_filter.mpr ⟨?_, by
            rw [map_sub, map_nsmul, hπL_ℓ, nsmul_zero, sub_zero, hz₀_π]⟩
          rw [show z₀ - (t + 1) • ℓ = (z₀ - t • ℓ) - ℓ by rw [succ_nsmul]; abel]
          exact hstep _ (Finset.mem_filter.mp iht).1
            fun heq ↦ hq_ne ((Finset.mem_filter.mp iht).2.symm.trans (congrArg πL heq))
      have hfull : fiber q = Finset.univ.filter (fun z : G' ↦ πL z = q) := by
        refine Finset.Subset.antisymm (fun z hz ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩) fun z hz ↦ ?_
        have hmem_L : z₀ - z ∈ L := by
          rw [← QuotientAddGroup.eq_zero_iff]
          change πL (z₀ - z) = 0; rw [map_sub, hz₀_π, (Finset.mem_filter.mp hz).2, sub_self]
        obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem_L
        have hk_pos_z : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk_pos
        let r : ℕ := (m % (k : ℤ)).toNat
        have hr_cast : (r : ℤ) = m % (k : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg m hk_pos_z.ne')
        have hk_zsmul : (k : ℤ) • ℓ = 0 :=
          (natCast_zsmul ℓ k).trans (addOrderOf_nsmul_eq_zero (x := ℓ))
        have hm_zsmul : m • ℓ = r • ℓ := by
          conv_lhs => rw [← Int.emod_add_mul_ediv m k]
          rw [← hr_cast, add_zsmul, mul_comm, mul_zsmul, hk_zsmul, zsmul_zero, add_zero,
            natCast_zsmul]
        rw [show z = z₀ - r • ℓ by rw [← hm_zsmul, hm, sub_sub_cancel]]; exact hiter r
      rw [hfull, hcoset_card q]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne_q, Finset.card_empty]; exact dvd_zero k
  let q₀ := πL a₀
  have hfq₀_pos : 0 < #(fiber q₀) :=
    Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha₀_mem).1, rfl⟩⟩
  have hfq₀_lt : #(fiber q₀) < k := by
    rw [← hcoset_card q₀]
    refine Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩, fun heq ↦ ha₀_sub_not ?_⟩)
    have hmem : a₀ - ℓ ∈ Finset.univ.filter (fun z : G' ↦ πL z = q₀) := by
      simp [q₀, map_sub, hπL_ℓ]
    exact (Finset.mem_filter.mp (heq ▸ hmem)).1
  have hS_sum : #S = ∑ q : G' ⧸ L, #(fiber q) := by
    have hS_part : S = (Finset.univ : Finset (G' ⧸ L)).biUnion fiber := by ext z; simp [fiber]
    conv_lhs => rw [hS_part]
    exact Finset.card_biUnion fun q₁ _ q₂ _ hne_q ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
      hne_q ((Finset.mem_filter.mp hz₁).2.symm.trans (Finset.mem_filter.mp hz₂).2)
  have hsum_erase :
      #(fiber q₀) + ∑ q ∈ (Finset.univ : Finset (G' ⧸ L)).erase q₀, #(fiber q) = #S :=
    hS_sum ▸ Finset.add_sum_erase Finset.univ (fun q ↦ #(fiber q)) (Finset.mem_univ q₀)
  have hdvd_rest : k ∣ ∑ q ∈ (Finset.univ : Finset (G' ⧸ L)).erase q₀, #(fiber q) :=
    Finset.dvd_sum fun q hq ↦ hfiber_dvd q (Finset.mem_erase.mp hq).1
  rw [← hsum_erase] at hk_dvd
  exact absurd (Nat.le_of_dvd hfq₀_pos ((Nat.dvd_add_left hdvd_rest).mp hk_dvd))
    (not_le_of_gt hfq₀_lt)

/-- If `Fintype.card G` has no prime divisors congruent to `2 mod 3` and `d` is a divisor of
`Fintype.card G` with `padicValNat 3 (AddMonoid.exponent G) < padicValNat 3 d`, then
`Fintype.card G - 2 * (Fintype.card G / d) ∉ maxHIncompleteSumsetSizes G 3`. -/
theorem claim4_three_dvd {G : Type*} [AddCommGroup G] [Fintype G]
    (hno2 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p % 3 ≠ 2)
    {d : ℕ} (hd_dvd : d ∣ Fintype.card G)
    (hval : padicValNat 3 (AddMonoid.exponent G) < padicValNat 3 d) :
    Fintype.card G - 2 * (Fintype.card G / d) ∉ maxHIncompleteSumsetSizes G 3 := by
  classical
  intro hm
  have hn_pos : 0 < Fintype.card G := Fintype.card_pos
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn_pos
  have hd3 : 3 ∣ d := (one_le_padicValNat_three_iff hd_pos.ne').mp (by omega)
  have hd_ge3 : 3 ≤ d := Nat.le_of_dvd hd_pos hd3
  obtain ⟨A, hinc, hmax, h3A_eq⟩ := mem_maxHIncompleteSumsetSizes_iff.mp hm
  have hAne : A.Nonempty := (isHIncomplete_iff.mp hinc).1
  rcases stabilizer_quotient_of_three_dvd (hd3.trans hd_dvd) hno2 hinc hmax with
    ⟨hK_pos, _, hcardG, _, hcard3A, hδ_eq, hk2_ge, hk2_lt⟩
  let H := AddAction.stabilizer G (3 • A); set K := (3 • A).addStabilizer
  set δ := Fintype.card (G ⧸ H); set k₁ := #(A.image (QuotientAddGroup.mk' H))
  set k₂ := #((3 • A).image (QuotientAddGroup.mk' H))
  have h2nd_le_n : 2 * (Fintype.card G / d) ≤ Fintype.card G :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ d)).trans_eq (Nat.mul_div_cancel' hd_dvd)
  have hdiff_mul_K : (δ - k₂) * #K = 2 * (Fintype.card G / d) := by
    have := Nat.sub_add_cancel h2nd_le_n; rw [← h3A_eq, hcard3A, hcardG] at this
    rw [Nat.sub_mul]; omega
  have hdiff_mul_d : (δ - k₂) * d = 2 * δ := Nat.eq_of_mul_eq_mul_right hK_pos <| by
    calc ((δ - k₂) * d) * #K = 2 * (d * (Fintype.card G / d)) := by
          rw [mul_right_comm, hdiff_mul_K]; ring
      _ = (2 * δ) * #K := by rw [Nat.mul_div_cancel' hd_dvd, hcardG]; ring
  have hd_odd : Odd d := (odd_of_no_prime_two_mod_three hno2).of_dvd_nat hd_dvd
  have hδ_eq_d : δ = d := by
    obtain ⟨t, ht⟩ := hd_odd
    rcases (show δ - k₂ = 1 ∨ δ - k₂ = 2 by omega) with h1 | h2
    · rw [h1, one_mul] at hdiff_mul_d; omega
    · rw [h2] at hdiff_mul_d; omega
  have hdiff_eq2 : d - k₂ = 2 :=
    Nat.eq_of_mul_eq_mul_right hd_pos (by rwa [hδ_eq_d] at hdiff_mul_d)
  let A' : Finset (G ⧸ H) := A.image (QuotientAddGroup.mk' H)
  have hA'ne : A'.Nonempty := hAne.image _
  have hA'_card : #A' = d / 3 := by change k₁ = d / 3; omega
  have h3A'_eq_img : 3 • A' = (3 • A).image (QuotientAddGroup.mk' H) :=
    (image_nsmul_addMonoidHom (QuotientAddGroup.mk' H) 3 A).symm
  have h3A'_card : #(3 • A') = d - 2 := h3A'_eq_img ▸ (by omega : k₂ = d - 2)
  have hstab3_card : #(3 • A').addStabilizer = 1 :=
    h3A'_eq_img ▸ Finset.card_addStabilizer_image_quotient (nsmul_nonempty hAne)
  have hstab2_sub : (2 • A').addStabilizer ⊆ (3 • A').addStabilizer := by
    rw [show (3 : ℕ) • A' = 2 • A' + A' by rw [succ_nsmul]]
    exact Finset.addStabilizer_subset_addStabilizer_add_right (nsmul_nonempty hA'ne) hA'ne
  have hstab2_card : #(2 • A').addStabilizer = 1 :=
    le_antisymm ((Finset.card_le_card hstab2_sub).trans_eq hstab3_card)
      (Finset.card_addStabilizer_pos (nsmul_nonempty hA'ne))
  have hkneser2 : 2 * (d / 3) ≤ #(2 • A') + 1 := by
    have hk := kneser_nsmul (by omega : 1 ≤ 2) hA'ne
    rw [hA'_card, hstab2_card] at hk; omega
  let C₂ : Finset (G ⧸ H) := Finset.univ \ (2 • A')
  let C₃ : Finset (G ⧸ H) := Finset.univ \ (3 • A')
  have hC₂_card : #C₂ ≤ d / 3 + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      show Fintype.card (G ⧸ H) = d from hδ_eq_d]
    have := Nat.mul_div_cancel' hd3; omega
  have hC₃_card : #C₃ = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      show Fintype.card (G ⧸ H) = d from hδ_eq_d, h3A'_card]
    omega
  obtain ⟨x, y, hxy, hC₃_eq⟩ := Finset.card_eq_two.mp hC₃_card
  have hx_not : x ∉ 3 • A' := (Finset.mem_sdiff.mp (by rw [hC₃_eq]; simp : x ∈ C₃)).2
  have hy_not : y ∉ 3 • A' := (Finset.mem_sdiff.mp (by rw [hC₃_eq]; simp : y ∈ C₃)).2
  let subEmb : (G ⧸ H) → (G ⧸ H) ↪ (G ⧸ H) := fun u ↦
    ⟨fun a ↦ u - a, fun a₁ a₂ heq ↦ by
      have := congrArg (fun t ↦ u - t) heq; simpa [sub_sub_cancel] using this⟩
  let Sx := A'.map (subEmb x); let Sy := A'.map (subEmb y)
  have hsub_C₂ : ∀ u : G ⧸ H, u ∉ 3 • A' → A'.map (subEmb u) ⊆ C₂ := fun u hu z hz ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hz2 ↦ hu <| by
      rw [succ_nsmul]; exact Finset.mem_add.mpr ⟨u - a, hz2, a, ha, sub_add_cancel u a⟩⟩
  have hunion_le : #(Sx ∪ Sy) ≤ d / 3 + 1 :=
    (Finset.card_le_card (Finset.union_subset (hsub_C₂ x hx_not) (hsub_C₂ y hy_not))).trans
      hC₂_card
  have hinter_ge : d / 3 - 1 ≤ #(Sx ∩ Sy) := by
    have hcard_ui := Finset.card_union_add_card_inter Sx Sy
    rw [Finset.card_map, Finset.card_map, hA'_card] at hcard_ui; omega
  let ℓ : G ⧸ H := x - y
  have hℓ_ne0 : ℓ ≠ 0 := sub_ne_zero.mpr hxy
  have hinter_eq : #(A' ∩ (ℓ +ᵥ A')) = #(Sx ∩ Sy) := by
    refine Finset.card_bij (fun a _ ↦ x - a) (fun a ha ↦ ?_)
      (fun _ _ _ _ heq ↦ (subEmb x).injective heq) (fun z hz ↦ ?_)
    · obtain ⟨haA, haV⟩ := Finset.mem_inter.mp ha
      obtain ⟨b, hbA, hb_eq⟩ := Finset.mem_vadd_finset.mp haV
      refine Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨a, haA, rfl⟩,
        Finset.mem_map.mpr ⟨b, hbA, ?_⟩⟩
      change y - b = x - a; rw [← hb_eq]; dsimp [ℓ, vadd_eq_add]; abel
    · obtain ⟨hzx, hzy⟩ := Finset.mem_inter.mp hz
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp hzx
      obtain ⟨a₂, ha₂, hy_eq⟩ := Finset.mem_map.mp hzy
      refine ⟨a₁, Finset.mem_inter.mpr ⟨ha₁, Finset.mem_vadd_finset.mpr ⟨a₂, ha₂, ?_⟩⟩, rfl⟩
      change (x - y) + a₂ = a₁; change y - a₂ = x - a₁ at hy_eq
      rw [show (x - y) + a₂ = x - (y - a₂) by abel, hy_eq, sub_sub_cancel]
  have hsdiff_le1 : #(A' \ (ℓ +ᵥ A')) ≤ 1 := by
    have hsd := Finset.card_sdiff_add_card_inter A' (ℓ +ᵥ A')
    rw [hinter_eq, hA'_card] at hsd; omega
  have hk_dvd_d : addOrderOf ℓ ∣ d :=
    addOrderOf_dvd_of_nsmul_eq_zero (by rw [← hδ_eq_d]; exact card_nsmul_eq_zero)
  have hk_pos : 0 < addOrderOf ℓ := Nat.pos_of_dvd_of_pos hk_dvd_d hd_pos
  have hexp_ne0 : AddMonoid.exponent G ≠ 0 := (Nat.pos_of_dvd_of_pos
    (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr fun _ ↦ card_nsmul_eq_zero) hn_pos).ne'
  have hk_dvd_exp : addOrderOf ℓ ∣ AddMonoid.exponent G := by
    obtain ⟨gℓ, hgℓ⟩ := QuotientAddGroup.mk'_surjective H ℓ
    exact addOrderOf_dvd_of_nsmul_eq_zero
      (by rw [← hgℓ, ← map_nsmul, AddMonoid.exponent_nsmul_eq_zero, map_zero])
  have hk_dvd_A' : addOrderOf ℓ ∣ #A' := hA'_card ▸
    dvd_div_three_of_dvd_of_padicValNat_lt hd_pos.ne' hk_dvd_d
      (lt_of_le_of_lt (padicValNat_three_dvd_le hexp_ne0 hk_dvd_exp) hval)
  have hvadd_eq : ℓ +ᵥ A' = A' :=
    vadd_eq_self_of_addOrderOf_dvd_card_of_sdiff_le_one hk_pos hk_dvd_A' hsdiff_le1
  have hstabA'_sub : A'.addStabilizer ⊆ (2 • A').addStabilizer := by
    rw [two_nsmul]; exact Finset.addStabilizer_subset_addStabilizer_add_right hA'ne hA'ne
  have hℓ_stab3 : ℓ ∈ (3 • A').addStabilizer :=
    hstab2_sub (hstabA'_sub ((Finset.mem_addStabilizer_iff hA'ne).mpr hvadd_eq))
  obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hstab3_card
  have h0_stab3 := Finset.zero_mem_addStabilizer (nsmul_nonempty (h := 3) hA'ne)
  rw [hs₀, Finset.mem_singleton] at hℓ_stab3 h0_stab3
  exact hℓ_ne0 (hℓ_stab3.trans h0_stab3.symm)

/-- If `Fintype.card G` has no prime divisors congruent to `2 mod 3` and `d` is a divisor of
`Fintype.card G` satisfying `1 ≤ padicValNat 3 d ≤ padicValNat 3 (AddMonoid.exponent G)`, then
`Fintype.card G - 2 * (Fintype.card G / d) ∈ maxHIncompleteSumsetSizes G 3`. -/
theorem claim5_three_dvd {G : Type*} [AddCommGroup G] [Fintype G]
    (hno2 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p % 3 ≠ 2)
    {d : ℕ} (hd_dvd : d ∣ Fintype.card G) (hval1 : 1 ≤ padicValNat 3 d)
    (hval_le : padicValNat 3 d ≤ padicValNat 3 (AddMonoid.exponent G)) :
    Fintype.card G - 2 * (Fintype.card G / d) ∈ maxHIncompleteSumsetSizes G 3 := by
  classical
  have hn_pos : 0 < Fintype.card G := Fintype.card_pos
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn_pos
  have hd3 : 3 ∣ d := (one_le_padicValNat_three_iff hd_pos.ne').mp hval1
  have hn_ge2 : 2 ≤ Fintype.card G :=
    le_trans (by have := Nat.le_of_dvd hd_pos hd3; omega : 2 ≤ d) (Nat.le_of_dvd hn_pos hd_dvd)
  obtain ⟨r, m, ⟨e⟩, hm_gt1, _, hm_prod, hm_last⟩ := exists_invariantFactor_pi_zmod (G := G) hn_ge2
  have hm_pos : ∀ k, 0 < m k := fun k ↦ (hm_gt1 k).pos
  set v := padicValNat 3 d
  obtain ⟨u, hd_eq, hu_pos, hu_not3⟩ := exists_eq_three_pow_mul_not_dvd hd_pos.ne'
  have hu_dvd_d : u ∣ d := ⟨3 ^ v, by rw [hd_eq, mul_comm]⟩
  obtain ⟨uk, huk_pos, huk_dvd, huk_prod⟩ := exists_fin_prod_dvd_factorization hm_pos hu_pos
    (by rw [hm_prod]; exact hu_dvd_d.trans hd_dvd)
  let di : Fin (r + 1) → ℕ := fun k ↦ if k = Fin.last r then 3 ^ v * uk k else uk k
  have hdi_pos : ∀ k, 0 < di k := fun k ↦ by
    dsimp [di]; split_ifs; exacts [Nat.mul_pos (by positivity) (huk_pos k), huk_pos k]
  have h3v_dvd_last : 3 ^ v ∣ m (Fin.last r) := by
    rw [hm_last, three_pow_dvd_iff_le_padicValNat (by rw [← hm_last]; exact (hm_pos _).ne')]
    exact hval_le
  have hdi_dvd : ∀ k, di k ∣ m k := fun k ↦ by
    dsimp [di]; split_ifs with hk
    · subst hk
      have huk_not3 : ¬ 3 ∣ uk (Fin.last r) := fun h3k ↦
        hu_not3 (h3k.trans (huk_prod ▸ Finset.dvd_prod_of_mem uk (Finset.mem_univ _)))
      exact (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr huk_not3).pow_left
        v).mul_dvd_of_dvd_of_dvd h3v_dvd_last (huk_dvd (Fin.last r))
    · exact huk_dvd k
  have hdi_prod : ∏ k : Fin (r + 1), di k = d := by
    rw [Fin.prod_univ_castSucc, Finset.prod_congr rfl fun i _ ↦ (ite_eq_right_iff.mpr fun h ↦
      absurd (congrArg Fin.val h) i.2.ne : di i.castSucc = uk i.castSucc),
      show di (Fin.last r) = 3 ^ v * uk (Fin.last r) by simp [di], mul_left_comm,
      ← Fin.prod_univ_castSucc, huk_prod, ← hd_eq]
  have hdi_init_mod1 : ∀ k : Fin (r + 1), k.1 < r → di k % 3 = 1 := fun k hk_lt ↦ by
    have hdi_eq : di k = uk k :=
      ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) hk_lt.ne
    have hnot3 : ¬ 3 ∣ di k := fun h3k ↦ hu_not3
      ((hdi_eq ▸ h3k).trans (huk_prod ▸ Finset.dvd_prod_of_mem uk (Finset.mem_univ k)))
    have hdi_dvd_n : di k ∣ Fintype.card G :=
      (hdi_prod ▸ Finset.dvd_prod_of_mem di (Finset.mem_univ k)).trans hd_dvd
    exact mod_three_eq_one_of_not_three_dvd_of_no_prime_two_mod_three (hdi_pos k) hnot3
      (fun p hp hpd ↦ hno2 p hp (hpd.trans hdi_dvd_n))
  have hdi_last_dvd3 : 3 ∣ di (Fin.last r) := by
    simp only [di, ↓reduceIte]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : v ≠ 0)) _
  let q : Fin (r + 1) → ℕ := fun k ↦
    if k = Fin.last r then di (Fin.last r) / 3 else (di k - 1) / 3
  have hq_lt : ∀ k, q k < di k := fun k ↦ by
    dsimp [q]; split_ifs with hk
    · subst hk; exact Nat.div_lt_self (hdi_pos _) (by omega)
    · have := hdi_pos k; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hq_sum : ∑ k : Fin (r + 1), q k * radixWeight di k = d / 3 := by
    suffices hmul3 : 3 * ∑ k : Fin (r + 1), q k * radixWeight di k = d by
      rw [← hmul3, Nat.mul_div_cancel_left _ (by omega : 0 < 3)]
    rw [Finset.mul_sum, Fin.sum_univ_castSucc]
    have hinit_sum : ∑ i : Fin r, 3 * (q i.castSucc * radixWeight di i.castSucc) =
        ∑ i : Fin r, (di i.castSucc - 1) * radixWeight di i.castSucc :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hi_ne : i.castSucc ≠ Fin.last r := fun h ↦ i.2.ne (congrArg Fin.val h)
        rw [show q i.castSucc = (di i.castSucc - 1) / 3 by simp [q, hi_ne], ← mul_assoc,
          Nat.mul_div_cancel' (by have := hdi_init_mod1 i.castSucc i.2; omega)]
    rw [hinit_sum]
    simp only [q, ↓reduceIte, radixWeight_last, mul_one, Nat.mul_div_cancel' hdi_last_dvd3]
    have hpred := sum_pred_mul_radixWeight hdi_pos
    rw [Fin.sum_univ_castSucc, radixWeight_last, mul_one, hdi_prod] at hpred
    have := hdi_pos (Fin.last r); omega
  have hdigits_eq : mixedRadixDigits di (d / 3) = q := (mixedRadixDigits_unique hq_lt hq_sum).symm
  have hm_lt : d / 3 < ∏ k : Fin (r + 1), di k := hdi_prod.symm ▸ Nat.div_lt_self hd_pos (by omega)
  have hqlast : 1 ≤ mixedRadixDigits di (d / 3) (Fin.last r) := by
    rw [hdigits_eq]; simp only [q, ↓reduceIte]
    have := Nat.le_of_dvd (hdi_pos (Fin.last r)) hdi_last_dvd3; omega
  have hqinit : ∀ k : Fin (r + 1), k.1 < r → 3 * mixedRadixDigits di (d / 3) k < di k :=
    fun k hk_lt ↦ by
      have hk_ne : k ≠ Fin.last r := fun h ↦ hk_lt.ne (congrArg Fin.val h)
      rw [hdigits_eq, show q k = (di k - 1) / 3 by simp [q, hk_ne],
        Nat.mul_div_cancel' (by have := hdi_init_mod1 k hk_lt; omega)]
      have := hdi_pos k; omega
  have hqlast_bound :
      3 * mixedRadixDigits di (d / 3) (Fin.last r) ≤ di (Fin.last r) + 3 - 2 := by
    rw [hdigits_eq]; simp only [q, ↓reduceIte, Nat.mul_div_cancel' hdi_last_dvd3]; omega
  let B := piInitialSegment hdi_pos (d / 3)
  have h3B_card : #(3 • B) = d - 2 := by
    rw [card_nsmul_piInitialSegment_relaxed hdi_pos hm_lt (by omega : 1 ≤ 3) hqlast hqinit
      hqlast_bound, Nat.mul_div_cancel' hd3]; omega
  obtain ⟨φ, hφ⟩ := exists_surjective_pi_zmod_of_dvd hdi_pos hdi_dvd e
  have : ∀ k, NeZero (di k) := fun k ↦ ⟨(hdi_pos k).ne'⟩
  have hQ_card : Fintype.card (∀ k : Fin (r + 1), ZMod (di k)) = d := by
    rw [Fintype.card_pi]; simpa only [ZMod.card] using hdi_prod
  exact mem_three_sumset_of_surjective hno2 φ hφ hQ_card hd_dvd hd3 (by omega : 1 ≤ 2)
    (card_piInitialSegment hdi_pos hm_lt.le) h3B_card

/-- If `3 ∣ Fintype.card G` and `Fintype.card G` has no prime divisors congruent to `2 mod 3`,
then `maxHIncompleteSumsetSizes G 3` is the union of `{n - n / d : d ∣ n, 3 ∣ d, d ≠ 3}` and
`{n - 2 * (n / d) : d ∣ n, 1 ≤ padicValNat 3 d ≤ padicValNat 3 (AddMonoid.exponent G)}`,
where `n = Fintype.card G`. -/
theorem thm_three_sumset_three_dvd_no_two_mod_three {G : Type*} [AddCommGroup G] [Fintype G]
    (h3 : 3 ∣ Fintype.card G)
    (hno2 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p % 3 ≠ 2) :
    maxHIncompleteSumsetSizes G 3 =
      (((Fintype.card G).divisors.filter (fun d ↦ 3 ∣ d ∧ d ≠ 3)).image
        (fun d ↦ Fintype.card G - Fintype.card G / d)) ∪
      (((Fintype.card G).divisors.filter
        (fun d ↦ 1 ≤ padicValNat 3 d ∧
          padicValNat 3 d ≤ padicValNat 3 (AddMonoid.exponent G))).image
        (fun d ↦ Fintype.card G - 2 * (Fintype.card G / d))) := by
  ext m
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Nat.mem_divisors]
  have hn_ne0 : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  constructor
  · intro hm
    obtain ⟨d, hd_dvd, hd3, hm_cases⟩ := claim1_three_dvd h3 hno2 hm
    have hd_ne0 : d ≠ 0 := fun hd0 ↦ hn_ne0 (zero_dvd_iff.mp (hd0 ▸ hd_dvd))
    rcases hm_cases with hm1 | hm2
    · refine Or.inl ⟨d, ⟨⟨hd_dvd, hn_ne0⟩, hd3, ?_⟩, hm1.symm⟩
      rintro rfl
      have hm_eq : m = 2 * (Fintype.card G / 3) := by obtain ⟨t, ht⟩ := h3; omega
      exact claim3_three_dvd h3 hno2 (by rwa [← hm_eq])
    · refine Or.inr ⟨d, ⟨⟨hd_dvd, hn_ne0⟩, (one_le_padicValNat_three_iff hd_ne0).mpr hd3, ?_⟩,
        hm2.symm⟩
      by_contra hgt
      exact claim4_three_dvd hno2 hd_dvd (not_le.mp hgt) (hm2 ▸ hm)
  · rintro (⟨d, ⟨⟨hd_dvd, _⟩, hd3, hd_ne3⟩, rfl⟩ | ⟨d, ⟨⟨hd_dvd, _⟩, hval1, hval_le⟩, rfl⟩)
    · exact claim2_three_dvd hno2 hd_dvd hd3 hd_ne3
    · exact claim5_three_dvd hno2 hd_dvd hval1 hval_le

end ThreeDvdNoTwoModThree

end Papers.arxiv_2211_13678
