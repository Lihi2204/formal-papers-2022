module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Chen, Chang Xu, Xiaoxia Wang, "Some
   new results about 𝑞-trinomial coefficients", arXiv:2202.09781,
   https://arxiv.org/abs/2202.09781, DOI: https://doi.org/10.1090/proc/16375. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.CyclotomicQBinom
public import PaperLib.NumberTheory.QSeries.QTrinomial
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic

/-!
# Shifted Central $q$-Binomial Sums and Cyclotomic Laurent Reductions

This module formalizes the Laurent-polynomial cyclotomic congruence bridge and all Section 3
results and intermediate $q$-binomial factor reductions from Yifan Chen, Chang Xu, and Xiaoxia
Wang, *"Some new results about $q$-trinomial coefficients"* (`arXiv:2202.09781v1`), proved under
standard Lean axioms:

1. **Laurent-polynomial cyclotomic bridge**: canonical `Polynomial.toLaurent` embeddings of
   polynomial $q$-analogues into `LaurentPolynomial R` at $q = T(1)$, primitive-root vanishing
   criteria via `TauCeti.laurentEval`, base change from `LaurentPolynomial ℤ` to
   `LaurentPolynomial R`, and exact integer-exponent divisibility guards.
2. **Primitive-root $q$-binomial evaluations**: evaluation of $\binom{a n + r}{b n + s}_\zeta$
   and upper-index reflection $\binom{n - 1 - r}{s}_\zeta$ at primitive $n$-th roots of unity.
3. **Shifted central $q$-binomial sums modulo $\Phi_n(q)$**: the Ekhad–Zeilberger finite
   pentagonal identity, the shifted central $q$-binomial sum congruence for odd $n$ and
   $0 \le j \le n - 1$ (full-range, half-range, and general commutative-ring forms), and its
   $j = 0$ Sun–Tauraso $q$-analogue.
4. **Shifted $q$-binomial factor reductions modulo $\Phi_n(q)$**: congruences for
   $\binom{a n - 1}{k}_q$ and $\binom{a n - k - 1}{b n - n + k + j}_q$ (and $b = a, a - 1$).

## Main declarations

- `Papers.arxiv_2202_09781.toLaurent_polyQBinom`,
  `Papers.arxiv_2202_09781.toLaurent_polyQTrinom`,
  `Papers.arxiv_2202_09781.cyclotomic_toLaurent_dvd_of_dvd`,
  `Papers.arxiv_2202_09781.cyclotomic_toLaurent_int_dvd_iff_laurentEval`,
  `Papers.arxiv_2202_09781.cyclotomic_toLaurent_dvd_of_int`: Laurent cyclotomic bridge.
- `Papers.arxiv_2202_09781.six_dvd_sub_one_mul_sub_two_of_legendreSym_ne_zero`,
  `Papers.arxiv_2202_09781.three_dvd_one_sub_sq_of_legendreSym_ne_zero`,
  `Papers.arxiv_2202_09781.two_dvd_sq_add_self`: integer-exponent divisibility guards.
- `Papers.arxiv_2202_09781.lem2_ekhad_zeilberger`,
  `Papers.arxiv_2202_09781.thm7_sum_shifted_central_qBinom`,
  `Papers.arxiv_2202_09781.thm7_sum_half_range_shifted_central_qBinom`,
  `Papers.arxiv_2202_09781.eq22_sum_central_qBinom`: shifted central $q$-binomial sums.
- `Papers.arxiv_2202_09781.eq23_qBinom_mul_sub_one_mod_cyclotomic`,
  `Papers.arxiv_2202_09781.eq24_qBinom_shifted_mod_cyclotomic`,
  `Papers.arxiv_2202_09781.eq24_qBinom_an_sub_n_mod_cyclotomic`,
  `Papers.arxiv_2202_09781.eq24_qBinom_an_sub_two_n_mod_cyclotomic`: shifted factor reductions.

## Source correspondence

`main.tex` (`arXiv:2202.09781v1`, Section 3, lines 309–374):

- Theorem 3.1 (lines 312–318, 337–353): `thm7_sum_shifted_central_qBinom`,
  `thm7_sum_shifted_central_qBinom_ring`, `thm7_sum_shifted_central_qBinom_nat`,
  `thm7_sum_half_range_shifted_central_qBinom`, `cyclotomic_dvd_polyQBinom_two_mul_add_of_gt_half`.
- Eq. (3.1) (lines 320–323): `eq22_sum_central_qBinom`,
  `eq22_sum_central_qBinom_ring`.
- Lemma 3.2 (lines 330–336): `lem2_ekhad_zeilberger`,
  `lem2_ekhad_zeilberger_laurent`.
- Eq. (3.2) (lines 356–360): `eq23_qBinom_mul_sub_one_mod_cyclotomic`,
  `eq23_qBinom_mul_sub_one_mod_cyclotomic_ring`.
- Eq. (3.3) (lines 361–366): `eq24_qBinom_shifted_mod_cyclotomic`,
  `eq24_qBinom_an_sub_n_mod_cyclotomic`, `eq24_qBinom_an_sub_two_n_mod_cyclotomic`,
  `qBinom_shifted_mod_cyclotomic_of_le_sub`.
-/

public section

namespace Papers.arxiv_2202_09781

open QAnalogue
open scoped Polynomial

section LaurentCyclotomicBridge

/-- Embedding `QAnalogue.polyQInt R m` into `LaurentPolynomial R` sends $X$ to $T(1)$. -/
lemma toLaurent_polyQInt (R : Type*) [Semiring R] (m : ℕ) :
    (polyQInt R m).toLaurent = qInt (LaurentPolynomial.T 1 : LaurentPolynomial R) m := by
  simpa [polyQInt_def] using
    map_qInt (Polynomial.toLaurent : R[X] →+* LaurentPolynomial R) Polynomial.X m

/-- Embedding `QAnalogue.polyQBinom R m k` into `LaurentPolynomial R` sends $X$ to $T(1)$. -/
lemma toLaurent_polyQBinom (R : Type*) [Semiring R] (m k : ℕ) :
    (polyQBinom R m k).toLaurent = qBinom (LaurentPolynomial.T 1 : LaurentPolynomial R) m k := by
  simpa [polyQBinom_def] using
    map_qBinom (Polynomial.toLaurent : R[X] →+* LaurentPolynomial R) Polynomial.X m k

/-- Embedding `QAnalogue.polyQTrinom R m j` into `LaurentPolynomial R` sends $X$ to $T(1)$. -/
lemma toLaurent_polyQTrinom (R : Type*) [Semiring R] (m : ℕ) (j : ℤ) :
    (polyQTrinom R m j).toLaurent =
      qTrinom (LaurentPolynomial.T 1 : LaurentPolynomial R) m j := by
  simpa [polyQTrinom_def] using
    map_qTrinom (Polynomial.toLaurent : R[X] →+* LaurentPolynomial R) Polynomial.X m j

/-- Evaluating an embedded integer polynomial `P.toLaurent` at a unit `ζ` via
`TauCeti.laurentEval` agrees with `Polynomial.aeval`. -/
lemma laurentEval_toLaurent_int {K : Type*} [CommRing K] (ζ : Kˣ) (P : ℤ[X]) :
    TauCeti.laurentEval (R := ℤ) ζ P.toLaurent = Polynomial.aeval (ζ : K) P := by
  rw [TauCeti.laurentEval_eq_eval₂, LaurentPolynomial.eval₂_toLaurent, Polynomial.aeval_def]

/-- Evaluating `qBinom (T 1) m k` in `LaurentPolynomial ℤ` at a unit `ζ` yields
`qBinom (ζ : K) m k`. -/
lemma laurentEval_qBinom_T_one {K : Type*} [CommRing K] (ζ : Kˣ) (m k : ℕ) :
    TauCeti.laurentEval (R := ℤ) ζ
        (qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) m k) =
      qBinom (ζ : K) m k := by
  simpa [TauCeti.laurentEval_T_one] using
    map_qBinom (TauCeti.laurentEval (R := ℤ) ζ).toRingHom
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) m k

/-- Evaluating `qTrinom (T 1) m j` in `LaurentPolynomial ℤ` at a unit `ζ` yields
`qTrinom (ζ : K) m j`. -/
lemma laurentEval_qTrinom_T_one {K : Type*} [CommRing K] (ζ : Kˣ) (m : ℕ) (j : ℤ) :
    TauCeti.laurentEval (R := ℤ) ζ
        (qTrinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) m j) =
      qTrinom (ζ : K) m j := by
  simpa [TauCeti.laurentEval_T_one] using
    map_qTrinom (TauCeti.laurentEval (R := ℤ) ζ).toRingHom
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) m j

/-- Cyclotomic congruence $P \equiv Q \pmod{\Phi_n(X)}$ in `R[X]` pushes forward along
`Polynomial.toLaurent` to `LaurentPolynomial R`. -/
lemma cyclotomic_toLaurent_dvd_of_dvd {R : Type*} [CommRing R] {n : ℕ} {P Q : R[X]}
    (h : Polynomial.cyclotomic n R ∣ P - Q) :
    (Polynomial.cyclotomic n R).toLaurent ∣ P.toLaurent - Q.toLaurent := by
  simpa only [map_sub] using map_dvd (Polynomial.toLaurent : R[X] →+* LaurentPolynomial R) h

private lemma cyclotomic_int_dvd_iff_aeval_zeta {n : ℕ} (hn : 1 ≤ n)
    {K : Type*} [Field K] [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (F : ℤ[X]) :
    Polynomial.cyclotomic n ℤ ∣ F ↔ Polynomial.aeval ζ F = 0 := by
  have hcast : Polynomial.aeval ζ (F.map (Int.castRingHom ℚ)) = Polynomial.aeval ζ F :=
    Polynomial.aeval_map_algebraMap ℚ ζ F
  rw [QAnalogue.cyclotomic_int_dvd_iff_aeval_of_isPrimitiveRoot hn hζ, hcast]

/-- For $n \ge 1$ and any primitive $n$-th root of unity $\zeta$ in a characteristic-zero field,
$(\Phi_n(X)).\mathrm{toLaurent}$ divides $L \in \mathbb{Z}[T; T^{-1}]$ if and only if $L$
vanishes under `TauCeti.laurentEval ζ`. -/
theorem cyclotomic_toLaurent_int_dvd_iff_laurentEval {n : ℕ} (hn : 1 ≤ n)
    {K : Type*} [Field K] [CharZero K] (ζ : Kˣ) (hζ : IsPrimitiveRoot (ζ : K) n)
    (L : LaurentPolynomial ℤ) :
    (Polynomial.cyclotomic n ℤ).toLaurent ∣ L ↔
      TauCeti.laurentEval (R := ℤ) ζ L = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩
    have h0 : Polynomial.aeval (ζ : K) (Polynomial.cyclotomic n ℤ) = 0 :=
      (cyclotomic_int_dvd_iff_aeval_zeta hn hζ _).mp dvd_rfl
    rw [map_mul, laurentEval_toLaurent_int, h0, zero_mul]
  · intro hL
    obtain ⟨M, P, hP⟩ := LaurentPolynomial.exists_T_pow L
    have hP0 : Polynomial.aeval (ζ : K) P = 0 := by
      rw [← laurentEval_toLaurent_int, hP, map_mul, hL, zero_mul]
    obtain ⟨Q, hQ⟩ := map_dvd (Polynomial.toLaurent : ℤ[X] →+* LaurentPolynomial ℤ)
      ((cyclotomic_int_dvd_iff_aeval_zeta hn hζ P).mpr hP0)
    refine ⟨Q * LaurentPolynomial.T (-(M : ℤ)), ?_⟩
    have hshift : L * LaurentPolynomial.T (M : ℤ) * LaurentPolynomial.T (-(M : ℤ)) = L := by
      rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
    rw [← hshift, ← hP, hQ, mul_assoc]

/-- Criterion for $(\Phi_n(X)).\mathrm{toLaurent} \mid L$ in `LaurentPolynomial ℤ` by checking
`TauCeti.laurentEval ζ L = 0` at primitive $n$-th roots of unity in characteristic-zero fields. -/
lemma cyclotomic_toLaurent_int_dvd_of_laurentEval_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {L : LaurentPolynomial ℤ}
    (h : ∀ {K : Type} [Field K] [CharZero K] (ζ : Kˣ),
      IsPrimitiveRoot (ζ : K) n → TauCeti.laurentEval (R := ℤ) ζ L = 0) :
    (Polynomial.cyclotomic n ℤ).toLaurent ∣ L := by
  obtain ⟨ω, hω⟩ := QAnalogue.exists_isPrimitiveRoot_cyclotomicField hn
  let ζ : (CyclotomicField n ℚ)ˣ := Units.mk0 ω (hω.ne_zero (by omega))
  exact (cyclotomic_toLaurent_int_dvd_iff_laurentEval hn ζ hω L).mpr (h ζ hω)

/-- Coefficient-map action of `AddMonoidAlgebra.mapRingHom ℤ` on `LaurentPolynomial.T e`. -/
lemma mapRingHom_T {R S : Type*} [Semiring R] [Semiring S] (g : R →+* S) (e : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ g (LaurentPolynomial.T e : LaurentPolynomial R) =
      (LaurentPolynomial.T e : LaurentPolynomial S) := by
  have hR : (LaurentPolynomial.T e : LaurentPolynomial R) = AddMonoidAlgebra.single e (1 : R) := by
    rw [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul]
  have hS : (LaurentPolynomial.T e : LaurentPolynomial S) = AddMonoidAlgebra.single e (1 : S) := by
    rw [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul]
  rw [hR, AddMonoidAlgebra.mapRingHom_single, map_one, hS]

/-- Compatibility of `AddMonoidAlgebra.mapRingHom ℤ` with `Polynomial.toLaurent`. -/
lemma mapRingHom_toLaurent {R S : Type*} [Semiring R] [Semiring S] (g : R →+* S) (P : R[X]) :
    AddMonoidAlgebra.mapRingHom ℤ g P.toLaurent = (P.map g).toLaurent := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, Polynomial.map_monomial, Polynomial.toLaurent_C_mul_T,
      map_mul, mapRingHom_T, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single,
      LaurentPolynomial.single_eq_C]

/-- Mapping `qBinom (T 1) m k` along `AddMonoidAlgebra.mapRingHom ℤ g` preserves the Laurent
$q$-binomial coefficient. -/
lemma mapRingHom_qBinom_T_one {R S : Type*} [Semiring R] [Semiring S] (g : R →+* S) (m k : ℕ) :
    AddMonoidAlgebra.mapRingHom ℤ g
        (qBinom (LaurentPolynomial.T 1 : LaurentPolynomial R) m k) =
      qBinom (LaurentPolynomial.T 1 : LaurentPolynomial S) m k := by
  simpa [mapRingHom_T] using
    map_qBinom (AddMonoidAlgebra.mapRingHom ℤ g)
      (LaurentPolynomial.T 1 : LaurentPolynomial R) m k

/-- Mapping `qTrinom (T 1) m j` along `AddMonoidAlgebra.mapRingHom ℤ g` preserves the Laurent
$q$-trinomial coefficient. -/
lemma mapRingHom_qTrinom_T_one {R S : Type*} [Semiring R] [Semiring S]
    (g : R →+* S) (m : ℕ) (j : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ g
        (qTrinom (LaurentPolynomial.T 1 : LaurentPolynomial R) m j) =
      qTrinom (LaurentPolynomial.T 1 : LaurentPolynomial S) m j := by
  simpa [mapRingHom_T] using
    map_qTrinom (AddMonoidAlgebra.mapRingHom ℤ g)
      (LaurentPolynomial.T 1 : LaurentPolynomial R) m j

/-- Base change of cyclotomic divisibility from `LaurentPolynomial ℤ` to `LaurentPolynomial R`
over any commutative ring `R`. -/
lemma cyclotomic_toLaurent_dvd_of_int (R : Type*) [CommRing R] {n : ℕ}
    {L : LaurentPolynomial ℤ}
    (h : (Polynomial.cyclotomic n ℤ).toLaurent ∣ L) :
    (Polynomial.cyclotomic n R).toLaurent ∣
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom R) L := by
  simpa only [mapRingHom_toLaurent, Polynomial.map_cyclotomic_int] using
    map_dvd (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom R)) h

end LaurentCyclotomicBridge

section ExponentDivisibilityGuards

private lemma not_three_dvd_of_legendreSym_ne_zero {x : ℤ} (hx : legendreSym 3 x ≠ 0) :
    ¬ (3 : ℤ) ∣ x := fun hdvd ↦
  hx ((legendreSym.eq_zero_iff 3 x).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mpr hdvd))

/-- Whenever $\left(\frac{x}{3}\right) \ne 0$, the product $(x - 1)(x - 2)$ is an exact multiple
of $6$ in $\mathbb{Z}$. -/
lemma six_dvd_sub_one_mul_sub_two_of_legendreSym_ne_zero {x : ℤ} (hx : legendreSym 3 x ≠ 0) :
    (6 : ℤ) ∣ (x - 1) * (x - 2) := by
  have hndvd := not_three_dvd_of_legendreSym_ne_zero hx
  set q := x / 6
  have hrcases : x = 6 * q + 1 ∨ x = 6 * q + 2 ∨ x = 6 * q + 4 ∨ x = 6 * q + 5 := by omega
  rcases hrcases with hx1 | hx2 | hx4 | hx5
  · exact ⟨6 * q ^ 2 - q, by rw [hx1]; ring⟩
  · exact ⟨6 * q ^ 2 + q, by rw [hx2]; ring⟩
  · exact ⟨6 * q ^ 2 + 5 * q + 1, by rw [hx4]; ring⟩
  · exact ⟨6 * q ^ 2 + 7 * q + 2, by rw [hx5]; ring⟩

/-- Whenever $\left(\frac{j}{3}\right) \ne 0$, the integer $1 - j^2$ is an exact multiple of $3$. -/
lemma three_dvd_one_sub_sq_of_legendreSym_ne_zero {j : ℤ} (hj : legendreSym 3 j ≠ 0) :
    (3 : ℤ) ∣ 1 - j ^ 2 := by
  have hndvd := not_three_dvd_of_legendreSym_ne_zero hj
  set q := j / 3
  have hrcases : j = 3 * q + 1 ∨ j = 3 * q + 2 := by omega
  rcases hrcases with hj1 | hj2
  · exact ⟨-3 * q ^ 2 - 2 * q, by rw [hj1]; ring⟩
  · exact ⟨-3 * q ^ 2 - 4 * q - 1, by rw [hj2]; ring⟩

/-- For every integer $j$, the integer $j^2 + j$ is even. -/
lemma two_dvd_sq_add_self (j : ℤ) : (2 : ℤ) ∣ j ^ 2 + j := by
  set q := j / 2
  have hrcases : j = 2 * q ∨ j = 2 * q + 1 := by omega
  rcases hrcases with hj0 | hj1
  · exact ⟨2 * q ^ 2 + q, by rw [hj0]; ring⟩
  · exact ⟨2 * q ^ 2 + 3 * q + 1, by rw [hj1]; ring⟩

/-- For all integers $k$ and $j$, the product $(3k + j + 1)(k + j)$ is even. -/
lemma two_dvd_three_mul_add_one_mul (k j : ℤ) :
    (2 : ℤ) ∣ (3 * k + j + 1) * (k + j) := by
  obtain ⟨m, hm⟩ := two_dvd_sq_add_self (k + j)
  exact ⟨k * (k + j) + m, by linear_combination hm⟩

end ExponentDivisibilityGuards

section PrimitiveRootQBinom

private lemma qBinom_mul_qPochhammer_self {A : Type*} [CommRing A] (q : A) :
    ∀ {m s : ℕ}, s ≤ m →
      qBinom q m s * qPochhammer q q s = ∏ i ∈ Finset.range s, (1 - q ^ (m - i))
  | _, 0, _ => by simp
  | m, s + 1, hs => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hstep : qPochhammer q q (s + 1) = qPochhammer q q s * ((1 - q) * qInt q (s + 1)) := by
      rw [qPochhammer_succ_right, ← pow_succ', one_sub_mul_qInt]
    calc
      qBinom q (d + 1) (s + 1) * qPochhammer q q (s + 1)
        = (qBinom q (d + 1) (s + 1) * qInt q (s + 1)) * (1 - q) * qPochhammer q q s := by
            rw [hstep]; ring
      _ = ((1 - q) * qInt q (d + 1)) * (qBinom q d s * qPochhammer q q s) := by
            rw [qBinom_succ_mul_qInt]; ring
      _ = (1 - q ^ (d + 1)) * ∏ i ∈ Finset.range s, (1 - q ^ (d - i)) := by
            rw [one_sub_mul_qInt, qBinom_mul_qPochhammer_self q (by omega)]
      _ = ∏ i ∈ Finset.range (s + 1), (1 - q ^ (d + 1 - i)) := by
            rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
            exact congrArg (· * _)
              (Finset.prod_congr rfl fun i _ ↦ by rw [Nat.succ_sub_succ_eq_sub])

private lemma qPochhammer_self_ne_zero_of_isPrimitiveRoot {K : Type*} [Field K] {n s : ℕ}
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hs : s < n) :
    qPochhammer ζ ζ s ≠ 0 := by
  rw [qPochhammer_self_eq_prod_range]
  refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr ?_
  rw [Finset.mem_range] at hi
  exact (hζ.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero i) (by omega)).symm

private lemma sum_range_add_const_mul_two (r s : ℕ) :
    2 * (∑ i ∈ Finset.range s, (r + 1 + i)) = (2 * r + s + 1) * s := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, Nat.mul_add]; linear_combination ih

/-- Evaluation of the $q$-Lucas congruence $\binom{a n + r}{b n + s}_\zeta =
\binom{a}{b} \binom{r}{s}_\zeta$ at a primitive $n$-th root of unity in characteristic zero. -/
theorem qBinom_isPrimitiveRoot_add_mul {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (a b : ℕ) {r s : ℕ} (hr : r < n) (hs : s < n) :
    qBinom ζ (a * n + r) (b * n + s) = (Nat.choose a b : K) * qBinom ζ r s := by
  have haeval := (cyclotomic_int_dvd_iff_aeval_zeta hn hζ _).mp
    (QAnalogue.cyclotomic_dvd_polyQBinom_sub_int hn a b hr hs)
  simpa only [map_sub, map_mul, map_natCast, aeval_polyQBinom, sub_eq_zero] using haeval

/-- Upper-index reflection of a Gaussian $q$-binomial coefficient at a primitive $n$-th root of
unity $\zeta$: for $r + s \le n - 1$,
$\binom{n - 1 - r}{s}_\zeta = (-1)^s \zeta^{-(2r + s + 1) s / 2} \binom{r + s}{s}_\zeta$. -/
theorem qBinom_isPrimitiveRoot_sub_one_sub {K : Type*} [Field K] {n r s : ℕ}
    {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) n) (hn : 1 ≤ n) (hrs : r + s ≤ n - 1) :
    qBinom (ζ : K) (n - 1 - r) s =
      (-1 : K) ^ s *
        ((ζ ^ (-(((2 * (r : ℤ) + (s : ℤ) + 1) * (s : ℤ)) / 2)) : Kˣ) : K) *
        qBinom (ζ : K) (r + s) s := by
  let E : ℕ := ∑ i ∈ Finset.range s, (r + 1 + i)
  have hE_int : (E : ℤ) = ((2 * (r : ℤ) + (s : ℤ) + 1) * (s : ℤ)) / 2 := by
    have h2 : (2 : ℤ) * (E : ℤ) = (2 * (r : ℤ) + (s : ℤ) + 1) * (s : ℤ) := by
      exact_mod_cast sum_range_add_const_mul_two r s
    omega
  apply mul_right_cancel₀ (qPochhammer_self_ne_zero_of_isPrimitiveRoot (s := s) hζ (by omega))
  apply mul_right_cancel₀ (pow_ne_zero E ζ.ne_zero)
  have hlhs :
      qBinom (ζ : K) (n - 1 - r) s * qPochhammer (ζ : K) (ζ : K) s * (ζ : K) ^ E =
        (-1 : K) ^ s * ∏ i ∈ Finset.range s, (1 - (ζ : K) ^ (r + 1 + i)) := by
    rw [qBinom_mul_qPochhammer_self (ζ : K) (by omega), ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    have hcongr :
        (∏ i ∈ Finset.range s,
            ((1 - (ζ : K) ^ (n - 1 - r - i)) * (ζ : K) ^ (r + 1 + i))) =
          ∏ i ∈ Finset.range s, ((-1 : K) * (1 - (ζ : K) ^ (r + 1 + i))) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [sub_mul, one_mul, ← pow_add, show n - 1 - r - i + (r + 1 + i) = n by omega,
        hζ.pow_eq_one]
      ring
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hreflect :
      (∏ i ∈ Finset.range s, (1 - (ζ : K) ^ (r + s - i))) =
        ∏ i ∈ Finset.range s, (1 - (ζ : K) ^ (r + 1 + i)) := by
    rw [← Finset.prod_range_reflect (fun i ↦ 1 - (ζ : K) ^ (r + s - i)) s]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show r + s - (s - 1 - i) = r + 1 + i by omega]
  have hzpow_cancel : ((ζ ^ (-(E : ℤ)) : Kˣ) : K) * (ζ : K) ^ E = 1 := by
    have hu : (ζ ^ (-(E : ℤ)) : Kˣ) * (ζ ^ (E : ℤ) : Kˣ) = 1 := by
      rw [← zpow_add, neg_add_cancel, zpow_zero]
    simpa only [Units.val_mul, Units.val_one, zpow_natCast, Units.val_pow_eq_pow_val] using
      congrArg Units.val hu
  rw [hlhs, ← hE_int]
  calc
    (-1 : K) ^ s * ∏ i ∈ Finset.range s, (1 - (ζ : K) ^ (r + 1 + i))
      = (-1 : K) ^ s * (((ζ ^ (-(E : ℤ)) : Kˣ) : K) * (ζ : K) ^ E) *
          (qBinom (ζ : K) (r + s) s * qPochhammer (ζ : K) (ζ : K) s) := by
          rw [hzpow_cancel, mul_one, qBinom_mul_qPochhammer_self (ζ : K) (by omega), hreflect]
    _ = (-1 : K) ^ s * ((ζ ^ (-(E : ℤ)) : Kˣ) : K) *
          qBinom (ζ : K) (r + s) s * qPochhammer (ζ : K) (ζ : K) s * (ζ : K) ^ E := by ring

end PrimitiveRootQBinom

section ShiftedCentralSums

/-- Finite pentagonal $q$-binomial summation identity over any commutative ring `A`:
$\sum_{k = 0}^n (-1)^k q^{k(k - 1)/2} \binom{n - k}{k}_q =
(-1)^n \left(\frac{n + 1}{3}\right) q^{n(n - 1)/6}$. -/
theorem lem2_ekhad_zeilberger {A : Type*} [CommRing A] (q : A) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : A) ^ k * q ^ (k * (k - 1) / 2) * qBinom q (n - k) k =
      (-1 : A) ^ n * (legendreSym 3 (n + 1 : ℤ) : A) * q ^ (n * (n - 1) / 6) :=
  QAnalogue.sum_neg_one_pow_mul_qBinom_sub q n

private lemma int_mul_pred_ediv_two (m : ℕ) :
    ((m : ℤ) * ((m : ℤ) - 1)) / 2 = ((m * (m - 1) / 2 : ℕ) : ℤ) := by
  cases m with
  | zero => rfl
  | succ k =>
    have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hsub, Nat.add_sub_cancel, ← Int.natCast_mul]
    exact Int.natCast_ediv ((k + 1) * k) 2

private lemma int_mul_pred_ediv_six (m : ℕ) :
    ((m : ℤ) * ((m : ℤ) - 1)) / 6 = ((m * (m - 1) / 6 : ℕ) : ℤ) := by
  cases m with
  | zero => rfl
  | succ k =>
    have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hsub, Nat.add_sub_cancel, ← Int.natCast_mul]
    exact Int.natCast_ediv ((k + 1) * k) 6

/-- Laurent-polynomial specialization of the finite pentagonal $q$-binomial identity at
$q = T(1)$ in `LaurentPolynomial R`. -/
theorem lem2_ekhad_zeilberger_laurent (R : Type*) [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : LaurentPolynomial R) ^ k *
          LaurentPolynomial.T (((k : ℤ) * ((k : ℤ) - 1)) / 2) *
          qBinom (LaurentPolynomial.T 1) (n - k) k =
      (-1 : LaurentPolynomial R) ^ n *
        (legendreSym 3 ((n : ℤ) + 1) : LaurentPolynomial R) *
        LaurentPolynomial.T ((((n : ℤ) * ((n : ℤ) - 1)) / 6)) := by
  have hbase := lem2_ekhad_zeilberger (LaurentPolynomial.T 1 : LaurentPolynomial R) n
  have hTpow : ∀ m : ℕ,
      (LaurentPolynomial.T 1 : LaurentPolynomial R) ^ m = LaurentPolynomial.T (m : ℤ) :=
    fun m ↦ by rw [LaurentPolynomial.T_pow, mul_one]
  simpa only [hTpow, ← int_mul_pred_ediv_two, ← int_mul_pred_ediv_six] using hbase

/-- Upper-half cyclotomic vanishing in `R[X]`: for $1 \le n$ and
$\lfloor (n - 1 - j) / 2 \rfloor + 1 \le k \le n - 1 - j$, the polynomial $q$-binomial
coefficient $\binom{2k + j}{k}_X$ is divisible by $\Phi_n(X)$. -/
lemma cyclotomic_dvd_polyQBinom_two_mul_add_of_gt_half (R : Type*) [CommRing R]
    {n j k : ℕ} (hn : 1 ≤ n)
    (hk_lo : (n - 1 - j) / 2 + 1 ≤ k) (hk_hi : k ≤ n - 1 - j) :
    Polynomial.cyclotomic n R ∣ polyQBinom R (2 * k + j) k := by
  have hdecomp : 1 * n + (2 * k + j - n) = 2 * k + j := by omega
  simpa only [hdecomp, zero_mul, zero_add] using
    QAnalogue.cyclotomic_dvd_polyQBinom_of_lt R hn 1 0
      (hrs := show 2 * k + j - n < k by omega) (hs := show k < n by omega)

/-- Upper-half cyclotomic vanishing in `LaurentPolynomial R`: for $1 \le n$ and
$\lfloor (n - 1 - j) / 2 \rfloor + 1 \le k \le n - 1 - j$, $\Phi_n(T)$ divides
$\binom{2k + j}{k}_{T(1)}$. -/
lemma cyclotomic_toLaurent_dvd_qBinom_two_mul_add_of_gt_half (R : Type*) [CommRing R]
    {n j k : ℕ} (hn : 1 ≤ n)
    (hk_lo : (n - 1 - j) / 2 + 1 ≤ k) (hk_hi : k ≤ n - 1 - j) :
    (Polynomial.cyclotomic n R).toLaurent ∣
      qBinom (LaurentPolynomial.T 1 : LaurentPolynomial R) (2 * k + j) k := by
  rw [← toLaurent_polyQBinom]
  exact map_dvd (Polynomial.toLaurent : R[X] →+* LaurentPolynomial R)
    (cyclotomic_dvd_polyQBinom_two_mul_add_of_gt_half R hn hk_lo hk_hi)

private lemma two_mul_ediv_two_of_dvd {z : ℤ} (h : (2 : ℤ) ∣ z) : 2 * (z / 2) = z := by
  obtain ⟨t, rfl⟩ := h; omega

private lemma thm7_term_isPrimitiveRoot {K : Type*} [Field K] [CharZero K] {n j k : ℕ}
    {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) n) (hn : 1 ≤ n) (hj : j ≤ n - 1)
    (hk : k ≤ n - 1 - j) :
    ((ζ ^ (-((k : ℤ) * ((k : ℤ) + 1 + (j : ℤ)))) : Kˣ) : K) *
        qBinom (ζ : K) (2 * k + j) k =
      (-1 : K) ^ k * (ζ : K) ^ (k * (k - 1) / 2) * qBinom (ζ : K) (n - 1 - j - k) k := by
  rcases le_or_gt (2 * k + j) (n - 1) with h2k | h2k
  · have hrefl :=
      qBinom_isPrimitiveRoot_sub_one_sub hζ hn (r := k + j) (s := k) (by omega)
    rw [show n - 1 - (k + j) = n - 1 - j - k by omega,
      show k + j + k = 2 * k + j by omega, Nat.cast_add] at hrefl
    rw [hrefl]
    have hsign : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    let A : ℤ := ((k * (k - 1) / 2 : ℕ) : ℤ)
    let B : ℤ := ((2 * ((k : ℤ) + (j : ℤ)) + (k : ℤ) + 1) * (k : ℤ)) / 2
    have h2A : 2 * A = (k : ℤ) * ((k : ℤ) - 1) := by
      change 2 * (((k * (k - 1) / 2 : ℕ) : ℤ)) = _
      rw [← int_mul_pred_ediv_two]
      refine two_mul_ediv_two_of_dvd ?_
      simpa [show ((k : ℤ) - 1) ^ 2 + ((k : ℤ) - 1) = (k : ℤ) * ((k : ℤ) - 1) by ring] using
        two_dvd_sq_add_self ((k : ℤ) - 1)
    have h2B : 2 * B = (2 * ((k : ℤ) + (j : ℤ)) + (k : ℤ) + 1) * (k : ℤ) := by
      refine two_mul_ediv_two_of_dvd ?_
      obtain ⟨t, ht⟩ := two_dvd_sq_add_self (k : ℤ)
      exact ⟨((k : ℤ) + (j : ℤ)) * (k : ℤ) + t, by linear_combination ht⟩
    have hexp : A + (-B) = -((k : ℤ) * ((k : ℤ) + 1 + (j : ℤ))) := by
      have hlin : 2 * (A + (-B)) = 2 * (-((k : ℤ) * ((k : ℤ) + 1 + (j : ℤ)))) := by
        linear_combination h2A - h2B
      omega
    have hzpow :
        (ζ : K) ^ (k * (k - 1) / 2) * ((ζ ^ (-B) : Kˣ) : K) =
          ((ζ ^ (-((k : ℤ) * ((k : ℤ) + 1 + (j : ℤ)))) : Kˣ) : K) := by
      have hu : (ζ ^ A : Kˣ) * (ζ ^ (-B) : Kˣ) =
          (ζ ^ (-((k : ℤ) * ((k : ℤ) + 1 + (j : ℤ)))) : Kˣ) := by
        rw [← zpow_add, hexp]
      simpa only [A, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val] using
        congrArg Units.val hu
    calc
      ((ζ ^ (-((k : ℤ) * ((k : ℤ) + 1 + (j : ℤ)))) : Kˣ) : K) * qBinom (ζ : K) (2 * k + j) k
        = ((-1 : K) ^ k * (-1 : K) ^ k) *
            ((ζ : K) ^ (k * (k - 1) / 2) * ((ζ ^ (-B) : Kˣ) : K)) *
            qBinom (ζ : K) (2 * k + j) k := by rw [hsign, one_mul, hzpow]
      _ = (-1 : K) ^ k * (ζ : K) ^ (k * (k - 1) / 2) *
            ((-1 : K) ^ k * ((ζ ^ (-B) : Kˣ) : K) * qBinom (ζ : K) (2 * k + j) k) := by ring
  · have hrhs : qBinom (ζ : K) (n - 1 - j - k) k = 0 :=
      qBinom_eq_zero_of_lt (ζ : K) (by omega)
    have hlhs : qBinom (ζ : K) (2 * k + j) k = 0 := by
      have haeval := (cyclotomic_int_dvd_iff_aeval_zeta hn hζ _).mp
        (cyclotomic_dvd_polyQBinom_two_mul_add_of_gt_half ℤ hn (by omega) hk)
      simpa only [aeval_polyQBinom] using haeval
    rw [hlhs, hrhs, mul_zero, mul_zero]

/-- Natural-indexed shifted central $q$-binomial sum congruence modulo $\Phi_n(q)$ for odd $n$ and
$0 \le j \le n - 1$:
$\sum_{k = 0}^{n - j - 1} q^{-k(k + 1 + j)} \binom{2k + j}{k}_q \equiv
(-1)^j \left(\frac{n - j}{3}\right) q^{(n - j - 1)(n - j - 2)/6} \pmod{\Phi_n(q)}$
in `LaurentPolynomial ℤ`. -/
theorem thm7_sum_shifted_central_qBinom_nat {n j : ℕ} (hn : Odd n) (hjn : j ≤ n - 1) :
    (Polynomial.cyclotomic n ℤ).toLaurent ∣
      (∑ k ∈ Finset.range (n - j),
        LaurentPolynomial.T (-((k : ℤ) * ((k : ℤ) + 1 + (j : ℤ)))) *
          qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) (2 * k + j) k) -
      ((-1 : LaurentPolynomial ℤ) ^ j *
        (legendreSym 3 ((n : ℤ) - (j : ℤ)) : LaurentPolynomial ℤ) *
        LaurentPolynomial.T ((((n : ℤ) - (j : ℤ) - 1) * ((n : ℤ) - (j : ℤ) - 2)) / 6)) := by
  have hn1 : 1 ≤ n := by obtain ⟨d, rfl⟩ := hn; omega
  refine cyclotomic_toLaurent_int_dvd_of_laurentEval_eq_zero hn1 fun {K} _ _ ζ hζ ↦ ?_
  rw [map_sub, sub_eq_zero, map_sum]
  let m : ℕ := n - 1 - j
  rw [show n - j = m + 1 by omega]
  have hsum :
      (∑ k ∈ Finset.range (m + 1),
          (TauCeti.laurentEval (R := ℤ) ζ)
            (LaurentPolynomial.T (-((k : ℤ) * ((k : ℤ) + 1 + (j : ℤ)))) *
              qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) (2 * k + j) k)) =
        ∑ k ∈ Finset.range (m + 1),
          (-1 : K) ^ k * (ζ : K) ^ (k * (k - 1) / 2) * qBinom (ζ : K) (m - k) k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [map_mul, TauCeti.laurentEval_T, laurentEval_qBinom_T_one,
      thm7_term_isPrimitiveRoot hζ hn1 hjn (by omega)]
  rw [hsum, lem2_ekhad_zeilberger (ζ : K) m]
  have hsign : (-1 : K) ^ m = (-1 : K) ^ j := by
    obtain ⟨d, hd⟩ := hn
    have heven : Even (m + j) := ⟨d, by omega⟩
    have hprod : (-1 : K) ^ m * (-1 : K) ^ j = 1 := by
      rw [← pow_add]; exact heven.neg_one_pow
    calc
      (-1 : K) ^ m = ((-1 : K) ^ m * (-1 : K) ^ j) * (-1 : K) ^ j := by
        rw [mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
      _ = (-1 : K) ^ j := by rw [hprod, one_mul]
  have hexp :
      ((((n : ℤ) - (j : ℤ) - 1) * ((n : ℤ) - (j : ℤ) - 2)) / 6) =
        ((m * (m - 1) / 6 : ℕ) : ℤ) := by
    rw [show (n : ℤ) - (j : ℤ) - 1 = (m : ℤ) by omega,
      show (n : ℤ) - (j : ℤ) - 2 = (m : ℤ) - 1 by omega, int_mul_pred_ediv_six]
  simp only [map_mul, map_pow, map_neg, map_one, map_intCast, TauCeti.laurentEval_T]
  rw [hsign, show ((m : ℤ) + 1) = (n : ℤ) - (j : ℤ) by omega, hexp, zpow_natCast,
    Units.val_pow_eq_pow_val]

/-- Shifted central $q$-binomial sum congruence modulo $\Phi_n(q)$: for any positive odd integer
$n$ and integer $j$ with $0 \le j \le n - 1$,
$\sum_{k = 0}^{n - j - 1} q^{-k(k + 1 + j)} \binom{2k + j}{k}_q \equiv
(-1)^j \left(\frac{n - j}{3}\right) q^{(n - j - 1)(n - j - 2)/6} \pmod{\Phi_n(q)}$
in `LaurentPolynomial ℤ`. -/
theorem thm7_sum_shifted_central_qBinom {n : ℕ} {j : ℤ} (hn : Odd n)
    (hj0 : 0 ≤ j) (hjn : j ≤ (n : ℤ) - 1) :
    (Polynomial.cyclotomic n ℤ).toLaurent ∣
      (∑ k ∈ Finset.range (n - j.toNat),
        LaurentPolynomial.T (-((k : ℤ) * ((k : ℤ) + 1 + j))) *
          qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) (2 * k + j.toNat) k) -
      ((-1 : LaurentPolynomial ℤ) ^ j.toNat *
        (legendreSym 3 ((n : ℤ) - j) : LaurentPolynomial ℤ) *
        LaurentPolynomial.T ((((n : ℤ) - j - 1) * ((n : ℤ) - j - 2)) / 6)) := by
  have hj_cast : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj0
  simpa only [hj_cast] using thm7_sum_shifted_central_qBinom_nat hn (j := j.toNat) (by omega)

/-- Commutative-ring form of the shifted central $q$-binomial sum congruence modulo $\Phi_n(q)$
in `LaurentPolynomial R` for any odd $n$ and integer $0 \le j \le n - 1$. -/
theorem thm7_sum_shifted_central_qBinom_ring (R : Type*) [CommRing R] {n : ℕ} {j : ℤ}
    (hn : Odd n) (hj0 : 0 ≤ j) (hjn : j ≤ (n : ℤ) - 1) :
    (Polynomial.cyclotomic n R).toLaurent ∣
      (∑ k ∈ Finset.range (n - j.toNat),
        LaurentPolynomial.T (-((k : ℤ) * ((k : ℤ) + 1 + j))) *
          qBinom (LaurentPolynomial.T 1 : LaurentPolynomial R) (2 * k + j.toNat) k) -
      ((-1 : LaurentPolynomial R) ^ j.toNat *
        (legendreSym 3 ((n : ℤ) - j) : LaurentPolynomial R) *
        LaurentPolynomial.T ((((n : ℤ) - j - 1) * ((n : ℤ) - j - 2)) / 6)) := by
  simpa only [map_sub, map_sum, map_mul, map_pow, map_neg, map_one, map_intCast,
    mapRingHom_T, mapRingHom_qBinom_T_one] using
      cyclotomic_toLaurent_dvd_of_int R (thm7_sum_shifted_central_qBinom hn hj0 hjn)

/-- Half-range shifted central $q$-binomial sum congruence modulo $\Phi_n(q)$ for odd $n$ and
$0 \le j \le n - 1$, summing over $0 \le k \le \lfloor (n - 1 - j) / 2 \rfloor$. -/
theorem thm7_sum_half_range_shifted_central_qBinom {n j : ℕ} (hn : Odd n) (hjn : j ≤ n - 1) :
    (Polynomial.cyclotomic n ℤ).toLaurent ∣
      (∑ k ∈ Finset.range ((n - 1 - j) / 2 + 1),
        LaurentPolynomial.T (-((k : ℤ) * ((k : ℤ) + 1 + (j : ℤ)))) *
          qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) (2 * k + j) k) -
      ((-1 : LaurentPolynomial ℤ) ^ j *
        (legendreSym 3 ((n : ℤ) - (j : ℤ)) : LaurentPolynomial ℤ) *
        LaurentPolynomial.T ((((n : ℤ) - (j : ℤ) - 1) * ((n : ℤ) - (j : ℤ) - 2)) / 6)) := by
  have hn1 : 1 ≤ n := by obtain ⟨d, rfl⟩ := hn; omega
  let f : ℕ → LaurentPolynomial ℤ := fun k ↦
    LaurentPolynomial.T (-((k : ℤ) * ((k : ℤ) + 1 + (j : ℤ)))) *
      qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) (2 * k + j) k
  let rhs : LaurentPolynomial ℤ :=
    (-1 : LaurentPolynomial ℤ) ^ j *
      (legendreSym 3 ((n : ℤ) - (j : ℤ)) : LaurentPolynomial ℤ) *
      LaurentPolynomial.T ((((n : ℤ) - (j : ℤ) - 1) * ((n : ℤ) - (j : ℤ) - 2)) / 6)
  let half : ℕ := (n - 1 - j) / 2 + 1
  have hfull : (Polynomial.cyclotomic n ℤ).toLaurent ∣
      (∑ k ∈ Finset.range half, f k + ∑ x ∈ Finset.range (n - j - half), f (half + x)) - rhs := by
    have hf : (Polynomial.cyclotomic n ℤ).toLaurent ∣ (∑ k ∈ Finset.range (n - j), f k) - rhs :=
      thm7_sum_shifted_central_qBinom_nat hn hjn
    rwa [show n - j = half + (n - j - half) by omega, Finset.sum_range_add] at hf
  have htail : (Polynomial.cyclotomic n ℤ).toLaurent ∣
      ∑ x ∈ Finset.range (n - j - half), f (half + x) := by
    refine Finset.dvd_sum fun x hx ↦ dvd_mul_of_dvd_right ?_ _
    rw [Finset.mem_range] at hx
    exact cyclotomic_toLaurent_dvd_qBinom_two_mul_add_of_gt_half ℤ hn1 (by omega) (by omega)
  have hdiff := dvd_sub hfull htail
  rwa [sub_right_comm, add_sub_cancel_right] at hdiff

/-- Central $q$-binomial sum congruence modulo $\Phi_n(q)$ ($q$-analogue of the Sun–Tauraso
congruence): for any positive odd integer $n$,
$\sum_{k = 0}^{n - 1} q^{-k(k + 1)} \binom{2k}{k}_q \equiv
\left(\frac{n}{3}\right) q^{(n - 1)(n - 2)/6} \pmod{\Phi_n(q)}$ in `LaurentPolynomial ℤ`. -/
theorem eq22_sum_central_qBinom {n : ℕ} (hn : Odd n) :
    (Polynomial.cyclotomic n ℤ).toLaurent ∣
      (∑ k ∈ Finset.range n,
        LaurentPolynomial.T (-((k : ℤ) * ((k : ℤ) + 1))) *
          qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) (2 * k) k) -
      (legendreSym 3 (n : ℤ) : LaurentPolynomial ℤ) *
        LaurentPolynomial.T ((((n : ℤ) - 1) * ((n : ℤ) - 2)) / 6) := by
  have hn1 : 1 ≤ n := by obtain ⟨d, rfl⟩ := hn; omega
  simpa using thm7_sum_shifted_central_qBinom (j := 0) hn le_rfl (by omega)

/-- Commutative-ring form of the central $q$-binomial sum congruence modulo $\Phi_n(q)$ in
`LaurentPolynomial R` for any positive odd integer $n$. -/
theorem eq22_sum_central_qBinom_ring (R : Type*) [CommRing R] {n : ℕ} (hn : Odd n) :
    (Polynomial.cyclotomic n R).toLaurent ∣
      (∑ k ∈ Finset.range n,
        LaurentPolynomial.T (-((k : ℤ) * ((k : ℤ) + 1))) *
          qBinom (LaurentPolynomial.T 1 : LaurentPolynomial R) (2 * k) k) -
      (legendreSym 3 (n : ℤ) : LaurentPolynomial R) *
        LaurentPolynomial.T ((((n : ℤ) - 1) * ((n : ℤ) - 2)) / 6) := by
  simpa only [map_sub, map_sum, map_mul, map_intCast, mapRingHom_T,
    mapRingHom_qBinom_T_one] using
      cyclotomic_toLaurent_dvd_of_int R (eq22_sum_central_qBinom hn)

end ShiftedCentralSums

section ShiftedQBinomReductions

/-- Cyclotomic reduction $\binom{a n - 1}{k}_q \equiv (-1)^k q^{-k(k + 1)/2} \pmod{\Phi_n(q)}$
in `LaurentPolynomial ℤ` for $a \ge 1$, $n \ge 1$, and $0 \le k \le n - 1$. -/
theorem eq23_qBinom_mul_sub_one_mod_cyclotomic {a n k : ℕ}
    (ha : 1 ≤ a) (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    (Polynomial.cyclotomic n ℤ).toLaurent ∣
      qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) (a * n - 1) k -
        (-1 : LaurentPolynomial ℤ) ^ k *
          LaurentPolynomial.T (-(((k : ℤ) * ((k : ℤ) + 1)) / 2)) := by
  refine cyclotomic_toLaurent_int_dvd_of_laurentEval_eq_zero hn fun {K} _ _ ζ hζ ↦ ?_
  rw [map_sub, sub_eq_zero, laurentEval_qBinom_T_one, map_mul, map_pow, map_neg, map_one,
    TauCeti.laurentEval_T]
  have hdecomp : a * n - 1 = (a - 1) * n + (n - 1) := by
    have hmul : (a - 1) * n + n = a * n := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n ha)]
    omega
  rw [hdecomp, show k = 0 * n + k by simp,
    qBinom_isPrimitiveRoot_add_mul hn hζ (a - 1) 0 (by omega) (by omega)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, zero_mul, zero_add]
  have hrefl := qBinom_isPrimitiveRoot_sub_one_sub hζ hn (r := 0) (s := k) (by omega)
  simp only [Nat.sub_zero, zero_add, Nat.cast_zero, mul_zero, qBinom_self, mul_one] at hrefl
  rw [hrefl, show ((k : ℤ) + 1) * (k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) by ring]

/-- Commutative-ring form of $\binom{a n - 1}{k}_q \equiv (-1)^k q^{-k(k + 1)/2} \pmod{\Phi_n(q)}$
in `LaurentPolynomial R` for $a \ge 1$, $n \ge 1$, and $0 \le k \le n - 1$. -/
theorem eq23_qBinom_mul_sub_one_mod_cyclotomic_ring (R : Type*) [CommRing R] {a n k : ℕ}
    (ha : 1 ≤ a) (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    (Polynomial.cyclotomic n R).toLaurent ∣
      qBinom (LaurentPolynomial.T 1 : LaurentPolynomial R) (a * n - 1) k -
        (-1 : LaurentPolynomial R) ^ k *
          LaurentPolynomial.T (-(((k : ℤ) * ((k : ℤ) + 1)) / 2)) := by
  simpa only [map_sub, map_mul, map_pow, map_neg, map_one, mapRingHom_T,
    mapRingHom_qBinom_T_one] using
      cyclotomic_toLaurent_dvd_of_int R (eq23_qBinom_mul_sub_one_mod_cyclotomic ha hn hk)

/-- Full-subrange cyclotomic reduction for $\binom{a n - k - 1}{b n - n + k + j}_q$ modulo
$\Phi_n(q)$ over $0 \le k \le n - 1 - j$ (covering $k = 0$, the active half-range
$1 \le k \le \lfloor (n - 1 - j)/2 \rfloor$, and the vanishing upper half
$\lfloor (n - 1 - j)/2 \rfloor + 1 \le k \le n - 1 - j$). -/
theorem qBinom_shifted_mod_cyclotomic_of_le_sub {a b n k j : ℕ}
    (hb : 1 ≤ b) (hba : b ≤ a) (hn : 1 ≤ n) (hj : j ≤ n - 1) (hk : k ≤ n - 1 - j) :
    (Polynomial.cyclotomic n ℤ).toLaurent ∣
      qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
        (a * n - k - 1) (b * n - n + k + j) -
        (Nat.choose (a - 1) (b - 1) : LaurentPolynomial ℤ) *
          (-1 : LaurentPolynomial ℤ) ^ (k + j) *
          LaurentPolynomial.T
            (-(((3 * (k : ℤ) + (j : ℤ) + 1) * ((k : ℤ) + (j : ℤ))) / 2)) *
          qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) (2 * k + j) k := by
  refine cyclotomic_toLaurent_int_dvd_of_laurentEval_eq_zero hn fun {K} _ _ ζ hζ ↦ ?_
  rw [map_sub, sub_eq_zero, laurentEval_qBinom_T_one, map_mul, map_mul, map_mul, map_natCast,
    map_pow, map_neg, map_one, TauCeti.laurentEval_T, laurentEval_qBinom_T_one]
  have htop : a * n - k - 1 = (a - 1) * n + (n - 1 - k) := by
    have hmul : (a - 1) * n + n = a * n := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n (le_trans hb hba))]
    omega
  have hbot : b * n - n + k + j = (b - 1) * n + (k + j) := by
    have hmul : (b - 1) * n = b * n - n := by rw [Nat.sub_mul, one_mul]
    omega
  rw [htop, hbot, qBinom_isPrimitiveRoot_add_mul hn hζ (a - 1) (b - 1) (by omega) (by omega)]
  rcases le_or_gt (2 * k + j) (n - 1) with h2k | h2k
  · have hrefl := qBinom_isPrimitiveRoot_sub_one_sub hζ hn (r := k) (s := k + j) (by omega)
    have hsymm : qBinom (ζ : K) (2 * k + j) (k + j) = qBinom (ζ : K) (2 * k + j) k := by
      simpa [show 2 * k + j - k = k + j by omega] using
        (qBinom_sub_self (ζ : K) (n := 2 * k + j) (k := k) (by omega))
    rw [show k + (k + j) = 2 * k + j by omega, hsymm, Nat.cast_add,
      show (2 * (k : ℤ) + ((k : ℤ) + (j : ℤ)) + 1) * ((k : ℤ) + (j : ℤ)) =
        (3 * (k : ℤ) + (j : ℤ) + 1) * ((k : ℤ) + (j : ℤ)) by ring] at hrefl
    rw [hrefl]; ring
  · have hlhs : qBinom (ζ : K) (n - 1 - k) (k + j) = 0 :=
      qBinom_eq_zero_of_lt (ζ : K) (by omega)
    have hrhs : qBinom (ζ : K) (2 * k + j) k = 0 := by
      have haeval := (cyclotomic_int_dvd_iff_aeval_zeta hn hζ _).mp
        (cyclotomic_dvd_polyQBinom_two_mul_add_of_gt_half ℤ hn (by omega) hk)
      simpa only [aeval_polyQBinom] using haeval
    rw [hlhs, hrhs, mul_zero, mul_zero]

/-- Two-parameter shifted $q$-binomial congruence modulo $\Phi_n(q)$: for $1 \le b \le a$,
$n \ge 1$, $0 \le j \le n - 1$, and $1 \le k \le \lfloor (n - 1 - j)/2 \rfloor$,
$\binom{a n - k - 1}{b n - n + k + j}_q \equiv \binom{a - 1}{b - 1} (-1)^{k + j}
q^{-(3k + j + 1)(k + j)/2} \binom{2k + j}{k}_q \pmod{\Phi_n(q)}$ in `LaurentPolynomial ℤ`. -/
theorem eq24_qBinom_shifted_mod_cyclotomic {a b n k j : ℕ} (hb : 1 ≤ b) (hba : b ≤ a)
    (hn : 1 ≤ n) (hj : j ≤ n - 1) (hk1 : 1 ≤ k) (hk : k ≤ (n - 1 - j) / 2) :
    (Polynomial.cyclotomic n ℤ).toLaurent ∣
      qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) (a * n - k - 1) (b * n - n + k + j) -
        (Nat.choose (a - 1) (b - 1) : LaurentPolynomial ℤ) * (-1 : LaurentPolynomial ℤ) ^ (k + j) *
          LaurentPolynomial.T (-(((3 * (k : ℤ) + (j : ℤ) + 1) * ((k : ℤ) + (j : ℤ))) / 2)) *
          qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) (2 * k + j) k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk1
  exact qBinom_shifted_mod_cyclotomic_of_le_sub hb hba hn hj (by omega)

/-- Shifted $q$-binomial congruence modulo $\Phi_n(q)$ at $b = a$: for $a \ge 1$, $n \ge 1$,
$0 \le j \le n - 1$, and $1 \le k \le \lfloor (n - 1 - j)/2 \rfloor$,
$\binom{a n - k - 1}{a n - n + k + j}_q \equiv (-1)^{k + j} q^{-(3k + j + 1)(k + j)/2}
\binom{2k + j}{k}_q \pmod{\Phi_n(q)}$ in `LaurentPolynomial ℤ`. -/
theorem eq24_qBinom_an_sub_n_mod_cyclotomic {a n k j : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n)
    (hj : j ≤ n - 1) (hk1 : 1 ≤ k) (hk : k ≤ (n - 1 - j) / 2) :
    (Polynomial.cyclotomic n ℤ).toLaurent ∣
      qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) (a * n - k - 1) (a * n - n + k + j) -
        (-1 : LaurentPolynomial ℤ) ^ (k + j) *
          LaurentPolynomial.T (-(((3 * (k : ℤ) + (j : ℤ) + 1) * ((k : ℤ) + (j : ℤ))) / 2)) *
          qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) (2 * k + j) k := by
  simpa only [Nat.choose_self, Nat.cast_one, one_mul] using
    eq24_qBinom_shifted_mod_cyclotomic ha le_rfl hn hj hk1 hk

/-- Shifted $q$-binomial congruence modulo $\Phi_n(q)$ at $b = a - 1$: for $a \ge 2$, $n \ge 1$,
$0 \le j \le n - 1$, and $0 \le k \le n - 1 - j$,
$\binom{a n - k - 1}{a n - 2 n + k + j}_q \equiv (a - 1) (-1)^{k + j}
q^{-(3k + j + 1)(k + j)/2} \binom{2k + j}{k}_q \pmod{\Phi_n(q)}$ in `LaurentPolynomial ℤ`. -/
theorem eq24_qBinom_an_sub_two_n_mod_cyclotomic {a n k j : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n)
    (hj : j ≤ n - 1) (hk : k ≤ n - 1 - j) :
    (Polynomial.cyclotomic n ℤ).toLaurent ∣
      qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
          (a * n - k - 1) (a * n - 2 * n + k + j) -
        (((a : ℤ) - 1 : ℤ) : LaurentPolynomial ℤ) * (-1 : LaurentPolynomial ℤ) ^ (k + j) *
          LaurentPolynomial.T (-(((3 * (k : ℤ) + (j : ℤ) + 1) * ((k : ℤ) + (j : ℤ))) / 2)) *
          qBinom (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) (2 * k + j) k := by
  have hdvd :=
    qBinom_shifted_mod_cyclotomic_of_le_sub (a := a) (b := a - 1) (by omega) (by omega) hn hj hk
  have hsub : (a - 1) * n - n = a * n - 2 * n := by
    rw [Nat.sub_mul, one_mul, Nat.sub_sub, ← two_mul]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hchoose : (Nat.choose (2 + d - 1) (2 + d - 1 - 1) : LaurentPolynomial ℤ) =
      ((((2 + d : ℕ) : ℤ) - 1 : ℤ) : LaurentPolynomial ℤ) := by
    rw [show 2 + d - 1 = d + 1 by omega, show d + 1 - 1 = d by omega, Nat.choose_succ_self_right]
    push_cast; ring
  simpa only [hsub, hchoose] using hdvd

end ShiftedQBinomReductions

end Papers.arxiv_2202_09781
