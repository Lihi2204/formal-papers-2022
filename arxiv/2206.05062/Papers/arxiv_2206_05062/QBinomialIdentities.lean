module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Kronenburg, "Distinct Partitions and
   Some q-Binomial Summation Identities", arXiv:2206.05062 (v4),
   https://arxiv.org/abs/2206.05062. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05062.GeneratingFunctions

/-!
# Gaussian $q$-Binomial Summation Identities (`arXiv:2206.05062v4`, Section 4)

Formalizes all Gaussian ($q$-binomial) summation identities from Section 4 (and Section 1,
Equations (1.1)–(1.11)) of M. J. Kronenburg, *Distinct Partitions and Some q-Binomial Summation
Identities* (`arXiv:2206.05062v4`), derived via polynomial coefficient extraction from the
partition summation theorems of Section 3 and the box-shift / staircase-shift bridges of
Sections 2–3.

## Main declarations
- `Papers.«arxiv-2206.05062».sum_qBinom_mul_qBinom_sq_eq_qBinom`:
  quadratic $q$-binomial sum $\sum_{k=0}^{\lfloor n/2 \rfloor} q^{\binom{n-2k}{2}}
  \binom{m+1}{n-2k}_q \binom{m+k}{m}_{q^2} = \binom{m+n}{m}_q$.
- `Papers.«arxiv-2206.05062».sum_neg_one_pow_qBinom_mul_qBinom_sq`:
  alternating quadratic $q$-binomial sum $\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k
  q^{2\binom{k}{2}} \binom{m+n-2k}{m}_q \binom{m+1}{k}_{q^2} = q^{\binom{n}{2}} \binom{m+1}{n}_q$.
- `Papers.«arxiv-2206.05062».sum_neg_one_pow_qBinom_mul_qBinom_cube`:
  cubic $q$-binomial sum with $\cos((2k-n)\pi/3)$ weights.
- `Papers.«arxiv-2206.05062».sum_neg_one_pow_qBinom_mul_qBinom_cube_alt`:
  dual cubic $q$-binomial sum with $\cos((2k-n)\pi/3)$ weights.
- `Papers.«arxiv-2206.05062».sum_qBinom_mul_qBinom_quart`:
  quartic-to-quadratic $q$-binomial identity.
- `Papers.«arxiv-2206.05062».sum_neg_one_pow_qBinom_mul_qBinom_quart`:
  dual quartic-to-quadratic $q$-binomial identity.
- `Papers.«arxiv-2206.05062».sum_neg_one_pow_qBinom_mul_qBinom_eq_delta`:
  alternating $q$-binomial orthogonality $\sum_{k=0}^n (-1)^k q^{\binom{k}{2}}
  \binom{m+n-k}{m}_q \binom{m+1}{k}_q = \delta_{n,0}$.
- `Papers.«arxiv-2206.05062».sum_triangle_neg_one_pow_fst_qBinom`,
  `Papers.«arxiv-2206.05062».sum_triangle_neg_one_pow_snd_qBinom`:
  triangular double-sum cancellation identities with arbitrary weight function $F(k+l)$.
- `Papers.«arxiv-2206.05062».sum_triangle_qBinom_triple_fst`,
  `Papers.«arxiv-2206.05062».sum_triangle_qBinom_triple_snd`,
  `Papers.«arxiv-2206.05062».sum_triangle_qBinom_triple_third`,
  `Papers.«arxiv-2206.05062».sum_triangle_qBinom_triple_fourth`:
  four triple-product $q$-binomial triangular summation identities.

## Source correspondence
- `main.tex` (`arXiv:2206.05062v4`):
  - Theorem 4.1 (`\label{theorem4}`, Eq. (4.1), Eq. (1.2) `\label{result1}`):
    `sum_qBinom_mul_qBinom_sq_eq_qBinom`.
  - Theorem 4.2 (Eq. (4.9), Eq. (1.3) `\label{result2}`):
    `sum_neg_one_pow_qBinom_mul_qBinom_sq`.
  - Theorem 4.3 (Eq. (4.16), Eq. (1.4) `\label{result3}`):
    `sum_neg_one_pow_qBinom_mul_qBinom_cube`.
  - Theorem 4.4 (Eq. (4.22), Eq. (1.5) `\label{result4}`):
    `sum_neg_one_pow_qBinom_mul_qBinom_cube_alt`.
  - Theorem 4.5 (Eq. (4.27), Eq. (1.6) `\label{result5}`):
    `sum_qBinom_mul_qBinom_quart`.
  - Theorem 4.6 (Eq. (4.32), Eq. (1.7) `\label{result6}`):
    `sum_neg_one_pow_qBinom_mul_qBinom_quart`.
  - Theorem 4.7 (`\label{delta}`, Eq. (4.37), Eq. (1.1)):
    `sum_neg_one_pow_qBinom_mul_qBinom_eq_delta`.
  - Theorem 4.8 (Eqs. (4.40)–(4.41)):
    `sum_triangle_neg_one_pow_fst_qBinom`, `sum_triangle_neg_one_pow_snd_qBinom`.
  - Equations (4.42)–(4.45) (`\label{resdbl1}`..`\label{resdbl4}`, Eqs. (1.8)–(1.11)
    `\label{result7}`..`\label{result10}`):
    `sum_triangle_qBinom_triple_fst`, `sum_triangle_qBinom_triple_snd`,
    `sum_triangle_qBinom_triple_third`, `sum_triangle_qBinom_triple_fourth`.
-/

public section

namespace Papers.arxiv_2206_05062

open Finset QAnalogue
open scoped Polynomial

/-! ### Polynomial Coefficient Extraction and Partition Bridges -/

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma coeff_X_pow_mul_ite {R : Type*} [Semiring R] (P : R[X]) (s N : ℕ) :
    (Polynomial.X ^ s * P).coeff N = if s ≤ N then P.coeff (N - s) else 0 := by
  induction s generalizing N with
  | zero => simp
  | succ s ih =>
    cases N with
    | zero =>
      rw [pow_succ', mul_assoc, Polynomial.X_mul]
      simp
    | succ N =>
      rw [pow_succ', mul_assoc, Polynomial.X_mul, Polynomial.coeff_mul_X, ih]
      simp

private lemma coeff_X_pow_mul_qBinom_add (R : Type*) [Semiring R] (N k m : ℕ) :
    (Polynomial.X ^ k * qBinom (Polynomial.X : R[X]) (m + k) m).coeff N =
      (boundedExactPartCount N k (m + 1) : R) := by
  rw [coeff_X_pow_mul_ite]
  split_ifs with hkN
  · rw [qBinom_symm, add_comm m k, ← polyQBinom_def, coeff_polyQBinom_eq_boundedAtMostPartCount,
      boundedAtMostPartCount_eq_boundedExactPartCount_succ, Nat.sub_add_cancel hkN]
  · rw [boundedExactPartCount_eq_zero_of_lt (Nat.lt_of_not_ge hkN), Nat.cast_zero]

private lemma coeff_X_pow_mul_qBinom_succ (R : Type*) [Semiring R] (N k m : ℕ) :
    (Polynomial.X ^ ((k + 1).choose 2) * qBinom (Polynomial.X : R[X]) (m + 1) k).coeff N =
      (boundedExactDistinctPartCount N k (m + 1) : R) := by
  rw [coeff_X_pow_mul_ite, boundedExactDistinctPartCount_eq_boundedExactPartCount]
  have hc2 : k.choose 2 = k * (k - 1) / 2 := Nat.choose_two_right k
  by_cases hkm : k ≤ m + 1
  · split_ifs with hN
    · have hsub_m : m + 1 + 1 - k = (m + 1 - k) + 1 := by omega
      have hsub_N : N - k * (k - 1) / 2 = (N - (k + 1).choose 2) + k := by
        have := choose_two_succ k
        omega
      have hm_eq : m + 1 = k + (m + 1 - k) := by omega
      rw [hsub_N, hsub_m, ← boundedAtMostPartCount_eq_boundedExactPartCount_succ,
        ← coeff_polyQBinom_eq_boundedAtMostPartCount, polyQBinom_def, ← hm_eq]
    · have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp at hN
        · exact hkpos
      have hlt : N - k * (k - 1) / 2 < k := by
        have hsucc2 : (k + 1).choose 2 = k * (k - 1) / 2 + k := by rw [choose_two_succ, hc2]
        have hlt_N : N < k * (k - 1) / 2 + k := by linarith [Nat.lt_of_not_ge hN, hsucc2]
        omega
      rw [boundedExactPartCount_eq_zero_of_lt hlt, Nat.cast_zero]
  · have hm_lt : m + 1 < k := Nat.lt_of_not_ge hkm
    have hk0 : k ≠ 0 := by omega
    have hsub_m : m + 1 + 1 - k = 0 := by omega
    simp [qBinom_eq_zero_of_lt _ hm_lt, hsub_m, boundedExactPartCount_zero_right, hk0]

private lemma coeff_aeval_X_pow {R : Type*} [CommSemiring R] {r : ℕ} (hr : 1 ≤ r)
    (P : R[X]) (d : ℕ) :
    (Polynomial.aeval (Polynomial.X ^ r : R[X]) P).coeff d =
      if r ∣ d then P.coeff (d / r) else 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [map_add, Polynomial.coeff_add, ihP, ihQ]
    split_ifs <;> simp
  | monomial n a =>
    by_cases h1 : d = r * n
    · subst h1
      simp [Polynomial.aeval_monomial, Polynomial.algebraMap_eq, ← pow_mul,
        Nat.mul_div_cancel_left n hr]
    · simp only [Polynomial.aeval_monomial, Polynomial.algebraMap_eq, ← pow_mul,
        Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        Polynomial.coeff_monomial]
      split_ifs with h2
      · obtain ⟨q, rfl⟩ := h2
        rw [Nat.mul_div_cancel_left q hr, Finsupp.single_apply]
        split_ifs with h3
        · subst h3
          exact absurd rfl h1
        · rfl
      · rfl

private lemma sum_Icc_reflect_poly {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → R) :
    ∑ k ∈ Finset.Icc 0 N, f k = ∑ k ∈ Finset.Icc 0 N, f (N - k) := by
  refine Finset.sum_bij (fun k _ ↦ N - k)
    (fun k _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le N k⟩)
    (fun a ha b hb h ↦ by
      have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2; omega)
    (fun k hk ↦ ⟨N - k, Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le N k⟩, by
      have := (Finset.mem_Icc.mp hk).2; omega⟩)
    (fun k hk ↦ by
      have := (Finset.mem_Icc.mp hk).2
      rw [Nat.sub_sub_self this])

private lemma coeff_mul_eq_sum_Icc {R : Type*} [CommSemiring R] (F G : R[X]) (N : ℕ) :
    (F * G).coeff N = ∑ k ∈ Finset.Icc 0 N, F.coeff (N - k) * G.coeff k := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ F.coeff i * G.coeff j) N,
    Finset.range_eq_Ico, Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc,
    sum_Icc_reflect_poly N (fun k ↦ F.coeff k * G.coeff (N - k))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Nat.sub_sub_self (Finset.mem_Icc.mp hk).2]

private lemma coeff_mul_X_pow_mul_qBinom_pow {R : Type*} [CommSemiring R]
    {r : ℕ} (hr : 1 ≤ r) (F : R[X]) (s a b N : ℕ) :
    (F * (Polynomial.X ^ (r * s) * qBinom (Polynomial.X ^ r : R[X]) a b)).coeff N =
      ∑ k ∈ Finset.Icc 0 (N / r),
        F.coeff (N - r * k) * (Polynomial.X ^ s * qBinom (Polynomial.X : R[X]) a b).coeff k := by
  have hq : qBinom (Polynomial.X ^ r : R[X]) a b =
      Polynomial.aeval (Polynomial.X ^ r : R[X]) (qBinom (Polynomial.X : R[X]) a b) := by
    rw [← polyQBinom_def, aeval_polyQBinom]
  rw [hq, coeff_mul_eq_sum_Icc]
  have hterm : ∀ d : ℕ,
      F.coeff (N - d) *
        (Polynomial.X ^ (r * s) *
          Polynomial.aeval (Polynomial.X ^ r : R[X]) (qBinom (Polynomial.X : R[X]) a b)).coeff d =
        if r ∣ d then
          F.coeff (N - d) *
            (Polynomial.X ^ (r * s) *
              Polynomial.aeval (Polynomial.X ^ r : R[X])
                (qBinom (Polynomial.X : R[X]) a b)).coeff d
        else 0 := by
    intro d
    by_cases hrd : r ∣ d
    · simp [hrd]
    · simp only [hrd, ↓reduceIte, coeff_X_pow_mul_ite, coeff_aeval_X_pow hr]
      split_ifs with hrs hdiv
      · obtain ⟨t, ht⟩ := hdiv
        refine absurd ⟨s + t, ?_⟩ hrd
        rw [Nat.mul_add]
        omega
      · simp
      · simp
  conv_lhs =>
    arg 2
    ext d
    rw [hterm d]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun d _ ↦ d / r) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hd.1.2⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    rw [Finset.mem_filter] at hd₁ hd₂
    rw [← Nat.mul_div_cancel' hd₁.2, ← Nat.mul_div_cancel' hd₂.2, heq]
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨r * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩,
      dvd_mul_right r k⟩, Nat.mul_div_cancel_left k hr⟩
    have hmul : r * k ≤ r * (N / r) := Nat.mul_le_mul_left r hk.2
    have hdiv : r * (N / r) ≤ N := Nat.mul_div_le N r
    omega
  · intro d hd
    obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hd).2
    rw [Nat.mul_div_cancel_left k hr]
    congr 1
    rw [coeff_X_pow_mul_ite, coeff_aeval_X_pow hr, coeff_X_pow_mul_ite]
    by_cases hsk : s ≤ k
    · have hrsk : r * s ≤ r * k := Nat.mul_le_mul_left r hsk
      have hsub : r * k - r * s = r * (k - s) := by
        rw [Nat.mul_sub_left_distrib]
      simp only [hrsk, hsk, hsub, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left (k - s) hr]
    · have hrsk : ¬ (r * s ≤ r * k) := fun h ↦ hsk (Nat.le_of_mul_le_mul_left h hr)
      simp only [hrsk, hsk, ↓reduceIte]

private lemma aeval_qBinom_pow {R : Type*} [CommRing R] (q : R) (r a b : ℕ) :
    Polynomial.aeval q (qBinom (Polynomial.X ^ r : ℤ[X]) a b) = qBinom (q ^ r) a b := by
  change (Polynomial.aeval q).toRingHom (qBinom (Polynomial.X ^ r : ℤ[X]) a b) = _
  rw [map_qBinom]
  simp

private lemma aeval_qBinom_X {R : Type*} [CommRing R] (q : R) (a b : ℕ) :
    Polynomial.aeval q (qBinom (Polynomial.X : ℤ[X]) a b) = qBinom q a b := by
  change (Polynomial.aeval q).toRingHom (qBinom (Polynomial.X : ℤ[X]) a b) = _
  rw [map_qBinom]
  simp

private lemma aeval_real_qBinom_pow (q : ℝ) (r a b : ℕ) :
    Polynomial.aeval q (qBinom (Polynomial.X ^ r : ℝ[X]) a b) = qBinom (q ^ r) a b := by
  change (Polynomial.aeval q).toRingHom (qBinom (Polynomial.X ^ r : ℝ[X]) a b) = _
  rw [map_qBinom]
  simp

private lemma aeval_real_qBinom_X (q : ℝ) (a b : ℕ) :
    Polynomial.aeval q (qBinom (Polynomial.X : ℝ[X]) a b) = qBinom q a b := by
  change (Polynomial.aeval q).toRingHom (qBinom (Polynomial.X : ℝ[X]) a b) = _
  rw [map_qBinom]
  simp

/-! ### Section 4 Single-Sum Gaussian $q$-Binomial Identities -/

/-- Quadratic $q$-binomial summation identity over any commutative ring `R`:
$\sum_{k=0}^{\lfloor n/2 \rfloor} q^{\binom{n-2k}{2}} \binom{m+1}{n-2k}_q \binom{m+k}{m}_{q^2}
= \binom{m+n}{m}_q$. -/
theorem sum_qBinom_mul_qBinom_sq_eq_qBinom {R : Type*} [CommRing R] (q : R) (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        q ^ ((n - 2 * k).choose 2) * qBinom q (m + 1) (n - 2 * k) * qBinom (q ^ 2) (m + k) m =
      qBinom q (m + n) m := by
  have hpoly :
      (∑ k ∈ Finset.Icc 0 (n / 2),
          Polynomial.X ^ ((n - 2 * k).choose 2) *
            qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 2 * k) *
            qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + k) m) =
        qBinom (Polynomial.X : ℤ[X]) (m + n) m := by
    apply mul_left_cancel₀ (pow_ne_zero n Polynomial.X_ne_zero)
    ext N
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff, coeff_X_pow_mul_qBinom_add]
    have hterm : ∀ k ∈ Finset.Icc 0 (n / 2),
        (Polynomial.X ^ n * (Polynomial.X ^ ((n - 2 * k).choose 2) *
          qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 2 * k) *
          qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + k) m)).coeff N =
        ∑ j ∈ Finset.Icc 0 (N / 2),
          (boundedExactDistinctPartCount (N - 2 * j) (n - 2 * k) (m + 1) : ℤ) *
            (boundedExactPartCount j k (m + 1) : ℤ) := by
      intro k hk
      have hk2 : 2 * k ≤ n := by rw [Finset.mem_Icc] at hk; omega
      have hexp : n + (n - 2 * k).choose 2 = (n - 2 * k + 1).choose 2 + 2 * k := by
        have := choose_two_succ (n - 2 * k)
        omega
      have hfactor :
          Polynomial.X ^ n * (Polynomial.X ^ ((n - 2 * k).choose 2) *
            qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 2 * k) *
            qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + k) m) =
          (Polynomial.X ^ ((n - 2 * k + 1).choose 2) *
            qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 2 * k)) *
            (Polynomial.X ^ (2 * k) * qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + k) m) := by
        calc
          Polynomial.X ^ n * (Polynomial.X ^ ((n - 2 * k).choose 2) *
              qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 2 * k) *
              qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + k) m)
            = (Polynomial.X ^ (n + (n - 2 * k).choose 2) *
                qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 2 * k)) *
                qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + k) m := by
              rw [pow_add]
              ring
          _ = (Polynomial.X ^ ((n - 2 * k + 1).choose 2) *
                qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 2 * k)) *
                (Polynomial.X ^ (2 * k) * qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + k) m) := by
              rw [hexp, pow_add]
              ring
      rw [hfactor, coeff_mul_X_pow_mul_qBinom_pow (by decide : 1 ≤ 2)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_X_pow_mul_qBinom_succ, coeff_X_pow_mul_qBinom_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    norm_cast
    exact (boundedExactPartCount_eq_sum N n (m + 1)).symm
  have heval := congrArg (Polynomial.aeval q) hpoly
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_X, aeval_qBinom_pow,
    aeval_qBinom_X] at heval
  exact heval

/-- Alternating quadratic $q$-binomial summation identity over any commutative ring `R`:
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k q^{2\binom{k}{2}} \binom{m+n-2k}{m}_q
\binom{m+1}{k}_{q^2} = q^{\binom{n}{2}} \binom{m+1}{n}_q$. -/
theorem sum_neg_one_pow_qBinom_mul_qBinom_sq {R : Type*} [CommRing R] (q : R) (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : R) ^ k * q ^ (2 * k.choose 2) *
          qBinom q (m + n - 2 * k) m * qBinom (q ^ 2) (m + 1) k =
      q ^ (n.choose 2) * qBinom q (m + 1) n := by
  have hpoly :
      (∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℤ[X]) ^ k * Polynomial.X ^ (2 * k.choose 2) *
            qBinom (Polynomial.X : ℤ[X]) (m + n - 2 * k) m *
            qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + 1) k) =
        Polynomial.X ^ (n.choose 2) * qBinom (Polynomial.X : ℤ[X]) (m + 1) n := by
    apply mul_left_cancel₀ (pow_ne_zero n Polynomial.X_ne_zero)
    ext N
    have hrhs_exp : n + n.choose 2 = (n + 1).choose 2 := by
      have := choose_two_succ n
      omega
    have hrhs :
        Polynomial.X ^ n * (Polynomial.X ^ (n.choose 2) * qBinom (Polynomial.X : ℤ[X]) (m + 1) n) =
          Polynomial.X ^ ((n + 1).choose 2) * qBinom (Polynomial.X : ℤ[X]) (m + 1) n := by
      rw [← mul_assoc, ← pow_add, hrhs_exp]
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff, hrhs, coeff_X_pow_mul_qBinom_succ]
    have hterm : ∀ k ∈ Finset.Icc 0 (n / 2),
        (Polynomial.X ^ n * ((-1 : ℤ[X]) ^ k * Polynomial.X ^ (2 * k.choose 2) *
          qBinom (Polynomial.X : ℤ[X]) (m + n - 2 * k) m *
          qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + 1) k)).coeff N =
        ∑ j ∈ Finset.Icc 0 (N / 2),
          (-1 : ℤ) ^ k * (boundedExactPartCount (N - 2 * j) (n - 2 * k) (m + 1) : ℤ) *
            (boundedExactDistinctPartCount j k (m + 1) : ℤ) := by
      intro k hk
      have hk2 : 2 * k ≤ n := by rw [Finset.mem_Icc] at hk; omega
      have hm_sub : m + n - 2 * k = m + (n - 2 * k) := by omega
      have hexp : n + 2 * k.choose 2 = (n - 2 * k) + 2 * (k + 1).choose 2 := by
        have := choose_two_succ k
        omega
      have hfactor :
          Polynomial.X ^ n * ((-1 : ℤ[X]) ^ k * Polynomial.X ^ (2 * k.choose 2) *
            qBinom (Polynomial.X : ℤ[X]) (m + n - 2 * k) m *
            qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + 1) k) =
          Polynomial.C ((-1 : ℤ) ^ k) *
            ((Polynomial.X ^ (n - 2 * k) * qBinom (Polynomial.X : ℤ[X]) (m + (n - 2 * k)) m) *
              (Polynomial.X ^ (2 * (k + 1).choose 2) *
                qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + 1) k)) := by
        calc
          Polynomial.X ^ n * ((-1 : ℤ[X]) ^ k * Polynomial.X ^ (2 * k.choose 2) *
              qBinom (Polynomial.X : ℤ[X]) (m + n - 2 * k) m *
              qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + 1) k)
            = (-1 : ℤ[X]) ^ k * (Polynomial.X ^ (n + 2 * k.choose 2) *
                qBinom (Polynomial.X : ℤ[X]) (m + (n - 2 * k)) m) *
                qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + 1) k := by
              rw [hm_sub, pow_add]
              ring
          _ = Polynomial.C ((-1 : ℤ) ^ k) *
                ((Polynomial.X ^ (n - 2 * k) * qBinom (Polynomial.X : ℤ[X]) (m + (n - 2 * k)) m) *
                  (Polynomial.X ^ (2 * (k + 1).choose 2) *
                    qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + 1) k)) := by
              rw [hexp, pow_add, map_pow, map_neg, map_one]
              ring
      rw [hfactor, Polynomial.coeff_C_mul, coeff_mul_X_pow_mul_qBinom_pow (by decide : 1 ≤ 2),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_X_pow_mul_qBinom_add, coeff_X_pow_mul_qBinom_succ, mul_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    exact (boundedExactDistinctPartCount_eq_sum N n (m + 1)).symm
  have heval := congrArg (Polynomial.aeval q) hpoly
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X,
    aeval_qBinom_pow, aeval_qBinom_X] at heval
  exact heval

/-- Cubic $q$-binomial summation identity over `ℝ` with cosine weights:
$\sum_{k=0}^{\lfloor n/3 \rfloor} (-1)^k q^{\binom{n-3k}{2}} \binom{m+1}{n-3k}_q
\binom{m+k}{m}_{q^3} = \sum_{k=0}^n \cos\left(\frac{2k-n}{3}\pi\right)
\binom{m+n-k}{m}_q \binom{m+k}{m}_q$. -/
theorem sum_neg_one_pow_qBinom_mul_qBinom_cube (q : ℝ) (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 (n / 3),
        (-1 : ℝ) ^ k * q ^ ((n - 3 * k).choose 2) *
          qBinom q (m + 1) (n - 3 * k) * qBinom (q ^ 3) (m + k) m =
      ∑ k ∈ Finset.Icc 0 n,
        Real.cos ((2 * (k : ℝ) - (n : ℝ)) / 3 * Real.pi) *
          qBinom q (m + n - k) m * qBinom q (m + k) m := by
  have hpoly :
      (∑ k ∈ Finset.Icc 0 (n / 3),
          (-1 : ℝ[X]) ^ k * Polynomial.X ^ ((n - 3 * k).choose 2) *
            qBinom (Polynomial.X : ℝ[X]) (m + 1) (n - 3 * k) *
            qBinom (Polynomial.X ^ 3 : ℝ[X]) (m + k) m) =
        ∑ k ∈ Finset.Icc 0 n,
          Polynomial.C (Real.cos ((2 * (k : ℝ) - (n : ℝ)) / 3 * Real.pi)) *
            qBinom (Polynomial.X : ℝ[X]) (m + n - k) m *
            qBinom (Polynomial.X : ℝ[X]) (m + k) m := by
    apply mul_left_cancel₀ (pow_ne_zero n Polynomial.X_ne_zero)
    ext N
    rw [Finset.mul_sum, Finset.mul_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    have hlhs : ∀ k ∈ Finset.Icc 0 (n / 3),
        (Polynomial.X ^ n * ((-1 : ℝ[X]) ^ k * Polynomial.X ^ ((n - 3 * k).choose 2) *
          qBinom (Polynomial.X : ℝ[X]) (m + 1) (n - 3 * k) *
          qBinom (Polynomial.X ^ 3 : ℝ[X]) (m + k) m)).coeff N =
        ∑ j ∈ Finset.Icc 0 (N / 3),
          (-1 : ℝ) ^ k * (boundedExactDistinctPartCount (N - 3 * j) (n - 3 * k) (m + 1) : ℝ) *
            (boundedExactPartCount j k (m + 1) : ℝ) := by
      intro k hk
      have hk3 : 3 * k ≤ n := by rw [Finset.mem_Icc] at hk; omega
      have hexp : n + (n - 3 * k).choose 2 = (n - 3 * k + 1).choose 2 + 3 * k := by
        have := choose_two_succ (n - 3 * k)
        omega
      have hfactor :
          Polynomial.X ^ n * ((-1 : ℝ[X]) ^ k * Polynomial.X ^ ((n - 3 * k).choose 2) *
            qBinom (Polynomial.X : ℝ[X]) (m + 1) (n - 3 * k) *
            qBinom (Polynomial.X ^ 3 : ℝ[X]) (m + k) m) =
          Polynomial.C ((-1 : ℝ) ^ k) *
            ((Polynomial.X ^ ((n - 3 * k + 1).choose 2) *
              qBinom (Polynomial.X : ℝ[X]) (m + 1) (n - 3 * k)) *
              (Polynomial.X ^ (3 * k) * qBinom (Polynomial.X ^ 3 : ℝ[X]) (m + k) m)) := by
        calc
          Polynomial.X ^ n * ((-1 : ℝ[X]) ^ k * Polynomial.X ^ ((n - 3 * k).choose 2) *
              qBinom (Polynomial.X : ℝ[X]) (m + 1) (n - 3 * k) *
              qBinom (Polynomial.X ^ 3 : ℝ[X]) (m + k) m)
            = (-1 : ℝ[X]) ^ k * (Polynomial.X ^ (n + (n - 3 * k).choose 2) *
                qBinom (Polynomial.X : ℝ[X]) (m + 1) (n - 3 * k)) *
                qBinom (Polynomial.X ^ 3 : ℝ[X]) (m + k) m := by
              rw [pow_add]
              ring
          _ = Polynomial.C ((-1 : ℝ) ^ k) *
                ((Polynomial.X ^ ((n - 3 * k + 1).choose 2) *
                  qBinom (Polynomial.X : ℝ[X]) (m + 1) (n - 3 * k)) *
                  (Polynomial.X ^ (3 * k) * qBinom (Polynomial.X ^ 3 : ℝ[X]) (m + k) m)) := by
              rw [hexp, pow_add, map_pow, map_neg, map_one]
              ring
      rw [hfactor, Polynomial.coeff_C_mul, coeff_mul_X_pow_mul_qBinom_pow (by decide : 1 ≤ 3),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_X_pow_mul_qBinom_succ, coeff_X_pow_mul_qBinom_add, mul_assoc]
    have hrhs : ∀ k ∈ Finset.Icc 0 n,
        (Polynomial.X ^ n * (Polynomial.C (Real.cos ((2 * (k : ℝ) - (n : ℝ)) / 3 * Real.pi)) *
          qBinom (Polynomial.X : ℝ[X]) (m + n - k) m *
          qBinom (Polynomial.X : ℝ[X]) (m + k) m)).coeff N =
        ∑ j ∈ Finset.Icc 0 N,
          Real.cos ((2 * (k : ℝ) - (n : ℝ)) / 3 * Real.pi) *
            (boundedExactPartCount (N - j) (n - k) (m + 1) : ℝ) *
            (boundedExactPartCount j k (m + 1) : ℝ) := by
      intro k hk
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hm_sub : m + n - k = m + (n - k) := by omega
      have hX : (Polynomial.X : ℝ[X]) ^ n = Polynomial.X ^ (n - k) * Polynomial.X ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      have hfactor :
          Polynomial.X ^ n * (Polynomial.C (Real.cos ((2 * (k : ℝ) - (n : ℝ)) / 3 * Real.pi)) *
            qBinom (Polynomial.X : ℝ[X]) (m + n - k) m *
            qBinom (Polynomial.X : ℝ[X]) (m + k) m) =
          Polynomial.C (Real.cos ((2 * (k : ℝ) - (n : ℝ)) / 3 * Real.pi)) *
            ((Polynomial.X ^ (n - k) * qBinom (Polynomial.X : ℝ[X]) (m + (n - k)) m) *
              (Polynomial.X ^ k * qBinom (Polynomial.X : ℝ[X]) (m + k) m)) := by
        rw [hm_sub, hX]
        ring
      rw [hfactor, Polynomial.coeff_C_mul, coeff_mul_eq_sum_Icc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_X_pow_mul_qBinom_add, coeff_X_pow_mul_qBinom_add, mul_assoc]
    rw [Finset.sum_congr rfl hlhs, Finset.sum_congr rfl hrhs, Finset.sum_comm,
      Finset.sum_comm (s := Finset.Icc 0 n)]
    exact sum_boundedExactDistinctPartCount_mul_boundedExactPartCount_third N n (m + 1)
  have heval := congrArg (Polynomial.aeval q) hpoly
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_C,
    Polynomial.aeval_X, aeval_real_qBinom_pow, aeval_real_qBinom_X] at heval
  exact heval

/-- Dual cubic $q$-binomial summation identity over `ℝ` with cosine weights:
$\sum_{k=0}^{\lfloor n/3 \rfloor} (-1)^k q^{3\binom{k}{2}} \binom{m+n-3k}{m}_q
\binom{m+1}{k}_{q^3} = \sum_{k=0}^n \cos\left(\frac{2k-n}{3}\pi\right)
q^{\binom{n-k}{2}+\binom{k}{2}} \binom{m+1}{n-k}_q \binom{m+1}{k}_q$. -/
theorem sum_neg_one_pow_qBinom_mul_qBinom_cube_alt (q : ℝ) (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 (n / 3),
        (-1 : ℝ) ^ k * q ^ (3 * k.choose 2) *
          qBinom q (m + n - 3 * k) m * qBinom (q ^ 3) (m + 1) k =
      ∑ k ∈ Finset.Icc 0 n,
        Real.cos ((2 * (k : ℝ) - (n : ℝ)) / 3 * Real.pi) *
          q ^ ((n - k).choose 2 + k.choose 2) *
          qBinom q (m + 1) (n - k) * qBinom q (m + 1) k := by
  have hpoly :
      (∑ k ∈ Finset.Icc 0 (n / 3),
          (-1 : ℝ[X]) ^ k * Polynomial.X ^ (3 * k.choose 2) *
            qBinom (Polynomial.X : ℝ[X]) (m + n - 3 * k) m *
            qBinom (Polynomial.X ^ 3 : ℝ[X]) (m + 1) k) =
        ∑ k ∈ Finset.Icc 0 n,
          Polynomial.C (Real.cos ((2 * (k : ℝ) - (n : ℝ)) / 3 * Real.pi)) *
            Polynomial.X ^ ((n - k).choose 2 + k.choose 2) *
            qBinom (Polynomial.X : ℝ[X]) (m + 1) (n - k) *
            qBinom (Polynomial.X : ℝ[X]) (m + 1) k := by
    apply mul_left_cancel₀ (pow_ne_zero n Polynomial.X_ne_zero)
    ext N
    rw [Finset.mul_sum, Finset.mul_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    have hlhs : ∀ k ∈ Finset.Icc 0 (n / 3),
        (Polynomial.X ^ n * ((-1 : ℝ[X]) ^ k * Polynomial.X ^ (3 * k.choose 2) *
          qBinom (Polynomial.X : ℝ[X]) (m + n - 3 * k) m *
          qBinom (Polynomial.X ^ 3 : ℝ[X]) (m + 1) k)).coeff N =
        ∑ j ∈ Finset.Icc 0 (N / 3),
          (-1 : ℝ) ^ k * (boundedExactPartCount (N - 3 * j) (n - 3 * k) (m + 1) : ℝ) *
            (boundedExactDistinctPartCount j k (m + 1) : ℝ) := by
      intro k hk
      have hk3 : 3 * k ≤ n := by rw [Finset.mem_Icc] at hk; omega
      have hm_sub : m + n - 3 * k = m + (n - 3 * k) := by omega
      have hexp : n + 3 * k.choose 2 = (n - 3 * k) + 3 * (k + 1).choose 2 := by
        have := choose_two_succ k
        omega
      have hfactor :
          Polynomial.X ^ n * ((-1 : ℝ[X]) ^ k * Polynomial.X ^ (3 * k.choose 2) *
            qBinom (Polynomial.X : ℝ[X]) (m + n - 3 * k) m *
            qBinom (Polynomial.X ^ 3 : ℝ[X]) (m + 1) k) =
          Polynomial.C ((-1 : ℝ) ^ k) *
            ((Polynomial.X ^ (n - 3 * k) * qBinom (Polynomial.X : ℝ[X]) (m + (n - 3 * k)) m) *
              (Polynomial.X ^ (3 * (k + 1).choose 2) *
                qBinom (Polynomial.X ^ 3 : ℝ[X]) (m + 1) k)) := by
        calc
          Polynomial.X ^ n * ((-1 : ℝ[X]) ^ k * Polynomial.X ^ (3 * k.choose 2) *
              qBinom (Polynomial.X : ℝ[X]) (m + n - 3 * k) m *
              qBinom (Polynomial.X ^ 3 : ℝ[X]) (m + 1) k)
            = (-1 : ℝ[X]) ^ k * (Polynomial.X ^ (n + 3 * k.choose 2) *
                qBinom (Polynomial.X : ℝ[X]) (m + (n - 3 * k)) m) *
                qBinom (Polynomial.X ^ 3 : ℝ[X]) (m + 1) k := by
              rw [hm_sub, pow_add]
              ring
          _ = Polynomial.C ((-1 : ℝ) ^ k) *
                ((Polynomial.X ^ (n - 3 * k) * qBinom (Polynomial.X : ℝ[X]) (m + (n - 3 * k)) m) *
                  (Polynomial.X ^ (3 * (k + 1).choose 2) *
                    qBinom (Polynomial.X ^ 3 : ℝ[X]) (m + 1) k)) := by
              rw [hexp, pow_add, map_pow, map_neg, map_one]
              ring
      rw [hfactor, Polynomial.coeff_C_mul, coeff_mul_X_pow_mul_qBinom_pow (by decide : 1 ≤ 3),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_X_pow_mul_qBinom_add, coeff_X_pow_mul_qBinom_succ, mul_assoc]
    have hrhs : ∀ k ∈ Finset.Icc 0 n,
        (Polynomial.X ^ n * (Polynomial.C (Real.cos ((2 * (k : ℝ) - (n : ℝ)) / 3 * Real.pi)) *
          Polynomial.X ^ ((n - k).choose 2 + k.choose 2) *
          qBinom (Polynomial.X : ℝ[X]) (m + 1) (n - k) *
          qBinom (Polynomial.X : ℝ[X]) (m + 1) k)).coeff N =
        ∑ j ∈ Finset.Icc 0 N,
          Real.cos ((2 * (k : ℝ) - (n : ℝ)) / 3 * Real.pi) *
            (boundedExactDistinctPartCount (N - j) (n - k) (m + 1) : ℝ) *
            (boundedExactDistinctPartCount j k (m + 1) : ℝ) := by
      intro k hk
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hexp :
          n + ((n - k).choose 2 + k.choose 2) = (n - k + 1).choose 2 + (k + 1).choose 2 := by
        have h1 := choose_two_succ (n - k)
        have h2 := choose_two_succ k
        omega
      have hfactor :
          Polynomial.X ^ n * (Polynomial.C (Real.cos ((2 * (k : ℝ) - (n : ℝ)) / 3 * Real.pi)) *
            Polynomial.X ^ ((n - k).choose 2 + k.choose 2) *
            qBinom (Polynomial.X : ℝ[X]) (m + 1) (n - k) *
            qBinom (Polynomial.X : ℝ[X]) (m + 1) k) =
          Polynomial.C (Real.cos ((2 * (k : ℝ) - (n : ℝ)) / 3 * Real.pi)) *
            ((Polynomial.X ^ ((n - k + 1).choose 2) *
              qBinom (Polynomial.X : ℝ[X]) (m + 1) (n - k)) *
              (Polynomial.X ^ ((k + 1).choose 2) * qBinom (Polynomial.X : ℝ[X]) (m + 1) k)) := by
        calc
          Polynomial.X ^ n * (Polynomial.C (Real.cos ((2 * (k : ℝ) - (n : ℝ)) / 3 * Real.pi)) *
              Polynomial.X ^ ((n - k).choose 2 + k.choose 2) *
              qBinom (Polynomial.X : ℝ[X]) (m + 1) (n - k) *
              qBinom (Polynomial.X : ℝ[X]) (m + 1) k)
            = Polynomial.C (Real.cos ((2 * (k : ℝ) - (n : ℝ)) / 3 * Real.pi)) *
                (Polynomial.X ^ (n + ((n - k).choose 2 + k.choose 2)) *
                  qBinom (Polynomial.X : ℝ[X]) (m + 1) (n - k) *
                  qBinom (Polynomial.X : ℝ[X]) (m + 1) k) := by
              rw [pow_add]
              ring
          _ = Polynomial.C (Real.cos ((2 * (k : ℝ) - (n : ℝ)) / 3 * Real.pi)) *
                ((Polynomial.X ^ ((n - k + 1).choose 2) *
                  qBinom (Polynomial.X : ℝ[X]) (m + 1) (n - k)) *
                  (Polynomial.X ^ ((k + 1).choose 2) *
                    qBinom (Polynomial.X : ℝ[X]) (m + 1) k)) := by
              rw [hexp, pow_add]
              ring
      rw [hfactor, Polynomial.coeff_C_mul, coeff_mul_eq_sum_Icc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_X_pow_mul_qBinom_succ, coeff_X_pow_mul_qBinom_succ, mul_assoc]
    rw [Finset.sum_congr rfl hlhs, Finset.sum_congr rfl hrhs, Finset.sum_comm,
      Finset.sum_comm (s := Finset.Icc 0 n)]
    exact sum_boundedExactPartCount_mul_boundedExactDistinctPartCount_third N n (m + 1)
  have heval := congrArg (Polynomial.aeval q) hpoly
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_C,
    Polynomial.aeval_X, aeval_real_qBinom_pow, aeval_real_qBinom_X] at heval
  exact heval

/-- Quartic-to-quadratic $q$-binomial summation identity over any commutative ring `R`:
$\sum_{k=0}^{\lfloor n/4 \rfloor} q^{\binom{n-4k}{2}} \binom{m+1}{n-4k}_q \binom{m+k}{m}_{q^4}
= \sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \binom{m+n-2k}{m}_q \binom{m+k}{m}_{q^2}$. -/
theorem sum_qBinom_mul_qBinom_quart {R : Type*} [CommRing R] (q : R) (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 (n / 4),
        q ^ ((n - 4 * k).choose 2) * qBinom q (m + 1) (n - 4 * k) * qBinom (q ^ 4) (m + k) m =
      ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : R) ^ k * qBinom q (m + n - 2 * k) m * qBinom (q ^ 2) (m + k) m := by
  have hpoly :
      (∑ k ∈ Finset.Icc 0 (n / 4),
          Polynomial.X ^ ((n - 4 * k).choose 2) *
            qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 4 * k) *
            qBinom (Polynomial.X ^ 4 : ℤ[X]) (m + k) m) =
        ∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℤ[X]) ^ k * qBinom (Polynomial.X : ℤ[X]) (m + n - 2 * k) m *
            qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + k) m := by
    apply mul_left_cancel₀ (pow_ne_zero n Polynomial.X_ne_zero)
    ext N
    rw [Finset.mul_sum, Finset.mul_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    have hlhs : ∀ k ∈ Finset.Icc 0 (n / 4),
        (Polynomial.X ^ n * (Polynomial.X ^ ((n - 4 * k).choose 2) *
          qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 4 * k) *
          qBinom (Polynomial.X ^ 4 : ℤ[X]) (m + k) m)).coeff N =
        ∑ j ∈ Finset.Icc 0 (N / 4),
          (boundedExactDistinctPartCount (N - 4 * j) (n - 4 * k) (m + 1) : ℤ) *
            (boundedExactPartCount j k (m + 1) : ℤ) := by
      intro k hk
      have hk4 : 4 * k ≤ n := by rw [Finset.mem_Icc] at hk; omega
      have hexp : n + (n - 4 * k).choose 2 = (n - 4 * k + 1).choose 2 + 4 * k := by
        have := choose_two_succ (n - 4 * k)
        omega
      have hfactor :
          Polynomial.X ^ n * (Polynomial.X ^ ((n - 4 * k).choose 2) *
            qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 4 * k) *
            qBinom (Polynomial.X ^ 4 : ℤ[X]) (m + k) m) =
          (Polynomial.X ^ ((n - 4 * k + 1).choose 2) *
            qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 4 * k)) *
            (Polynomial.X ^ (4 * k) * qBinom (Polynomial.X ^ 4 : ℤ[X]) (m + k) m) := by
        calc
          Polynomial.X ^ n * (Polynomial.X ^ ((n - 4 * k).choose 2) *
              qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 4 * k) *
              qBinom (Polynomial.X ^ 4 : ℤ[X]) (m + k) m)
            = (Polynomial.X ^ (n + (n - 4 * k).choose 2) *
                qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 4 * k)) *
                qBinom (Polynomial.X ^ 4 : ℤ[X]) (m + k) m := by
              rw [pow_add]
              ring
          _ = (Polynomial.X ^ ((n - 4 * k + 1).choose 2) *
                qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 4 * k)) *
                (Polynomial.X ^ (4 * k) * qBinom (Polynomial.X ^ 4 : ℤ[X]) (m + k) m) := by
              rw [hexp, pow_add]
              ring
      rw [hfactor, coeff_mul_X_pow_mul_qBinom_pow (by decide : 1 ≤ 4)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_X_pow_mul_qBinom_succ, coeff_X_pow_mul_qBinom_add]
    have hrhs : ∀ k ∈ Finset.Icc 0 (n / 2),
        (Polynomial.X ^ n * ((-1 : ℤ[X]) ^ k * qBinom (Polynomial.X : ℤ[X]) (m + n - 2 * k) m *
          qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + k) m)).coeff N =
        ∑ j ∈ Finset.Icc 0 (N / 2),
          (-1 : ℤ) ^ k * (boundedExactPartCount (N - 2 * j) (n - 2 * k) (m + 1) : ℤ) *
            (boundedExactPartCount j k (m + 1) : ℤ) := by
      intro k hk
      have hk2 : 2 * k ≤ n := by rw [Finset.mem_Icc] at hk; omega
      have hm_sub : m + n - 2 * k = m + (n - 2 * k) := by omega
      have hX :
          (Polynomial.X : ℤ[X]) ^ n = Polynomial.X ^ (n - 2 * k) * Polynomial.X ^ (2 * k) := by
        rw [← pow_add, Nat.sub_add_cancel hk2]
      have hfactor :
          Polynomial.X ^ n * ((-1 : ℤ[X]) ^ k * qBinom (Polynomial.X : ℤ[X]) (m + n - 2 * k) m *
            qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + k) m) =
          Polynomial.C ((-1 : ℤ) ^ k) *
            ((Polynomial.X ^ (n - 2 * k) * qBinom (Polynomial.X : ℤ[X]) (m + (n - 2 * k)) m) *
              (Polynomial.X ^ (2 * k) * qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + k) m)) := by
        rw [hm_sub, hX, map_pow, map_neg, map_one]
        ring
      rw [hfactor, Polynomial.coeff_C_mul, coeff_mul_X_pow_mul_qBinom_pow (by decide : 1 ≤ 2),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_X_pow_mul_qBinom_add, coeff_X_pow_mul_qBinom_add, mul_assoc]
    rw [Finset.sum_congr rfl hlhs, Finset.sum_congr rfl hrhs, Finset.sum_comm,
      Finset.sum_comm (s := Finset.Icc 0 (n / 2))]
    exact sum_boundedExactDistinctPartCount_mul_boundedExactPartCount_fourth N n (m + 1)
  have heval := congrArg (Polynomial.aeval q) hpoly
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X,
    aeval_qBinom_pow, aeval_qBinom_X] at heval
  exact heval

/-- Dual quartic-to-quadratic $q$-binomial summation identity over any commutative ring `R`:
$\sum_{k=0}^{\lfloor n/4 \rfloor} (-1)^k q^{4\binom{k}{2}} \binom{m+n-4k}{m}_q
\binom{m+1}{k}_{q^4} = \sum_{k=0}^{\lfloor n/2 \rfloor} q^{\binom{n-2k}{2}+2\binom{k}{2}}
\binom{m+1}{n-2k}_q \binom{m+1}{k}_{q^2}$. -/
theorem sum_neg_one_pow_qBinom_mul_qBinom_quart {R : Type*} [CommRing R] (q : R) (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 (n / 4),
        (-1 : R) ^ k * q ^ (4 * k.choose 2) *
          qBinom q (m + n - 4 * k) m * qBinom (q ^ 4) (m + 1) k =
      ∑ k ∈ Finset.Icc 0 (n / 2),
        q ^ ((n - 2 * k).choose 2 + 2 * k.choose 2) *
          qBinom q (m + 1) (n - 2 * k) * qBinom (q ^ 2) (m + 1) k := by
  have hpoly :
      (∑ k ∈ Finset.Icc 0 (n / 4),
          (-1 : ℤ[X]) ^ k * Polynomial.X ^ (4 * k.choose 2) *
            qBinom (Polynomial.X : ℤ[X]) (m + n - 4 * k) m *
            qBinom (Polynomial.X ^ 4 : ℤ[X]) (m + 1) k) =
        ∑ k ∈ Finset.Icc 0 (n / 2),
          Polynomial.X ^ ((n - 2 * k).choose 2 + 2 * k.choose 2) *
            qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 2 * k) *
            qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + 1) k := by
    apply mul_left_cancel₀ (pow_ne_zero n Polynomial.X_ne_zero)
    ext N
    rw [Finset.mul_sum, Finset.mul_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    have hlhs : ∀ k ∈ Finset.Icc 0 (n / 4),
        (Polynomial.X ^ n * ((-1 : ℤ[X]) ^ k * Polynomial.X ^ (4 * k.choose 2) *
          qBinom (Polynomial.X : ℤ[X]) (m + n - 4 * k) m *
          qBinom (Polynomial.X ^ 4 : ℤ[X]) (m + 1) k)).coeff N =
        ∑ j ∈ Finset.Icc 0 (N / 4),
          (-1 : ℤ) ^ k * (boundedExactPartCount (N - 4 * j) (n - 4 * k) (m + 1) : ℤ) *
            (boundedExactDistinctPartCount j k (m + 1) : ℤ) := by
      intro k hk
      have hk4 : 4 * k ≤ n := by rw [Finset.mem_Icc] at hk; omega
      have hm_sub : m + n - 4 * k = m + (n - 4 * k) := by omega
      have hexp : n + 4 * k.choose 2 = (n - 4 * k) + 4 * (k + 1).choose 2 := by
        have := choose_two_succ k
        omega
      have hfactor :
          Polynomial.X ^ n * ((-1 : ℤ[X]) ^ k * Polynomial.X ^ (4 * k.choose 2) *
            qBinom (Polynomial.X : ℤ[X]) (m + n - 4 * k) m *
            qBinom (Polynomial.X ^ 4 : ℤ[X]) (m + 1) k) =
          Polynomial.C ((-1 : ℤ) ^ k) *
            ((Polynomial.X ^ (n - 4 * k) * qBinom (Polynomial.X : ℤ[X]) (m + (n - 4 * k)) m) *
              (Polynomial.X ^ (4 * (k + 1).choose 2) *
                qBinom (Polynomial.X ^ 4 : ℤ[X]) (m + 1) k)) := by
        calc
          Polynomial.X ^ n * ((-1 : ℤ[X]) ^ k * Polynomial.X ^ (4 * k.choose 2) *
              qBinom (Polynomial.X : ℤ[X]) (m + n - 4 * k) m *
              qBinom (Polynomial.X ^ 4 : ℤ[X]) (m + 1) k)
            = (-1 : ℤ[X]) ^ k * (Polynomial.X ^ (n + 4 * k.choose 2) *
                qBinom (Polynomial.X : ℤ[X]) (m + (n - 4 * k)) m) *
                qBinom (Polynomial.X ^ 4 : ℤ[X]) (m + 1) k := by
              rw [hm_sub, pow_add]
              ring
          _ = Polynomial.C ((-1 : ℤ) ^ k) *
                ((Polynomial.X ^ (n - 4 * k) * qBinom (Polynomial.X : ℤ[X]) (m + (n - 4 * k)) m) *
                  (Polynomial.X ^ (4 * (k + 1).choose 2) *
                    qBinom (Polynomial.X ^ 4 : ℤ[X]) (m + 1) k)) := by
              rw [hexp, pow_add, map_pow, map_neg, map_one]
              ring
      rw [hfactor, Polynomial.coeff_C_mul, coeff_mul_X_pow_mul_qBinom_pow (by decide : 1 ≤ 4),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_X_pow_mul_qBinom_add, coeff_X_pow_mul_qBinom_succ, mul_assoc]
    have hrhs : ∀ k ∈ Finset.Icc 0 (n / 2),
        (Polynomial.X ^ n * (Polynomial.X ^ ((n - 2 * k).choose 2 + 2 * k.choose 2) *
          qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 2 * k) *
          qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + 1) k)).coeff N =
        ∑ j ∈ Finset.Icc 0 (N / 2),
          (boundedExactDistinctPartCount (N - 2 * j) (n - 2 * k) (m + 1) : ℤ) *
            (boundedExactDistinctPartCount j k (m + 1) : ℤ) := by
      intro k hk
      have hk2 : 2 * k ≤ n := by rw [Finset.mem_Icc] at hk; omega
      have hexp :
          n + ((n - 2 * k).choose 2 + 2 * k.choose 2) =
            (n - 2 * k + 1).choose 2 + 2 * (k + 1).choose 2 := by
        have h1 := choose_two_succ (n - 2 * k)
        have h2 := choose_two_succ k
        omega
      have hfactor :
          Polynomial.X ^ n * (Polynomial.X ^ ((n - 2 * k).choose 2 + 2 * k.choose 2) *
            qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 2 * k) *
            qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + 1) k) =
          (Polynomial.X ^ ((n - 2 * k + 1).choose 2) *
            qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 2 * k)) *
            (Polynomial.X ^ (2 * (k + 1).choose 2) *
              qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + 1) k) := by
        calc
          Polynomial.X ^ n * (Polynomial.X ^ ((n - 2 * k).choose 2 + 2 * k.choose 2) *
              qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 2 * k) *
              qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + 1) k)
            = (Polynomial.X ^ (n + ((n - 2 * k).choose 2 + 2 * k.choose 2)) *
                qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 2 * k)) *
                qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + 1) k := by
              rw [pow_add]
              ring
          _ = (Polynomial.X ^ ((n - 2 * k + 1).choose 2) *
                qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - 2 * k)) *
                (Polynomial.X ^ (2 * (k + 1).choose 2) *
                  qBinom (Polynomial.X ^ 2 : ℤ[X]) (m + 1) k) := by
              rw [hexp, pow_add]
              ring
      rw [hfactor, coeff_mul_X_pow_mul_qBinom_pow (by decide : 1 ≤ 2)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_X_pow_mul_qBinom_succ, coeff_X_pow_mul_qBinom_succ]
    rw [Finset.sum_congr rfl hlhs, Finset.sum_congr rfl hrhs, Finset.sum_comm,
      Finset.sum_comm (s := Finset.Icc 0 (n / 2))]
    exact sum_boundedExactPartCount_mul_boundedExactDistinctPartCount_fourth N n (m + 1)
  have heval := congrArg (Polynomial.aeval q) hpoly
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X,
    aeval_qBinom_pow, aeval_qBinom_X] at heval
  exact heval

/-- Alternating $q$-binomial orthogonality over any commutative ring `R`:
$\sum_{k=0}^n (-1)^k q^{\binom{k}{2}} \binom{m+n-k}{m}_q \binom{m+1}{k}_q = \delta_{n,0}$. -/
theorem sum_neg_one_pow_qBinom_mul_qBinom_eq_delta {R : Type*} [CommRing R] (q : R) (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q (m + n - k) m * qBinom q (m + 1) k =
      if n = 0 then 1 else 0 := by
  have hpoly :
      (∑ k ∈ Finset.Icc 0 n,
          (-1 : ℤ[X]) ^ k * Polynomial.X ^ (k.choose 2) *
            qBinom (Polynomial.X : ℤ[X]) (m + n - k) m *
            qBinom (Polynomial.X : ℤ[X]) (m + 1) k) =
        if n = 0 then 1 else 0 := by
    apply mul_left_cancel₀ (pow_ne_zero n Polynomial.X_ne_zero)
    ext N
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ k ∈ Finset.Icc 0 n,
        (Polynomial.X ^ n * ((-1 : ℤ[X]) ^ k * Polynomial.X ^ (k.choose 2) *
          qBinom (Polynomial.X : ℤ[X]) (m + n - k) m *
          qBinom (Polynomial.X : ℤ[X]) (m + 1) k)).coeff N =
        ∑ j ∈ Finset.Icc 0 N,
          (-1 : ℤ) ^ k * (boundedExactPartCount (N - j) (n - k) (m + 1) : ℤ) *
            (boundedExactDistinctPartCount j k (m + 1) : ℤ) := by
      intro k hk
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hm_sub : m + n - k = m + (n - k) := by omega
      have hexp : n + k.choose 2 = (n - k) + (k + 1).choose 2 := by
        have := choose_two_succ k
        omega
      have hfactor :
          Polynomial.X ^ n * ((-1 : ℤ[X]) ^ k * Polynomial.X ^ (k.choose 2) *
            qBinom (Polynomial.X : ℤ[X]) (m + n - k) m *
            qBinom (Polynomial.X : ℤ[X]) (m + 1) k) =
          Polynomial.C ((-1 : ℤ) ^ k) *
            ((Polynomial.X ^ (n - k) * qBinom (Polynomial.X : ℤ[X]) (m + (n - k)) m) *
              (Polynomial.X ^ ((k + 1).choose 2) * qBinom (Polynomial.X : ℤ[X]) (m + 1) k)) := by
        calc
          Polynomial.X ^ n * ((-1 : ℤ[X]) ^ k * Polynomial.X ^ (k.choose 2) *
              qBinom (Polynomial.X : ℤ[X]) (m + n - k) m *
              qBinom (Polynomial.X : ℤ[X]) (m + 1) k)
            = (-1 : ℤ[X]) ^ k * (Polynomial.X ^ (n + k.choose 2) *
                qBinom (Polynomial.X : ℤ[X]) (m + (n - k)) m) *
                qBinom (Polynomial.X : ℤ[X]) (m + 1) k := by
              rw [hm_sub, pow_add]
              ring
          _ = Polynomial.C ((-1 : ℤ) ^ k) *
                ((Polynomial.X ^ (n - k) * qBinom (Polynomial.X : ℤ[X]) (m + (n - k)) m) *
                  (Polynomial.X ^ ((k + 1).choose 2) *
                    qBinom (Polynomial.X : ℤ[X]) (m + 1) k)) := by
              rw [hexp, pow_add, map_pow, map_neg, map_one]
              ring
      rw [hfactor, Polynomial.coeff_C_mul, coeff_mul_eq_sum_Icc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_X_pow_mul_qBinom_add, coeff_X_pow_mul_qBinom_succ, mul_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    simp_rw [sum_boundedExactPartCount_mul_boundedExactDistinctPartCount_eq_delta N n (m + 1)]
    cases N with
    | zero =>
      simp only [true_and]
      split_ifs with hn
      · subst hn; simp
      · simp
    | succ N =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte]
      split_ifs with hn
      · subst hn; simp [Polynomial.coeff_one]
      · simp
  have heval := congrArg (Polynomial.aeval q) hpoly
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X,
    aeval_qBinom_X, apply_ite (Polynomial.aeval q), map_zero] at heval
  exact heval

/-! ### Section 4 Triangular Double-Sum Identities -/

private lemma sum_triangle_eq_sum_diag {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → ℕ → R) :
    ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), f k l =
      ∑ c ∈ Finset.Icc 0 n, ∑ k ∈ Finset.Icc 0 c, f k (c - k) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, zero_le, true_and] at hx ⊢
    omega
  · intro x₁ hx₁ x₂ hx₂ heq
    have hc : x₁.1 + x₁.2 = x₂.1 + x₂.2 := congrArg Sigma.fst heq
    have hk : x₁.1 = x₂.1 := by
      have := congrArg (fun p : Σ c : ℕ, ℕ ↦ p.2) heq
      exact this
    rcases x₁ with ⟨k₁, l₁⟩
    rcases x₂ with ⟨k₂, l₂⟩
    dsimp only at hc hk
    subst hk
    congr 1
    omega
  · rintro ⟨c, k⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_Icc, zero_le, true_and] at hy
    refine ⟨⟨k, c - k⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, zero_le, true_and]
      omega
    · refine Sigma.ext (by dsimp only; omega) ?_
      simp
  · intro x _
    simp

/-- Triangular double-sum cancellation with alternating $(-1)^k$ and arbitrary weight
$F(k + l)$ over any commutative ring `R`:
$\sum_{k=0}^n \sum_{l=0}^{n-k} (-1)^k F(k+l) q^{\binom{k}{2}} \binom{m+1}{k}_q
\binom{m+l}{m}_q = F(0)$. -/
theorem sum_triangle_neg_one_pow_fst_qBinom {R : Type*} [CommRing R] (q : R) (n m : ℕ)
    (F : ℕ → R) :
    ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ k * F (k + l) * q ^ (k.choose 2) *
          qBinom q (m + 1) k * qBinom q (m + l) m =
      F 0 := by
  rw [sum_triangle_eq_sum_diag]
  have hdiag : ∀ c ∈ Finset.Icc 0 n,
      (∑ k ∈ Finset.Icc 0 c,
        (-1 : R) ^ k * F (k + (c - k)) * q ^ (k.choose 2) *
          qBinom q (m + 1) k * qBinom q (m + (c - k)) m) =
      if c = 0 then F 0 else 0 := by
    intro c _
    have hinner :
        (∑ k ∈ Finset.Icc 0 c,
          (-1 : R) ^ k * F (k + (c - k)) * q ^ (k.choose 2) *
            qBinom q (m + 1) k * qBinom q (m + (c - k)) m) =
        F c * ∑ k ∈ Finset.Icc 0 c,
          (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q (m + c - k) m * qBinom q (m + 1) k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkc : k ≤ c := (Finset.mem_Icc.mp hk).2
      rw [Nat.add_sub_cancel' hkc, show m + c - k = m + (c - k) by omega]
      ring
    rw [hinner, sum_neg_one_pow_qBinom_mul_qBinom_eq_delta]
    split_ifs with hc
    · subst hc; simp
    · simp
  rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq']
  simp

/-- Triangular double-sum cancellation with alternating $(-1)^l$ and arbitrary weight
$F(k + l)$ over any commutative ring `R`:
$\sum_{k=0}^n \sum_{l=0}^{n-k} (-1)^l F(k+l) q^{\binom{k}{2}} \binom{m+1}{k}_q
\binom{m+l}{m}_q = F(0)$. -/
theorem sum_triangle_neg_one_pow_snd_qBinom {R : Type*} [CommRing R] (q : R) (n m : ℕ)
    (F : ℕ → R) :
    ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ l * F (k + l) * q ^ (k.choose 2) *
          qBinom q (m + 1) k * qBinom q (m + l) m =
      F 0 := by
  rw [sum_triangle_eq_sum_diag]
  have hdiag : ∀ c ∈ Finset.Icc 0 n,
      (∑ k ∈ Finset.Icc 0 c,
        (-1 : R) ^ (c - k) * F (k + (c - k)) * q ^ (k.choose 2) *
          qBinom q (m + 1) k * qBinom q (m + (c - k)) m) =
      if c = 0 then F 0 else 0 := by
    intro c _
    have hinner :
        (∑ k ∈ Finset.Icc 0 c,
          (-1 : R) ^ (c - k) * F (k + (c - k)) * q ^ (k.choose 2) *
            qBinom q (m + 1) k * qBinom q (m + (c - k)) m) =
        (-1 : R) ^ c * F c * ∑ k ∈ Finset.Icc 0 c,
          (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q (m + c - k) m * qBinom q (m + 1) k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkc : k ≤ c := (Finset.mem_Icc.mp hk).2
      have hsign : (-1 : R) ^ (c - k) = (-1 : R) ^ c * (-1 : R) ^ k := by
        have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
          rw [← mul_pow]
          simp
        calc
          (-1 : R) ^ (c - k) = (-1 : R) ^ (c - k) * ((-1 : R) ^ k * (-1 : R) ^ k) := by
            rw [hsq, mul_one]
          _ = ((-1 : R) ^ (c - k) * (-1 : R) ^ k) * (-1 : R) ^ k := by ring
          _ = (-1 : R) ^ (c - k + k) * (-1 : R) ^ k := by rw [← pow_add]
          _ = (-1 : R) ^ c * (-1 : R) ^ k := by rw [Nat.sub_add_cancel hkc]
      rw [Nat.add_sub_cancel' hkc, show m + c - k = m + (c - k) by omega, hsign]
      ring
    rw [hinner, sum_neg_one_pow_qBinom_mul_qBinom_eq_delta]
    split_ifs with hc
    · subst hc; simp
    · simp
  rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq']
  simp

/-- Triple-product triangular $q$-binomial identity with $(-1)^k$ and upper index $p + n - k - l$
over any commutative ring `R`:
$\sum_{k=0}^n \sum_{l=0}^{n-k} (-1)^k q^{a\binom{n-k-l}{2}+b\binom{k}{2}}
\binom{p+n-k-l}{p}_{q^c} \binom{m+1}{k}_{q^b} \binom{m+l}{m}_{q^b}
= q^{a\binom{n}{2}} \binom{p+n}{p}_{q^c}$. -/
theorem sum_triangle_qBinom_triple_fst {R : Type*} [CommRing R] (q : R) (a b c n m p : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ k * q ^ (a * (n - k - l).choose 2 + b * k.choose 2) *
          qBinom (q ^ c) (p + n - k - l) p * qBinom (q ^ b) (m + 1) k *
          qBinom (q ^ b) (m + l) m =
      q ^ (a * n.choose 2) * qBinom (q ^ c) (p + n) p := by
  let F : ℕ → R := fun j ↦ q ^ (a * (n - j).choose 2) * qBinom (q ^ c) (p + n - j) p
  have h := sum_triangle_neg_one_pow_fst_qBinom (q ^ b) n m F
  have hsum :
      (∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ k * F (k + l) * (q ^ b) ^ (k.choose 2) *
          qBinom (q ^ b) (m + 1) k * qBinom (q ^ b) (m + l) m) =
      ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ k * q ^ (a * (n - k - l).choose 2 + b * k.choose 2) *
          qBinom (q ^ c) (p + n - k - l) p * qBinom (q ^ b) (m + 1) k *
          qBinom (q ^ b) (m + l) m := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [F]
    rw [← pow_mul, show n - (k + l) = n - k - l by omega,
      show p + n - (k + l) = p + n - k - l by omega, pow_add]
    ring
  rw [hsum] at h
  simpa only [F, Nat.sub_zero] using h

/-- Triple-product triangular $q$-binomial identity with $(-1)^l$ and upper index $p + n - k - l$
over any commutative ring `R`:
$\sum_{k=0}^n \sum_{l=0}^{n-k} (-1)^l q^{a\binom{n-k-l}{2}+b\binom{k}{2}}
\binom{p+n-k-l}{p}_{q^c} \binom{m+1}{k}_{q^b} \binom{m+l}{m}_{q^b}
= q^{a\binom{n}{2}} \binom{p+n}{p}_{q^c}$. -/
theorem sum_triangle_qBinom_triple_snd {R : Type*} [CommRing R] (q : R) (a b c n m p : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ l * q ^ (a * (n - k - l).choose 2 + b * k.choose 2) *
          qBinom (q ^ c) (p + n - k - l) p * qBinom (q ^ b) (m + 1) k *
          qBinom (q ^ b) (m + l) m =
      q ^ (a * n.choose 2) * qBinom (q ^ c) (p + n) p := by
  let F : ℕ → R := fun j ↦ q ^ (a * (n - j).choose 2) * qBinom (q ^ c) (p + n - j) p
  have h := sum_triangle_neg_one_pow_snd_qBinom (q ^ b) n m F
  have hsum :
      (∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ l * F (k + l) * (q ^ b) ^ (k.choose 2) *
          qBinom (q ^ b) (m + 1) k * qBinom (q ^ b) (m + l) m) =
      ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ l * q ^ (a * (n - k - l).choose 2 + b * k.choose 2) *
          qBinom (q ^ c) (p + n - k - l) p * qBinom (q ^ b) (m + 1) k *
          qBinom (q ^ b) (m + l) m := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [F]
    rw [← pow_mul, show n - (k + l) = n - k - l by omega,
      show p + n - (k + l) = p + n - k - l by omega, pow_add]
    ring
  rw [hsum] at h
  simpa only [F, Nat.sub_zero] using h

/-- Triple-product triangular $q$-binomial identity with $(-1)^k$ and lower index $n - k - l$
over any commutative ring `R`:
$\sum_{k=0}^n \sum_{l=0}^{n-k} (-1)^k q^{a\binom{n-k-l}{2}+b\binom{k}{2}}
\binom{p}{n-k-l}_{q^c} \binom{m+1}{k}_{q^b} \binom{m+l}{m}_{q^b}
= q^{a\binom{n}{2}} \binom{p}{n}_{q^c}$. -/
theorem sum_triangle_qBinom_triple_third {R : Type*} [CommRing R] (q : R) (a b c n m p : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ k * q ^ (a * (n - k - l).choose 2 + b * k.choose 2) *
          qBinom (q ^ c) p (n - k - l) * qBinom (q ^ b) (m + 1) k *
          qBinom (q ^ b) (m + l) m =
      q ^ (a * n.choose 2) * qBinom (q ^ c) p n := by
  let F : ℕ → R := fun j ↦ q ^ (a * (n - j).choose 2) * qBinom (q ^ c) p (n - j)
  have h := sum_triangle_neg_one_pow_fst_qBinom (q ^ b) n m F
  have hsum :
      (∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ k * F (k + l) * (q ^ b) ^ (k.choose 2) *
          qBinom (q ^ b) (m + 1) k * qBinom (q ^ b) (m + l) m) =
      ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ k * q ^ (a * (n - k - l).choose 2 + b * k.choose 2) *
          qBinom (q ^ c) p (n - k - l) * qBinom (q ^ b) (m + 1) k *
          qBinom (q ^ b) (m + l) m := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [F]
    rw [← pow_mul, show n - (k + l) = n - k - l by omega, pow_add]
    ring
  rw [hsum] at h
  simpa only [F, Nat.sub_zero] using h

/-- Triple-product triangular $q$-binomial identity with $(-1)^l$ and lower index $n - k - l$
over any commutative ring `R`:
$\sum_{k=0}^n \sum_{l=0}^{n-k} (-1)^l q^{a\binom{n-k-l}{2}+b\binom{k}{2}}
\binom{p}{n-k-l}_{q^c} \binom{m+1}{k}_{q^b} \binom{m+l}{m}_{q^b}
= q^{a\binom{n}{2}} \binom{p}{n}_{q^c}$. -/
theorem sum_triangle_qBinom_triple_fourth {R : Type*} [CommRing R] (q : R) (a b c n m p : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ l * q ^ (a * (n - k - l).choose 2 + b * k.choose 2) *
          qBinom (q ^ c) p (n - k - l) * qBinom (q ^ b) (m + 1) k *
          qBinom (q ^ b) (m + l) m =
      q ^ (a * n.choose 2) * qBinom (q ^ c) p n := by
  let F : ℕ → R := fun j ↦ q ^ (a * (n - j).choose 2) * qBinom (q ^ c) p (n - j)
  have h := sum_triangle_neg_one_pow_snd_qBinom (q ^ b) n m F
  have hsum :
      (∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ l * F (k + l) * (q ^ b) ^ (k.choose 2) *
          qBinom (q ^ b) (m + 1) k * qBinom (q ^ b) (m + l) m) =
      ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ l * q ^ (a * (n - k - l).choose 2 + b * k.choose 2) *
          qBinom (q ^ c) p (n - k - l) * qBinom (q ^ b) (m + 1) k *
          qBinom (q ^ b) (m + l) m := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [F]
    rw [← pow_mul, show n - (k + l) = n - k - l by omega, pow_add]
    ring
  rw [hsum] at h
  simpa only [F, Nat.sub_zero] using h

end Papers.arxiv_2206_05062
