module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Kronenburg, "Distinct Partitions and
   Some q-Binomial Summation Identities", arXiv:2206.05062 (v1),
   https://arxiv.org/abs/2206.05062. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05062.QBinomialIdentities

/-!
# Combinatorial Binomial Specializations and Even-Index Triangular Identities (`arXiv:2206.05062v1`)

Formalizes the triangular sign-combination rules, the two even-index triangular $q$-binomial
identities (Merca), and all 23 $q = 1$ combinatorial binomial coefficient identities from M. J.
Kronenburg, *Distinct Partitions and Some q-Binomial Summation Identities* (`arXiv:2206.05062v1`).

## Main declarations
- `Papers.«arxiv-2206.05062».half_neg_one_pow_add_neg_one_pow`,
  `Papers.«arxiv-2206.05062».half_neg_one_pow_sub_neg_one_pow`:
  parity-filtering sign combinations $\frac{1}{2}[(-1)^k \pm (-1)^l]$.
- `Papers.«arxiv-2206.05062».sum_triangle_even_of_sum_triangle_neg_one_pow`,
  `Papers.«arxiv-2206.05062».sum_triangle_odd_of_sum_triangle_neg_one_pow`:
  even- and odd-index triangular sum linear-combination rules.
- `Papers.«arxiv-2206.05062».sum_triangle_even_neg_one_pow_qBinom_triple`,
  `Papers.«arxiv-2206.05062».sum_triangle_even_neg_one_pow_qBinom_triple_alt`:
  even-index triangular $q$-binomial identities.
- `Papers.«arxiv-2206.05062».sum_neg_one_pow_choose_mul_choose_eq_delta`:
  alternating binomial orthogonality.
- `Papers.«arxiv-2206.05062».sum_choose_two_mul_mul_choose`,
  `Papers.«arxiv-2206.05062».sum_choose_two_mul_add_one_mul_choose`:
  Gould even/odd binomial identities.
- `Papers.«arxiv-2206.05062».sum_neg_one_pow_choose_add_two_mul_mul_choose`,
  `Papers.«arxiv-2206.05062».sum_neg_one_pow_choose_add_two_mul_add_one_mul_choose`:
  alternating even/odd binomial identities.
- `Papers.«arxiv-2206.05062».sum_neg_one_pow_choose_three_mul_mul_choose`,
  `Papers.«arxiv-2206.05062».sum_neg_one_pow_choose_three_mul_add_one_mul_choose`,
  `Papers.«arxiv-2206.05062».sum_neg_one_pow_choose_three_mul_add_two_mul_choose`,
  `Papers.«arxiv-2206.05062».sum_neg_one_pow_choose_add_three_mul_mul_choose`,
  `Papers.«arxiv-2206.05062».sum_neg_one_pow_choose_add_three_mul_add_one_mul_choose`,
  `Papers.«arxiv-2206.05062».sum_neg_one_pow_choose_add_three_mul_add_two_mul_choose`:
  six mod-3 binomial identities with $\cos((2k-r)\pi/3)$ weights.
- `Papers.«arxiv-2206.05062».sum_choose_four_mul_mul_choose`,
  `Papers.«arxiv-2206.05062».sum_choose_four_mul_add_one_mul_choose`,
  `Papers.«arxiv-2206.05062».sum_choose_four_mul_add_two_mul_choose`,
  `Papers.«arxiv-2206.05062».sum_choose_four_mul_add_three_mul_choose`,
  `Papers.«arxiv-2206.05062».sum_neg_one_pow_choose_add_four_mul_mul_choose`,
  `Papers.«arxiv-2206.05062».sum_neg_one_pow_choose_add_four_mul_add_one_mul_choose`,
  `Papers.«arxiv-2206.05062».sum_neg_one_pow_choose_add_four_mul_add_two_mul_choose`,
  `Papers.«arxiv-2206.05062».sum_neg_one_pow_choose_add_four_mul_add_three_mul_choose`:
  eight mod-4 binomial identities.
- `Papers.«arxiv-2206.05062».sum_triangle_choose_triple_fst`,
  `Papers.«arxiv-2206.05062».sum_triangle_choose_triple_snd`,
  `Papers.«arxiv-2206.05062».sum_triangle_choose_triple_third`,
  `Papers.«arxiv-2206.05062».sum_triangle_choose_triple_fourth`:
  four triple-product binomial triangular identities.

## Source correspondence
- `main.tex` (`arXiv:2206.05062v1`):
  - Section 4, Equations (4.46)–(4.47) (`\label{linsum1}`) and Equations (4.48)–(4.49)
    (Merca Corollaries 2.4 & 3.4).
  - Section 1, Equations (1.12)–(1.34) (including `\label{binomres2}`, `\label{binomres3}`),
    and Section 4, Equations (4.7)–(4.8), (4.14)–(4.15), (4.21), (4.26), (4.31), (4.36), and
    (4.39).
-/

public section

namespace Papers.arxiv_2206_05062

open Finset QAnalogue
open scoped Polynomial

/-! ### Sign Parity, Triangular Reindexing, and Even-Index Identities -/

private lemma neg_one_pow_mul_self {R : Type*} [Ring R] (k : ℕ) :
    (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← pow_add, ← two_mul, (even_two_mul k).neg_one_pow]

private lemma neg_one_pow_sub {R : Type*} [Ring R] {n k : ℕ} (h : k ≤ n) :
    (-1 : R) ^ (n - k) = (-1 : R) ^ n * (-1 : R) ^ k := by
  calc
    (-1 : R) ^ (n - k) = (-1 : R) ^ (n - k) * ((-1 : R) ^ k * (-1 : R) ^ k) := by
      rw [neg_one_pow_mul_self, mul_one]
    _ = ((-1 : R) ^ (n - k) * (-1 : R) ^ k) * (-1 : R) ^ k := (mul_assoc _ _ _).symm
    _ = (-1 : R) ^ (n - k + k) * (-1 : R) ^ k := by rw [← pow_add]
    _ = (-1 : R) ^ n * (-1 : R) ^ k := by rw [Nat.sub_add_cancel h]

private lemma eq_of_neg_one_pow_mul_eq {R : Type*} [Ring R] (n : ℕ) {a b : R}
    (h : (-1 : R) ^ n * a = b) : a = (-1 : R) ^ n * b := by
  calc
    a = ((-1 : R) ^ n * (-1 : R) ^ n) * a := by rw [neg_one_pow_mul_self, one_mul]
    _ = (-1 : R) ^ n * ((-1 : R) ^ n * a) := by rw [mul_assoc]
    _ = (-1 : R) ^ n * b := by rw [h]

private lemma neg_one_pow_add_eq_ite {R : Type*} [Ring R] (k l : ℕ) :
    (-1 : R) ^ k + (-1 : R) ^ l = if Even (k + l) then 2 * (-1 : R) ^ k else 0 := by
  rcases Nat.even_or_odd (k + l) with he | ho
  · have hl : (-1 : R) ^ l = (-1 : R) ^ k := by
      calc
        (-1 : R) ^ l = ((-1 : R) ^ k * (-1 : R) ^ k) * (-1 : R) ^ l := by
          rw [neg_one_pow_mul_self, one_mul]
        _ = (-1 : R) ^ k * (-1 : R) ^ (k + l) := by rw [mul_assoc, ← pow_add]
        _ = (-1 : R) ^ k := by rw [he.neg_one_pow, mul_one]
    simp [he, hl, two_mul]
  · have hne : ¬ Even (k + l) := Nat.not_even_iff_odd.mpr ho
    have hl : (-1 : R) ^ l = -((-1 : R) ^ k) := by
      calc
        (-1 : R) ^ l = ((-1 : R) ^ k * (-1 : R) ^ k) * (-1 : R) ^ l := by
          rw [neg_one_pow_mul_self, one_mul]
        _ = (-1 : R) ^ k * (-1 : R) ^ (k + l) := by rw [mul_assoc, ← pow_add]
        _ = -((-1 : R) ^ k) := by rw [ho.neg_one_pow, mul_neg_one]
    simp [hne, hl]

private lemma neg_one_pow_sub_eq_ite {R : Type*} [Ring R] (k l : ℕ) :
    (-1 : R) ^ k - (-1 : R) ^ l = if Odd (k + l) then 2 * (-1 : R) ^ k else 0 := by
  rcases Nat.even_or_odd (k + l) with he | ho
  · have hno : ¬ Odd (k + l) := Nat.not_odd_iff_even.mpr he
    have hl : (-1 : R) ^ l = (-1 : R) ^ k := by
      calc
        (-1 : R) ^ l = ((-1 : R) ^ k * (-1 : R) ^ k) * (-1 : R) ^ l := by
          rw [neg_one_pow_mul_self, one_mul]
        _ = (-1 : R) ^ k * (-1 : R) ^ (k + l) := by rw [mul_assoc, ← pow_add]
        _ = (-1 : R) ^ k := by rw [he.neg_one_pow, mul_one]
    simp [hno, hl]
  · have hl : (-1 : R) ^ l = -((-1 : R) ^ k) := by
      calc
        (-1 : R) ^ l = ((-1 : R) ^ k * (-1 : R) ^ k) * (-1 : R) ^ l := by
          rw [neg_one_pow_mul_self, one_mul]
        _ = (-1 : R) ^ k * (-1 : R) ^ (k + l) := by rw [mul_assoc, ← pow_add]
        _ = -((-1 : R) ^ k) := by rw [ho.neg_one_pow, mul_neg_one]
    simp [ho, hl, two_mul]

/-- Parity-filtering average over any division ring `R` with `2 ≠ 0`:
$\frac{1}{2} [(-1)^k + (-1)^l] = (-1)^k$ if $k + l$ is even and $0$ otherwise. -/
theorem half_neg_one_pow_add_neg_one_pow {R : Type*} [DivisionRing R] [NeZero (2 : R)]
    (k l : ℕ) :
    ((1 : R) / 2) * ((-1 : R) ^ k + (-1 : R) ^ l) =
      if Even (k + l) then (-1 : R) ^ k else 0 := by
  rw [neg_one_pow_add_eq_ite]
  split_ifs
  · rw [← mul_assoc, one_div_mul_cancel (NeZero.ne (2 : R)), one_mul]
  · rw [mul_zero]

/-- Parity-filtering difference over any division ring `R` with `2 ≠ 0`:
$\frac{1}{2} [(-1)^k - (-1)^l] = (-1)^k$ if $k + l$ is odd and $0$ otherwise. -/
theorem half_neg_one_pow_sub_neg_one_pow {R : Type*} [DivisionRing R] [NeZero (2 : R)]
    (k l : ℕ) :
    ((1 : R) / 2) * ((-1 : R) ^ k - (-1 : R) ^ l) =
      if Odd (k + l) then (-1 : R) ^ k else 0 := by
  rw [neg_one_pow_sub_eq_ite]
  split_ifs
  · rw [← mul_assoc, one_div_mul_cancel (NeZero.ne (2 : R)), one_mul]
  · rw [mul_zero]

/-- Even-index triangular linear-combination rule over any commutative domain `R` with `2 ≠ 0`:
averaging two triangular sums with $(-1)^k g(k,l)$ and $(-1)^l g(k,l)$ having the same sum
isolates the terms with $k + l$ even and preserves the right-hand side. -/
theorem sum_triangle_even_of_sum_triangle_neg_one_pow {R : Type*} [CommRing R] [IsDomain R]
    [NeZero (2 : R)] (n : ℕ) (g : ℕ → ℕ → R) (rhs : R)
    (h₁ : ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), (-1 : R) ^ k * g k l = rhs)
    (h₂ : ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), (-1 : R) ^ l * g k l = rhs) :
    ∑ k ∈ Finset.Icc 0 n,
        ∑ l ∈ (Finset.Icc 0 (n - k)).filter (fun l ↦ Even (k + l)), (-1 : R) ^ k * g k l =
      rhs := by
  have hadd :
      (∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        ((-1 : R) ^ k + (-1 : R) ^ l) * g k l) = 2 * rhs := by
    calc
      ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
          ((-1 : R) ^ k + (-1 : R) ^ l) * g k l
        = (∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), (-1 : R) ^ k * g k l) +
            ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), (-1 : R) ^ l * g k l := by
          simp_rw [add_mul, Finset.sum_add_distrib]
      _ = rhs + rhs := by rw [h₁, h₂]
      _ = 2 * rhs := (two_mul rhs).symm
  have hrew :
      (∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        ((-1 : R) ^ k + (-1 : R) ^ l) * g k l) =
      2 * ∑ k ∈ Finset.Icc 0 n,
        ∑ l ∈ (Finset.Icc 0 (n - k)).filter (fun l ↦ Even (k + l)), (-1 : R) ^ k * g k l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [neg_one_pow_add_eq_ite]
    split_ifs <;> ring
  rw [hrew] at hadd
  exact mul_left_cancel₀ (NeZero.ne (2 : R)) hadd

/-- Odd-index triangular linear-combination rule over any commutative domain `R` with `2 ≠ 0`:
subtracting two triangular sums with $(-1)^k g(k,l)$ and $(-1)^l g(k,l)$ having the same sum
isolates the terms with $k + l$ odd and yields zero. -/
theorem sum_triangle_odd_of_sum_triangle_neg_one_pow {R : Type*} [CommRing R] [IsDomain R]
    [NeZero (2 : R)] (n : ℕ) (g : ℕ → ℕ → R) (rhs : R)
    (h₁ : ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), (-1 : R) ^ k * g k l = rhs)
    (h₂ : ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), (-1 : R) ^ l * g k l = rhs) :
    ∑ k ∈ Finset.Icc 0 n,
        ∑ l ∈ (Finset.Icc 0 (n - k)).filter (fun l ↦ Odd (k + l)), (-1 : R) ^ k * g k l =
      0 := by
  have hsub :
      (∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        ((-1 : R) ^ k - (-1 : R) ^ l) * g k l) = 0 := by
    calc
      ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
          ((-1 : R) ^ k - (-1 : R) ^ l) * g k l
        = (∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), (-1 : R) ^ k * g k l) -
            ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), (-1 : R) ^ l * g k l := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
      _ = rhs - rhs := by rw [h₁, h₂]
      _ = 0 := sub_self rhs
  have hrew :
      (∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        ((-1 : R) ^ k - (-1 : R) ^ l) * g k l) =
      2 * ∑ k ∈ Finset.Icc 0 n,
        ∑ l ∈ (Finset.Icc 0 (n - k)).filter (fun l ↦ Odd (k + l)), (-1 : R) ^ k * g k l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [neg_one_pow_sub_eq_ite]
    split_ifs <;> ring
  rw [hrew] at hsub
  exact mul_left_cancel₀ (NeZero.ne (2 : R)) (by simpa using hsub)

private lemma sum_triangle_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), f k l =
      ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), f l k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, zero_le, true_and] at hx ⊢
    omega
  · intro x₁ _ x₂ _ heq
    have hk : x₁.2 = x₂.2 := congrArg Sigma.fst heq
    have hl : x₁.1 = x₂.1 := congrArg (fun p : Σ a : ℕ, ℕ ↦ p.2) heq
    rcases x₁ with ⟨k₁, l₁⟩
    rcases x₂ with ⟨k₂, l₂⟩
    dsimp only at hk hl
    subst hk hl
    rfl
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_Icc, zero_le, true_and] at hy
    refine ⟨⟨y.2, y.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, zero_le, true_and]
      omega
    · rcases y with ⟨k, l⟩
      rfl
  · intro x _
    rfl

private lemma sum_triangle_reflect_snd {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), f k l =
      ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), f k (n - k - l) := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  refine Finset.sum_bij (fun l _ ↦ n - k - l) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_Icc, zero_le, true_and] at hl ⊢
    omega
  · intro l₁ hl₁ l₂ hl₂ heq
    simp only [Finset.mem_Icc, zero_le, true_and] at hl₁ hl₂
    omega
  · intro l hl
    simp only [Finset.mem_Icc, zero_le, true_and] at hl
    refine ⟨n - k - l, ?_, ?_⟩
    · simp only [Finset.mem_Icc, zero_le, true_and]
      omega
    · omega
  · intro l hl
    have := (Finset.mem_Icc.mp hl).2
    rw [Nat.sub_sub_self this]

private lemma aeval_qBinom {R : Type*} [CommRing R] (q : R) (a b : ℕ) :
    Polynomial.aeval q (qBinom (Polynomial.X : ℤ[X]) a b) = qBinom q a b := by
  change (Polynomial.aeval q).toRingHom (qBinom (Polynomial.X : ℤ[X]) a b) = _
  rw [map_qBinom]
  simp

/-- Even-index triangular triple $q$-binomial identity over any commutative ring `R`:
$\sum_{k=0}^n \sum_{\substack{l=0 \\ k+l\text{ even}}}^{n-k} (-1)^k q^{\binom{n-k-l}{2}}
\binom{m+k}{m}_q \binom{m+l}{m}_q \binom{m+1}{n-k-l}_q = \binom{m+n}{m}_q$. -/
theorem sum_triangle_even_neg_one_pow_qBinom_triple {R : Type*} [CommRing R] (q : R) (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        ∑ l ∈ (Finset.Icc 0 (n - k)).filter (fun l ↦ Even (k + l)),
          (-1 : R) ^ k * q ^ ((n - k - l).choose 2) *
            qBinom q (m + k) m * qBinom q (m + l) m * qBinom q (m + 1) (n - k - l) =
      qBinom q (m + n) m := by
  have hpoly :
      (∑ k ∈ Finset.Icc 0 n,
          ∑ l ∈ (Finset.Icc 0 (n - k)).filter (fun l ↦ Even (k + l)),
            (-1 : ℤ[X]) ^ k * Polynomial.X ^ ((n - k - l).choose 2) *
              qBinom (Polynomial.X : ℤ[X]) (m + k) m *
              qBinom (Polynomial.X : ℤ[X]) (m + l) m *
              qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - k - l)) =
        qBinom (Polynomial.X : ℤ[X]) (m + n) m := by
    let g : ℕ → ℕ → ℤ[X] := fun k l ↦
      Polynomial.X ^ ((n - k - l).choose 2) *
        qBinom (Polynomial.X : ℤ[X]) (m + k) m *
        qBinom (Polynomial.X : ℤ[X]) (m + l) m *
        qBinom (Polynomial.X : ℤ[X]) (m + 1) (n - k - l)
    have h0 := sum_triangle_qBinom_triple_snd (Polynomial.X : ℤ[X]) 0 1 1 n m m
    simp only [zero_mul, one_mul, zero_add, pow_zero, pow_one] at h0
    rw [sum_triangle_swap, sum_triangle_reflect_snd] at h0
    have h₁ :
        (∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), (-1 : ℤ[X]) ^ k * g k l) =
          qBinom (Polynomial.X : ℤ[X]) (m + n) m := by
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hlk : l ≤ n - k := (Finset.mem_Icc.mp hl).2
      have hsub : m + n - (n - k - l) - k = m + l := by omega
      dsimp only [g]
      rw [hsub]
      ring
    have h₂ :
        (∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), (-1 : ℤ[X]) ^ l * g k l) =
          qBinom (Polynomial.X : ℤ[X]) (m + n) m := by
      rw [sum_triangle_swap]
      refine Eq.trans ?_ h₁
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [g]
      rw [show n - l - k = n - k - l by omega]
      ring
    have heven := sum_triangle_even_of_sum_triangle_neg_one_pow n g _ h₁ h₂
    refine Eq.trans ?_ heven
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [g]
    ring
  have heval := congrArg (Polynomial.aeval q) hpoly
  simpa only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X,
    aeval_qBinom, pow_one] using heval

/-- Alternate even-index triangular triple $q$-binomial identity over any commutative ring `R`:
$\sum_{k=0}^n \sum_{\substack{l=0 \\ k+l\text{ even}}}^{n-k} (-1)^k
q^{\binom{k}{2}+\binom{l}{2}} \binom{m+1}{k}_q \binom{m+1}{l}_q \binom{m+n-k-l}{m}_q
= q^{\binom{n}{2}} \binom{m+1}{n}_q$. -/
theorem sum_triangle_even_neg_one_pow_qBinom_triple_alt {R : Type*} [CommRing R] (q : R)
    (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        ∑ l ∈ (Finset.Icc 0 (n - k)).filter (fun l ↦ Even (k + l)),
          (-1 : R) ^ k * q ^ (k.choose 2 + l.choose 2) *
            qBinom q (m + 1) k * qBinom q (m + 1) l * qBinom q (m + n - k - l) m =
      q ^ (n.choose 2) * qBinom q (m + 1) n := by
  have hpoly :
      (∑ k ∈ Finset.Icc 0 n,
          ∑ l ∈ (Finset.Icc 0 (n - k)).filter (fun l ↦ Even (k + l)),
            (-1 : ℤ[X]) ^ k * Polynomial.X ^ (k.choose 2 + l.choose 2) *
              qBinom (Polynomial.X : ℤ[X]) (m + 1) k *
              qBinom (Polynomial.X : ℤ[X]) (m + 1) l *
              qBinom (Polynomial.X : ℤ[X]) (m + n - k - l) m) =
        Polynomial.X ^ (n.choose 2) * qBinom (Polynomial.X : ℤ[X]) (m + 1) n := by
    let g : ℕ → ℕ → ℤ[X] := fun k l ↦
      Polynomial.X ^ (k.choose 2 + l.choose 2) *
        qBinom (Polynomial.X : ℤ[X]) (m + 1) k *
        qBinom (Polynomial.X : ℤ[X]) (m + 1) l *
        qBinom (Polynomial.X : ℤ[X]) (m + n - k - l) m
    have h0 := sum_triangle_qBinom_triple_third (Polynomial.X : ℤ[X]) 1 1 1 n m (m + 1)
    simp only [one_mul, pow_one] at h0
    rw [sum_triangle_reflect_snd] at h0
    have h₁ :
        (∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), (-1 : ℤ[X]) ^ k * g k l) =
          Polynomial.X ^ (n.choose 2) * qBinom (Polynomial.X : ℤ[X]) (m + 1) n := by
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hlk : l ≤ n - k := (Finset.mem_Icc.mp hl).2
      have hsub₁ : n - k - (n - k - l) = l := by omega
      have hsub₂ : m + (n - k - l) = m + n - k - l := by omega
      dsimp only [g]
      rw [hsub₁, hsub₂, add_comm (k.choose 2) (l.choose 2)]
      ring
    have h₂ :
        (∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k), (-1 : ℤ[X]) ^ l * g k l) =
          Polynomial.X ^ (n.choose 2) * qBinom (Polynomial.X : ℤ[X]) (m + 1) n := by
      rw [sum_triangle_swap]
      refine Eq.trans ?_ h₁
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [g]
      rw [show m + n - l - k = m + n - k - l by omega, add_comm (k.choose 2) (l.choose 2)]
      ring
    have heven := sum_triangle_even_of_sum_triangle_neg_one_pow n g _ h₁ h₂
    refine Eq.trans ?_ heven
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [g]
    ring
  have heval := congrArg (Polynomial.aeval q) hpoly
  simpa only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X,
    aeval_qBinom, pow_one] using heval

/-! ### Combinatorial Binomial Specializations at $q = 1$ -/

private lemma sum_Icc_zero_reflect {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 0 N, f j = ∑ k ∈ Finset.Icc 0 N, f (N - k) := by
  refine Finset.sum_bij (fun j _ ↦ N - j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc, zero_le, true_and] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_Icc, zero_le, true_and] at hj₁ hj₂
    omega
  · intro k hk
    simp only [Finset.mem_Icc, zero_le, true_and] at hk
    refine ⟨N - k, ?_, ?_⟩
    · simp only [Finset.mem_Icc, zero_le, true_and]
      omega
    · omega
  · intro j hj
    have := (Finset.mem_Icc.mp hj).2
    rw [Nat.sub_sub_self this]

private lemma cos_sub_nat_mul_pi (θ : ℝ) (n : ℕ) :
    Real.cos (θ - (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n * Real.cos θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : θ - ((n + 1 : ℕ) : ℝ) * Real.pi = (θ - (n : ℝ) * Real.pi) - Real.pi := by
      push_cast
      ring
    rw [h, Real.cos_sub_pi, ih, pow_succ]
    ring

/-- Alternating binomial orthogonality over any commutative ring `R`:
$\sum_{k=0}^n (-1)^k \binom{m+k}{m} \binom{m+1}{n-k} = \delta_{n,0}$. -/
theorem sum_neg_one_pow_choose_mul_choose_eq_delta {R : Type*} [CommRing R] (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ k * ((m + k).choose m : R) * ((m + 1).choose (n - k) : R) =
      if n = 0 then 1 else 0 := by
  have h := sum_neg_one_pow_qBinom_mul_qBinom_eq_delta (1 : R) n m
  simp only [one_pow, mul_one, qBinom_one_left] at h
  rw [sum_Icc_zero_reflect n] at h
  have hrew :
      (∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ (n - k) * ((m + n - (n - k)).choose m : R) *
          ((m + 1).choose (n - k) : R)) =
      (-1 : R) ^ n * ∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ k * ((m + k).choose m : R) * ((m + 1).choose (n - k) : R) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [neg_one_pow_sub hkn, show m + n - (n - k) = m + k by omega]
    ring
  rw [hrew] at h
  have h' := eq_of_neg_one_pow_mul_eq n h
  split_ifs at h' ⊢ with hn
  · subst hn
    simp
  · simpa using h'

private lemma sum_choose_two_mul_add_r {R : Type*} [CommRing R] (n m r : ℕ) (hr : r < 2) :
    ∑ k ∈ Finset.Icc 0 n,
        ((m + 1).choose (2 * k + r) : R) * ((m + n - k).choose m : R) =
      ((m + 2 * n + r).choose m : R) := by
  have hdiv : (2 * n + r) / 2 = n := by omega
  have h := sum_qBinom_mul_qBinom_sq_eq_qBinom (1 : R) (2 * n + r) m
  rw [hdiv] at h
  simp only [one_pow, one_mul, qBinom_one_left] at h
  rw [sum_Icc_zero_reflect n] at h
  have hrew :
      (∑ k ∈ Finset.Icc 0 n,
        ((m + 1).choose (2 * n + r - 2 * (n - k)) : R) * ((m + (n - k)).choose m : R)) =
      ∑ k ∈ Finset.Icc 0 n,
        ((m + 1).choose (2 * k + r) : R) * ((m + n - k).choose m : R) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [show 2 * n + r - 2 * (n - k) = 2 * k + r by omega, show m + (n - k) = m + n - k by omega]
  rw [hrew, show m + (2 * n + r) = m + 2 * n + r by omega] at h
  exact h

/-- Even-step Gould binomial identity over any commutative ring `R`:
$\sum_{k=0}^n \binom{m+1}{2k} \binom{m+n-k}{m} = \binom{m+2n}{m}$. -/
theorem sum_choose_two_mul_mul_choose {R : Type*} [CommRing R] (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, ((m + 1).choose (2 * k) : R) * ((m + n - k).choose m : R) =
      ((m + 2 * n).choose m : R) := by
  simpa using sum_choose_two_mul_add_r (R := R) n m 0 (by omega)

/-- Odd-step Gould binomial identity over any commutative ring `R`:
$\sum_{k=0}^n \binom{m+1}{2k+1} \binom{m+n-k}{m} = \binom{m+2n+1}{m}$. -/
theorem sum_choose_two_mul_add_one_mul_choose {R : Type*} [CommRing R] (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, ((m + 1).choose (2 * k + 1) : R) * ((m + n - k).choose m : R) =
      ((m + 2 * n + 1).choose m : R) :=
  sum_choose_two_mul_add_r (R := R) n m 1 (by omega)

private lemma sum_neg_one_pow_choose_add_two_mul_add_r {R : Type*} [CommRing R] (n m r : ℕ)
    (hr : r < 2) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ k * ((m + 2 * k + r).choose m : R) * ((m + 1).choose (n - k) : R) =
      (-1 : R) ^ n * ((m + 1).choose (2 * n + r) : R) := by
  have hdiv : (2 * n + r) / 2 = n := by omega
  have h := sum_neg_one_pow_qBinom_mul_qBinom_sq (1 : R) (2 * n + r) m
  rw [hdiv] at h
  simp only [one_pow, mul_one, one_mul, qBinom_one_left] at h
  rw [sum_Icc_zero_reflect n] at h
  have hrew :
      (∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ (n - k) * ((m + (2 * n + r) - 2 * (n - k)).choose m : R) *
          ((m + 1).choose (n - k) : R)) =
      (-1 : R) ^ n * ∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ k * ((m + 2 * k + r).choose m : R) * ((m + 1).choose (n - k) : R) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [neg_one_pow_sub hkn, show m + (2 * n + r) - 2 * (n - k) = m + 2 * k + r by omega]
    ring
  rw [hrew] at h
  exact eq_of_neg_one_pow_mul_eq n h

/-- Alternating even-step binomial identity over any commutative ring `R`:
$\sum_{k=0}^n (-1)^k \binom{m+2k}{m} \binom{m+1}{n-k} = (-1)^n \binom{m+1}{2n}$. -/
theorem sum_neg_one_pow_choose_add_two_mul_mul_choose {R : Type*} [CommRing R] (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ k * ((m + 2 * k).choose m : R) * ((m + 1).choose (n - k) : R) =
      (-1 : R) ^ n * ((m + 1).choose (2 * n) : R) := by
  simpa using sum_neg_one_pow_choose_add_two_mul_add_r (R := R) n m 0 (by omega)

/-- Alternating odd-step binomial identity over any commutative ring `R`:
$\sum_{k=0}^n (-1)^k \binom{m+2k+1}{m} \binom{m+1}{n-k} = (-1)^n \binom{m+1}{2n+1}$. -/
theorem sum_neg_one_pow_choose_add_two_mul_add_one_mul_choose {R : Type*} [CommRing R]
    (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ k * ((m + 2 * k + 1).choose m : R) * ((m + 1).choose (n - k) : R) =
      (-1 : R) ^ n * ((m + 1).choose (2 * n + 1) : R) :=
  sum_neg_one_pow_choose_add_two_mul_add_r (R := R) n m 1 (by omega)

private lemma sum_neg_one_pow_choose_three_mul_add_r (n m r : ℕ) (hr : r < 3) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ k * ((m + 1).choose (3 * k + r) : ℝ) * ((m + n - k).choose m : ℝ) =
      ∑ k ∈ Finset.Icc 0 (3 * n + r),
        Real.cos ((2 * (k : ℝ) - (r : ℝ)) / 3 * Real.pi) *
          ((m + 3 * n + r - k).choose m : ℝ) * ((m + k).choose m : ℝ) := by
  have hdiv : (3 * n + r) / 3 = n := by omega
  have h := sum_neg_one_pow_qBinom_mul_qBinom_cube (1 : ℝ) (3 * n + r) m
  rw [hdiv] at h
  simp only [one_pow, mul_one, qBinom_one_left] at h
  rw [sum_Icc_zero_reflect n] at h
  have hlhs :
      (∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ (n - k) * ((m + 1).choose (3 * n + r - 3 * (n - k)) : ℝ) *
          ((m + (n - k)).choose m : ℝ)) =
      (-1 : ℝ) ^ n * ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ k * ((m + 1).choose (3 * k + r) : ℝ) * ((m + n - k).choose m : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [neg_one_pow_sub hkn, show 3 * n + r - 3 * (n - k) = 3 * k + r by omega,
      show m + (n - k) = m + n - k by omega]
    ring
  have hrhs :
      (∑ k ∈ Finset.Icc 0 (3 * n + r),
        Real.cos ((2 * (k : ℝ) - ((3 * n + r : ℕ) : ℝ)) / 3 * Real.pi) *
          ((m + (3 * n + r) - k).choose m : ℝ) * ((m + k).choose m : ℝ)) =
      (-1 : ℝ) ^ n * ∑ k ∈ Finset.Icc 0 (3 * n + r),
        Real.cos ((2 * (k : ℝ) - (r : ℝ)) / 3 * Real.pi) *
          ((m + 3 * n + r - k).choose m : ℝ) * ((m + k).choose m : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hangle :
        (2 * (k : ℝ) - ((3 * n + r : ℕ) : ℝ)) / 3 * Real.pi =
          (2 * (k : ℝ) - (r : ℝ)) / 3 * Real.pi - (n : ℝ) * Real.pi := by
      push_cast
      ring
    rw [hangle, cos_sub_nat_mul_pi, show m + (3 * n + r) - k = m + 3 * n + r - k by omega]
    ring
  rw [hlhs, hrhs] at h
  have h' := eq_of_neg_one_pow_mul_eq n h
  calc
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ k * ((m + 1).choose (3 * k + r) : ℝ) * ((m + n - k).choose m : ℝ)
      = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * ∑ k ∈ Finset.Icc 0 (3 * n + r),
          Real.cos ((2 * (k : ℝ) - (r : ℝ)) / 3 * Real.pi) *
            ((m + 3 * n + r - k).choose m : ℝ) * ((m + k).choose m : ℝ)) := h'
    _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ∑ k ∈ Finset.Icc 0 (3 * n + r),
          Real.cos ((2 * (k : ℝ) - (r : ℝ)) / 3 * Real.pi) *
            ((m + 3 * n + r - k).choose m : ℝ) * ((m + k).choose m : ℝ) := by
          rw [mul_assoc]
    _ = ∑ k ∈ Finset.Icc 0 (3 * n + r),
          Real.cos ((2 * (k : ℝ) - (r : ℝ)) / 3 * Real.pi) *
            ((m + 3 * n + r - k).choose m : ℝ) * ((m + k).choose m : ℝ) := by
          rw [neg_one_pow_mul_self, one_mul]

/-- Residue-$0$ mod-$3$ alternating binomial identity over `ℝ`:
$\sum_{k=0}^n (-1)^k \binom{m+1}{3k} \binom{m+n-k}{m} =
\sum_{k=0}^{3n} \cos\left(\frac{2k}{3}\pi\right) \binom{m+3n-k}{m} \binom{m+k}{m}$. -/
theorem sum_neg_one_pow_choose_three_mul_mul_choose (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ k * ((m + 1).choose (3 * k) : ℝ) * ((m + n - k).choose m : ℝ) =
      ∑ k ∈ Finset.Icc 0 (3 * n),
        Real.cos (2 * (k : ℝ) / 3 * Real.pi) *
          ((m + 3 * n - k).choose m : ℝ) * ((m + k).choose m : ℝ) := by
  simpa using sum_neg_one_pow_choose_three_mul_add_r n m 0 (by omega)

/-- Residue-$1$ mod-$3$ alternating binomial identity over `ℝ`:
$\sum_{k=0}^n (-1)^k \binom{m+1}{3k+1} \binom{m+n-k}{m} =
\sum_{k=0}^{3n+1} \cos\left(\frac{2k-1}{3}\pi\right) \binom{m+3n+1-k}{m} \binom{m+k}{m}$. -/
theorem sum_neg_one_pow_choose_three_mul_add_one_mul_choose (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ k * ((m + 1).choose (3 * k + 1) : ℝ) * ((m + n - k).choose m : ℝ) =
      ∑ k ∈ Finset.Icc 0 (3 * n + 1),
        Real.cos ((2 * (k : ℝ) - 1) / 3 * Real.pi) *
          ((m + 3 * n + 1 - k).choose m : ℝ) * ((m + k).choose m : ℝ) := by
  simpa using sum_neg_one_pow_choose_three_mul_add_r n m 1 (by omega)

/-- Residue-$2$ mod-$3$ alternating binomial identity over `ℝ`:
$\sum_{k=0}^n (-1)^k \binom{m+1}{3k+2} \binom{m+n-k}{m} =
\sum_{k=0}^{3n+2} \cos\left(\frac{2k-2}{3}\pi\right) \binom{m+3n+2-k}{m} \binom{m+k}{m}$. -/
theorem sum_neg_one_pow_choose_three_mul_add_two_mul_choose (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ k * ((m + 1).choose (3 * k + 2) : ℝ) * ((m + n - k).choose m : ℝ) =
      ∑ k ∈ Finset.Icc 0 (3 * n + 2),
        Real.cos ((2 * (k : ℝ) - 2) / 3 * Real.pi) *
          ((m + 3 * n + 2 - k).choose m : ℝ) * ((m + k).choose m : ℝ) := by
  simpa using sum_neg_one_pow_choose_three_mul_add_r n m 2 (by omega)

private lemma sum_neg_one_pow_choose_add_three_mul_add_r (n m r : ℕ) (hr : r < 3) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ k * ((m + 3 * k + r).choose m : ℝ) * ((m + 1).choose (n - k) : ℝ) =
      ∑ k ∈ Finset.Icc 0 (3 * n + r),
        Real.cos ((2 * (k : ℝ) - (r : ℝ)) / 3 * Real.pi) *
          ((m + 1).choose (3 * n + r - k) : ℝ) * ((m + 1).choose k : ℝ) := by
  have hdiv : (3 * n + r) / 3 = n := by omega
  have h := sum_neg_one_pow_qBinom_mul_qBinom_cube_alt (1 : ℝ) (3 * n + r) m
  rw [hdiv] at h
  simp only [one_pow, mul_one, qBinom_one_left] at h
  rw [sum_Icc_zero_reflect n] at h
  have hlhs :
      (∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ (n - k) * ((m + (3 * n + r) - 3 * (n - k)).choose m : ℝ) *
          ((m + 1).choose (n - k) : ℝ)) =
      (-1 : ℝ) ^ n * ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ k * ((m + 3 * k + r).choose m : ℝ) * ((m + 1).choose (n - k) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [neg_one_pow_sub hkn, show m + (3 * n + r) - 3 * (n - k) = m + 3 * k + r by omega]
    ring
  have hrhs :
      (∑ k ∈ Finset.Icc 0 (3 * n + r),
        Real.cos ((2 * (k : ℝ) - ((3 * n + r : ℕ) : ℝ)) / 3 * Real.pi) *
          ((m + 1).choose (3 * n + r - k) : ℝ) * ((m + 1).choose k : ℝ)) =
      (-1 : ℝ) ^ n * ∑ k ∈ Finset.Icc 0 (3 * n + r),
        Real.cos ((2 * (k : ℝ) - (r : ℝ)) / 3 * Real.pi) *
          ((m + 1).choose (3 * n + r - k) : ℝ) * ((m + 1).choose k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hangle :
        (2 * (k : ℝ) - ((3 * n + r : ℕ) : ℝ)) / 3 * Real.pi =
          (2 * (k : ℝ) - (r : ℝ)) / 3 * Real.pi - (n : ℝ) * Real.pi := by
      push_cast
      ring
    rw [hangle, cos_sub_nat_mul_pi]
    ring
  rw [hlhs, hrhs] at h
  have h' := eq_of_neg_one_pow_mul_eq n h
  calc
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ k * ((m + 3 * k + r).choose m : ℝ) * ((m + 1).choose (n - k) : ℝ)
      = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * ∑ k ∈ Finset.Icc 0 (3 * n + r),
          Real.cos ((2 * (k : ℝ) - (r : ℝ)) / 3 * Real.pi) *
            ((m + 1).choose (3 * n + r - k) : ℝ) * ((m + 1).choose k : ℝ)) := h'
    _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ∑ k ∈ Finset.Icc 0 (3 * n + r),
          Real.cos ((2 * (k : ℝ) - (r : ℝ)) / 3 * Real.pi) *
            ((m + 1).choose (3 * n + r - k) : ℝ) * ((m + 1).choose k : ℝ) := by
          rw [mul_assoc]
    _ = ∑ k ∈ Finset.Icc 0 (3 * n + r),
          Real.cos ((2 * (k : ℝ) - (r : ℝ)) / 3 * Real.pi) *
            ((m + 1).choose (3 * n + r - k) : ℝ) * ((m + 1).choose k : ℝ) := by
          rw [neg_one_pow_mul_self, one_mul]

/-- Alternate residue-$0$ mod-$3$ alternating binomial identity over `ℝ`:
$\sum_{k=0}^n (-1)^k \binom{m+3k}{m} \binom{m+1}{n-k} =
\sum_{k=0}^{3n} \cos\left(\frac{2k}{3}\pi\right) \binom{m+1}{3n-k} \binom{m+1}{k}$. -/
theorem sum_neg_one_pow_choose_add_three_mul_mul_choose (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ k * ((m + 3 * k).choose m : ℝ) * ((m + 1).choose (n - k) : ℝ) =
      ∑ k ∈ Finset.Icc 0 (3 * n),
        Real.cos (2 * (k : ℝ) / 3 * Real.pi) *
          ((m + 1).choose (3 * n - k) : ℝ) * ((m + 1).choose k : ℝ) := by
  simpa using sum_neg_one_pow_choose_add_three_mul_add_r n m 0 (by omega)

/-- Alternate residue-$1$ mod-$3$ alternating binomial identity over `ℝ`:
$\sum_{k=0}^n (-1)^k \binom{m+3k+1}{m} \binom{m+1}{n-k} =
\sum_{k=0}^{3n+1} \cos\left(\frac{2k-1}{3}\pi\right) \binom{m+1}{3n+1-k} \binom{m+1}{k}$. -/
theorem sum_neg_one_pow_choose_add_three_mul_add_one_mul_choose (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ k * ((m + 3 * k + 1).choose m : ℝ) * ((m + 1).choose (n - k) : ℝ) =
      ∑ k ∈ Finset.Icc 0 (3 * n + 1),
        Real.cos ((2 * (k : ℝ) - 1) / 3 * Real.pi) *
          ((m + 1).choose (3 * n + 1 - k) : ℝ) * ((m + 1).choose k : ℝ) := by
  simpa using sum_neg_one_pow_choose_add_three_mul_add_r n m 1 (by omega)

/-- Alternate residue-$2$ mod-$3$ alternating binomial identity over `ℝ`:
$\sum_{k=0}^n (-1)^k \binom{m+3k+2}{m} \binom{m+1}{n-k} =
\sum_{k=0}^{3n+2} \cos\left(\frac{2k-2}{3}\pi\right) \binom{m+1}{3n+2-k} \binom{m+1}{k}$. -/
theorem sum_neg_one_pow_choose_add_three_mul_add_two_mul_choose (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ k * ((m + 3 * k + 2).choose m : ℝ) * ((m + 1).choose (n - k) : ℝ) =
      ∑ k ∈ Finset.Icc 0 (3 * n + 2),
        Real.cos ((2 * (k : ℝ) - 2) / 3 * Real.pi) *
          ((m + 1).choose (3 * n + 2 - k) : ℝ) * ((m + 1).choose k : ℝ) := by
  simpa using sum_neg_one_pow_choose_add_three_mul_add_r n m 2 (by omega)

private lemma sum_choose_four_mul_add_r_lo {R : Type*} [CommRing R] (n m r : ℕ) (hr : r < 2) :
    ∑ k ∈ Finset.Icc 0 n,
        ((m + 1).choose (4 * k + r) : R) * ((m + n - k).choose m : R) =
      ∑ k ∈ Finset.Icc 0 (2 * n),
        (-1 : R) ^ k * ((m + 2 * k + r).choose m : R) * ((m + 2 * n - k).choose m : R) := by
  have hdiv4 : (4 * n + r) / 4 = n := by omega
  have hdiv2 : (4 * n + r) / 2 = 2 * n := by omega
  have h := sum_qBinom_mul_qBinom_quart (1 : R) (4 * n + r) m
  rw [hdiv4, hdiv2] at h
  simp only [one_pow, one_mul, qBinom_one_left] at h
  rw [sum_Icc_zero_reflect n, sum_Icc_zero_reflect (2 * n)] at h
  have hlhs :
      (∑ k ∈ Finset.Icc 0 n,
        ((m + 1).choose (4 * n + r - 4 * (n - k)) : R) * ((m + (n - k)).choose m : R)) =
      ∑ k ∈ Finset.Icc 0 n,
        ((m + 1).choose (4 * k + r) : R) * ((m + n - k).choose m : R) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [show 4 * n + r - 4 * (n - k) = 4 * k + r by omega, show m + (n - k) = m + n - k by omega]
  have hrhs :
      (∑ k ∈ Finset.Icc 0 (2 * n),
        (-1 : R) ^ (2 * n - k) * ((m + (4 * n + r) - 2 * (2 * n - k)).choose m : R) *
          ((m + (2 * n - k)).choose m : R)) =
      ∑ k ∈ Finset.Icc 0 (2 * n),
        (-1 : R) ^ k * ((m + 2 * k + r).choose m : R) * ((m + 2 * n - k).choose m : R) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2n : k ≤ 2 * n := (Finset.mem_Icc.mp hk).2
    have heven : (-1 : R) ^ (2 * n) = 1 := (even_two_mul n).neg_one_pow
    rw [neg_one_pow_sub hk2n, heven, one_mul,
      show m + (4 * n + r) - 2 * (2 * n - k) = m + 2 * k + r by omega,
      show m + (2 * n - k) = m + 2 * n - k by omega]
  rw [hlhs, hrhs] at h
  exact h

private lemma sum_choose_four_mul_add_r_hi {R : Type*} [CommRing R] (n m s : ℕ) (hs : s < 2) :
    ∑ k ∈ Finset.Icc 0 n,
        ((m + 1).choose (4 * k + s + 2) : R) * ((m + n - k).choose m : R) =
      ∑ k ∈ Finset.Icc 0 (2 * n + 1),
        (-1 : R) ^ (k + 1) * ((m + 2 * k + s).choose m : R) *
          ((m + 2 * n + 1 - k).choose m : R) := by
  have hdiv4 : (4 * n + s + 2) / 4 = n := by omega
  have hdiv2 : (4 * n + s + 2) / 2 = 2 * n + 1 := by omega
  have h := sum_qBinom_mul_qBinom_quart (1 : R) (4 * n + s + 2) m
  rw [hdiv4, hdiv2] at h
  simp only [one_pow, one_mul, qBinom_one_left] at h
  rw [sum_Icc_zero_reflect n, sum_Icc_zero_reflect (2 * n + 1)] at h
  have hlhs :
      (∑ k ∈ Finset.Icc 0 n,
        ((m + 1).choose (4 * n + s + 2 - 4 * (n - k)) : R) * ((m + (n - k)).choose m : R)) =
      ∑ k ∈ Finset.Icc 0 n,
        ((m + 1).choose (4 * k + s + 2) : R) * ((m + n - k).choose m : R) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [show 4 * n + s + 2 - 4 * (n - k) = 4 * k + s + 2 by omega,
      show m + (n - k) = m + n - k by omega]
  have hrhs :
      (∑ k ∈ Finset.Icc 0 (2 * n + 1),
        (-1 : R) ^ (2 * n + 1 - k) * ((m + (4 * n + s + 2) - 2 * (2 * n + 1 - k)).choose m : R) *
          ((m + (2 * n + 1 - k)).choose m : R)) =
      ∑ k ∈ Finset.Icc 0 (2 * n + 1),
        (-1 : R) ^ (k + 1) * ((m + 2 * k + s).choose m : R) *
          ((m + 2 * n + 1 - k).choose m : R) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2n1 : k ≤ 2 * n + 1 := (Finset.mem_Icc.mp hk).2
    have hodd : (-1 : R) ^ (2 * n + 1) = -1 := (Odd.neg_one_pow ⟨n, rfl⟩)
    rw [neg_one_pow_sub hk2n1, hodd,
      show m + (4 * n + s + 2) - 2 * (2 * n + 1 - k) = m + 2 * k + s by omega,
      show m + (2 * n + 1 - k) = m + 2 * n + 1 - k by omega, pow_succ]
    ring
  rw [hlhs, hrhs] at h
  exact h

/-- Residue-$0$ mod-$4$ binomial identity over any commutative ring `R`:
$\sum_{k=0}^n \binom{m+1}{4k} \binom{m+n-k}{m} =
\sum_{k=0}^{2n} (-1)^k \binom{m+2k}{m} \binom{m+2n-k}{m}$. -/
theorem sum_choose_four_mul_mul_choose {R : Type*} [CommRing R] (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, ((m + 1).choose (4 * k) : R) * ((m + n - k).choose m : R) =
      ∑ k ∈ Finset.Icc 0 (2 * n),
        (-1 : R) ^ k * ((m + 2 * k).choose m : R) * ((m + 2 * n - k).choose m : R) := by
  simpa using sum_choose_four_mul_add_r_lo (R := R) n m 0 (by omega)

/-- Residue-$1$ mod-$4$ binomial identity over any commutative ring `R`:
$\sum_{k=0}^n \binom{m+1}{4k+1} \binom{m+n-k}{m} =
\sum_{k=0}^{2n} (-1)^k \binom{m+2k+1}{m} \binom{m+2n-k}{m}$. -/
theorem sum_choose_four_mul_add_one_mul_choose {R : Type*} [CommRing R] (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, ((m + 1).choose (4 * k + 1) : R) * ((m + n - k).choose m : R) =
      ∑ k ∈ Finset.Icc 0 (2 * n),
        (-1 : R) ^ k * ((m + 2 * k + 1).choose m : R) * ((m + 2 * n - k).choose m : R) :=
  sum_choose_four_mul_add_r_lo (R := R) n m 1 (by omega)

/-- Residue-$2$ mod-$4$ binomial identity over any commutative ring `R`:
$\sum_{k=0}^n \binom{m+1}{4k+2} \binom{m+n-k}{m} =
\sum_{k=0}^{2n+1} (-1)^{k+1} \binom{m+2k}{m} \binom{m+2n+1-k}{m}$. -/
theorem sum_choose_four_mul_add_two_mul_choose {R : Type*} [CommRing R] (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, ((m + 1).choose (4 * k + 2) : R) * ((m + n - k).choose m : R) =
      ∑ k ∈ Finset.Icc 0 (2 * n + 1),
        (-1 : R) ^ (k + 1) * ((m + 2 * k).choose m : R) * ((m + 2 * n + 1 - k).choose m : R) := by
  simpa using sum_choose_four_mul_add_r_hi (R := R) n m 0 (by omega)

/-- Residue-$3$ mod-$4$ binomial identity over any commutative ring `R`:
$\sum_{k=0}^n \binom{m+1}{4k+3} \binom{m+n-k}{m} =
\sum_{k=0}^{2n+1} (-1)^{k+1} \binom{m+2k+1}{m} \binom{m+2n+1-k}{m}$. -/
theorem sum_choose_four_mul_add_three_mul_choose {R : Type*} [CommRing R] (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, ((m + 1).choose (4 * k + 3) : R) * ((m + n - k).choose m : R) =
      ∑ k ∈ Finset.Icc 0 (2 * n + 1),
        (-1 : R) ^ (k + 1) * ((m + 2 * k + 1).choose m : R) *
          ((m + 2 * n + 1 - k).choose m : R) :=
  sum_choose_four_mul_add_r_hi (R := R) n m 1 (by omega)

private lemma sum_neg_one_pow_choose_add_four_mul_add_r_lo {R : Type*} [CommRing R] (n m r : ℕ)
    (hr : r < 2) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ k * ((m + 4 * k + r).choose m : R) * ((m + 1).choose (n - k) : R) =
      (-1 : R) ^ n * ∑ k ∈ Finset.Icc 0 (2 * n),
        ((m + 1).choose (2 * k + r) : R) * ((m + 1).choose (2 * n - k) : R) := by
  have hdiv4 : (4 * n + r) / 4 = n := by omega
  have hdiv2 : (4 * n + r) / 2 = 2 * n := by omega
  have h := sum_neg_one_pow_qBinom_mul_qBinom_quart (1 : R) (4 * n + r) m
  rw [hdiv4, hdiv2] at h
  simp only [one_pow, mul_one, one_mul, qBinom_one_left] at h
  rw [sum_Icc_zero_reflect n, sum_Icc_zero_reflect (2 * n)] at h
  have hlhs :
      (∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ (n - k) * ((m + (4 * n + r) - 4 * (n - k)).choose m : R) *
          ((m + 1).choose (n - k) : R)) =
      (-1 : R) ^ n * ∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ k * ((m + 4 * k + r).choose m : R) * ((m + 1).choose (n - k) : R) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [neg_one_pow_sub hkn, show m + (4 * n + r) - 4 * (n - k) = m + 4 * k + r by omega]
    ring
  have hrhs :
      (∑ k ∈ Finset.Icc 0 (2 * n),
        ((m + 1).choose (4 * n + r - 2 * (2 * n - k)) : R) *
          ((m + 1).choose (2 * n - k) : R)) =
      ∑ k ∈ Finset.Icc 0 (2 * n),
        ((m + 1).choose (2 * k + r) : R) * ((m + 1).choose (2 * n - k) : R) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2n : k ≤ 2 * n := (Finset.mem_Icc.mp hk).2
    rw [show 4 * n + r - 2 * (2 * n - k) = 2 * k + r by omega]
  rw [hlhs, hrhs] at h
  exact eq_of_neg_one_pow_mul_eq n h

private lemma sum_neg_one_pow_choose_add_four_mul_add_r_hi {R : Type*} [CommRing R] (n m s : ℕ)
    (hs : s < 2) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ k * ((m + 4 * k + s + 2).choose m : R) * ((m + 1).choose (n - k) : R) =
      (-1 : R) ^ n * ∑ k ∈ Finset.Icc 0 (2 * n + 1),
        ((m + 1).choose (2 * k + s) : R) * ((m + 1).choose (2 * n + 1 - k) : R) := by
  have hdiv4 : (4 * n + s + 2) / 4 = n := by omega
  have hdiv2 : (4 * n + s + 2) / 2 = 2 * n + 1 := by omega
  have h := sum_neg_one_pow_qBinom_mul_qBinom_quart (1 : R) (4 * n + s + 2) m
  rw [hdiv4, hdiv2] at h
  simp only [one_pow, mul_one, one_mul, qBinom_one_left] at h
  rw [sum_Icc_zero_reflect n, sum_Icc_zero_reflect (2 * n + 1)] at h
  have hlhs :
      (∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ (n - k) * ((m + (4 * n + s + 2) - 4 * (n - k)).choose m : R) *
          ((m + 1).choose (n - k) : R)) =
      (-1 : R) ^ n * ∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ k * ((m + 4 * k + s + 2).choose m : R) * ((m + 1).choose (n - k) : R) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [neg_one_pow_sub hkn, show m + (4 * n + s + 2) - 4 * (n - k) = m + 4 * k + s + 2 by omega]
    ring
  have hrhs :
      (∑ k ∈ Finset.Icc 0 (2 * n + 1),
        ((m + 1).choose (4 * n + s + 2 - 2 * (2 * n + 1 - k)) : R) *
          ((m + 1).choose (2 * n + 1 - k) : R)) =
      ∑ k ∈ Finset.Icc 0 (2 * n + 1),
        ((m + 1).choose (2 * k + s) : R) * ((m + 1).choose (2 * n + 1 - k) : R) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2n1 : k ≤ 2 * n + 1 := (Finset.mem_Icc.mp hk).2
    rw [show 4 * n + s + 2 - 2 * (2 * n + 1 - k) = 2 * k + s by omega]
  rw [hlhs, hrhs] at h
  exact eq_of_neg_one_pow_mul_eq n h

/-- Alternating residue-$0$ mod-$4$ binomial identity over any commutative ring `R`:
$\sum_{k=0}^n (-1)^k \binom{m+4k}{m} \binom{m+1}{n-k} =
(-1)^n \sum_{k=0}^{2n} \binom{m+1}{2k} \binom{m+1}{2n-k}$. -/
theorem sum_neg_one_pow_choose_add_four_mul_mul_choose {R : Type*} [CommRing R] (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ k * ((m + 4 * k).choose m : R) * ((m + 1).choose (n - k) : R) =
      (-1 : R) ^ n * ∑ k ∈ Finset.Icc 0 (2 * n),
        ((m + 1).choose (2 * k) : R) * ((m + 1).choose (2 * n - k) : R) := by
  simpa using sum_neg_one_pow_choose_add_four_mul_add_r_lo (R := R) n m 0 (by omega)

/-- Alternating residue-$1$ mod-$4$ binomial identity over any commutative ring `R`:
$\sum_{k=0}^n (-1)^k \binom{m+4k+1}{m} \binom{m+1}{n-k} =
(-1)^n \sum_{k=0}^{2n} \binom{m+1}{2k+1} \binom{m+1}{2n-k}$. -/
theorem sum_neg_one_pow_choose_add_four_mul_add_one_mul_choose {R : Type*} [CommRing R]
    (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ k * ((m + 4 * k + 1).choose m : R) * ((m + 1).choose (n - k) : R) =
      (-1 : R) ^ n * ∑ k ∈ Finset.Icc 0 (2 * n),
        ((m + 1).choose (2 * k + 1) : R) * ((m + 1).choose (2 * n - k) : R) :=
  sum_neg_one_pow_choose_add_four_mul_add_r_lo (R := R) n m 1 (by omega)

/-- Alternating residue-$2$ mod-$4$ binomial identity over any commutative ring `R`:
$\sum_{k=0}^n (-1)^k \binom{m+4k+2}{m} \binom{m+1}{n-k} =
(-1)^n \sum_{k=0}^{2n+1} \binom{m+1}{2k} \binom{m+1}{2n+1-k}$. -/
theorem sum_neg_one_pow_choose_add_four_mul_add_two_mul_choose {R : Type*} [CommRing R]
    (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ k * ((m + 4 * k + 2).choose m : R) * ((m + 1).choose (n - k) : R) =
      (-1 : R) ^ n * ∑ k ∈ Finset.Icc 0 (2 * n + 1),
        ((m + 1).choose (2 * k) : R) * ((m + 1).choose (2 * n + 1 - k) : R) := by
  simpa using sum_neg_one_pow_choose_add_four_mul_add_r_hi (R := R) n m 0 (by omega)

/-- Alternating residue-$3$ mod-$4$ binomial identity over any commutative ring `R`:
$\sum_{k=0}^n (-1)^k \binom{m+4k+3}{m} \binom{m+1}{n-k} =
(-1)^n \sum_{k=0}^{2n+1} \binom{m+1}{2k+1} \binom{m+1}{2n+1-k}$. -/
theorem sum_neg_one_pow_choose_add_four_mul_add_three_mul_choose {R : Type*} [CommRing R]
    (n m : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : R) ^ k * ((m + 4 * k + 3).choose m : R) * ((m + 1).choose (n - k) : R) =
      (-1 : R) ^ n * ∑ k ∈ Finset.Icc 0 (2 * n + 1),
        ((m + 1).choose (2 * k + 1) : R) * ((m + 1).choose (2 * n + 1 - k) : R) :=
  sum_neg_one_pow_choose_add_four_mul_add_r_hi (R := R) n m 1 (by omega)

/-- First triple-product binomial triangular identity over any commutative ring `R`:
$\sum_{k=0}^n \sum_{l=0}^{n-k} (-1)^k \binom{p+n-k-l}{p} \binom{m+1}{k} \binom{m+l}{m}
= \binom{p+n}{p}$. -/
theorem sum_triangle_choose_triple_fst {R : Type*} [CommRing R] (n m p : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ k * ((p + n - k - l).choose p : R) *
          ((m + 1).choose k : R) * ((m + l).choose m : R) =
      ((p + n).choose p : R) := by
  have h := sum_triangle_qBinom_triple_fst (1 : R) 1 1 1 n m p
  simpa only [one_pow, mul_one, one_mul, qBinom_one_left] using h

/-- Second triple-product binomial triangular identity over any commutative ring `R`:
$\sum_{k=0}^n \sum_{l=0}^{n-k} (-1)^l \binom{p+n-k-l}{p} \binom{m+1}{k} \binom{m+l}{m}
= \binom{p+n}{p}$. -/
theorem sum_triangle_choose_triple_snd {R : Type*} [CommRing R] (n m p : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ l * ((p + n - k - l).choose p : R) *
          ((m + 1).choose k : R) * ((m + l).choose m : R) =
      ((p + n).choose p : R) := by
  have h := sum_triangle_qBinom_triple_snd (1 : R) 1 1 1 n m p
  simpa only [one_pow, mul_one, one_mul, qBinom_one_left] using h

/-- Third triple-product binomial triangular identity over any commutative ring `R`:
$\sum_{k=0}^n \sum_{l=0}^{n-k} (-1)^k \binom{p}{n-k-l} \binom{m+1}{k} \binom{m+l}{m}
= \binom{p}{n}$. -/
theorem sum_triangle_choose_triple_third {R : Type*} [CommRing R] (n m p : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ k * (p.choose (n - k - l) : R) *
          ((m + 1).choose k : R) * ((m + l).choose m : R) =
      (p.choose n : R) := by
  have h := sum_triangle_qBinom_triple_third (1 : R) 1 1 1 n m p
  simpa only [one_pow, mul_one, one_mul, qBinom_one_left] using h

/-- Fourth triple-product binomial triangular identity over any commutative ring `R`:
$\sum_{k=0}^n \sum_{l=0}^{n-k} (-1)^l \binom{p}{n-k-l} \binom{m+1}{k} \binom{m+l}{m}
= \binom{p}{n}$. -/
theorem sum_triangle_choose_triple_fourth {R : Type*} [CommRing R] (n m p : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, ∑ l ∈ Finset.Icc 0 (n - k),
        (-1 : R) ^ l * (p.choose (n - k - l) : R) *
          ((m + 1).choose k : R) * ((m + l).choose m : R) =
      (p.choose n : R) := by
  have h := sum_triangle_qBinom_triple_fourth (1 : R) 1 1 1 n m p
  simpa only [one_pow, mul_one, one_mul, qBinom_one_left] using h

end Papers.arxiv_2206_05062
