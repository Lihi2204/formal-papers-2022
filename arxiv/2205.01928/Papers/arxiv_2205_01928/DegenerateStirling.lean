module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   involving degenerate Stirling numbers associated with several degenerate polynomials and
   numbers", arXiv:2205.01928, https://arxiv.org/abs/2205.01928, DOI:
   https://doi.org/10.1134/S1061920823010041. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01928.DegenerateExpLog

/-!
# Kim--Kim Degenerate Stirling Numbers and Generating Functions (Kim--Kim Sections 1--2)

Formalization of Kim--Kim degenerate Stirling numbers of the first and second kinds
$S_{1, \lambda}(n, k)$ and $S_{2, \lambda}(n, k)$, Pochhammer basis transitions, orthogonality
and linear inversion, exponential generating functions, and formal power-series substitution
coefficient extraction from Sections 1--2 (eqs. (10)--(12), (25), (51)) of Taekyun Kim and Dae San
Kim, *"Some identities involving degenerate Stirling numbers associated with several degenerate
polynomials and numbers"* (`arXiv:2205.01928`).

## Main declarations

- `Papers.arxiv_2205_01928.stirlingFirst`, `Papers.arxiv_2205_01928.stirlingSecond`,
  `Papers.arxiv_2205_01928.stirlingSecond_succ_succ`,
  `Papers.arxiv_2205_01928.map_stirlingFirst`, `Papers.arxiv_2205_01928.map_stirlingSecond`,
  `Papers.arxiv_2205_01928.stirlingFirst_zero_left`,
  `Papers.arxiv_2205_01928.stirlingSecond_zero_left`: Kim--Kim degenerate Stirling numbers of
  both kinds and recurrences.
- `Papers.arxiv_2205_01928.descPochhammer_eq_sum_stirlingFirst`,
  `Papers.arxiv_2205_01928.descFactorial_eq_sum_stirlingFirst`,
  `Papers.arxiv_2205_01928.degenerateDescPochhammer_eq_sum_stirlingSecond`,
  `Papers.arxiv_2205_01928.degenerateDescFactorial_eq_sum_stirlingSecond`: basis transition
  formulas.
- `Papers.arxiv_2205_01928.sum_stirlingFirst_mul_stirlingSecond`,
  `Papers.arxiv_2205_01928.sum_stirlingSecond_mul_stirlingFirst`,
  `Papers.arxiv_2205_01928.stirling_inversion_iff`: orthogonality and linear inversion.
- `Papers.arxiv_2205_01928.stirlingFirstEGF`, `Papers.arxiv_2205_01928.stirlingSecondEGF`,
  `Papers.arxiv_2205_01928.logOneAddSeries_pow_eq_factorial_smul_stirlingFirstEGF`,
  `Papers.arxiv_2205_01928.degExp_sub_one_pow_eq_factorial_smul_stirlingSecondEGF`,
  `Papers.arxiv_2205_01928.factorial_mul_coeff_subst_degExp_sub_one`,
  `Papers.arxiv_2205_01928.factorial_mul_coeff_subst_one_sub_degExp`,
  `Papers.arxiv_2205_01928.factorial_mul_coeff_subst_logOneAddSeries`,
  `Papers.arxiv_2205_01928.factorial_mul_coeff_subst_logOneSubSeries`,
  `Papers.arxiv_2205_01928.exists_degStirling_witness`: exponential generating functions,
  substitution coefficient extraction formulas, and non-vacuity witness.

## Source correspondence (`main.tex`)

- Eq. (10): `stirlingFirst`, `descPochhammer_eq_sum_stirlingFirst`,
  `descFactorial_eq_sum_stirlingFirst`.
- Eq. (11): `stirlingSecond`, `degenerateDescPochhammer_eq_sum_stirlingSecond`,
  `degenerateDescFactorial_eq_sum_stirlingSecond`, `stirling_inversion_iff`.
- Eqs. (12) & (51): `stirlingSecond_succ_succ`.
- Eq. (25): `stirlingFirstEGF`,
  `logOneAddSeries_pow_eq_factorial_smul_stirlingFirstEGF`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_01928

open Finset Polynomial
open scoped PowerSeries

/-! ### Kim--Kim degenerate Stirling numbers of both kinds -/

section DegenerateStirlingNumbers

variable {A : Type*} [CommRing A]

/-- Kim--Kim degenerate Stirling numbers of the first kind $S_{1, \lambda}(n, k)$. -/
def stirlingFirst (lam : A) : ℕ → ℕ → A
  | 0, 0 => 1 | _ + 1, 0 => 0 | 0, _ + 1 => 0
  | n + 1, k + 1 =>
    stirlingFirst lam n k + ((k + 1 : A) * lam - (n : A)) * stirlingFirst lam n (k + 1)

/-- Kim--Kim degenerate Stirling numbers of the second kind $S_{2, \lambda}(n, k)$. -/
def stirlingSecond (lam : A) : ℕ → ℕ → A
  | 0, 0 => 1 | _ + 1, 0 => 0 | 0, _ + 1 => 0
  | n + 1, k + 1 =>
    stirlingSecond lam n k + ((k + 1 : A) - (n : A) * lam) * stirlingSecond lam n (k + 1)

/-- Definitional unfolding of `stirlingFirst`. -/
theorem stirlingFirst_def (lam : A) (n k : ℕ) : stirlingFirst lam n k = match n, k with
    | 0, 0 => 1 | _ + 1, 0 => 0 | 0, _ + 1 => 0
    | n + 1, k + 1 =>
      stirlingFirst lam n k + ((k + 1 : A) * lam - (n : A)) * stirlingFirst lam n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Definitional unfolding of `stirlingSecond`. -/
theorem stirlingSecond_def (lam : A) (n k : ℕ) : stirlingSecond lam n k = match n, k with
    | 0, 0 => 1 | _ + 1, 0 => 0 | 0, _ + 1 => 0
    | n + 1, k + 1 =>
      stirlingSecond lam n k + ((k + 1 : A) - (n : A) * lam) * stirlingSecond lam n (k + 1) := by
  cases n <;> cases k <;> rfl

theorem stirlingFirst_zero_zero (lam : A) : stirlingFirst lam 0 0 = 1 := rfl
@[simp, grind =] theorem stirlingFirst_zero_succ (lam : A) (k : ℕ) :
    stirlingFirst lam 0 (k + 1) = 0 := rfl
@[simp, grind =] theorem stirlingFirst_succ_zero (lam : A) (n : ℕ) :
    stirlingFirst lam (n + 1) 0 = 0 := rfl

theorem stirlingSecond_zero_zero (lam : A) : stirlingSecond lam 0 0 = 1 := rfl
@[simp, grind =] theorem stirlingSecond_zero_succ (lam : A) (k : ℕ) :
    stirlingSecond lam 0 (k + 1) = 0 := rfl
@[simp, grind =] theorem stirlingSecond_succ_zero (lam : A) (n : ℕ) :
    stirlingSecond lam (n + 1) 0 = 0 := rfl

/-- Triangular recurrence for `stirlingFirst`. -/
theorem stirlingFirst_succ_succ (lam : A) (n k : ℕ) : stirlingFirst lam (n + 1) (k + 1) =
    stirlingFirst lam n k + ((k + 1 : A) * lam - (n : A)) * stirlingFirst lam n (k + 1) := rfl

/-- Triangular recurrence (eqs. (12), (51)) for `stirlingSecond`. -/
theorem stirlingSecond_succ_succ (lam : A) (n k : ℕ) : stirlingSecond lam (n + 1) (k + 1) =
    stirlingSecond lam n k + ((k + 1 : A) - (n : A) * lam) * stirlingSecond lam n (k + 1) := rfl

theorem stirlingFirst_eq_zero_of_lt (lam : A) {n k : ℕ} (h : n < k) :
    stirlingFirst lam n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h; simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [stirlingFirst_succ_succ, ih (by omega), ih (by omega)]; simp

theorem stirlingSecond_eq_zero_of_lt (lam : A) {n k : ℕ} (h : n < k) :
    stirlingSecond lam n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h; simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [stirlingSecond_succ_succ, ih (by omega), ih (by omega)]; simp

@[simp, grind =] theorem stirlingFirst_self (lam : A) (n : ℕ) : stirlingFirst lam n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stirlingFirst_succ_succ, stirlingFirst_eq_zero_of_lt lam n.lt_succ_self, ih]; simp

@[simp, grind =] theorem stirlingSecond_self (lam : A) (n : ℕ) : stirlingSecond lam n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stirlingSecond_succ_succ, stirlingSecond_eq_zero_of_lt lam n.lt_succ_self, ih]; simp

/-- Ring homomorphisms preserve `stirlingFirst`. -/
theorem map_stirlingFirst {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n k : ℕ) : f (stirlingFirst lam n k) = stirlingFirst (f lam) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k with | zero => simp | succ k => simp [stirlingFirst_succ_succ, ih]

/-- Ring homomorphisms preserve `stirlingSecond`. -/
theorem map_stirlingSecond {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n k : ℕ) : f (stirlingSecond lam n k) = stirlingSecond (f lam) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k with | zero => simp | succ k => simp [stirlingSecond_succ_succ, ih]

@[simp] theorem stirlingFirst_zero_left (n k : ℕ) :
    stirlingFirst (0 : A) n k = (Nat.signedStirlingFirst n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => rw [stirlingFirst_succ_succ, Nat.signedStirlingFirst_succ_succ, Int.cast_sub,
        Int.cast_mul, Int.cast_natCast, ih k, ih (k + 1)]; ring

@[simp] theorem stirlingSecond_zero_left (n k : ℕ) :
    stirlingSecond (0 : A) n k = (Nat.stirlingSecond n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => rw [stirlingSecond_succ_succ, Nat.stirlingSecond_succ_succ, Nat.cast_add,
        Nat.cast_mul, Nat.cast_succ, ih k, ih (k + 1)]; ring

private lemma pochhammer_transition_of_recurrence (c : ℕ → ℕ → A) (P Q : ℕ → A[X]) (a b : ℕ → A)
    (hP0 : P 0 = 1) (hPs : ∀ n, P (n + 1) = P n * (X - C (a n))) (hQ0 : Q 0 = 1)
    (hQs : ∀ k, Q (k + 1) = Q k * (X - C (b k))) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (hc00 : c 0 0 = 1) (hc_s0 : ∀ n, c (n + 1) 0 = 0) (hclt : ∀ n k, n < k → c n k = 0)
    (hcss : ∀ n k, c (n + 1) (k + 1) = c n k + (b (k + 1) - a n) * c n (k + 1)) (n : ℕ) :
    P n = ∑ k ∈ Finset.range (n + 1), C (c n k) * Q k := by
  induction n with
  | zero => simp [hP0, hQ0, hc00]
  | succ n ih =>
    have hstep (k : ℕ) : Q k * (X - C (a n)) = Q (k + 1) + C (b k - a n) * Q k := by
      rw [hQs, map_sub]; ring
    have hshift : ∑ k ∈ Finset.range (n + 1), C (c n k) * (C (b k - a n) * Q k) =
        ∑ k ∈ Finset.range (n + 1), C ((b (k + 1) - a n) * c n (k + 1)) * Q (k + 1) := by
      have h0 : C (c n 0) * (C (b 0 - a n) * Q 0) = 0 := by
        cases n with | zero => simp [ha0, hb0] | succ m => simp [hc_s0]
      have htop : C (c n (n + 1)) * (C (b (n + 1) - a n) * Q (n + 1)) = 0 := by
        simp [hclt n (n + 1) n.lt_succ_self]
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop, ← Finset.sum_range_succ _ (n + 1),
        Finset.sum_range_succ', h0, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← map_mul, mul_comm (c n (k + 1))]
    rw [hPs, ih, Finset.sum_mul]
    simp_rw [mul_assoc, hstep, mul_add, Finset.sum_add_distrib, hshift]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [hc_s0, map_zero, zero_mul, zero_add, hcss, map_add, add_mul, Finset.sum_add_distrib,
      map_mul, add_comm]

/-- Eq. (10) in $A[X]$: $(X)_n = \sum_{k=0}^n S_{1, \lambda}(n, k) (X)_{k, \lambda}$. -/
theorem descPochhammer_eq_sum_stirlingFirst (lam : A) (n : ℕ) : descPochhammer A n =
    ∑ k ∈ Finset.range (n + 1), C (stirlingFirst lam n k) * degenerateDescPochhammer A lam k :=
  pochhammer_transition_of_recurrence (stirlingFirst lam) (descPochhammer A)
    (degenerateDescPochhammer A lam) (fun n ↦ (n : A)) (fun k ↦ (k : A) * lam)
    (descPochhammer_zero A) (fun n ↦ by rw [descPochhammer_succ_right, C_eq_natCast])
    (degenerateDescPochhammer_zero lam) (degenerateDescPochhammer_succ lam)
    (by simp) (by simp) (stirlingFirst_zero_zero lam) (stirlingFirst_succ_zero lam)
    (fun _ _ ↦ stirlingFirst_eq_zero_of_lt lam)
    (fun n k ↦ by rw [stirlingFirst_succ_succ]; push_cast; rfl) n

/-- Eq. (10) evaluated at $x \in A$. -/
theorem descFactorial_eq_sum_stirlingFirst (lam x : A) (n : ℕ) : (descPochhammer A n).eval x =
    ∑ k ∈ Finset.range (n + 1), stirlingFirst lam n k * degenerateDescFactorial lam x k := by
  simpa [Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval x) (descPochhammer_eq_sum_stirlingFirst lam n)

/-- Eq. (11) in $A[X]$: $(X)_{n, \lambda} = \sum_{k=0}^n S_{2, \lambda}(n, k) (X)_k$. -/
theorem degenerateDescPochhammer_eq_sum_stirlingSecond (lam : A) (n : ℕ) :
    degenerateDescPochhammer A lam n =
      ∑ k ∈ Finset.range (n + 1), C (stirlingSecond lam n k) * descPochhammer A k :=
  pochhammer_transition_of_recurrence (stirlingSecond lam) (degenerateDescPochhammer A lam)
    (descPochhammer A) (fun n ↦ (n : A) * lam) (fun k ↦ (k : A))
    (degenerateDescPochhammer_zero lam) (degenerateDescPochhammer_succ lam)
    (descPochhammer_zero A) (fun k ↦ by rw [descPochhammer_succ_right, C_eq_natCast])
    (by simp) (by simp) (stirlingSecond_zero_zero lam) (stirlingSecond_succ_zero lam)
    (fun _ _ ↦ stirlingSecond_eq_zero_of_lt lam)
    (fun n k ↦ by rw [stirlingSecond_succ_succ]; push_cast; rfl) n

/-- Eq. (11) evaluated at $x \in A$. -/
theorem degenerateDescFactorial_eq_sum_stirlingSecond (lam x : A) (n : ℕ) :
    degenerateDescFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1), stirlingSecond lam n k * (descPochhammer A k).eval x := by
  simpa [Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval x) (degenerateDescPochhammer_eq_sum_stirlingSecond lam n)

private lemma eq_of_sum_C_mul_basis_eq (P : ℕ → A[X]) (hself : ∀ j, (P j).coeff j = 1)
    (hlt : ∀ j m, j < m → (P j).coeff m = 0) : ∀ (N : ℕ) (a b : ℕ → A),
      ∑ j ∈ Finset.range N, C (a j) * P j = ∑ j ∈ Finset.range N, C (b j) * P j →
      ∀ m < N, a m = b m
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, a, b, h, m, hm => by
    have hcoeff := congrArg (fun p : A[X] ↦ p.coeff N) h
    simp only [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, hself N, mul_one] at hcoeff
    have hlow (c : ℕ → A) : ∑ j ∈ Finset.range N, c j * (P j).coeff N = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hlt j N (Finset.mem_range.mp hj), mul_zero]
    rw [hlow a, hlow b, zero_add, zero_add] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hltm | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact eq_of_sum_C_mul_basis_eq P hself hlt N a b (add_right_cancel h) m hltm
    · exact hcoeff

private lemma orthogonality_of_basis_transition (c₁ c₂ : ℕ → ℕ → A) (P Q : ℕ → A[X])
    (hQself : ∀ j, (Q j).coeff j = 1) (hQlt : ∀ j m, j < m → (Q j).coeff m = 0)
    (hc₂lt : ∀ n k, n < k → c₂ n k = 0)
    (hPQ : ∀ n, Q n = ∑ k ∈ Finset.range (n + 1), C (c₁ n k) * P k)
    (hQP : ∀ k, P k = ∑ r ∈ Finset.range (k + 1), C (c₂ k r) * Q r) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), c₁ n k * c₂ k m = if n = m then 1 else 0 := by
  by_cases hmn : m ≤ n
  · have hexp :
        ∑ r ∈ Finset.range (n + 1), C (∑ k ∈ Finset.range (n + 1), c₁ n k * c₂ k r) * Q r =
          ∑ r ∈ Finset.range (n + 1), C (if n = r then (1 : A) else 0) * Q r := by
      calc ∑ r ∈ Finset.range (n + 1), C (∑ k ∈ Finset.range (n + 1), c₁ n k * c₂ k r) * Q r
          = ∑ k ∈ Finset.range (n + 1), C (c₁ n k) *
              ∑ r ∈ Finset.range (n + 1), C (c₂ k r) * Q r := by
            simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ k ∈ Finset.range (n + 1), C (c₁ n k) * P k := by
            refine Finset.sum_congr rfl fun k hk ↦ congrArg (C (c₁ n k) * ·) ?_; rw [hQP k]
            refine (Finset.sum_subset (Finset.range_mono (by
              have := Finset.mem_range.mp hk; omega)) fun r _ hr ↦ ?_).symm
            rw [hc₂lt k r (by simp only [Finset.mem_range, not_lt] at hr; omega), map_zero,
              zero_mul]
        _ = Q n := (hPQ n).symm
        _ = ∑ r ∈ Finset.range (n + 1), C (if n = r then (1 : A) else 0) * Q r := by
            simp [apply_ite C, ite_mul]
    exact eq_of_sum_C_mul_basis_eq Q hQself hQlt (n + 1) _ _ hexp m (Nat.lt_succ_of_le hmn)
  · rw [ite_eq_right (by omega : n ≠ m)]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [hc₂lt k m (by have := Finset.mem_range.mp hk; omega), mul_zero]

/-- First orthogonality identity $\sum_{k=0}^n S_{1, \lambda}(n, k) S_{2, \lambda}(k, m) =
\delta_{n, m}$. -/
theorem sum_stirlingFirst_mul_stirlingSecond (lam : A) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), stirlingFirst lam n k * stirlingSecond lam k m =
      if n = m then 1 else 0 :=
  orthogonality_of_basis_transition (stirlingFirst lam) (stirlingSecond lam)
    (degenerateDescPochhammer A lam) (descPochhammer A) (fun _ ↦ by simp)
    (fun j r h ↦ by simp [Nat.signedStirlingFirst_eq_zero_of_lt h])
    (fun _ _ h ↦ stirlingSecond_eq_zero_of_lt lam h)
    (descPochhammer_eq_sum_stirlingFirst lam) (degenerateDescPochhammer_eq_sum_stirlingSecond lam)
    n m

/-- Second orthogonality identity $\sum_{k=0}^n S_{2, \lambda}(n, k) S_{1, \lambda}(k, m) =
\delta_{n, m}$. -/
theorem sum_stirlingSecond_mul_stirlingFirst (lam : A) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), stirlingSecond lam n k * stirlingFirst lam k m =
      if n = m then 1 else 0 :=
  orthogonality_of_basis_transition (stirlingSecond lam) (stirlingFirst lam)
    (descPochhammer A) (degenerateDescPochhammer A lam) (fun _ ↦ by simp)
    (fun j r h ↦ by simp [degenerateStirlingFirst_eq_zero_of_lt lam h])
    (fun _ _ h ↦ stirlingFirst_eq_zero_of_lt lam h)
    (degenerateDescPochhammer_eq_sum_stirlingSecond lam) (descPochhammer_eq_sum_stirlingFirst lam)
    n m

private lemma inversion_half {M : Type*} [AddCommGroup M] [Module A M] (c₁ c₂ : ℕ → ℕ → A)
    (hc₂lt : ∀ n k, n < k → c₂ n k = 0)
    (horth : ∀ n m, ∑ k ∈ Finset.range (n + 1), c₁ n k * c₂ k m = if n = m then 1 else 0)
    {f g : ℕ → M} (hg : ∀ n, g n = ∑ k ∈ Finset.range (n + 1), c₂ n k • f k) (n : ℕ) :
    f n = ∑ k ∈ Finset.range (n + 1), c₁ n k • g k := by
  symm
  calc ∑ k ∈ Finset.range (n + 1), c₁ n k • g k
      = ∑ k ∈ Finset.range (n + 1), c₁ n k • ∑ j ∈ Finset.range (n + 1), c₂ k j • f j := by
        refine Finset.sum_congr rfl fun k hk ↦ congrArg (c₁ n k • ·) ?_; rw [hg k]
        refine Finset.sum_subset (Finset.range_mono (by
          have := Finset.mem_range.mp hk; omega)) fun j _ hj ↦ ?_
        rw [hc₂lt k j (by simp only [Finset.mem_range, not_lt] at hj; omega), zero_smul]
    _ = ∑ j ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.range (n + 1), c₁ n k * c₂ k j) • f j := by
        simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm
    _ = ∑ j ∈ Finset.range (n + 1), (if n = j then (1 : A) else 0) • f j := by simp_rw [horth]
    _ = f n := by simp [ite_smul, Finset.sum_ite_eq]

/-- Bidirectional Kim--Kim degenerate Stirling linear inversion over any $A$-module $M$. -/
theorem stirling_inversion_iff {M : Type*} [AddCommGroup M] [Module A M] (lam : A) (f g : ℕ → M) :
    (∀ n, g n = ∑ k ∈ Finset.range (n + 1), stirlingSecond lam n k • f k) ↔
      (∀ n, f n = ∑ k ∈ Finset.range (n + 1), stirlingFirst lam n k • g k) :=
  ⟨fun hg ↦ inversion_half (stirlingFirst lam) (stirlingSecond lam)
      (fun _ _ h ↦ stirlingSecond_eq_zero_of_lt lam h)
      (sum_stirlingFirst_mul_stirlingSecond lam) hg,
   fun hf ↦ inversion_half (stirlingSecond lam) (stirlingFirst lam)
      (fun _ _ h ↦ stirlingFirst_eq_zero_of_lt lam h)
      (sum_stirlingSecond_mul_stirlingFirst lam) hf⟩

end DegenerateStirlingNumbers

/-! ### Exponential generating functions and substitution coefficient extraction -/

section StirlingEGF

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma inv_factorial_rat_smul_cancel_stirling (n : ℕ) (x : R) :
    (n.factorial : R) * ((n.factorial : ℚ)⁻¹ • x) = x := by
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

private lemma inv_factorial_rat_smul_mul_succ_stirling (n : ℕ) (x : R) :
    ((n + 1).factorial : ℚ)⁻¹ • x * ((n : R) + 1) = (n.factorial : ℚ)⁻¹ • x := by
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  rw [Algebra.smul_def, Algebra.smul_def, mul_right_comm,
    show ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) by simp, ← map_mul]
  congr 2; rw [Nat.factorial_succ]; push_cast; field_simp

private lemma eq_zero_of_one_add_C_mul_X_mul_derivative_eq_stirling (a c : R) {h : R⟦X⟧}
    (hd : (1 + PowerSeries.C a * PowerSeries.X) * d⁄dX h = PowerSeries.C c * h)
    (hc : PowerSeries.constantCoeff h = 0) : h = 0 := by
  have : HasUniqueDiv R := .of_module_rat R; ext n; rw [map_zero]
  induction n with
  | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
  | succ n ih =>
    have hcoef := congrArg (PowerSeries.coeff n) hd
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, ih,
      mul_zero] at hcoef
    have hleft : PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X * d⁄dX h) = 0 := by
      cases n with
      | zero => simp [mul_assoc]
      | succ m => rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_derivative, ih, zero_mul, mul_zero]
    rw [hleft, add_zero] at hcoef; apply nsmul_right_injective (Nat.succ_ne_zero n)
    dsimp only; rw [nsmul_zero, ← Nat.cast_smul_eq_nsmul R, smul_eq_mul, Nat.cast_succ, mul_comm]
    exact hcoef

/-- Exponential generating series
$\sum_{n=0}^\infty \frac{S_{1, \lambda}(n, k)}{n!} X^n \in R\llbracket X \rrbracket$. -/
def stirlingFirstEGF (lam : R) (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • stirlingFirst lam n k

/-- Exponential generating series
$\sum_{n=0}^\infty \frac{S_{2, \lambda}(n, k)}{n!} X^n \in R\llbracket X \rrbracket$. -/
def stirlingSecondEGF (lam : R) (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • stirlingSecond lam n k

theorem stirlingFirstEGF_def (lam : R) (k : ℕ) : stirlingFirstEGF lam k =
    PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • stirlingFirst lam n k := rfl

theorem stirlingSecondEGF_def (lam : R) (k : ℕ) : stirlingSecondEGF lam k =
    PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • stirlingSecond lam n k := rfl

@[simp, grind =] theorem coeff_stirlingFirstEGF (lam : R) (k n : ℕ) :
    PowerSeries.coeff n (stirlingFirstEGF lam k) = (n.factorial : ℚ)⁻¹ • stirlingFirst lam n k :=
  PowerSeries.coeff_mk _ _

@[simp, grind =] theorem coeff_stirlingSecondEGF (lam : R) (k n : ℕ) :
    PowerSeries.coeff n (stirlingSecondEGF lam k) =
      (n.factorial : ℚ)⁻¹ • stirlingSecond lam n k := PowerSeries.coeff_mk _ _

@[simp] theorem constantCoeff_stirlingFirstEGF (lam : R) (k : ℕ) :
    PowerSeries.constantCoeff (stirlingFirstEGF lam k) = if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_stirlingFirstEGF]; cases k <;> simp

@[simp] theorem constantCoeff_stirlingSecondEGF (lam : R) (k : ℕ) :
    PowerSeries.constantCoeff (stirlingSecondEGF lam k) = if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_stirlingSecondEGF]; cases k <;> simp

@[simp] theorem map_stirlingFirstEGF {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) (k : ℕ) :
    PowerSeries.map f (stirlingFirstEGF lam k) = stirlingFirstEGF (f lam) k := by
  ext n; simp [Algebra.smul_def, RingHom.map_rat_algebraMap, map_stirlingFirst]

@[simp] theorem map_stirlingSecondEGF {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) (k : ℕ) :
    PowerSeries.map f (stirlingSecondEGF lam k) = stirlingSecondEGF (f lam) k := by
  ext n; simp [Algebra.smul_def, RingHom.map_rat_algebraMap, map_stirlingSecond]

@[simp] theorem stirlingFirstEGF_zero (lam : R) : stirlingFirstEGF lam 0 = 1 := by
  ext n; cases n <;> simp

@[simp] theorem stirlingSecondEGF_zero (lam : R) : stirlingSecondEGF lam 0 = 1 := by
  ext n; cases n <;> simp

private lemma egf_ode_of_recurrence (c : ℕ → ℕ → R) (a b : R) (hc0 : c 0 0 = 1)
    (hc0s : ∀ k, c 0 (k + 1) = 0) (hclt : ∀ n k, n < k → c n k = 0)
    (hrec : ∀ n k, c (n + 1) (k + 1) = c n k + (((k : R) + 1) * b - (n : R) * a) * c n (k + 1))
    (m : ℕ) :
    (1 + PowerSeries.C a * PowerSeries.X) *
        d⁄dX (PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • c n (m + 1)) =
      (PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • c n m) + PowerSeries.C (((m : R) + 1) * b) *
        (PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • c n (m + 1)) := by
  ext n; cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      mul_zero, add_zero, PowerSeries.coeff_derivative, PowerSeries.coeff_mk, map_add,
      PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    cases m with
    | zero => simp [hc0, hrec 0 0]
    | succ m => simp [hc0s, hclt 1 (m + 2) (by omega)]
  | succ n =>
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk]
    nth_rw 1 [inv_factorial_rat_smul_mul_succ_stirling]
    rw [hrec]; simp only [Algebra.smul_def]; push_cast; ring

private lemma pow_eq_factorial_smul_of_ode (G : ℕ → R⟦X⟧) (F : R⟦X⟧) (a b : R)
    (hG0 : G 0 = 1) (hGc : ∀ k, PowerSeries.constantCoeff (G (k + 1)) = 0)
    (hFc : PowerSeries.constantCoeff F = 0)
    (hF : (1 + PowerSeries.C a * PowerSeries.X) * d⁄dX F = 1 + PowerSeries.C b * F)
    (hG : ∀ k, (1 + PowerSeries.C a * PowerSeries.X) * d⁄dX (G (k + 1)) =
      G k + PowerSeries.C (((k : R) + 1) * b) * G (k + 1)) (k : ℕ) :
    F ^ k = (k.factorial : R) • G k := by
  induction k with
  | zero => simp [hG0]
  | succ k ih =>
    set f : R⟦X⟧ := F ^ (k + 1); set g : R⟦X⟧ := ((k + 1).factorial : R) • G (k + 1)
    have hC : ((k + 1 : ℕ) : R⟦X⟧) * PowerSeries.C (k.factorial : R) =
        PowerSeries.C ((k + 1 : R) * (k.factorial : R)) := by
      rw [← map_natCast (PowerSeries.C (R := R)) (k + 1), ← map_mul]; push_cast; rfl
    have hf_ode : (1 + PowerSeries.C a * PowerSeries.X) * d⁄dX f =
        PowerSeries.C (((k : R) + 1) * b) * f +
          PowerSeries.C ((k + 1 : R) * (k.factorial : R)) * G k := by
      dsimp only [f]; rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, ih]
      calc (1 + PowerSeries.C a * PowerSeries.X) * (↑(k + 1) * ((k.factorial : R) • G k) * d⁄dX F)
          = (PowerSeries.C ((k + 1 : R) * (k.factorial : R)) * G k) *
              ((1 + PowerSeries.C a * PowerSeries.X) * d⁄dX F) := by
            rw [PowerSeries.smul_eq_C_mul, ← hC]; ring
        _ = PowerSeries.C ((k + 1 : R) * (k.factorial : R)) * G k * (1 + PowerSeries.C b * F) := by
            rw [hF]
        _ = PowerSeries.C (((k : R) + 1) * b) * F ^ (k + 1) +
              PowerSeries.C ((k + 1 : R) * (k.factorial : R)) * G k := by
            rw [pow_succ', ih, PowerSeries.smul_eq_C_mul]; simp only [map_mul]; ring
    have hg_ode : (1 + PowerSeries.C a * PowerSeries.X) * d⁄dX g =
        PowerSeries.C (((k : R) + 1) * b) * g +
          PowerSeries.C ((k + 1 : R) * (k.factorial : R)) * G k := by
      dsimp only [g]; rw [Derivation.map_smul, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
        mul_left_comm, hG k, Nat.factorial_succ, mul_add]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one]; ring
    exact sub_eq_zero.mp
      (eq_zero_of_one_add_C_mul_X_mul_derivative_eq_stirling a (((k : R) + 1) * b)
        (by rw [map_sub, mul_sub, hf_ode, hg_ode, mul_sub]; abel) (by simp [f, g, hFc, hGc k]))

/-- Eq. (25): $(\log_\lambda(1 + X))^k = k!\, S_{1, \lambda}(k)$. -/
theorem logOneAddSeries_pow_eq_factorial_smul_stirlingFirstEGF (lam : R) (k : ℕ) :
    (logOneAddSeries lam) ^ k = (k.factorial : R) • stirlingFirstEGF lam k :=
  pow_eq_factorial_smul_of_ode (stirlingFirstEGF lam) (logOneAddSeries lam) 1 lam
    (stirlingFirstEGF_zero lam) (fun m ↦ by simp) (constantCoeff_logOneAddSeries lam)
    (by rw [map_one, one_mul, one_add_X_mul_derivative_logOneAddSeries, C_mul_logOneAddSeries,
      add_sub_cancel])
    (egf_ode_of_recurrence (stirlingFirst lam) 1 lam (stirlingFirst_zero_zero lam)
      (stirlingFirst_zero_succ lam) (fun _ _ h ↦ stirlingFirst_eq_zero_of_lt lam h)
      (fun n k ↦ by rw [stirlingFirst_succ_succ, mul_one])) k

/-- Power identity $(e_\lambda(X) - 1)^k = k!\, S_{2, \lambda}(k)$. -/
theorem degExp_sub_one_pow_eq_factorial_smul_stirlingSecondEGF (lam : R) (k : ℕ) :
    (PowerSeries.degExp lam 1 - 1) ^ k = (k.factorial : R) • stirlingSecondEGF lam k :=
  pow_eq_factorial_smul_of_ode (stirlingSecondEGF lam) (PowerSeries.degExp lam 1 - 1) lam 1
    (stirlingSecondEGF_zero lam) (fun m ↦ by simp) (by simp)
    (by rw [map_sub, PowerSeries.derivative_one, sub_zero, derivative_degExp, map_one, one_mul,
      ← degExp_self, ← PowerSeries.degExp_add, add_sub_cancel]; ring)
    (egf_ode_of_recurrence (stirlingSecond lam) lam 1 (stirlingSecond_zero_zero lam)
      (stirlingSecond_zero_succ lam) (fun _ _ h ↦ stirlingSecond_eq_zero_of_lt lam h)
      (fun n k ↦ by rw [stirlingSecond_succ_succ, mul_one])) k

omit [Algebra ℚ R] in
private lemma coeff_subst_of_constantCoeff_zero {f g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 0) (n : ℕ) :
    PowerSeries.coeff n (f.subst g) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff n (g ^ k) := by
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [PowerSeries.coeff_subst' hsub, finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul]
  · intro k hk; rw [Function.mem_support, ne_eq, smul_eq_mul] at hk
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hlt
    obtain ⟨q, rfl⟩ := PowerSeries.X_dvd_iff.mpr hg
    have hz : PowerSeries.coeff n ((PowerSeries.X * q) ^ k) = 0 := by
      rw [mul_pow, PowerSeries.coeff_X_pow_mul']; simp [not_le.mpr (by omega : n < k)]
    exact hk (by rw [hz, mul_zero])

private lemma factorial_mul_coeff_subst_of_egf (g : R⟦X⟧) (c : ℕ → ℕ → R)
    (hg0 : PowerSeries.constantCoeff g = 0)
    (hpow : ∀ k, g ^ k = (k.factorial : R) • PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • c n k)
    (f : R⟦X⟧) (n : ℕ) :
    (n.factorial : R) * PowerSeries.coeff n (f.subst g) =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : R) * PowerSeries.coeff k f * c n k := by
  rw [coeff_subst_of_constantCoeff_zero hg0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hpow k, PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul]
  calc (n.factorial : R) * (PowerSeries.coeff k f *
        ((k.factorial : R) * ((n.factorial : ℚ)⁻¹ • c n k)))
      = (k.factorial : R) * PowerSeries.coeff k f *
          ((n.factorial : R) * ((n.factorial : ℚ)⁻¹ • c n k)) := by ring
    _ = (k.factorial : R) * PowerSeries.coeff k f * c n k := by
        rw [inv_factorial_rat_smul_cancel_stirling]

/-- Coefficient extraction under $X \mapsto e_\lambda(X) - 1$. -/
theorem factorial_mul_coeff_subst_degExp_sub_one (lam : R) (f : R⟦X⟧) (n : ℕ) :
    (n.factorial : R) * PowerSeries.coeff n (f.subst (PowerSeries.degExp lam 1 - 1)) =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : R) * PowerSeries.coeff k f * stirlingSecond lam n k :=
  factorial_mul_coeff_subst_of_egf (PowerSeries.degExp lam 1 - 1) (stirlingSecond lam) (by simp)
    (degExp_sub_one_pow_eq_factorial_smul_stirlingSecondEGF lam) f n

/-- Coefficient extraction under $X \mapsto 1 - e_\lambda(X)$. -/
theorem factorial_mul_coeff_subst_one_sub_degExp (lam : R) (f : R⟦X⟧) (n : ℕ) :
    (n.factorial : R) * PowerSeries.coeff n (f.subst (1 - PowerSeries.degExp lam 1)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * (k.factorial : R) * PowerSeries.coeff k f * stirlingSecond lam n k := by
  have hpow (k : ℕ) : (1 - PowerSeries.degExp lam 1 : R⟦X⟧) ^ k =
      (k.factorial : R) • PowerSeries.mk fun m ↦
        (m.factorial : ℚ)⁻¹ • ((-1 : R) ^ k * stirlingSecond lam m k) := by
    rw [show (1 - PowerSeries.degExp lam 1 : R⟦X⟧) = -(PowerSeries.degExp lam 1 - 1) by ring,
      neg_pow, degExp_sub_one_pow_eq_factorial_smul_stirlingSecondEGF,
      show (-1 : R⟦X⟧) ^ k = PowerSeries.C ((-1 : R) ^ k) by simp]
    ext m; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, coeff_stirlingSecondEGF,
      PowerSeries.coeff_smul, PowerSeries.coeff_mk]; simp [Algebra.smul_def]; ring
  simpa only [mul_assoc, mul_left_comm ((-1 : R) ^ _)] using
    factorial_mul_coeff_subst_of_egf (1 - PowerSeries.degExp lam 1)
      (fun n k ↦ (-1 : R) ^ k * stirlingSecond lam n k) (by simp) hpow f n

/-- Coefficient extraction under $X \mapsto \log_\lambda(1 + X)$. -/
theorem factorial_mul_coeff_subst_logOneAddSeries (lam : R) (f : R⟦X⟧) (n : ℕ) :
    (n.factorial : R) * PowerSeries.coeff n (f.subst (logOneAddSeries lam)) =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : R) * PowerSeries.coeff k f * stirlingFirst lam n k :=
  factorial_mul_coeff_subst_of_egf (logOneAddSeries lam) (stirlingFirst lam)
    (constantCoeff_logOneAddSeries lam)
    (logOneAddSeries_pow_eq_factorial_smul_stirlingFirstEGF lam) f n

/-- Coefficient extraction under $X \mapsto \log_\lambda(1 - X)$. -/
theorem factorial_mul_coeff_subst_logOneSubSeries (lam : R) (f : R⟦X⟧) (n : ℕ) :
    (n.factorial : R) *
        PowerSeries.coeff n (f.subst (PowerSeries.rescale (-1 : R) (logOneAddSeries lam))) =
      (-1 : R) ^ n * ∑ k ∈ Finset.range (n + 1),
        (k.factorial : R) * PowerSeries.coeff k f * stirlingFirst lam n k := by
  have hpow (k : ℕ) : (PowerSeries.rescale (-1 : R) (logOneAddSeries lam)) ^ k =
      (k.factorial : R) • PowerSeries.mk fun m ↦
        (m.factorial : ℚ)⁻¹ • ((-1 : R) ^ m * stirlingFirst lam m k) := by
    rw [← map_pow, logOneAddSeries_pow_eq_factorial_smul_stirlingFirstEGF]
    ext m; simp [PowerSeries.coeff_rescale, Algebra.smul_def]; ring
  rw [factorial_mul_coeff_subst_of_egf _ (fun m k ↦ (-1 : R) ^ m * stirlingFirst lam m k)
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]; simp)
    hpow f n, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end StirlingEGF

/-! ### Non-vacuity witness -/

/-- Concrete non-vacuity witness on $\mathbb{Q}$ verifying `stirlingFirst`, `stirlingSecond`,
and their mutual orthogonality at $\lambda = 1/3, n = 3$. -/
theorem exists_degStirling_witness :
    Nontrivial ℚ ∧
      stirlingFirst (1 / 3 : ℚ) 3 2 = -2 ∧ stirlingSecond (1 / 3 : ℚ) 3 2 = 2 ∧
      ∑ k ∈ Finset.range 4, stirlingFirst (1 / 3 : ℚ) 3 k * stirlingSecond (1 / 3 : ℚ) k 3 = 1 :=
  ⟨inferInstance,
    by simp [stirlingFirst_succ_succ, stirlingFirst_succ_zero]; norm_num,
    by simp [stirlingSecond_succ_succ, stirlingSecond_succ_zero]; norm_num,
    by simpa using sum_stirlingFirst_mul_stirlingSecond (1 / 3 : ℚ) 3 3⟩

end Papers.arxiv_2205_01928
