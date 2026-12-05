module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Ankit Garg, Neeraj
   Kayal, Chandan Saha, Bhargav Thankey, "Low-depth arithmetic circuit lower bounds via shifted
   partials", arXiv:2211.07691, https://arxiv.org/abs/2211.07691. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

/-!
# Truncated Exp/Log Identities and Integer Compositions for Homogenization

Supporting algebraic identities for low-depth homogenization over any field `K` of characteristic
`0` or `> d`:

- `homogeneousComponent_mul` and `homogeneousComponent_one_eq`: multiplicative Cauchy convolution
  and degree-0 identity for `MvPolynomial.homogeneousComponent`.
- `truncLog`, `truncExp`, and `homogeneousComponent_prod_one_add`: for zero-constant-term
  polynomials `h_i`, `homogeneousComponent b (∏ (1 + h_i)) = homogeneousComponent b (truncExp d
  (∑ truncLog d (h_i)))` for all `b ≤ d`.
- `posComps` and `fixedLenComps`: positive integer compositions and fixed-length positive
  compositions, together with their `2 ^ b` length bounds and homogeneous-component expansions.
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial

variable {K : Type*} [Field K]

section HomogeneousComponentHelpers

/-- Cauchy convolution formula for `MvPolynomial.homogeneousComponent` of a product. -/
theorem homogeneousComponent_mul {σ : Type*} (b : ℕ) (p q : MvPolynomial σ K) :
    homogeneousComponent b (p * q) =
      ∑ x ∈ Finset.antidiagonal b, homogeneousComponent x.1 p * homogeneousComponent x.2 q := by
  classical
  ext m
  rw [coeff_homogeneousComponent, coeff_sum]
  simp_rw [coeff_mul, coeff_homogeneousComponent]
  have hsum_swap :
      (∑ x ∈ Finset.antidiagonal b, ∑ y ∈ Finset.antidiagonal m,
          (if y.1.degree = x.1 then p.coeff y.1 else 0) *
            (if y.2.degree = x.2 then q.coeff y.2 else 0)) =
      ∑ y ∈ Finset.antidiagonal m, ∑ x ∈ Finset.antidiagonal b,
          (if y.1.degree = x.1 then p.coeff y.1 else 0) *
            (if y.2.degree = x.2 then q.coeff y.2 else 0) :=
    Finset.sum_comm
  rw [hsum_swap]
  split_ifs with hm
  · refine Finset.sum_congr rfl fun y hy => ?_
    have hy_add : y.1 + y.2 = m := Finset.mem_antidiagonal.mp hy
    have hdeg_add : y.1.degree + y.2.degree = b := by
      rw [← map_add, hy_add, hm]
    rw [Finset.sum_eq_single (y.1.degree, y.2.degree)]
    · simp
    · intro x _ hne
      by_cases h1 : y.1.degree = x.1
      · have h2 : y.2.degree ≠ x.2 := fun h2 => hne (Prod.ext h1.symm h2.symm)
        simp [h2]
      · simp [h1]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr hdeg_add) hnot
  · symm
    refine Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun x hx => ?_
    have hy_add : y.1 + y.2 = m := Finset.mem_antidiagonal.mp hy
    have hx_add : x.1 + x.2 = b := Finset.mem_antidiagonal.mp hx
    by_cases h1 : y.1.degree = x.1
    · have h2 : y.2.degree ≠ x.2 := by
        intro h2
        apply hm
        rw [← hy_add, map_add, h1, h2, hx_add]
      simp [h2]
    · simp [h1]

/-- `homogeneousComponent 0 1 = 1` and `homogeneousComponent (b + 1) 1 = 0`. -/
theorem homogeneousComponent_one_eq {σ : Type*} (b : ℕ) :
    homogeneousComponent b (1 : MvPolynomial σ K) = if b = 0 then 1 else 0 := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  by_cases hm0 : m = 0
  · subst hm0
    cases b <;> simp
  · have h01 : (1 : MvPolynomial σ K).coeff m = 0 := by
      rw [MvPolynomial.coeff_one]
      split_ifs with h
      · exact absurd h.symm hm0
      · rfl
    cases b <;> simp [h01]

theorem list_sum_map_range_eq_finset_sum {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) : ∀ n, ((List.range n).map f).sum = ∑ a ∈ Finset.range n, f a
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, list_sum_map_range_eq_finset_sum f n]

theorem list_sum_flatMap_eq {α M : Type*} [AddCommMonoid M] (L : List α) (f : α → List M) :
    (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem sum_range_two_pow : ∀ n, ∑ j ∈ Finset.range n, 2 ^ j + 1 = 2 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have ih := sum_range_two_pow n
    omega

end HomogeneousComponentHelpers

section TruncatedExpLog

/-- If `ringChar K = 0 ∨ d < ringChar K`, every `m ∈ [1..d]` is nonzero in `K`. -/
theorem natCast_ne_zero_of_ringChar {d m : ℕ} (hchar : ringChar K = 0 ∨ d < ringChar K)
    (hm1 : 1 ≤ m) (hmd : m ≤ d) : (m : K) ≠ 0 := by
  intro h0
  have hdvd : ringChar K ∣ m := ringChar.dvd h0
  rcases hchar with hc0 | hcd
  · rw [hc0, zero_dvd_iff] at hdvd
    omega
  · have hle : ringChar K ≤ m := Nat.le_of_dvd (by omega) hdvd
    omega

/-- If `ringChar K = 0 ∨ d < ringChar K`, then `m!` is nonzero in `K` for all `m ≤ d`. -/
theorem factorial_ne_zero_of_ringChar {d m : ℕ} (hchar : ringChar K = 0 ∨ d < ringChar K)
    (hmd : m ≤ d) : ((m.factorial : ℕ) : K) ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (natCast_ne_zero_of_ringChar hchar (Nat.succ_pos m) hmd) (ih (by omega))

/-- Truncated logarithm `∑_{r=1}^d ((-1)^{r-1} / r) * p^r`. -/
@[expose]
noncomputable def truncLog {R : Type*} [CommRing R] [Algebra K R] (d : ℕ) (p : R) : R :=
  ∑ r ∈ Finset.Icc 1 d, (((-1 : K) ^ (r - 1) * (r : K)⁻¹) • p ^ r)

theorem truncLog_eq_sum {R : Type*} [CommRing R] [Algebra K R] (d : ℕ) (p : R) :
    truncLog (K := K) d p =
      ∑ r ∈ Finset.Icc 1 d, (((-1 : K) ^ (r - 1) * (r : K)⁻¹) • p ^ r) := rfl

/-- Truncated exponential `∑_{r=0}^d (1 / r!) * p^r`. -/
@[expose]
noncomputable def truncExp {R : Type*} [CommRing R] [Algebra K R] (d : ℕ) (p : R) : R :=
  ∑ r ∈ Finset.range (d + 1), (((r.factorial : ℕ) : K)⁻¹ • p ^ r)

theorem truncExp_eq_sum {R : Type*} [CommRing R] [Algebra K R] (d : ℕ) (p : R) :
    truncExp (K := K) d p =
      ∑ r ∈ Finset.range (d + 1), (((r.factorial : ℕ) : K)⁻¹ • p ^ r) := rfl

/-- Derivative of `truncLog d Polynomial.X`: `(1 + X) * (truncLog d X)' = 1 - (-X)^d`. -/
private theorem one_add_X_mul_derivative_truncLog {d : ℕ}
    (hchar : ringChar K = 0 ∨ d < ringChar K) :
    (1 + Polynomial.X) * Polynomial.derivative (truncLog (K := K) d (Polynomial.X : Polynomial K)) =
      1 - (-Polynomial.X) ^ d := by
  have hder : Polynomial.derivative (truncLog (K := K) d (Polynomial.X : Polynomial K)) =
      ∑ r ∈ Finset.range d, (-Polynomial.X) ^ r := by
    unfold truncLog
    rw [map_sum]
    have hIcc : Finset.Icc 1 d = (Finset.range d).image (· + 1) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨r - 1, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : r < d := Finset.mem_range.mp hr
    have hne : ((r + 1 : ℕ) : K) ≠ 0 :=
      natCast_ne_zero_of_ringChar hchar (Nat.succ_pos r) (by omega)
    rw [Polynomial.derivative_smul, Polynomial.derivative_X_pow]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Polynomial.smul_eq_C_mul]
    calc Polynomial.C ((-1 : K) ^ r * ((r + 1 : ℕ) : K)⁻¹) *
          (Polynomial.C ((r + 1 : ℕ) : K) * Polynomial.X ^ r)
        = Polynomial.C ((-1 : K) ^ r * (((r + 1 : ℕ) : K)⁻¹ * ((r + 1 : ℕ) : K))) *
            Polynomial.X ^ r := by
          rw [← mul_assoc, ← map_mul, mul_assoc]
      _ = Polynomial.C ((-1 : K) ^ r) * Polynomial.X ^ r := by
          rw [inv_mul_cancel₀ hne, mul_one]
      _ = (-Polynomial.X) ^ r := by
          rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
  rw [hder]
  clear hder hchar
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Derivative of `truncExp d p` for `p : Polynomial K`. -/
private theorem derivative_truncExp {d : ℕ} (hd : 1 ≤ d)
    (hchar : ringChar K = 0 ∨ d < ringChar K) (p : Polynomial K) :
    Polynomial.derivative (truncExp (K := K) d p) =
      truncExp (K := K) (d - 1) p * Polynomial.derivative p := by
  unfold truncExp
  rw [map_sum, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul, Polynomial.derivative_one, add_zero, Finset.sum_mul]
  have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hd
  rw [hsub]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_lt : r < d := Finset.mem_range.mp hr
  have hne : ((r + 1 : ℕ) : K) ≠ 0 :=
    natCast_ne_zero_of_ringChar hchar (Nat.succ_pos r) (by omega)
  rw [Polynomial.derivative_smul, Polynomial.derivative_pow, Nat.add_sub_cancel,
    Nat.factorial_succ, Nat.cast_mul, mul_inv, Polynomial.smul_eq_C_mul,
    Polynomial.smul_eq_C_mul]
  have hcancel : Polynomial.C ((r + 1 : ℕ) : K)⁻¹ * Polynomial.C ((r + 1 : ℕ) : K) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hne, map_one]
  calc Polynomial.C (((r + 1 : ℕ) : K)⁻¹ * ((r.factorial : ℕ) : K)⁻¹) *
        (Polynomial.C ((r + 1 : ℕ) : K) * p ^ r * Polynomial.derivative p)
      = (Polynomial.C ((r + 1 : ℕ) : K)⁻¹ * Polynomial.C ((r + 1 : ℕ) : K)) *
          (Polynomial.C ((r.factorial : ℕ) : K)⁻¹ * p ^ r * Polynomial.derivative p) := by
        rw [map_mul]; ring
    _ = Polynomial.C ((r.factorial : ℕ) : K)⁻¹ * p ^ r * Polynomial.derivative p := by
        rw [hcancel, one_mul]

/-- `Polynomial.X` divides `truncLog d Polynomial.X`. -/
private theorem X_dvd_truncLog_X (d : ℕ) :
    (Polynomial.X : Polynomial K) ∣ truncLog (K := K) d Polynomial.X := by
  rw [Polynomial.X_dvd_iff, ← Polynomial.lcoeff_apply]
  unfold truncLog
  rw [map_sum]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hr0 : r ≠ 0 := by omega
  simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, hr0.symm]

/-- Key univariate identity: `truncExp d (truncLog d X)` agrees with `1 + X` in all degrees
`m ≤ d` whenever `ringChar K = 0 ∨ d < ringChar K`. -/
private theorem coeff_truncExp_truncLog_X {d : ℕ} (hchar : ringChar K = 0 ∨ d < ringChar K) :
    ∀ m ≤ d,
      (truncExp (K := K) d (truncLog (K := K) d (Polynomial.X : Polynomial K))).coeff m =
        (1 + (Polynomial.X : Polynomial K)).coeff m := by
  set L : Polynomial K := truncLog (K := K) d Polynomial.X
  set P : Polynomial K := truncExp (K := K) d L
  have hP0 : P.coeff 0 = 1 := by
    have hL0 : L.coeff 0 = 0 := Polynomial.X_dvd_iff.mp (X_dvd_truncLog_X d)
    have hpow0 : ∀ r, 1 ≤ r → (L ^ r).coeff 0 = 0 := fun r hr => by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero, hL0, zero_pow (by omega)]
    rw [← Polynomial.lcoeff_apply]
    dsimp only [P, truncExp]
    rw [map_sum, Finset.sum_eq_single 0]
    · simp [Polynomial.lcoeff_apply]
    · intro r _ hr0
      rw [Polynomial.lcoeff_apply, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
        hpow0 r (Nat.pos_of_ne_zero hr0), mul_zero]
    · simp
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [hP0]
  have hde : ∀ m < d, ((1 + Polynomial.X) * Polynomial.derivative P).coeff m = P.coeff m := by
    intro m hm
    have h1 : (1 + Polynomial.X) * Polynomial.derivative P =
        truncExp (K := K) (d - 1) L * (1 - (-Polynomial.X) ^ d) := by
      rw [show P = truncExp (K := K) d L from rfl, derivative_truncExp hd hchar L,
        ← mul_assoc, mul_comm (1 + Polynomial.X), mul_assoc,
        one_add_X_mul_derivative_truncLog hchar]
    have h2 : P = truncExp (K := K) (d - 1) L + (((d.factorial : ℕ) : K)⁻¹ • L ^ d) := by
      dsimp only [P, truncExp]
      have hsub : d + 1 = (d - 1 + 1) + 1 := by omega
      rw [hsub, Finset.sum_range_succ, Nat.sub_add_cancel hd]
    rw [h1, h2, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_add]
    have hXd1 : (truncExp (K := K) (d - 1) L * (-Polynomial.X) ^ d).coeff m = 0 := by
      have hneg : (-Polynomial.X : Polynomial K) ^ d =
          Polynomial.C ((-1 : K) ^ d) * Polynomial.X ^ d := by
        rw [neg_pow, map_pow, map_neg, map_one]
      rw [hneg, mul_left_comm, Polynomial.coeff_C_mul, mul_comm (truncExp _ _),
        Polynomial.coeff_X_pow_mul']
      simp [not_le.mpr hm]
    have hLd : (L ^ d).coeff m = 0 := by
      obtain ⟨q, hq⟩ := X_dvd_truncLog_X (K := K) d
      dsimp only [L]
      rw [hq, mul_pow, Polynomial.coeff_X_pow_mul']
      simp [not_le.mpr hm]
    rw [hXd1, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hLd, mul_zero, sub_zero, add_zero]
  intro m
  induction m with
  | zero => intro _; simp [hP0]
  | succ m ih =>
    intro hmd
    have hrec := hde m (by omega)
    rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative] at hrec
    cases m with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero] at hrec
      simp only [Nat.cast_zero, zero_add, mul_one, add_zero] at hrec
      rw [hrec, hP0]
      simp [Polynomial.coeff_one, Polynomial.coeff_X]
    | succ m' =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at hrec
      have hne : ((m' + 1 + 1 : ℕ) : K) ≠ 0 :=
        natCast_ne_zero_of_ringChar hchar (by omega) hmd
      have ihm : P.coeff (m' + 1) = (1 + Polynomial.X : Polynomial K).coeff (m' + 1) :=
        ih (by omega)
      cases m' with
      | zero =>
        simp only [zero_add, Nat.cast_one] at hrec
        have hP1 : P.coeff 1 = 1 := by
          simpa [Polynomial.coeff_one, Polynomial.coeff_X] using ihm
        have h2ne : (1 + 1 : K) ≠ 0 := by
          intro h
          apply hne
          have hcast : ((0 + 1 + 1 : ℕ) : K) = 1 + 1 := by push_cast; ring
          rw [hcast, h]
        have hzero : P.coeff 2 * (1 + 1 : K) = 0 := by
          have : P.coeff 2 * (1 + 1 : K) + P.coeff 1 = 0 + P.coeff 1 := by
            simpa [zero_add] using hrec
          exact add_right_cancel this
        have hP2 : P.coeff 2 = 0 := (mul_eq_zero.mp hzero).resolve_right h2ne
        rw [hP2]
        simp [Polynomial.coeff_one, Polynomial.coeff_X]
      | succ m'' =>
        have hPm : P.coeff (m'' + 2) = 0 := by
          rw [ihm]
          simp [Polynomial.coeff_one, Polynomial.coeff_X]
        rw [hPm] at hrec
        simp only [zero_mul, add_zero] at hrec
        have hne' : ((m'' + 1 + 1 : ℕ) : K) + 1 ≠ 0 := by
          intro h
          apply hne
          have hcast : ((m'' + 1 + 1 + 1 : ℕ) : K) = ((m'' + 1 + 1 : ℕ) : K) + 1 := by
            push_cast; ring
          rw [hcast, h]
        have hPnext : P.coeff (m'' + 3) = 0 := (mul_eq_zero.mp hrec).resolve_right hne'
        rw [hPnext]
        simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- Helper: if `homogeneousComponent 0 p = 0`, then `homogeneousComponent b (p ^ r) = 0` for all
`b < r`. -/
theorem homogeneousComponent_pow_eq_zero_of_lt {N : ℕ} {p : MvPolynomial (Fin N) K}
    (hp0 : homogeneousComponent 0 p = 0) :
    ∀ r b, b < r → homogeneousComponent b (p ^ r) = 0 := by
  intro r
  induction r with
  | zero => intro b hb; omega
  | succ r ih =>
    intro b hb
    rw [pow_succ, homogeneousComponent_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases h2 : x.2 = 0
    · rw [h2, hp0, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

/-- Helper: `homogeneousComponent 0 (p * q)` equals the product of the degree-`0` components. -/
theorem homogeneousComponent_zero_mul {N : ℕ} (p q : MvPolynomial (Fin N) K) :
    homogeneousComponent 0 (p * q) = homogeneousComponent 0 p * homogeneousComponent 0 q := by
  rw [homogeneousComponent_mul]
  simp

/-- Helper: if `homogeneousComponent 0 p = 0` and `b ≤ d`, then
`homogeneousComponent b (truncExp d (truncLog d p)) = homogeneousComponent b (1 + p)`. -/
private theorem homogeneousComponent_truncExp_truncLog {N d : ℕ}
    (hchar : ringChar K = 0 ∨ d < ringChar K) {p : MvPolynomial (Fin N) K}
    (hp0 : homogeneousComponent 0 p = 0) {b : ℕ} (hb : b ≤ d) :
    homogeneousComponent b (truncExp (K := K) d (truncLog (K := K) d p)) =
      homogeneousComponent b (1 + p) := by
  set Q : Polynomial K :=
    truncExp (K := K) d (truncLog (K := K) d (Polynomial.X : Polynomial K)) - (1 + Polynomial.X)
  have hQ_eval : Polynomial.aeval p Q =
      truncExp (K := K) d (truncLog (K := K) d p) - (1 + p) := by
    simp [Q, truncExp, truncLog, map_sub, map_add, map_sum, map_smul, map_pow]
  have hQ_zero : ∀ m ≤ d, Q.coeff m = 0 := fun m hm => by
    rw [Polynomial.coeff_sub, coeff_truncExp_truncLog_X hchar m hm, sub_self]
  have hhc0 : homogeneousComponent b (Polynomial.aeval p Q) = 0 := by
    rw [Polynomial.as_sum_range Q, map_sum, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Polynomial.aeval_monomial, algebraMap_eq, ← smul_eq_C_mul, map_smul]
    by_cases hmd : m ≤ d
    · rw [hQ_zero m hmd, zero_smul]
    · rw [homogeneousComponent_pow_eq_zero_of_lt hp0 m b (by omega), smul_zero]
  rw [hQ_eval, map_sub, sub_eq_zero] at hhc0
  exact hhc0

/-- Helper: `homogeneousComponent b (truncExp d (A + B)) =
homogeneousComponent b (truncExp d A * truncExp d B)` for `b ≤ d` when `A, B` have zero constant
term. -/
private theorem homogeneousComponent_truncExp_add {N d : ℕ}
    (hchar : ringChar K = 0 ∨ d < ringChar K) {A B : MvPolynomial (Fin N) K}
    (hA0 : homogeneousComponent 0 A = 0) (hB0 : homogeneousComponent 0 B = 0)
    {b : ℕ} (hb : b ≤ d) :
    homogeneousComponent b (truncExp (K := K) d (A + B)) =
      homogeneousComponent b (truncExp (K := K) d A * truncExp (K := K) d B) := by
  have hLHS : truncExp (K := K) d (A + B) =
      ∑ r ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (r + 1),
        (((i.factorial : ℕ) : K)⁻¹ • A ^ i) * ((((r - i).factorial : ℕ) : K)⁻¹ • B ^ (r - i)) := by
    unfold truncExp
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfac_eq : ((r.factorial : ℕ) : K) =
        ((r.choose i : ℕ) : K) * ((i.factorial : ℕ) : K) * (((r - i).factorial : ℕ) : K) := by
      have hnat : r.choose i * i.factorial * (r - i).factorial = r.factorial :=
        Nat.choose_mul_factorial_mul_factorial hir
      have hcast := congrArg (Nat.cast (R := K)) hnat.symm
      simpa only [Nat.cast_mul] using hcast
    have hi_ne : ((i.factorial : ℕ) : K) ≠ 0 :=
      factorial_ne_zero_of_ringChar hchar (hir.trans hrd)
    have hri_ne : (((r - i).factorial : ℕ) : K) ≠ 0 :=
      factorial_ne_zero_of_ringChar hchar ((Nat.sub_le r i).trans hrd)
    have hr_ne : ((r.factorial : ℕ) : K) ≠ 0 := factorial_ne_zero_of_ringChar hchar hrd
    have hcoeff : ((r.factorial : ℕ) : K)⁻¹ * ((r.choose i : ℕ) : K) =
        ((i.factorial : ℕ) : K)⁻¹ * (((r - i).factorial : ℕ) : K)⁻¹ := by
      have h1 : ((r.choose i : ℕ) : K) =
          ((r.factorial : ℕ) : K) * ((i.factorial : ℕ) : K)⁻¹ *
            (((r - i).factorial : ℕ) : K)⁻¹ := by
        rw [hfac_eq]
        field_simp [hi_ne, hri_ne]
      rw [h1]
      field_simp [hr_ne, hi_ne, hri_ne]
    rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, ← C_eq_natCast]
    calc C ((r.factorial : ℕ) : K)⁻¹ * (A ^ i * B ^ (r - i) * C ((r.choose i : ℕ) : K))
        = C (((r.factorial : ℕ) : K)⁻¹ * ((r.choose i : ℕ) : K)) * (A ^ i * B ^ (r - i)) := by
          rw [map_mul]; ring
      _ = C (((i.factorial : ℕ) : K)⁻¹ * (((r - i).factorial : ℕ) : K)⁻¹) * (A ^ i * B ^ (r -
        i)) := by
          rw [hcoeff]
      _ = C ((i.factorial : ℕ) : K)⁻¹ * A ^ i * (C (((r - i).factorial : ℕ) : K)⁻¹ * B ^ (r -
        i)) := by
          rw [map_mul]; ring
  have hRHS_eq :
      homogeneousComponent b (truncExp (K := K) d A * truncExp (K := K) d B) =
      ∑ p ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ d),
        homogeneousComponent b
          ((((p.1.factorial : ℕ) : K)⁻¹ • A ^ p.1) * (((p.2.factorial : ℕ) : K)⁻¹ • B ^ p.2)) := by
    unfold truncExp
    rw [Finset.sum_mul_sum, ← Finset.sum_product', map_sum,
      ← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ × ℕ => p.1 + p.2 ≤ d)]
    have hhigh :
        ∑ p ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter
            (fun p : ℕ × ℕ => ¬ p.1 + p.2 ≤ d),
          homogeneousComponent b
            ((((p.1.factorial : ℕ) : K)⁻¹ • A ^ p.1) * (((p.2.factorial : ℕ) : K)⁻¹ • B ^ p.2)) =
          0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hgt : d < p.1 + p.2 := not_le.mp (Finset.mem_filter.mp hp).2
      rw [smul_mul_smul_comm, map_smul, homogeneousComponent_mul]
      have h0 : ∑ x ∈ Finset.antidiagonal b,
          homogeneousComponent x.1 (A ^ p.1) * homogeneousComponent x.2 (B ^ p.2) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hsum : x.1 + x.2 = b := Finset.mem_antidiagonal.mp hx
        by_cases hx1 : x.1 < p.1
        · rw [homogeneousComponent_pow_eq_zero_of_lt hA0 p.1 x.1 hx1, zero_mul]
        · rw [homogeneousComponent_pow_eq_zero_of_lt hB0 p.2 x.2 (by omega), mul_zero]
      rw [h0, smul_zero]
    rw [hhigh, add_zero]
  rw [hLHS, hRHS_eq, map_sum]
  simp_rw [map_sum]
  rw [← Finset.sum_sigma (Finset.range (d + 1)) (fun r => Finset.range (r + 1))
    (fun x => homogeneousComponent b
      ((((x.2.factorial : ℕ) : K)⁻¹ • A ^ x.2) *
        ((((x.1 - x.2).factorial : ℕ) : K)⁻¹ • B ^ (x.1 - x.2))))]
  refine Finset.sum_nbij' (fun x => (x.2, x.1 - x.2)) (fun p => ⟨p.1 + p.2, p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff]
    omega
  · intro x hx
    rcases x with ⟨r, i⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hx
    refine Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · intro p _
    exact Prod.ext rfl (by dsimp; omega)
  · intro _ _
    rfl

/-- Master homogenization identity: for any finite family `h : ι → MvPolynomial (Fin N) K` with
zero constant terms (`homogeneousComponent 0 (h i) = 0`), and any `b ≤ d`,
`homogeneousComponent b (∏ i ∈ s, (1 + h i)) =
  homogeneousComponent b (truncExp d (∑ i ∈ s, truncLog d (h i)))`. -/
theorem homogeneousComponent_prod_one_add {ι : Type*} {N d : ℕ}
    (hchar : ringChar K = 0 ∨ d < ringChar K) (s : Finset ι)
    (h : ι → MvPolynomial (Fin N) K) (h0 : ∀ i ∈ s, homogeneousComponent 0 (h i) = 0) :
    ∀ b ≤ d,
      homogeneousComponent b (∏ i ∈ s, (1 + h i)) =
        homogeneousComponent b (truncExp (K := K) d (∑ i ∈ s, truncLog (K := K) d (h i))) := by
  classical
  have hlog0 : ∀ p : MvPolynomial (Fin N) K, homogeneousComponent 0 p = 0 →
      homogeneousComponent 0 (truncLog (K := K) d p) = 0 := fun p hp0 => by
    unfold truncLog
    rw [map_sum]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [map_smul, homogeneousComponent_pow_eq_zero_of_lt hp0 r 0 (Finset.mem_Icc.mp hr).1,
      smul_zero]
  induction s using Finset.induction_on with
  | empty =>
    intro b _
    simp only [Finset.prod_empty, Finset.sum_empty, truncExp]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro r _ hr0; rw [zero_pow hr0, smul_zero]
    · simp
  | insert a s ha ih =>
    intro b hb
    have ha0 : homogeneousComponent 0 (h a) = 0 := h0 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, homogeneousComponent 0 (h i) = 0 := fun i hi =>
      h0 i (Finset.mem_insert_of_mem hi)
    have hsum_log0 : homogeneousComponent 0 (∑ i ∈ s, truncLog (K := K) d (h i)) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i hi => hlog0 (h i) (hs0 i hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      homogeneousComponent_truncExp_add hchar (hlog0 (h a) ha0) hsum_log0 hb,
      homogeneousComponent_mul, homogeneousComponent_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = b := Finset.mem_antidiagonal.mp hx
    rw [homogeneousComponent_truncExp_truncLog hchar ha0 (by omega), ih hs0 x.2 (by omega)]

end TruncatedExpLog

/-! ### Compositions and homogeneous component extraction -/

section Compositions

/-- All positive integer compositions of `b` (lists of positive integers summing to `b`). -/
@[expose]
def posComps : ℕ → List (List ℕ)
  | 0 => [[]]
  | b + 1 =>
    (List.range (b + 1)).flatMap fun a =>
      (posComps (b - a)).map fun l => (a + 1) :: l

theorem posComps_length_le : ∀ b, (posComps b).length ≤ 2 ^ b := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    cases b with
    | zero => simp [posComps]
    | succ b =>
      rw [posComps, List.length_flatMap]
      have hmap : ∀ a ∈ List.range (b + 1),
          ((posComps (b - a)).map fun l => (a + 1) :: l).length ≤ 2 ^ (b - a) := fun a ha => by
        rw [List.length_map]
        exact ih (b - a) (by have := List.mem_range.mp ha; omega)
      calc (List.map (fun a => ((posComps (b - a)).map fun l => (a + 1) :: l).length)
              (List.range (b + 1))).sum
          ≤ (List.map (fun a => 2 ^ (b - a)) (List.range (b + 1))).sum := by
            clear ih
            suffices ∀ L : List ℕ, (∀ a ∈ L, ((posComps (b - a)).map fun l => (a + 1) :: l).length ≤
                2 ^ (b - a)) →
                (L.map fun a => ((posComps (b - a)).map fun l => (a + 1) :: l).length).sum ≤
                  (L.map fun a => 2 ^ (b - a)).sum from this (List.range (b + 1)) hmap
            intro L hL
            induction L with
            | nil => simp
            | cons x xs ihL =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (hL x (List.mem_cons_self ..))
                (ihL fun a ha => hL a (List.mem_cons_of_mem _ ha))
        _ = ∑ a ∈ Finset.range (b + 1), 2 ^ (b - a) :=
            list_sum_map_range_eq_finset_sum (fun a => 2 ^ (b - a)) (b + 1)
        _ = ∑ j ∈ Finset.range (b + 1), 2 ^ j := Finset.sum_range_reflect (fun j => 2 ^ j) (b + 1)
        _ ≤ 2 ^ (b + 1) := by
            have hgeom := sum_range_two_pow (b + 1)
            omega

theorem mem_posComps_spec : ∀ b l, l ∈ posComps b →
    (∀ x ∈ l, 1 ≤ x) ∧ l.sum = b ∧ l.length ≤ b := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro l hl
    cases b with
    | zero =>
      simp only [posComps, List.mem_singleton] at hl
      subst hl; simp
    | succ b =>
      rw [posComps, List.mem_flatMap] at hl
      obtain ⟨a, ha, hl'⟩ := hl
      rw [List.mem_range] at ha
      rw [List.mem_map] at hl'
      obtain ⟨rest, hrest, rfl⟩ := hl'
      obtain ⟨hpos, hsum, hlen⟩ := ih (b - a) (by omega) rest hrest
      refine ⟨fun x hx => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hpos x hx'
      · simp only [List.sum_cons, hsum]; omega
      · simp only [List.length_cons]; omega

/-- Homogeneous component of a power `(∑_{a=1}^d f a)^r` expressed via `posComps`. -/
private theorem homogeneousComponent_sum_pow_eq_posComps {N d : ℕ}
    (f : ℕ → MvPolynomial (Fin N) K) (hf : ∀ a, a ≤ d → (f a).IsHomogeneous a) :
    ∀ r b, b ≤ d →
      homogeneousComponent b ((∑ a ∈ Finset.Icc 1 d, f a) ^ r) =
        (((posComps b).filter fun l => decide (l.length = r)).map
          fun l => (l.map f).prod).sum := by
  intro r
  induction r with
  | zero =>
    intro b _
    cases b with
    | zero =>
      simp [posComps, homogeneousComponent_one_eq]
    | succ b =>
      rw [pow_zero, homogeneousComponent_one_eq]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hempty : (posComps (b + 1)).filter (fun l => decide (l.length = 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro l hl
        simp only [decide_eq_true_eq]
        intro hlen0
        have hsum := (mem_posComps_spec (b + 1) l hl).2.1
        rw [List.length_eq_zero_iff.mp hlen0, List.sum_nil] at hsum
        omega
      rw [hempty]; simp
  | succ r ih =>
    intro b hb
    set P := ∑ a ∈ Finset.Icc 1 d, f a
    have hhcP : ∀ a ≤ d, homogeneousComponent a P = if 1 ≤ a then f a else 0 := by
      intro a ha
      dsimp only [P]
      rw [map_sum]
      split_ifs with ha1
      · rw [Finset.sum_eq_single a]
        · ext m
          rw [coeff_homogeneousComponent]
          split_ifs with hm
          · rfl
          · by_contra hne
            exact hm (by simpa [Finsupp.degree_eq_weight_one,
              Pi.one_def] using hf a ha (Ne.symm hne))
        · intro j hj hne
          exact homogeneousComponent_eq_zero' a (f j) fun m hm => by
            have hm_deg : m.degree = j := by
              simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
                hf j (Finset.mem_Icc.mp hj).2 (mem_support_iff.mp hm)
            omega
        · intro h; exact absurd (Finset.mem_Icc.mpr ⟨ha1, ha⟩) h
      · refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        exact homogeneousComponent_eq_zero' a (f j) fun m hm => by
          have hm_deg : m.degree = j := by
            simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
              hf j (Finset.mem_Icc.mp hj).2 (mem_support_iff.mp hm)
          omega
    rw [pow_succ', homogeneousComponent_mul]
    cases b with
    | zero =>
      simp [hhcP 0 (Nat.zero_le d), posComps]
    | succ b =>
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
        homogeneousComponent x P * homogeneousComponent y (P ^ r))]
      rw [Finset.sum_range_succ', hhcP 0 (Nat.zero_le d)]
      have h01 : ¬ (1 ≤ 0) := by omega
      simp only [h01, ↓reduceIte, zero_mul, add_zero]
      have hLHS : ∑ a ∈ Finset.range (b + 1),
          homogeneousComponent (a + 1) P * homogeneousComponent (b + 1 - (a + 1)) (P ^ r) =
          ∑ a ∈ Finset.range (b + 1), f (a + 1) *
            (((posComps (b - a)).filter fun l => decide (l.length = r)).map
              fun l => (l.map f).prod).sum := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hab : a ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [hhcP (a + 1) (by omega), Nat.succ_sub_succ, ih (b - a) (by omega)]
        have ha1 : 1 ≤ a + 1 := by omega
        simp only [ha1, ↓reduceIte]
      rw [hLHS, posComps, List.filter_flatMap, List.map_flatMap, list_sum_flatMap_eq]
      rw [← list_sum_map_range_eq_finset_sum]
      have hlist :
          (List.range (b + 1)).map (fun a =>
            f (a + 1) * (((posComps (b - a)).filter fun l => decide (l.length = r)).map
              fun l => (l.map f).prod).sum) =
          (List.range (b + 1)).map (fun a =>
            (((posComps (b - a)).map (fun l => (a + 1) :: l)).filter
              (fun l => decide (l.length = r + 1)) |>.map fun l => (l.map f).prod).sum) := by
        refine List.map_congr_left fun a _ => ?_
        rw [List.filter_map, List.map_map]
        have hcomp : ((fun l : List ℕ => decide (l.length = r + 1)) ∘ fun l => (a + 1) :: l) =
            (fun l : List ℕ => decide (l.length = r)) := by
          funext l; simp
        rw [hcomp]
        have hmul : ∀ L : List (List ℕ),
            f (a + 1) * (L.map fun l => (l.map f).prod).sum =
            (L.map fun l => (((a + 1) :: l).map f).prod).sum := fun L => by
          induction L with
          | nil => simp
          | cons l ls ihL => simp [mul_add, ihL]
        exact hmul _
      rw [hlist]

/-- Homogeneous component of `∑_{r=0}^d c r • (∑_{a=1}^d f a)^r` via `posComps`. -/
theorem homogeneousComponent_poly_of_sum_eq_posComps {N d : ℕ}
    (c : ℕ → K) (f : ℕ → MvPolynomial (Fin N) K) (hf : ∀ a, a ≤ d → (f a).IsHomogeneous a)
    {b : ℕ} (hb : b ≤ d) :
    homogeneousComponent b (∑ r ∈ Finset.range (d + 1), c r • (∑ a ∈ Finset.Icc 1 d, f a) ^ r) =
      ((posComps b).map fun l => C (c l.length) * (l.map f).prod).sum := by
  rw [map_sum]
  have h1 : ∀ r ∈ Finset.range (d + 1),
      homogeneousComponent b (c r • (∑ a ∈ Finset.Icc 1 d, f a) ^ r) =
        (((posComps b).filter fun l => decide (l.length = r)).map
          fun l => C (c l.length) * (l.map f).prod).sum := fun r _ => by
    rw [map_smul, homogeneousComponent_sum_pow_eq_posComps f hf r b hb, smul_eq_C_mul]
    suffices ∀ L : List (List ℕ), (∀ l ∈ L, l.length = r) →
        C (c r) * (L.map fun l => (l.map f).prod).sum =
        (L.map fun l => C (c l.length) * (l.map f).prod).sum from
      this ((posComps b).filter fun l => decide (l.length = r)) fun l hl =>
        of_decide_eq_true (List.mem_filter.mp hl).2
    intro L hlen
    induction L with
    | nil => simp
    | cons l ls ihL =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [hlen l (List.mem_cons_self ..), ihL (fun x hx => hlen x (List.mem_cons_of_mem _ hx))]
  rw [Finset.sum_congr rfl h1]
  have hpart : ∀ (L : List (List ℕ)), (∀ l ∈ L, l.length ≤ d) →
      (∑ r ∈ Finset.range (d + 1),
        ((L.filter fun l => decide (l.length = r)).map
          fun l => C (c l.length) * (l.map f).prod).sum) =
      (L.map fun l => C (c l.length) * (l.map f).prod).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons l ls ihL =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      have hll : l.length ∈ Finset.range (d + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hL l (List.mem_cons_self ..)))
      have hsplit : ∀ r ∈ Finset.range (d + 1),
          ((if decide (l.length = r) = true then l :: ls.filter (fun x => decide (x.length = r))
            else ls.filter (fun x => decide (x.length = r))).map
              fun x => C (c x.length) * (x.map f).prod).sum =
          (if l.length = r then C (c l.length) * (l.map f).prod else 0) +
          ((ls.filter fun x => decide (x.length = r)).map
            fun x => C (c x.length) * (x.map f).prod).sum := fun r _ => by
        by_cases hr : l.length = r <;> simp [hr]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
        ihL (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
      congr 1
      rw [Finset.sum_eq_single l.length]
      · simp
      · intro r _ hne; simp [Ne.symm hne]
      · intro h; exact absurd hll h
  exact hpart (posComps b) fun l hl => (mem_posComps_spec b l hl).2.2.trans hb

/-- Fixed-length positive compositions: all lists `l` of length `m` with positive entries summing
to `b`. -/
@[expose]
def fixedLenComps : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | m + 1, b =>
    (List.range b).flatMap fun a =>
      (fixedLenComps m (b - (a + 1))).map fun l => (a + 1) :: l

theorem fixedLenComps_length_le : ∀ m b, (fixedLenComps m b).length ≤ 2 ^ b := by
  intro m
  induction m with
  | zero => intro b; cases b <;> simp [fixedLenComps]
  | succ m ih =>
    intro b
    rw [fixedLenComps, List.length_flatMap]
    cases b with
    | zero => simp
    | succ b =>
      have hmap : ∀ a ∈ List.range (b + 1),
          ((fixedLenComps m (b - a)).map fun l => (a + 1) :: l).length ≤ 2 ^ (b - a) :=
            fun a _ => by
        rw [List.length_map]
        exact ih (b - a)
      calc (List.map (fun a => ((fixedLenComps m (b + 1 - (a + 1))).map fun l => (a +
        1) :: l).length)
              (List.range (b + 1))).sum
          = (List.map (fun a => ((fixedLenComps m (b - a)).map fun l => (a + 1) :: l).length)
              (List.range (b + 1))).sum := by
            congr 1
            refine List.map_congr_left fun a _ => by simp [Nat.succ_sub_succ]
        _ ≤ (List.map (fun a => 2 ^ (b - a)) (List.range (b + 1))).sum := by
            suffices ∀ L : List ℕ, (∀ a ∈ L,
                ((fixedLenComps m (b - a)).map fun l => (a + 1) :: l).length ≤ 2 ^ (b - a)) →
                (L.map fun a => ((fixedLenComps m (b - a)).map fun l => (a + 1) :: l).length).sum ≤
                  (L.map fun a => 2 ^ (b - a)).sum from this (List.range (b + 1)) hmap
            intro L hL
            induction L with
            | nil => simp
            | cons x xs ihL =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (hL x (List.mem_cons_self ..))
                (ihL fun a ha => hL a (List.mem_cons_of_mem _ ha))
        _ = ∑ a ∈ Finset.range (b + 1), 2 ^ (b - a) :=
            list_sum_map_range_eq_finset_sum (fun a => 2 ^ (b - a)) (b + 1)
        _ = ∑ j ∈ Finset.range (b + 1), 2 ^ j := Finset.sum_range_reflect (fun j => 2 ^ j) (b + 1)
        _ ≤ 2 ^ (b + 1) := by
            have hgeom := sum_range_two_pow (b + 1)
            omega

theorem mem_fixedLenComps_spec : ∀ m b l, l ∈ fixedLenComps m b →
    l.length = m ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum = b := by
  intro m
  induction m with
  | zero =>
    intro b l hl
    cases b with
    | zero =>
      simp only [fixedLenComps, List.mem_singleton] at hl
      subst hl; simp
    | succ b => simp [fixedLenComps] at hl
  | succ m ih =>
    intro b l hl
    rw [fixedLenComps, List.mem_flatMap] at hl
    obtain ⟨a, ha, hl'⟩ := hl
    rw [List.mem_range] at ha
    rw [List.mem_map] at hl'
    obtain ⟨rest, hrest, rfl⟩ := hl'
    obtain ⟨hlen, hpos, hsum⟩ := ih (b - (a + 1)) rest hrest
    refine ⟨by simp [hlen], fun x hx => ?_, by simp only [List.sum_cons, hsum]; omega⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · exact hpos x hx'

/-- Homogeneous component of a product of `m` zero-constant-term polynomials via `fixedLenComps`. -/
theorem homogeneousComponent_list_prod_eq_fixedLenComps {N : ℕ} :
    ∀ (ps : List (MvPolynomial (Fin N) K)),
      (∀ p ∈ ps, homogeneousComponent 0 p = 0) →
      ∀ b, homogeneousComponent b ps.prod =
        ((fixedLenComps ps.length b).map fun l =>
          (List.zipWith (fun p a => homogeneousComponent a p) ps l).prod).sum := by
  intro ps
  induction ps with
  | nil =>
    intro _ b
    cases b with
    | zero => simp [fixedLenComps, homogeneousComponent_one_eq]
    | succ b =>
      simp only [List.prod_nil, List.length_nil, fixedLenComps, List.map_nil, List.sum_nil,
        homogeneousComponent_one_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  | cons p ps ih =>
    intro h0 b
    have hp0 : homogeneousComponent 0 p = 0 := h0 p (List.mem_cons_self ..)
    have hps0 : ∀ q ∈ ps, homogeneousComponent 0 q = 0 := fun q hq =>
      h0 q (List.mem_cons_of_mem _ hq)
    rw [List.prod_cons, homogeneousComponent_mul, List.length_cons, fixedLenComps,
      List.map_flatMap, list_sum_flatMap_eq]
    cases b with
    | zero =>
      simp [hp0]
    | succ b =>
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
        homogeneousComponent x p * homogeneousComponent y ps.prod)]
      rw [Finset.sum_range_succ', hp0, zero_mul, add_zero]
      have hLHS : ∑ a ∈ Finset.range (b + 1),
          homogeneousComponent (a + 1) p * homogeneousComponent (b + 1 - (a + 1)) ps.prod =
          ∑ a ∈ Finset.range (b + 1),
            homogeneousComponent (a + 1) p *
              ((fixedLenComps ps.length (b - a)).map fun l =>
                (List.zipWith (fun q k => homogeneousComponent k q) ps l).prod).sum := by
        refine Finset.sum_congr rfl fun a _ => by rw [Nat.succ_sub_succ, ih hps0 (b - a)]
      rw [hLHS, ← list_sum_map_range_eq_finset_sum]
      congr 1
      refine List.map_congr_left fun a _ => ?_
      simp only [Nat.succ_sub_succ, List.map_map, Function.comp_def]
      have hmul : ∀ L : List (List ℕ),
          homogeneousComponent (a + 1) p *
            (L.map fun l => (List.zipWith (fun q k => homogeneousComponent k q) ps l).prod).sum =
          (L.map fun l =>
            (List.zipWith (fun q k => homogeneousComponent k q) (p :: ps) ((a +
              1) :: l)).prod).sum := by
        intro L
        induction L with
        | nil => simp
        | cons l ls ihL => simp [mul_add, ihL]
      exact hmul _

end Compositions

end Papers.arxiv_2211_07691
