module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira M. Gessel, "On the Almkvist-Meurman
   theorem for Bernoulli polynomials", arXiv:2207.11326, https://arxiv.org/abs/2207.11326.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11326.HurwitzSeries
public import Mathlib.NumberTheory.Bernoulli

import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
import Mathlib.Data.ZMod.Basic

/-!
# $p$-Integrality, $p$-Hurwitz Series, and von Staudt–Clausen Consequences

This module formalizes $p$-integral rational numbers (`IsPIntegral`), $p$-Hurwitz power series
(`IsPHurwitzSeries`), the local-to-global criterion for Hurwitz series, and the von
Staudt–Clausen $p$-integrality consequences for rescaled Bernoulli generating series
$B(kX) = \frac{kX}{e^{kX} - 1}$ used in `main.tex` (Section 2,
lines 358–363).

## Main declarations

- `IsPIntegral`, `IsPIntegral.add`, `IsPIntegral.sub`, `IsPIntegral.mul`, `IsPIntegral.sum`,
  `isIntegral_iff_forall_prime_isPIntegral`: $p$-integrality of rational numbers
- `IsPHurwitzSeries`, `isHurwitzSeries_iff_forall_prime_isPHurwitzSeries`,
  `IsPHurwitzSeries.add`, `IsPHurwitzSeries.mul`, `IsPHurwitzSeries.smul_rat`:
  $p$-Hurwitz power series and local-to-global characterization
- `isPIntegral_bernoulli_of_not_dvd`, `not_isPIntegral_bernoulli_pred`,
  `isPIntegral_prime_mul_bernoulli`: von Staudt–Clausen $p$-integrality for Bernoulli numbers
- `isPHurwitzSeries_prime_smul_rescale_bernoulli`, `isPHurwitzSeries_rescale_bernoulli_of_dvd`,
  `isPHurwitzSeries_rescale_bernoulli_sub`: $p$-Hurwitz properties of $p B(kX)$, $B(kX)$ for
  $p \mid k$, and $B(kX) - B(hX)$ for $p \nmid h, k$

## Source correspondence

- `main.tex`, Section 2 (lines 358–363):
  `IsPIntegral`, `IsPHurwitzSeries`, `isHurwitzSeries_iff_forall_prime_isPHurwitzSeries`,
  `isPHurwitzSeries_prime_smul_rescale_bernoulli`, `isPHurwitzSeries_rescale_bernoulli_of_dvd`,
  `isPHurwitzSeries_rescale_bernoulli_sub`
- `main.tex`, Section 2 (, lines 403–404):
  `isPIntegral_bernoulli_of_not_dvd`, `not_isPIntegral_bernoulli_pred`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11326

open Finset PowerSeries

/-! ### $p$-integrality and $p$-Hurwitz series -/

/-- A rational number $q \in \mathbb{Q}$ is *$p$-integral* if $p$ does not divide its reduced
denominator `q.den`. -/
def IsPIntegral (p : ℕ) (q : ℚ) : Prop :=
  ¬ (p ∣ q.den)

/-- A formal power series $f(X) \in \mathbb{Q}\llbracket X \rrbracket$ is a *$p$-Hurwitz series*
if $n! [X^n] f(X)$ is $p$-integral for every $n \in \mathbb{N}$. -/
def IsPHurwitzSeries (p : ℕ) (f : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, IsPIntegral p (PowerSeries.coeff n f * (n.factorial : ℚ))

/-- Every integer is $p$-integral when $p \ne 1$. -/
theorem isPIntegral_intCast (p : ℕ) (z : ℤ) (hp : p ≠ 1) : IsPIntegral p (z : ℚ) := by
  rw [IsPIntegral, Rat.den_intCast]
  exact fun h ↦ hp (Nat.dvd_one.mp h)

/-- Zero is $p$-integral for every $p \ne 1$. -/
theorem isPIntegral_zero {p : ℕ} (hp : p ≠ 1) : IsPIntegral p 0 := by
  simpa using isPIntegral_intCast p 0 hp

/-- One is $p$-integral for every $p \ne 1$. -/
theorem isPIntegral_one {p : ℕ} (hp : p ≠ 1) : IsPIntegral p 1 := by
  simpa using isPIntegral_intCast p 1 hp

/-- For a prime $p$, a fraction $z / b$ with $z \in \mathbb{Z}$, $b \in \mathbb{N}$, and
$p \nmid b$ is $p$-integral. -/
theorem isPIntegral_div_natCast_of_not_dvd {p b : ℕ} (hp : p.Prime) (hb : ¬ (p ∣ b)) (z : ℤ) :
    IsPIntegral p ((z : ℚ) / (b : ℚ)) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [isPIntegral_zero hp.ne_one]
  · intro hdvd
    set q : ℚ := (z : ℚ) / (b : ℚ)
    have hqb : q * (b : ℚ) = (z : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb0)
    have hnum_den : (q.num : ℚ) / (q.den : ℚ) * (b : ℚ) = (z : ℚ) := by
      rwa [Rat.num_div_den]
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hEqQ : (q.num : ℚ) * (b : ℚ) = (z : ℚ) * (q.den : ℚ) := by
      have hmul := congr_arg (· * (q.den : ℚ)) hnum_den
      field_simp [hden0] at hmul
      linarith
    have hEqZ : q.num * (b : ℤ) = z * (q.den : ℤ) := by exact_mod_cast hEqQ
    have hden_dvd_mul : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨z, by linarith⟩
    have hden_dvd_nat : q.den ∣ q.num.natAbs * b := by
      have h1 : ((q.den : ℤ)).natAbs ∣ (q.num * (b : ℤ)).natAbs :=
        Int.natAbs_dvd_natAbs.mpr hden_dvd_mul
      simpa [Int.natAbs_mul] using h1
    have hden_dvd_b : q.den ∣ b := q.reduced.symm.dvd_of_dvd_mul_left hden_dvd_nat
    exact hb (hdvd.trans hden_dvd_b)

/-- Sum of two $p$-integral rationals is $p$-integral when $p$ is prime. -/
theorem IsPIntegral.add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : IsPIntegral p x)
    (hy : IsPIntegral p y) : IsPIntegral p (x + y) := by
  intro hdvd
  have h1 := hdvd.trans (Rat.add_den_dvd x y)
  rcases hp.dvd_mul.mp h1 with h | h
  · exact hx h
  · exact hy h

/-- Negation of a $p$-integral rational is $p$-integral. -/
theorem IsPIntegral.neg {p : ℕ} {x : ℚ} (hx : IsPIntegral p x) : IsPIntegral p (-x) := by
  simpa [IsPIntegral] using hx

/-- Difference of two $p$-integral rationals is $p$-integral when $p$ is prime. -/
theorem IsPIntegral.sub {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : IsPIntegral p x)
    (hy : IsPIntegral p y) : IsPIntegral p (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hp hy.neg

/-- Product of two $p$-integral rationals is $p$-integral when $p$ is prime. -/
theorem IsPIntegral.mul {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : IsPIntegral p x)
    (hy : IsPIntegral p y) : IsPIntegral p (x * y) := by
  intro hdvd
  have h1 := hdvd.trans (Rat.mul_den_dvd x y)
  rcases hp.dvd_mul.mp h1 with h | h
  · exact hx h
  · exact hy h

/-- Natural-number powers of a $p$-integral rational are $p$-integral when $p$ is prime. -/
theorem IsPIntegral.pow {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPIntegral p x) (k : ℕ) :
    IsPIntegral p (x ^ k) := by
  induction k with
  | zero => simpa using isPIntegral_one hp.ne_one
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hp hx

/-- Finite sums of $p$-integral rationals are $p$-integral when $p$ is prime. -/
theorem IsPIntegral.sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) {f : ι → ℚ}
    (hf : ∀ i ∈ s, IsPIntegral p (f i)) : IsPIntegral p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPIntegral_zero hp.ne_one
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add hp
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A rational number $q \in \mathbb{Q}$ is an integer if and only if it is $p$-integral for every
prime $p$. -/
theorem isIntegral_iff_forall_prime_isPIntegral (q : ℚ) :
    (∃ z : ℤ, q = (z : ℚ)) ↔ ∀ p : ℕ, p.Prime → IsPIntegral p q := by
  constructor
  · rintro ⟨z, rfl⟩ p hp
    exact isPIntegral_intCast p z hp.ne_one
  · intro hall
    refine ⟨q.num, ?_⟩
    have hden1 : q.den = 1 := by
      by_contra hne
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
      exact hall p hp hdvd
    exact (Rat.num_div_den q).symm.trans (by rw [hden1, Nat.cast_one, div_one])

/-- Every Hurwitz series is a $p$-Hurwitz series for every prime $p$. -/
theorem isPHurwitzSeries_of_isHurwitzSeries {p : ℕ} (hp : p.Prime) {f : PowerSeries ℚ}
    (hf : IsHurwitzSeries f) : IsPHurwitzSeries p f := by
  intro n
  rcases hf n with ⟨z, hz⟩
  rw [hz]
  exact isPIntegral_intCast p z hp.ne_one

/-- Local-to-global principle: a formal power series $f \in \mathbb{Q}\llbracket X \rrbracket$ is a
Hurwitz series if and only if it is a $p$-Hurwitz series for every prime $p$. -/
theorem isHurwitzSeries_iff_forall_prime_isPHurwitzSeries (f : PowerSeries ℚ) :
    IsHurwitzSeries f ↔ ∀ p : ℕ, p.Prime → IsPHurwitzSeries p f := by
  constructor
  · intro hf p hp
    exact isPHurwitzSeries_of_isHurwitzSeries hp hf
  · intro hall n
    exact (isIntegral_iff_forall_prime_isPIntegral _).mpr fun p hp ↦ hall p hp n

/-- Sum of two $p$-Hurwitz series is $p$-Hurwitz when $p$ is prime. -/
theorem IsPHurwitzSeries.add {p : ℕ} (hp : p.Prime) {f g : PowerSeries ℚ}
    (hf : IsPHurwitzSeries p f) (hg : IsPHurwitzSeries p g) : IsPHurwitzSeries p (f + g) := by
  intro n
  rw [map_add, add_mul]
  exact (hf n).add hp (hg n)

/-- Negation of a $p$-Hurwitz series is $p$-Hurwitz. -/
theorem IsPHurwitzSeries.neg {p : ℕ} {f : PowerSeries ℚ} (hf : IsPHurwitzSeries p f) :
    IsPHurwitzSeries p (-f) := by
  intro n
  rw [map_neg, neg_mul]
  exact (hf n).neg

/-- Difference of two $p$-Hurwitz series is $p$-Hurwitz when $p$ is prime. -/
theorem IsPHurwitzSeries.sub {p : ℕ} (hp : p.Prime) {f g : PowerSeries ℚ}
    (hf : IsPHurwitzSeries p f) (hg : IsPHurwitzSeries p g) : IsPHurwitzSeries p (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hp hg.neg

private lemma factorial_mul_choose_eq' (n i : ℕ) (hi : i ≤ n) :
    (n.factorial : ℚ) = (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) := by
  have h := Nat.choose_mul_factorial_mul_factorial hi
  exact_mod_cast h.symm

/-- Product of two $p$-Hurwitz series is $p$-Hurwitz when $p$ is prime. -/
theorem IsPHurwitzSeries.mul {p : ℕ} (hp : p.Prime) {f g : PowerSeries ℚ}
    (hf : IsPHurwitzSeries p f) (hg : IsPHurwitzSeries p g) : IsPHurwitzSeries p (f * g) := by
  intro n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine IsPIntegral.sum hp _ fun q hq ↦ ?_
  have hq_eq : q.1 + q.2 = n := Finset.mem_antidiagonal.mp hq
  have hq1 : q.1 ≤ n := hq_eq ▸ Nat.le_add_right q.1 q.2
  have hsub : n - q.1 = q.2 := by omega
  rw [factorial_mul_choose_eq' n q.1 hq1, hsub]
  have hrew : PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g *
      ((n.choose q.1 : ℚ) * (q.1.factorial : ℚ) * (q.2.factorial : ℚ)) =
      ((n.choose q.1 : ℤ) : ℚ) * (PowerSeries.coeff q.1 f * (q.1.factorial : ℚ)) *
        (PowerSeries.coeff q.2 g * (q.2.factorial : ℚ)) := by
    push_cast; ring
  rw [hrew]
  exact ((isPIntegral_intCast p _ hp.ne_one).mul hp (hf q.1)).mul hp (hg q.2)

/-- Scaling a $p$-Hurwitz series by a $p$-integral scalar yields a $p$-Hurwitz series. -/
theorem IsPHurwitzSeries.smul_rat {p : ℕ} (hp : p.Prime) {c : ℚ} (hc : IsPIntegral p c)
    {f : PowerSeries ℚ} (hf : IsPHurwitzSeries p f) : IsPHurwitzSeries p (c • f) := by
  intro n
  rw [map_smul, smul_eq_mul, mul_assoc]
  exact hc.mul hp (hf n)

/-! ### Consequences of the von Staudt–Clausen theorem for $B(kX)$ -/

/-- By the von Staudt–Clausen theorem, for any prime $p$ and any $n \in \mathbb{N}$ with
$(p - 1) \nmid n$, the Bernoulli number $B_n$ is $p$-integral. -/
theorem isPIntegral_bernoulli_of_not_dvd {p : ℕ} (hp : p.Prime) {n : ℕ} (hpn : ¬ ((p - 1) ∣ n)) :
    IsPIntegral p (bernoulli n) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hpn (dvd_zero _)
  rcases eq_or_ne n 1 with rfl | hn1
  · have hp2 : p ≠ 2 := by rintro rfl; exact hpn ⟨1, rfl⟩
    rw [bernoulli_one, IsPIntegral, show (-1 / 2 : ℚ).den = 2 by norm_num]
    intro hdvd
    exact hp2 ((Nat.Prime.dvd_iff_eq Nat.prime_two hp.ne_one).mp hdvd).symm
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm0 : 1 ≤ m := by omega
      rw [IsPIntegral, Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hm0]
      exact hpn
    · rw [bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega : 1 < 2 * m + 1)]
      exact isPIntegral_zero hp.ne_one

/-- For every prime $p$, $B_{p-1}$ is not $p$-integral (its reduced denominator is divisible by
$p$). -/
theorem not_isPIntegral_bernoulli_pred {p : ℕ} (hp : p.Prime) :
    ¬ IsPIntegral p (bernoulli (p - 1)) := by
  rw [IsPIntegral, Classical.not_not]
  rcases eq_or_ne p 2 with rfl | hp2
  · norm_num [bernoulli_one]
  · have hp_odd : Odd p := hp.odd_of_ne_two hp2
    rcases hp_odd with ⟨m, rfl⟩
    have hm0 : 1 ≤ m := by
      have := hp.two_le
      omega
    have hsub : 2 * m + 1 - 1 = 2 * m := Nat.add_sub_cancel (2 * m) 1
    rw [hsub, Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hm0]
    exact dvd_rfl

/-- For every prime $p$ and every $n \in \mathbb{N}$, $p B_n$ is $p$-integral. -/
theorem isPIntegral_prime_mul_bernoulli {p : ℕ} (hp : p.Prime) (n : ℕ) :
    IsPIntegral p ((p : ℚ) * bernoulli n) := by
  by_cases hpn : (p - 1) ∣ n
  · rcases eq_or_ne n 0 with rfl | hn0
    · rw [bernoulli_zero, mul_one]
      exact isPIntegral_intCast p p hp.ne_one
    · rcases eq_or_ne n 1 with rfl | hn1
      · have hp2 : p = 2 := by
          have := Nat.le_of_dvd Nat.zero_lt_one hpn
          have := hp.two_le
          omega
        subst hp2
        rw [bernoulli_one]
        norm_num
        exact isPIntegral_intCast 2 (-1) (by decide)
      · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · have hm0 : 1 ≤ m := by omega
          have hsq : Squarefree (bernoulli (2 * m)).den :=
            Bernoulli.squarefree_den_bernoulli_two_mul m
          have hpdvd : p ∣ (bernoulli (2 * m)).den :=
            (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hm0).mpr hpn
          obtain ⟨d, hd⟩ := hpdvd
          have hp_not_dvd_d : ¬ p ∣ d := by
            intro hpd
            have hsq_p : p * p ∣ (bernoulli (2 * m)).den := hd ▸ mul_dvd_mul_left p hpd
            exact hp.not_isUnit (hsq p hsq_p)
          have hrat : (p : ℚ) * bernoulli (2 * m) =
              ((bernoulli (2 * m)).num : ℚ) / (d : ℚ) := by
            have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            conv_lhs => rw [← Rat.num_div_den (bernoulli (2 * m)), hd, Nat.cast_mul]
            rw [← mul_div_assoc, mul_div_mul_left _ _ hp0]
          rw [hrat]
          exact isPIntegral_div_natCast_of_not_dvd hp hp_not_dvd_d _
        · rw [bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega : 1 < 2 * m + 1), mul_zero]
          exact isPIntegral_zero hp.ne_one
  · exact (isPIntegral_intCast p p hp.ne_one).mul hp (isPIntegral_bernoulli_of_not_dvd hp hpn)

/-- For any prime $p$ and integer $k \in \mathbb{Z}$, $p B(kX)$ is a $p$-Hurwitz series. -/
theorem isPHurwitzSeries_prime_smul_rescale_bernoulli {p : ℕ} (hp : p.Prime) (k : ℤ) :
    IsPHurwitzSeries p ((p : ℚ) • PowerSeries.rescale (k : ℚ) (bernoulliPowerSeries ℚ)) := by
  intro n
  rw [map_smul, PowerSeries.coeff_rescale, bernoulliPowerSeries, PowerSeries.coeff_mk,
    smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrew : (p : ℚ) * ((k : ℚ) ^ n * (bernoulli n / (n.factorial : ℚ))) * (n.factorial : ℚ) =
      ((k ^ n : ℤ) : ℚ) * ((p : ℚ) * bernoulli n) := by
    push_cast
    field_simp [hfac]
  rw [hrew]
  exact (isPIntegral_intCast p _ hp.ne_one).mul hp (isPIntegral_prime_mul_bernoulli hp n)

/-- If $p$ is prime and $p \mid k$, then $B(kX)$ is a $p$-Hurwitz series. -/
theorem isPHurwitzSeries_rescale_bernoulli_of_dvd {p : ℕ} (hp : p.Prime) {k : ℤ}
    (hpk : (p : ℤ) ∣ k) :
    IsPHurwitzSeries p (PowerSeries.rescale (k : ℚ) (bernoulliPowerSeries ℚ)) := by
  intro n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_rescale, pow_zero, one_mul, bernoulliPowerSeries, PowerSeries.coeff_mk,
      bernoulli_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact isPIntegral_one hp.ne_one
  | succ m =>
    obtain ⟨c, rfl⟩ := hpk
    rw [PowerSeries.coeff_rescale, bernoulliPowerSeries, PowerSeries.coeff_mk,
      Algebra.algebraMap_self, RingHom.id_apply]
    have hfac : ((m + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hrew : (((p : ℤ) * c : ℤ) : ℚ) ^ (m + 1) *
        (bernoulli (m + 1) / ((m + 1).factorial : ℚ)) * ((m + 1).factorial : ℚ) =
        ((c ^ (m + 1) * (p : ℤ) ^ m : ℤ) : ℚ) * ((p : ℚ) * bernoulli (m + 1)) := by
      rw [mul_assoc, div_mul_cancel₀ _ hfac, pow_succ']
      push_cast
      ring
    rw [hrew]
    exact (isPIntegral_intCast p _ hp.ne_one).mul hp (isPIntegral_prime_mul_bernoulli hp (m + 1))

/-- If $p$ is prime and $p$ divides neither $h$ nor $k$, then $(k^n - h^n) B_n$ is $p$-integral for
all $n \in \mathbb{N}$, so $B(kX) - B(hX)$ is a $p$-Hurwitz series. -/
theorem isPHurwitzSeries_rescale_bernoulli_sub {p : ℕ} (hp : p.Prime) {h k : ℤ}
    (hph : ¬ ((p : ℤ) ∣ h)) (hpk : ¬ ((p : ℤ) ∣ k)) :
    IsPHurwitzSeries p
      (PowerSeries.rescale (k : ℚ) (bernoulliPowerSeries ℚ) -
        PowerSeries.rescale (h : ℚ) (bernoulliPowerSeries ℚ)) := by
  intro n
  rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    bernoulliPowerSeries, PowerSeries.coeff_mk,
    Algebra.algebraMap_self, RingHom.id_apply]
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrew : ((k : ℚ) ^ n * (bernoulli n / (n.factorial : ℚ)) -
      (h : ℚ) ^ n * (bernoulli n / (n.factorial : ℚ))) * (n.factorial : ℚ) =
      (((k ^ n - h ^ n : ℤ) : ℚ)) * bernoulli n := by
    push_cast
    field_simp [hfac]
  rw [hrew]
  by_cases hpn : (p - 1) ∣ n
  · obtain ⟨q, hq⟩ := hpn
    have : Fact p.Prime := ⟨hp⟩
    have hh_zmod : (h : ZMod p) ≠ 0 := by
      intro hz
      exact hph ((ZMod.intCast_zmod_eq_zero_iff_dvd h p).mp hz)
    have hk_zmod : (k : ZMod p) ≠ 0 := by
      intro hz
      exact hpk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hz)
    have hflt : ((k ^ n - h ^ n : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub, Int.cast_pow, Int.cast_pow, hq, pow_mul, pow_mul,
        ZMod.pow_card_sub_one_eq_one hk_zmod, ZMod.pow_card_sub_one_eq_one hh_zmod,
        sub_self]
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (k ^ n - h ^ n) p).mp hflt
    rw [hc, Int.cast_mul, Int.cast_natCast, mul_right_comm]
    exact (isPIntegral_prime_mul_bernoulli hp n).mul hp (isPIntegral_intCast p c hp.ne_one)
  · exact (isPIntegral_intCast p _ hp.ne_one).mul hp (isPIntegral_bernoulli_of_not_dvd hp hpn)

end Papers.arxiv_2207_11326
