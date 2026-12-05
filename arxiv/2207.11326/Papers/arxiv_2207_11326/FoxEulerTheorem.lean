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
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial

/-!
# Fox's Theorem on Euler Polynomials at Rational Arguments

This module formalizes Section 3 of `main.tex` (Eqs. `(16)`–`(17)`
and Theorem 9, lines 410–445), proving Gessel's generating-function strengthening of Fox's theorem
on the integrality of Euler polynomial values at rational points $r / s$:
* when $s$ is even ($s \ne 0$), $s^n E_n(r / s) \in \mathbb{Z}$ for all $n \in \mathbb{N}$ (and
  in particular $s^n E_n(0) \in \mathbb{Z}$);
* when $s$ is odd, $\frac{1}{2} s^n \bigl(E_n(r / s) - (-1)^r E_n(0)\bigr) \in \mathbb{Z}$ for
  all $n \in \mathbb{N}$;
* in both cases, Fox's theorem $s^n \bigl(E_n(r / s) - (-1)^{rs} E_n(0)\bigr) \in \mathbb{Z}$
  follows immediately.

## Main declarations

- `eulerSeries`, `coeff_eulerSeries`, `factorial_mul_coeff_eulerSeries`: the exponential generating
  series $\sum_{n=0}^{\infty} E_n(u) \frac{X^n}{n!} \in \mathbb{Q}\llbracket X \rrbracket$ of the
  Euler polynomials
- `eulerSeries_mul_exp_add_one`, `rescale_eulerSeries_mul_exp_add_one`: the generating-series
  identities $\left(\sum_{n=0}^\infty E_n(u) \frac{X^n}{n!}\right)(e^X + 1) = 2 e^{uX}$
  (Eq. `(16)`) and
  $\left(\sum_{n=0}^\infty s^n E_n(r/s) \frac{X^n}{n!}\right)(e^{sX} + 1) = 2 e^{rX}$ (Eq. `(17)`)
- `isHurwitzSeries_rescale_eulerSeries_of_even`, `fox_euler_even`, `fox_euler_zero_of_even`:
  Hurwitz integrality of $\sum_{n=0}^\infty s^n E_n(r/s) \frac{X^n}{n!}$ for even $s \ne 0$
  (Theorem 9, first part)
- `isHurwitzSeries_half_rescale_eulerSeries_sub_of_odd`, `fox_euler_odd`: Hurwitz integrality of
  $\sum_{n=0}^\infty \frac{1}{2} s^n (E_n(r/s) - (-1)^r E_n(0)) \frac{X^n}{n!}$ for odd $s$
  (Theorem 9, second part)
- `fox_euler_original`: Fox's integrality theorem
  $s^n \bigl(E_n(r / s) - (-1)^{rs} E_n(0)\bigr) \in \mathbb{Z}$ for all $r, s \in \mathbb{Z}$ with
  $s \ne 0$

## Source correspondence

- `main.tex`, Section 3, Eq. `(16)` and Eq. `(17)`
  (, lines 412–430): `eulerSeries`, `coeff_eulerSeries`,
  `factorial_mul_coeff_eulerSeries`, `eulerSeries_mul_exp_add_one`,
  `rescale_eulerSeries_mul_exp_add_one`
- `main.tex`, Section 3, Theorem 9 (lines 420–445):
  `isHurwitzSeries_rescale_eulerSeries_of_even`, `fox_euler_even`, `fox_euler_zero_of_even`,
  `isHurwitzSeries_half_rescale_eulerSeries_sub_of_odd`, `fox_euler_odd`, `fox_euler_original`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11326

open Finset PowerSeries

/-! ### Exponential generating series of Euler polynomials -/

/-- The exponential generating series
$$
  \mathcal{E}(u; X) = \sum_{n=0}^{\infty} E_n(u) \frac{X^n}{n!}
    \in \mathbb{Q}\llbracket X \rrbracket
$$
of the Euler polynomials evaluated at $u \in \mathbb{Q}$. -/
noncomputable def eulerSeries (u : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (Polynomial.euler n).eval u / (n.factorial : ℚ)

/-- Definitional unfolding of `eulerSeries`. -/
theorem eulerSeries_def (u : ℚ) :
    eulerSeries u = PowerSeries.mk fun n ↦ (Polynomial.euler n).eval u / (n.factorial : ℚ) := rfl

/-- Coefficient of $X^n$ in `eulerSeries u`. -/
@[simp, grind =]
theorem coeff_eulerSeries (u : ℚ) (n : ℕ) :
    PowerSeries.coeff n (eulerSeries u) = (Polynomial.euler n).eval u / (n.factorial : ℚ) :=
  PowerSeries.coeff_mk _ _

/-- Factorial-cleared coefficient $n!\, [X^n] \mathcal{E}(u; X) = E_n(u)$. -/
@[grind =]
theorem factorial_mul_coeff_eulerSeries (u : ℚ) (n : ℕ) :
    PowerSeries.coeff n (eulerSeries u) * (n.factorial : ℚ) = (Polynomial.euler n).eval u := by
  rw [coeff_eulerSeries,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma factorial_mul_choose_eq_fox (n i : ℕ) (hi : i ≤ n) :
    (n.factorial : ℚ) = (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) := by
  have h := Nat.choose_mul_factorial_mul_factorial hi
  exact_mod_cast h.symm

/-- Generating-series identity for Euler polynomials:
$$
  \left(\sum_{n=0}^{\infty} E_n(u) \frac{X^n}{n!}\right) (e^X + 1) = 2 e^{uX}.
$$ -/
theorem eulerSeries_mul_exp_add_one (u : ℚ) :
    eulerSeries u * (PowerSeries.exp ℚ + 1) =
      (2 : ℚ) • PowerSeries.rescale u (PowerSeries.exp ℚ) := by
  ext n
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_right_cancel₀ hfac
  rw [mul_add, mul_one, map_add, add_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (eulerSeries u) * PowerSeries.coeff j (PowerSeries.exp ℚ)),
    Finset.sum_mul, factorial_mul_coeff_eulerSeries]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i (eulerSeries u) * PowerSeries.coeff (n - i) (PowerSeries.exp ℚ) *
        (n.factorial : ℚ) =
      (n.choose i : ℚ) * (Polynomial.euler i).eval u := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_eulerSeries, PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
      factorial_mul_choose_eq_fox n i hin]
    have hfi : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hfni : ((n - i).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
    field_simp [hfi, hfni]
  rw [Finset.sum_congr rfl hterm]
  have happell := Polynomial.aeval_euler_add (R := ℚ) n u 1
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, one_pow,
    mul_one] at happell
  have hdiff := Polynomial.aeval_euler_add_one_add (R := ℚ) n u
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at hdiff
  rw [← happell, hdiff, map_smul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  field_simp [hfac]

private lemma rescale_rescale_rat (a b : ℚ) (f : PowerSeries ℚ) :
    PowerSeries.rescale a (PowerSeries.rescale b f) = PowerSeries.rescale (b * a) f := by
  ext n
  simp [PowerSeries.coeff_rescale, mul_pow, mul_comm, mul_assoc]

private lemma rescale_smul_rat_fox (a c : ℚ) (f : PowerSeries ℚ) :
    PowerSeries.rescale a (c • f) = c • PowerSeries.rescale a f := by
  ext n
  simp [PowerSeries.coeff_rescale, mul_left_comm]

/-- Rescaled generating-series identity at rational argument $r / s$ ($s \ne 0$):
$$
  \left(\sum_{n=0}^{\infty} s^n E_n(r / s) \frac{X^n}{n!}\right) (e^{sX} + 1) = 2 e^{rX}.
$$ -/
theorem rescale_eulerSeries_mul_exp_add_one (r : ℤ) {s : ℤ} (hs : s ≠ 0) :
    PowerSeries.rescale (s : ℚ) (eulerSeries ((r : ℚ) / (s : ℚ))) *
        (PowerSeries.rescale (s : ℚ) (PowerSeries.exp ℚ) + 1) =
      (2 : ℚ) • PowerSeries.rescale (r : ℚ) (PowerSeries.exp ℚ) := by
  have h := congr_arg (PowerSeries.rescale (s : ℚ))
    (eulerSeries_mul_exp_add_one ((r : ℚ) / (s : ℚ)))
  rw [map_mul, map_add, map_one, rescale_smul_rat_fox, rescale_rescale_rat,
    div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hs)] at h
  exact h

/-! ### Fox's theorem strengthened: even and odd denominator cases -/

private lemma constantCoeff_rescale_rat (a : ℚ) (f : PowerSeries ℚ) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]

private lemma isHurwitzSeries_half_exp_add_one_of_even {s : ℤ} (hs : Even s) :
    IsHurwitzSeries
      ((1 / 2 : ℚ) • (PowerSeries.rescale (s : ℚ) (PowerSeries.exp ℚ) + 1)) := by
  rcases hs with ⟨m, rfl⟩
  intro n
  cases n with
  | zero =>
    refine ⟨1, ?_⟩
    rw [map_smul, PowerSeries.coeff_zero_eq_constantCoeff, map_add, constantCoeff_rescale_rat,
      PowerSeries.constantCoeff_exp, map_one]
    norm_num
  | succ k =>
    refine ⟨m * (m + m) ^ k, ?_⟩
    rw [map_smul, map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero k), add_zero, smul_eq_mul]
    have hfac : ((k + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
    rw [pow_succ']
    push_cast
    field_simp [hfac]
    ring

private lemma constantCoeff_half_exp_add_one (s : ℤ) :
    PowerSeries.constantCoeff
      ((1 / 2 : ℚ) • (PowerSeries.rescale (s : ℚ) (PowerSeries.exp ℚ) + 1)) = 1 := by
  rw [PowerSeries.constantCoeff_smul, map_add, constantCoeff_rescale_rat,
    PowerSeries.constantCoeff_exp, map_one, smul_eq_mul]
  norm_num

/-- Generating-series Hurwitz property for even $s \ne 0$:
$\sum_{n=0}^{\infty} s^n E_n(r / s) \frac{X^n}{n!}$ is a Hurwitz series. -/
theorem isHurwitzSeries_rescale_eulerSeries_of_even (r : ℤ) {s : ℤ} (hs0 : s ≠ 0) (hs : Even s) :
    IsHurwitzSeries (PowerSeries.rescale (s : ℚ) (eulerSeries ((r : ℚ) / (s : ℚ)))) := by
  set denom : PowerSeries ℚ :=
    (1 / 2 : ℚ) • (PowerSeries.rescale (s : ℚ) (PowerSeries.exp ℚ) + 1)
  have hdenom_const : PowerSeries.constantCoeff denom = 1 := constantCoeff_half_exp_add_one s
  have hdenom_ne : PowerSeries.constantCoeff denom ≠ 0 := by rw [hdenom_const]; exact one_ne_zero
  have hdenom_hurw : IsHurwitzSeries denom := isHurwitzSeries_half_exp_add_one_of_even hs
  have hprod :
      PowerSeries.rescale (s : ℚ) (eulerSeries ((r : ℚ) / (s : ℚ))) * denom =
        PowerSeries.rescale (r : ℚ) (PowerSeries.exp ℚ) := by
    dsimp only [denom]
    rw [mul_smul_comm, rescale_eulerSeries_mul_exp_add_one r hs0, smul_smul]
    norm_num
  have heq :
      PowerSeries.rescale (s : ℚ) (eulerSeries ((r : ℚ) / (s : ℚ))) =
        PowerSeries.rescale (r : ℚ) (PowerSeries.exp ℚ) * denom⁻¹ := by
    calc PowerSeries.rescale (s : ℚ) (eulerSeries ((r : ℚ) / (s : ℚ)))
        = PowerSeries.rescale (s : ℚ) (eulerSeries ((r : ℚ) / (s : ℚ))) * (denom * denom⁻¹) := by
          rw [PowerSeries.mul_inv_cancel denom hdenom_ne, mul_one]
      _ = (PowerSeries.rescale (s : ℚ) (eulerSeries ((r : ℚ) / (s : ℚ))) * denom) * denom⁻¹ := by
          rw [mul_assoc]
      _ = PowerSeries.rescale (r : ℚ) (PowerSeries.exp ℚ) * denom⁻¹ := by rw [hprod]
  rw [heq]
  exact (isHurwitzSeries_rescale_exp_int r).mul
    (hdenom_hurw.inv_of_constantCoeff_one hdenom_const)

/-- Fox's theorem (even denominator case): if $r, s \in \mathbb{Z}$ with $s \ne 0$ and $s$ even,
then $s^n E_n(r / s) \in \mathbb{Z}$ for every $n \in \mathbb{N}$. -/
theorem fox_euler_even {r s : ℤ} (hs0 : s ≠ 0) (hs : Even s) (n : ℕ) :
    (s : ℚ) ^ n * (Polynomial.euler n).eval ((r : ℚ) / (s : ℚ)) ∈ Set.range Int.cast := by
  obtain ⟨z, hz⟩ := isHurwitzSeries_rescale_eulerSeries_of_even r hs0 hs n
  rw [PowerSeries.coeff_rescale, mul_assoc, factorial_mul_coeff_eulerSeries] at hz
  exact ⟨z, hz.symm⟩

/-- Specialization of the even-denominator case to $r = 0$: if $s \in \mathbb{Z}$ is even and
nonzero, then $s^n E_n(0) \in \mathbb{Z}$ for every $n \in \mathbb{N}$. -/
theorem fox_euler_zero_of_even {s : ℤ} (hs0 : s ≠ 0) (hs : Even s) (n : ℕ) :
    (s : ℚ) ^ n * (Polynomial.euler n).eval 0 ∈ Set.range Int.cast := by
  have h := fox_euler_even (r := 0) hs0 hs n
  simpa using h

/-- Generating-series Hurwitz property for odd $s \ne 0$:
$$
  \frac{1}{2} \sum_{n=0}^{\infty} s^n \bigl(E_n(r / s) - (-1)^r E_n(0)\bigr) \frac{X^n}{n!}
  = \frac{e^{rX} - (-1)^r}{e^X + 1} \left(\frac{e^{sX} + 1}{e^X + 1}\right)^{-1}
$$
is a Hurwitz series. -/
theorem isHurwitzSeries_half_rescale_eulerSeries_sub_of_odd (r : ℤ) {s : ℤ} (hs0 : s ≠ 0)
    (hs : Odd s) :
    IsHurwitzSeries
      ((1 / 2 : ℚ) •
        (PowerSeries.rescale (s : ℚ) (eulerSeries ((r : ℚ) / (s : ℚ))) -
          PowerSeries.C ((-1 : ℚ) ^ r) * PowerSeries.rescale (s : ℚ) (eulerSeries 0))) := by
  have hquot_eq :
      (1 / 2 : ℚ) •
        (PowerSeries.rescale (s : ℚ) (eulerSeries ((r : ℚ) / (s : ℚ))) -
          PowerSeries.C ((-1 : ℚ) ^ r) * PowerSeries.rescale (s : ℚ) (eulerSeries 0)) =
      altExpQuotInt r * (altExpQuotInt s)⁻¹ := by
    set E : PowerSeries ℚ := PowerSeries.rescale (s : ℚ) (PowerSeries.exp ℚ) + 1
    have hE_const : PowerSeries.constantCoeff E = 2 := by
      dsimp only [E]
      rw [map_add, constantCoeff_rescale_rat, PowerSeries.constantCoeff_exp, map_one]
      norm_num
    have hE_ne : PowerSeries.constantCoeff E ≠ 0 := by rw [hE_const]; norm_num
    have hS_const : PowerSeries.constantCoeff (altExpQuotInt s) = 1 :=
      constantCoeff_altExpQuotInt_of_odd hs
    have hS_ne : PowerSeries.constantCoeff (altExpQuotInt s) ≠ 0 := by
      rw [hS_const]; exact one_ne_zero
    have hS_mul : altExpQuotInt s * (PowerSeries.exp ℚ + 1) = E := by
      rw [altExpQuotInt_mul_exp_add_one]
      dsimp only [E]
      rcases hs with ⟨m, rfl⟩
      have hpow : (-1 : ℚ) ^ (2 * m + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℚ) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
          one_mul, zpow_one]
      rw [hpow, map_neg, map_one, sub_neg_eq_add]
    have h0_eq :
        PowerSeries.rescale (s : ℚ) (eulerSeries 0) * E = (2 : ℚ) • (1 : PowerSeries ℚ) := by
      have h0 := rescale_eulerSeries_mul_exp_add_one 0 hs0
      rw [Int.cast_zero, zero_div, PowerSeries.rescale_zero_apply,
        PowerSeries.constantCoeff_exp, map_one] at h0
      exact h0
    have hlhs_mul :
        ((1 / 2 : ℚ) •
          (PowerSeries.rescale (s : ℚ) (eulerSeries ((r : ℚ) / (s : ℚ))) -
            PowerSeries.C ((-1 : ℚ) ^ r) * PowerSeries.rescale (s : ℚ) (eulerSeries 0))) * E =
        PowerSeries.rescale (r : ℚ) (PowerSeries.exp ℚ) - PowerSeries.C ((-1 : ℚ) ^ r) := by
      rw [smul_mul_assoc, sub_mul, mul_assoc, rescale_eulerSeries_mul_exp_add_one r hs0, h0_eq]
      simp only [smul_eq_C_mul, mul_one, ← map_mul]
      rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2
      · norm_num
      · ring
    have hrhs_mul :
        (altExpQuotInt r * (altExpQuotInt s)⁻¹) * E =
          PowerSeries.rescale (r : ℚ) (PowerSeries.exp ℚ) - PowerSeries.C ((-1 : ℚ) ^ r) := by
      calc (altExpQuotInt r * (altExpQuotInt s)⁻¹) * E
          = (altExpQuotInt r * (altExpQuotInt s)⁻¹) *
              (altExpQuotInt s * (PowerSeries.exp ℚ + 1)) := by rw [hS_mul]
        _ = altExpQuotInt r * ((altExpQuotInt s)⁻¹ * altExpQuotInt s) *
              (PowerSeries.exp ℚ + 1) := by ring
        _ = altExpQuotInt r * (PowerSeries.exp ℚ + 1) := by
              rw [mul_comm (altExpQuotInt s)⁻¹, PowerSeries.mul_inv_cancel (altExpQuotInt s) hS_ne,
                mul_one]
        _ = PowerSeries.rescale (r : ℚ) (PowerSeries.exp ℚ) - PowerSeries.C ((-1 : ℚ) ^ r) :=
              altExpQuotInt_mul_exp_add_one r
    calc (1 / 2 : ℚ) •
          (PowerSeries.rescale (s : ℚ) (eulerSeries ((r : ℚ) / (s : ℚ))) -
            PowerSeries.C ((-1 : ℚ) ^ r) * PowerSeries.rescale (s : ℚ) (eulerSeries 0))
        = ((1 / 2 : ℚ) •
            (PowerSeries.rescale (s : ℚ) (eulerSeries ((r : ℚ) / (s : ℚ))) -
              PowerSeries.C ((-1 : ℚ) ^ r) * PowerSeries.rescale (s : ℚ) (eulerSeries 0))) *
            (E * E⁻¹) := by
          rw [PowerSeries.mul_inv_cancel E hE_ne, mul_one]
      _ = (((1 / 2 : ℚ) •
            (PowerSeries.rescale (s : ℚ) (eulerSeries ((r : ℚ) / (s : ℚ))) -
              PowerSeries.C ((-1 : ℚ) ^ r) * PowerSeries.rescale (s : ℚ) (eulerSeries 0))) * E) *
            E⁻¹ := by
          rw [mul_assoc]
      _ = ((altExpQuotInt r * (altExpQuotInt s)⁻¹) * E) * E⁻¹ := by rw [hlhs_mul, hrhs_mul]
      _ = (altExpQuotInt r * (altExpQuotInt s)⁻¹) * (E * E⁻¹) := by rw [mul_assoc]
      _ = altExpQuotInt r * (altExpQuotInt s)⁻¹ := by
          rw [PowerSeries.mul_inv_cancel E hE_ne, mul_one]
  rw [hquot_eq]
  exact (isHurwitzSeries_altExpQuotInt r).mul
    ((isHurwitzSeries_altExpQuotInt s).inv_of_constantCoeff_one
      (constantCoeff_altExpQuotInt_of_odd hs))

/-- Fox's theorem (strengthened odd denominator case): if $r, s \in \mathbb{Z}$ with $s \ne 0$ and
$s$ odd, then $\frac{1}{2} s^n \bigl(E_n(r / s) - (-1)^r E_n(0)\bigr) \in \mathbb{Z}$ for every
$n \in \mathbb{N}$. -/
theorem fox_euler_odd {r s : ℤ} (hs0 : s ≠ 0) (hs : Odd s) (n : ℕ) :
    (1 / 2 : ℚ) * (s : ℚ) ^ n *
        ((Polynomial.euler n).eval ((r : ℚ) / (s : ℚ)) -
          (-1 : ℚ) ^ r * (Polynomial.euler n).eval 0) ∈ Set.range Int.cast := by
  obtain ⟨z, hz⟩ := isHurwitzSeries_half_rescale_eulerSeries_sub_of_odd r hs0 hs n
  rw [map_smul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, smul_eq_mul, mul_sub (1 / 2 : ℚ), sub_mul, mul_assoc, mul_assoc,
    factorial_mul_coeff_eulerSeries, mul_assoc (1 / 2 : ℚ), mul_assoc ((-1 : ℚ) ^ r),
    mul_assoc ((s : ℚ) ^ n), factorial_mul_coeff_eulerSeries] at hz
  have hrew :
      (1 / 2 : ℚ) * (s : ℚ) ^ n *
          ((Polynomial.euler n).eval ((r : ℚ) / (s : ℚ)) -
            (-1 : ℚ) ^ r * (Polynomial.euler n).eval 0) =
        1 / 2 * ((s : ℚ) ^ n * (Polynomial.euler n).eval ((r : ℚ) / (s : ℚ))) -
          1 / 2 * ((-1 : ℚ) ^ r * ((s : ℚ) ^ n * (Polynomial.euler n).eval 0)) := by
    ring
  exact ⟨z, (hrew.trans hz).symm⟩

/-- Fox's theorem on Euler polynomials at rational points: for all $r, s \in \mathbb{Z}$ with
$s \ne 0$ and all $n \in \mathbb{N}$,
$$
  s^n \bigl(E_n(r / s) - (-1)^{rs} E_n(0)\bigr) \in \mathbb{Z}.
$$ -/
theorem fox_euler_original {r s : ℤ} (hs0 : s ≠ 0) (n : ℕ) :
    (s : ℚ) ^ n *
        ((Polynomial.euler n).eval ((r : ℚ) / (s : ℚ)) -
          (-1 : ℚ) ^ (r * s) * (Polynomial.euler n).eval 0) ∈ Set.range Int.cast := by
  rcases Int.even_or_odd s with hs | hs
  · have hrs : (-1 : ℚ) ^ (r * s) = 1 := by
      rcases hs with ⟨m, rfl⟩
      rw [show r * (m + m) = 2 * (r * m) by ring, zpow_mul]
      norm_num
    rw [hrs, one_mul, mul_sub]
    obtain ⟨z1, hz1⟩ := fox_euler_even (r := r) hs0 hs n
    obtain ⟨z2, hz2⟩ := fox_euler_zero_of_even hs0 hs n
    refine ⟨z1 - z2, ?_⟩
    rw [Int.cast_sub, hz1, hz2]
  · have hrs : (-1 : ℚ) ^ (r * s) = (-1 : ℚ) ^ r := by
      rcases hs with ⟨m, rfl⟩
      have hodd : (-1 : ℚ) ^ (2 * m + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℚ) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
          one_mul, zpow_one]
      rw [mul_comm r, zpow_mul, hodd]
    rw [hrs]
    obtain ⟨z, hz⟩ := fox_euler_odd (r := r) hs0 hs n
    refine ⟨2 * z, ?_⟩
    rw [Int.cast_mul, Int.cast_ofNat, hz]
    ring

end Papers.arxiv_2207_11326
