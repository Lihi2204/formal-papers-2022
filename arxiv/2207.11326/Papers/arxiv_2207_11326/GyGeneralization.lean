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

public import Papers.arxiv_2207_11326.AlmkvistMeurman
public import Papers.arxiv_2207_11326.PHurwitzSeries
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating

import TauCeti.Data.Nat.Choose.Lucas

/-!
# Common Generalization of Gy's Theorem and the Almkvist–Meurman Theorem

This module formalizes Section 2 of `main.tex` (Eqs. `(10)`–`(15)`,
Theorem 7 , and Theorem 8 ), studying the two-parameter
exponential generating series
$$
  G_j(h, k; X) = \frac{(e^{hX} - 1)^j}{j!} \frac{kX}{e^{kX} - 1}
    \in \mathbb{Q}\llbracket X \rrbracket
$$
and its exponential coefficients
$$
  c_n(j; h, k) = \sum_{i=0}^{n-j} \binom{n}{i} h^{n-i} S(n - i, j) k^i B_i,
$$
which specialize to Gy's Bernoulli–Stirling generating series for $h = 1, j = k$ and to the
Almkvist–Meurman generating series for $j = 1$.

## Main declarations

- `gyAlmkvistMeurmanSeries`, `gyAlmkvistMeurmanCoeff`,
  `factorial_mul_coeff_gyAlmkvistMeurmanSeries`: the exponential generating function
  $\frac{(e^{hX}-1)^j}{j!} \frac{kX}{e^{kX}-1}$ (Eq. `(10)`) and its closed-form
  Stirling–Bernoulli coefficient formula (Eq. `(11)`)
- `gyAlmkvistMeurmanSeries_one`, `gyAlmkvistMeurmanCoeff_one`,
  `gyAlmkvistMeurmanSeries_one_eq_almkvistMeurmanSeries`, `gyAlmkvistMeurmanSeries_gy`:
  specializations to $j = 1$ (Almkvist–Meurman) and $h = 1, j = k$ (Gy)
- `stirlingSecondPow_mul_bernoulliPowerSeries`: the formal generating-series identity
  $\frac{(e^X - 1)^j}{j!} B(X) = \frac{X}{j} \frac{(e^X - 1)^{j-1}}{(j-1)!}$ for $j \ge 1$
- `gyAlmkvistMeurmanSeries_isHurwitzSeries`, `gyAlmkvistMeurmanCoeff_mem_range_intCast`,
  `gy_theorem_isHurwitzSeries`, `almkvistMeurman_of_gyAlmkvistMeurman`: sufficiency of the prime
  divisibility condition $\forall p \mid j,\, p \mid h \lor p \mid k$ via the three-case
  $p$-Hurwitz decomposition (Theorem 7, Eqs. `(12)`–`(14)`), and its specializations to Gy's
  theorem and the Almkvist–Meurman theorem
- `not_isPIntegral_gyAlmkvistMeurmanCoeff_add_pred`, `not_isHurwitzSeries_gyAlmkvistMeurmanSeries`,
  `gyAlmkvistMeurmanSeries_isHurwitzSeries_iff`: necessity of the prime divisibility condition via
  von Staudt–Clausen and Lucas's congruence at degree $n = j + p - 1$ (Theorem 8, Eq. `(15)`)

## Source correspondence

- `main.tex`, Section 2, Eq. `(10)` and Eq. `(11)`
  (, lines 327–343): `gyAlmkvistMeurmanSeries`, `gyAlmkvistMeurmanCoeff`,
  `factorial_mul_coeff_gyAlmkvistMeurmanSeries`, `gyAlmkvistMeurmanSeries_one`,
  `gyAlmkvistMeurmanCoeff_one`, `gyAlmkvistMeurmanSeries_one_eq_almkvistMeurmanSeries`,
  `gyAlmkvistMeurmanSeries_gy`
- `main.tex`, Section 2, Theorem 7 (,
  Eqs. `(12)`–`(14)` , , , lines 345–388):
  `stirlingSecondPow_mul_bernoulliPowerSeries`, `gyAlmkvistMeurmanSeries_isHurwitzSeries`,
  `gyAlmkvistMeurmanCoeff_mem_range_intCast`, `gy_theorem_isHurwitzSeries`,
  `almkvistMeurman_of_gyAlmkvistMeurman`
- `main.tex`, Section 2, Theorem 8 (, Eq. `(15)`
  , lines 392–408): `not_isPIntegral_gyAlmkvistMeurmanCoeff_add_pred`,
  `not_isHurwitzSeries_gyAlmkvistMeurmanSeries`, `gyAlmkvistMeurmanSeries_isHurwitzSeries_iff`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11326

open Finset PowerSeries

/-! ### Generating function and closed-form coefficients -/

/-- The common generalization of Gy's generating function and the Almkvist–Meurman generating
function,
$$
  G_j(h, k; X) = \frac{(e^{hX} - 1)^j}{j!} \frac{kX}{e^{kX} - 1}
    \in \mathbb{Q}\llbracket X \rrbracket.
$$ -/
noncomputable def gyAlmkvistMeurmanSeries (j : ℕ) (h k : ℚ) : PowerSeries ℚ :=
  PowerSeries.rescale h (PowerSeries.stirlingSecondPow ℚ j) *
    PowerSeries.rescale k (bernoulliPowerSeries ℚ)

/-- Definitional unfolding of `gyAlmkvistMeurmanSeries`. -/
theorem gyAlmkvistMeurmanSeries_def (j : ℕ) (h k : ℚ) :
    gyAlmkvistMeurmanSeries j h k =
      PowerSeries.rescale h (PowerSeries.stirlingSecondPow ℚ j) *
        PowerSeries.rescale k (bernoulliPowerSeries ℚ) := rfl

/-- The $n$-th exponential coefficient
$$
  c_n(j; h, k) = \sum_{i=0}^{n-j} \binom{n}{i} h^{n-i} S(n - i, j) k^i B_i \in \mathbb{Q}
$$
of `gyAlmkvistMeurmanSeries j h k` (equal to $0$ when $n < j$). -/
noncomputable def gyAlmkvistMeurmanCoeff (j n : ℕ) (h k : ℚ) : ℚ :=
  if j ≤ n then
    ∑ i ∈ Finset.range (n + 1 - j),
      (n.choose i : ℚ) * h ^ (n - i) * (Nat.stirlingSecond (n - i) j : ℚ) * k ^ i * bernoulli i
  else 0

/-- Definitional unfolding of `gyAlmkvistMeurmanCoeff`. -/
theorem gyAlmkvistMeurmanCoeff_def (j n : ℕ) (h k : ℚ) :
    gyAlmkvistMeurmanCoeff j n h k =
      if j ≤ n then
        ∑ i ∈ Finset.range (n + 1 - j),
          (n.choose i : ℚ) * h ^ (n - i) * (Nat.stirlingSecond (n - i) j : ℚ) * k ^ i * bernoulli i
      else 0 := rfl

/-- When $n < j$, `gyAlmkvistMeurmanCoeff j n h k` vanishes. -/
@[simp, grind =]
theorem gyAlmkvistMeurmanCoeff_of_lt {j n : ℕ} (hjn : n < j) (h k : ℚ) :
    gyAlmkvistMeurmanCoeff j n h k = 0 := by
  rw [gyAlmkvistMeurmanCoeff, ite_eq_right (Nat.not_le.mpr hjn)]

/-- When $j \le n$, `gyAlmkvistMeurmanCoeff j n h k` expands as the truncated Stirling–Bernoulli
binomial convolution. -/
theorem gyAlmkvistMeurmanCoeff_of_le {j n : ℕ} (hjn : j ≤ n) (h k : ℚ) :
    gyAlmkvistMeurmanCoeff j n h k =
      ∑ i ∈ Finset.range (n + 1 - j),
        (n.choose i : ℚ) * h ^ (n - i) * (Nat.stirlingSecond (n - i) j : ℚ) * k ^ i *
          bernoulli i := by
  rw [gyAlmkvistMeurmanCoeff, ite_eq_left hjn]

private lemma factorial_mul_choose_eq_gam (n i : ℕ) (hi : i ≤ n) :
    (n.factorial : ℚ) = (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) := by
  have h := Nat.choose_mul_factorial_mul_factorial hi
  exact_mod_cast h.symm

/-- Closed-form exponential coefficient identity: for all $j, n \in \mathbb{N}$ and
$h, k \in \mathbb{Q}$,
$$
  n!\, [X^n] \left(\frac{(e^{hX} - 1)^j}{j!} \frac{kX}{e^{kX} - 1}\right)
  = \sum_{i=0}^{n-j} \binom{n}{i} h^{n-i} S(n - i, j) k^i B_i.
$$ -/
@[simp, grind =]
theorem factorial_mul_coeff_gyAlmkvistMeurmanSeries (j n : ℕ) (h k : ℚ) :
    PowerSeries.coeff n (gyAlmkvistMeurmanSeries j h k) * (n.factorial : ℚ) =
      gyAlmkvistMeurmanCoeff j n h k := by
  rw [gyAlmkvistMeurmanSeries, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i b ↦ PowerSeries.coeff b (PowerSeries.rescale h (PowerSeries.stirlingSecondPow ℚ j)) *
        PowerSeries.coeff i (PowerSeries.rescale k (bernoulliPowerSeries ℚ))),
    Finset.sum_mul]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      PowerSeries.coeff (n - i) (PowerSeries.rescale h (PowerSeries.stirlingSecondPow ℚ j)) *
        PowerSeries.coeff i (PowerSeries.rescale k (bernoulliPowerSeries ℚ)) *
        (n.factorial : ℚ) =
      (n.choose i : ℚ) * h ^ (n - i) * (Nat.stirlingSecond (n - i) j : ℚ) * k ^ i *
        bernoulli i := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_stirlingSecondPow, bernoulliPowerSeries, PowerSeries.coeff_mk,
      Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply,
      factorial_mul_choose_eq_gam n i hin]
    have hfi : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hfni : ((n - i).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
    field_simp [hfi, hfni]
  rw [Finset.sum_congr rfl hterm]
  by_cases hjn : j ≤ n
  · rw [gyAlmkvistMeurmanCoeff_of_le hjn]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : n + 1 - j ≤ n + 1)) fun i hi hni ↦ ?_
    rw [Finset.mem_range] at hi hni
    have hlt : n - i < j := by omega
    simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
  · rw [gyAlmkvistMeurmanCoeff_of_lt (Nat.not_le.mp hjn)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hlt : n - i < j := by omega
    simp [Nat.stirlingSecond_eq_zero_of_lt hlt]

private lemma rescale_X_rat (a : ℚ) :
    PowerSeries.rescale a PowerSeries.X = a • PowerSeries.X := by
  ext n
  rw [PowerSeries.coeff_rescale, map_smul, PowerSeries.coeff_X, smul_eq_mul]
  split_ifs with hn
  · subst hn; simp
  · simp

private lemma rescale_smul_rat (a c : ℚ) (f : PowerSeries ℚ) :
    PowerSeries.rescale a (c • f) = c • PowerSeries.rescale a f := by
  ext n
  simp [PowerSeries.coeff_rescale, mul_left_comm]

/-- Specialization to $j = 1$: multiplying `gyAlmkvistMeurmanSeries 1 h k` by $e^{kX} - 1$ recovers
$kX (e^{hX} - 1)$, matching the Almkvist–Meurman generating series. -/
theorem gyAlmkvistMeurmanSeries_one (h k : ℚ) :
    gyAlmkvistMeurmanSeries 1 h k * (PowerSeries.rescale k (PowerSeries.exp ℚ) - 1) =
      (k • PowerSeries.X) * (PowerSeries.rescale h (PowerSeries.exp ℚ) - 1) := by
  rw [gyAlmkvistMeurmanSeries, PowerSeries.stirlingSecondPow_one, map_sub, map_one, mul_assoc,
    ← map_one (PowerSeries.rescale k), ← map_sub, ← map_mul, bernoulliPowerSeries_mul_exp_sub_one,
    rescale_X_rat, mul_comm]

/-- Specialization of the closed-form coefficient $c_n(1; h, k)$ to $j = 1$, recovering the
Almkvist–Meurman polynomial $M_n(h, k)$. -/
theorem gyAlmkvistMeurmanCoeff_one (n : ℕ) (h k : ℚ) :
    gyAlmkvistMeurmanCoeff 1 n h k = almkvistMeurman n h k := by
  cases n with
  | zero =>
    rw [gyAlmkvistMeurmanCoeff_of_lt Nat.zero_lt_one, almkvistMeurman_zero]
  | succ m =>
    rw [gyAlmkvistMeurmanCoeff_of_le (Nat.succ_pos m), almkvistMeurman_def]
    have hrange : m + 1 + 1 - 1 = m + 1 := by omega
    rw [hrange]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m + 1 := Finset.mem_range.mp hi
    have hsub : m + 1 - i = (m - i) + 1 := by omega
    rw [hsub, Nat.stirlingSecond_one_right, Nat.cast_one]
    ring

/-- Specialization of `gyAlmkvistMeurmanSeries j h k` to $j = 1$: as formal power series,
$G_1(h, k; X)$ equals the Almkvist–Meurman exponential generating function. -/
theorem gyAlmkvistMeurmanSeries_one_eq_almkvistMeurmanSeries (h k : ℚ) :
    gyAlmkvistMeurmanSeries 1 h k = almkvistMeurmanSeries h k := by
  ext n
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_right_cancel₀ hfac
  rw [factorial_mul_coeff_gyAlmkvistMeurmanSeries, factorial_mul_coeff_almkvistMeurmanSeries,
    gyAlmkvistMeurmanCoeff_one]

/-- Specialization to $h = 1$ and $j = k$: `gyAlmkvistMeurmanSeries k 1 k` is Gy's
Bernoulli–Stirling generating series $\frac{(e^X - 1)^k}{k!} \frac{kX}{e^{kX} - 1}$. -/
theorem gyAlmkvistMeurmanSeries_gy (k : ℕ) :
    gyAlmkvistMeurmanSeries k 1 k =
      PowerSeries.stirlingSecondPow ℚ k * PowerSeries.rescale (k : ℚ) (bernoulliPowerSeries ℚ) := by
  rw [gyAlmkvistMeurmanSeries, PowerSeries.rescale_one, RingHom.id_apply]

/-! ### Generating-series identity and sufficiency of the prime condition -/

/-- Formal generating-series identity for $j \ge 1$:
$$
  \frac{(e^X - 1)^j}{j!} B(X) = \frac{X}{j} \frac{(e^X - 1)^{j-1}}{(j-1)!}.
$$ -/
theorem stirlingSecondPow_mul_bernoulliPowerSeries {j : ℕ} (hj : 0 < j) :
    PowerSeries.stirlingSecondPow ℚ j * bernoulliPowerSeries ℚ =
      ((1 : ℚ) / (j : ℚ)) • (PowerSeries.X * PowerSeries.stirlingSecondPow ℚ (j - 1)) := by
  have hexp_ne : (PowerSeries.exp ℚ - 1 : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have h1 := congr_arg (PowerSeries.coeff 1) h0
    simp at h1
  apply mul_right_cancel₀ hexp_ne
  have hlhs :
      (PowerSeries.stirlingSecondPow ℚ j * bernoulliPowerSeries ℚ) * (PowerSeries.exp ℚ - 1) =
        PowerSeries.stirlingSecondPow ℚ j * PowerSeries.X := by
    rw [mul_assoc, bernoulliPowerSeries_mul_exp_sub_one]
  have hpow :
      (j.factorial : ℚ) • PowerSeries.stirlingSecondPow ℚ j =
        ((j - 1).factorial : ℚ) •
          (PowerSeries.stirlingSecondPow ℚ (j - 1) * (PowerSeries.exp ℚ - 1)) := by
    rw [← PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, ← smul_mul_assoc,
      ← PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, ← pow_succ,
      Nat.sub_add_cancel hj]
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hfj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfm0 : ((j - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - 1))
  have hfac_eq : (j : ℚ) * ((j - 1).factorial : ℚ) = (j.factorial : ℚ) := by
    exact_mod_cast Nat.mul_factorial_pred hj.ne'
  have hstirl :
      ((1 : ℚ) / (j : ℚ)) • (PowerSeries.stirlingSecondPow ℚ (j - 1) * (PowerSeries.exp ℚ - 1)) =
        PowerSeries.stirlingSecondPow ℚ j := by
    have hstep1 :
        ((j - 1).factorial : ℚ) •
          (PowerSeries.stirlingSecondPow ℚ (j - 1) * (PowerSeries.exp ℚ - 1)) =
        (j.factorial : ℚ) • PowerSeries.stirlingSecondPow ℚ j := hpow.symm
    have hstep2 := congr_arg (((1 : ℚ) / (j.factorial : ℚ)) • ·) hstep1
    rw [smul_smul, smul_smul, one_div_mul_cancel hfj0, one_smul, ← hfac_eq] at hstep2
    have hscalar : (1 / ((j : ℚ) * ((j - 1).factorial : ℚ))) * ((j - 1).factorial : ℚ) =
        (1 : ℚ) / (j : ℚ) := by
      field_simp [hj0, hfm0]
    rwa [hscalar] at hstep2
  have hrhs :
      (((1 : ℚ) / (j : ℚ)) • (PowerSeries.X * PowerSeries.stirlingSecondPow ℚ (j - 1))) *
        (PowerSeries.exp ℚ - 1) =
      PowerSeries.stirlingSecondPow ℚ j * PowerSeries.X := by
    rw [smul_mul_assoc, mul_assoc, mul_comm PowerSeries.X, ← smul_mul_assoc, hstirl]
  rw [hlhs, hrhs]

/-- Common generalization of Gy's theorem and the Almkvist–Meurman theorem: if $j \ge 1$ and $h, k$
are integers such that every prime divisor of $j$ divides $h$ or $k$, then
$\frac{(e^{hX} - 1)^j}{j!} \frac{kX}{e^{kX} - 1}$ is a Hurwitz series. -/
theorem gyAlmkvistMeurmanSeries_isHurwitzSeries {j : ℕ} (hj : 0 < j) {h k : ℤ}
    (hprime : ∀ p : ℕ, p.Prime → p ∣ j → (p : ℤ) ∣ h ∨ (p : ℤ) ∣ k) :
    IsHurwitzSeries (gyAlmkvistMeurmanSeries j (h : ℚ) (k : ℚ)) := by
  rw [isHurwitzSeries_iff_forall_prime_isPHurwitzSeries]
  intro p hp
  by_cases hph : (p : ℤ) ∣ h
  · obtain ⟨c, rfl⟩ := hph
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hconst : PowerSeries.constantCoeff (PowerSeries.stirlingSecondPow ℚ j) = 0 := by
      rw [PowerSeries.constantCoeff_stirlingSecondPow, ite_eq_right hj.ne']
    have hhurw_div :
        IsHurwitzSeries (((1 : ℚ) / (p : ℚ)) •
          PowerSeries.rescale (((p : ℤ) * c : ℤ) : ℚ) (PowerSeries.stirlingSecondPow ℚ j)) := by
      intro n
      obtain ⟨z, hz⟩ :=
        (isHurwitzSeries_stirlingSecondPow j).exists_mul_coeff_rescale_of_constantCoeff_zero
          hconst ((p : ℤ) * c) n
      refine ⟨c * z, ?_⟩
      rw [map_smul, smul_eq_mul, mul_assoc, hz]
      push_cast
      field_simp [hp0]
    have hfac_eq :
        gyAlmkvistMeurmanSeries j (((p : ℤ) * c : ℤ) : ℚ) (k : ℚ) =
          (((1 : ℚ) / (p : ℚ)) •
            PowerSeries.rescale (((p : ℤ) * c : ℤ) : ℚ) (PowerSeries.stirlingSecondPow ℚ j)) *
          ((p : ℚ) • PowerSeries.rescale (k : ℚ) (bernoulliPowerSeries ℚ)) := by
      rw [gyAlmkvistMeurmanSeries, smul_mul_assoc, mul_smul_comm, smul_smul,
        one_div_mul_cancel hp0, one_smul]
    rw [hfac_eq]
    exact (isPHurwitzSeries_of_isHurwitzSeries hp hhurw_div).mul hp
      (isPHurwitzSeries_prime_smul_rescale_bernoulli hp k)
  · by_cases hpk : (p : ℤ) ∣ k
    · rw [gyAlmkvistMeurmanSeries]
      exact (isPHurwitzSeries_of_isHurwitzSeries hp
        ((isHurwitzSeries_stirlingSecondPow j).rescale_int h)).mul hp
        (isPHurwitzSeries_rescale_bernoulli_of_dvd hp hpk)
    · have hpj : ¬ (p ∣ j) := fun hdvd ↦
        (hprime p hp hdvd).elim hph hpk
      have hdecomp :
          gyAlmkvistMeurmanSeries j (h : ℚ) (k : ℚ) =
            PowerSeries.rescale (h : ℚ) (PowerSeries.stirlingSecondPow ℚ j) *
              (PowerSeries.rescale (k : ℚ) (bernoulliPowerSeries ℚ) -
                PowerSeries.rescale (h : ℚ) (bernoulliPowerSeries ℚ)) +
            PowerSeries.rescale (h : ℚ)
              (PowerSeries.stirlingSecondPow ℚ j * bernoulliPowerSeries ℚ) := by
        rw [gyAlmkvistMeurmanSeries, map_mul]
        ring
      have hfirst :
          IsPHurwitzSeries p
            (PowerSeries.rescale (h : ℚ) (PowerSeries.stirlingSecondPow ℚ j) *
              (PowerSeries.rescale (k : ℚ) (bernoulliPowerSeries ℚ) -
                PowerSeries.rescale (h : ℚ) (bernoulliPowerSeries ℚ))) :=
        (isPHurwitzSeries_of_isHurwitzSeries hp
          ((isHurwitzSeries_stirlingSecondPow j).rescale_int h)).mul hp
          (isPHurwitzSeries_rescale_bernoulli_sub hp hph hpk)
      have hsec_eq :
          PowerSeries.rescale (h : ℚ)
            (PowerSeries.stirlingSecondPow ℚ j * bernoulliPowerSeries ℚ) =
          ((1 : ℚ) / (j : ℚ)) •
            (((h : ℚ) • PowerSeries.X) *
              PowerSeries.rescale (h : ℚ) (PowerSeries.stirlingSecondPow ℚ (j - 1))) := by
        rw [stirlingSecondPow_mul_bernoulliPowerSeries hj, rescale_smul_rat, map_mul,
          rescale_X_rat]
      have hhurw_prod :
          IsHurwitzSeries
            (((h : ℚ) • PowerSeries.X) *
              PowerSeries.rescale (h : ℚ) (PowerSeries.stirlingSecondPow ℚ (j - 1))) :=
        (isHurwitzSeries_X.zsmul h).mul
          ((isHurwitzSeries_stirlingSecondPow (j - 1)).rescale_int h)
      have hsecond :
          IsPHurwitzSeries p
            (PowerSeries.rescale (h : ℚ)
              (PowerSeries.stirlingSecondPow ℚ j * bernoulliPowerSeries ℚ)) := by
        rw [hsec_eq]
        exact (isPHurwitzSeries_of_isHurwitzSeries hp hhurw_prod).smul_rat hp
          (isPIntegral_div_natCast_of_not_dvd hp hpj 1)
      rw [hdecomp]
      exact hfirst.add hp hsecond

/-- Integrality of the closed-form coefficients `gyAlmkvistMeurmanCoeff j n h k` under the prime
divisibility hypothesis. -/
theorem gyAlmkvistMeurmanCoeff_mem_range_intCast {j : ℕ} (hj : 0 < j) {h k : ℤ}
    (hprime : ∀ p : ℕ, p.Prime → p ∣ j → (p : ℤ) ∣ h ∨ (p : ℤ) ∣ k) (n : ℕ) :
    gyAlmkvistMeurmanCoeff j n (h : ℚ) (k : ℚ) ∈ Set.range Int.cast := by
  obtain ⟨z, hz⟩ := gyAlmkvistMeurmanSeries_isHurwitzSeries hj hprime n
  rw [factorial_mul_coeff_gyAlmkvistMeurmanSeries] at hz
  exact ⟨z, hz.symm⟩

/-- Gy's theorem as the specialization $h = 1, j = k$: for every positive integer $k$,
$\frac{(e^X - 1)^k}{k!} \frac{kX}{e^{kX} - 1}$ is a Hurwitz series. -/
theorem gy_theorem_isHurwitzSeries {k : ℕ} (hk : 0 < k) :
    IsHurwitzSeries (gyAlmkvistMeurmanSeries k 1 (k : ℚ)) := by
  have h1 : ((1 : ℤ) : ℚ) = 1 := Int.cast_one
  rw [← h1]
  refine gyAlmkvistMeurmanSeries_isHurwitzSeries hk fun p _ hpj ↦ ?_
  exact Or.inr (Int.natCast_dvd_natCast.mpr hpj)

/-- Deduction of the Almkvist–Meurman integrality theorem from the $j = 1$ specialization of the
Gy–Almkvist–Meurman integrality theorem. -/
theorem almkvistMeurman_of_gyAlmkvistMeurman (n : ℕ) (h k : ℤ) :
    almkvistMeurman n (h : ℚ) (k : ℚ) ∈ Set.range Int.cast := by
  have hmem := gyAlmkvistMeurmanCoeff_mem_range_intCast (j := 1) one_pos
    (fun p hp hp1 ↦ absurd (Nat.dvd_one.mp hp1) hp.ne_one) n (h := h) (k := k)
  rwa [gyAlmkvistMeurmanCoeff_one] at hmem

/-! ### Necessity of the prime divisibility condition -/

private lemma not_isPIntegral_intCast_mul_of_not_dvd {p : ℕ} (hp : p.Prime) {c : ℤ}
    (hc : ¬ ((p : ℤ) ∣ c)) {q : ℚ} (hq : ¬ IsPIntegral p q) :
    ¬ IsPIntegral p ((c : ℚ) * q) := by
  have hq_den : p ∣ q.den := Classical.not_not.mp hq
  intro hprod
  set r : ℚ := (c : ℚ) * q
  have hden_q0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hden_r0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hrelQ : (r.num : ℚ) / (r.den : ℚ) = (c : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
    rw [Rat.num_div_den, Rat.num_div_den]
  have hcrossQ : (r.num : ℚ) * (q.den : ℚ) = (c : ℚ) * (q.num : ℚ) * (r.den : ℚ) := by
    have hmul := congr_arg (· * ((r.den : ℚ) * (q.den : ℚ))) hrelQ
    field_simp [hden_q0, hden_r0] at hmul
    linarith
  have hcrossZ : r.num * (q.den : ℤ) = c * q.num * (r.den : ℤ) := by exact_mod_cast hcrossQ
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpdvd_lhs : (p : ℤ) ∣ r.num * (q.den : ℤ) :=
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hq_den) _
  rw [hcrossZ] at hpdvd_lhs
  have hnot_qnum : ¬ ((p : ℤ) ∣ q.num) := by
    intro hqn
    have hqn_nat : p ∣ q.num.natAbs := Int.natCast_dvd.mp hqn
    have hpgcd : p ∣ 1 := q.reduced.gcd_eq_one ▸ Nat.dvd_gcd hqn_nat hq_den
    exact hp.ne_one (Nat.dvd_one.mp hpgcd)
  rcases hpZ.dvd_mul.mp hpdvd_lhs with h1 | h2
  · rcases hpZ.dvd_mul.mp h1 with hc' | hqn'
    · exact hc hc'
    · exact hnot_qnum hqn'
  · exact hprod (Int.natCast_dvd_natCast.mp h2)

/-- Necessity witness at degree $n = j + p - 1$: if $p$ is a prime dividing $j$ that divides
neither $h$ nor $k$, then the $(j + p - 1)$-th exponential coefficient of
`gyAlmkvistMeurmanSeries j h k` is not $p$-integral. -/
theorem not_isPIntegral_gyAlmkvistMeurmanCoeff_add_pred {j : ℕ} (hj : 0 < j) {h k : ℤ} {p : ℕ}
    (hp : p.Prime) (hpj : p ∣ j) (hph : ¬ ((p : ℤ) ∣ h)) (hpk : ¬ ((p : ℤ) ∣ k)) :
    ¬ IsPIntegral p (gyAlmkvistMeurmanCoeff j (j + p - 1) (h : ℚ) (k : ℚ)) := by
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 : 2 ≤ p := hp.two_le
  have hle : j ≤ j + p - 1 := by omega
  have hrange : j + p - 1 + 1 - j = p := by omega
  rw [gyAlmkvistMeurmanCoeff_of_le hle, hrange]
  have hp_succ : p = (p - 1) + 1 := by omega
  set term : ℕ → ℚ := fun i ↦
    ((j + p - 1).choose i : ℚ) * (h : ℚ) ^ (j + p - 1 - i) *
      (Nat.stirlingSecond (j + p - 1 - i) j : ℚ) * (k : ℚ) ^ i * bernoulli i
  have hsplit : ∑ i ∈ Finset.range p, term i =
      (∑ i ∈ Finset.range (p - 1), term i) + term (p - 1) := by
    conv_lhs => rw [hp_succ, Finset.sum_range_succ]
  rw [hsplit]
  have hinit : IsPIntegral p (∑ i ∈ Finset.range (p - 1), term i) := by
    refine IsPIntegral.sum hp _ fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hb : IsPIntegral p (bernoulli i) := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [bernoulli_zero]
        exact isPIntegral_one hp.ne_one
      · exact isPIntegral_bernoulli_of_not_dvd hp (Nat.not_dvd_of_pos_of_lt hi0 hi)
    have hc1 : IsPIntegral p (((j + p - 1).choose i : ℤ) : ℚ) :=
      isPIntegral_intCast p _ hp.ne_one
    have hc2 : IsPIntegral p ((h ^ (j + p - 1 - i) : ℤ) : ℚ) :=
      isPIntegral_intCast p _ hp.ne_one
    have hc3 : IsPIntegral p ((Nat.stirlingSecond (j + p - 1 - i) j : ℤ) : ℚ) :=
      isPIntegral_intCast p _ hp.ne_one
    have hc4 : IsPIntegral p ((k ^ i : ℤ) : ℚ) :=
      isPIntegral_intCast p _ hp.ne_one
    dsimp only [term]
    push_cast at hc1 hc2 hc3 hc4
    exact (((hc1.mul hp hc2).mul hp hc3).mul hp hc4).mul hp hb
  have hsub_j : j + p - 1 - (p - 1) = j := by omega
  have hchoose_symm : (j + p - 1).choose (p - 1) = (j + p - 1).choose j :=
    Nat.choose_symm_of_eq_add (by omega : j + p - 1 = (p - 1) + j)
  have hlast_eq :
      term (p - 1) =
        ((((j + p - 1).choose j : ℤ) * h ^ j * k ^ (p - 1) : ℤ) : ℚ) * bernoulli (p - 1) := by
    dsimp only [term]
    rw [hsub_j, Nat.stirlingSecond_self, hchoose_symm]
    push_cast
    ring
  have hnot_dvd_choose : ¬ (p ∣ (j + p - 1).choose j) := by
    obtain ⟨r, rfl⟩ := hpj
    have hup : p * r + p - 1 = p * r + (p - 1) := by omega
    rw [hup]
    have : Fact p.Prime := ⟨hp⟩
    have hlucas := Choose.choose_mul_add_mul_modEq_choose_nat (p := p) (a := r) (b := r)
      (c := p - 1) (by omega : p - 1 < p)
    rw [Nat.choose_self] at hlucas
    intro hdvd
    have hmod0 : (p * r + (p - 1)).choose (p * r) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hmod1 : (p * r + (p - 1)).choose (p * r) % p = 1 % p := hlucas
    rw [hmod0, Nat.mod_eq_of_lt hp.one_lt] at hmod1
    exact zero_ne_one hmod1
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnot_dvd_coeff : ¬ ((p : ℤ) ∣ ((j + p - 1).choose j : ℤ) * h ^ j * k ^ (p - 1)) := by
    intro hdvd
    rcases hpZ.dvd_mul.mp hdvd with h1 | hk'
    · rcases hpZ.dvd_mul.mp h1 with hch' | hh'
      · exact hnot_dvd_choose (Int.natCast_dvd_natCast.mp hch')
      · exact hph (hpZ.dvd_of_dvd_pow hh')
    · exact hpk (hpZ.dvd_of_dvd_pow hk')
  have hlast_not : ¬ IsPIntegral p (term (p - 1)) := by
    rw [hlast_eq]
    exact not_isPIntegral_intCast_mul_of_not_dvd hp hnot_dvd_coeff
      (not_isPIntegral_bernoulli_pred hp)
  intro htot
  have hdiff := htot.sub hp hinit
  rw [add_sub_cancel_left] at hdiff
  exact hlast_not hdiff

/-- Necessity of the prime divisibility condition: if $p$ is a prime dividing $j$ that divides
neither $h$ nor $k$, then $\frac{(e^{hX} - 1)^j}{j!} \frac{kX}{e^{kX} - 1}$ is not a Hurwitz
series. -/
theorem not_isHurwitzSeries_gyAlmkvistMeurmanSeries {j : ℕ} (hj : 0 < j) {h k : ℤ} {p : ℕ}
    (hp : p.Prime) (hpj : p ∣ j) (hph : ¬ ((p : ℤ) ∣ h)) (hpk : ¬ ((p : ℤ) ∣ k)) :
    ¬ IsHurwitzSeries (gyAlmkvistMeurmanSeries j (h : ℚ) (k : ℚ)) := by
  intro hhurw
  obtain ⟨z, hz⟩ := hhurw (j + p - 1)
  rw [factorial_mul_coeff_gyAlmkvistMeurmanSeries] at hz
  apply not_isPIntegral_gyAlmkvistMeurmanCoeff_add_pred hj hp hpj hph hpk
  rw [hz]
  exact isPIntegral_intCast p z hp.ne_one

/-- Complete characterization of when $\frac{(e^{hX} - 1)^j}{j!} \frac{kX}{e^{kX} - 1}$ is a
Hurwitz series for $j \ge 1$ and $h, k \in \mathbb{Z}$: it holds if and only if every prime
divisor of $j$ divides $h$ or $k$. -/
theorem gyAlmkvistMeurmanSeries_isHurwitzSeries_iff {j : ℕ} (hj : 0 < j) (h k : ℤ) :
    IsHurwitzSeries (gyAlmkvistMeurmanSeries j (h : ℚ) (k : ℚ)) ↔
      ∀ p : ℕ, p.Prime → p ∣ j → (p : ℤ) ∣ h ∨ (p : ℤ) ∣ k := by
  constructor
  · intro hhurw
    by_contra hnot
    push Not at hnot
    obtain ⟨p, hp, hpj, hph, hpk⟩ := hnot
    exact not_isHurwitzSeries_gyAlmkvistMeurmanSeries hj hp hpj hph hpk hhurw
  · exact gyAlmkvistMeurmanSeries_isHurwitzSeries hj

end Papers.arxiv_2207_11326
