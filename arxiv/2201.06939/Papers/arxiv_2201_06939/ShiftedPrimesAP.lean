module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Teja Somu, Vidyanshu Mishra, "On Power
   Values of Sum of Divisors function in Arithmetic Progressions", arXiv:2201.06939 (v2),
   https://arxiv.org/abs/2201.06939. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
import PaperLib.NumberTheory.Sieve.TypeIIPerron

/-!
# Shifted-Smooth Primes in Arithmetic Progressions

This module formalizes the shifted-smooth prime counting function $\pi_{a,b}(x, y)$ and its
unconditional lower bound under standard Lean axioms from Section 2 of Sai Teja Somu and
Vidyanshu Mishra, *"On Power Values of Sum of Divisors function in Arithmetic Progressions"*
(`arXiv:2201.06939v2`).

For positive coprime integers $a, b$ and real parameters $x, y$, the counting function
$$\pi_{a,b}(x, y) = \left|\left\{\frac{x}{2} \le p \le x :
  p \text{ prime},\; p \equiv b \pmod{a},\; P(p + 1) \le y\right\}\right|$$
counts primes $p \in [x / 2, x]$ in the arithmetic progression $b \bmod a$ whose shifted value
$p + 1$ has greatest prime factor $P(p + 1) \le y$ (`Nat.maxPrimeFac`). Using the full-moduli
Bombieri–Vinogradov theorem (`Chebyshev.exists_bombieri_vinogradov_psiIntMod`) together with the
Prime Number Theorem on disjoint dyadic prime blocks, we establish that for every $\alpha > 1 / 2$
there exist $\gamma(\alpha) > 0$ (depending only on $\alpha$) and $x_1(\alpha, a) \ge 2$
(depending only on $\alpha$ and $a$) such that
$$\pi_{a,b}(x, x^\alpha) \ge \frac{\gamma(\alpha) x}{\varphi(a) \log x}$$
for all $x \ge x_1(\alpha, a)$ whenever $\gcd(a, b) = 1$ and $a, b \ge 1$.

## Main declarations

- `Papers.arxiv_2201_06939.smoothProgPrimes`: finite set of primes $p \in [x / 2, x]$ with
  $p \equiv b \pmod{a}$ and $P(p + 1) \le y$, with membership characterization
  `mem_smoothProgPrimes`, monotonicity `smoothProgPrimes_mono_right`, congruence invariance
  `smoothProgPrimes_congr_mod`, and shifted prime divisor bound
  `prime_dvd_succ_le_of_mem_smoothProgPrimes`.
- `Papers.arxiv_2201_06939.piProgSmooth`: shifted-smooth prime counting function
  $\pi_{a,b}(x, y)$, with `card_smoothProgPrimes_eq_piProgSmooth`, `piProgSmooth_mono_right`,
  `piProgSmooth_of_lt_two`, and concrete evaluation `piProgSmooth_four_one_six_three`.
- `Papers.arxiv_2201_06939.exists_piProgSmooth_rpow_ge` and
  `Papers.arxiv_2201_06939.exists_piProgSmooth_rpow_ge_of_coprime`: lower bound
  $\pi_{a,b}(x, x^\alpha) \ge \gamma(\alpha) x / (\varphi(a) \log x)$ for $\alpha > 1 / 2$.

## Source correspondence

`main.tex` (Section 2, lines 107–123):
- Line 107 (definition of $\pi_{a,b}(x, y)$): `smoothProgPrimes`, `piProgSmooth`,
  `mem_smoothProgPrimes`, `card_smoothProgPrimes_eq_piProgSmooth`.
- Lemma 1 (`LemmaMatomaki`, lines 111–123): `exists_piProgSmooth_rpow_ge`,
  `exists_piProgSmooth_rpow_ge_of_coprime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_06939

/-! ### Shifted-smooth prime finite set and counting function -/

/-- Finite set of primes $p \in [x / 2, x]$ satisfying $p \equiv b \pmod{a}$ whose shifted value
$p + 1$ has greatest prime factor $P(p + 1) \le y$. -/
noncomputable def smoothProgPrimes (a b : ℕ) (x y : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈x / 2⌉₊ ⌊x⌋₊).filter
    (fun p ↦ p.Prime ∧ p ≡ b [MOD a] ∧ ((p + 1).maxPrimeFac : ℝ) ≤ y)

/-- Definitional formula for `smoothProgPrimes`. -/
theorem smoothProgPrimes_def (a b : ℕ) (x y : ℝ) :
    smoothProgPrimes a b x y =
      (Finset.Icc ⌈x / 2⌉₊ ⌊x⌋₊).filter
        (fun p ↦ p.Prime ∧ p ≡ b [MOD a] ∧ ((p + 1).maxPrimeFac : ℝ) ≤ y) := by rfl

/-- Membership characterization for `smoothProgPrimes`: a natural number $p$ belongs to
`smoothProgPrimes a b x y` if and only if $p$ is prime, $x / 2 \le p \le x$, $p \equiv b \pmod{a}$,
and $P(p + 1) \le y$. -/
@[simp, grind =]
theorem mem_smoothProgPrimes {a b p : ℕ} {x y : ℝ} :
    p ∈ smoothProgPrimes a b x y ↔
      p.Prime ∧ x / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ p ≡ b [MOD a] ∧
        ((p + 1).maxPrimeFac : ℝ) ≤ y := by
  rw [smoothProgPrimes_def, Finset.mem_filter, Finset.mem_Icc]
  by_cases hx : x < 2
  · constructor
    · rintro ⟨⟨_, hp_hi⟩, hp_pr, _, _⟩
      have hp2 : 2 ≤ p := hp_pr.two_le
      rcases lt_or_ge x 0 with hx0 | hx0
      · rw [Nat.floor_of_nonpos hx0.le] at hp_hi; omega
      · have hpx : (p : ℝ) ≤ x := (Nat.cast_le.mpr hp_hi).trans (Nat.floor_le hx0)
        have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp2
        linarith
    · rintro ⟨hp_pr, _, hpx, _, _⟩
      have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
      linarith
  · have hx2 : 2 ≤ x := not_lt.mp hx
    rw [Nat.ceil_le, Nat.le_floor_iff (by linarith)]
    tauto

/-- Monotonicity of `smoothProgPrimes` in the smoothness bound $y$. -/
theorem smoothProgPrimes_mono_right {a b : ℕ} {x y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    smoothProgPrimes a b x y₁ ⊆ smoothProgPrimes a b x y₂ := by
  intro p hp
  rw [mem_smoothProgPrimes] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.trans hy⟩

/-- Congruence invariance of `smoothProgPrimes` in the residue parameter $b$ modulo $a$. -/
theorem smoothProgPrimes_congr_mod {a b₁ b₂ : ℕ} (h : b₁ ≡ b₂ [MOD a]) (x y : ℝ) :
    smoothProgPrimes a b₁ x y = smoothProgPrimes a b₂ x y := by
  ext p
  simp only [mem_smoothProgPrimes]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4.trans h, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4.trans h.symm, h5⟩⟩

/-- For $x < 2$, `smoothProgPrimes a b x y` is empty because every prime is at least $2$. -/
theorem smoothProgPrimes_of_lt_two {a b : ℕ} {x : ℝ} (hx : x < 2) (y : ℝ) :
    smoothProgPrimes a b x y = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hp_mem := mem_smoothProgPrimes.mp hp
  have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp_mem.1.two_le
  linarith [hp_mem.2.2.1]

/-- Every prime factor $q \mid p + 1$ of an element $p$ of `smoothProgPrimes a b x y` satisfies
$q \le y$. -/
theorem prime_dvd_succ_le_of_mem_smoothProgPrimes {a b p q : ℕ} {x y : ℝ}
    (hp : p ∈ smoothProgPrimes a b x y) (hq : q.Prime) (hdvd : q ∣ p + 1) :
    (q : ℝ) ≤ y := by
  have hle : q ≤ (p + 1).maxPrimeFac := Nat.le_maxPrimeFac (Nat.succ_ne_zero p) hq hdvd
  exact (Nat.cast_le.mpr hle).trans (mem_smoothProgPrimes.mp hp).2.2.2.2

/-- Counting function $\pi_{a,b}(x, y)$ of primes $p \in [x / 2, x]$ satisfying
$p \equiv b \pmod{a}$ and $P(p + 1) \le y$. -/
noncomputable def piProgSmooth (a b : ℕ) (x y : ℝ) : ℕ :=
  (smoothProgPrimes a b x y).card

/-- Definitional formula for `piProgSmooth`. -/
theorem piProgSmooth_def (a b : ℕ) (x y : ℝ) :
    piProgSmooth a b x y = (smoothProgPrimes a b x y).card := by rfl

/-- Cardinality of `smoothProgPrimes` equals `piProgSmooth`. -/
@[simp, grind =]
theorem card_smoothProgPrimes_eq_piProgSmooth (a b : ℕ) (x y : ℝ) :
    (smoothProgPrimes a b x y).card = piProgSmooth a b x y := by rfl

/-- Monotonicity of `piProgSmooth` in the smoothness bound $y$. -/
theorem piProgSmooth_mono_right {a b : ℕ} {x y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    piProgSmooth a b x y₁ ≤ piProgSmooth a b x y₂ :=
  Finset.card_le_card (smoothProgPrimes_mono_right hy)

/-- Congruence invariance of `piProgSmooth` in the residue parameter $b$ modulo $a$. -/
theorem piProgSmooth_congr_mod {a b₁ b₂ : ℕ} (h : b₁ ≡ b₂ [MOD a]) (x y : ℝ) :
    piProgSmooth a b₁ x y = piProgSmooth a b₂ x y := by
  rw [piProgSmooth_def, piProgSmooth_def, smoothProgPrimes_congr_mod h]

/-- For $x < 2$, `piProgSmooth a b x y = 0`. -/
@[simp]
theorem piProgSmooth_of_lt_two {a b : ℕ} {x : ℝ} (hx : x < 2) (y : ℝ) :
    piProgSmooth a b x y = 0 := by
  rw [piProgSmooth_def, smoothProgPrimes_of_lt_two hx, Finset.card_empty]

/-- Concrete evaluation at $a = 4$, $b = 1$, $x = 6$, $y = 3$: the unique prime $p \in [3, 6]$
with $p \equiv 1 \pmod 4$ and $P(p + 1) \le 3$ is $p = 5$ ($5 + 1 = 6$, $P(6) = 3$). -/
theorem smoothProgPrimes_four_one_six_three :
    smoothProgPrimes 4 1 6 3 = {5} := by
  ext p
  rw [mem_smoothProgPrimes, Finset.mem_singleton]
  constructor
  · rintro ⟨hp_pr, hlo, hhi, hmod, _⟩
    have hp3 : 3 ≤ p := by
      have : (3 : ℝ) ≤ p := by linarith
      exact_mod_cast this
    have hp6 : p ≤ 6 := by exact_mod_cast hhi
    interval_cases p
    · exfalso; revert hmod; decide
    · exfalso; exact absurd hp_pr (by decide)
    · rfl
    · exfalso; exact absurd hp_pr (by decide)
  · rintro rfl
    refine ⟨by decide, by norm_num, by norm_num, by decide, ?_⟩
    have h6 : (6 : ℕ).maxPrimeFac = 3 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.maxPrimeFac_mul (by decide) (by decide),
        Nat.Prime.maxPrimeFac_eq_self (by decide), Nat.Prime.maxPrimeFac_eq_self (by decide)]
      decide
    rw [show 5 + 1 = 6 by rfl, h6]
    norm_num

/-- Concrete evaluation $\pi_{4,1}(6, 3) = 1$. -/
theorem piProgSmooth_four_one_six_three :
    piProgSmooth 4 1 6 3 = 1 := by
  rw [piProgSmooth_def, smoothProgPrimes_four_one_six_three, Finset.card_singleton]

/-! ### Disjoint dyadic prime blocks and reciprocal totient lower bound -/

private def dyadicPrimes (N : ℕ) : Finset ℕ :=
  (Finset.Ioc N (2 * N)).filter Nat.Prime

private lemma exists_dyadicPrimes_sum_inv_totient_ge :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ ⦃N : ℕ⦄, N₀ ≤ N →
      1 / (4 * Real.log (2 * (N : ℝ))) ≤ ∑ q ∈ dyadicPrimes N, (q.totient : ℝ)⁻¹ := by
  obtain ⟨C, hC_pos, hPNT⟩ := MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_poly_error 1
  obtain ⟨X₁, _, hlog_14⟩ := Real.exists_threshold_rpow_log_le 1 (1 / 4) (by norm_num)
  let N₀ : ℕ := max 4 (⌈max X₁ (max ((16 : ℝ) ^ 4) (Real.exp (12 * C)))⌉₊)
  refine ⟨N₀, le_max_left _ _, fun N hN ↦ ?_⟩
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN_ceil : ⌈max X₁ (max ((16 : ℝ) ^ 4) (Real.exp (12 * C)))⌉₊ ≤ N :=
    (le_max_right _ _).trans hN
  have hN_max : max X₁ (max ((16 : ℝ) ^ 4) (Real.exp (12 * C))) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hN_ceil)
  have hNX₁ : X₁ ≤ 2 * (N : ℝ) := ((le_max_left _ _).trans hN_max).trans (by linarith)
  have hN16 : (16 : ℝ) ^ 4 ≤ 2 * (N : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans hN_max)).trans (by linarith)
  have hN_exp : Real.exp (12 * C) ≤ (N : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hN_max)
  have hN_real4 : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hN_pos : (0 : ℝ) < N := by linarith
  have hlogN_ge : 12 * C ≤ Real.log N := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hN_exp
  have hlogN_pos : 0 < Real.log N := by linarith [mul_pos (by norm_num : (0 : ℝ) < 12) hC_pos]
  have hlog2N_ge : Real.log N ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log hN_pos (by linarith)
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := hlogN_pos.trans_le hlog2N_ge
  have hpsi_N : Chebyshev.psi (N : ℝ) ≤ (N : ℝ) + (N : ℝ) / 12 := by
    have h1 := (abs_le.mp (hPNT (N : ℝ) (by linarith))).2
    rw [Real.rpow_one] at h1
    have h2 : C * (N : ℝ) / Real.log N ≤ (N : ℝ) / 12 := by
      rw [div_le_div_iff₀ hlogN_pos (by norm_num)]
      nlinarith
    linarith
  have hpsi_2N : 2 * (N : ℝ) - (N : ℝ) / 6 ≤ Chebyshev.psi (2 * (N : ℝ)) := by
    have h1 := (abs_le.mp (hPNT (2 * (N : ℝ)) (by linarith))).1
    rw [Real.rpow_one] at h1
    have h2 : C * (2 * (N : ℝ)) / Real.log (2 * (N : ℝ)) ≤ (N : ℝ) / 6 := by
      rw [div_le_div_iff₀ hlog2N_pos (by norm_num)]
      nlinarith
    linarith
  have hpsi_theta : Chebyshev.psi (2 * (N : ℝ)) - Chebyshev.theta (2 * (N : ℝ)) ≤ (N : ℝ) / 4 := by
    have h1 := Chebyshev.psi_sub_theta_le (x := 2 * (N : ℝ)) (by linarith)
    let z : ℝ := 2 * (N : ℝ)
    have hz_pos : 0 < z := by dsimp [z]; positivity
    have hlog_z : Real.log z ≤ z ^ (1 / 4 : ℝ) := by
      simpa using hlog_14 z hNX₁
    have h16_z : (16 : ℝ) ≤ z ^ (1 / 4 : ℝ) := by
      have hr := Real.rpow_le_rpow (by positivity) hN16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (16 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at hr
      norm_num at hr
      exact hr
    have hz_prod : z ^ (1 / 4 : ℝ) * z ^ (1 / 2 : ℝ) * z ^ (1 / 4 : ℝ) = z := by
      rw [← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos]; norm_num
    have h2 : 2 * Real.sqrt z * Real.log z ≤ (N : ℝ) / 4 := by
      rw [Real.sqrt_eq_rpow]
      calc 2 * z ^ (1 / 2 : ℝ) * Real.log z
          ≤ 2 * z ^ (1 / 2 : ℝ) * z ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_z (by positivity)
        _ = (1 / 8 : ℝ) * (16 * z ^ (1 / 2 : ℝ) * z ^ (1 / 4 : ℝ)) := by ring
        _ ≤ (1 / 8 : ℝ) * (z ^ (1 / 4 : ℝ) * z ^ (1 / 2 : ℝ) * z ^ (1 / 4 : ℝ)) := by gcongr
        _ = (N : ℝ) / 4 := by rw [hz_prod]; dsimp [z]; ring
    exact h1.trans h2
  have htheta_diff : (N : ℝ) / 2 ≤ Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ) := by
    linarith [Chebyshev.theta_le_psi (N : ℝ)]
  have htheta_eq : Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ) =
      ∑ q ∈ dyadicPrimes N, Real.log q := by
    rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast,
      show ⌊2 * (N : ℝ)⌋₊ = 2 * N by exact_mod_cast Nat.floor_natCast (2 * N)]
    have hsp : Finset.Ioc 0 (2 * N) = Finset.Ioc 0 N ∪ Finset.Ioc N (2 * N) := by
      ext q; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    rw [hsp, Finset.filter_union, Finset.sum_union (Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega)]
    dsimp [dyadicPrimes]
    ring
  have hcard : (N : ℝ) / (2 * Real.log (2 * (N : ℝ))) ≤ ((dyadicPrimes N).card : ℝ) := by
    have hub : ∑ q ∈ dyadicPrimes N, Real.log q ≤
        ((dyadicPrimes N).card : ℝ) * Real.log (2 * (N : ℝ)) := by
      refine (Finset.sum_le_sum fun q hq ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      rcases Finset.mem_filter.mp hq with ⟨hqI, hq_pr⟩
      exact Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
        ((by exact_mod_cast (Finset.mem_Ioc.mp hqI).2 : (q : ℝ) ≤ ((2 * N : ℕ) : ℝ)).trans_eq
          (by push_cast; rfl))
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc 1 / (4 * Real.log (2 * (N : ℝ)))
      = ((N : ℝ) / (2 * Real.log (2 * (N : ℝ)))) * (2 * (N : ℝ))⁻¹ := by
          field_simp [hN_pos.ne', hlog2N_pos.ne']; ring
    _ ≤ ((dyadicPrimes N).card : ℝ) * (2 * (N : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _q ∈ dyadicPrimes N, (2 * (N : ℝ))⁻¹ := by simp
    _ ≤ ∑ q ∈ dyadicPrimes N, (q.totient : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rcases Finset.mem_filter.mp hq with ⟨hqI, hq_pr⟩
          have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pr.pos)
          have htot_le : (q.totient : ℝ) ≤ 2 * (N : ℝ) := by
            have h1 : q.totient ≤ 2 * N := (Nat.totient_le q).trans (Finset.mem_Ioc.mp hqI).2
            exact (Nat.cast_le.mpr h1).trans_eq (by push_cast; rfl)
          exact inv_anti₀ htot_pos htot_le

private noncomputable def qBlockSet (β₁ δ x : ℝ) : Finset ℕ :=
  (Finset.range ⌊(δ / 2) * Real.log x⌋₊).biUnion
    (fun j ↦ dyadicPrimes (2 ^ j * (⌊x ^ β₁⌋₊ + 1)))

private lemma dyadic_endpoint_lt_rpow {β₁ δ x : ℝ} (hβ₁ : 0 < β₁) (hδ : 0 < δ)
    (hx2 : 2 ≤ x) (hx3 : (3 : ℝ) ^ (2 / δ) ≤ x) {j : ℕ}
    (hj : j < ⌊(δ / 2) * Real.log x⌋₊) :
    ((2 ^ (j + 1) * (⌊x ^ β₁⌋₊ + 1) : ℕ) : ℝ) < x ^ (β₁ + δ) := by
  let J : ℕ := ⌊(δ / 2) * Real.log x⌋₊
  let U₀ : ℕ := ⌊x ^ β₁⌋₊ + 1
  have hx_pos : 0 < x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hjJ : j + 1 ≤ J := hj
  have h2_exp1 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h2_pow_J : (2 : ℝ) ^ (j + 1) ≤ x ^ (δ / 2) := by
    have hp1 : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ J :=
      pow_le_pow_right₀ (by norm_num) hjJ
    have hp2 : (2 : ℝ) ^ J ≤ Real.exp (J : ℝ) := by
      calc (2 : ℝ) ^ J ≤ (Real.exp 1) ^ J := pow_le_pow_left₀ (by norm_num) h2_exp1 J
        _ = Real.exp (J : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hp3 : Real.exp (J : ℝ) ≤ x ^ (δ / 2) := by
      have hJ_le : (J : ℝ) ≤ (δ / 2) * Real.log x := Nat.floor_le (by positivity)
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      exact Real.exp_le_exp.mpr hJ_le
    exact (hp1.trans hp2).trans hp3
  have hU₀_le : (U₀ : ℝ) ≤ 2 * x ^ β₁ := by
    have h1 : (1 : ℝ) ≤ x ^ β₁ := Real.one_le_rpow (by linarith) hβ₁.le
    have hfl : (⌊x ^ β₁⌋₊ : ℝ) ≤ x ^ β₁ := Nat.floor_le (by positivity)
    dsimp [U₀]; push_cast; linarith
  have hx_delta2 : (2 : ℝ) < x ^ (δ / 2) := by
    have hr := Real.rpow_le_rpow (by positivity) hx3 (by positivity : 0 ≤ δ / 2)
    rw [← Real.rpow_mul (by norm_num), show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'],
      Real.rpow_one] at hr
    linarith
  have hprod_pos : 0 < x ^ (δ / 2) * x ^ β₁ := by positivity
  calc ((2 ^ (j + 1) * U₀ : ℕ) : ℝ)
      = (2 : ℝ) ^ (j + 1) * (U₀ : ℝ) := by push_cast; rfl
    _ ≤ x ^ (δ / 2) * (2 * x ^ β₁) :=
        mul_le_mul h2_pow_J hU₀_le (by positivity) (by positivity)
    _ = 2 * (x ^ (δ / 2) * x ^ β₁) := by ring
    _ < x ^ (δ / 2) * (x ^ (δ / 2) * x ^ β₁) :=
        mul_lt_mul_of_pos_right hx_delta2 hprod_pos
    _ = x ^ (β₁ + δ) := by
        rw [← mul_assoc, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        congr 1; ring

private lemma mem_qBlockSet_bounds {β₁ δ x : ℝ} (hβ₁ : 0 < β₁) (hδ : 0 < δ)
    (hx2 : 2 ≤ x) (hx3 : (3 : ℝ) ^ (2 / δ) ≤ x) {q : ℕ} (hq : q ∈ qBlockSet β₁ δ x) :
    q.Prime ∧ x ^ β₁ < (q : ℝ) ∧ (q : ℝ) < x ^ (β₁ + δ) := by
  rcases Finset.mem_biUnion.mp hq with ⟨j, hj, hqj⟩
  rcases Finset.mem_filter.mp hqj with ⟨hqI, hq_pr⟩
  rcases Finset.mem_Ioc.mp hqI with ⟨hq_lo, hq_hi⟩
  let U₀ : ℕ := ⌊x ^ β₁⌋₊ + 1
  have hU₀_le : U₀ ≤ 2 ^ j * U₀ := Nat.le_mul_of_pos_left U₀ (pow_pos two_pos j)
  have hlo : x ^ β₁ < (q : ℝ) := by
    have h1 : x ^ β₁ < (U₀ : ℝ) := by dsimp [U₀]; push_cast; exact Nat.lt_floor_add_one _
    exact h1.trans (Nat.cast_lt.mpr (hU₀_le.trans_lt hq_lo))
  have hhi_nat : q ≤ 2 ^ (j + 1) * U₀ := by
    simpa [pow_succ', mul_assoc] using hq_hi
  have hhi : (q : ℝ) < x ^ (β₁ + δ) :=
    (Nat.cast_le.mpr hhi_nat).trans_lt
      (dyadic_endpoint_lt_rpow hβ₁ hδ hx2 hx3 (Finset.mem_range.mp hj))
  exact ⟨hq_pr, hlo, hhi⟩

private lemma pairwiseDisjoint_dyadicPrimes (U₀ : ℕ) (S : Set ℕ) :
    S.PairwiseDisjoint (fun j ↦ dyadicPrimes (2 ^ j * U₀)) := by
  intro j₁ _ j₂ _ hne
  refine Finset.disjoint_left.mpr fun q h1 h2 ↦ ?_
  have h1I := Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1
  have h2I := Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 * (2 ^ j₁ * U₀) ≤ 2 ^ j₂ * U₀ := by
      have hp : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right two_pos hlt
      simpa [pow_succ', mul_assoc] using Nat.mul_le_mul_right U₀ hp
    omega
  · have hpow : 2 * (2 ^ j₂ * U₀) ≤ 2 ^ j₁ * U₀ := by
      have hp : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right two_pos hgt
      simpa [pow_succ', mul_assoc] using Nat.mul_le_mul_right U₀ hp
    omega

private lemma sum_qBlockSet_inv_totient_ge {N₀ : ℕ}
    (hdyad : ∀ ⦃N : ℕ⦄, N₀ ≤ N →
      1 / (4 * Real.log (2 * (N : ℝ))) ≤ ∑ q ∈ dyadicPrimes N, (q.totient : ℝ)⁻¹)
    {β₁ δ x : ℝ} (hβ₁ : 0 < β₁) (hδ : 0 < δ) (hβ_sum : β₁ + δ ≤ 1)
    (hx2 : 2 ≤ x) (hxN₀ : (N₀ : ℝ) ≤ x ^ β₁) (hx3 : (3 : ℝ) ^ (2 / δ) ≤ x)
    (hx_exp : Real.exp (4 / δ) ≤ x) :
    δ / 16 ≤ ∑ q ∈ qBlockSet β₁ δ x, (q.totient : ℝ)⁻¹ := by
  let J : ℕ := ⌊(δ / 2) * Real.log x⌋₊
  let U₀ : ℕ := ⌊x ^ β₁⌋₊ + 1
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_ge : 4 / δ ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp
  have hδ_log : 2 ≤ (δ / 2) * Real.log x := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ δ / 2)
    rwa [show (δ / 2) * (4 / δ) = 2 by field_simp [hδ.ne']; ring] at hmul
  have hJ_lb : (δ / 4) * Real.log x ≤ (J : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((δ / 2) * Real.log x)
    change _ < (J : ℝ) + 1 at hlt
    linarith
  have hN₀_U₀ : N₀ ≤ U₀ := by
    have hfl : N₀ ≤ ⌊x ^ β₁⌋₊ := Nat.le_floor hxN₀
    dsimp [U₀]; omega
  rw [qBlockSet, Finset.sum_biUnion (pairwiseDisjoint_dyadicPrimes U₀ _)]
  have hblock : ∀ j ∈ Finset.range J,
      1 / (4 * Real.log x) ≤ ∑ q ∈ dyadicPrimes (2 ^ j * U₀), (q.totient : ℝ)⁻¹ := by
    intro j hj
    let N : ℕ := 2 ^ j * U₀
    have hN₀_N : N₀ ≤ N := hN₀_U₀.trans (Nat.le_mul_of_pos_left U₀ (pow_pos two_pos j))
    have hN1 : (1 : ℝ) ≤ N := by
      have : 1 ≤ N := Nat.mul_pos (pow_pos two_pos j) (Nat.succ_pos _)
      exact_mod_cast this
    have h2N_lt_x : 2 * (N : ℝ) < x := by
      have h1 : 2 * (N : ℝ) = ((2 ^ (j + 1) * U₀ : ℕ) : ℝ) := by
        dsimp [N]; rw [pow_succ', mul_assoc]; push_cast; ring
      rw [h1]
      exact (dyadic_endpoint_lt_rpow hβ₁ hδ hx2 hx3 (Finset.mem_range.mp hj)).trans_le
        ((Real.rpow_le_rpow_of_exponent_le (by linarith) hβ_sum).trans_eq (Real.rpow_one x))
    have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
    have hlog_le : Real.log (2 * (N : ℝ)) ≤ Real.log x :=
      Real.log_le_log (by linarith) h2N_lt_x.le
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left hlog_le (by norm_num))).trans (hdyad hN₀_N)
  calc δ / 16
      = ((δ / 4) * Real.log x) * (1 / (4 * Real.log x)) := by
          field_simp [hlogx_pos.ne']; ring
    _ ≤ (J : ℝ) * (1 / (4 * Real.log x)) :=
          mul_le_mul_of_nonneg_right hJ_lb (by positivity)
    _ = ∑ _j ∈ Finset.range J, (1 / (4 * Real.log x)) := by simp
    _ ≤ ∑ j ∈ Finset.range J, ∑ q ∈ dyadicPrimes (2 ^ j * U₀), (q.totient : ℝ)⁻¹ :=
          Finset.sum_le_sum hblock

/-! ### Shifted-prime smoothness and multiplicity-two double counting -/

private noncomputable def innerPrimes (a b : ℕ) (x : ℝ) (q : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊x / 2⌋₊ ⌊x - 1⌋₊).filter
    (fun p ↦ p.Prime ∧ p ≡ b [MOD a] ∧ (p : ℤ) ≡ -1 [ZMOD q])

private lemma dvd_succ_of_intModEq_neg_one {p q : ℕ} (h : (p : ℤ) ≡ -1 [ZMOD q]) :
    q ∣ p + 1 := by
  have hdvd : (q : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := by
    simpa [sub_neg_eq_add] using Int.modEq_iff_dvd.mp h.symm
  exact Int.natCast_dvd_natCast.mp hdvd

private lemma innerPrimes_subset_smoothProgPrimes (a b : ℕ) {q : ℕ} {α' β₂ x : ℝ}
    (hβ₂_le : β₂ ≤ α') (hx6 : 6 ≤ x) (hq_pr : q.Prime)
    (hq_lo : x ^ (1 - α') < (q : ℝ)) (hq_hi : (q : ℝ) < x ^ β₂) :
    innerPrimes a b x q ⊆ smoothProgPrimes a b x (x ^ α') := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr, hp_mod, hp_q⟩
  rcases Finset.mem_Ioc.mp hpI with ⟨hp_lo_fl, hp_hi_fl⟩
  have hx_pos : 0 < x := by linarith
  have hp_lo : x / 2 ≤ (p : ℝ) := by
    have h1 : x / 2 < (⌊x / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (x / 2)
    have h2 : (⌊x / 2⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_lo_fl
    linarith
  have hp_succ_le : ((p + 1 : ℕ) : ℝ) ≤ x := by
    have h1 : (p : ℝ) ≤ x - 1 :=
      (Nat.cast_le.mpr hp_hi_fl).trans (Nat.floor_le (by linarith))
    push_cast; linarith
  obtain ⟨k, hk⟩ := dvd_succ_of_intModEq_neg_one hp_q
  have hk_ne : k ≠ 0 := by
    intro hk0; rw [hk0, mul_zero] at hk; omega
  have hmax_eq : (p + 1).maxPrimeFac = max q k.maxPrimeFac := by
    rw [hk, Nat.maxPrimeFac_mul hq_pr.ne_zero hk_ne, hq_pr.maxPrimeFac_eq_self]
  have hq_le_α : (q : ℝ) ≤ x ^ α' :=
    hq_hi.le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hβ₂_le)
  have hk_le_α : (k.maxPrimeFac : ℝ) ≤ x ^ α' := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
    have hprod_le : x ^ (1 - α') * (k : ℝ) ≤ x ^ (1 - α') * x ^ α' := by
      calc x ^ (1 - α') * (k : ℝ)
          ≤ (q : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hq_lo.le hk_pos.le
        _ = ((p + 1 : ℕ) : ℝ) := by exact_mod_cast hk.symm
        _ ≤ x := hp_succ_le
        _ = x ^ (1 - α') * x ^ α' := by
            rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
    have hk_rpow : (k : ℝ) ≤ x ^ α' :=
      le_of_mul_le_mul_left hprod_le (Real.rpow_pos_of_pos hx_pos _)
    exact (Nat.cast_le.mpr Nat.maxPrimeFac_le).trans hk_rpow
  rw [mem_smoothProgPrimes]
  refine ⟨hp_pr, hp_lo, by push_cast at hp_succ_le; linarith, hp_mod, ?_⟩
  rw [hmax_eq, Nat.cast_max]
  exact max_le hq_le_α hk_le_α

private lemma card_filter_innerPrimes_le_two {a b : ℕ} {α' x : ℝ}
    (hα'_hi : α' ≤ 3 / 5) (hx6 : 6 ≤ x) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ x ^ (1 - α') < (q : ℝ)) (p : ℕ) :
    (Q.filter (fun q ↦ p ∈ innerPrimes a b x q)).card ≤ 2 := by
  by_contra! hgt
  let F : Finset ℕ := Q.filter (fun q ↦ p ∈ innerPrimes a b x q)
  change 2 < F.card at hgt
  obtain ⟨q₁, hq₁F⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have hcard1 : 1 < (F.erase q₁).card := by
    rw [Finset.card_erase_of_mem hq₁F]; omega
  obtain ⟨q₂, hq₂E⟩ := Finset.card_pos.mp (by omega : 0 < (F.erase q₁).card)
  have hcard2 : 0 < ((F.erase q₁).erase q₂).card := by
    rw [Finset.card_erase_of_mem hq₂E]; omega
  obtain ⟨q₃, hq₃E⟩ := Finset.card_pos.mp hcard2
  have hne21 : q₂ ≠ q₁ := (Finset.mem_erase.mp hq₂E).1
  have hq₂F : q₂ ∈ F := (Finset.mem_erase.mp hq₂E).2
  have hne32 : q₃ ≠ q₂ := (Finset.mem_erase.mp hq₃E).1
  have hne31 : q₃ ≠ q₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hq₃E).2).1
  have hq₃F : q₃ ∈ F := (Finset.mem_erase.mp (Finset.mem_erase.mp hq₃E).2).2
  rcases Finset.mem_filter.mp hq₁F with ⟨hq₁Q, hp₁⟩
  rcases Finset.mem_filter.mp hq₂F with ⟨hq₂Q, hp₂⟩
  rcases Finset.mem_filter.mp hq₃F with ⟨hq₃Q, hp₃⟩
  have h1 := hQ q₁ hq₁Q
  have h2 := hQ q₂ hq₂Q
  have h3 := hQ q₃ hq₃Q
  have hdvd1 : q₁ ∣ p + 1 := dvd_succ_of_intModEq_neg_one (Finset.mem_filter.mp hp₁).2.2.2
  have hdvd2 : q₂ ∣ p + 1 := dvd_succ_of_intModEq_neg_one (Finset.mem_filter.mp hp₂).2.2.2
  have hdvd3 : q₃ ∣ p + 1 := dvd_succ_of_intModEq_neg_one (Finset.mem_filter.mp hp₃).2.2.2
  have hcop12 : q₁.Coprime q₂ := (Nat.coprime_primes h1.1 h2.1).mpr hne21.symm
  have hcop13 : q₁.Coprime q₃ := (Nat.coprime_primes h1.1 h3.1).mpr hne31.symm
  have hcop23 : q₂.Coprime q₃ := (Nat.coprime_primes h2.1 h3.1).mpr hne32.symm
  have hdvd123 : q₁ * q₂ * q₃ ∣ p + 1 :=
    (hcop13.mul_left hcop23).mul_dvd_of_dvd_of_dvd
      (hcop12.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2) hdvd3
  have hprod_le_x : (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) ≤ x := by
    have hle_nat : q₁ * q₂ * q₃ ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hdvd123
    have hp_hi : (p : ℝ) ≤ x - 1 :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1).2).trans
        (Nat.floor_le (by linarith))
    have hcast : (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast hle_nat
    linarith
  have hx_pos : 0 < x := by linarith
  have hrpow_pos : 0 < x ^ (1 - α') := Real.rpow_pos_of_pos hx_pos _
  have hprod_gt : (x ^ (1 - α')) ^ 3 < (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) := by
    have h12 : x ^ (1 - α') * x ^ (1 - α') < (q₁ : ℝ) * (q₂ : ℝ) :=
      mul_lt_mul'' h1.2 h2.2 hrpow_pos.le hrpow_pos.le
    calc (x ^ (1 - α')) ^ 3
        = (x ^ (1 - α') * x ^ (1 - α')) * x ^ (1 - α') := by ring
      _ < ((q₁ : ℝ) * (q₂ : ℝ)) * (q₃ : ℝ) :=
          mul_lt_mul'' h12 h3.2 (by positivity) hrpow_pos.le
  have hx_lt_cube : x ≤ (x ^ (1 - α')) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
      (by push_cast; linarith : (1 : ℝ) ≤ (1 - α') * (3 : ℕ))
  linarith

private lemma sum_card_innerPrimes_le_two_mul_piProgSmooth (a b : ℕ) {α' β₂ x : ℝ}
    (hα'_hi : α' ≤ 3 / 5) (hβ₂_le : β₂ ≤ α') (hx6 : 6 ≤ x)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ x ^ (1 - α') < (q : ℝ) ∧ (q : ℝ) < x ^ β₂) :
    (∑ q ∈ Q, ((innerPrimes a b x q).card : ℝ)) ≤ 2 * (piProgSmooth a b x (x ^ α') : ℝ) := by
  classical
  let S : Finset ℕ := smoothProgPrimes a b x (x ^ α')
  have hnat : (∑ q ∈ Q, (innerPrimes a b x q).card) ≤ 2 * S.card := by
    calc ∑ q ∈ Q, (innerPrimes a b x q).card
        = ∑ q ∈ Q, ∑ p ∈ S, (if p ∈ innerPrimes a b x q then 1 else 0) := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            have hsub := innerPrimes_subset_smoothProgPrimes a b hβ₂_le hx6
              (hQ q hq).1 (hQ q hq).2.1 (hQ q hq).2.2
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr hsub]
      _ = ∑ p ∈ S, ∑ q ∈ Q, (if p ∈ innerPrimes a b x q then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ S, (Q.filter (fun q ↦ p ∈ innerPrimes a b x q)).card := by
            simp_rw [Finset.card_filter]
      _ ≤ ∑ _p ∈ S, 2 := Finset.sum_le_sum fun p _ ↦
            card_filter_innerPrimes_le_two hα'_hi hx6 Q
              (fun q hq ↦ ⟨(hQ q hq).1, (hQ q hq).2.1⟩) p
      _ = 2 * S.card := by simp [mul_comm]
  rw [piProgSmooth_def]
  exact_mod_cast hnat

/-! ### Chinese Remainder Theorem and progression Chebyshev lower bound -/

private def crtResidue (a b q : ℕ) : ℤ :=
  (b : ℤ) - (a : ℤ) * (Nat.gcdA a q * ((b : ℤ) + 1))

private lemma crtResidue_modEq_left (a b q : ℕ) :
    crtResidue a b q ≡ (b : ℤ) [ZMOD a] := by
  simp [crtResidue]

private lemma crtResidue_eq_neg_one_add {a q : ℕ} (haq : a.Coprime q) (b : ℕ) :
    crtResidue a b q = -1 + (q : ℤ) * (Nat.gcdB a q * ((b : ℤ) + 1)) := by
  have hbez := Nat.gcd_eq_gcd_ab a q
  rw [haq.gcd_eq_one, Nat.cast_one] at hbez
  dsimp [crtResidue]
  linear_combination ((b : ℤ) + 1) * hbez

private lemma crtResidue_modEq_right {a q : ℕ} (haq : a.Coprime q) (b : ℕ) :
    crtResidue a b q ≡ -1 [ZMOD q] := by
  rw [crtResidue_eq_neg_one_add haq b]
  simp

private lemma modEq_crtResidue_iff {a b q p : ℕ} (haq : a.Coprime q) :
    (p ≡ b [MOD a] ∧ (p : ℤ) ≡ -1 [ZMOD q]) ↔
      (p : ℤ) ≡ crtResidue a b q [ZMOD ((a * q : ℕ) : ℤ)] := by
  have h1 : p ≡ b [MOD a] ↔ (p : ℤ) ≡ crtResidue a b q [ZMOD a] := by
    rw [← Int.natCast_modEq_iff]
    have hm := crtResidue_modEq_left a b q
    exact ⟨fun h ↦ h.trans hm.symm, fun h ↦ h.trans hm⟩
  have h2 : (p : ℤ) ≡ -1 [ZMOD q] ↔ (p : ℤ) ≡ crtResidue a b q [ZMOD q] := by
    have hm := crtResidue_modEq_right haq b
    exact ⟨fun h ↦ h.trans hm.symm, fun h ↦ h.trans hm⟩
  rw [h1, h2, Nat.cast_mul]
  exact Int.modEq_and_modEq_iff_modEq_mul (by simpa using haq)

private lemma isCoprime_crtResidue {a b q : ℕ} (hab : a.Coprime b) (haq : a.Coprime q) :
    IsCoprime (crtResidue a b q) ((a * q : ℕ) : ℤ) := by
  rw [Nat.cast_mul]
  refine IsCoprime.mul_right ?_ ?_
  · have hbez := Nat.gcd_eq_gcd_ab b a
    rw [hab.symm.gcd_eq_one, Nat.cast_one] at hbez
    let k : ℤ := Nat.gcdA a q * ((b : ℤ) + 1)
    refine ⟨Nat.gcdA b a, Nat.gcdB b a + Nat.gcdA b a * k, ?_⟩
    change Nat.gcdA b a * ((b : ℤ) - (a : ℤ) * k) +
      (Nat.gcdB b a + Nat.gcdA b a * k) * (a : ℤ) = 1
    linear_combination -hbez
  · rw [crtResidue_eq_neg_one_add haq b]
    exact ⟨-1, Nat.gcdB a q * ((b : ℤ) + 1), by ring⟩

private lemma card_innerPrimes_mul_log_ge {a b q : ℕ} {x : ℝ}
    (hx6 : 6 ≤ x) (ha : 1 ≤ a) (hq : 1 ≤ q) (hab : a.Coprime b) (haq : a.Coprime q) :
    (x / (4 * (a.totient : ℝ))) * (q.totient : ℝ)⁻¹ -
        2 * Chebyshev.maxPsiModErrorInterval x (a * q) - 2 * Real.sqrt x * Real.log x ≤
      ((innerPrimes a b x q).card : ℝ) * Real.log x := by
  let m : ℕ := a * q
  let c : ℤ := crtResidue a b q
  have hm1 : 1 ≤ m := Nat.mul_pos ha hq
  have hcop : IsCoprime c (m : ℤ) := isCoprime_crtResidue hab haq
  have htheta_diff_eq :
      Chebyshev.thetaIntMod (x - 1) m c - Chebyshev.thetaIntMod (x / 2) m c =
        ∑ p ∈ innerPrimes a b x q, Real.log p := by
    rw [Chebyshev.thetaIntMod_def, Chebyshev.thetaIntMod_def]
    have hfl_le : ⌊x / 2⌋₊ ≤ ⌊x - 1⌋₊ := Nat.floor_mono (by linarith)
    have hsp : Finset.Ioc 0 ⌊x - 1⌋₊ =
        Finset.Ioc 0 ⌊x / 2⌋₊ ∪ Finset.Ioc ⌊x / 2⌋₊ ⌊x - 1⌋₊ := by
      ext p; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    rw [hsp, Finset.filter_union, Finset.sum_union (Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega)]
    have hset_eq : (Finset.Ioc ⌊x / 2⌋₊ ⌊x - 1⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ c [ZMOD m]) = innerPrimes a b x q := by
      ext p
      simp only [innerPrimes, Finset.mem_filter]
      rw [modEq_crtResidue_iff haq]
    rw [hset_eq]
    ring
  have htheta_ub : ∑ p ∈ innerPrimes a b x q, Real.log p ≤
      ((innerPrimes a b x q).card : ℝ) * Real.log x := by
    refine (Finset.sum_le_sum fun p hp ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr, _, _⟩
    have hpx : (p : ℝ) ≤ x :=
      ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hpI).2).trans (Nat.floor_le (by linarith))).trans
        (by linarith)
    exact Real.log_le_log (Nat.cast_pos.mpr hp_pr.pos) hpx
  have hpsi_hi_lb : (x - 1) / (m.totient : ℝ) - Chebyshev.maxPsiModErrorInterval x m ≤
      Chebyshev.psiIntMod (x - 1) m c := by
    have h := (abs_le.mp (Chebyshev.abs_psiIntMod_sub_le_maxPsiModErrorInterval
      (by linarith : 2 ≤ x - 1) (by linarith : x - 1 ≤ x) hm1 hcop)).1
    linarith
  have hpsi_lo_ub : Chebyshev.thetaIntMod (x / 2) m c ≤
      (x / 2) / (m.totient : ℝ) + Chebyshev.maxPsiModErrorInterval x m := by
    have h1 := Chebyshev.thetaIntMod_le_psiIntMod (x / 2) m c
    have h2 := (abs_le.mp (Chebyshev.abs_psiIntMod_sub_le_maxPsiModErrorInterval
      (by linarith : 2 ≤ x / 2) (by linarith : x / 2 ≤ x) hm1 hcop)).2
    linarith
  have hpp_ub : Chebyshev.psiIntMod (x - 1) m c - Chebyshev.thetaIntMod (x - 1) m c ≤
      2 * Real.sqrt x * Real.log x := by
    have h1 := (Chebyshev.psiIntMod_sub_thetaIntMod_le_psi_sub_theta (x - 1) m c).trans
      (Chebyshev.psi_sub_theta_le (by linarith : 1 ≤ x - 1))
    have h2 : 2 * Real.sqrt (x - 1) * Real.log (x - 1) ≤ 2 * Real.sqrt x * Real.log x :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num))
        (Real.log_le_log (by linarith) (by linarith))
        (Real.log_nonneg (by linarith)) (by positivity)
    exact h1.trans h2
  have hmain_lb : (x / (4 * (a.totient : ℝ))) * (q.totient : ℝ)⁻¹ ≤
      (x - 1) / (m.totient : ℝ) - (x / 2) / (m.totient : ℝ) := by
    have htot_a : (0 : ℝ) < a.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr ha)
    have htot_q : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    have htot_mul : (m.totient : ℝ) = (a.totient : ℝ) * (q.totient : ℝ) := by
      dsimp [m]; rw [Nat.totient_mul haq, Nat.cast_mul]
    rw [htot_mul, ← sub_div]
    have h1 : x / 4 ≤ (x - 1) - x / 2 := by linarith
    calc (x / (4 * (a.totient : ℝ))) * (q.totient : ℝ)⁻¹
        = (x / 4) / ((a.totient : ℝ) * (q.totient : ℝ)) := by
            field_simp [htot_a.ne', htot_q.ne']
      _ ≤ ((x - 1) - x / 2) / ((a.totient : ℝ) * (q.totient : ℝ)) :=
            div_le_div_of_nonneg_right h1 (by positivity)
  linarith

/-! ### Main lower bound for $\pi_{a,b}(x, x^\alpha)$ -/

/-- For every $\alpha > 1 / 2$, there exists $\gamma > 0$ (depending only on $\alpha$) such that
for every modulus $a \ge 1$ there exists $x_1 \ge 2$ (depending only on $\alpha$ and $a$) with
$$\pi_{a,b}(x, x^\alpha) \ge \frac{\gamma x}{\varphi(a) \log x}$$
for all coprime positive integers $b \ge 1$ ($\gcd(a, b) = 1$) and all $x \ge x_1$. -/
theorem exists_piProgSmooth_rpow_ge {α : ℝ} (hα : 1 / 2 < α) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {a : ℕ}, 1 ≤ a →
      ∃ x₁ : ℝ, 2 ≤ x₁ ∧ ∀ {b : ℕ}, 1 ≤ b → a.Coprime b → ∀ {x : ℝ}, x₁ ≤ x →
        γ * x / ((a.totient : ℝ) * Real.log x) ≤ (piProgSmooth a b x (x ^ α) : ℝ) := by
  let α' : ℝ := min α (3 / 5)
  have hα'_gt : 1 / 2 < α' := lt_min hα (by norm_num)
  have hα'_hi : α' ≤ 3 / 5 := min_le_right α (3 / 5)
  have hα'_le : α' ≤ α := min_le_left α (3 / 5)
  let ε : ℝ := (α' - 1 / 2) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let β₁ : ℝ := 1 - α'
  have hβ₁_pos : 0 < β₁ := by dsimp [β₁]; linarith
  let β₂ : ℝ := 1 / 2 - ε
  let δ : ℝ := β₂ - β₁
  have hδ_pos : 0 < δ := by dsimp [δ, β₂, β₁, ε]; linarith
  have hβ₂_le_α' : β₂ ≤ α' := by dsimp [β₂, ε]; linarith
  have hβ_sum_le1 : β₁ + δ ≤ 1 := by dsimp [δ, β₂]; linarith
  obtain ⟨N₀, hN₀_ge4, hdyad⟩ := exists_dyadicPrimes_sum_inv_totient_ge
  obtain ⟨B, hB_pos, C_bv, hC_bv_pos, hBV⟩ :=
    Chebyshev.exists_bombieri_vinogradov_psiIntMod 2 (by norm_num)
  obtain ⟨X_bv, _, hlog_bv⟩ := Real.exists_threshold_rpow_log_le B (ε / 2) (by positivity)
  obtain ⟨X_pp, _, hlog_pp⟩ := Real.exists_threshold_rpow_log_le 1 (ε / 2) (by positivity)
  refine ⟨δ / 256, by positivity, fun {a} ha ↦ ?_⟩
  let M₁ : ℝ := max 6 (max X_bv X_pp)
  let M₂ : ℝ := max (((max N₀ a : ℕ) : ℝ) ^ (1 / β₁))
    (max ((3 : ℝ) ^ (2 / δ)) (Real.exp (4 / δ)))
  let M₃ : ℝ := max ((a : ℝ) ^ (2 / ε))
    (max (Real.exp (Real.sqrt (512 * C_bv * (a : ℝ) / δ) + 1))
      ((512 * (a : ℝ) / δ) ^ (2 / ε)))
  let x₁ : ℝ := max M₁ (max M₂ M₃)
  have hx₁_ge6 : 6 ≤ x₁ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨x₁, by linarith, fun {b} _ hab {x} hx ↦ ?_⟩
  have hM₁ : M₁ ≤ x := (le_max_left _ _).trans hx
  have hM₂ : M₂ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hM₃ : M₃ ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hx6 : 6 ≤ x := (le_max_left _ _).trans hM₁
  have hx_pos : 0 < x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have htot_a_pos : (0 : ℝ) < a.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr ha)
  have htot_le_a : (a.totient : ℝ) ≤ a := Nat.cast_le.mpr (Nat.totient_le a)
  have hx_N₀a : ((max N₀ a : ℕ) : ℝ) ≤ x ^ β₁ := by
    have hr := Real.rpow_le_rpow (by positivity) ((le_max_left _ _).trans hM₂) hβ₁_pos.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ₁_pos.ne', Real.rpow_one] at hr
  have hxN₀ : (N₀ : ℝ) ≤ x ^ β₁ :=
    (Nat.cast_le.mpr (le_max_left N₀ a)).trans hx_N₀a
  have hxa_β₁ : (a : ℝ) ≤ x ^ β₁ :=
    (Nat.cast_le.mpr (le_max_right N₀ a)).trans hx_N₀a
  let Qset : Finset ℕ := qBlockSet β₁ δ x
  have hQ_props : ∀ q ∈ Qset, q.Prime ∧ x ^ β₁ < (q : ℝ) ∧ (q : ℝ) < x ^ β₂ := by
    intro q hq
    have hbnd := mem_qBlockSet_bounds hβ₁_pos hδ_pos hx2
      ((le_max_left _ _).trans ((le_max_right _ _).trans hM₂)) hq
    rwa [show β₁ + δ = β₂ by dsimp [δ]; ring] at hbnd
  have hQ_cop : ∀ q ∈ Qset, a.Coprime q := by
    intro q hq
    have hpr := (hQ_props q hq).1
    have hlt_real : (a : ℝ) < (q : ℝ) := hxa_β₁.trans_lt (hQ_props q hq).2.1
    have hlt : a < q := by exact_mod_cast hlt_real
    exact (hpr.coprime_iff_not_dvd.mpr fun hdvd ↦
      absurd (Nat.le_of_dvd (by omega) hdvd) (not_le.mpr hlt)).symm
  have hinv_sum : δ / 16 ≤ ∑ q ∈ Qset, (q.totient : ℝ)⁻¹ :=
    sum_qBlockSet_inv_totient_ge hdyad hβ₁_pos hδ_pos hβ_sum_le1 hx2 hxN₀
      ((le_max_left _ _).trans ((le_max_right _ _).trans hM₂))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hM₂))
  -- 1. Bombieri–Vinogradov error bound over {a * q | q ∈ Qset}
  have hbv_err : 2 * (∑ q ∈ Qset, Chebyshev.maxPsiModErrorInterval x (a * q)) ≤
      (δ / 256) * (x / (a.totient : ℝ)) := by
    let Q : ℝ := (a : ℝ) * x ^ β₂
    have ha_eps : (a : ℝ) ≤ x ^ (ε / 2) := by
      have hr := Real.rpow_le_rpow (by positivity) ((le_max_left _ _).trans hM₃)
        (by positivity : 0 ≤ ε / 2)
      rwa [← Real.rpow_mul (by positivity), show (2 / ε) * (ε / 2) = 1 by field_simp [hε_pos.ne'],
        Real.rpow_one] at hr
    have hlog_eps : (Real.log x) ^ B ≤ x ^ (ε / 2) :=
      hlog_bv x ((le_max_left _ _).trans ((le_max_right _ _).trans hM₁))
    have hQ_bv : Q ≤ Real.sqrt x / (Real.log x) ^ B := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos B), Real.sqrt_eq_rpow]
      calc (a : ℝ) * x ^ β₂ * (Real.log x) ^ B
          ≤ x ^ (ε / 2) * x ^ β₂ * x ^ (ε / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right ha_eps (by positivity)) hlog_eps
              (by positivity) (by positivity)
        _ = x ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
            congr 1; dsimp [β₂]; ring
    have himg_sub : Qset.image (a * ·) ⊆ Finset.Icc 1 ⌊Q⌋₊ := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
      have hq_pr := (hQ_props q hq).1
      have hq_hi := (hQ_props q hq).2.2
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos ha hq_pr.pos, Nat.le_floor ?_⟩
      dsimp [Q]; push_cast
      exact mul_le_mul_of_nonneg_left hq_hi.le (by positivity)
    have hsum_le : ∑ q ∈ Qset, Chebyshev.maxPsiModErrorInterval x (a * q) ≤
        C_bv * x / (Real.log x) ^ 2 := by
      have hinj : (Qset : Set ℕ).InjOn (a * ·) :=
        fun _ _ _ _ h ↦ mul_left_cancel₀ (by omega : a ≠ 0) h
      calc ∑ q ∈ Qset, Chebyshev.maxPsiModErrorInterval x (a * q)
          = ∑ m ∈ Qset.image (a * ·), Chebyshev.maxPsiModErrorInterval x m :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Q⌋₊, Chebyshev.maxPsiModErrorInterval x m :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub
              fun _ _ _ ↦ Chebyshev.maxPsiModErrorInterval_nonneg x _
        _ ≤ C_bv * x / (Real.log x) ^ (2 : ℝ) := hBV x hx2 Q hQ_bv
        _ = C_bv * x / (Real.log x) ^ 2 := by rw [Real.rpow_two]
    have hlog_sq_ge : 512 * C_bv * (a.totient : ℝ) / δ ≤ (Real.log x) ^ 2 := by
      have hexp_le : Real.exp (Real.sqrt (512 * C_bv * (a : ℝ) / δ) + 1) ≤ x :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hM₃)
      have hsqrt_le : Real.sqrt (512 * C_bv * (a : ℝ) / δ) ≤ Real.log x := by
        have hl := Real.log_le_log (Real.exp_pos _) hexp_le
        rw [Real.log_exp] at hl; linarith
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left htot_le_a (by positivity)) hδ_pos.le).trans hsq
    calc 2 * (∑ q ∈ Qset, Chebyshev.maxPsiModErrorInterval x (a * q))
        ≤ 2 * (C_bv * x / (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le zero_le_two
      _ ≤ (δ / 256) * (x / (a.totient : ℝ)) := by
          rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) htot_a_pos]
          have h1 := (div_le_iff₀ hδ_pos).mp hlog_sq_ge
          nlinarith
  -- 2. Prime-power error bound over Qset
  have hpp_err : (Qset.card : ℝ) * (2 * Real.sqrt x * Real.log x) ≤
      (δ / 256) * (x / (a.totient : ℝ)) := by
    have hsub : Qset ⊆ Finset.Icc 1 ⌊x ^ β₂⌋₊ := by
      intro q hq
      exact Finset.mem_Icc.mpr ⟨(hQ_props q hq).1.pos, Nat.le_floor (hQ_props q hq).2.2.le⟩
    have hcard_le : (Qset.card : ℝ) ≤ x ^ β₂ := by
      have hc : Qset.card ≤ ⌊x ^ β₂⌋₊ := (Finset.card_le_card hsub).trans_eq (by simp)
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
    have hlog_le : Real.log x ≤ x ^ (ε / 2) := by
      simpa using hlog_pp x ((le_max_right _ _).trans ((le_max_right _ _).trans hM₁))
    have hx_512 : 512 * (a.totient : ℝ) / δ ≤ x ^ (ε / 2) := by
      have hr := Real.rpow_le_rpow (by positivity)
        ((le_max_right _ _).trans ((le_max_right _ _).trans hM₃)) (by positivity : 0 ≤ ε / 2)
      rw [← Real.rpow_mul (by positivity), show (2 / ε) * (ε / 2) = 1 by field_simp [hε_pos.ne'],
        Real.rpow_one] at hr
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left htot_le_a (by norm_num)) hδ_pos.le).trans hr
    calc (Qset.card : ℝ) * (2 * Real.sqrt x * Real.log x)
        ≤ x ^ β₂ * (2 * x ^ (1 / 2 : ℝ) * x ^ (ε / 2)) := by
          rw [Real.sqrt_eq_rpow]
          exact mul_le_mul hcard_le (mul_le_mul_of_nonneg_left hlog_le (by positivity))
            (by positivity) (by positivity)
      _ = 2 * x ^ (1 - ε / 2) := by
          have h1 : x ^ β₂ * (2 * x ^ (1 / 2 : ℝ) * x ^ (ε / 2)) =
              2 * (x ^ β₂ * x ^ (1 / 2 : ℝ) * x ^ (ε / 2)) := by ring
          rw [h1, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
          congr 2; dsimp [β₂]; ring
      _ ≤ (δ / (256 * (a.totient : ℝ))) * (x ^ (ε / 2) * x ^ (1 - ε / 2)) := by
          have hcoef : (2 : ℝ) ≤ (δ / (256 * (a.totient : ℝ))) * x ^ (ε / 2) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            have h1 := (div_le_iff₀ hδ_pos).mp hx_512
            linarith
          calc 2 * x ^ (1 - ε / 2)
              ≤ ((δ / (256 * (a.totient : ℝ))) * x ^ (ε / 2)) * x ^ (1 - ε / 2) :=
                mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = _ := by ring
      _ = (δ / 256) * (x / (a.totient : ℝ)) := by
          rw [← Real.rpow_add hx_pos, add_sub_cancel, Real.rpow_one]
          field_simp [htot_a_pos.ne']
  -- 3. Sum over q ∈ Qset and combine with double counting
  have hsum_inner : (δ / 128) * (x / (a.totient : ℝ)) ≤
      (∑ q ∈ Qset, ((innerPrimes a b x q).card : ℝ)) * Real.log x := by
    have hpt : (∑ q ∈ Qset,
          ((x / (4 * (a.totient : ℝ))) * (q.totient : ℝ)⁻¹ -
            2 * Chebyshev.maxPsiModErrorInterval x (a * q) - 2 * Real.sqrt x * Real.log x)) ≤
        ∑ q ∈ Qset, (((innerPrimes a b x q).card : ℝ) * Real.log x) :=
      Finset.sum_le_sum fun q hq ↦
        card_innerPrimes_mul_log_ge hx6 ha (hQ_props q hq).1.one_lt.le hab (hQ_cop q hq)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at hpt
    have hmain_term : (δ / 64) * (x / (a.totient : ℝ)) ≤
        (x / (4 * (a.totient : ℝ))) * ∑ q ∈ Qset, (q.totient : ℝ)⁻¹ := by
      calc (δ / 64) * (x / (a.totient : ℝ))
          = (x / (4 * (a.totient : ℝ))) * (δ / 16) := by
              field_simp [htot_a_pos.ne']; ring
        _ ≤ (x / (4 * (a.totient : ℝ))) * ∑ q ∈ Qset, (q.totient : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv_sum (by positivity)
    linarith
  have hdbl := sum_card_innerPrimes_le_two_mul_piProgSmooth a b hα'_hi hβ₂_le_α' hx6 Qset hQ_props
  have hpi_α' : (δ / 256) * x / ((a.totient : ℝ) * Real.log x) ≤
      (piProgSmooth a b x (x ^ α') : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hmul_log := mul_le_mul_of_nonneg_right hdbl hlogx_pos.le
    have hdiv : (δ / 128) * x / (a.totient : ℝ) ≤
        2 * (piProgSmooth a b x (x ^ α') : ℝ) * Real.log x := by
      have heq : (δ / 128) * (x / (a.totient : ℝ)) = (δ / 128) * x / (a.totient : ℝ) := by ring
      linarith
    have h1 := (div_le_iff₀ htot_a_pos).mp hdiv
    linarith
  have hmono : (piProgSmooth a b x (x ^ α') : ℝ) ≤ (piProgSmooth a b x (x ^ α) : ℝ) :=
    Nat.cast_le.mpr
      (piProgSmooth_mono_right (Real.rpow_le_rpow_of_exponent_le (by linarith) hα'_le))
  exact hpi_α'.trans hmono

/-- Fixed-progression form of the shifted-smooth prime lower bound: for positive coprime integers
$a, b \ge 1$ and any $\alpha > 1 / 2$, there exist $\gamma > 0$ and $x_1 \ge 2$ such that
$\pi_{a,b}(x, x^\alpha) \ge \frac{\gamma x}{\varphi(a) \log x}$ for all $x \ge x_1$. -/
theorem exists_piProgSmooth_rpow_ge_of_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a.Coprime b) {α : ℝ} (hα : 1 / 2 < α) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ x₁ : ℝ, 2 ≤ x₁ ∧ ∀ {x : ℝ}, x₁ ≤ x →
      γ * x / ((a.totient : ℝ) * Real.log x) ≤ (piProgSmooth a b x (x ^ α) : ℝ) := by
  obtain ⟨γ, hγ, hall⟩ := exists_piProgSmooth_rpow_ge hα
  obtain ⟨x₁, hx₁, hbound⟩ := hall ha
  exact ⟨γ, hγ, x₁, hx₁, fun hx ↦ hbound hb hab hx⟩

end Papers.arxiv_2201_06939

end
