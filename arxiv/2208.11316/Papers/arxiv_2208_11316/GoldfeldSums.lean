module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "On a conjecture on shifted
   primes with large prime factors", arXiv:2208.11316v2, https://arxiv.org/abs/2208.11316v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import TauCeti.NumberTheory.SumPrimePow

/-!
# Goldfeld's Progression-Weighted von Mangoldt Sums

Formalization under standard Lean axioms of Goldfeld's progression-weighted von Mangoldt sums
$$L(x; u, v) = \sum_{u < m \le v} \Lambda(m) \pi(x; m, 1),$$
their exact divisor-sum evaluation at $L(x; 1, x)$, asymptotic expansions for $L(x; 1, x)$ and
$L(x; 1, x^{1/2})$, interval decomposition bounds for $L(x; x^c, x)$, and the prime-power tail
and prime-modulus transition estimates from Yuchen Ding, *On a conjecture on shifted primes with
large prime factors* (`main.tex`).

## Main declarations

- `Papers.arxiv_2208_11316.goldfeldSum`, `Papers.arxiv_2208_11316.goldfeldSum_def`,
  `Papers.arxiv_2208_11316.goldfeldSum_zero_left`,
  `Papers.arxiv_2208_11316.goldfeldSum_self`,
  `Papers.arxiv_2208_11316.goldfeldSum_nonneg`,
  `Papers.arxiv_2208_11316.goldfeldSum_eq_zero_of_le`,
  `Papers.arxiv_2208_11316.goldfeldSum_add_goldfeldSum`,
  `Papers.arxiv_2208_11316.goldfeldSum_mono_right`,
  `Papers.arxiv_2208_11316.goldfeldSum_eq_sum_filter_Icc`: definition and interval-sum
  properties of $L(x; u, v)$.
- `Papers.arxiv_2208_11316.goldfeldSum_one_self`,
  `Papers.arxiv_2208_11316.goldfeldSum_five_one_five`: exact shifted-prime logarithmic
  identity $L(x; 1, x) = \sum_{p \le x} \log(p - 1)$ and concrete evaluation
  $L(5; 1, 5) = 3\log 2$.
- `Papers.arxiv_2208_11316.exists_abs_goldfeldSum_one_self_sub_le`,
  `Papers.arxiv_2208_11316.isBigO_goldfeldSum_one_self_sub`:
  asymptotic evaluation $L(x; 1, x) = x + O(x / \log x)$.
- `Papers.arxiv_2208_11316.exists_abs_goldfeldSum_one_rpow_half_sub_le`,
  `Papers.arxiv_2208_11316.isBigO_goldfeldSum_one_rpow_half_sub`:
  asymptotic evaluation $L(x; 1, x^{1/2}) = x / 2 + O(x \log\log x / \log x)$.
- `Papers.arxiv_2208_11316.exists_goldfeldSum_rpow_self_le`: uniform upper bound
  $L(x; x^c, x) \le x / 2 - L(x; x^{1/2}, x^\theta) + O(x \log\log x / \log x)$ for
  $1 / 2 \le \theta \le c < 1$.
- `Papers.arxiv_2208_11316.exists_sum_prime_pow_primeCountingMod_mul_log_le`,
  `Papers.arxiv_2208_11316.exists_abs_sum_primesLE_primeCountingMod_mul_log_sub_goldfeldSum_le`:
  proper prime-power tail bound $O(x^{3/4} (\log x)^2)$ and transition between $L(x; x^c, x)$ and
  $\sum_{x^c \le q \le x} \pi(x; q, 1) \log q$.

## Source correspondence

`main.tex` (Section 2):
- Definition of $L(x; u, v)$ (line 144): `Papers.arxiv_2208_11316.goldfeldSum`,
  `Papers.arxiv_2208_11316.goldfeldSum_def`,
  `Papers.arxiv_2208_11316.goldfeldSum_zero_left`,
  `Papers.arxiv_2208_11316.goldfeldSum_self`,
  `Papers.arxiv_2208_11316.goldfeldSum_nonneg`,
  `Papers.arxiv_2208_11316.goldfeldSum_eq_zero_of_le`,
  `Papers.arxiv_2208_11316.goldfeldSum_add_goldfeldSum`,
  `Papers.arxiv_2208_11316.goldfeldSum_mono_right`,
  `Papers.arxiv_2208_11316.goldfeldSum_eq_sum_filter_Icc`,
  `Papers.arxiv_2208_11316.goldfeldSum_one_self`,
  `Papers.arxiv_2208_11316.goldfeldSum_five_one_five`.
- Lemma 2.1 (lines 147–150): `Papers.arxiv_2208_11316.exists_abs_goldfeldSum_one_self_sub_le`,
  `Papers.arxiv_2208_11316.isBigO_goldfeldSum_one_self_sub`.
- Lemma 2.2 (lines 152–155): `Papers.arxiv_2208_11316.exists_abs_goldfeldSum_one_rpow_half_sub_le`,
  `Papers.arxiv_2208_11316.isBigO_goldfeldSum_one_rpow_half_sub`.
- Equation `(2.2)` (lines 187–191): `Papers.arxiv_2208_11316.exists_goldfeldSum_rpow_self_le`.
- Equations `(2.7)`–`(2.8)` (lines 224–232):
  `Papers.arxiv_2208_11316.exists_sum_prime_pow_primeCountingMod_mul_log_le`,
  `Papers.arxiv_2208_11316.exists_abs_sum_primesLE_primeCountingMod_mul_log_sub_goldfeldSum_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_11316

open scoped ArithmeticFunction Asymptotics

/-! ### Progression-weighted von Mangoldt sum $L(x; u, v)$ and exact identities -/

/-- Goldfeld's progression-weighted von Mangoldt sum
$L(x; u, v) = \sum_{u < m \le v} \Lambda(m) \pi(x; m, 1)$, summed over natural numbers
$m \in (\lfloor u \rfloor_+, \lfloor v \rfloor_+]$. -/
noncomputable def goldfeldSum (x u v : ℝ) : ℝ :=
  ∑ m ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,
    (ArithmeticFunction.vonMangoldt m : ℝ) * (Nat.primeCountingMod x m 1 : ℝ)

/-- Definitional expansion of `goldfeldSum` over `Finset.Ioc ⌊u⌋₊ ⌊v⌋₊`. -/
theorem goldfeldSum_def (x u v : ℝ) :
    goldfeldSum x u v = ∑ m ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,
      (ArithmeticFunction.vonMangoldt m : ℝ) * (Nat.primeCountingMod x m 1 : ℝ) := by rfl

/-- At prime-counting cutoff $x = 0$, `goldfeldSum` vanishes. -/
@[simp, grind =]
theorem goldfeldSum_zero_left (u v : ℝ) : goldfeldSum 0 u v = 0 := by simp [goldfeldSum_def]

/-- Nonnegativity of `goldfeldSum` for all real arguments. -/
theorem goldfeldSum_nonneg (x u v : ℝ) : 0 ≤ goldfeldSum x u v := by
  rw [goldfeldSum_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Whenever $v \le u$, the summation window $(\lfloor u \rfloor_+, \lfloor v \rfloor_+]$ is empty
and `goldfeldSum x u v` vanishes. -/
theorem goldfeldSum_eq_zero_of_le (x : ℝ) {u v : ℝ} (huv : v ≤ u) : goldfeldSum x u v = 0 := by
  rw [goldfeldSum_def, Finset.Ioc_eq_empty_of_le (Nat.floor_mono huv), Finset.sum_empty]

/-- At equal cutoffs $v = u$, `goldfeldSum` vanishes. -/
@[simp, grind =]
theorem goldfeldSum_self (x u : ℝ) : goldfeldSum x u u = 0 := goldfeldSum_eq_zero_of_le x le_rfl

/-- Filter-over-`Finset.Icc` representation of `goldfeldSum` for nonnegative cutoffs
$u, v \ge 0$: summing over $\lfloor u \rfloor_+ < m \le \lfloor v \rfloor_+$ coincides with
filtering $m \in [1, \lfloor v \rfloor_+]$ by $u < m$. -/
theorem goldfeldSum_eq_sum_filter_Icc {x u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    goldfeldSum x u v = ∑ m ∈ (Finset.Icc 1 ⌊v⌋₊).filter (fun m : ℕ ↦ u < (m : ℝ)),
      (ArithmeticFunction.vonMangoldt m : ℝ) * (Nat.primeCountingMod x m 1 : ℝ) := by
  rw [goldfeldSum_def]; congr 1; ext m
  simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
  rw [← Nat.floor_lt hu, Nat.le_floor_iff hv]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨by omega, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩

/-- Interval additivity $L(x; u, w) = L(x; u, v) + L(x; v, w)$ for $0 \le u \le v \le w$. -/
theorem goldfeldSum_add_goldfeldSum (x : ℝ) {u v w : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) :
    goldfeldSum x u w = goldfeldSum x u v + goldfeldSum x v w := by
  have hv : 0 ≤ v := hu.trans huv
  have hw : 0 ≤ w := hv.trans hvw
  rw [goldfeldSum_eq_sum_filter_Icc hu hw, goldfeldSum_eq_sum_filter_Icc hu hv,
    goldfeldSum_eq_sum_filter_Icc hv hw]
  have hpart : (Finset.Icc 1 ⌊w⌋₊).filter (fun m : ℕ ↦ u < (m : ℝ)) =
      (Finset.Icc 1 ⌊v⌋₊).filter (fun m : ℕ ↦ u < (m : ℝ)) ∪
        (Finset.Icc 1 ⌊w⌋₊).filter (fun m : ℕ ↦ v < (m : ℝ)) := by
    ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    rw [Nat.le_floor_iff hw, Nat.le_floor_iff hv]
    exact ⟨fun ⟨⟨hm1, hmw⟩, hum⟩ ↦ if hmv : (m : ℝ) ≤ v then Or.inl ⟨⟨hm1, hmv⟩, hum⟩
        else Or.inr ⟨⟨hm1, hmw⟩, not_le.mp hmv⟩,
      fun h ↦ h.elim (fun ⟨⟨hm1, hmv⟩, hum⟩ ↦ ⟨⟨hm1, hmv.trans hvw⟩, hum⟩)
        (fun ⟨⟨hm1, hmw⟩, hvm⟩ ↦ ⟨⟨hm1, hmw⟩, huv.trans_lt hvm⟩)⟩
  have hdisj : Disjoint ((Finset.Icc 1 ⌊v⌋₊).filter (fun m : ℕ ↦ u < (m : ℝ)))
      ((Finset.Icc 1 ⌊w⌋₊).filter (fun m : ℕ ↦ v < (m : ℝ))) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    have hle : (m : ℝ) ≤ v :=
      (Nat.le_floor_iff hv).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).2
    linarith [(Finset.mem_filter.mp hm2).2]
  rw [hpart, Finset.sum_union hdisj]

/-- Monotonicity of `goldfeldSum` in its upper cutoff $v$. -/
theorem goldfeldSum_mono_right (x u : ℝ) {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) :
    goldfeldSum x u v₁ ≤ goldfeldSum x u v₂ := by
  rw [goldfeldSum_def, goldfeldSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hv))
    fun _ _ _ ↦ by positivity

/-- Exact shifted-prime divisor-sum identity
$L(x; 1, x) = \sum_{p \le \lfloor x \rfloor_+} \log(p - 1)$ for all $x \in \mathbb{R}$. -/
theorem goldfeldSum_one_self (x : ℝ) :
    goldfeldSum x 1 x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log ((p - 1 : ℕ) : ℝ) := by
  rw [goldfeldSum_def, Nat.floor_one]
  have hterm : ∀ m ∈ Finset.Ioc 1 ⌊x⌋₊,
      Λ m * (Nat.primeCountingMod x m 1 : ℝ) =
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, if m ∣ p - 1 then Λ m else 0 := by
    intro m _
    have hcard : (Nat.primeCountingMod x m 1 : ℝ) = ∑ _p ∈ Nat.primesCongrOne m x, (1 : ℝ) := by
      rw [Nat.primeCountingMod_one_right]; simp
    rw [hcard, Nat.primesCongrOne_def, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hiff : p ≡ 1 [MOD m] ↔ m ∣ p - 1 := by
      simpa [Nat.isPrimeCongrOne_iff, hpr] using
        (@Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one m p)
    simp only [hiff]; split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases Nat.mem_primesLE.mp hp with ⟨hpx, hpr⟩
  have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hpr.one_lt
  rw [← Finset.sum_filter]
  have hsub : (Finset.Ioc 1 ⌊x⌋₊).filter (· ∣ p - 1) ⊆ (p - 1).divisors := fun m hm ↦
    Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hm).2, hp1_ne⟩
  have hextra : ∀ m ∈ (p - 1).divisors,
      m ∉ (Finset.Ioc 1 ⌊x⌋₊).filter (· ∣ p - 1) → Λ m = 0 := by
    intro m hm hnot
    have hdvd : m ∣ p - 1 := Nat.dvd_of_mem_divisors hm
    have hm_pos : 1 ≤ m := Nat.pos_of_mem_divisors hm
    have hm_le : m ≤ ⌊x⌋₊ := (Nat.le_of_dvd (Nat.pos_of_ne_zero hp1_ne) hdvd).trans
      ((Nat.sub_le p 1).trans hpx)
    have hm1 : m = 1 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hm_le⟩, hdvd⟩)
    subst hm1; exact ArithmeticFunction.vonMangoldt_apply_one
  rw [Finset.sum_subset hsub hextra]; exact ArithmeticFunction.vonMangoldt_sum

/-- Concrete benchmark evaluation $L(5; 1, 5) = 3 \log 2$. -/
theorem goldfeldSum_five_one_five : goldfeldSum 5 1 5 = 3 * Real.log 2 := by
  rw [goldfeldSum_one_self]
  have hfl : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
  have hpr : Nat.primesLE 5 = {2, 3, 5} := by decide
  rw [hfl, hpr]
  simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5} : Finset ℕ)), Finset.sum_singleton]
  norm_num; rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring

/-! ### Asymptotic evaluation of $L(x; 1, x)$ -/

private lemma primeCounting_floor_le_eight_mul_div_log {x : ℝ} (hx : 2 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 8 * (x / Real.log x) := by
  rcases le_or_gt 4 x with hx4 | hx4
  · exact (Nat.primeCounting_floor_le_mul_div_log hx4).trans_eq (by ring)
  · have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog_le2 : Real.log x ≤ 2 := by
      calc Real.log x ≤ Real.log 4 := Real.log_le_log (by linarith) hx4.le
        _ = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
        _ ≤ 2 := by linarith [Real.log_two_le_one]
    have hx_div : 1 ≤ x / Real.log x := (one_le_div hlog_pos).mpr (hlog_le2.trans hx)
    have hfl : ⌊x⌋₊ ≤ 3 := by
      have hlt : ⌊x⌋₊ < 4 := (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast hx4)
      omega
    have hcard : Nat.primeCounting ⌊x⌋₊ ≤ 2 := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      refine (Finset.card_le_card (t := Nat.primesLE 3) fun p hp ↦ ?_).trans (by decide)
      exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hfl, (Nat.mem_primesLE.mp hp).2⟩
    have hcard_r : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2 := by exact_mod_cast hcard
    linarith

/-- Uniform error bound for $L(x; 1, x)$: there exists $C > 0$ such that
$|L(x; 1, x) - x| \le C x / \log x$ for all $x \ge 2$. -/
theorem exists_abs_goldfeldSum_one_self_sub_le :
    ∃ C > (0 : ℝ), ∀ {x : ℝ}, 2 ≤ x → |goldfeldSum x 1 x - x| ≤ C * (x / Real.log x) := by
  obtain ⟨C₁, hC₁, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le 1
  refine ⟨C₁ + 8, by positivity, fun {x} hx ↦ ?_⟩
  have htheta_sum : Chebyshev.theta x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Nat.primesLE_eq_filter_Icc_zero]
  have hdiff_eq : Chebyshev.theta x - goldfeldSum x 1 x =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log (p : ℝ) - Real.log ((p - 1 : ℕ) : ℝ)) := by
    rw [htheta_sum, goldfeldSum_one_self, ← Finset.sum_sub_distrib]
  have hdiff_nn : 0 ≤ Chebyshev.theta x - goldfeldSum x 1 x := by
    rw [hdiff_eq]; refine Finset.sum_nonneg fun p hp ↦ sub_nonneg.mpr ?_
    have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
    exact Real.log_le_log (by exact_mod_cast Nat.sub_pos_of_lt hpr.one_lt)
      (by exact_mod_cast Nat.sub_le p 1)
  have hdiff_le : Chebyshev.theta x - goldfeldSum x 1 x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    rw [hdiff_eq, ← Nat.primesLE_card_eq_primeCounting]
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun p hp ↦ ?_).trans (by simp)
    have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hp1_ge1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
      have := hpr.two_le; exact_mod_cast (by omega : 1 ≤ p - 1)
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by linarith
    have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
    calc Real.log (p : ℝ) - Real.log ((p - 1 : ℕ) : ℝ)
        = Real.log ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := (Real.log_div hp_pos.ne' hp1_pos.ne').symm
      _ ≤ (p : ℝ) / ((p - 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (_root_.div_pos hp_pos hp1_pos)
      _ = 1 / ((p - 1 : ℕ) : ℝ) := by rw [div_sub_one hp1_pos.ne', hp1_cast]; ring
      _ ≤ 1 := div_le_one_of_le₀ hp1_ge1 hp1_pos.le
  have habs_gs_theta : |goldfeldSum x 1 x - Chebyshev.theta x| ≤ 8 * (x / Real.log x) := by
    rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    exact hdiff_le.trans (primeCounting_floor_le_eight_mul_div_log hx)
  have habs_theta : |Chebyshev.theta x - x| ≤ C₁ * (x / Real.log x) := by
    simpa only [pow_one, mul_div_assoc] using htheta x hx
  have hid : goldfeldSum x 1 x - x =
      (goldfeldSum x 1 x - Chebyshev.theta x) + (Chebyshev.theta x - x) := by ring
  linarith [hid ▸ abs_add_le (goldfeldSum x 1 x - Chebyshev.theta x) (Chebyshev.theta x - x)]

/-- Asymptotic Big-$O$ relation $L(x; 1, x) - x = O(x / \log x)$ as $x \to \infty$. -/
theorem isBigO_goldfeldSum_one_self_sub :
    (fun x : ℝ ↦ goldfeldSum x 1 x - x) =O[Filter.atTop] (fun x : ℝ ↦ x / Real.log x) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_goldfeldSum_one_self_sub_le
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hlog_pos.le)]
  exact hbd hx

/-! ### Asymptotic evaluation of $L(x; 1, x^{1/2})$ and uniform upper bound for $L(x; x^c, x)$ -/

private lemma log_le_two_mul_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy), Real.log_sqrt hy.le]

private lemma exists_sum_rpow_neg_three_halves_le :
    ∃ C > (0 : ℝ), ∀ s : Finset ℕ, (∑ n ∈ s, (n : ℝ) ^ (-(3 / 2 : ℝ))) ≤ C := by
  refine ⟨(∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) + 1, ?_, fun s ↦ ?_⟩
  · have hnn : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
      tsum_nonneg fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
    linarith
  · have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    linarith [hs.sum_le_tsum s fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _]

private lemma sqrt_div_sq_eq_rpow_neg_three_halves {p : ℕ} (hp : 0 < p) :
    Real.sqrt (p : ℝ) / (p : ℝ) ^ 2 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_sub hp_pos]; congr 1; norm_num

private lemma sum_Ioc_one_inv_pow_le_two_div_sq {p : ℕ} (hp : 2 ≤ p) (M : ℕ) :
    (∑ k ∈ Finset.Ioc 1 M, (1 / (p : ℝ) ^ k)) ≤ 2 / (p : ℝ) ^ 2 := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hsub : ∀ k ∈ Finset.Ioc 1 M,
      1 / (p : ℝ) ^ k ≤ (1 / (p : ℝ) ^ 2) * (2⁻¹ : ℝ) ^ (k - 2) := fun k hk ↦ by
    have hk2 : 2 ≤ k := (Finset.mem_Ioc.mp hk).1
    have hsplit : k = 2 + (k - 2) := by omega
    rw [hsplit, pow_add, ← one_div_mul_one_div, Nat.add_sub_cancel_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ two_pos hp_r) (k - 2)
  have hinj : (Finset.Ioc 1 M).image (· - 2) ⊆ Finset.range M := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    have := (Finset.mem_Ioc.mp hk).1; have := (Finset.mem_Ioc.mp hk).2
    exact Finset.mem_range.mpr (by omega)
  have hgeom : (∑ j ∈ Finset.range M, (2⁻¹ : ℝ) ^ j) ≤ 2 := by
    rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
    linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ M by positivity]
  calc (∑ k ∈ Finset.Ioc 1 M, (1 / (p : ℝ) ^ k))
      ≤ (1 / (p : ℝ) ^ 2) * ∑ k ∈ Finset.Ioc 1 M, (2⁻¹ : ℝ) ^ (k - 2) :=
        (Finset.sum_le_sum hsub).trans_eq (Finset.mul_sum _ _ _).symm
    _ = (1 / (p : ℝ) ^ 2) * ∑ j ∈ (Finset.Ioc 1 M).image (· - 2), (2⁻¹ : ℝ) ^ j := by
        congr 1; refine (Finset.sum_image fun k₁ hk₁ k₂ hk₂ heq ↦ ?_).symm
        have := (Finset.mem_Ioc.mp hk₁).1; have := (Finset.mem_Ioc.mp hk₂).1; omega
    _ ≤ (1 / (p : ℝ) ^ 2) * ∑ j ∈ Finset.range M, (2⁻¹ : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hinj fun _ _ _ ↦ by positivity) (by positivity)
    _ ≤ 2 / (p : ℝ) ^ 2 := (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)

private lemma primeCountingMod_prime_pow_le_of_le_sqrt {x : ℝ} (hx : 16 ≤ x) {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hpk : ((p ^ k : ℕ) : ℝ) ≤ Real.sqrt x) :
    (Nat.primeCountingMod x (p ^ k) 1 : ℝ) ≤ 36 * (x / Real.log x) * (1 / (p : ℝ) ^ k) := by
  have hx_pos : 0 < x := by linarith
  have hsqrt_lt_x : Real.sqrt x < x := by
    have h4 : 4 ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hx_pos.le]; linarith
    nlinarith [Real.mul_self_sqrt hx_pos.le]
  have hpk_ge1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hpk_ge1
  have hdiv_ge : Real.sqrt x ≤ x / ((p ^ k : ℕ) : ℝ) := (le_div_iff₀ hpk_pos).mpr <|
    (mul_le_mul_of_nonneg_left hpk (Real.sqrt_nonneg x)).trans_eq (Real.mul_self_sqrt hx_pos.le)
  have hlog_div : Real.log x / 2 ≤ Real.log (x / ((p ^ k : ℕ) : ℝ)) := by
    rw [← Real.log_sqrt hx_pos.le]; exact Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hdiv_ge
  have htot_ge : ((p ^ k : ℕ) : ℝ) / 2 ≤ ((p ^ k).totient : ℝ) := by
    rw [Nat.totient_prime_pow hp hk]
    have hq2 := hp.two_le
    have hnat : p ^ k ≤ 2 * (p ^ (k - 1) * (p - 1)) := by
      calc p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
        _ ≤ p ^ (k - 1) * (2 * (p - 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (p ^ (k - 1) * (p - 1)) := by ring
    have hcast : ((p ^ k : ℕ) : ℝ) ≤ ((2 * (p ^ (k - 1) * (p - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_ofNat] at hcast; linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  calc (Nat.primeCountingMod x (p ^ k) 1 : ℝ)
      ≤ 9 * (x / (((p ^ k).totient : ℝ) * Real.log (x / ((p ^ k : ℕ) : ℝ)))) :=
        Nat.primeCountingMod_le_nine_mul_div hpk_ge1 1 (hpk.trans_lt hsqrt_lt_x)
    _ ≤ 9 * (x / ((((p ^ k : ℕ) : ℝ) / 2) * (Real.log x / 2))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx_pos.le (by positivity)
          (mul_le_mul htot_ge hlog_div (by positivity) (Nat.cast_nonneg _))) (by norm_num)
    _ = 36 * (x / Real.log x) * (1 / (p : ℝ) ^ k) := by push_cast; ring

private lemma exists_goldfeldSum_one_sqrt_sub_sum_primesLE_le :
    ∃ C > (0 : ℝ), ∀ {x : ℝ}, 16 ≤ x →
      |goldfeldSum x 1 (Real.sqrt x) -
          (∑ p ∈ Nat.primesLE ⌊Real.sqrt x⌋₊,
            Real.log (p : ℝ) * (Nat.primeCountingMod x p 1 : ℝ))| ≤
        C * (x / Real.log x) := by
  obtain ⟨C_pp, hC_pp, hsum_pp⟩ := exists_sum_rpow_neg_three_halves_le
  refine ⟨144 * C_pp, by positivity, fun {x} hx ↦ ?_⟩
  let N : ℕ := ⌊Real.sqrt x⌋₊
  let f : ℕ → ℝ := fun m ↦ Λ m * (Nat.primeCountingMod x m 1 : ℝ)
  have hf_zero : ∀ m : ℕ, ¬ IsPrimePow m → f m = 0 := fun m hm ↦ by
    simp [f, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hm]
  have h4_sq : (4 : ℝ) ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hN_ge4 : 4 ≤ N := Nat.le_floor h4_sq
  have hIoc_eq : ∑ m ∈ Finset.Ioc 1 N, f m = ∑ m ∈ Finset.Icc 1 N, f m := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ N)]; simp [f]
  have hdecomp : goldfeldSum x 1 (Real.sqrt x) =
      (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) * (Nat.primeCountingMod x p 1 : ℝ)) +
        ∑ p ∈ Nat.primesLE N, ∑ k ∈ Finset.Ioc 1 (p.log N),
          Real.log (p : ℝ) * (Nat.primeCountingMod x (p ^ k) 1 : ℝ) := by
    rw [goldfeldSum_def, Nat.floor_one]; change (∑ m ∈ Finset.Ioc 1 N, f m) = _
    rw [hIoc_eq, Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log hf_zero N, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
    have hlog_pos : 1 ≤ p.log N := Nat.log_pos hpr.one_lt (Nat.le_of_mem_primesLE hp)
    have hcongr : (∑ k ∈ Finset.Icc 1 (p.log N), f (p ^ k)) = ∑ k ∈ Finset.Icc 1 (p.log N),
        Real.log (p : ℝ) * (Nat.primeCountingMod x (p ^ k) 1 : ℝ) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        simp only [f, ArithmeticFunction.vonMangoldt_apply_pow hk0,
          ArithmeticFunction.vonMangoldt_apply_prime hpr]
    rw [hcongr, ← Finset.add_sum_Ioc_eq_sum_Icc hlog_pos, pow_one]
  have hdiff : goldfeldSum x 1 (Real.sqrt x) -
      (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) * (Nat.primeCountingMod x p 1 : ℝ)) =
      ∑ p ∈ Nat.primesLE N, ∑ k ∈ Finset.Ioc 1 (p.log N),
        Real.log (p : ℝ) * (Nat.primeCountingMod x (p ^ k) 1 : ℝ) := by linarith [hdecomp]
  rw [hdiff, abs_of_nonneg (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _))]
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hp_bound : ∀ p ∈ Nat.primesLE N,
      (∑ k ∈ Finset.Ioc 1 (p.log N), Real.log (p : ℝ) * (Nat.primeCountingMod x (p ^ k) 1 : ℝ)) ≤
      144 * (x / Real.log x) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := fun p hp ↦ by
    have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hstep : (∑ k ∈ Finset.Ioc 1 (p.log N),
        Real.log (p : ℝ) * (Nat.primeCountingMod x (p ^ k) 1 : ℝ)) ≤
        36 * (x / Real.log x) * Real.log (p : ℝ) *
          ∑ k ∈ Finset.Ioc 1 (p.log N), (1 / (p : ℝ) ^ k) :=
      (Finset.sum_le_sum fun k hk ↦ by
        rcases Finset.mem_Ioc.mp hk with ⟨hk1, hk_hi⟩
        exact mul_le_mul_of_nonneg_left (primeCountingMod_prime_pow_le_of_le_sqrt hx hpr (by omega)
          ((Nat.cast_le.mpr (Nat.pow_le_of_le_log (by omega) hk_hi)).trans
            (Nat.floor_le (Real.sqrt_nonneg x)))) (Real.log_natCast_nonneg p)).trans_eq
        (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    exact hstep.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (log_le_two_mul_sqrt hp_pos) (by positivity))
      (sum_Ioc_one_inv_pow_le_two_div_sq hpr.two_le (p.log N))
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq
      (by rw [← sqrt_div_sq_eq_rpow_neg_three_halves hpr.pos]; ring))
  exact ((Finset.sum_le_sum hp_bound).trans_eq (Finset.mul_sum _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left (hsum_pp _) (by positivity)).trans_eq (by ring))

private lemma primesLE_split_sum {P Q : ℝ} (hP0 : 0 ≤ P) (hPQ : P ≤ Q) (g : ℕ → ℝ) :
    (∑ p ∈ Nat.primesLE ⌊Q⌋₊, g p) = (∑ p ∈ Nat.primesLE ⌊P⌋₊, g p) +
        ∑ p ∈ (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ P < (p : ℝ)), g p := by
  have hnot : (Nat.primesLE ⌊Q⌋₊).filter (fun p : ℕ ↦ ¬ (P < (p : ℝ))) = Nat.primesLE ⌊P⌋₊ := by
    ext p; simp only [Finset.mem_filter, Nat.mem_primesLE, not_lt]
    refine ⟨fun ⟨⟨_, hpr⟩, hle⟩ ↦ ⟨Nat.le_floor hle, hpr⟩, fun ⟨hpP, hpr⟩ ↦ ?_⟩
    have hp_le : (p : ℝ) ≤ P := (Nat.cast_le.mpr hpP).trans (Nat.floor_le hP0)
    exact ⟨⟨Nat.le_floor (hp_le.trans hPQ), hpr⟩, hp_le⟩
  rw [← hnot, add_comm, Finset.sum_filter_add_sum_filter_not]

private lemma sum_primesLE_short_and_collar_le {x B : ℝ} (hx : 16 ≤ x)
    (hll : 1 < Real.log (Real.log x)) (hP₁_ge2 : 2 ≤ (Real.log x) ^ B)
    (hP_ord : (Real.log x) ^ B ≤ Real.sqrt x / (Real.log x) ^ B) :
    |(∑ p ∈ Nat.primesLE ⌊(Real.log x) ^ B⌋₊,
          Real.log (p : ℝ) * (Nat.primeCountingMod x p 1 : ℝ)) +
        (∑ p ∈ (Nat.primesLE ⌊Real.sqrt x⌋₊).filter
            (fun p : ℕ ↦ Real.sqrt x / (Real.log x) ^ B < (p : ℝ)),
          Real.log (p : ℝ) * (Nat.primeCountingMod x p 1 : ℝ))| ≤
      36 * (2 * B + 21) * (x * Real.log (Real.log x) / Real.log x) := by
  set P₁ : ℝ := (Real.log x) ^ B
  set P₂ : ℝ := Real.sqrt x / P₁
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hP₁_pos : 0 < P₁ := by linarith
  have hP₂_ge2 : 2 ≤ P₂ := hP₁_ge2.trans hP_ord
  have hP₂_sqrt : P₂ ≤ Real.sqrt x := _root_.div_le_self (Real.sqrt_nonneg x) (by linarith)
  have hbt : ∀ p ∈ Nat.primesLE ⌊Real.sqrt x⌋₊,
      Real.log (p : ℝ) * (Nat.primeCountingMod x p 1 : ℝ) ≤
        36 * (x / Real.log x) * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp ↦ by
    have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hp_sq : ((p ^ 1 : ℕ) : ℝ) ≤ Real.sqrt x := by
      rw [pow_one]
      exact (Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).1).trans (Nat.floor_le (Real.sqrt_nonneg x))
    have h1 := primeCountingMod_prime_pow_le_of_le_sqrt hx hpr le_rfl hp_sq
    rw [pow_one] at h1
    exact (mul_le_mul_of_nonneg_left h1 (Real.log_natCast_nonneg p)).trans_eq (by ring)
  have hlog_P₁ : Real.log P₁ = B * Real.log (Real.log x) := Real.log_rpow hlog_pos B
  have hlog_sq : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx_pos.le
  have hlog_P₂ : Real.log P₂ = Real.log x / 2 - B * Real.log (Real.log x) := by
    rw [Real.log_div (Real.sqrt_pos.mpr hx_pos).ne' hP₁_pos.ne', hlog_sq, hlog_P₁]
  have hshort : (∑ p ∈ Nat.primesLE ⌊P₁⌋₊,
      Real.log (p : ℝ) * (Nat.primeCountingMod x p 1 : ℝ)) ≤
      36 * (B + 7) * (x * Real.log (Real.log x) / Real.log x) := by
    have hm1 := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hP₁_ge2)).2
    rw [hlog_P₁] at hm1
    have hm1' : (∑ p ∈ Nat.primesLE ⌊P₁⌋₊, Real.log (p : ℝ) / (p : ℝ)) ≤
        (B + 7) * Real.log (Real.log x) := by nlinarith
    have hsub : Nat.primesLE ⌊P₁⌋₊ ⊆ Nat.primesLE ⌊Real.sqrt x⌋₊ := fun p hp ↦
      Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans
        (Nat.floor_mono (hP_ord.trans hP₂_sqrt)), (Nat.mem_primesLE.mp hp).2⟩
    exact ((Finset.sum_le_sum fun p hp ↦ hbt p (hsub hp)).trans_eq
      (Finset.mul_sum _ _ _).symm).trans
        ((mul_le_mul_of_nonneg_left hm1' (by positivity)).trans_eq (by ring))
  have hcol : (∑ p ∈ (Nat.primesLE ⌊Real.sqrt x⌋₊).filter (fun p : ℕ ↦ P₂ < (p : ℝ)),
      Real.log (p : ℝ) * (Nat.primeCountingMod x p 1 : ℝ)) ≤
      36 * (B + 14) * (x * Real.log (Real.log x) / Real.log x) := by
    have hm_sq := (abs_le.mp
      (EulerProduct.abs_sum_primesLE_log_div_sub_log_le (hP₂_ge2.trans hP₂_sqrt))).2
    have hm_P₂ := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hP₂_ge2)).1
    have hsp := primesLE_split_sum (by linarith) hP₂_sqrt
      (fun p : ℕ ↦ Real.log (p : ℝ) / (p : ℝ))
    rw [hlog_sq] at hm_sq; rw [hlog_P₂] at hm_P₂
    have hm_col : (∑ p ∈ (Nat.primesLE ⌊Real.sqrt x⌋₊).filter (fun p : ℕ ↦ P₂ < (p : ℝ)),
        Real.log (p : ℝ) / (p : ℝ)) ≤ (B + 14) * Real.log (Real.log x) := by nlinarith
    exact ((Finset.sum_le_sum fun p hp ↦ hbt p (Finset.mem_filter.mp hp).1).trans_eq
      (Finset.mul_sum _ _ _).symm).trans
        ((mul_le_mul_of_nonneg_left hm_col (by positivity)).trans_eq (by ring))
  rw [abs_of_nonneg (add_nonneg
    (Finset.sum_nonneg fun p _ ↦ mul_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun p _ ↦ mul_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)))]
  linarith

private lemma abs_sum_primesLE_mid_sub_le {x B₀ B C₁ C_pi C_pp : ℝ}
    (hx : 16 ≤ x) (hlog_ge2 : 2 ≤ Real.log x) (hB₀ : 0 < B₀) (hB₀_le : B₀ ≤ B)
    (hC₁ : 0 < C₁) (hC_pi : 0 < C_pi) (hC_pp : 0 < C_pp) (hll : 1 < Real.log (Real.log x))
    (hP₁_ge2 : 2 ≤ (Real.log x) ^ B)
    (hP_ord : (Real.log x) ^ B ≤ Real.sqrt x / (Real.log x) ^ B)
    (hbv : (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦
        p.Prime ∧ (Real.log x) ^ B₀ < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B₀),
      Nat.maxPrimeCountingModError x p) ≤ C₁ * x / (Real.log x) ^ (2 : ℝ))
    (hpi_err : |(Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x| ≤ C_pi * x / (Real.log x) ^ 2)
    (hsum_pp : ∀ s : Finset ℕ, (∑ n ∈ s, (n : ℝ) ^ (-(3 / 2 : ℝ))) ≤ C_pp) :
    |(∑ p ∈ (Nat.primesLE ⌊Real.sqrt x / (Real.log x) ^ B⌋₊).filter
          (fun p : ℕ ↦ (Real.log x) ^ B < (p : ℝ)),
        Real.log (p : ℝ) * (Nat.primeCountingMod x p 1 : ℝ)) - x / 2| ≤
      (C₁ + 32 * C_pp + 8 * (2 * B + 14) + C_pi / 2) *
        (x * Real.log (Real.log x) / Real.log x) := by
  set P₁ : ℝ := (Real.log x) ^ B
  set P₂ : ℝ := Real.sqrt x / P₁
  set W : Finset ℕ := (Nat.primesLE ⌊P₂⌋₊).filter (fun p : ℕ ↦ P₁ < (p : ℝ))
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := by linarith
  have hP₁_pos : 0 < P₁ := by linarith
  have hP₂_ge2 : 2 ≤ P₂ := hP₁_ge2.trans hP_ord
  have hP₂_sqrt : P₂ ≤ Real.sqrt x := _root_.div_le_self (Real.sqrt_nonneg x) (by linarith)
  have hx_div_le : x / Real.log x ≤ x * Real.log (Real.log x) / Real.log x := by
    rw [div_le_div_iff_of_pos_right hlog_pos]; exact le_mul_of_one_le_right hx_pos.le hll.le
  have hE_bv : |(∑ p ∈ W, Real.log (p : ℝ) * (Nat.primeCountingMod x p 1 : ℝ)) -
      (Nat.primeCounting ⌊x⌋₊ : ℝ) * (∑ p ∈ W, Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ))| ≤
      C₁ * (x / Real.log x) := by
    have hB0_P₁ : (Real.log x) ^ B₀ ≤ P₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) hB₀_le
    have hsub_win := Nat.primesLE_filter_subset_Ioc_filter_rpow_window (by linarith : 3 ≤ x) hB₀
      hB0_P₁ (div_le_div_of_nonneg_left (Real.sqrt_nonneg x)
        (Real.rpow_pos_of_pos hlog_pos B₀) hB0_P₁)
    have hrew : (∑ p ∈ W, Real.log (p : ℝ) * (Nat.primeCountingMod x p 1 : ℝ)) -
        (Nat.primeCounting ⌊x⌋₊ : ℝ) * (∑ p ∈ W, Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ)) =
        ∑ p ∈ W, Real.log (p : ℝ) *
          ((Nat.primeCountingMod x p 1 : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) / (p.totient : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Nat.totient_prime (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2]; ring
    have hbv' : (∑ p ∈ W, Nat.maxPrimeCountingModError x p) ≤ C₁ * x / (Real.log x) ^ 2 :=
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub_win fun p _ _ ↦
        Nat.maxPrimeCountingModError_nonneg x p).trans hbv).trans_eq
        (by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
    rw [hrew]
    exact (((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ by
      have hpr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
      have hp_le_x : (p : ℝ) ≤ x :=
        (((Nat.cast_le.mpr (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1).trans
          (Nat.floor_le (by linarith))).trans hP₂_sqrt).trans
          (by rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩)
      rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg p)]
      exact mul_le_mul (Real.log_le_log (by exact_mod_cast hpr.pos) hp_le_x)
        (Nat.abs_primeCountingMod_sub_le_maxPrimeCountingModError x hpr.one_lt.le
          isCoprime_one_left) (abs_nonneg _) hlog_pos.le)).trans_eq
      (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left hbv' hlog_pos.le).trans_eq (by field_simp [hlog_pos.ne']))
  have hpi_le : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 8 * (x / Real.log x) :=
    primeCounting_floor_le_eight_mul_div_log (by linarith)
  have hE_shift : |(Nat.primeCounting ⌊x⌋₊ : ℝ) *
      ((∑ p ∈ W, Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ)) -
        (∑ p ∈ W, Real.log (p : ℝ) / (p : ℝ)))| ≤ (32 * C_pp) * (x / Real.log x) := by
    have hsh_nn : 0 ≤ (∑ p ∈ W, Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ)) -
        (∑ p ∈ W, Real.log (p : ℝ) / (p : ℝ)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_nonneg fun p hp ↦ sub_nonneg.mpr ?_
      have hpr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
      exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p)
        (by exact_mod_cast Nat.sub_pos_of_lt hpr.one_lt) (by exact_mod_cast Nat.sub_le p 1)
    have hsh_le : (∑ p ∈ W, Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ)) -
        (∑ p ∈ W, Real.log (p : ℝ) / (p : ℝ)) ≤ 4 * C_pp := by
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ p ∈ W, Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ) - Real.log (p : ℝ) / (p : ℝ) ≤
          4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := fun p hp ↦ by
        have hpr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
        calc Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ) - Real.log (p : ℝ) / (p : ℝ)
            = Real.log (p : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
              rw [hp1_cast]; field_simp [hp_pos.ne', (by linarith : (p : ℝ) - 1 ≠ 0)]; ring
          _ ≤ (2 * Real.sqrt (p : ℝ)) / ((p : ℝ) * ((p : ℝ) / 2)) :=
              div_le_div₀ (by positivity) (log_le_two_mul_sqrt hp_pos) (by positivity)
                (mul_le_mul_of_nonneg_left (by linarith) hp_pos.le)
          _ = 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [← sqrt_div_sq_eq_rpow_neg_three_halves hpr.pos]; ring
      exact ((Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm).trans
        (mul_le_mul_of_nonneg_left (hsum_pp W) (by norm_num))
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hsh_nn)]
    exact (mul_le_mul hpi_le hsh_le hsh_nn (by positivity)).trans_eq (by ring)
  have hlog_P₁ : Real.log P₁ = B * Real.log (Real.log x) := Real.log_rpow hlog_pos B
  have hlog_P₂ : Real.log P₂ = Real.log x / 2 - B * Real.log (Real.log x) := by
    rw [Real.log_div (Real.sqrt_pos.mpr hx_pos).ne' hP₁_pos.ne', Real.log_sqrt hx_pos.le, hlog_P₁]
  have hE_mert : |(Nat.primeCounting ⌊x⌋₊ : ℝ) *
      ((∑ p ∈ W, Real.log (p : ℝ) / (p : ℝ)) - Real.log x / 2)| ≤
      8 * (2 * B + 14) * (x * Real.log (Real.log x) / Real.log x) := by
    have hm1 := EulerProduct.abs_sum_primesLE_log_div_sub_log_le hP₁_ge2
    have hm2 := EulerProduct.abs_sum_primesLE_log_div_sub_log_le hP₂_ge2
    have hsp := primesLE_split_sum (by linarith) hP_ord (fun p : ℕ ↦ Real.log (p : ℝ) / (p : ℝ))
    rw [hlog_P₁, abs_le] at hm1; rw [hlog_P₂, abs_le] at hm2
    have hmid_mert : |(∑ p ∈ W, Real.log (p : ℝ) / (p : ℝ)) - Real.log x / 2| ≤
        (2 * B + 14) * Real.log (Real.log x) := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul hpi_le hmid_mert (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hE_pnt : |(Nat.primeCounting ⌊x⌋₊ : ℝ) * (Real.log x / 2) - x / 2| ≤
      (C_pi / 2) * (x / Real.log x) := by
    have hrew : (Nat.primeCounting ⌊x⌋₊ : ℝ) * (Real.log x / 2) - x / 2 =
        ((Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x) * (Real.log x / 2) := by
      field_simp [hlog_pos.ne']
    rw [hrew, abs_mul, abs_of_pos (half_pos hlog_pos)]
    exact (mul_le_mul_of_nonneg_right hpi_err (by positivity)).trans_eq
      (by field_simp [hlog_pos.ne'])
  set A₁ : ℝ := (∑ p ∈ W, Real.log (p : ℝ) * (Nat.primeCountingMod x p 1 : ℝ)) -
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * (∑ p ∈ W, Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ))
  set A₂ : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ) *
    ((∑ p ∈ W, Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ)) - (∑ p ∈ W, Real.log (p : ℝ) / (p : ℝ)))
  set A₃ : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ) *
    ((∑ p ∈ W, Real.log (p : ℝ) / (p : ℝ)) - Real.log x / 2)
  set A₄ : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ) * (Real.log x / 2) - x / 2
  have hid : (∑ p ∈ W, Real.log (p : ℝ) * (Nat.primeCountingMod x p 1 : ℝ)) - x / 2 =
      A₁ + A₂ + A₃ + A₄ := by dsimp [A₁, A₂, A₃, A₄]; ring
  rw [hid]
  have ht1 := abs_add_le (A₁ + A₂ + A₃) A₄; have ht2 := abs_add_le (A₁ + A₂) A₃
  have ht3 := abs_add_le A₁ A₂
  linarith [hE_bv.trans (mul_le_mul_of_nonneg_left hx_div_le hC₁.le),
    hE_shift.trans (mul_le_mul_of_nonneg_left hx_div_le (by positivity)),
    hE_pnt.trans (mul_le_mul_of_nonneg_left hx_div_le (by positivity))]

/-- Asymptotic evaluation of Goldfeld's half-range sum $L(x; 1, x^{1/2})$: there exist $C > 0$
and $X_0 \ge e^e$ such that
$|L(x; 1, x^{1/2}) - x / 2| \le C x \log(\log x) / \log x$ for all $x \ge X_0$. -/
theorem exists_abs_goldfeldSum_one_rpow_half_sub_le :
    ∃ C > (0 : ℝ), ∃ X₀ ≥ Real.exp (Real.exp 1), ∀ {x : ℝ}, X₀ ≤ x →
      |goldfeldSum x 1 (x ^ (1 / 2 : ℝ)) - x / 2| ≤
        C * (x * Real.log (Real.log x) / Real.log x) := by
  obtain ⟨B₀, hB₀, C₁, hC₁, hbv⟩ :=
    Nat.exists_sum_prime_rpow_window_maxPrimeCountingModError_le 2 (by norm_num)
  obtain ⟨C_pi, hC_pi, hpi_err⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  obtain ⟨C_pp, hC_pp, hsum_pp⟩ := exists_sum_rpow_neg_three_halves_le
  obtain ⟨C_pow, hC_pow, hpow_tail⟩ := exists_goldfeldSum_one_sqrt_sub_sum_primesLE_le
  let B : ℝ := max B₀ 1
  have hB_ge1 : 1 ≤ B := le_max_right _ _
  let m : ℕ := ⌈2 * B⌉₊
  let U₀ : ℝ := max 2 ((2 : ℝ) ^ m * ((m + 1).factorial : ℝ))
  let X₀ : ℝ := max (Real.exp (Real.exp 1) + 1) (Real.exp (2 * U₀))
  have hX₀_ge : Real.exp (Real.exp 1) ≤ X₀ :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  let C : ℝ := C_pow + 36 * (2 * B + 21) + C₁ + 32 * C_pp + 8 * (2 * B + 14) + C_pi / 2
  refine ⟨C, by dsimp [C]; positivity, X₀, hX₀_ge, fun {x} hx ↦ ?_⟩
  have hx_gt_ee : Real.exp (Real.exp 1) < x :=
    (lt_add_one (Real.exp (Real.exp 1))).trans_le ((le_max_left _ _).trans hx)
  have hll_gt1 : 1 < Real.log (Real.log x) := Real.one_lt_log_log_of_exp_exp_lt hx_gt_ee
  have hx_exp : Real.exp (2 * U₀) ≤ x := (le_max_right _ _).trans hx
  have hU₀_ge2 : 2 ≤ U₀ := le_max_left _ _
  have hx_ge16 : 16 ≤ x := by
    have h1e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1e 4
    have hex : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    norm_num at hp
    exact (by linarith : (16 : ℝ) ≤ Real.exp 4).trans
      ((Real.exp_le_exp.mpr (by linarith)).trans hx_exp)
  have hx_pos : 0 < x := by linarith
  have hlog_ge : 2 * U₀ ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp
  have hlog_pos : 0 < Real.log x := by linarith
  rw [← Real.sqrt_eq_rpow x]
  have hP₁_ge2 : 2 ≤ (Real.log x) ^ B := by
    calc (2 : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      _ ≤ (Real.log x) ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) hB_ge1
  have hP_ord : (Real.log x) ^ B ≤ Real.sqrt x / (Real.log x) ^ B := by
    rw [le_div_iff₀ (by linarith)]
    let u : ℝ := Real.log x / 2
    have hu_ge : U₀ ≤ u := by dsimp [u]; linarith
    have hu_pos : 0 < u := by linarith
    have hexp_u : Real.exp u = Real.sqrt x := by
      dsimp [u]; rw [← Real.log_sqrt hx_pos.le, Real.exp_log (Real.sqrt_pos.mpr hx_pos)]
    have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))
    have h2m_le : (2 : ℝ) ^ m * ((m + 1).factorial : ℝ) ≤ u := (le_max_right _ _).trans hu_ge
    calc (Real.log x) ^ B * (Real.log x) ^ B
        = (Real.log x) ^ (2 * B) := by rw [← Real.rpow_add hlog_pos]; congr 1; ring
      _ ≤ (Real.log x) ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil (2 * B))
      _ = (2 : ℝ) ^ m * u ^ m := by rw [Real.rpow_natCast, ← mul_pow]; dsimp [u]; ring
      _ ≤ (u / ((m + 1).factorial : ℝ)) * u ^ m :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀ hfac_pos).mpr h2m_le) (by positivity)
      _ = u ^ (m + 1) / ((m + 1).factorial : ℝ) := by rw [pow_succ]; ring
      _ ≤ Real.sqrt x := (Real.pow_div_factorial_le_exp u hu_pos.le (m + 1)).trans_eq hexp_u
  have hP₂_sqrt : Real.sqrt x / (Real.log x) ^ B ≤ Real.sqrt x :=
    _root_.div_le_self (Real.sqrt_nonneg x) (by linarith)
  set g : ℕ → ℝ := fun p ↦ Real.log (p : ℝ) * (Nat.primeCountingMod x p 1 : ℝ)
  have hsplit := primesLE_split_sum (by positivity) hP₂_sqrt g
  have hsplit2 := primesLE_split_sum (by linarith) hP_ord g
  set E_pp : ℝ := goldfeldSum x 1 (Real.sqrt x) - ∑ p ∈ Nat.primesLE ⌊Real.sqrt x⌋₊, g p
  set E_sc : ℝ := (∑ p ∈ Nat.primesLE ⌊(Real.log x) ^ B⌋₊, g p) +
    ∑ p ∈ (Nat.primesLE ⌊Real.sqrt x⌋₊).filter
      (fun p : ℕ ↦ Real.sqrt x / (Real.log x) ^ B < (p : ℝ)), g p
  set E_mid : ℝ := (∑ p ∈ (Nat.primesLE ⌊Real.sqrt x / (Real.log x) ^ B⌋₊).filter
      (fun p : ℕ ↦ (Real.log x) ^ B < (p : ℝ)), g p) - x / 2
  have htot : goldfeldSum x 1 (Real.sqrt x) - x / 2 = E_pp + E_sc + E_mid := by
    dsimp [E_pp, E_sc, E_mid]; linarith [hsplit, hsplit2]
  have hx_div_le : x / Real.log x ≤ x * Real.log (Real.log x) / Real.log x := by
    rw [div_le_div_iff_of_pos_right hlog_pos]; exact le_mul_of_one_le_right hx_pos.le hll_gt1.le
  have hb_pp : |E_pp| ≤ C_pow * (x * Real.log (Real.log x) / Real.log x) :=
    (hpow_tail hx_ge16).trans (mul_le_mul_of_nonneg_left hx_div_le hC_pow.le)
  have hb_sc := sum_primesLE_short_and_collar_le hx_ge16 hll_gt1 hP₁_ge2 hP_ord
  have hb_mid := abs_sum_primesLE_mid_sub_le hx_ge16 (by linarith) hB₀ (le_max_left _ _) hC₁ hC_pi
    hC_pp hll_gt1 hP₁_ge2 hP_ord (hbv x (by linarith)) (hpi_err x (by linarith)) hsum_pp
  rw [htot]
  have ht1 := abs_add_le (E_pp + E_sc) E_mid; have ht2 := abs_add_le E_pp E_sc
  dsimp [C]; linarith

/-- Asymptotic Big-$O$ relation $L(x; 1, x^{1/2}) - x / 2 = O(x \log(\log x) / \log x)$ as
$x \to \infty$. -/
theorem isBigO_goldfeldSum_one_rpow_half_sub :
    (fun x : ℝ ↦ goldfeldSum x 1 (x ^ (1 / 2 : ℝ)) - x / 2) =O[Filter.atTop]
      (fun x : ℝ ↦ x * Real.log (Real.log x) / Real.log x) := by
  obtain ⟨C, _, X₀, hX₀, hbd⟩ := exists_abs_goldfeldSum_one_rpow_half_sub_le
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (X₀ + 1)] with x hx
  have hx_ee : Real.exp (Real.exp 1) < x := by linarith
  have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx_ee
  have hll_pos : 0 < Real.log (Real.log x) :=
    zero_lt_one.trans (Real.one_lt_log_log_of_exp_exp_lt hx_ee)
  have hlog_pos : 0 < Real.log x := lt_trans (Real.exp_pos 1)
    (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx_ee)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (mul_nonneg hx_pos.le hll_pos.le) hlog_pos.le)]
  exact hbd (by linarith)

/-- Uniform interval-decomposition upper bound for $L(x; x^c, x)$: for any fixed $\theta \ge 1 / 2$,
there exist $C > 0$ and $X_0 \ge e^e$ (independent of $c$) such that
$L(x; x^c, x) \le x / 2 - L(x; x^{1/2}, x^\theta) + C x \log(\log x) / \log x$
for all $\theta \le c < 1$ and $x \ge X_0$. -/
theorem exists_goldfeldSum_rpow_self_le {θ : ℝ} (hθ_lo : 1 / 2 ≤ θ) :
    ∃ C > (0 : ℝ), ∃ X₀ ≥ Real.exp (Real.exp 1), ∀ {c x : ℝ},
      θ ≤ c → c < 1 → X₀ ≤ x →
        goldfeldSum x (x ^ c) x ≤ x / 2 - goldfeldSum x (x ^ (1 / 2 : ℝ)) (x ^ θ) +
            C * (x * Real.log (Real.log x) / Real.log x) := by
  obtain ⟨C₁, hC₁, hself⟩ := exists_abs_goldfeldSum_one_self_sub_le
  obtain ⟨C₂, hC₂, X₂, hX₂, hhalf⟩ := exists_abs_goldfeldSum_one_rpow_half_sub_le
  let X₀ : ℝ := max X₂ (Real.exp (Real.exp 1) + 1)
  refine ⟨C₁ + C₂, by positivity, X₀, hX₂.trans (le_max_left _ _), fun {c x} hθc hc1 hx ↦ ?_⟩
  have hx_ee : Real.exp (Real.exp 1) < x :=
    (lt_add_one (Real.exp (Real.exp 1))).trans_le ((le_max_right _ _).trans hx)
  have hll_gt1 : 1 < Real.log (Real.log x) := Real.one_lt_log_log_of_exp_exp_lt hx_ee
  have hx_ge2 : 2 ≤ x := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    linarith [Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp 1] : 1 ≤ Real.exp 1)]
  have hx1 : 1 ≤ x := by linarith
  have h1_θ : 1 ≤ x ^ θ := (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (Real.rpow_le_rpow_of_exponent_le hx1 hθ_lo)
  have hθ_c : x ^ θ ≤ x ^ c := Real.rpow_le_rpow_of_exponent_le hx1 hθc
  have hadd1 := goldfeldSum_add_goldfeldSum x zero_le_one (h1_θ.trans hθ_c)
    ((Real.rpow_le_rpow_of_exponent_le hx1 hc1.le).trans_eq (Real.rpow_one x))
  have hadd2 := goldfeldSum_add_goldfeldSum x zero_le_one (Real.one_le_rpow hx1 (by norm_num))
    ((Real.rpow_le_rpow_of_exponent_le hx1 hθ_lo).trans hθ_c)
  have hmono := goldfeldSum_mono_right x (x ^ (1 / 2 : ℝ)) hθ_c
  have hx_div_le : x / Real.log x ≤ x * Real.log (Real.log x) / Real.log x :=
    (div_le_div_iff_of_pos_right (Real.log_pos (by linarith))).mpr
      (le_mul_of_one_le_right (by linarith) hll_gt1.le)
  linarith [(abs_le.mp (hself hx_ge2)).2, (abs_le.mp (hhalf ((le_max_left _ _).trans hx))).1,
    mul_le_mul_of_nonneg_left hx_div_le hC₁.le]

/-! ### Proper prime-power tail and transition to prime-modulus sums -/

private lemma primeCountingMod_le_two_mul_rpow_quarter {c x : ℝ} {m : ℕ}
    (hc_lo : 3 / 4 ≤ c) (hc_hi : c < 1) (hx : 2 ≤ x) (hm1 : 1 ≤ m) (hmc : x ^ c ≤ (m : ℝ)) :
    (Nat.primeCountingMod x m 1 : ℝ) ≤ 2 * x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hcard : Nat.primeCountingMod x m 1 ≤ ⌊x⌋₊ / m + 1 := by
    rw [Nat.primeCountingMod_def]
    have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (m : ℤ)]) ⊆
        (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ 1 [ZMOD (m : ℤ)]) := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpI, _, hmod⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hp1, hpx⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpx⟩, hmod⟩
    exact (Finset.card_le_card hsub).trans (Nat.card_Ioc_filter_modEq_le hm1 1)
  have hdiv_le : ((⌊x⌋₊ / m : ℕ) : ℝ) ≤ x ^ (1 - c) := by
    calc ((⌊x⌋₊ / m : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / (m : ℝ) := Nat.cast_div_le
      _ ≤ x / (m : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le hx_pos.le) hm_pos.le
      _ ≤ x / x ^ c := div_le_div_of_nonneg_left hx_pos.le (Real.rpow_pos_of_pos hx_pos c) hmc
      _ = x ^ (1 - c) := by rw [Real.rpow_sub hx_pos, Real.rpow_one]
  have hone_le : 1 ≤ x ^ (1 - c) := Real.one_le_rpow hx1 (sub_nonneg.mpr hc_hi.le)
  have hle_qtr : x ^ (1 - c) ≤ x ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hcard_r : (Nat.primeCountingMod x m 1 : ℝ) ≤ ((⌊x⌋₊ / m : ℕ) : ℝ) + 1 := by
    exact_mod_cast hcard
  linarith

/-- Uniform upper bound $O(x^{3/4} (\log x)^2)$ for the proper prime-power contribution to
$L(x; x^c, x)$ across $3 / 4 \le c < 1$ and $x \ge 2$. -/
theorem exists_sum_prime_pow_primeCountingMod_mul_log_le :
    ∃ C > (0 : ℝ), ∀ {c x : ℝ}, 3 / 4 ≤ c → c < 1 → 2 ≤ x →
      (∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ ↦ x ^ c ≤ (m : ℝ) ∧ ¬ m.Prime),
          (ArithmeticFunction.vonMangoldt m : ℝ) * (Nat.primeCountingMod x m 1 : ℝ)) ≤
        C * x ^ (3 / 4 : ℝ) * (Real.log x) ^ 2 := by
  refine ⟨8, by norm_num, fun {c x} hc_lo hc_hi hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  let S := (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ ↦ x ^ c ≤ (m : ℝ) ∧ ¬ m.Prime)
  have hsum_nonprime : (∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ ↦ ¬ m.Prime), Λ m) =
      Chebyshev.psi x - Chebyshev.theta x := by
    have hpsi_eq : Chebyshev.psi x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, Λ m := by rw [Chebyshev.psi]; rfl
    have htheta_eq : Chebyshev.theta x = ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Λ m := by
      rw [Chebyshev.theta_eq_sum_Icc]
      have hdom : (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime = (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨_, hpx⟩, hp⟩ ↦ ⟨⟨hp.one_lt.le, hpx⟩, hp⟩,
          fun ⟨⟨hp1, hpx⟩, hp⟩ ↦ ⟨⟨by omega, hpx⟩, hp⟩⟩
      rw [hdom]; exact Finset.sum_congr rfl fun p hp ↦
        (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
    rw [hpsi_eq, htheta_eq, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) Nat.Prime]
    ring
  have hpsi_theta : Chebyshev.psi x - Chebyshev.theta x ≤ 2 * Real.sqrt x * Real.log x :=
    (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith))
  have hS_sub : S ⊆ (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ ↦ ¬ m.Prime) := fun m hm ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.2⟩
  have hlog_ge : 1 / 2 ≤ Real.log x := Real.half_le_log_two.trans (Real.log_le_log two_pos hx)
  have hlog_sq : Real.log x ≤ 2 * (Real.log x) ^ 2 := by nlinarith
  have hrpow_mul : x ^ (1 / 4 : ℝ) * Real.sqrt x = x ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; congr 1; norm_num
  have hstep1 : (∑ m ∈ S, Λ m * (Nat.primeCountingMod x m 1 : ℝ)) ≤
      (2 * x ^ (1 / 4 : ℝ)) * ∑ m ∈ S, Λ m := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
    rcases Finset.mem_filter.mp hm with ⟨hmI, hmc, _⟩
    rw [mul_comm (2 * x ^ (1 / 4 : ℝ))]
    exact mul_le_mul_of_nonneg_left (primeCountingMod_le_two_mul_rpow_quarter hc_lo hc_hi hx
      (Finset.mem_Icc.mp hmI).1 hmc) ArithmeticFunction.vonMangoldt_nonneg
  calc (∑ m ∈ S, Λ m * (Nat.primeCountingMod x m 1 : ℝ))
      ≤ (2 * x ^ (1 / 4 : ℝ)) * ∑ m ∈ S, Λ m := hstep1
    _ ≤ (2 * x ^ (1 / 4 : ℝ)) * (2 * Real.sqrt x * Real.log x) :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hS_sub
          fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg).trans (hsum_nonprime ▸ hpsi_theta))
          (by positivity)
    _ = 4 * x ^ (3 / 4 : ℝ) * Real.log x := by rw [← hrpow_mul]; ring
    _ ≤ 8 * x ^ (3 / 4 : ℝ) * (Real.log x) ^ 2 :=
        (mul_le_mul_of_nonneg_left hlog_sq (by positivity)).trans_eq (by ring)

/-- Transition bound between $\sum_{x^c \le q \le x} \pi(x; q, 1) \log q$ over primes $q$ and
Goldfeld's sum $L(x; x^c, x)$ across $3 / 4 < c < 1$ and $x \ge 2$. -/
theorem exists_abs_sum_primesLE_primeCountingMod_mul_log_sub_goldfeldSum_le :
    ∃ C > (0 : ℝ), ∀ {c x : ℝ}, 3 / 4 < c → c < 1 → 2 ≤ x →
      |(∑ q ∈ (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ x ^ c ≤ (q : ℝ)),
          (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ)) -
        goldfeldSum x (x ^ c) x| ≤ C * x ^ (3 / 4 : ℝ) * (Real.log x) ^ 2 := by
  obtain ⟨C₁, hC₁, hpp⟩ := exists_sum_prime_pow_primeCountingMod_mul_log_le
  refine ⟨C₁ + 4, by positivity, fun {c x} hc_lo hc_hi hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  let Q_le := (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ x ^ c ≤ (q : ℝ))
  let Q_lt := (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ x ^ c < (q : ℝ))
  let P_gt := ((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ ↦ x ^ c < (m : ℝ))).filter (¬ ·.Prime)
  have hgs_split : goldfeldSum x (x ^ c) x =
      (∑ q ∈ Q_lt, (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ)) +
        ∑ m ∈ P_gt, Λ m * (Nat.primeCountingMod x m 1 : ℝ) := by
    rw [goldfeldSum_eq_sum_filter_Icc (Real.rpow_nonneg hx_pos.le c) hx_pos.le,
      ← Finset.sum_filter_add_sum_filter_not _ Nat.Prime]; congr 1
    have hset : ((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ ↦ x ^ c < (m : ℝ))).filter Nat.Prime =
        Q_lt := by
      ext q; simp only [Q_lt, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
      exact ⟨fun ⟨⟨⟨_, hqx⟩, hgt⟩, hpr⟩ ↦ ⟨⟨hqx, hpr⟩, hgt⟩,
        fun ⟨⟨hqx, hpr⟩, hgt⟩ ↦ ⟨⟨⟨hpr.one_lt.le, hqx⟩, hgt⟩, hpr⟩⟩
    rw [hset]; exact Finset.sum_congr rfl fun q hq ↦ by
      rw [ArithmeticFunction.vonMangoldt_apply_prime
        (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2, mul_comm]
  have hP_gt_nn : 0 ≤ ∑ m ∈ P_gt, Λ m * (Nat.primeCountingMod x m 1 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hP_gt_le : (∑ m ∈ P_gt, Λ m * (Nat.primeCountingMod x m 1 : ℝ)) ≤
      C₁ * x ^ (3 / 4 : ℝ) * (Real.log x) ^ 2 := by
    have hsub : P_gt ⊆ (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ ↦ x ^ c ≤ (m : ℝ) ∧ ¬ m.Prime) :=
      fun m hm ↦ by
        rcases Finset.mem_filter.mp hm with ⟨hm1, hnp⟩
        rcases Finset.mem_filter.mp hm1 with ⟨hmI, hgt⟩
        exact Finset.mem_filter.mpr ⟨hmI, hgt.le, hnp⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (hpp hc_lo.le hc_hi hx)
  let Q_eq := Q_le.filter (fun q : ℕ ↦ ¬ (x ^ c < (q : ℝ)))
  have hQ_split : (∑ q ∈ Q_le, (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ)) =
      (∑ q ∈ Q_lt, (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ)) +
        ∑ q ∈ Q_eq, (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ) := by
    have hlt_eq : Q_le.filter (fun q : ℕ ↦ x ^ c < (q : ℝ)) = Q_lt := by
      ext q; simp only [Q_le, Q_lt, Finset.mem_filter]
      exact ⟨fun ⟨⟨hq, _⟩, hgt⟩ ↦ ⟨hq, hgt⟩, fun ⟨hq, hgt⟩ ↦ ⟨⟨hq, hgt.le⟩, hgt⟩⟩
    rw [← hlt_eq, Finset.sum_filter_add_sum_filter_not]
  have hQ_eq_nn : 0 ≤ ∑ q ∈ Q_eq, (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ) :=
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  have hQ_eq_le : (∑ q ∈ Q_eq, (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ)) ≤
      4 * x ^ (3 / 4 : ℝ) * (Real.log x) ^ 2 := by
    have hsingle : Q_eq ⊆ {⌊x ^ c⌋₊} := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hq_le, hnot_gt⟩
      have heq : x ^ c = (q : ℝ) := le_antisymm (Finset.mem_filter.mp hq_le).2 (not_lt.mp hnot_gt)
      rw [Finset.mem_singleton, heq, Nat.floor_natCast]
    have hlog_ge : 1 / 2 ≤ Real.log x := Real.half_le_log_two.trans (Real.log_le_log two_pos hx)
    have hlog_sq : Real.log x ≤ 2 * (Real.log x) ^ 2 := by nlinarith
    have hrpow_le : x ^ (1 / 4 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hpt : ∀ q ∈ Q_eq, (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ) ≤
        2 * x ^ (1 / 4 : ℝ) * Real.log x := fun q hq ↦ by
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hq).1 with ⟨hqP, hqc⟩
      rcases Nat.mem_primesLE.mp hqP with ⟨hqx, hpr⟩
      exact mul_le_mul
        (primeCountingMod_le_two_mul_rpow_quarter hc_lo.le hc_hi hx hpr.one_lt.le hqc)
        (Real.log_le_log (by exact_mod_cast hpr.pos)
          ((Nat.cast_le.mpr hqx).trans (Nat.floor_le hx_pos.le)))
        (Real.log_natCast_nonneg q) (by positivity)
    calc (∑ q ∈ Q_eq, (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ))
        ≤ ∑ _q ∈ ({⌊x ^ c⌋₊} : Finset ℕ), (2 * x ^ (1 / 4 : ℝ) * Real.log x) :=
          (Finset.sum_le_sum hpt).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsingle fun _ _ _ ↦ by positivity)
      _ = 2 * x ^ (1 / 4 : ℝ) * Real.log x := by simp
      _ ≤ 4 * x ^ (3 / 4 : ℝ) * (Real.log x) ^ 2 := by
          linarith [mul_le_mul hrpow_le hlog_sq (Real.log_nonneg (by linarith)) (by positivity)]
  rw [hQ_split, hgs_split]
  have hid : (∑ q ∈ Q_lt, (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ Q_eq, (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ)) -
      ((∑ q ∈ Q_lt, (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ)) +
        ∑ m ∈ P_gt, Λ m * (Nat.primeCountingMod x m 1 : ℝ)) =
      (∑ q ∈ Q_eq, (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ)) -
        ∑ m ∈ P_gt, Λ m * (Nat.primeCountingMod x m 1 : ℝ) := by ring
  rw [hid, abs_le]; exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2208_11316
