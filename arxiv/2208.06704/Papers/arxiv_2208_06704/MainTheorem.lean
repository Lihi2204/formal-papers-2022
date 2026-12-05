module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "On a conjecture of R. M.
   Murty and V. K. Murty", arXiv:2208.06704 (v1), https://arxiv.org/abs/2208.06704. Original
   paper copyright (c) 2022 Yuchen Ding, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.ShiftedPrimeOmega
public import PaperLib.NumberTheory.Sieve.BombieriVinogradovLi

import Papers.arxiv_2208_06704.UpperBound

/-!
# Ding's Order-of-Magnitude Theorem for the Second Moment of $\omega^*$

Formalizes the Bombieri–Vinogradov dyadic-shell lower bound, Main Theorem 1, and the reciprocal
prime-pair LCM corollary of Yuchen Ding, *On a conjecture of R. M. Murty and V. K. Murty*
(`arXiv:2208.06704v1`), proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_06704.dingDyadicScale`,
  `Papers.arxiv_2208_06704.dingDyadicScale_lt_rpow_one_div_three`,
  `Papers.arxiv_2208_06704.exists_sum_dingDyadicShell_maxPrimeCountingLiModError_le`: dyadic
  scale $Q_j = 2^j x^{1/4}$, its $x^{1/3}$ upper bound, and weak Bombieri–Vinogradov on
  $(Q_j, 2 Q_j]$.
- `Papers.arxiv_2208_06704.abs_primeCountingMod_one_sub_logIntegral_lt`,
  `Papers.arxiv_2208_06704.abs_primeCountingMod_one_sub_logIntegral_lt_of_notMem_filter`,
  `Papers.arxiv_2208_06704.exists_card_dingDyadicShell_li_error_ge_le`: pointwise residue-$1$
  bound and $O(Q_j / (\log x)^2)$ Markov exception count.
- `Papers.arxiv_2208_06704.dingGoodModuli`, `Papers.arxiv_2208_06704.mem_dingGoodModuli_iff`,
  `Papers.arxiv_2208_06704.exists_card_sdiff_dingGoodModuli_le`: good-modulus shell $S_j$ on
  $[x^{3/4}, x]$ and $O(Q_j / \log x)$ complement bound.
- `Papers.arxiv_2208_06704.exists_le_sum_totient_primesCongrOne_sq`: logarithmic lower bound up
  to $x^{1/3}$.
- `Papers.arxiv_2208_06704.exists_omegaStar_sq_sum_bounds`,
  `Papers.arxiv_2208_06704.isTheta_sum_omegaStar_sq`: order-of-magnitude bounds
  ($\sum_{n \le x} \omega^*(n)^2 \asymp x \log x$).
- `Papers.arxiv_2208_06704.exists_sum_primesLE_inv_lcm_sub_one_bounds`,
  `Papers.arxiv_2208_06704.isTheta_sum_primesLE_inv_lcm_sub_one`: reciprocal prime-pair LCM
  bounds ($\sum_{p, q \le x} 1 / \mathrm{lcm}(p - 1, q - 1) \asymp \log x$).

## Source correspondence

`main.tex` (`arXiv:2208.06704v1`):
- Dyadic shells and weak Bombieri–Vinogradov (`main.tex` lines 130–135): `dingDyadicScale`,
  `dingDyadicScale_def`, `dingDyadicScale_zero_right`, `dingDyadicScale_succ_right`,
  `dingDyadicScale_lt_rpow_one_div_three`,
  `exists_sum_dingDyadicShell_maxPrimeCountingLiModError_le`.
- Equation (4) (`\label{eq4}`, `main.tex` lines 136–138):
  `abs_primeCountingMod_one_sub_logIntegral_lt`,
  `abs_primeCountingMod_one_sub_logIntegral_lt_of_notMem_filter`,
  `exists_card_dingDyadicShell_li_error_ge_le`.
- Equation (5) (`\label{eq5}`, `main.tex` lines 139–147): `dingGoodModuli`,
  `dingGoodModuli_def`, `mem_dingGoodModuli_iff`, `dingGoodModuli_subset_Ioc`,
  `exists_card_sdiff_dingGoodModuli_le`.
- Progression-square lower bound (`main.tex` lines 148–151), Theorem 1 (`\label{thm1}`, lines 95,
  112), and Corollary (lines 154–156): `exists_le_sum_totient_primesCongrOne_sq`,
  `exists_omegaStar_sq_sum_bounds`, `isTheta_sum_omegaStar_sq`,
  `exists_sum_primesLE_inv_lcm_sub_one_bounds`, `isTheta_sum_primesLE_inv_lcm_sub_one`.

## Formalization Notes

None.
-/

public section

open scoped Topology
open Nat

namespace Papers.arxiv_2208_06704

/-! ### Dyadic modulus shells $Q_j = 2^j x^{1/4}$ and weak Bombieri–Vinogradov -/

/-- Dyadic modulus scale $Q_j = 2^j x^{1/4}$ for $x \in \mathbb{R}$ and $j \in \mathbb{N}$. -/
noncomputable def dingDyadicScale (x : ℝ) (j : ℕ) : ℝ := (2 : ℝ) ^ j * x ^ (1 / 4 : ℝ)

/-- Definitional equation for `dingDyadicScale`. -/
theorem dingDyadicScale_def (x : ℝ) (j : ℕ) :
    dingDyadicScale x j = (2 : ℝ) ^ j * x ^ (1 / 4 : ℝ) := by rfl

/-- At $j = 0$, `dingDyadicScale x 0` equals $x^{1/4}$. -/
@[simp]
theorem dingDyadicScale_zero_right (x : ℝ) : dingDyadicScale x 0 = x ^ (1 / 4 : ℝ) := by
  simp [dingDyadicScale_def]

/-- Doubling relation $Q_{j+1} = 2 Q_j$ for `dingDyadicScale`. -/
theorem dingDyadicScale_succ_right (x : ℝ) (j : ℕ) :
    dingDyadicScale x (j + 1) = 2 * dingDyadicScale x j := by
  rw [dingDyadicScale_def, dingDyadicScale_def, pow_succ]; ring

private lemma two_pow_le_rpow_of_le_floor_log {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) {m : ℕ}
    (hm : m ≤ ⌊Real.log x / (α * Real.log 2)⌋₊) : (2 : ℝ) ^ m ≤ x ^ (1 / α) := by
  have hx0 : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hm_r : (m : ℝ) * (α * Real.log 2) ≤ Real.log x :=
    (le_div_iff₀ (mul_pos hα hlog2)).mp ((Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity)))
  have hm_log : (m : ℝ) * Real.log 2 ≤ Real.log x * (1 / α) := by
    rw [← div_eq_mul_one_div, le_div_iff₀' hα]; linarith
  rw [show (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) by
    rw [← Real.log_pow, Real.exp_log (by positivity)], Real.rpow_def_of_pos hx0]
  exact Real.exp_le_exp.mpr hm_log

private lemma dingDyadicScale_le_rpow_seventeen_div_fifty_two {x : ℝ} (hx : 1 ≤ x) {j : ℕ}
    (hj : j ≤ ⌊Real.log x / (13 * Real.log 2)⌋₊) : dingDyadicScale x j ≤ x ^ (17 / 52 : ℝ) := by
  have hx0 : 0 < x := by linarith
  exact (mul_le_mul_of_nonneg_right (two_pow_le_rpow_of_le_floor_log hx (by norm_num) hj)
    (Real.rpow_nonneg hx0.le _)).trans_eq (by rw [← Real.rpow_add hx0]; norm_num)

/-- For every real $x > 1$ and $j \le \lfloor \log x / (13 \log 2) \rfloor_+$,
`dingDyadicScale x j` satisfies $2^j x^{1/4} < x^{1/3}$. -/
theorem dingDyadicScale_lt_rpow_one_div_three {x : ℝ} (hx : 1 < x) {j : ℕ}
    (hj : j ≤ ⌊Real.log x / (13 * Real.log 2)⌋₊) : dingDyadicScale x j < x ^ (1 / 3 : ℝ) :=
  (dingDyadicScale_le_rpow_seventeen_div_fifty_two hx.le hj).trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num))

private lemma eight_le_rpow_three_div_four {x : ℝ} (hx : 16 ≤ x) : (8 : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
  have h16 : (8 : ℝ) = (16 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  exact h16.trans_le (Real.rpow_le_rpow (by norm_num) hx (by norm_num))

private lemma le_rpow_three_div_four_of_rpow_le {Y x : ℝ} (hY : 0 ≤ Y)
    (hx : Y ^ (4 / 3 : ℝ) ≤ x) : Y ≤ x ^ (3 / 4 : ℝ) :=
  (by rw [← Real.rpow_mul hY]; norm_num : Y = (Y ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)).trans_le
    (Real.rpow_le_rpow (by positivity) hx (by norm_num))

/-- Composite-modulus Bombieri–Vinogradov bound on the dyadic modulus shells
$(\lfloor Q_j \rfloor_+, \lfloor 2 Q_j \rfloor_+]$ ($Q_j = 2^j x^{1/4}$): there exist $C > 0$ and
$X_0 \ge 16$ such that for all $x \ge X_0$, $j \le \lfloor \log x / (13 \log 2) \rfloor_+$, and
$z \in [x^{3/4}, x]$, $\sum_{d \in (\lfloor Q_j \rfloor_+, \lfloor 2 Q_j \rfloor_+]}
E_{\pi, \mathrm{Li}}^*(z; d) \le C z / (\log z)^5$. -/
theorem exists_sum_dingDyadicShell_maxPrimeCountingLiModError_le :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∀ j : ℕ, j ≤ ⌊Real.log x / (13 * Real.log 2)⌋₊ →
        ∀ z ∈ Set.Icc (x ^ (3 / 4 : ℝ)) x,
          (∑ d ∈ Finset.Ioc ⌊dingDyadicScale x j⌋₊ ⌊2 * dingDyadicScale x j⌋₊,
            Nat.maxPrimeCountingLiModError z d) ≤ C * z / (Real.log z) ^ 5 := by
  obtain ⟨B, hB, C, hC, hBV⟩ := Nat.exists_sum_Ioc_maxPrimeCountingLiModError_le 5 (by norm_num)
  have hlo : (fun x : ℝ ↦ (Real.log x) ^ B) =o[Filter.atTop] (fun x : ℝ ↦ x ^ (5 / 104 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop B (by norm_num)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (hlo.bound (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨C, hC, max 16 X₁, le_max_left _ _, fun x hx j hj z hz ↦ ?_⟩
  have hx16 : 16 ≤ x := (le_max_left 16 X₁).trans hx
  have hx_pos : 0 < x := by linarith
  have hz8 : 8 ≤ z := (eight_le_rpow_three_div_four hx16).trans hz.1
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hbound_x := hX₁ x ((le_max_right 16 X₁).trans hx)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogx_pos.le B),
    Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hbound_x
  have h1 : (⌊2 * dingDyadicScale x j⌋₊ : ℝ) ≤ 2 * x ^ (17 / 52 : ℝ) :=
    (Nat.floor_le (by unfold dingDyadicScale; positivity)).trans (mul_le_mul_of_nonneg_left
      (dingDyadicScale_le_rpow_seventeen_div_fifty_two (by linarith) hj) zero_le_two)
  have h2 : 2 * x ^ (17 / 52 : ℝ) ≤ x ^ (3 / 8 : ℝ) / (Real.log x) ^ B := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos B),
      show x ^ (3 / 8 : ℝ) = x ^ (17 / 52 : ℝ) * x ^ (5 / 104 : ℝ) by
        rw [← Real.rpow_add hx_pos]; norm_num]
    nlinarith [hbound_x, Real.rpow_pos_of_pos hx_pos (17 / 52 : ℝ)]
  have hsqrt_ge : x ^ (3 / 8 : ℝ) ≤ Real.sqrt z := by
    rw [Real.sqrt_eq_rpow, show x ^ (3 / 8 : ℝ) = (x ^ (3 / 4 : ℝ)) ^ (1 / 2 : ℝ) by
      rw [← Real.rpow_mul hx_pos.le]; norm_num]
    exact Real.rpow_le_rpow (by positivity) hz.1 (by norm_num)
  have hQ₂_le : (⌊2 * dingDyadicScale x j⌋₊ : ℝ) ≤ Real.sqrt z / (Real.log z) ^ B :=
    (h1.trans h2).trans (div_le_div₀ (Real.sqrt_nonneg z) hsqrt_ge
      (Real.rpow_pos_of_pos hlogz_pos B)
      (Real.rpow_le_rpow hlogz_pos.le (Real.log_le_log (by linarith) hz.2) hB.le))
  have hres := hBV z (by linarith) ⌊dingDyadicScale x j⌋₊ ⌊2 * dingDyadicScale x j⌋₊ hQ₂_le
  rwa [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hres

/-! ### Markov exception bound and dyadic dichotomy on good modulus shells -/

private lemma exists_logIntegral_sandwich :
    ∃ Y₀ : ℝ, 16 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y →
      (3 / 4 : ℝ) * (y / Real.log y) < TauCeti.Real.logIntegral y ∧
        TauCeti.Real.logIntegral y < (5 / 4 : ℝ) * (y / Real.log y) := by
  have hev := TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop.eventually
    (Ioo_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1) (by norm_num : (1 : ℝ) < 5 / 4))
  obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 16 Y₁, le_max_left _ _, fun y hy ↦ ?_⟩
  have hy16 : 16 ≤ y := (le_max_left 16 Y₁).trans hy
  have hy_pos : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  rcases hY₁ y ((le_max_right 16 Y₁).trans hy) with ⟨hlo, hhi⟩
  exact ⟨by rw [mul_div_assoc']; exact (div_lt_iff₀ hlogy_pos).mpr ((lt_div_iff₀ hy_pos).mp hlo),
    by rw [mul_div_assoc']; exact (lt_div_iff₀ hlogy_pos).mpr ((div_lt_iff₀ hy_pos).mp hhi)⟩

/-- For $d \ge 1$ satisfying $E_{\pi, \mathrm{Li}}^*(z; d) < \mathrm{Li}(z) / (\varphi(d) \log z)$,
every $y \in [2, z]$ satisfies
$|\pi(y; d, 1) - \mathrm{Li}(y) / \varphi(d)| < \mathrm{Li}(z) / (\varphi(d) \log z)$. -/
theorem abs_primeCountingMod_one_sub_logIntegral_lt {z : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (herr : Nat.maxPrimeCountingLiModError z d <
      TauCeti.Real.logIntegral z / ((d.totient : ℝ) * Real.log z))
    {y : ℝ} (hy : y ∈ Set.Icc 2 z) :
    |(Nat.primeCountingMod y d 1 : ℝ) - TauCeti.Real.logIntegral y / (d.totient : ℝ)| <
      TauCeti.Real.logIntegral z / ((d.totient : ℝ) * Real.log z) :=
  (Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModError hy.1 hy.2 hd
    isCoprime_one_left).trans_lt herr

/-- Every modulus $d \in (\lfloor Q_j \rfloor_+, \lfloor 2 Q_j \rfloor_+]$ outside the exceptional
filter $\{d : \mathrm{Li}(z) / (\varphi(d) \log z) \le E_{\pi, \mathrm{Li}}^*(z; d)\}$ satisfies
$|\pi(y; d, 1) - \mathrm{Li}(y) / \varphi(d)| < \mathrm{Li}(z) / (\varphi(d) \log z)$ for all
$y \in [2, z]$. -/
theorem abs_primeCountingMod_one_sub_logIntegral_lt_of_notMem_filter {x z : ℝ} {j d : ℕ}
    (hd : d ∈ Finset.Ioc ⌊dingDyadicScale x j⌋₊ ⌊2 * dingDyadicScale x j⌋₊)
    (hnot : d ∉ (Finset.Ioc ⌊dingDyadicScale x j⌋₊ ⌊2 * dingDyadicScale x j⌋₊).filter
      (fun d : ℕ ↦ TauCeti.Real.logIntegral z / ((d.totient : ℝ) * Real.log z) ≤
        Nat.maxPrimeCountingLiModError z d))
    {y : ℝ} (hy : y ∈ Set.Icc 2 z) :
    |(Nat.primeCountingMod y d 1 : ℝ) - TauCeti.Real.logIntegral y / (d.totient : ℝ)| <
      TauCeti.Real.logIntegral z / ((d.totient : ℝ) * Real.log z) :=
  abs_primeCountingMod_one_sub_logIntegral_lt (by have := (Finset.mem_Ioc.mp hd).1; omega)
    (lt_of_not_ge fun hge ↦ hnot (Finset.mem_filter.mpr ⟨hd, hge⟩)) hy

/-- Markov exception bound on $(\lfloor Q_j \rfloor_+, \lfloor 2 Q_j \rfloor_+]$: there exist
$C > 0$ and $X_0 \ge 16$ such that for all $x \ge X_0$,
$j \le \lfloor \log x / (13 \log 2) \rfloor_+$, and $z \in [x^{3/4}, x]$, the number of moduli
$d \in (\lfloor Q_j \rfloor_+, \lfloor 2 Q_j \rfloor_+]$ with
$\mathrm{Li}(z) / (\varphi(d) \log z) \le E_{\pi, \mathrm{Li}}^*(z; d)$ is at most
$C Q_j / (\log x)^2$. -/
theorem exists_card_dingDyadicShell_li_error_ge_le :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∀ j : ℕ, j ≤ ⌊Real.log x / (13 * Real.log 2)⌋₊ →
        ∀ z ∈ Set.Icc (x ^ (3 / 4 : ℝ)) x,
          (((Finset.Ioc ⌊dingDyadicScale x j⌋₊ ⌊2 * dingDyadicScale x j⌋₊).filter
            (fun d : ℕ ↦ TauCeti.Real.logIntegral z / ((d.totient : ℝ) * Real.log z) ≤
              Nat.maxPrimeCountingLiModError z d)).card : ℝ) ≤
            C * dingDyadicScale x j / (Real.log x) ^ 2 := by
  obtain ⟨C₁, hC₁, X₁, hX₁, hBV⟩ := exists_sum_dingDyadicShell_maxPrimeCountingLiModError_le
  obtain ⟨Y₀, hY₀, hLi⟩ := exists_logIntegral_sandwich
  let X₀ : ℝ := max X₁ (Y₀ ^ (4 / 3 : ℝ))
  refine ⟨(512 / 81) * C₁, by positivity, X₀, hX₁.trans (le_max_left _ _),
    fun x hx j hj z hz ↦ ?_⟩
  have hx16 : 16 ≤ x := (hX₁.trans (le_max_left _ _)).trans hx
  have hx_pos : 0 < x := by linarith
  have hzY₀ : Y₀ ≤ z :=
    (le_rpow_three_div_four_of_rpow_le (by linarith) ((le_max_right X₁ _).trans hx)).trans hz.1
  have hz_pos : 0 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogx_ge2 : 2 ≤ Real.log x := by
    have hlog16 : (2 : ℝ) ≤ Real.log 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [Real.half_le_log_two]
    exact hlog16.trans (Real.log_le_log (by norm_num) hx16)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogz_ge : (3 / 4 : ℝ) * Real.log x ≤ Real.log z := by
    simpa [Real.log_rpow hx_pos] using Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hz.1
  set Q := dingDyadicScale x j
  have hQ_pos : 0 < Q := by unfold Q dingDyadicScale; positivity
  let I := Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊
  let E := I.filter (fun d : ℕ ↦
    TauCeti.Real.logIntegral z / ((d.totient : ℝ) * Real.log z) ≤
      Nat.maxPrimeCountingLiModError z d)
  have hpt : ∀ d ∈ E, (3 / 8 : ℝ) * z / (Q * (Real.log z) ^ 2) ≤
      Nat.maxPrimeCountingLiModError z d := fun d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hdI, hge⟩
    have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hdI).1; omega
    have htot_pos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd1
    have htot_le : (d.totient : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr ((Nat.totient_le d).trans (Finset.mem_Ioc.mp hdI).2)).trans
        (Nat.floor_le (by positivity))
    have hstep1 := div_le_div₀ (TauCeti.Real.logIntegral_nonneg (by linarith)) (hLi z hzY₀).1.le
      (mul_pos htot_pos hlogz_pos) (mul_le_mul_of_nonneg_right htot_le hlogz_pos.le)
    exact (by field_simp [hQ_pos.ne', hlogz_pos.ne']; ring :
      (3 / 8 : ℝ) * z / (Q * (Real.log z) ^ 2) =
        ((3 / 4 : ℝ) * (z / Real.log z)) / ((2 * Q) * Real.log z)).le.trans (hstep1.trans hge)
  have hmarkov : (E.card : ℝ) * ((3 / 8 : ℝ) * z / (Q * (Real.log z) ^ 2)) ≤
      C₁ * z / (Real.log z) ^ 5 := by
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    exact hsum.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ Nat.maxPrimeCountingLiModError_nonneg _ _).trans
      (hBV x ((le_max_left _ _).trans hx) j hj z hz))
  have hcard_z : (E.card : ℝ) ≤ ((8 / 3 : ℝ) * C₁) * Q / (Real.log z) ^ 3 :=
    ((le_div_iff₀ (by positivity)).mpr hmarkov).trans_eq
      (by field_simp [hQ_pos.ne', hlogz_pos.ne', hz_pos.ne'])
  have hlog3_ge : (27 / 64 : ℝ) * (Real.log x) ^ 2 ≤ (Real.log z) ^ 3 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hlogz_ge 3, hlogx_ge2, sq_nonneg (Real.log x)]
  exact hcard_z.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
    hlog3_ge).trans_eq (by field_simp [hlogx_pos.ne']; ring))

/-- Good-modulus subset of $(\lfloor Q_j \rfloor_+, \lfloor 2 Q_j \rfloor_+]$ ($Q_j = 2^j x^{1/4}$)
consisting of moduli $d$ such that
$y / (3 \varphi(d) \log y) < \mathrm{Li}(y) / (2 \varphi(d)) < \pi(y; d, 1)$ holds simultaneously
for all $y \in [x^{3/4}, x]$. -/
noncomputable def dingGoodModuli (x : ℝ) (j : ℕ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun d : ℕ ↦ ∀ y ∈ Set.Icc (x ^ (3 / 4 : ℝ)) x,
      y / (3 * (d.totient : ℝ) * Real.log y) < TauCeti.Real.logIntegral y / (2 * (d.totient : ℝ)) ∧
        TauCeti.Real.logIntegral y / (2 * (d.totient : ℝ)) < (Nat.primeCountingMod y d 1 : ℝ))
    (Classical.decPred _) (Finset.Ioc ⌊dingDyadicScale x j⌋₊ ⌊2 * dingDyadicScale x j⌋₊)

/-- Definitional equation for `dingGoodModuli`. -/
theorem dingGoodModuli_def (x : ℝ) (j : ℕ) :
    dingGoodModuli x j =
      @Finset.filter ℕ
        (fun d : ℕ ↦ ∀ y ∈ Set.Icc (x ^ (3 / 4 : ℝ)) x,
          y / (3 * (d.totient : ℝ) * Real.log y) < TauCeti.Real.logIntegral y / (2 * d.totient) ∧
          TauCeti.Real.logIntegral y / (2 * (d.totient : ℝ)) < (Nat.primeCountingMod y d 1 : ℝ))
        (Classical.decPred _) (Finset.Ioc ⌊dingDyadicScale x j⌋₊ ⌊2 * dingDyadicScale x j⌋₊)
    := by rfl

/-- Membership characterization of `dingGoodModuli x j`. -/
@[simp, grind =]
theorem mem_dingGoodModuli_iff {x : ℝ} {j d : ℕ} :
    d ∈ dingGoodModuli x j ↔
      d ∈ Finset.Ioc ⌊dingDyadicScale x j⌋₊ ⌊2 * dingDyadicScale x j⌋₊ ∧
        ∀ y ∈ Set.Icc (x ^ (3 / 4 : ℝ)) x,
          y / (3 * (d.totient : ℝ) * Real.log y) <
            TauCeti.Real.logIntegral y / (2 * (d.totient : ℝ)) ∧
          TauCeti.Real.logIntegral y / (2 * (d.totient : ℝ)) <
            (Nat.primeCountingMod y d 1 : ℝ) := by rw [dingGoodModuli_def, @Finset.mem_filter]

/-- Inclusion of `dingGoodModuli x j` in $(\lfloor Q_j \rfloor_+, \lfloor 2 Q_j \rfloor_+]$. -/
theorem dingGoodModuli_subset_Ioc (x : ℝ) (j : ℕ) :
    dingGoodModuli x j ⊆ Finset.Ioc ⌊dingDyadicScale x j⌋₊ ⌊2 * dingDyadicScale x j⌋₊ :=
  fun _ hd ↦ (mem_dingGoodModuli_iff.mp hd).1

/-- Complement cardinality bound for `dingGoodModuli`: there exist $C > 0$ and $X_0 \ge 16$
such that for all $x \ge X_0$ and $j \le \lfloor \log x / (13 \log 2) \rfloor_+$, the complement
of `dingGoodModuli x j` in $(\lfloor Q_j \rfloor_+, \lfloor 2 Q_j \rfloor_+]$ has cardinality
at most $C Q_j / \log x$. -/
theorem exists_card_sdiff_dingGoodModuli_le :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∀ j : ℕ, j ≤ ⌊Real.log x / (13 * Real.log 2)⌋₊ →
        (((Finset.Ioc ⌊dingDyadicScale x j⌋₊ ⌊2 * dingDyadicScale x j⌋₊ \
          dingGoodModuli x j).card : ℝ)) ≤ C * dingDyadicScale x j / Real.log x := by
  obtain ⟨C₂, hC₂, X₂, hX₂, hbad⟩ := exists_card_dingDyadicShell_li_error_ge_le
  obtain ⟨Y₀, hY₀, hLi⟩ := exists_logIntegral_sandwich
  let X₀ : ℝ := max X₂ (max (Y₀ ^ (4 / 3 : ℝ)) (Real.exp 16))
  refine ⟨C₂, hC₂, X₀, hX₂.trans (le_max_left _ _), fun x hx j hj ↦ ?_⟩
  have hx16 : 16 ≤ x := (hX₂.trans (le_max_left _ _)).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_ge16 : 16 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 16)
      ((le_max_right _ _).trans ((le_max_right X₂ _).trans hx))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx34_Y₀ : Y₀ ≤ x ^ (3 / 4 : ℝ) :=
    le_rpow_three_div_four_of_rpow_le (by linarith)
      ((le_max_left _ _).trans ((le_max_right X₂ _).trans hx))
  let K : ℕ := ⌊Real.log x / (4 * Real.log 2)⌋₊
  let I := Finset.Ioc ⌊dingDyadicScale x j⌋₊ ⌊2 * dingDyadicScale x j⌋₊
  let bad : ℕ → Finset ℕ := fun k ↦ I.filter (fun d : ℕ ↦
    TauCeti.Real.logIntegral (x / (2 : ℝ) ^ k) /
        ((d.totient : ℝ) * Real.log (x / (2 : ℝ) ^ k)) ≤
      Nat.maxPrimeCountingLiModError (x / (2 : ℝ) ^ k) d)
  have hzk_mem : ∀ k ∈ Finset.range (K + 1), x / (2 : ℝ) ^ k ∈ Set.Icc (x ^ (3 / 4 : ℝ)) x :=
    fun k hk ↦ by
      have h2k_le : (2 : ℝ) ^ k ≤ x ^ (1 / 4 : ℝ) :=
        two_pow_le_rpow_of_le_floor_log (by linarith) (by norm_num)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      refine ⟨(le_div_iff₀ (by positivity)).mpr ?_,
        _root_.div_le_self hx_pos.le (one_le_pow₀ (by norm_num))⟩
      exact (mul_le_mul_of_nonneg_left h2k_le (Real.rpow_nonneg hx_pos.le _)).trans_eq
        (by rw [← Real.rpow_add hx_pos]; norm_num)
  have hcov : I \ dingGoodModuli x j ⊆ (Finset.range (K + 1)).biUnion bad := fun d hd ↦ by
    rcases Finset.mem_sdiff.mp hd with ⟨hdI, hd_not⟩
    rw [mem_dingGoodModuli_iff] at hd_not; push Not at hd_not
    obtain ⟨y, hyIcc, hy_fail⟩ := hd_not hdI
    have hyY₀ : Y₀ ≤ y := hx34_Y₀.trans hyIcc.1
    have hy_pos : 0 < y := by linarith [hY₀]
    have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith [hY₀])
    have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hdI).1; omega
    have htot_pos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd1
    have hLi_mul : (3 / 4 : ℝ) * y < TauCeti.Real.logIntegral y * Real.log y := by
      have h1 := (hLi y hyY₀).1; rwa [mul_div_assoc', div_lt_iff₀ hlogy_pos] at h1
    have hfirst : y / (3 * (d.totient : ℝ) * Real.log y) <
        TauCeti.Real.logIntegral y / (2 * (d.totient : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [hLi_mul, htot_pos]
    have hsec_le := hy_fail hfirst
    have hxy_ge1 : 1 ≤ x / y := (one_le_div hy_pos).mpr hyIcc.2
    let k : ℕ := ⌊Real.log (x / y) / Real.log 2⌋₊
    have hk_le_K : k ≤ K := by
      dsimp [k, K]; rw [div_mul_eq_div_div]
      refine Nat.floor_mono (div_le_div_of_nonneg_right ?_ hlog2_pos.le)
      have hxy_le : x / y ≤ x ^ (1 / 4 : ℝ) := (div_le_iff₀ hy_pos).mpr <|
        (by rw [← Real.rpow_add hx_pos]; norm_num : x = x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ)).trans_le
          (mul_le_mul_of_nonneg_left hyIcc.1 (Real.rpow_nonneg hx_pos.le _))
      have hlog_xy := Real.log_le_log (by positivity) hxy_le
      rw [Real.log_rpow hx_pos] at hlog_xy; linarith
    have hk_range : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_K)
    set z := x / (2 : ℝ) ^ k
    have hzIcc : z ∈ Set.Icc (x ^ (3 / 4 : ℝ)) x := hzk_mem k hk_range
    have hy_le_z : y ≤ z := by
      have hfl := Nat.floor_le (div_nonneg (Real.log_nonneg hxy_ge1) hlog2_pos.le)
      have h2k : (2 : ℝ) ^ k ≤ x / y := by
        rw [show (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) by
          rw [← Real.log_pow, Real.exp_log (by positivity)]]
        exact (Real.exp_le_exp.mpr ((le_div_iff₀ hlog2_pos).mp hfl)).trans_eq
          (Real.exp_log (by positivity))
      exact (le_div_iff₀ (by positivity)).mpr
        ((mul_le_mul_of_nonneg_left h2k hy_pos.le).trans_eq (mul_div_cancel₀ x hy_pos.ne'))
    have hz_lt_2y : z < 2 * y := by
      have hk_gt : Real.log (x / y) < ((k : ℝ) + 1) * Real.log 2 :=
        (div_lt_iff₀ hlog2_pos).mp (Nat.lt_floor_add_one (Real.log (x / y) / Real.log 2))
      have hxy_lt : x / y < 2 * (2 : ℝ) ^ k := by
        have hexp := Real.exp_lt_exp.mpr hk_gt
        rw [Real.exp_log (by positivity)] at hexp
        exact hexp.trans_eq (by
          rw [add_mul, one_mul, Real.exp_add, Real.exp_log two_pos,
            ← Real.log_pow, Real.exp_log (by positivity), mul_comm])
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hy_pos).mp hxy_lt])
    refine Finset.mem_biUnion.mpr ⟨k, hk_range, Finset.mem_filter.mpr ⟨hdI, ?_⟩⟩
    by_contra! herr
    have habs := abs_primeCountingMod_one_sub_logIntegral_lt hd1 herr ⟨by linarith [hY₀], hy_le_z⟩
    have hzY₀ : Y₀ ≤ z := hx34_Y₀.trans hzIcc.1
    have hlogz_ge12 : 12 ≤ Real.log z := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hzIcc.1
      rw [Real.log_rpow hx_pos] at h1; linarith
    have hlogz_pos : 0 < Real.log z := by linarith
    have hlogz_sq_ge : 8 * Real.log y ≤ (Real.log z) ^ 2 := by
      nlinarith [Real.log_le_log hy_pos hy_le_z]
    have hnum : TauCeti.Real.logIntegral z / Real.log z < TauCeti.Real.logIntegral y / 2 := by
      have hst1 : TauCeti.Real.logIntegral z / Real.log z < (5 / 4 : ℝ) * z / (Real.log z) ^ 2 :=
        (div_lt_div_of_pos_right (hLi z hzY₀).2 hlogz_pos).trans_eq (by ring)
      have hst2 : (5 / 4 : ℝ) * z / (Real.log z) ^ 2 < (5 / 16 : ℝ) * (y / Real.log y) := by
        have hlt1 : (5 / 4 : ℝ) * z / (Real.log z) ^ 2 <
            (5 / 4 : ℝ) * (2 * y) / (Real.log z) ^ 2 :=
          div_lt_div_of_pos_right (by linarith) (by positivity)
        exact (hlt1.trans_le (div_le_div_of_nonneg_left (by positivity) (by positivity)
          hlogz_sq_ge)).trans_eq (by ring)
      linarith [hst1, hst2, _root_.div_pos hy_pos hlogy_pos, (hLi y hyY₀).1]
    have herr_lt_half : TauCeti.Real.logIntegral z / ((d.totient : ℝ) * Real.log z) <
        TauCeti.Real.logIntegral y / (2 * (d.totient : ℝ)) := by
      simpa [div_div, mul_comm (d.totient : ℝ)] using div_lt_div_of_pos_right hnum htot_pos
    rw [abs_sub_comm] at habs
    linarith [le_abs_self (TauCeti.Real.logIntegral y / (d.totient : ℝ) -
      (Nat.primeCountingMod y d 1 : ℝ)), show TauCeti.Real.logIntegral y / (d.totient : ℝ) -
      TauCeti.Real.logIntegral y / (2 * (d.totient : ℝ)) =
      TauCeti.Real.logIntegral y / (2 * (d.totient : ℝ)) by ring]
  have hcard_u : (((I \ dingGoodModuli x j).card : ℝ)) ≤
      ((K + 1 : ℕ) : ℝ) * (C₂ * dingDyadicScale x j / (Real.log x) ^ 2) := by
    have hu : (((I \ dingGoodModuli x j).card : ℝ)) ≤
        ∑ k ∈ Finset.range (K + 1), ((bad k).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    exact hu.trans ((Finset.sum_le_sum fun k hk ↦
      hbad x ((le_max_left _ _).trans hx) j hj (x / (2 : ℝ) ^ k) (hzk_mem k hk)).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ Real.log x := by
    have hK_le := (Nat.floor_le (by positivity) : (K : ℝ) ≤ _).trans
      (div_le_div_of_nonneg_left (by linarith) zero_lt_two (by linarith [Real.half_le_log_two]))
    push_cast; linarith
  exact hcard_u.trans ((mul_le_mul_of_nonneg_right hK1_le
    (by unfold dingDyadicScale; positivity)).trans_eq
    (by field_simp [(by linarith : Real.log x ≠ 0)]))

/-! ### Progression-square lower bound across good dyadic shells -/

private lemma continuousOn_inv_mul_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ ↦ (t * Real.log t)⁻¹) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  refine ContinuousOn.inv₀ ((continuous_id : Continuous fun t : ℝ ↦ t).continuousOn.mul
    (Real.continuousOn_log.mono fun t ht ↦
      Set.mem_compl_singleton_iff.mpr (by linarith [ht.1]))) fun t ht ↦
    mul_ne_zero (by linarith [ht.1]) (Real.log_pos (by linarith [ht.1] : (1 : ℝ) < t)).ne'

private lemma integral_inv_mul_log_rpow_three_div_four {x : ℝ} (hx : 16 ≤ x) :
    (∫ t in (x ^ (3 / 4 : ℝ))..x, (t * Real.log t)⁻¹) = Real.log (4 / 3 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have ha8 : (8 : ℝ) ≤ x ^ (3 / 4 : ℝ) := eight_le_rpow_three_div_four hx
  have hax : x ^ (3 / 4 : ℝ) ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one x)
  have hderiv : ∀ t ∈ Set.uIcc (x ^ (3 / 4 : ℝ)) x,
      HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u)) ((t * Real.log t)⁻¹) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hax] at ht
    have hd := (Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).log
      (Real.log_pos (by linarith [ht.1] : (1 : ℝ) < t)).ne'
    rwa [div_eq_mul_inv, ← mul_inv] at hd
  have hint := (continuousOn_inv_mul_log (by linarith) hax).intervalIntegrable
    (μ := MeasureTheory.volume)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_rpow hx_pos]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [← Real.log_div hlogx_pos.ne' (by positivity)]; congr 1; field_simp [hlogx_pos.ne']

private lemma intervalIntegrable_primeCountingMod_div_sq (d : ℕ) {a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (Nat.primeCountingMod t d 1 : ℝ) / t ^ 2)
      MeasureTheory.volume a b := by
  have hmono : Monotone (fun t : ℝ ↦ (Nat.primeCountingMod t d 1 : ℝ)) :=
    fun t₁ t₂ ht ↦ Nat.cast_le.mpr (Nat.primeCountingMod_mono ht d 1)
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.inv₀ (continuousOn_pow 2) fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (ha.trans ht.1); positivity
  simpa only [div_eq_mul_inv] using hmono.intervalIntegrable.mul_continuousOn hcont

private lemma pairwiseDisjoint_dingGoodModuli {x : ℝ} (hx : 0 ≤ x) (s : Set ℕ) :
    s.PairwiseDisjoint (dingGoodModuli x) := by
  intro j₁ _ j₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro d hd₁ hd₂
  have h₁ := Finset.mem_Ioc.mp (dingGoodModuli_subset_Ioc x j₁ hd₁)
  have h₂ := Finset.mem_Ioc.mp (dingGoodModuli_subset_Ioc x j₂ hd₂)
  have hmono_Q : ∀ {a b : ℕ}, a < b → 2 * dingDyadicScale x a ≤ dingDyadicScale x b :=
    fun {a b} hab ↦ by
      rw [← dingDyadicScale_succ_right, dingDyadicScale_def, dingDyadicScale_def]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hab)) (Real.rpow_nonneg hx _)
  rcases lt_or_gt_of_ne hne with hlt | hgt <;>
    [have := Nat.floor_mono (hmono_Q hlt); have := Nat.floor_mono (hmono_Q hgt)] <;> omega

/-- Logarithmic lower bound for the totient-weighted progression square sum up to $x^{1/3}$:
there exist $c > 0$ and $X_0 \ge 16$ such that for all $x \ge X_0$,
$c \log x \le \sum_{d=1}^{\lfloor x^{1/3} \rfloor_+} \varphi(d)
\left(\sum_{p \in \mathcal{P}_d(x)} \frac{1}{p - 1}\right)^2$. -/
theorem exists_le_sum_totient_primesCongrOne_sq :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      c * Real.log x ≤ ∑ d ∈ Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊,
        (d.totient : ℝ) * (∑ p ∈ Nat.primesCongrOne d x, (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2 := by
  obtain ⟨C₃, hC₃, X₃, hX₃, hsdiff⟩ := exists_card_sdiff_dingGoodModuli_le
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  let c : ℝ := (Real.log (4 / 3 : ℝ)) ^ 2 / 468
  let X₀ : ℝ := max (max X₃ 256) (max (Real.exp (4 * C₃)) (Real.exp 156))
  refine ⟨c, by positivity, X₀, hX₃.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun x hx ↦ ?_⟩
  have hxX₃ : X₃ ≤ x := ((le_max_left X₃ 256).trans (le_max_left _ _)).trans hx
  have hx256 : 256 ≤ x := ((le_max_right X₃ 256).trans (le_max_left _ _)).trans hx
  have hx16 : 16 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_ge4C : 4 * C₃ ≤ Real.log x := by
    simpa [Real.log_exp] using
      Real.log_le_log (Real.exp_pos _) (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have h2_le_x156 : (2 : ℝ) ≤ x ^ (1 / 156 : ℝ) :=
    (by rw [← Real.exp_mul]; norm_num; linarith [Real.add_one_le_exp (1 : ℝ)] :
      (2 : ℝ) ≤ (Real.exp 156) ^ (1 / 156 : ℝ)).trans (Real.rpow_le_rpow (by positivity)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hx) (by norm_num))
  let J : ℕ := ⌊Real.log x / (13 * Real.log 2)⌋₊
  have hsub_Icc : (Finset.range (J + 1)).biUnion (dingGoodModuli x) ⊆
      Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊ := fun d hd ↦ by
    rcases Finset.mem_biUnion.mp hd with ⟨j, hjR, hdj⟩
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjR)
    rcases Finset.mem_Ioc.mp (dingGoodModuli_subset_Ioc x j hdj) with ⟨hd_lo, hd_hi⟩
    have h2Q_le : 2 * dingDyadicScale x j ≤ x ^ (1 / 3 : ℝ) := (mul_le_mul h2_le_x156
      (dingDyadicScale_le_rpow_seventeen_div_fifty_two (by linarith) hjJ)
      (by unfold dingDyadicScale; positivity) (Real.rpow_nonneg hx_pos.le _)).trans_eq
      (by rw [← Real.rpow_add hx_pos]; norm_num)
    exact Finset.mem_Icc.mpr ⟨by omega, hd_hi.trans (Nat.floor_mono h2Q_le)⟩
  have hgood_term : ∀ j ∈ Finset.range (J + 1), ∀ d ∈ dingGoodModuli x j,
      ((Real.log (4 / 3 : ℝ)) ^ 2 / 9) * (1 / (d.totient : ℝ)) ≤
        (d.totient : ℝ) * (∑ p ∈ Nat.primesCongrOne d x, (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2 :=
    fun j _ d hd ↦ by
      rcases mem_dingGoodModuli_iff.mp hd with ⟨hdI, hgood⟩
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hdI).1; omega
      have htot_pos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd1
      have ha8 := eight_le_rpow_three_div_four hx16
      have hax := (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one x)
      have hint_low := ((continuousOn_inv_mul_log (by linarith) hax).intervalIntegrable
        (μ := MeasureTheory.volume)).const_mul (3 * (d.totient : ℝ))⁻¹
      have hint_hi := intervalIntegrable_primeCountingMod_div_sq d
        (by linarith : (1 : ℝ) ≤ x ^ (3 / 4 : ℝ)) hax
      have hmono_int := intervalIntegral.integral_mono_on hax hint_low hint_hi fun t ht ↦ by
        have ht_good := hgood t ht
        have ht_pos : 0 < t := by linarith [ht.1]
        refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right
          (ht_good.1.trans ht_good.2).le (sq_nonneg t))
        field_simp [ht_pos.ne', htot_pos.ne', (Real.log_pos (by linarith [ht.1] : (1 : ℝ) < t)).ne']
      rw [intervalIntegral.integral_const_mul, integral_inv_mul_log_rpow_three_div_four hx16]
        at hmono_int
      have hsum_ge : Real.log (4 / 3 : ℝ) / (3 * (d.totient : ℝ)) ≤
          ∑ p ∈ Nat.primesCongrOne d x, (((p - 1 : ℕ) : ℝ)⁻¹) := by
        rw [div_eq_inv_mul]
        exact hmono_int.trans (Nat.integral_primeCountingMod_div_sq_le_sum_inv_sub_one hd1 hx16)
      exact (by field_simp [htot_pos.ne']; ring :
        ((Real.log (4 / 3 : ℝ)) ^ 2 / 9) * (1 / (d.totient : ℝ)) =
          (d.totient : ℝ) * (Real.log (4 / 3 : ℝ) / (3 * (d.totient : ℝ))) ^ 2).le.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum_ge 2) htot_pos.le)
  have hshell_lb : ∀ j ∈ Finset.range (J + 1),
      (1 / 4 : ℝ) ≤ ∑ d ∈ dingGoodModuli x j, (1 / (d.totient : ℝ)) := fun j hjR ↦ by
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjR)
    set Q := dingDyadicScale x j
    have hQ4 : 4 ≤ Q := by
      have h256 : (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
      have hx14 := h256.trans_le (Real.rpow_le_rpow (by norm_num) hx256 (by norm_num))
      unfold Q dingDyadicScale; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
    let I := Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊
    have hI_card : (3 / 4 : ℝ) * Q ≤ (I.card : ℝ) := by
      have hcard_r : (I.card : ℝ) = (⌊2 * Q⌋₊ : ℝ) - (⌊Q⌋₊ : ℝ) := by
        rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
      linarith [Nat.sub_one_lt_floor (2 * Q), Nat.floor_le (by linarith : 0 ≤ Q)]
    have hsdiff_le : (((I \ dingGoodModuli x j).card : ℝ)) ≤ (1 / 4 : ℝ) * Q :=
      (hsdiff x hxX₃ j hjJ).trans ((div_le_iff₀ hlogx_pos).mpr (by nlinarith))
    have hpart : (I.card : ℝ) =
        (((I \ dingGoodModuli x j).card : ℝ)) + ((dingGoodModuli x j).card : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card (dingGoodModuli_subset_Ioc x j)).symm
    have hgood_card : Q / 2 ≤ ((dingGoodModuli x j).card : ℝ) := by linarith
    have h14 : (1 / 4 : ℝ) ≤ ∑ _d ∈ dingGoodModuli x j, (1 / (2 * Q)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (by field_simp [(by linarith : Q ≠ 0)]; ring : (1 / 4 : ℝ) = (Q / 2) * (1 / (2 * Q))
        ).le.trans (mul_le_mul_of_nonneg_right hgood_card (by positivity))
    exact h14.trans (Finset.sum_le_sum fun d hd ↦ by
      have hdI := dingGoodModuli_subset_Ioc x j hd
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hdI).1; omega
      exact one_div_le_one_div_of_le (by exact_mod_cast Nat.totient_pos.mpr hd1)
        ((Nat.cast_le.mpr ((Nat.totient_le d).trans (Finset.mem_Ioc.mp hdI).2)).trans
          (Nat.floor_le (by linarith))))
  have hJ1_ge : Real.log x / 13 ≤ ((J + 1 : ℕ) : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : Real.log x / (13 * Real.log 2) < ((J + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    exact (div_le_div_of_nonneg_left hlogx_pos.le (by positivity)
      (by linarith [Real.log_two_le_one])).trans h1.le
  have h1 : c * Real.log x ≤ ∑ _j ∈ Finset.range (J + 1),
      (((Real.log (4 / 3 : ℝ)) ^ 2 / 9) * (1 / 4 : ℝ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [c]; nlinarith [hJ1_ge]
  have h2 : (∑ _j ∈ Finset.range (J + 1), (((Real.log (4 / 3 : ℝ)) ^ 2 / 9) * (1 / 4 : ℝ))) ≤
      ∑ j ∈ Finset.range (J + 1), ∑ d ∈ dingGoodModuli x j,
        (d.totient : ℝ) * (∑ p ∈ Nat.primesCongrOne d x, (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2 :=
    Finset.sum_le_sum fun j hjR ↦ (mul_le_mul_of_nonneg_left (hshell_lb j hjR)
      (by positivity)).trans (by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun d hd ↦ hgood_term j hjR d hd)
  rw [← Finset.sum_biUnion (pairwiseDisjoint_dingGoodModuli hx_pos.le _)] at h2
  exact (h1.trans h2).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity)

/-! ### Order-of-magnitude bounds for $\omega^*$ and reciprocal prime-pair LCMs -/

private lemma isTheta_atTop_of_bounds {f g : ℝ → ℝ} (hf : ∀ x : ℝ, 2 ≤ x → 0 ≤ f x)
    (hg : ∀ x : ℝ, 2 ≤ x → 0 ≤ g x) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hb : ∀ x : ℝ, 2 ≤ x → c₁ * g x ≤ f x ∧ f x ≤ c₂ * g x) :
    Asymptotics.IsTheta Filter.atTop f g := by
  refine ⟨Asymptotics.IsBigO.of_bound c₂ ?_, Asymptotics.IsBigO.of_bound c₁⁻¹ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (hf x hx), Real.norm_of_nonneg (hg x hx)]; exact (hb x hx).2
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (hg x hx), Real.norm_of_nonneg (hf x hx)]
    exact (le_inv_mul_iff₀ hc₁).mpr (hb x hx).1

/-- Unconditional order-of-magnitude bounds for the second moment of `Nat.omegaStar`: there exist
positive constants $a_1, a_2 > 0$ such that for every real $x \ge 2$,
$a_1 x \log x \le \sum_{n=1}^{\lfloor x \rfloor_+} \omega^*(n)^2 \le a_2 x \log x$. -/
theorem exists_omegaStar_sq_sum_bounds :
    ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ ∀ x : ℝ, 2 ≤ x →
      a₁ * x * Real.log x ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2 ∧
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2 ≤ a₂ * x * Real.log x := by
  obtain ⟨c₀, hc₀, X₀, hX₀, hprog⟩ := exists_le_sum_totient_primesCongrOne_sq
  obtain ⟨Cu, hCu, hub_lcm⟩ := exists_sum_primesLE_inv_lcm_sub_one_le
  let X₁ : ℝ := max (X₀ ^ 2) (Real.exp (4 / c₀))
  have hX₁_ge256 : 256 ≤ X₁ := (by nlinarith [hX₀] : (256 : ℝ) ≤ X₀ ^ 2).trans (le_max_left _ _)
  have hlogX₁_pos : 0 < Real.log X₁ := Real.log_pos (by linarith)
  let a₁ : ℝ := min (c₀ / 4) (5 / (X₁ * Real.log X₁))
  let a₂ : ℝ := Cu + 10
  refine ⟨a₁, a₂, lt_min (by positivity) (by positivity), by positivity, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    by_cases hxX₁ : X₁ ≤ x
    · have hsqrt_X₀ : X₀ ≤ Real.sqrt x :=
        (Real.le_sqrt (by linarith) hx_pos.le).mpr ((le_max_left _ _).trans hxX₁)
      have hsub_d : Finset.Icc 1 ⌊(Real.sqrt x) ^ (1 / 3 : ℝ)⌋₊ ⊆ Finset.Icc 1 ⌊Real.sqrt x⌋₊ :=
        Finset.Icc_subset_Icc_right (Nat.floor_mono
          ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one _)))
      have hsq_sum : (c₀ / 2) * Real.log x ≤ ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
          (d.totient : ℝ) *
            (∑ p ∈ Nat.primesCongrOne d (Real.sqrt x), (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2 :=
        ((by rw [Real.log_sqrt hx_pos.le]; ring :
          (c₀ / 2) * Real.log x = c₀ * Real.log (Real.sqrt x)).le.trans
          (hprog (Real.sqrt x) hsqrt_X₀)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_d fun _ _ _ ↦ by positivity)
      have hlogx_ge : 4 / c₀ ≤ Real.log x := by
        simpa [Real.log_exp] using
          Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hxX₁)
      have hx_le_quarter : x ≤ (c₀ / 4) * x * Real.log x := by
        have := (div_le_iff₀' hc₀).mp hlogx_ge; nlinarith
      have hlow := Nat.mul_sum_totient_primesCongrOne_sqrt_sub_le_sum_Icc_omegaStar_sq
        (by linarith : 1 ≤ x)
      have ha₁_le : a₁ * x * Real.log x ≤ (c₀ / 4) * x * Real.log x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hx_pos.le) hlogx_pos.le
      nlinarith
    · have hx_lt : x ≤ X₁ := (not_le.mp hxX₁).le
      have hfl2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
      have hsub12 : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 ⌊x⌋₊ := fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h5 : (5 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2 :=
        (by rw [Finset.sum_pair (by decide), Nat.omegaStar_one, Nat.omegaStar_two]; norm_num :
          (5 : ℝ) = ∑ n ∈ ({1, 2} : Finset ℕ), (Nat.omegaStar n : ℝ) ^ 2).le.trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub12 fun _ _ _ ↦ by positivity)
      have hxlog_le : x * Real.log x ≤ X₁ * Real.log X₁ :=
        mul_le_mul hx_lt (Real.log_le_log hx_pos hx_lt) hlogx_pos.le (by linarith)
      have hmul : a₁ * x * Real.log x ≤ 5 := by
        rw [mul_assoc]
        exact (mul_le_mul (min_le_right _ _) hxlog_le (by positivity) (by positivity)).trans_eq
          (div_mul_cancel₀ 5 (mul_pos (by linarith) hlogX₁_pos).ne')
      exact hmul.trans h5
  · have hx_pos : 0 < x := by linarith
    have hlogx_ge_half := Real.half_le_log_two.trans (Real.log_le_log zero_lt_two hx)
    have hsqrt_le : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
    dsimp [a₂]
    nlinarith [Nat.sum_Icc_omegaStar_sq_le_mul_sum_inv_lcm_add (by linarith : 1 ≤ x),
      mul_le_mul_of_nonneg_left (hub_lcm x hx) hx_pos.le]

/-- Asymptotic $\Theta(x \log x)$ order of magnitude for
$\sum_{n=1}^{\lfloor x \rfloor_+} \omega^*(n)^2$ as $x \to \infty$. -/
theorem isTheta_sum_omegaStar_sq :
    Asymptotics.IsTheta Filter.atTop
      (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2)
      (fun x : ℝ ↦ x * Real.log x) := by
  obtain ⟨a₁, a₂, ha₁, _, hbounds⟩ := exists_omegaStar_sq_sum_bounds
  exact isTheta_atTop_of_bounds (fun _ _ ↦ by positivity)
    (fun x hx ↦ mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) ha₁
    fun x hx ↦ ⟨by linarith [(hbounds x hx).1], by linarith [(hbounds x hx).2]⟩

/-- Unconditional order-of-magnitude bounds for the reciprocal prime-pair LCM sum: there exist
positive constants $c_1, c_2 > 0$ such that for every real $x \ge 2$,
$c_1 \log x \le \sum_{p, q \le \lfloor x \rfloor_+} \frac{1}{\mathrm{lcm}(p - 1, q - 1)} \le
c_2 \log x$. -/
theorem exists_sum_primesLE_inv_lcm_sub_one_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℝ, 2 ≤ x →
      c₁ * Real.log x ≤
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ q ∈ Nat.primesLE ⌊x⌋₊,
          (((p - 1).lcm (q - 1) : ℕ) : ℝ)⁻¹ ∧
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ q ∈ Nat.primesLE ⌊x⌋₊,
          (((p - 1).lcm (q - 1) : ℕ) : ℝ)⁻¹) ≤ c₂ * Real.log x := by
  obtain ⟨c₀, hc₀, X₀, hX₀, hprog⟩ := exists_le_sum_totient_primesCongrOne_sq
  obtain ⟨c₂, hc₂, hub⟩ := exists_sum_primesLE_inv_lcm_sub_one_le
  have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  let c₁ : ℝ := min c₀ (1 / Real.log X₀)
  refine ⟨c₁, c₂, lt_min hc₀ (by positivity), hc₂, fun x hx ↦ ⟨?_, hub x hx⟩⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hxX₀ : X₀ ≤ x
  · rw [Nat.sum_primesLE_inv_lcm_sub_one_eq x]
    have hsub : Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono
        ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one x)))
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hlogx_pos.le).trans
      ((hprog x hxX₀).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity))
  · have hx_lt : x ≤ X₀ := (not_le.mp hxX₀).le
    have h2mem : 2 ∈ Nat.primesLE ⌊x⌋₊ :=
      Nat.mem_primesLE.mpr ⟨Nat.le_floor (by exact_mod_cast hx), Nat.prime_two⟩
    have hin := (by norm_num : (1 : ℝ) ≤ (((2 - 1).lcm (2 - 1) : ℕ) : ℝ)⁻¹).trans
      (Finset.single_le_sum (f := fun q : ℕ ↦ (((2 - 1).lcm (q - 1) : ℕ) : ℝ)⁻¹)
        (fun _ _ ↦ by positivity) h2mem)
    have h1le := hin.trans (Finset.single_le_sum
      (f := fun p : ℕ ↦ ∑ q ∈ Nat.primesLE ⌊x⌋₊, (((p - 1).lcm (q - 1) : ℕ) : ℝ)⁻¹)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) h2mem)
    exact ((mul_le_mul (min_le_right _ _) (Real.log_le_log (by linarith) hx_lt) hlogx_pos.le
      (by positivity)).trans_eq (one_div_mul_cancel hlogX₀_pos.ne')).trans h1le

/-- Asymptotic $\Theta(\log x)$ order of magnitude for
$\sum_{p, q \le \lfloor x \rfloor_+} 1 / \mathrm{lcm}(p - 1, q - 1)$ as $x \to \infty$. -/
theorem isTheta_sum_primesLE_inv_lcm_sub_one :
    Asymptotics.IsTheta Filter.atTop
      (fun x : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ q ∈ Nat.primesLE ⌊x⌋₊,
        (((p - 1).lcm (q - 1) : ℕ) : ℝ)⁻¹) Real.log := by
  obtain ⟨c₁, _, hc₁, _, hb⟩ := exists_sum_primesLE_inv_lcm_sub_one_bounds
  exact isTheta_atTop_of_bounds (fun _ _ ↦ by positivity)
    (fun _ hx ↦ Real.log_nonneg (by linarith)) hc₁ hb

end Papers.arxiv_2208_06704

end
