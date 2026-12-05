module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George A. Anastassiou, "Algebraic function based Banach space valued ordinary and fractional
neural network approximations", arXiv:2202.07425 (v1), https://arxiv.org/abs/2202.07425.
Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2202_07425.FractionalApprox

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Order-$(0, 1)$, Half-Order ($\alpha = 1/2$), and Hölder-Modulus Caputo Approximation Rates

Formalizes Theorem 31, Corollary 32, and Remark 33 from Section 3 of George A. Anastassiou,
*"Algebraic function based Banach space
valued ordinary and fractional neural network approximations"* (`arXiv:2202.07425v1`):

- specialization to $0 < \alpha < 1$ (eqs. , );
- half-order specialization $\alpha = 1/2$ with $\Gamma(3/2) = \frac{1}{2}\sqrt{\pi}$
  (eqs. , );
- Hölder-modulus convergence rate analysis for $\alpha = 1/2$ across the regimes
  $\beta \ge \frac{4m}{3 + 4m}$ and $\beta \le \frac{4m}{3 + 4m}$
  (eqs. –).

## Main declarations

- `Papers.arxiv_2202_07425.norm_intervalNeuralNet_sub_le_caputo_of_lt_one`
- `Papers.arxiv_2202_07425.supNormOn_intervalNeuralNet_sub_le_caputo_of_lt_one`
- `Papers.arxiv_2202_07425.norm_intervalNeuralNet_sub_le_caputo_half`
- `Papers.arxiv_2202_07425.supNormOn_intervalNeuralNet_sub_le_caputo_half`
- `Papers.arxiv_2202_07425.sup_modulusOn_caputo_half_div_le`
- `Papers.arxiv_2202_07425.exists_rate_supNormOn_intervalNeuralNet_half_all`
- `Papers.arxiv_2202_07425.exists_rate_supNormOn_intervalNeuralNet_half`
- `Papers.arxiv_2202_07425.exists_tail_rate_supNormOn_intervalNeuralNet_half`
- `Papers.arxiv_2202_07425.exists_modulus_rate_supNormOn_intervalNeuralNet_half`

## Source correspondence

- Theorem 31:
  - eq. : `norm_intervalNeuralNet_sub_le_caputo_of_lt_one`
  - eq. : `supNormOn_intervalNeuralNet_sub_le_caputo_of_lt_one`
- Corollary 32:
  - eq. : `norm_intervalNeuralNet_sub_le_caputo_half`
  - eq. : `supNormOn_intervalNeuralNet_sub_le_caputo_half`
- Remark 33:
  - eqs. –: `sup_modulusOn_caputo_half_div_le`
  - eqs. –: `exists_rate_supNormOn_intervalNeuralNet_half_all`,
    `exists_rate_supNormOn_intervalNeuralNet_half`,
    `exists_tail_rate_supNormOn_intervalNeuralNet_half`,
    `exists_modulus_rate_supNormOn_intervalNeuralNet_half`

## Formalization Notes

None.
-/

public section

open Filter Set

namespace Papers.arxiv_2202_07425

/-! ### Specializations $0 < \alpha < 1$ and $\alpha = 1/2$, and Rate Analysis -/

section CaputoHalfRate

/-- Pointwise Banach-space Caputo fractional approximation rate for $0 < \alpha < 1$,
$f \in C^1([a, b], E)$, $\beta < 1$, $m \ge 1$, $n^{1 - \beta} > 2$,
$\lceil na \rceil \le \lfloor nb \rfloor$, and $x \in [a, b]$. -/
theorem norm_intervalNeuralNet_sub_le_caputo_of_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n : ℕ} (hm : 1 ≤ m) {a b α β : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1) (hβ_lt : β < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - β))
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    {f : ℝ → E} (hf : ContDiffOn ℝ 1 f (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    ‖intervalNeuralNet m n a b f x - f x‖ ≤
      (2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) / Real.Gamma (α + 1)) *
        ((modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β) +
          modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β)) / (n : ℝ) ^ (α * β) +
        (1 / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) *
          (supNormOn (caputoRight α x f) a x * (x - a) ^ α +
           supNormOn (caputoLeft α x f) x b * (b - x) ^ α)) := by
  have hceil_eq : Nat.ceil α = 1 :=
    (Nat.ceil_eq_iff (by omega : 1 ≠ 0)).mpr ⟨by simpa using hα_pos, by simpa using hα_lt.le⟩
  have hα_not_nat : α ≠ (Nat.ceil α : ℝ) := by rw [hceil_eq, Nat.cast_one]; exact hα_lt.ne
  have hf' : ContDiffOn ℝ (Nat.ceil α) f (Icc a b) := by simpa [hceil_eq] using hf
  have h := norm_intervalNeuralNet_sub_le_caputo hm hα_pos hα_not_nat hβ_lt hn hceil hf' hx
  rw [hceil_eq, Nat.sub_self, show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, zero_add] at h
  exact h.trans_eq (by ring)

/-- Uniform Banach-space Caputo fractional approximation rate on $[a, b]$ for $0 < \alpha < 1$,
$f \in C^1([a, b], E)$, $\beta < 1$, $m \ge 1$, $n^{1 - \beta} > 2$, and
$\lceil na \rceil \le \lfloor nb \rfloor$. -/
theorem supNormOn_intervalNeuralNet_sub_le_caputo_of_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n : ℕ} (hm : 1 ≤ m) {a b α β : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1) (hβ_lt : β < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - β))
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    {f : ℝ → E} (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤
      (2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) / Real.Gamma (α + 1)) *
        ((sSup ((fun x : ℝ ↦ modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β)) '' Icc a b) +
          sSup ((fun x : ℝ ↦ modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β)) '' Icc a b)) /
          (n : ℝ) ^ (α * β) +
        ((b - a) ^ α / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) *
          (sSup ((fun x : ℝ ↦ supNormOn (caputoRight α x f) a x) '' Icc a b) +
           sSup ((fun x : ℝ ↦ supNormOn (caputoLeft α x f) x b) '' Icc a b))) := by
  have hceil_eq : Nat.ceil α = 1 :=
    (Nat.ceil_eq_iff (by omega : 1 ≠ 0)).mpr ⟨by simpa using hα_pos, by simpa using hα_lt.le⟩
  have hα_not_nat : α ≠ (Nat.ceil α : ℝ) := by rw [hceil_eq, Nat.cast_one]; exact hα_lt.ne
  have hf' : ContDiffOn ℝ (Nat.ceil α) f (Icc a b) := by simpa [hceil_eq] using hf
  have h := supNormOn_intervalNeuralNet_sub_le_caputo hm hα_pos hα_not_nat hβ_lt hn hceil hf'
  rw [hceil_eq, Nat.sub_self, show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, zero_add] at h
  exact h.trans_eq (by ring)

/-- Pointwise Banach-space half-order ($\alpha = 1/2$) Caputo fractional approximation rate for
$f \in C^1([a, b], E)$, $\beta < 1$, $m \ge 1$, $n^{1 - \beta} > 2$,
$\lceil na \rceil \le \lfloor nb \rfloor$, and $x \in [a, b]$. -/
theorem norm_intervalNeuralNet_sub_le_caputo_half
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n : ℕ} (hm : 1 ≤ m) {a b β : ℝ} (hβ_lt : β < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - β))
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    {f : ℝ → E} (hf : ContDiffOn ℝ 1 f (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    ‖intervalNeuralNet m n a b f x - f x‖ ≤
      (4 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) / √Real.pi) *
        ((modulusOn (caputoRight (1 / 2) x f) a x (1 / (n : ℝ) ^ β) +
          modulusOn (caputoLeft (1 / 2) x f) x b (1 / (n : ℝ) ^ β)) / (n : ℝ) ^ (β / 2) +
        (1 / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) *
          (supNormOn (caputoRight (1 / 2) x f) a x * √(x - a) +
           supNormOn (caputoLeft (1 / 2) x f) x b * √(b - x))) := by
  have h := norm_intervalNeuralNet_sub_le_caputo_of_lt_one
    hm (α := 1 / 2) (by norm_num) (by norm_num) hβ_lt hn hceil hf hx
  have hgamma : Real.Gamma ((1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) * √Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [hgamma, ← Real.sqrt_eq_rpow (x - a), ← Real.sqrt_eq_rpow (b - x),
    show (1 / 2 : ℝ) * β = β / 2 by ring] at h
  exact h.trans_eq (by ring)

/-- Uniform Banach-space half-order ($\alpha = 1/2$) Caputo fractional approximation rate on
$[a, b]$ for $f \in C^1([a, b], E)$, $\beta < 1$, $m \ge 1$, $n^{1 - \beta} > 2$, and
$\lceil na \rceil \le \lfloor nb \rfloor$. -/
theorem supNormOn_intervalNeuralNet_sub_le_caputo_half
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n : ℕ} (hm : 1 ≤ m) {a b β : ℝ} (hβ_lt : β < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - β))
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    {f : ℝ → E} (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤
      (4 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) / √Real.pi) *
        ((sSup ((fun x : ℝ ↦
            modulusOn (caputoRight (1 / 2) x f) a x (1 / (n : ℝ) ^ β)) '' Icc a b) +
          sSup ((fun x : ℝ ↦
            modulusOn (caputoLeft (1 / 2) x f) x b (1 / (n : ℝ) ^ β)) '' Icc a b)) /
          (n : ℝ) ^ (β / 2) +
        (√(b - a) / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) *
          (sSup ((fun x : ℝ ↦ supNormOn (caputoRight (1 / 2) x f) a x) '' Icc a b) +
           sSup ((fun x : ℝ ↦ supNormOn (caputoLeft (1 / 2) x f) x b) '' Icc a b))) := by
  have h := supNormOn_intervalNeuralNet_sub_le_caputo_of_lt_one
    hm (α := 1 / 2) (by norm_num) (by norm_num) hβ_lt hn hceil hf
  have hgamma : Real.Gamma ((1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) * √Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [hgamma, ← Real.sqrt_eq_rpow (b - a), show (1 / 2 : ℝ) * β = β / 2 by ring] at h
  exact h.trans_eq (by ring)

/-- Supremum modulus bound for the half-order ($\alpha = 1/2$) Caputo fractional derivatives under
$O(n^{-\beta})$ modulus decay. -/
theorem sup_modulusOn_caputo_half_div_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b β K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    {f : ℝ → E}
    (hmodR : ∀ x ∈ Icc a b, ∀ n : ℕ, 0 < n →
      modulusOn (caputoRight (1 / 2) x f) a x (1 / (n : ℝ) ^ β) ≤ K₁ / (n : ℝ) ^ β)
    (hmodL : ∀ x ∈ Icc a b, ∀ n : ℕ, 0 < n →
      modulusOn (caputoLeft (1 / 2) x f) x b (1 / (n : ℝ) ^ β) ≤ K₂ / (n : ℝ) ^ β)
    {n : ℕ} (hn : 0 < n) :
    (sSup ((fun x : ℝ ↦
        modulusOn (caputoRight (1 / 2) x f) a x (1 / (n : ℝ) ^ β)) '' Icc a b) +
      sSup ((fun x : ℝ ↦
        modulusOn (caputoLeft (1 / 2) x f) x b (1 / (n : ℝ) ^ β)) '' Icc a b)) /
      (n : ℝ) ^ (β / 2) ≤ (K₁ + K₂) / (n : ℝ) ^ (3 * β / 2) := by
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : sSup ((fun x : ℝ ↦
      modulusOn (caputoRight (1 / 2) x f) a x (1 / (n : ℝ) ^ β)) '' Icc a b) ≤
      K₁ / (n : ℝ) ^ β :=
    Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hmodR x hx n hn) (by positivity)
  have h2 : sSup ((fun x : ℝ ↦
      modulusOn (caputoLeft (1 / 2) x f) x b (1 / (n : ℝ) ^ β)) '' Icc a b) ≤
      K₂ / (n : ℝ) ^ β :=
    Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hmodL x hx n hn) (by positivity)
  calc (sSup ((fun x : ℝ ↦
          modulusOn (caputoRight (1 / 2) x f) a x (1 / (n : ℝ) ^ β)) '' Icc a b) +
        sSup ((fun x : ℝ ↦
          modulusOn (caputoLeft (1 / 2) x f) x b (1 / (n : ℝ) ^ β)) '' Icc a b)) /
        (n : ℝ) ^ (β / 2)
      ≤ (K₁ / (n : ℝ) ^ β + K₂ / (n : ℝ) ^ β) / (n : ℝ) ^ (β / 2) := by gcongr
    _ = (K₁ + K₂) / ((n : ℝ) ^ β * (n : ℝ) ^ (β / 2)) := by ring
    _ = (K₁ + K₂) / (n : ℝ) ^ (β + β / 2) := by rw [← Real.rpow_add hn_rpos]
    _ = (K₁ + K₂) / (n : ℝ) ^ (3 * β / 2) := by ring_nf

/-- Combined asymptotic convergence rate analysis for the half-order ($\alpha = 1/2$) Caputo
neural network approximation under $O(n^{-\beta})$ modulus decay, producing an explicit constant
$M > 0$ and threshold $N_0 \in \mathbb{N}$ covering the minimum-exponent bound as well as both
regimes $\beta \ge \frac{4m}{3 + 4m}$ and $\beta \le \frac{4m}{3 + 4m}$. -/
theorem exists_rate_supNormOn_intervalNeuralNet_half_all
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (hm : 1 ≤ m) {a b β K₁ K₂ : ℝ} (hab : a < b)
    (hβ_lt : β < 1) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    {f : ℝ → E} (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hmodR : ∀ x ∈ Icc a b, ∀ n : ℕ, 0 < n →
      modulusOn (caputoRight (1 / 2) x f) a x (1 / (n : ℝ) ^ β) ≤ K₁ / (n : ℝ) ^ β)
    (hmodL : ∀ x ∈ Icc a b, ∀ n : ℕ, 0 < n →
      modulusOn (caputoLeft (1 / 2) x f) x b (1 / (n : ℝ) ^ β) ≤ K₂ / (n : ℝ) ^ β) :
    ∃ M > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤
        M / min ((n : ℝ) ^ (3 * β / 2)) ((n : ℝ) ^ (2 * (m : ℝ) * (1 - β))) ∧
      (4 * (m : ℝ) / (3 + 4 * (m : ℝ)) ≤ β →
        supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤
          M / (n : ℝ) ^ (2 * (m : ℝ) * (1 - β))) ∧
      (β ≤ 4 * (m : ℝ) / (3 + 4 * (m : ℝ)) →
        supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤
          M / (n : ℝ) ^ (3 * β / 2)) := by
  let C_m : ℝ := 4 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) / √Real.pi
  let S_der : ℝ :=
    sSup ((fun x : ℝ ↦ supNormOn (caputoRight (1 / 2) x f) a x) '' Icc a b) +
    sSup ((fun x : ℝ ↦ supNormOn (caputoLeft (1 / 2) x f) x b) '' Icc a b)
  let A : ℝ := C_m * (K₁ + K₂)
  let B : ℝ := C_m * (4 : ℝ) ^ m * √(b - a) * S_der / (4 * (m : ℝ))
  have hCm_pos : 0 < C_m := by have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos; positivity
  have hSder_nn : 0 ≤ S_der := add_nonneg
    (Real.sSup_nonneg <| by rintro _ ⟨x, _, rfl⟩; exact supNormOn_nonneg _ _ _)
    (Real.sSup_nonneg <| by rintro _ ⟨x, _, rfl⟩; exact supNormOn_nonneg _ _ _)
  have hA_pos : 0 < A := mul_pos hCm_pos (add_pos hK₁ hK₂)
  have hB_nn : 0 ≤ B := by
    have hsqrt : 0 ≤ √(b - a) := Real.sqrt_nonneg _
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_ceil_le_floor hab
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((4 : ℝ) ^ (1 / (1 - β)))
  refine ⟨A + B, add_pos_of_pos_of_nonneg hA_pos hB_nn, max (max N₁ N₂) 2, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 2).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 2).trans hn)
  have hn_two : 2 ≤ n := (le_max_right _ 2).trans hn
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hn_two
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_one_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by omega : 1 ≤ 2) hn_two)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ_lt
  have hfour_le : (4 : ℝ) ≤ (n : ℝ) ^ (1 - β) := by
    have hlt : (4 : ℝ) ^ (1 / (1 - β)) < (n : ℝ) := hN₂.trans_le (Nat.cast_le.mpr hn2)
    have hpow := Real.rpow_le_rpow (by positivity) hlt.le h1β.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel h1β.ne', Real.rpow_one] at hpow
  have hn_gt2 : (2 : ℝ) < (n : ℝ) ^ (1 - β) := by linarith
  have hcor := supNormOn_intervalNeuralNet_sub_le_caputo_half hm hβ_lt hn_gt2 (hN₁ n hn1) hf
  have hmod_le := sup_modulusOn_caputo_half_div_le hK₁ hK₂ hmodR hmodL hn_pos
  have hpow_ge : ((n : ℝ) ^ (1 - β) / 2) ^ (2 * m) ≤ ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m) :=
    pow_le_pow_left₀ (by positivity) (by linarith) (2 * m)
  have hpow_eq : ((n : ℝ) ^ (1 - β) / 2) ^ (2 * m) =
      (n : ℝ) ^ (2 * (m : ℝ) * (1 - β)) / (4 : ℝ) ^ m := by
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 - β)) (2 * m), ← Real.rpow_mul hn_rpos.le]
    have h2 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
    rw [h2, show (1 - β) * ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) * (1 - β) by push_cast; ring]
  have htail_inv : 1 / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)) ≤
      (4 : ℝ) ^ m / (4 * (m : ℝ) * (n : ℝ) ^ (2 * (m : ℝ) * (1 - β))) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hrpow_pos : 0 < (n : ℝ) ^ (2 * (m : ℝ) * (1 - β)) := Real.rpow_pos_of_pos hn_rpos _
    have hden_le : 4 * (m : ℝ) * ((n : ℝ) ^ (2 * (m : ℝ) * (1 - β)) / (4 : ℝ) ^ m) ≤
        4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m) := by
      rw [← hpow_eq]; exact mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    exact (one_div_le_one_div_of_le (by positivity) hden_le).trans_eq (by field_simp)
  have htail_le :
      C_m * ((√(b - a) / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) * S_der) ≤
      B / (n : ℝ) ^ (2 * (m : ℝ) * (1 - β)) := by
    have hstep : √(b - a) / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)) ≤
        √(b - a) * ((4 : ℝ) ^ m / (4 * (m : ℝ) * (n : ℝ) ^ (2 * (m : ℝ) * (1 - β)))) := by
      rw [div_eq_mul_one_div (√(b - a))]
      exact mul_le_mul_of_nonneg_left htail_inv (Real.sqrt_nonneg _)
    calc C_m * ((√(b - a) / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) * S_der)
        ≤ C_m * ((√(b - a) *
            ((4 : ℝ) ^ m / (4 * (m : ℝ) * (n : ℝ) ^ (2 * (m : ℝ) * (1 - β))))) * S_der) := by
          gcongr
      _ = B / (n : ℝ) ^ (2 * (m : ℝ) * (1 - β)) := by dsimp [B]; ring
  have hsum_AB : supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤
      A / (n : ℝ) ^ (3 * β / 2) + B / (n : ℝ) ^ (2 * (m : ℝ) * (1 - β)) := by
    calc supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b
        ≤ C_m * ((sSup ((fun x : ℝ ↦
              modulusOn (caputoRight (1 / 2) x f) a x (1 / (n : ℝ) ^ β)) '' Icc a b) +
            sSup ((fun x : ℝ ↦
              modulusOn (caputoLeft (1 / 2) x f) x b (1 / (n : ℝ) ^ β)) '' Icc a b)) /
            (n : ℝ) ^ (β / 2)) +
          C_m * ((√(b - a) / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) * S_der) := by
          refine hcor.trans_eq ?_; dsimp [C_m, S_der]; ring
      _ ≤ C_m * ((K₁ + K₂) / (n : ℝ) ^ (3 * β / 2)) +
          B / (n : ℝ) ^ (2 * (m : ℝ) * (1 - β)) := by gcongr
      _ = A / (n : ℝ) ^ (3 * β / 2) + B / (n : ℝ) ^ (2 * (m : ℝ) * (1 - β)) := by
          dsimp [A]; ring
  let μ : ℝ := min ((n : ℝ) ^ (3 * β / 2)) ((n : ℝ) ^ (2 * (m : ℝ) * (1 - β)))
  have hμ_pos : 0 < μ :=
    lt_min (Real.rpow_pos_of_pos hn_rpos _) (Real.rpow_pos_of_pos hn_rpos _)
  have hmin_bound : supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤ (A + B) / μ :=
    hsum_AB.trans ((add_le_add (div_le_div_of_nonneg_left hA_pos.le hμ_pos (min_le_left _ _))
      (div_le_div_of_nonneg_left hB_nn hμ_pos (min_le_right _ _))).trans_eq
      (add_div A B μ).symm)
  refine ⟨hmin_bound, fun hβ_ge ↦ ?_, fun hβ_le ↦ ?_⟩
  · have h34m : (0 : ℝ) < 3 + 4 * (m : ℝ) := by positivity
    have hexp : 2 * (m : ℝ) * (1 - β) ≤ 3 * β / 2 := by linarith [(div_le_iff₀ h34m).mp hβ_ge]
    have hμ_eq : μ = (n : ℝ) ^ (2 * (m : ℝ) * (1 - β)) :=
      min_eq_right (Real.rpow_le_rpow_of_exponent_le hn_one_le hexp)
    rwa [hμ_eq] at hmin_bound
  · have h34m : (0 : ℝ) < 3 + 4 * (m : ℝ) := by positivity
    have hexp : 3 * β / 2 ≤ 2 * (m : ℝ) * (1 - β) := by linarith [(le_div_iff₀ h34m).mp hβ_le]
    have hμ_eq : μ = (n : ℝ) ^ (3 * β / 2) :=
      min_eq_left (Real.rpow_le_rpow_of_exponent_le hn_one_le hexp)
    rwa [hμ_eq] at hmin_bound

/-- Asymptotic minimum-exponent convergence rate for the half-order ($\alpha = 1/2$) Caputo neural
network approximation under $O(n^{-\beta})$ modulus decay. -/
theorem exists_rate_supNormOn_intervalNeuralNet_half
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (hm : 1 ≤ m) {a b β K₁ K₂ : ℝ} (hab : a < b)
    (hβ_lt : β < 1) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    {f : ℝ → E} (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hmodR : ∀ x ∈ Icc a b, ∀ n : ℕ, 0 < n →
      modulusOn (caputoRight (1 / 2) x f) a x (1 / (n : ℝ) ^ β) ≤ K₁ / (n : ℝ) ^ β)
    (hmodL : ∀ x ∈ Icc a b, ∀ n : ℕ, 0 < n →
      modulusOn (caputoLeft (1 / 2) x f) x b (1 / (n : ℝ) ^ β) ≤ K₂ / (n : ℝ) ^ β) :
    ∃ M > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤
        M / min ((n : ℝ) ^ (3 * β / 2)) ((n : ℝ) ^ (2 * (m : ℝ) * (1 - β))) := by
  obtain ⟨M, hM, N₀, hN₀⟩ := exists_rate_supNormOn_intervalNeuralNet_half_all
    hm hab hβ_lt hK₁ hK₂ hf hmodR hmodL
  exact ⟨M, hM, N₀, fun n hn ↦ (hN₀ n hn).1⟩

/-- Asymptotic tail-dominated convergence rate $O(n^{-2m(1-\beta)})$ for the half-order
($\alpha = 1/2$) Caputo neural network approximation when $\frac{4m}{3 + 4m} \le \beta < 1$. -/
theorem exists_tail_rate_supNormOn_intervalNeuralNet_half
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (hm : 1 ≤ m) {a b β K₁ K₂ : ℝ} (hab : a < b)
    (hβ_ge : 4 * (m : ℝ) / (3 + 4 * (m : ℝ)) ≤ β) (hβ_lt : β < 1)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    {f : ℝ → E} (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hmodR : ∀ x ∈ Icc a b, ∀ n : ℕ, 0 < n →
      modulusOn (caputoRight (1 / 2) x f) a x (1 / (n : ℝ) ^ β) ≤ K₁ / (n : ℝ) ^ β)
    (hmodL : ∀ x ∈ Icc a b, ∀ n : ℕ, 0 < n →
      modulusOn (caputoLeft (1 / 2) x f) x b (1 / (n : ℝ) ^ β) ≤ K₂ / (n : ℝ) ^ β) :
    ∃ M > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤
        M / (n : ℝ) ^ (2 * (m : ℝ) * (1 - β)) := by
  obtain ⟨M, hM, N₀, hN₀⟩ := exists_rate_supNormOn_intervalNeuralNet_half_all
    hm hab hβ_lt hK₁ hK₂ hf hmodR hmodL
  exact ⟨M, hM, N₀, fun n hn ↦ (hN₀ n hn).2.1 hβ_ge⟩

/-- Asymptotic modulus-dominated convergence rate $O(n^{-3\beta/2})$ for the half-order
($\alpha = 1/2$) Caputo neural network approximation when $\beta \le \frac{4m}{3 + 4m}$. -/
theorem exists_modulus_rate_supNormOn_intervalNeuralNet_half
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (hm : 1 ≤ m) {a b β K₁ K₂ : ℝ} (hab : a < b)
    (hβ_le : β ≤ 4 * (m : ℝ) / (3 + 4 * (m : ℝ)))
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    {f : ℝ → E} (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hmodR : ∀ x ∈ Icc a b, ∀ n : ℕ, 0 < n →
      modulusOn (caputoRight (1 / 2) x f) a x (1 / (n : ℝ) ^ β) ≤ K₁ / (n : ℝ) ^ β)
    (hmodL : ∀ x ∈ Icc a b, ∀ n : ℕ, 0 < n →
      modulusOn (caputoLeft (1 / 2) x f) x b (1 / (n : ℝ) ^ β) ≤ K₂ / (n : ℝ) ^ β) :
    ∃ M > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤
        M / (n : ℝ) ^ (3 * β / 2) := by
  have h34m : (0 : ℝ) < 3 + 4 * (m : ℝ) := by positivity
  have hlt1 : 4 * (m : ℝ) / (3 + 4 * (m : ℝ)) < 1 := (div_lt_one h34m).mpr (by linarith)
  obtain ⟨M, hM, N₀, hN₀⟩ := exists_rate_supNormOn_intervalNeuralNet_half_all
    hm hab (hβ_le.trans_lt hlt1) hK₁ hK₂ hf hmodR hmodL
  exact ⟨M, hM, N₀, fun n hn ↦ (hN₀ n hn).2.2 hβ_le⟩

end CaputoHalfRate

end Papers.arxiv_2202_07425
