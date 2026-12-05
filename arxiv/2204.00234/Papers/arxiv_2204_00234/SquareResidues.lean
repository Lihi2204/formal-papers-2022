module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep M. Brunat and Joan-C. Lario,
   "Periodicity of power Fibonacci sequences modulus a Fibonacci number", arXiv:2204.00234 (v1),
   https://arxiv.org/abs/2204.00234v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00234.Defs

import Mathlib.Tactic.IntervalCases

/-!
# Square Fibonacci Sequences Modulo a Fibonacci Number

Formalization of Section 3 (`\mathcal{F}^2(F_j)`) of Josep M. Brunat and Joan-C. Lario,
*Periodicity of power Fibonacci sequences modulus a Fibonacci number* (`arXiv:2204.00234v1`,
`main.tex`, lines 285–420).

For every modulus index $j \ge 4$, we establish the exact normalized residue formulas for
$\rho_i(F_j, 2) = F_i^2 \bmod F_j$ across a full fundamental period and prove that the minimum
period $\pi(F_j, 2)$ equals $j$ when $j$ is even and $2 j$ when $j$ is odd, together with the
worked examples at $j = 6$ and $j = 7$.

## Main declarations

- **Quadratic Fibonacci inequalities and Catalan congruences**:
  - `fib_sq_lt_fib_two_mul`: $F_k^2 < F_{2 k}$ for $k \ge 2$.
  - `fib_add_sq_modEq_fib_sub_sq`: $F_{k + \alpha}^2 \equiv F_{k - \alpha}^2 \pmod{F_{2 k}}$
    for $k \ge 2$ and $\alpha \le k$.
  - `fib_succ_sq_lt_fib_two_mul_add_one`: $F_{k + 1}^2 < F_{2 k + 1}$ for $k \ge 2$.
  - `fib_succ_add_sq_modEq_neg_fib_sub_sq`:
    $F_{k + 1 + \alpha}^2 \equiv -F_{k - \alpha}^2 \pmod{F_{2 k + 1}}$ for $k \ge 2$ and
    $\alpha \le k$.
- **Exact normalized square residues and minimum periods for $j \ge 4$**:
  - Even $j$: `fibMinPeriod_two_of_even`, `fibPowMod_two_of_even_le`,
    `fibPowMod_two_of_even_gt`, `fibPowMod_two_eq_of_even`,
    `fibPowMod_two_two_mul_le`, `fibPowMod_two_two_mul_gt`,
    `fibPowMod_two_pred_of_even`.
  - Odd $j$: `fibMinPeriod_two_of_odd`, `fibPowMod_two_of_odd_le`,
    `fibPowMod_two_of_odd_mid`, `fibPowMod_two_of_odd_eq`,
    `fibPowMod_two_of_odd_refl`, `fibPowMod_two_two_mul_add_one_le`,
    `fibPowMod_two_two_mul_add_one_mid`, `fibPowMod_two_succ_of_odd`.
  - Parity-split period formula: `fibMinPeriod_two_of_four_le`.
- **Worked examples at $j = 6$ and $j = 7$**:
  - `fibPowMod_six_two_eq`, `fibMinPeriod_six_two`,
    `fibPowMod_seven_two_eq`, `fibMinPeriod_seven_two`.

## Source correspondence

Corresponds to Section 3 (`\label{s e=2}`, lines 285–420) of
`main.tex`:
- Lemma 2 (`\label{k+a,k-a}`, lines 291–300):
  - `(i)`: `fib_sq_lt_fib_two_mul`.
  - `(ii)`: `fib_add_sq_modEq_fib_sub_sq`.
  - `(iii)`: `fib_succ_sq_lt_fib_two_mul_add_one`.
  - `(iv)`: `fib_succ_add_sq_modEq_neg_fib_sub_sq`.
- Theorem 3 (`\label{e=2}`, lines 326–349):
  - `(i)`, `(i.1)`, `(i.2)`: `fibMinPeriod_two_of_even`, `fibPowMod_two_of_even_le`,
    `fibPowMod_two_of_even_gt`, `fibPowMod_two_eq_of_even`,
    `fibPowMod_two_two_mul_le`, `fibPowMod_two_two_mul_gt`,
    `fibPowMod_two_pred_of_even`.
  - `(ii)`, `(ii.1)`–`(ii.4)`: `fibMinPeriod_two_of_odd`, `fibPowMod_two_of_odd_le`,
    `fibPowMod_two_of_odd_mid`, `fibPowMod_two_of_odd_eq`,
    `fibPowMod_two_of_odd_refl`, `fibPowMod_two_two_mul_add_one_le`,
    `fibPowMod_two_two_mul_add_one_mid`, `fibPowMod_two_succ_of_odd`,
    `fibMinPeriod_two_of_four_le`.
- Worked examples at $j = 6$ and $j = 7$ (lines 404–419):
  `fibPowMod_six_two_eq`, `fibMinPeriod_six_two`,
  `fibPowMod_seven_two_eq`, `fibMinPeriod_seven_two`.
-/

@[expose] public section

namespace Papers.arxiv_2204_00234

/-! ### Quadratic Fibonacci inequalities and Catalan congruences -/

/-- For every integer `2 ≤ k`, `Nat.fib k ^ 2 < Nat.fib (2 * k)`. -/
theorem fib_sq_lt_fib_two_mul {k : ℕ} (hk : 2 ≤ k) : Nat.fib k ^ 2 < Nat.fib (2 * k) := by
  have h2k : Nat.fib (2 * k) = Nat.fib (k - 1) * Nat.fib k + Nat.fib k * Nat.fib (k + 1) := by
    rw [Nat.two_mul]
    exact fib_add_eq_pred_mul_add_mul_succ (by omega) k
  have hk_pos : 0 < Nat.fib k := Nat.fib_pos.mpr (by omega)
  have hk1_pos : 0 < Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
  have hlt_succ : Nat.fib k < Nat.fib (k + 1) := Nat.fib_lt_fib_succ hk
  have hmul_lt : Nat.fib k * Nat.fib k < Nat.fib k * Nat.fib (k + 1) :=
    Nat.mul_lt_mul_of_pos_left hlt_succ hk_pos
  have hprod_pos : 0 < Nat.fib (k - 1) * Nat.fib k := Nat.mul_pos hk1_pos hk_pos
  rw [sq, h2k]
  omega

/-- For integers `2 ≤ k` and `α ≤ k`,
`Nat.fib (k + α) ^ 2 ≡ Nat.fib (k - α) ^ 2 [MOD Nat.fib (2 * k)]`. -/
theorem fib_add_sq_modEq_fib_sub_sq {k α : ℕ} (hk : 2 ≤ k) (hα : α ≤ k) :
    Nat.fib (k + α) ^ 2 ≡ Nat.fib (k - α) ^ 2 [MOD Nat.fib (2 * k)] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hcat := fib_sq_sub_fib_sub_mul_fib_add (n := 2 + d + α) (r := 2 + d - α) (by omega)
  have hsub : 2 + d + α - (2 + d - α) = 2 * α := by omega
  have hadd : 2 + d + α + (2 + d - α) = 2 * (2 + d) := by omega
  rw [hsub, hadd, Even.neg_one_pow (even_two_mul α), one_mul] at hcat
  refine (Nat.modEq_iff_dvd.mpr ?_).symm
  exact ⟨Nat.fib (2 * α), by push_cast; linarith⟩

/-- For every integer `2 ≤ k`, `Nat.fib (k + 1) ^ 2 < Nat.fib (2 * k + 1)`. -/
theorem fib_succ_sq_lt_fib_two_mul_add_one {k : ℕ} (hk : 2 ≤ k) :
    Nat.fib (k + 1) ^ 2 < Nat.fib (2 * k + 1) := by
  have hk1 : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa [show 2 + m - 1 = m + 1 by omega, show 2 + m + 1 = m + 3 by omega,
      show 2 + m = m + 2 by omega] using Nat.fib_add_two (n := m + 1)
  have h2k1 : Nat.fib (2 * k + 1) =
      Nat.fib (k - 1) * Nat.fib (k + 1) + Nat.fib k * Nat.fib (k + 2) := by
    have h := fib_add_eq_pred_mul_add_mul_succ (n := k) (by omega) (k + 1)
    simpa [show k + (k + 1) = 2 * k + 1 by omega] using h
  have hk_pos : 0 < Nat.fib k := Nat.fib_pos.mpr (by omega)
  have hlt_succ : Nat.fib (k + 1) < Nat.fib (k + 2) := Nat.fib_lt_fib_succ (by omega)
  have hmul_lt : Nat.fib k * Nat.fib (k + 1) < Nat.fib k * Nat.fib (k + 2) :=
    Nat.mul_lt_mul_of_pos_left hlt_succ hk_pos
  have hsq_eq : Nat.fib (k + 1) ^ 2 =
      Nat.fib (k - 1) * Nat.fib (k + 1) + Nat.fib k * Nat.fib (k + 1) := by
    calc
      Nat.fib (k + 1) ^ 2 = (Nat.fib (k - 1) + Nat.fib k) * Nat.fib (k + 1) := by
        rw [sq, ← hk1]
      _ = Nat.fib (k - 1) * Nat.fib (k + 1) + Nat.fib k * Nat.fib (k + 1) :=
        Nat.add_mul _ _ _
  linarith

/-- For integers `2 ≤ k` and `α ≤ k`,
`(Nat.fib (k + 1 + α) : ℤ) ^ 2 ≡ -(Nat.fib (k - α) : ℤ) ^ 2 [ZMOD (Nat.fib (2 * k + 1) : ℤ)]`. -/
theorem fib_succ_add_sq_modEq_neg_fib_sub_sq {k α : ℕ} (hk : 2 ≤ k) (hα : α ≤ k) :
    (Nat.fib (k + 1 + α) : ℤ) ^ 2 ≡
      -(Nat.fib (k - α) : ℤ) ^ 2 [ZMOD (Nat.fib (2 * k + 1) : ℤ)] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hcat := fib_sq_sub_fib_sub_mul_fib_add (n := 2 + d + 1 + α) (r := 2 + d - α) (by omega)
  have hsub : 2 + d + 1 + α - (2 + d - α) = 2 * α + 1 := by omega
  have hadd : 2 + d + 1 + α + (2 + d - α) = 2 * (2 + d) + 1 := by omega
  rw [hsub, hadd, Odd.neg_one_pow ⟨α, rfl⟩, neg_one_mul] at hcat
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  exact ⟨Nat.fib (2 * α + 1), by linarith⟩

/-! ### Normalized square residues and minimum periods for even `j ≥ 4` -/

/-- For even `j ≥ 4` and `i ≤ j / 2`, `fibPowMod j 2 i = Nat.fib i ^ 2`. -/
theorem fibPowMod_two_of_even_le {j i : ℕ} (hj : 4 ≤ j) (hje : Even j) (hi : i ≤ j / 2) :
    fibPowMod j 2 i = Nat.fib i ^ 2 := by
  obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp hje
  have ht : 2 ≤ t := by omega
  have hit : i ≤ t := by omega
  have hlt : Nat.fib i ^ 2 < Nat.fib (2 * t) := by
    calc
      Nat.fib i ^ 2 ≤ Nat.fib t ^ 2 := Nat.pow_le_pow_left (Nat.fib_mono hit) 2
      _ < Nat.fib (2 * t) := fib_sq_lt_fib_two_mul ht
  rw [fibPowMod_def, Nat.mod_eq_of_lt hlt]

/-- Parameterized form of `fibPowMod_two_of_even_le` for `j = 2 * t` (`2 ≤ t`) and `i ≤ t`. -/
theorem fibPowMod_two_two_mul_le {t i : ℕ} (ht : 2 ≤ t) (hi : i ≤ t) :
    fibPowMod (2 * t) 2 i = Nat.fib i ^ 2 :=
  fibPowMod_two_of_even_le (by omega) (even_two_mul t) (by omega)

/-- For even `j ≥ 4` and `j / 2 < i < j`, `fibPowMod j 2 i = Nat.fib (j - i) ^ 2`. -/
theorem fibPowMod_two_of_even_gt {j i : ℕ} (hj : 4 ≤ j) (hje : Even j) (hlo : j / 2 < i)
    (hhi : i < j) : fibPowMod j 2 i = Nat.fib (j - i) ^ 2 := by
  obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp hje
  have ht : 2 ≤ t := by omega
  have hit : t < i := by omega
  set α : ℕ := i - t
  have hα_le : α ≤ t := by omega
  have hi_eq : i = t + α := by omega
  have hsub_eq : 2 * t - i = t - α := by omega
  have hlt : Nat.fib (2 * t - i) ^ 2 < Nat.fib (2 * t) := by
    calc
      Nat.fib (2 * t - i) ^ 2 ≤ Nat.fib t ^ 2 :=
        Nat.pow_le_pow_left (Nat.fib_mono (by omega)) 2
      _ < Nat.fib (2 * t) := fib_sq_lt_fib_two_mul ht
  have hmod : Nat.fib (2 * t - i) ^ 2 ≡ Nat.fib i ^ 2 [MOD Nat.fib (2 * t)] := by
    rw [hsub_eq, hi_eq]
    exact (fib_add_sq_modEq_fib_sub_sq ht hα_le).symm
  exact (fibPowMod_eq_iff (by omega)).mpr ⟨hlt, hmod⟩

/-- Parameterized form of `fibPowMod_two_of_even_gt` for `j = 2 * t` (`2 ≤ t`) and
`t < i < 2 * t`. -/
theorem fibPowMod_two_two_mul_gt {t i : ℕ} (ht : 2 ≤ t) (hlo : t < i) (hhi : i < 2 * t) :
    fibPowMod (2 * t) 2 i = Nat.fib (2 * t - i) ^ 2 :=
  fibPowMod_two_of_even_gt (by omega) (even_two_mul t) (by omega) hhi

/-- Combined formula for `fibPowMod j 2 i` across `i < j` when `j ≥ 4` is even. -/
theorem fibPowMod_two_eq_of_even {j i : ℕ} (hj : 4 ≤ j) (hje : Even j) (hi : i < j) :
    fibPowMod j 2 i = if i ≤ j / 2 then Nat.fib i ^ 2 else Nat.fib (j - i) ^ 2 := by
  split_ifs with hle
  · exact fibPowMod_two_of_even_le hj hje hle
  · exact fibPowMod_two_of_even_gt hj hje (by omega) hi

/-- For even `j ≥ 4`, `fibPowMod j 2 (j - 1) = 1`. -/
theorem fibPowMod_two_pred_of_even {j : ℕ} (hj : 4 ≤ j) (hje : Even j) :
    fibPowMod j 2 (j - 1) = 1 := by
  obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp hje
  rw [fibPowMod_two_of_even_gt (by omega) (even_two_mul t) (by omega) (by omega),
    show 2 * t - (2 * t - 1) = 1 by omega]
  decide

private lemma fib_succ_sq_modEq_one_of_even {m : ℕ} (hm : 1 ≤ m) (hme : Even m) :
    Nat.fib (m + 1) ^ 2 ≡ 1 [MOD Nat.fib m] := by
  have hcass := fib_sq_sub_fib_pred_mul_fib_succ (n := m + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hcass
  rw [hme.neg_one_pow] at hcass
  refine (Nat.modEq_iff_dvd.mpr ?_).symm
  exact ⟨(Nat.fib (m + 2) : ℤ), by push_cast; linarith⟩

private lemma periodic_fibPowMod_two_of_even_period {j m : ℕ} (hm : 1 ≤ m) (hme : Even m)
    (hdvd : Nat.fib j ∣ Nat.fib m) : Function.Periodic (fibPowMod j 2) m := by
  intro i
  rw [fibPowMod_def, fibPowMod_def]
  change Nat.fib (i + m) ^ 2 ≡ Nat.fib i ^ 2 [MOD Nat.fib j]
  refine Nat.ModEq.of_dvd hdvd ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp only [zero_add, Nat.fib_zero, zero_pow two_ne_zero]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ two_ne_zero)
  · have hexp : Nat.fib (i + m) = Nat.fib (i - 1) * Nat.fib m + Nat.fib i * Nat.fib (m + 1) :=
      fib_add_eq_pred_mul_add_mul_succ hi_pos m
    have hcong : Nat.fib (i + m) ≡ Nat.fib i * Nat.fib (m + 1) [MOD Nat.fib m] := by
      rw [hexp]
      have h0 : Nat.fib (i - 1) * Nat.fib m ≡ 0 [MOD Nat.fib m] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
      have h1 := h0.add_right (Nat.fib i * Nat.fib (m + 1))
      rwa [zero_add] at h1
    calc
      Nat.fib (i + m) ^ 2 ≡ (Nat.fib i * Nat.fib (m + 1)) ^ 2 [MOD Nat.fib m] := hcong.pow 2
      _ = Nat.fib i ^ 2 * Nat.fib (m + 1) ^ 2 := by ring
      _ ≡ Nat.fib i ^ 2 * 1 [MOD Nat.fib m] :=
          (Nat.ModEq.refl (Nat.fib i ^ 2)).mul (fib_succ_sq_modEq_one_of_even hm hme)
      _ = Nat.fib i ^ 2 := mul_one _

/-- For every even integer `j ≥ 4`, the minimum period of `fibPowMod j 2` equals `j`. -/
theorem fibMinPeriod_two_of_even {j : ℕ} (hj : 4 ≤ j) (hje : Even j) :
    fibMinPeriod j 2 = j := by
  rw [fibMinPeriod_eq_iff (by omega)]
  refine ⟨periodic_fibPowMod_two_of_even_period (by omega) hje dvd_rfl, fun d hd hlt hper ↦ ?_⟩
  have hd0 : fibPowMod j 2 d = 0 := by
    have h0 := hper 0
    rw [zero_add, fibPowMod_zero_index j (by decide)] at h0
    exact h0
  rcases le_or_gt d (j / 2) with hle | hgt
  · rw [fibPowMod_two_of_even_le hj hje hle] at hd0
    have hfib_pos : 0 < Nat.fib d := Nat.fib_pos.mpr hd
    have hsq_pos : 0 < Nat.fib d ^ 2 := pow_pos hfib_pos 2
    omega
  · rw [fibPowMod_two_of_even_gt hj hje hgt hlt] at hd0
    have hfib_pos : 0 < Nat.fib (j - d) := Nat.fib_pos.mpr (by omega)
    have hsq_pos : 0 < Nat.fib (j - d) ^ 2 := pow_pos hfib_pos 2
    omega

/-! ### Normalized square residues and minimum periods for odd `j ≥ 4` -/

/-- For odd `j ≥ 4` and `i ≤ j / 2 + 1`, `fibPowMod j 2 i = Nat.fib i ^ 2`. -/
theorem fibPowMod_two_of_odd_le {j i : ℕ} (hj : 4 ≤ j) (hjo : Odd j) (hi : i ≤ j / 2 + 1) :
    fibPowMod j 2 i = Nat.fib i ^ 2 := by
  obtain ⟨t, rfl⟩ := hjo
  have ht : 2 ≤ t := by omega
  have hit : i ≤ t + 1 := by omega
  have hlt : Nat.fib i ^ 2 < Nat.fib (2 * t + 1) := by
    calc
      Nat.fib i ^ 2 ≤ Nat.fib (t + 1) ^ 2 := Nat.pow_le_pow_left (Nat.fib_mono hit) 2
      _ < Nat.fib (2 * t + 1) := fib_succ_sq_lt_fib_two_mul_add_one ht
  rw [fibPowMod_def, Nat.mod_eq_of_lt hlt]

/-- Parameterized form of `fibPowMod_two_of_odd_le` for `j = 2 * t + 1` (`2 ≤ t`) and
`i ≤ t + 1`. -/
theorem fibPowMod_two_two_mul_add_one_le {t i : ℕ} (ht : 2 ≤ t) (hi : i ≤ t + 1) :
    fibPowMod (2 * t + 1) 2 i = Nat.fib i ^ 2 :=
  fibPowMod_two_of_odd_le (by omega) ⟨t, rfl⟩ (by omega)

/-- For odd `j ≥ 4` and `j / 2 + 2 ≤ i < j`,
`fibPowMod j 2 i = Nat.fib j - Nat.fib (j - i) ^ 2`. -/
theorem fibPowMod_two_of_odd_mid {j i : ℕ} (hj : 4 ≤ j) (hjo : Odd j) (hlo : j / 2 + 2 ≤ i)
    (hhi : i < j) : fibPowMod j 2 i = Nat.fib j - Nat.fib (j - i) ^ 2 := by
  obtain ⟨t, rfl⟩ := hjo
  have ht : 2 ≤ t := by omega
  have hit : t + 2 ≤ i := by omega
  set α : ℕ := i - (t + 1)
  have hα_le : α ≤ t := by omega
  have hi_eq : i = t + 1 + α := by omega
  have hsub_eq : 2 * t + 1 - i = t - α := by omega
  have hsq_lt : Nat.fib (2 * t + 1 - i) ^ 2 < Nat.fib (2 * t + 1) := by
    calc
      Nat.fib (2 * t + 1 - i) ^ 2 ≤ Nat.fib (t + 1) ^ 2 :=
        Nat.pow_le_pow_left (Nat.fib_mono (by omega)) 2
      _ < Nat.fib (2 * t + 1) := fib_succ_sq_lt_fib_two_mul_add_one ht
  have hres_lt : Nat.fib (2 * t + 1) - Nat.fib (2 * t + 1 - i) ^ 2 < Nat.fib (2 * t + 1) := by
    have hpos : 0 < Nat.fib (2 * t + 1 - i) ^ 2 :=
      pow_pos (Nat.fib_pos.mpr (by omega)) 2
    omega
  have hzmod := fib_succ_add_sq_modEq_neg_fib_sub_sq ht hα_le
  rw [← hi_eq, ← hsub_eq] at hzmod
  have hmod : Nat.fib (2 * t + 1) - Nat.fib (2 * t + 1 - i) ^ 2 ≡
      Nat.fib i ^ 2 [MOD Nat.fib (2 * t + 1)] := by
    rw [Nat.modEq_iff_dvd]
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hzmod.symm
    refine ⟨q - 1, ?_⟩
    rw [Nat.cast_sub hsq_lt.le]
    push_cast at hq ⊢
    linarith
  exact (fibPowMod_eq_iff (by omega)).mpr ⟨hres_lt, hmod⟩

/-- Parameterized form of `fibPowMod_two_two_mul_add_one_mid` for `j = 2 * t + 1` (`2 ≤ t`) and
`t + 2 ≤ i < 2 * t + 1`. -/
theorem fibPowMod_two_two_mul_add_one_mid {t i : ℕ} (ht : 2 ≤ t) (hlo : t + 2 ≤ i)
    (hhi : i < 2 * t + 1) :
    fibPowMod (2 * t + 1) 2 i = Nat.fib (2 * t + 1) - Nat.fib (2 * t + 1 - i) ^ 2 :=
  fibPowMod_two_of_odd_mid (by omega) ⟨t, rfl⟩ (by omega) hhi

/-- For odd `j ≥ 4`, `fibPowMod j 2 j = 0`. -/
theorem fibPowMod_two_of_odd_eq {j : ℕ} (hj : 4 ≤ j) (hjo : Odd j) : fibPowMod j 2 j = 0 := by
  obtain ⟨t, rfl⟩ := hjo
  have ht : 2 ≤ t := by omega
  exact (fibPowMod_eq_iff (by omega : 1 ≤ 2 * t + 1)).mpr
    ⟨Nat.fib_pos.mpr (by omega : 1 ≤ 2 * t + 1),
      (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ two_ne_zero)).symm⟩

/-- For odd `j ≥ 4` and `j + 1 ≤ i < 2 * j`, `fibPowMod j 2 i = fibPowMod j 2 (2 * j - i)`. -/
theorem fibPowMod_two_of_odd_refl {j i : ℕ} (hj : 4 ≤ j) (hjo : Odd j) (hlo : j + 1 ≤ i)
    (hhi : i < 2 * j) : fibPowMod j 2 i = fibPowMod j 2 (2 * j - i) := by
  obtain ⟨t, rfl⟩ := hjo
  have ht : 2 ≤ t := by omega
  set α : ℕ := i - (2 * t + 1)
  have hα_pos : 1 ≤ α := by omega
  have hα_lt : α < 2 * t + 1 := by omega
  have hi_eq : i = (2 * t + 1) + α := by omega
  have h2j_sub : 2 * (2 * t + 1) - i = 2 * t + 1 - α := by omega
  have hcat_plus := fib_sq_sub_fib_sub_mul_fib_add (n := (2 * t + 1) + α) (r := α) (by omega)
  have hsub_plus : (2 * t + 1) + α - α = 2 * t + 1 := by omega
  rw [hsub_plus, Odd.neg_one_pow ⟨t, rfl⟩, neg_one_mul] at hcat_plus
  have hmod : Nat.fib i ^ 2 ≡ Nat.fib (2 * (2 * t + 1) - i) ^ 2 [MOD Nat.fib (2 * t + 1)] := by
    rw [h2j_sub, hi_eq, Nat.modEq_iff_dvd]
    rcases le_or_gt α t with hα_le | hα_gt
    · have hcat_minus := fib_sq_sub_fib_sub_mul_fib_add
        (n := 2 * t + 1 - α) (r := α) (by omega)
      have hadd_m : (2 * t + 1 - α) + α = 2 * t + 1 := by omega
      have hodd_m : Odd ((2 * t + 1 - α) - α) := ⟨t - α, by omega⟩
      rw [hadd_m, hodd_m.neg_one_pow, neg_one_mul] at hcat_minus
      refine ⟨(Nat.fib ((2 * t + 1 - α) - α) : ℤ) - (Nat.fib ((2 * t + 1) + α + α) : ℤ), ?_⟩
      push_cast
      linarith
    · have hcat_minus := fib_sq_sub_fib_sub_mul_fib_add
        (n := α) (r := 2 * t + 1 - α) (by omega)
      have hadd_m : α + (2 * t + 1 - α) = 2 * t + 1 := by omega
      have hodd_m : Odd (α - (2 * t + 1 - α)) := ⟨α - (t + 1), by omega⟩
      rw [hadd_m, hodd_m.neg_one_pow, neg_one_mul] at hcat_minus
      refine ⟨(Nat.fib (α - (2 * t + 1 - α)) : ℤ) - (Nat.fib ((2 * t + 1) + α + α) : ℤ), ?_⟩
      push_cast
      linarith
  exact hmod

/-- For odd `j ≥ 4`, `fibPowMod j 2 (j + 1) = Nat.fib j - 1`. -/
theorem fibPowMod_two_succ_of_odd {j : ℕ} (hj : 4 ≤ j) (hjo : Odd j) :
    fibPowMod j 2 (j + 1) = Nat.fib j - 1 := by
  rw [fibPowMod_two_of_odd_refl hj hjo le_rfl (by omega),
    show 2 * j - (j + 1) = j - 1 by omega,
    fibPowMod_two_of_odd_mid hj hjo (by obtain ⟨t, rfl⟩ := hjo; omega) (by omega),
    show j - (j - 1) = 1 by omega]
  simp

/-- For every odd integer `j ≥ 4`, the minimum period of `fibPowMod j 2` equals `2 * j`. -/
theorem fibMinPeriod_two_of_odd {j : ℕ} (hj : 4 ≤ j) (hjo : Odd j) :
    fibMinPeriod j 2 = 2 * j := by
  have hdvd_2j : Nat.fib j ∣ Nat.fib (2 * j) := Nat.fib_dvd j (2 * j) (dvd_mul_left j 2)
  have hper_2j : Function.Periodic (fibPowMod j 2) (2 * j) :=
    periodic_fibPowMod_two_of_even_period (by omega) (even_two_mul j) hdvd_2j
  rw [fibMinPeriod_eq_iff (by omega)]
  refine ⟨hper_2j, fun d hd hlt hper ↦ ?_⟩
  have hd0 : fibPowMod j 2 d = 0 := by
    have h0 := hper 0
    rw [zero_add, fibPowMod_zero_index j (by decide)] at h0
    exact h0
  have hd_lt_j_ne : ∀ m : ℕ, 1 ≤ m → m < j → fibPowMod j 2 m ≠ 0 := by
    intro m hm1 hmj
    rcases le_or_gt m (j / 2 + 1) with hle | hgt
    · rw [fibPowMod_two_of_odd_le hj hjo hle]
      exact Nat.ne_of_gt (pow_pos (Nat.fib_pos.mpr hm1) 2)
    · rw [fibPowMod_two_of_odd_mid hj hjo (by omega) hmj]
      obtain ⟨t, rfl⟩ := hjo
      have ht : 2 ≤ t := by omega
      have hsq_lt : Nat.fib (2 * t + 1 - m) ^ 2 < Nat.fib (2 * t + 1) := by
        calc
          Nat.fib (2 * t + 1 - m) ^ 2 ≤ Nat.fib (t + 1) ^ 2 :=
            Nat.pow_le_pow_left (Nat.fib_mono (by omega)) 2
          _ < Nat.fib (2 * t + 1) := fib_succ_sq_lt_fib_two_mul_add_one ht
      omega
  rcases lt_trichotomy d j with hdj | rfl | hjd
  · exact hd_lt_j_ne d hd hdj hd0
  · have h1 := hper 1
    rw [Nat.add_comm 1 d, fibPowMod_two_succ_of_odd hj hjo,
      fibPowMod_two_of_odd_le hj hjo (by omega)] at h1
    have hfib5 : 5 ≤ Nat.fib d := by
      have hd5 : 5 ≤ d := by obtain ⟨t, rfl⟩ := hjo; omega
      calc
        5 = Nat.fib 5 := by decide
        _ ≤ Nat.fib d := Nat.fib_mono hd5
    simp only [Nat.fib_one, one_pow] at h1
    omega
  · rw [fibPowMod_two_of_odd_refl hj hjo (by omega) hlt] at hd0
    exact hd_lt_j_ne (2 * j - d) (by omega) (by omega) hd0

/-- Parity-split formula for `fibMinPeriod j 2` for all `j ≥ 4`: `j` if `j` is even, and `2 * j`
if `j` is odd. -/
theorem fibMinPeriod_two_of_four_le {j : ℕ} (hj : 4 ≤ j) :
    fibMinPeriod j 2 = if Even j then j else 2 * j := by
  split_ifs with hje
  · exact fibMinPeriod_two_of_even hj hje
  · exact fibMinPeriod_two_of_odd hj (Nat.not_even_iff_odd.mp hje)

/-! ### Explicit worked examples (`j = 6` and `j = 7`) -/

/-- Explicit evaluation of `fibPowMod 6 2` across all `i : ℕ`:
`[0, 1, 1, 4, 1, 1]`. -/
theorem fibPowMod_six_two_eq (i : ℕ) :
    fibPowMod 6 2 i = [0, 1, 1, 4, 1, 1].getD (i % 6) 0 := by
  have hper : Function.Periodic (fibPowMod 6 2) 6 :=
    periodic_fibPowMod_two_of_even_period (by decide) (by decide) dvd_rfl
  have hmod : fibPowMod 6 2 i = fibPowMod 6 2 (i % 6) := by
    have h : fibPowMod 6 2 (i % 6 + (i / 6) * 6) = fibPowMod 6 2 (i % 6) :=
      (hper.nat_mul (i / 6)) (i % 6)
    have hi_div : i % 6 + (i / 6) * 6 = i := by omega
    rwa [hi_div] at h
  rw [hmod]
  set r := i % 6
  have hr : r < 6 := Nat.mod_lt i (by decide)
  interval_cases r <;> decide

/-- Minimum period `fibMinPeriod 6 2 = 6`. -/
theorem fibMinPeriod_six_two : fibMinPeriod 6 2 = 6 :=
  fibMinPeriod_two_of_even (by decide) (by decide)

/-- Explicit evaluation of `fibPowMod 7 2` across all `i : ℕ`:
`[0, 1, 1, 4, 9, 12, 12, 0, 12, 12, 9, 4, 1, 1]`. -/
theorem fibPowMod_seven_two_eq (i : ℕ) :
    fibPowMod 7 2 i = [0, 1, 1, 4, 9, 12, 12, 0, 12, 12, 9, 4, 1, 1].getD (i % 14) 0 := by
  have hper : Function.Periodic (fibPowMod 7 2) 14 :=
    periodic_fibPowMod_two_of_even_period (by decide) (by decide) (by decide)
  have hmod : fibPowMod 7 2 i = fibPowMod 7 2 (i % 14) := by
    have h : fibPowMod 7 2 (i % 14 + (i / 14) * 14) = fibPowMod 7 2 (i % 14) :=
      (hper.nat_mul (i / 14)) (i % 14)
    have hi_div : i % 14 + (i / 14) * 14 = i := by omega
    rwa [hi_div] at h
  rw [hmod]
  set r := i % 14
  have hr : r < 14 := Nat.mod_lt i (by decide)
  interval_cases r <;> decide

/-- Minimum period `fibMinPeriod 7 2 = 14`. -/
theorem fibMinPeriod_seven_two : fibMinPeriod 7 2 = 14 :=
  fibMinPeriod_two_of_odd (by decide) (by decide)

end Papers.arxiv_2204_00234

