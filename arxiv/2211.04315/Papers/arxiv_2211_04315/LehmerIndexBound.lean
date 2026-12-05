module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Buzek, Junaid Hasan, Jason Liu, Michael Naehrig, and Anthony Vigil, "Finding twin smooth
integers by solving Pell equations", arXiv:2211.04315 (v1), https://arxiv.org/abs/2211.04315.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.LehmerSequence.Defs
public import Papers.arxiv_2211_04315.PellSolutions
public import Papers.arxiv_2211_04315.SmoothTwinCorrespondence

import PaperLib.NumberTheory.LehmerSequence.RealPrimitiveDivisor
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic

/-!
# Primitive Divisor Index Bound for Pell Lucas Sequences

This module formalizes the Lehmer-sequence bridge and an unconditional proof (under standard Lean
axioms) of Lehmer's sharp primitive-divisor index bound `n ≤ (q + 1) / 2` for `B`-smooth values
of `U_n(x₁)`, where `q` is the largest prime `≤ B`, supporting Theorem 1 of
Buzek, Hasan, Liu, Naehrig, and Vigil, *Finding twin smooth integers by solving Pell equations*
(`arXiv:2211.04315v1`).

## Main declarations

* `Papers.arxiv_2211_04315.largestPrimeLE`: the largest prime not exceeding `B` (or `0` when
  `B < 2`), with `largestPrimeLE_le`, `prime_largestPrimeLE`, `le_largestPrimeLE`,
  `two_le_largestPrimeLE`, and `three_le_largestPrimeLE`.
* `Papers.arxiv_2211_04315.lehmerSeqInt_two_mul_eq_pellLucasU`: bridge
  `lehmerSeqInt (2 * (x₁ + 1)) 1 (2 * n) = pellLucasU x₁ n`.
* `Papers.arxiv_2211_04315.index_le_largestPrimeLE_add_one_div_two`: unconditional proof via
  real Lehmer pairs, Carmichael's primitive divisor theorem, `p`-adic valuation analysis at
  `p = n`, and elementary modular checks for `2 ≤ n ≤ 6` that if `(pellLucasU x₁ n).natAbs` is
  `B`-smooth (`2 ≤ B`, odd `x₁ ≥ 3`, `n ≥ 1`), then `n ≤ (largestPrimeLE B + 1) / 2`.

## Source correspondence

* `pell-twins.tex`, Section `\label{sec:twins}` (lines 264–270):
  Lehmer's primitive-divisor index bound `n ≤ (q + 1) / 2` for Theorem `\label{thm:lehmer}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_04315

/-! ### Largest Prime Bound and Lehmer-Sequence Bridge -/

/-- The largest prime not exceeding `B` (or `0` when `B < 2`). -/
def largestPrimeLE (B : ℕ) : ℕ :=
  (Nat.primesLE B).sup id

/-- Definitional unfolding of `largestPrimeLE`. -/
theorem largestPrimeLE_def (B : ℕ) :
    largestPrimeLE B = (Nat.primesLE B).sup id := by
  rfl

/-- For every `B : ℕ`, `largestPrimeLE B ≤ B`. -/
theorem largestPrimeLE_le (B : ℕ) : largestPrimeLE B ≤ B :=
  Finset.sup_le fun _ hp ↦ (Nat.mem_primesLE.mp hp).1

/-- For `2 ≤ B`, `largestPrimeLE B` is prime. -/
theorem prime_largestPrimeLE {B : ℕ} (hB : 2 ≤ B) : (largestPrimeLE B).Prime := by
  have hne : (Nat.primesLE B).Nonempty := ⟨2, Nat.mem_primesLE.mpr ⟨hB, Nat.prime_two⟩⟩
  obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup' hne id
  rw [largestPrimeLE_def, ← Finset.sup'_eq_sup hne id, hsup]
  exact (Nat.mem_primesLE.mp hp).2

/-- Every prime `p ≤ B` satisfies `p ≤ largestPrimeLE B`. -/
theorem le_largestPrimeLE {B p : ℕ} (hp : p.Prime) (hpB : p ≤ B) :
    p ≤ largestPrimeLE B :=
  Finset.le_sup (f := id) (Nat.mem_primesLE.mpr ⟨hpB, hp⟩)

/-- For `2 ≤ B`, `2 ≤ largestPrimeLE B`. -/
theorem two_le_largestPrimeLE {B : ℕ} (hB : 2 ≤ B) : 2 ≤ largestPrimeLE B :=
  le_largestPrimeLE Nat.prime_two hB

/-- For `3 ≤ B`, `3 ≤ largestPrimeLE B`. -/
theorem three_le_largestPrimeLE {B : ℕ} (hB : 3 ≤ B) : 3 ≤ largestPrimeLE B :=
  le_largestPrimeLE Nat.prime_three hB

/-- Bridge between the integer Lehmer sequence `lehmerSeqInt (2 * (x₁ + 1)) 1` at even indices
`2 * n` and `pellLucasU x₁ n`. -/
theorem lehmerSeqInt_two_mul_eq_pellLucasU (x₁ : ℤ) (n : ℕ) :
    lehmerSeqInt (2 * (x₁ + 1)) 1 (2 * n) = pellLucasU x₁ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    set c₁ := 2 * (x₁ + 1)
    have hs4 := lehmerSeqInt_add_two_of_even c₁ 1 (even_two_mul (n + 1))
    rw [show 2 * (n + 1) + 2 = 2 * (n + 2) by omega,
      show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at hs4
    have hs3 := lehmerSeqInt_add_two_of_odd c₁ 1 (Even.add_one (even_two_mul n))
    rw [show 2 * n + 1 + 2 = 2 * n + 3 by omega,
      show 2 * n + 1 + 1 = 2 * n + 2 by omega] at hs3
    have hs2 := lehmerSeqInt_add_two_of_even c₁ 1 (even_two_mul n)
    rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega] at hs2
    rw [show 2 * (n + 1) = 2 * n + 2 by omega] at ih1
    rw [pellLucasU_add_two, ← ih1, ← ih0]
    linear_combination hs4 + hs3 + hs2

/-! ### Unconditional Proof of Lehmer's Primitive-Divisor Index Bound -/

private noncomputable def pellLehmerZeta (x₁ : ℤ) : ℂ :=
  (((Real.sqrt ((x₁ : ℝ) + 1) + Real.sqrt ((x₁ : ℝ) - 1)) / Real.sqrt 2 : ℝ) : ℂ)

private noncomputable def pellLehmerEta (x₁ : ℤ) : ℂ :=
  (((Real.sqrt ((x₁ : ℝ) + 1) - Real.sqrt ((x₁ : ℝ) - 1)) / Real.sqrt 2 : ℝ) : ℂ)

private lemma isLehmerPair_pellLehmer {x₁ : ℤ} (hx₁ : 3 ≤ x₁) :
    IsLehmerPair (pellLehmerZeta x₁) (pellLehmerEta x₁) (2 * (x₁ + 1)) 1 := by
  set a : ℝ := Real.sqrt ((x₁ : ℝ) + 1)
  set b : ℝ := Real.sqrt ((x₁ : ℝ) - 1)
  set s2 : ℝ := Real.sqrt 2
  have hx₁_r : (3 : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast hx₁
  have ha_sq : a ^ 2 = (x₁ : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hb_sq : b ^ 2 = (x₁ : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hba : b < a := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hzeta_norm : ‖pellLehmerZeta x₁‖ = (a + b) / s2 := by
    rw [pellLehmerZeta, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have heta_norm : ‖pellLehmerEta x₁‖ = (a - b) / s2 := by
    rw [pellLehmerEta, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (sub_pos.mpr hba) hs2_pos)]
  refine ⟨?_, ?_, by omega, by decide, by simp, ?_, fun {m} hm hpow ↦ ?_⟩
  · have hre : ((a + b) / s2 + (a - b) / s2) ^ 2 = ((2 * (x₁ + 1) : ℤ) : ℝ) := by
      push_cast; field_simp; nlinarith [ha_sq, hs2_sq]
    rw [pellLehmerZeta, pellLehmerEta, ← Complex.ofReal_add, ← Complex.ofReal_pow, hre]
    push_cast; rfl
  · have hre : ((a + b) / s2) * ((a - b) / s2) = 1 := by
      field_simp; nlinarith [ha_sq, hb_sq, hs2_sq]
    rw [pellLehmerZeta, pellLehmerEta, ← Complex.ofReal_mul, hre]
    simp
  · rw [hzeta_norm, heta_norm]
    exact div_le_div_of_nonneg_right (by linarith) hs2_pos.le
  · have hdiv_gt : 1 < ‖pellLehmerZeta x₁ / pellLehmerEta x₁‖ := by
      rw [norm_div, hzeta_norm, heta_norm, one_lt_div (div_pos (sub_pos.mpr hba) hs2_pos)]
      exact div_lt_div_of_pos_right (by linarith) hs2_pos
    have hpow_gt : 1 < ‖(pellLehmerZeta x₁ / pellLehmerEta x₁) ^ m‖ := by
      rw [norm_pow]; exact one_lt_pow₀ hdiv_gt (by omega)
    rw [hpow, norm_one] at hpow_gt
    exact lt_irrefl 1 hpow_gt

private lemma zsqrtd_pow_im (x₁ : ℤ) (n : ℕ) :
    ((⟨x₁, 1⟩ : ℤ√(x₁ ^ 2 - 1)) ^ n).im = pellLucasU x₁ n := by
  set d : ℤ := x₁ ^ 2 - 1
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hα2 : (⟨x₁, 1⟩ : ℤ√d) ^ 2 = ⟨2 * x₁, 0⟩ * ⟨x₁, 1⟩ - 1 := by
      ext <;> simp [sq, d] <;> ring
    have hstep : (⟨x₁, 1⟩ : ℤ√d) ^ (k + 2) =
        ⟨2 * x₁, 0⟩ * (⟨x₁, 1⟩ : ℤ√d) ^ (k + 1) - (⟨x₁, 1⟩ : ℤ√d) ^ k := by
      calc (⟨x₁, 1⟩ : ℤ√d) ^ (k + 2)
          = (⟨x₁, 1⟩ : ℤ√d) ^ k * (⟨x₁, 1⟩ : ℤ√d) ^ 2 := pow_add _ k 2
        _ = (⟨x₁, 1⟩ : ℤ√d) ^ k * (⟨2 * x₁, 0⟩ * ⟨x₁, 1⟩ - 1) := by rw [hα2]
        _ = ⟨2 * x₁, 0⟩ * ((⟨x₁, 1⟩ : ℤ√d) ^ k * ⟨x₁, 1⟩) - (⟨x₁, 1⟩ : ℤ√d) ^ k := by ring
        _ = ⟨2 * x₁, 0⟩ * (⟨x₁, 1⟩ : ℤ√d) ^ (k + 1) - (⟨x₁, 1⟩ : ℤ√d) ^ k := by rw [← pow_succ]
    rw [hstep]
    simp [ih1, ih0]

private lemma zsqrtd_ofInt_pow (d x₁ : ℤ) (a : ℕ) :
    (Zsqrtd.ofInt x₁ : ℤ√d) ^ a = Zsqrtd.ofInt (x₁ ^ a) := by
  induction a with
  | zero => ext <;> simp [Zsqrtd.ofInt]
  | succ a ih => rw [pow_succ, ih]; ext <;> simp [pow_succ]

private lemma zsqrtd_natCast_eq_ofInt (d : ℤ) (c : ℕ) :
    (c : ℤ√d) = Zsqrtd.ofInt (c : ℤ) := by
  induction c with
  | zero => ext <;> simp [Zsqrtd.ofInt]
  | succ c ih => rw [Nat.cast_succ, ih]; ext <;> simp

private lemma zsqrtd_sqrtd_pow (d : ℤ) (j : ℕ) :
    (Zsqrtd.sqrtd : ℤ√d) ^ j =
      if Even j then ⟨d ^ (j / 2), 0⟩ else ⟨0, d ^ (j / 2)⟩ := by
  induction j with
  | zero =>
    ext
    · simp
    · simp
  | succ j ih =>
    rw [pow_succ', ih]
    rcases Nat.even_or_odd j with hj | hj
    · have hj1 : ¬ Even (j + 1) := Nat.not_even_iff_odd.mpr hj.add_one
      have hdiv : (j + 1) / 2 = j / 2 := by obtain ⟨k, rfl⟩ := hj; omega
      simp only [hj, hj1, ↓reduceIte, hdiv]; ext <;> simp
    · have hj1 : Even (j + 1) := hj.add_one
      have hdiv : (j + 1) / 2 = j / 2 + 1 := by obtain ⟨k, rfl⟩ := hj; omega
      simp only [Nat.not_even_iff_odd.mpr hj, hj1, ↓reduceIte, hdiv, pow_succ]
      ext
      · simp; ring
      · simp

private lemma zsqrtd_im_sum {d : ℤ} {ι : Type*} (s : Finset ι) (g : ι → ℤ√d) :
    (∑ i ∈ s, g i).im = ∑ i ∈ s, (g i).im := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

private lemma not_sq_prime_dvd_pellLucasU_prime {x₁ : ℤ} {p : ℕ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hpx : (p : ℤ) ∣ x₁ + 1) :
    ¬ (p : ℤ) ^ 2 ∣ pellLucasU x₁ p := by
  set d : ℤ := x₁ ^ 2 - 1
  let f : ℕ → ℤ := fun j ↦
    if Even j then 0 else (p.choose j : ℤ) * x₁ ^ (p - j) * d ^ (j / 2)
  have hsum_eq : pellLucasU x₁ p = ∑ j ∈ Finset.range (p + 1), f j := by
    rw [← zsqrtd_pow_im x₁ p]
    have hsplit : (⟨x₁, 1⟩ : ℤ√d) = Zsqrtd.sqrtd + Zsqrtd.ofInt x₁ := by
      ext <;> simp [Zsqrtd.ofInt]
    rw [hsplit, add_pow, zsqrtd_im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zsqrtd_sqrtd_pow, zsqrtd_ofInt_pow, zsqrtd_natCast_eq_ofInt]
    rcases Nat.even_or_odd j with hj | hj
    · simp [f, hj, Zsqrtd.ofInt]
    · have hno : ¬ Even j := Nat.not_even_iff_odd.mpr hj
      simp only [f, hno, ↓reduceIte, Zsqrtd.ofInt, Zsqrtd.im_mul, Zsqrtd.re_mul,
        mul_zero, zero_mul, add_zero, zero_add]
      ring
  have hsplit1 : pellLucasU x₁ p =
      (p : ℤ) * x₁ ^ (p - 1) + ∑ j ∈ (Finset.range (p + 1)).erase 1, f j := by
    rw [hsum_eq, ← Finset.add_sum_erase (Finset.range (p + 1)) f
      (Finset.mem_range.mpr (by omega : 1 < p + 1))]
    have hf1 : f 1 = (p : ℤ) * x₁ ^ (p - 1) := by simp [f]
    rw [hf1]
  rcases hpx with ⟨q₁, hq₁⟩
  have hd_dvd : (p : ℤ) ∣ d := ⟨q₁ * (x₁ - 1), by dsimp [d]; linear_combination (x₁ - 1) * hq₁⟩
  have hrest_dvd : (p : ℤ) ^ 2 ∣ ∑ j ∈ (Finset.range (p + 1)).erase 1, f j := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj_ne : j ≠ 1 := Finset.ne_of_mem_erase hj
    have hj_lt : j < p + 1 := Finset.mem_range.mp (Finset.erase_subset _ _ hj)
    by_cases hj_ev : Even j
    · simp [f, hj_ev]
    · have hj_odd : Odd j := Nat.not_even_iff_odd.mp hj_ev
      have hj_ge3 : 3 ≤ j := by obtain ⟨k, rfl⟩ := hj_odd; omega
      by_cases hjp : j = p
      · have hp2_d : (p : ℤ) ^ 2 ∣ d ^ (j / 2) :=
          (pow_dvd_pow_of_dvd hd_dvd 2).trans (pow_dvd_pow d (by omega : 2 ≤ j / 2))
        simp only [f, hj_ev, ↓reduceIte]
        exact dvd_mul_of_dvd_right hp2_d _
      · have hchoose : (p : ℤ) ∣ (p.choose j : ℤ) :=
          Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) (by omega))
        have hd_pow : (p : ℤ) ∣ d ^ (j / 2) := dvd_trans hd_dvd (dvd_pow_self d (by omega))
        simp only [f, hj_ev, ↓reduceIte, sq]
        exact mul_dvd_mul (dvd_mul_of_dvd_left hchoose _) hd_pow
  intro hp2_dvd
  have hp2_first : (p : ℤ) ^ 2 ∣ (p : ℤ) * x₁ ^ (p - 1) :=
    (dvd_add_left hrest_dvd).mp (hsplit1 ▸ hp2_dvd)
  have hp_pow : (p : ℤ) ∣ x₁ ^ (p - 1) := by
    rw [sq] at hp2_first
    exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero)).mp hp2_first
  have hp_x1 : (p : ℤ) ∣ x₁ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hp_pow
  have hp_one : (p : ℤ) ∣ 1 := by
    have hpx' : (p : ℤ) ∣ x₁ + 1 := ⟨q₁, hq₁⟩
    have h := dvd_sub hpx' hp_x1
    rwa [add_sub_cancel_left] at h
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hp_one))

private lemma not_dvd_quad_of_zmod {q : ℕ} (a b c x : ℤ)
    (hz : ∀ r : ZMod q, (a : ZMod q) * r ^ 2 + (b : ZMod q) * r + (c : ZMod q) ≠ 0) :
    ¬ (q : ℤ) ∣ a * x ^ 2 + b * x + c := by
  intro hdvd
  have h0 : ((a * x ^ 2 + b * x + c : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
  push_cast at h0
  exact hz (x : ZMod q) h0

private lemma not_prime_dvd_div_gcd {M q : ℕ} (hq2 : ¬ q ^ 2 ∣ M) :
    ¬ q ∣ M / Nat.gcd M q := by
  intro hqm
  by_cases hqM : q ∣ M
  · have hgcd : Nat.gcd M q = q := Nat.gcd_eq_right hqM
    obtain ⟨k, hk⟩ := hqm
    have hMk : M = q ^ 2 * k := by
      calc M = q * (M / q) := (Nat.mul_div_cancel' hqM).symm
        _ = q * (M / Nat.gcd M q) := by rw [hgcd]
        _ = q ^ 2 * k := by rw [hk]; ring
    exact hq2 ⟨k, hMk⟩
  · exact hqM (dvd_trans hqm (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left M q)))

private lemma exists_prime_ge_five {m : ℕ} (hm : 1 < m) (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 5 ≤ p := by
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  refine ⟨p, hp, hpm, ?_⟩
  by_contra! hlt
  have hp2 := hp.two_le
  rcases eq_or_ne p 2 with rfl | _; · exact h2 hpm
  rcases eq_or_ne p 3 with rfl | _; · exact h3 hpm
  obtain rfl : p = 4 := by omega
  exact absurd hp (by decide)

private lemma exists_prime_ge_eleven_div_gcd {M q : ℕ} (hq : 1 < q) (hM : 2 * q ≤ M)
    (h2 : ¬ 2 ∣ M) (h3 : q = 3 ∨ ¬ 3 ∣ M) (h5 : q = 5 ∨ ¬ 5 ∣ M) (h7 : ¬ 7 ∣ M)
    (hq2 : ¬ q ^ 2 ∣ M) :
    ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ 11 ≤ p := by
  set m := M / Nat.gcd M q
  have hgcd_le : Nat.gcd M q ≤ q := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right M q)
  have hm_ge : 2 ≤ m :=
    (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_right M (by omega))).mpr (by nlinarith)
  have hm_dvd : m ∣ M := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left M q)
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  refine ⟨p, hp, dvd_trans hpm hm_dvd, ?_⟩
  by_contra! hlt
  have hpm_M : p ∣ M := dvd_trans hpm hm_dvd
  rcases eq_or_ne p 2 with rfl | _; · exact h2 hpm_M
  rcases eq_or_ne p 3 with rfl | _
  · rcases h3 with rfl | h3'; exacts [not_prime_dvd_div_gcd hq2 hpm, h3' hpm_M]
  rcases eq_or_ne p 5 with rfl | _
  · rcases h5 with rfl | h5'; exacts [not_prime_dvd_div_gcd hq2 hpm, h5' hpm_M]
  rcases eq_or_ne p 7 with rfl | _; · exact h7 hpm_M
  have hp2 := hp.two_le
  have hcomp : p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
  rcases hcomp with rfl | rfl | rfl | rfl | rfl <;> exact absurd hp (by decide)

private lemma exists_prime_dvd_pellLucasU_small {x₁ : ℤ} {n : ℕ}
    (hx₁ : 3 ≤ x₁) (hx₁_odd : Odd x₁) (hn2 : 2 ≤ n) (hn6 : n ≤ 6) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (pellLucasU x₁ n).natAbs ∧ n ≤ (p + 1) / 2 := by
  set x : ℕ := x₁.natAbs
  have hx_eq : (x : ℤ) = x₁ := Int.natAbs_of_nonneg (by omega)
  have hx3 : 3 ≤ x := by omega
  interval_cases n
  · obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
    have hp_odd : p ≠ 2 := by
      rintro rfl
      have h2x1 : (2 : ℤ) ∣ x₁ := hx_eq ▸ Int.natCast_dvd_natCast.mpr hpx
      rcases hx₁_odd with ⟨k, hk⟩
      omega
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hdiv : p ∣ (pellLucasU x₁ 2).natAbs := by
      rw [pellLucasU_two, ← hx_eq, mul_comm, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_of_dvd_left hpx 2
    exact ⟨p, hp, hdiv, by omega⟩
  · set a := 2 * x - 1
    set b := 2 * x + 1
    have ha_z : (a : ℤ) = 2 * x₁ - 1 := by
      rw [Int.ofNat_sub (by omega : 1 ≤ 2 * x)]; push_cast; rw [hx_eq]
    have hb_z : (b : ℤ) = 2 * x₁ + 1 := by push_cast [b]; rw [hx_eq]
    have hprod : (pellLucasU x₁ 3).natAbs = a * b := by
      rw [pellLucasU_three, ← ha_z, ← hb_z, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    by_cases h3a : 3 ∣ a
    · obtain ⟨p, hp, hpb, hp5⟩ := exists_prime_ge_five (by omega : 1 < b) (by omega) (by omega)
      exact ⟨p, hp, hprod ▸ dvd_mul_of_dvd_right hpb a, by omega⟩
    · obtain ⟨p, hp, hpa, hp5⟩ := exists_prime_ge_five (by omega : 1 < a) (by omega) h3a
      exact ⟨p, hp, hprod ▸ dvd_mul_of_dvd_left hpa b, by omega⟩
  · have hx_sq : 9 ≤ x ^ 2 := by nlinarith
    set M := 2 * x ^ 2 - 1
    have hM_z : (M : ℤ) = 2 * x₁ ^ 2 + 0 * x₁ + (-1) := by
      rw [Int.ofNat_sub (by omega : 1 ≤ 2 * x ^ 2)]; push_cast; rw [hx_eq]; ring
    have h2 : ¬ 2 ∣ M := by omega
    have h3 : ¬ 3 ∣ M := fun h ↦ not_dvd_quad_of_zmod 2 0 (-1) x₁
      (by decide : ∀ r : ZMod 3, _) (hM_z ▸ Int.natCast_dvd_natCast.mpr h)
    have h5 : ¬ 5 ∣ M := fun h ↦ not_dvd_quad_of_zmod 2 0 (-1) x₁
      (by decide : ∀ r : ZMod 5, _) (hM_z ▸ Int.natCast_dvd_natCast.mpr h)
    obtain ⟨p, hp, hpM⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
    have hp7 : 7 ≤ p := by
      by_contra! hlt
      have hp2 := hp.two_le
      have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact h2 hpM
      · exact h3 hpM
      · exact absurd hp (by decide)
      · exact h5 hpM
      · exact absurd hp (by decide)
    have hdiv : p ∣ (pellLucasU x₁ 4).natAbs := by
      have hM_sub : (M : ℤ) = 2 * x₁ ^ 2 - 1 := by linear_combination hM_z
      rw [pellLucasU_four, ← hM_sub, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_of_dvd_right hpM _
    exact ⟨p, hp, hdiv, by omega⟩
  · have hx_sq : 2 * x + 29 ≤ 4 * x ^ 2 := by nlinarith
    set A := 4 * x ^ 2 - 2 * x - 1
    have hA_z : (A : ℤ) = 4 * x₁ ^ 2 + (-2) * x₁ + (-1) := by
      rw [Int.ofNat_sub (by omega : 1 ≤ 4 * x ^ 2 - 2 * x),
        Int.ofNat_sub (by omega : 2 * x ≤ 4 * x ^ 2)]
      push_cast; rw [hx_eq]; ring
    obtain ⟨p, hp, hpA, hp11⟩ := exists_prime_ge_eleven_div_gcd (q := 5) (by decide) (by omega)
      (by omega) (Or.inr fun h ↦ not_dvd_quad_of_zmod 4 (-2) (-1) x₁
        (by decide : ∀ r : ZMod 3, _) (hA_z ▸ Int.natCast_dvd_natCast.mpr h))
      (Or.inl rfl)
      (fun h ↦ not_dvd_quad_of_zmod 4 (-2) (-1) x₁
        (by decide : ∀ r : ZMod 7, _) (hA_z ▸ Int.natCast_dvd_natCast.mpr h))
      (fun h ↦ not_dvd_quad_of_zmod 4 (-2) (-1) x₁
        (by decide : ∀ r : ZMod 25, _) (hA_z ▸ Int.natCast_dvd_natCast.mpr h))
    have hdiv : p ∣ (pellLucasU x₁ 5).natAbs := by
      have hA_sub : (A : ℤ) = 4 * x₁ ^ 2 - 2 * x₁ - 1 := by linear_combination hA_z
      rw [pellLucasU_five, ← hA_sub, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_of_dvd_left hpA _
    exact ⟨p, hp, hdiv, by omega⟩
  · have hx_sq : 36 ≤ 4 * x ^ 2 := by nlinarith
    set C := 4 * x ^ 2 - 3
    have hC_z : (C : ℤ) = 4 * x₁ ^ 2 + 0 * x₁ + (-3) := by
      rw [Int.ofNat_sub (by omega : 3 ≤ 4 * x ^ 2)]; push_cast; rw [hx_eq]; ring
    obtain ⟨p, hp, hpC, hp11⟩ := exists_prime_ge_eleven_div_gcd (q := 3) (by decide) (by omega)
      (by omega) (Or.inl rfl)
      (Or.inr fun h ↦ not_dvd_quad_of_zmod 4 0 (-3) x₁
        (by decide : ∀ r : ZMod 5, _) (hC_z ▸ Int.natCast_dvd_natCast.mpr h))
      (fun h ↦ not_dvd_quad_of_zmod 4 0 (-3) x₁
        (by decide : ∀ r : ZMod 7, _) (hC_z ▸ Int.natCast_dvd_natCast.mpr h))
      (fun h ↦ not_dvd_quad_of_zmod 4 0 (-3) x₁
        (by decide : ∀ r : ZMod 9, _) (hC_z ▸ Int.natCast_dvd_natCast.mpr h))
    have hdiv : p ∣ (pellLucasU x₁ 6).natAbs := by
      have hC_sub : (C : ℤ) = 4 * x₁ ^ 2 - 3 := by linear_combination hC_z
      rw [pellLucasU_six, ← hC_sub, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_of_dvd_right hpC _
    exact ⟨p, hp, hdiv, by omega⟩

private lemma maxPrimeFac_two_mul_prime_div_gcd_three {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (2 * p / Nat.gcd (2 * p) 3).maxPrimeFac = p := by
  have hcop3 : Nat.Coprime (2 * p) 3 :=
    Nat.Coprime.mul_left (by decide)
      (hp.coprime_iff_not_dvd.mpr fun h3 ↦ by
        have := (Nat.dvd_prime Nat.prime_three).mp h3
        omega)
  rw [hcop3.gcd_eq_one, Nat.div_one]
  refine le_antisymm ((Nat.maxPrimeFac_le_iff (by omega)).mpr fun q hq hq2p ↦ ?_)
    (Nat.le_maxPrimeFac (by omega) hp (dvd_mul_left p 2))
  rcases hq.dvd_mul.mp hq2p with hq2 | hqp
  · exact (Nat.le_of_dvd (by decide) hq2).trans (by omega)
  · exact Nat.le_of_dvd hp.pos hqp

private lemma two_mul_le_add_one_of_rank_eq {x₁ : ℤ} (hx₁ : 3 ≤ x₁) {n r : ℕ}
    (hn : 7 ≤ n) (hr : r.Prime) (hrank : lehmerRank (2 * (x₁ + 1)) 1 r = 2 * n)
    (hne : r ≠ n) :
    2 * n ≤ r + 1 := by
  have hLP : IsLehmerPair (pellLehmerZeta x₁) (pellLehmerEta x₁) (2 * (x₁ + 1)) 1 :=
    isLehmerPair_pellLehmer hx₁
  have hr_odd : r ≠ 2 := by
    rintro rfl
    have h2le4 := IsLehmerPair.lehmerRank_two_le_four (c₁ := 2 * (x₁ + 1)) (c₂ := 1)
      (pellLehmerZeta x₁) (pellLehmerEta x₁) (Nat.coprime_one_right 2)
    omega
  rcases IsLehmerPair.lehmerRank_odd_prime_cases (c₁ := 2 * (x₁ + 1)) (c₂ := 1)
      (pellLehmerZeta x₁) (pellLehmerEta x₁) hr hr_odd (Nat.coprime_one_right r) with
      h | h | h | h
  · exfalso
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have := (Nat.dvd_prime hr).mp ⟨k, (two_mul k).symm⟩; omega
    · rw [hrank] at h; omega
  · rw [hrank] at h; omega
  · rw [hrank] at h; have := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) h; omega
  · rw [hrank] at h; have := Nat.le_of_dvd (Nat.succ_pos r) h; omega

/-- Sharp Lehmer index bound: for `2 ≤ B`, odd `x₁ ≥ 3`, and `n ≥ 1`, if `(pellLucasU x₁ n).natAbs`
is `B`-smooth, then `n ≤ (largestPrimeLE B + 1) / 2`. -/
theorem index_le_largestPrimeLE_add_one_div_two {B n : ℕ} {x₁ : ℤ}
    (hB : 2 ≤ B) (hx₁ : 3 ≤ x₁) (hx₁_odd : Odd x₁) (hn : 1 ≤ n)
    (hsm : IsSmoothNat B (pellLucasU x₁ n).natAbs) :
    n ≤ (largestPrimeLE B + 1) / 2 := by
  set q := largestPrimeLE B
  have hq2 : 2 ≤ q := two_le_largestPrimeLE hB
  by_cases hn1 : n = 1
  · subst hn1; omega
  · by_cases hn6 : n ≤ 6
    · obtain ⟨p, hp, hpn, hle⟩ := exists_prime_dvd_pellLucasU_small hx₁ hx₁_odd (by omega) hn6
      have hpB : p ≤ B := (isSmoothNat_iff_pos_and_prime_le.mp hsm).2 p hp hpn
      have hpq : p ≤ q := le_largestPrimeLE hp hpB
      omega
    · have hn7 : 7 ≤ n := by omega
      set c₁ : ℤ := 2 * (x₁ + 1)
      have hLP : IsLehmerPair (pellLehmerZeta x₁) (pellLehmerEta x₁) c₁ 1 :=
        isLehmerPair_pellLehmer hx₁
      have hc₁_pos : 0 < c₁ := by omega
      have hdisc_pos : 0 < c₁ - 4 * 1 := by omega
      obtain ⟨p, hp, hrank⟩ := IsLehmerPair.exists_prime_lehmerRank_eq_of_real
        (ζ := pellLehmerZeta x₁) (η := pellLehmerEta x₁) hc₁_pos hdisc_pos (k := 2 * n) (by omega)
      have hp_dvd_u : (p : ℤ) ∣ lehmerSeqInt c₁ 1 (2 * n) :=
        hrank ▸ dvd_lehmerSeqInt_lehmerRank c₁ hp.one_lt.le (Nat.coprime_one_right p)
      rw [lehmerSeqInt_two_mul_eq_pellLucasU] at hp_dvd_u
      have hpB : p ≤ B := (isSmoothNat_iff_pos_and_prime_le.mp hsm).2 p hp
        (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hp_dvd_u))
      have hpq : p ≤ q := le_largestPrimeLE hp hpB
      by_cases hpn : p = n
      · subst hpn
        have hp_odd : p ≠ 2 := by omega
        have hp_dvd_c1 : (p : ℤ) ∣ c₁ := by
          by_contra hnc1
          have hndisc : ¬ (p : ℤ) ∣ c₁ - 4 * 1 := fun hdisc ↦ by
            have hr_self := IsLehmerPair.lehmerRank_eq_self_of_dvd_disc (c₁ := c₁) (c₂ := 1)
              (pellLehmerZeta x₁) (pellLehmerEta x₁) hp hp_odd (Nat.coprime_one_right p) hdisc
            omega
          rcases IsLehmerPair.lehmerRank_dvd_sub_one_or_add_one (c₁ := c₁) (c₂ := 1)
              (pellLehmerZeta x₁) (pellLehmerEta x₁) hp hp_odd
              (Nat.coprime_one_right p) hndisc hnc1 with hdvd1 | hdvd2
          · have := Nat.le_of_dvd (by omega) hdvd1; omega
          · have := Nat.le_of_dvd (by omega) hdvd2; omega
        have hpx1 : (p : ℤ) ∣ x₁ + 1 := by
          have hc1_eq : c₁ = 2 * (x₁ + 1) := rfl
          rw [hc1_eq] at hp_dvd_c1
          exact (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hp_dvd_c1 |>.resolve_left fun h2 ↦
            hp_odd ((Nat.dvd_prime Nat.prime_two).mp
              (Int.natCast_dvd_natCast.mp (by simpa using h2)) |>.resolve_left hp.ne_one)
        set piPart := lehmerIntrinsicPart c₁ 1 (2 * p)
        have hmax_eq : (2 * p / Nat.gcd (2 * p) 3).maxPrimeFac = p :=
          maxPrimeFac_two_mul_prime_div_gcd_three hp hn7
        have hext_eq : lehmerExtrinsicFactor c₁ 1 (2 * p) = 1 := by
          rcases IsLehmerPair.lehmerExtrinsicFactor_eq_one_or_maxPrimeFac (c₁ := c₁) (c₂ := 1)
              (pellLehmerZeta x₁) (pellLehmerEta x₁) (k := 2 * p) (by omega) with h1 | hQ
          · exact h1
          · exfalso
            have hfac := IsLehmerPair.factorization_lehmerExtrinsicFactor (c₁ := c₁) (c₂ := 1)
              (pellLehmerZeta x₁) (pellLehmerEta x₁) (k := 2 * p) (p := p) (by omega) hp
            rw [ite_eq_left_iff.mpr fun hne ↦ absurd hrank hne, hQ, hmax_eq,
              hp.factorization_self] at hfac
            omega
        have hmul := IsLehmerPair.natAbs_lehmerCyclotomicInt_eq_mul_lehmerIntrinsicPart
          (c₁ := c₁) (c₂ := 1) (pellLehmerZeta x₁) (pellLehmerEta x₁) (2 * p)
        rw [hext_eq, one_mul] at hmul
        have hlt_pi : p < piPart := by
          have hlt := IsLehmerPair.maxPrimeFac_lt_natAbs_lehmerCyclotomicInt_of_real
            (ζ := pellLehmerZeta x₁) (η := pellLehmerEta x₁) hc₁_pos hdisc_pos (k := 2 * p)
            (by omega)
          rwa [hmax_eq, hmul] at hlt
        by_cases hex : ∃ r : ℕ, r.Prime ∧ r ∣ piPart ∧ r ≠ p
        · obtain ⟨r, hr_prime, hr_pi, hrp⟩ := hex
          have hpi_pos : 0 < piPart := lehmerIntrinsicPart_pos c₁ 1 (2 * p)
          have hfac_pos : 0 < piPart.factorization r :=
            hr_prime.factorization_pos_of_dvd (by omega) hr_pi
          rw [IsLehmerPair.factorization_lehmerIntrinsicPart (c₁ := c₁) (c₂ := 1)
            (pellLehmerZeta x₁) (pellLehmerEta x₁) (k := 2 * p) (p := r) (by omega)
            hr_prime] at hfac_pos
          have hrank_r : lehmerRank c₁ 1 r = 2 * p := by
            by_contra hne; simp [hne] at hfac_pos
          have hr_dvd_u : (r : ℤ) ∣ lehmerSeqInt c₁ 1 (2 * p) :=
            hrank_r ▸ dvd_lehmerSeqInt_lehmerRank c₁ hr_prime.one_lt.le (Nat.coprime_one_right r)
          rw [lehmerSeqInt_two_mul_eq_pellLucasU] at hr_dvd_u
          have hrq : r ≤ q := le_largestPrimeLE hr_prime
            ((isSmoothNat_iff_pos_and_prime_le.mp hsm).2 r hr_prime
              (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hr_dvd_u)))
          have hle := two_mul_le_add_one_of_rank_eq hx₁ hn7 hr_prime hrank_r hrp
          omega
        · exfalso
          have honly : ∀ r : ℕ, r.Prime → r ∣ piPart → r = p := fun r hr hr_pi ↦
            by_contra fun hrp ↦ hex ⟨r, hr, hr_pi, hrp⟩
          obtain ⟨r₀, hr₀, hr₀_pi⟩ := Nat.exists_prime_and_dvd (by omega : piPart ≠ 1)
          have hr₀_eq : r₀ = p := honly r₀ hr₀ hr₀_pi
          obtain ⟨k, hk⟩ := hr₀_pi
          have hk1 : 1 < k := by nlinarith
          obtain ⟨r₁, hr₁, hr₁k⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
          have hr₁_eq : r₁ = p := honly r₁ hr₁ (dvd_trans hr₁k ⟨r₀, by rw [hk, mul_comm]⟩)
          have hp2_pi : p ^ 2 ∣ piPart := by
            obtain ⟨m, hm⟩ := hr₁k
            exact ⟨m, by rw [hk, hm, hr₀_eq, hr₁_eq]; ring⟩
          have hpi_ne : piPart ≠ 0 := Nat.ne_of_gt (lehmerIntrinsicPart_pos c₁ 1 (2 * p))
          have hle_fac : (p ^ 2).factorization p ≤ piPart.factorization p :=
            (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hpi_ne).mpr hp2_pi p
          rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            hp.factorization_self, mul_one,
            IsLehmerPair.factorization_lehmerIntrinsicPart (c₁ := c₁) (c₂ := 1)
              (pellLehmerZeta x₁) (pellLehmerEta x₁) (k := 2 * p) (p := p) (by omega) hp,
            ite_eq_left_iff.mpr fun hne ↦ absurd hrank hne,
            lehmerEntryVal_def, hrank, lehmerSeqInt_two_mul_eq_pellLucasU] at hle_fac
          have : Fact p.Prime := ⟨hp⟩
          have hp2_u : (p : ℤ) ^ 2 ∣ pellLucasU x₁ p := by
            simpa using (padicValInt_dvd_iff 2 (pellLucasU x₁ p)).mpr (Or.inr hle_fac)
          exact not_sq_prime_dvd_pellLucasU_prime hp hn7 hpx1 hp2_u
      · have hle := two_mul_le_add_one_of_rank_eq hx₁ hn7 hp hrank hpn
        omega

end Papers.arxiv_2211_04315
