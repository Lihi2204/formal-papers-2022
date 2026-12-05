module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghavendra N. Bhat, "Sequences, Series and Uniform distribution of Square-Prime numbers",
arXiv:2210.04622, https://arxiv.org/abs/2210.04622. Original paper copyright (c) 2022
Raghavendra N. Bhat, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Papers.arxiv_2210_04622.Counting

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Hurwitz Zeta Sum and Coprime-to-10 Prime-Counting Limits (Section 1)

This module provides the Hurwitz zeta evaluation, prime-counting limits in arithmetic progressions
modulo `10`, and dominated-convergence summation helpers (verified under standard Lean axioms)
underlying the last-digit-1 Square-Prime distribution results in
`Papers.arxiv_2210_04622.LastDigit`.

## Main declarations

- `hurwitzZeta_ten_units_sum_re`: exact evaluation
  $\mathrm{Re}\bigl(\zeta(2, 1/10) + \zeta(2, 9/10) + \zeta(2, 3/10) + \zeta(2, 7/10)\bigr)
    = 12\pi^2$.
- `tendsto_primeCounting_div_div_log`, `tendsto_primesCongruent_card_div`,
  `tendsto_div_log_scaled`: asymptotic prime-counting limits and log-scaling limits.
- `tendsto_coprime10_sum_div`: dominated-convergence limit for coprime-to-10 divisor sums
  $\sum_{2 \le a \le \sqrt{x/2},\ \gcd(a,10)=1} g(a, x) / (x / \log x)$.

## Source correspondence

- `main.tex` (arXiv:2210.04622), Section 1.

## Formalization Notes

None in this module (see `Papers.arxiv_2210_04622.LastDigit` for the Section 1 constant
discrepancy).
-/

public section

open Asymptotics Filter Finset
open scoped Topology NumberField

namespace Papers.arxiv_2210_04622

/-! ### 1. Hurwitz Zeta Evaluation at Primitive Residues Modulo 10 -/

private lemma hurwitzZeta_re_eq_tsum {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) 2).re =
      ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + a) ^ 2 := by
  have hs := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := a) ⟨ha0.le, ha1⟩
    (s := (2 : ℂ)) (by norm_num)
  have hre : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + a) ^ 2)
      (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) 2).re := by
    have hcomp := Complex.reCLM.hasSum hs
    refine hcomp.congr_fun fun n ↦ ?_
    change (1 : ℝ) / ((n : ℝ) + a) ^ 2 = ((1 : ℂ) / ((n : ℂ) + (a : ℂ)) ^ (2 : ℂ)).re
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
      ← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_pow,
      ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  exact hre.tsum_eq.symm

private lemma tsum_one_div_ten_add_eq (r : ℕ) (hr0 : 0 < r) (hr10 : r ≤ 10) :
    (HurwitzZeta.hurwitzZeta (((r : ℝ) / 10 : ℝ) : UnitAddCircle) 2).re =
      100 * ∑' n : ℕ, (1 : ℝ) / (10 * (n : ℝ) + (r : ℝ)) ^ 2 := by
  have ha0 : (0 : ℝ) < (r : ℝ) / 10 := by positivity
  have ha1 : (r : ℝ) / 10 ≤ 1 := by
    rw [div_le_one (by norm_num)]; exact_mod_cast hr10
  rw [hurwitzZeta_re_eq_tsum ha0 ha1, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hne : (10 : ℝ) * (n : ℝ) + (r : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private lemma summable_coprime_ten_sq :
    Summable (fun m : ℕ ↦ if Nat.Coprime m 10 then (1 : ℝ) / (m : ℝ) ^ 2 else 0) :=
  hasSum_zeta_two.summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])

private lemma tsum_coprime_ten_sq :
    (∑' m : ℕ, if Nat.Coprime m 10 then (1 : ℝ) / (m : ℝ) ^ 2 else 0) =
      3 * Real.pi ^ 2 / 25 := by
  classical
  have hs1 := hasSum_zeta_two.summable
  have hs2 : Summable (fun m : ℕ ↦ if 2 ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) :=
    hs1.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hs5 : Summable (fun m : ℕ ↦ if 5 ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) :=
    hs1.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hs10 : Summable (fun m : ℕ ↦ if 10 ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) :=
    hs1.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hind : (fun m : ℕ ↦ if Nat.Coprime m 10 then (1 : ℝ) / (m : ℝ) ^ 2 else 0) =
      fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2 - (if 2 ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) -
        (if 5 ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) +
        (if 10 ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) := by
    funext m
    have hcop : Nat.Coprime m 10 ↔ ¬ 2 ∣ m ∧ ¬ 5 ∣ m := by
      have h10 : (10 : ℕ) = 2 * 5 := by norm_num
      rw [h10, Nat.coprime_mul_iff_right]
      exact and_congr
        (Nat.coprime_comm.trans (Nat.Prime.coprime_iff_not_dvd Nat.prime_two))
        (Nat.coprime_comm.trans (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)))
    have hd10 : 10 ∣ m ↔ 2 ∣ m ∧ 5 ∣ m :=
      ⟨fun h ↦ ⟨dvd_trans (by decide : 2 ∣ 10) h, dvd_trans (by decide : 5 ∣ 10) h⟩,
        fun ⟨h2, h5⟩ ↦ Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 5) h2 h5⟩
    by_cases h2 : 2 ∣ m <;> by_cases h5 : 5 ∣ m
    · have h10 : 10 ∣ m := hd10.mpr ⟨h2, h5⟩
      have hnc : ¬ Nat.Coprime m 10 := fun h ↦ (hcop.mp h).1 h2
      simp [h2, h5, h10, hnc]
    · have h10 : ¬ 10 ∣ m := fun h ↦ h5 (hd10.mp h).2
      have hnc : ¬ Nat.Coprime m 10 := fun h ↦ (hcop.mp h).1 h2
      simp [h2, h5, h10, hnc]
    · have h10 : ¬ 10 ∣ m := fun h ↦ h2 (hd10.mp h).1
      have hnc : ¬ Nat.Coprime m 10 := fun h ↦ (hcop.mp h).2 h5
      simp [h2, h5, h10, hnc]
    · have h10 : ¬ 10 ∣ m := fun h ↦ h2 (hd10.mp h).1
      have hc : Nat.Coprime m 10 := hcop.mpr ⟨h2, h5⟩
      simp [h2, h5, h10, hc]
  have hmul_sum : ∀ d : ℕ, 0 < d →
      (∑' m : ℕ, if d ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) =
        (1 / (d : ℝ) ^ 2) * (Real.pi ^ 2 / 6) := by
    intro d hd
    have hinj : Function.Injective (fun k : ℕ ↦ d * k) :=
      fun a b h ↦ mul_left_cancel₀ hd.ne' h
    have hts : (∑' m : ℕ, if d ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) =
        ∑' k : ℕ, (1 : ℝ) / ((d * k : ℕ) : ℝ) ^ 2 := by
      rw [← hinj.tsum_eq (f := fun m : ℕ ↦ if d ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) ?_]
      · exact tsum_congr fun k ↦ by simp [dvd_mul_right]
      · intro m hm
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hm
        rcases hm.1 with ⟨k, rfl⟩
        exact ⟨k, rfl⟩
    rw [hts]
    have hscale : (fun k : ℕ ↦ (1 : ℝ) / ((d * k : ℕ) : ℝ) ^ 2) =
        fun k : ℕ ↦ (1 / (d : ℝ) ^ 2) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
      funext k; push_cast; ring
    rw [hscale, tsum_mul_left, hasSum_zeta_two.tsum_eq]
  rw [hind, ((hs1.sub hs2).sub hs5).tsum_add hs10, (hs1.sub hs2).tsum_sub hs5,
    hs1.tsum_sub hs2, hasSum_zeta_two.tsum_eq, hmul_sum 2 (by decide),
    hmul_sum 5 (by decide), hmul_sum 10 (by decide)]
  push_cast
  ring

private lemma tsum_mod_ten_eq_coprime_ten :
    (∑' n : ℕ, (1 : ℝ) / (10 * (n : ℝ) + 1) ^ 2) +
    (∑' n : ℕ, (1 : ℝ) / (10 * (n : ℝ) + 9) ^ 2) +
    (∑' n : ℕ, (1 : ℝ) / (10 * (n : ℝ) + 3) ^ 2) +
    (∑' n : ℕ, (1 : ℝ) / (10 * (n : ℝ) + 7) ^ 2) =
      ∑' m : ℕ, if Nat.Coprime m 10 then (1 : ℝ) / (m : ℝ) ^ 2 else 0 := by
  have hs_r : ∀ r : ℕ,
      Summable (fun m : ℕ ↦ if m % 10 = r then (1 : ℝ) / (m : ℝ) ^ 2 else 0) := fun r ↦
    hasSum_zeta_two.summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hts_r : ∀ r : ℕ, r < 10 →
      (∑' n : ℕ, (1 : ℝ) / (10 * (n : ℝ) + (r : ℝ)) ^ 2) =
        ∑' m : ℕ, if m % 10 = r then (1 : ℝ) / (m : ℝ) ^ 2 else 0 := by
    intro r hr
    have hinj : Function.Injective (fun n : ℕ ↦ 10 * n + r) := fun a b h ↦ by
      dsimp only at h
      omega
    rw [← hinj.tsum_eq (f := fun m : ℕ ↦ if m % 10 = r then (1 : ℝ) / (m : ℝ) ^ 2 else 0) ?_]
    · refine tsum_congr fun n ↦ ?_
      have hmod : (10 * n + r) % 10 = r := by omega
      simp only [hmod, ite_true]
      push_cast; rfl
    · intro m hm
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hm
      exact ⟨m / 10, by dsimp only; omega⟩
  have hpart : (fun m : ℕ ↦ if Nat.Coprime m 10 then (1 : ℝ) / (m : ℝ) ^ 2 else 0) =
      fun m : ℕ ↦ (if m % 10 = 1 then (1 : ℝ) / (m : ℝ) ^ 2 else 0) +
        (if m % 10 = 9 then (1 : ℝ) / (m : ℝ) ^ 2 else 0) +
        (if m % 10 = 3 then (1 : ℝ) / (m : ℝ) ^ 2 else 0) +
        (if m % 10 = 7 then (1 : ℝ) / (m : ℝ) ^ 2 else 0) := by
    funext m
    have hmod_lt : m % 10 < 10 := Nat.mod_lt m (by decide)
    have hcop_iff : Nat.Coprime m 10 ↔
        m % 10 = 1 ∨ m % 10 = 9 ∨ m % 10 = 3 ∨ m % 10 = 7 := by
      have h1 : Nat.Coprime m 10 ↔ Nat.Coprime (m % 10) 10 := by
        rw [Nat.coprime_comm, Nat.coprime_comm (n := m % 10),
          Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
        simp [Nat.gcd_comm]
      rw [h1]
      revert hmod_lt
      generalize m % 10 = r
      intro hr
      interval_cases r <;> decide
    rcases eq_or_ne (m % 10) 1 with h1 | h1 <;>
      rcases eq_or_ne (m % 10) 9 with h9 | h9 <;>
      rcases eq_or_ne (m % 10) 3 with h3 | h3 <;>
      rcases eq_or_ne (m % 10) 7 with h7 | h7 <;>
      simp [hcop_iff, h1, h9, h3, h7]
  have h1 : (∑' n : ℕ, (1 : ℝ) / (10 * (n : ℝ) + 1) ^ 2) =
      ∑' m : ℕ, if m % 10 = 1 then (1 : ℝ) / (m : ℝ) ^ 2 else 0 := by
    simpa [one_div] using hts_r 1 (by decide)
  have h9 : (∑' n : ℕ, (1 : ℝ) / (10 * (n : ℝ) + 9) ^ 2) =
      ∑' m : ℕ, if m % 10 = 9 then (1 : ℝ) / (m : ℝ) ^ 2 else 0 := by
    simpa [one_div] using hts_r 9 (by decide)
  have h3 : (∑' n : ℕ, (1 : ℝ) / (10 * (n : ℝ) + 3) ^ 2) =
      ∑' m : ℕ, if m % 10 = 3 then (1 : ℝ) / (m : ℝ) ^ 2 else 0 := by
    simpa [one_div] using hts_r 3 (by decide)
  have h7 : (∑' n : ℕ, (1 : ℝ) / (10 * (n : ℝ) + 7) ^ 2) =
      ∑' m : ℕ, if m % 10 = 7 then (1 : ℝ) / (m : ℝ) ^ 2 else 0 := by
    simpa [one_div] using hts_r 7 (by decide)
  rw [h1, h9, h3, h7, hpart, (((hs_r 1).add (hs_r 9)).add (hs_r 3)).tsum_add (hs_r 7),
    ((hs_r 1).add (hs_r 9)).tsum_add (hs_r 3), (hs_r 1).tsum_add (hs_r 9)]

/-- Exact evaluation of the Hurwitz zeta sum at the primitive residue classes modulo `10`:
`Re (ζ(2, 1/10) + ζ(2, 9/10) + ζ(2, 3/10) + ζ(2, 7/10)) = 12 * π^2`. -/
theorem hurwitzZeta_ten_units_sum_re :
    (HurwitzZeta.hurwitzZeta ((1 / 10 : ℝ) : UnitAddCircle) 2 +
      HurwitzZeta.hurwitzZeta ((9 / 10 : ℝ) : UnitAddCircle) 2 +
      HurwitzZeta.hurwitzZeta ((3 / 10 : ℝ) : UnitAddCircle) 2 +
      HurwitzZeta.hurwitzZeta ((7 / 10 : ℝ) : UnitAddCircle) 2).re = 12 * Real.pi ^ 2 := by
  simp only [Complex.add_re]
  have h1 := tsum_one_div_ten_add_eq 1 (by decide) (by decide)
  have h9 := tsum_one_div_ten_add_eq 9 (by decide) (by decide)
  have h3 := tsum_one_div_ten_add_eq 3 (by decide) (by decide)
  have h7 := tsum_one_div_ten_add_eq 7 (by decide) (by decide)
  push_cast at h1 h9 h3 h7
  rw [h1, h9, h3, h7]
  have hsum := tsum_mod_ten_eq_coprime_ten
  rw [tsum_coprime_ten_sq] at hsum
  linarith

private lemma tsum_coprime_ten_from_two :
    (∑' a : ℕ, if 2 ≤ a ∧ Nat.Coprime a 10 then (1 : ℝ) / (a : ℝ) ^ 2 else 0) =
      3 * Real.pi ^ 2 / 25 - 1 := by
  have hdiff : (fun a : ℕ ↦ if 2 ≤ a ∧ Nat.Coprime a 10 then (1 : ℝ) / (a : ℝ) ^ 2 else 0) =
      fun a : ℕ ↦ (if Nat.Coprime a 10 then (1 : ℝ) / (a : ℝ) ^ 2 else 0) -
        (if a = 1 then 1 else 0) := by
    funext a
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · rcases eq_or_ne a 1 with rfl | ha1
      · simp
      · have ha2 : 2 ≤ a := by omega
        simp [ha2, ha1]
  have hs1 := summable_coprime_ten_sq
  have hs2 : Summable (fun a : ℕ ↦ if a = 1 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq 1 (1 : ℝ)).summable
  rw [hdiff, hs1.tsum_sub hs2, tsum_coprime_ten_sq, tsum_ite_eq]

/-! ### 2. Prime-Counting Limits Modulo 10 and Log-Scaling Helpers -/

/-- Prime Number Theorem in ratio form: `π(⌊x⌋₊) / (x / log x) → 1`. -/
theorem tendsto_primeCounting_div_div_log :
    Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
  obtain ⟨C, _, hPNT⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  have herr : (fun x : ℝ ↦ ((Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x) / (x / Real.log x))
      =O[atTop] fun x : ℝ ↦ 1 / Real.log x := by
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hden_pos : 0 < x / Real.log x := _root_.div_pos hx_pos hlogx_pos
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos,
      abs_of_nonneg (by positivity : 0 ≤ 1 / Real.log x)]
    calc |(Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x| / (x / Real.log x)
        ≤ (C * x / (Real.log x) ^ 2) / (x / Real.log x) := by
          gcongr; exact hPNT x hx
      _ = C * (1 / Real.log x) := by field_simp [hx_pos.ne', hlogx_pos.ne']
  have h0 := herr.trans_tendsto
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_log_atTop)
  have h1 := h0.add_const 1
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  field_simp [hx_pos.ne', hlogx_pos.ne']
  ring

/-- Prime Number Theorem in arithmetic progressions modulo `10`: for any unit `r` in `ZMod 10`,
`#{p ≤ x : p ≡ r (mod 10)} / (x / log x) → 1 / 4`. -/
theorem tendsto_primesCongruent_card_div (r : ℕ) (hr : IsUnit (r : ZMod 10)) :
    Tendsto (fun x : ℝ ↦ (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p % 10 = r % 10)).card : ℝ) /
      (x / Real.log x)) atTop (𝓝 (1 / 4 : ℝ)) := by
  have hcheb := NumberField.Chebotarev.tendsto_primeCount_primesCongruent 10 r hr
  have htot : (Nat.totient 10 : ℝ) = 4 := by norm_num [show Nat.totient 10 = 4 by decide]
  rw [htot] at hcheb
  refine hcheb.congr fun x ↦ ?_
  have hinj : Function.Injective (Rat.HeightOneSpectrum.natGenerator (R := 𝓞 ℚ)) :=
    fun v w h ↦ IsDedekindDomain.HeightOneSpectrum.ext <| by
      rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator,
        Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator, h]
  have himg :
      Finset.image Rat.HeightOneSpectrum.natGenerator
        ((TauCeti.primesLE ℚ x).filter (fun p ↦ Ideal.absNorm p.asIdeal % 10 = r % 10)) =
        (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p % 10 = r % 10) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, TauCeti.mem_normLE, Nat.mem_primesLE]
    constructor
    · intro hp
      rcases hp with ⟨v, ⟨hv, hmod⟩, hp_eq⟩
      rw [← hp_eq]
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hv hmod
      exact ⟨⟨Nat.le_floor hv, Rat.HeightOneSpectrum.prime_natGenerator v⟩, hmod⟩
    · rintro ⟨⟨hp_le, hp⟩, hmod⟩
      have hx0 : 0 ≤ x := by
        by_contra! hneg; rw [Nat.floor_of_nonpos hneg.le] at hp_le; have := hp.two_le; omega
      obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
      refine ⟨v, ⟨hv ▸ (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hx0), hv ▸ hmod⟩, ?_⟩
      simpa [Rat.HeightOneSpectrum.absNorm_asIdeal] using hv
  have hpc : TauCeti.primeCount ℚ
      {p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm p.asIdeal % 10 = r % 10} x =
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p % 10 = r % 10)).card : ℝ) := by
    classical
    rw [TauCeti.primeCount_eq_card]
    congr 1
    rw [← himg, Finset.card_image_of_injective _ hinj]
    rfl
  rw [hpc]

/-- Scaling limit for the logarithmic divisor: `((x / c) / log (x / c)) / (x / log x) → 1 / c`
for every `c > 0`. -/
theorem tendsto_div_log_scaled (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ ((x / c) / Real.log (x / c)) / (x / Real.log x)) atTop (𝓝 (1 / c)) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / Real.log (x / c)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 - Real.log c / Real.log x) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    rw [sub_zero] at h1
    have hinv := h1.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 (Real.exp 1 * c))] with x hx
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hxc : Real.exp 1 < x / c := by
      have : Real.exp 1 * c < x := lt_of_le_of_lt (le_max_right _ _) hx
      exact (lt_div_iff₀ hc).mpr this
    have hlogx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    have hlogxc : Real.log (x / c) ≠ 0 :=
      (Real.log_pos (lt_trans (by linarith [Real.add_one_le_exp 1]) hxc)).ne'
    rw [Real.log_div (by linarith) hc.ne']
    field_simp
  have hmul := hlog.const_mul (1 / c)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (Real.exp 1 * c))] with x hx
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxc : Real.exp 1 < x / c := by
    have : Real.exp 1 * c < x := lt_of_le_of_lt (le_max_right _ _) hx
    exact (lt_div_iff₀ hc).mpr this
  have hlogx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
  have hlogxc : Real.log (x / c) ≠ 0 :=
    (Real.log_pos (lt_trans (by linarith [Real.add_one_le_exp 1]) hxc)).ne'
  field_simp

/-! ### 3. Coprime-to-10 Series Tail Bounds and Dominated Convergence -/

private lemma tsum_tail_one_div_sq_le (A : ℕ) (hA : 1 ≤ A) :
    (∑' a : ℕ, if A + 1 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) ≤ 1 / (A : ℝ) := by
  have hs := summable_one_div_sq_from (A + 1)
  have ht := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop (A + 1)] with K hK
  have hsum_eq :
      (∑ a ∈ Finset.range (K + 1), if A + 1 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) =
        ∑ a ∈ Finset.Icc (A + 1) K, (1 : ℝ) / (a : ℝ) ^ 2 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  change (∑ a ∈ Finset.range (K + 1),
      if A + 1 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) ≤ 1 / (A : ℝ)
  rw [hsum_eq]
  exact sum_Icc_tail_one_div_sq_le hA

private lemma abs_sum_coprime10_Icc_sub_le (A : ℕ) (hA : 1 ≤ A) :
    |(∑ a ∈ (Finset.Icc 2 A).filter (fun a ↦ Nat.Coprime a 10), (1 : ℝ) / (a : ℝ) ^ 2) -
      (3 * Real.pi ^ 2 / 25 - 1)| ≤ 1 / (A : ℝ) := by
  have hs : Summable (fun a : ℕ ↦
      if 2 ≤ a ∧ Nat.Coprime a 10 then (1 : ℝ) / (a : ℝ) ^ 2 else 0) :=
    hasSum_zeta_two.summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hle_tsum :
      ∑ a ∈ (Finset.Icc 2 A).filter (fun a ↦ Nat.Coprime a 10), (1 : ℝ) / (a : ℝ) ^ 2 ≤
        3 * Real.pi ^ 2 / 25 - 1 := by
    rw [← tsum_coprime_ten_from_two]
    have hsum_eq :
        ∑ a ∈ (Finset.Icc 2 A).filter (fun a ↦ Nat.Coprime a 10), (1 : ℝ) / (a : ℝ) ^ 2 =
          ∑ a ∈ (Finset.Icc 2 A).filter (fun a ↦ Nat.Coprime a 10),
            if 2 ≤ a ∧ Nat.Coprime a 10 then (1 : ℝ) / (a : ℝ) ^ 2 else 0 :=
      Finset.sum_congr rfl fun a ha ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at ha
        split_ifs with h
        · rfl
        · exfalso; exact h ⟨ha.1.1, ha.2⟩
    rw [hsum_eq]
    exact hs.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity
  have hge : ∀ K : ℕ, A + 1 ≤ K →
      (∑ a ∈ Finset.range (K + 1),
          if 2 ≤ a ∧ Nat.Coprime a 10 then (1 : ℝ) / (a : ℝ) ^ 2 else 0) -
        (∑ a ∈ (Finset.Icc 2 A).filter (fun a ↦ Nat.Coprime a 10), (1 : ℝ) / (a : ℝ) ^ 2) ≤
        1 / (A : ℝ) := by
    intro K hK
    have hsplit :
        Finset.range (K + 1) = Finset.range 2 ∪ Finset.Icc 2 A ∪ Finset.Icc (A + 1) K := by
      ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    have hd1 : Disjoint (Finset.range 2) (Finset.Icc 2 A) :=
      Finset.disjoint_left.mpr fun a h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
    have hd2 : Disjoint (Finset.range 2 ∪ Finset.Icc 2 A) (Finset.Icc (A + 1) K) :=
      Finset.disjoint_left.mpr fun a h1 h2 ↦ by
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1]
    have hz : (∑ a ∈ Finset.range 2,
        if 2 ≤ a ∧ Nat.Coprime a 10 then (1 : ℝ) / (a : ℝ) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        rw [Finset.mem_range] at ha; simp [show ¬ (2 ≤ a ∧ Nat.Coprime a 10) by omega]
    have hmid : (∑ a ∈ Finset.Icc 2 A,
        if 2 ≤ a ∧ Nat.Coprime a 10 then (1 : ℝ) / (a : ℝ) ^ 2 else 0) =
        ∑ a ∈ (Finset.Icc 2 A).filter (fun a ↦ Nat.Coprime a 10), (1 : ℝ) / (a : ℝ) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_Icc] at ha
      simp [ha.1]
    have htail : (∑ a ∈ Finset.Icc (A + 1) K,
        if 2 ≤ a ∧ Nat.Coprime a 10 then (1 : ℝ) / (a : ℝ) ^ 2 else 0) ≤
        ∑ a ∈ Finset.Icc (A + 1) K, (1 : ℝ) / (a : ℝ) ^ 2 :=
      Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; positivity]
    rw [hz, zero_add, hmid]
    linarith [sum_Icc_tail_one_div_sq_le (M := A) (N := K) hA]
  have ht := (hs.hasSum.tendsto_sum_nat.sub_const
    (∑ a ∈ (Finset.Icc 2 A).filter (fun a ↦ Nat.Coprime a 10), (1 : ℝ) / (a : ℝ) ^ 2)).comp
    (tendsto_add_atTop_nat 1)
  have hdiff : (3 * Real.pi ^ 2 / 25 - 1) -
      (∑ a ∈ (Finset.Icc 2 A).filter (fun a ↦ Nat.Coprime a 10), (1 : ℝ) / (a : ℝ) ^ 2) ≤
      1 / (A : ℝ) := by
    rw [← tsum_coprime_ten_from_two]
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop (A + 1)] with K hK
    simpa [Function.comp_apply] using hge K hK
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_tsum)]
  exact hdiff

/-- Dominated-convergence limit for coprime-to-10 sums: if `0 ≤ g a x ≤ π(⌊x / a^2⌋₊)` and
`g a x / (x / log x) → α / a^2` for each `a ≥ 2` coprime to `10`, then the sum over
`2 ≤ a ≤ ⌊√(x / 2)⌋₊` with `gcd(a, 10) = 1` has limiting density `α * (3 * π^2 / 25 - 1)`. -/
theorem tendsto_coprime10_sum_div (g : ℕ → ℝ → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (hg_nn : ∀ a x, 0 ≤ g a x)
    (hg_le : ∀ a x, 2 ≤ a → g a x ≤ (Nat.primeCounting ⌊x / (a : ℝ) ^ 2⌋₊ : ℝ))
    (hg_lim : ∀ a : ℕ, 2 ≤ a → Nat.Coprime a 10 →
      Tendsto (fun x : ℝ ↦ g a x / (x / Real.log x)) atTop (𝓝 (α / (a : ℝ) ^ 2))) :
    Tendsto (fun x : ℝ ↦
        (∑ a ∈ (Finset.Icc 2 ⌊Real.sqrt (x / 2)⌋₊).filter (fun a ↦ Nat.Coprime a 10), g a x) /
          (x / Real.log x))
      atTop (𝓝 (α * (3 * Real.pi ^ 2 / 25 - 1))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A, hA2, hAtail⟩ : ∃ A : ℕ, 2 ≤ A ∧ (1 : ℝ) / (A : ℝ) < ε / (8 * (α + 1)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (8 * (α + 1) / ε)
    refine ⟨max 2 N, le_max_left _ _, ?_⟩
    have hA_pos : (0 : ℝ) < ((max 2 N : ℕ) : ℝ) := by positivity
    have hN' : 8 * (α + 1) / ε < ((max 2 N : ℕ) : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_right 2 N))
    rw [div_lt_div_iff₀ hA_pos (by positivity)]
    have h1 := (div_lt_iff₀ hε).mp hN'
    linarith
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hA_onediv : (1 : ℝ) / (A : ℝ) < ε / 8 := by
    have h1 : (1 : ℝ) ≤ α + 1 := by linarith
    have h2 : ε / (8 * (α + 1)) ≤ ε / 8 := by gcongr; linarith
    linarith
  have hA_alphadiv : α / (A : ℝ) < ε / 8 := by
    calc α / (A : ℝ) ≤ (α + 1) * (1 / (A : ℝ)) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right (by linarith) hA_pos.le
      _ < (α + 1) * (ε / (8 * (α + 1))) := by gcongr
      _ = ε / 8 := by
            have hne : α + 1 ≠ 0 := by linarith
            field_simp
  let S_A := (Finset.Icc 2 A).filter (fun a ↦ Nat.Coprime a 10)
  have hS_A_lim : Tendsto (fun x : ℝ ↦ (∑ a ∈ S_A, g a x) / (x / Real.log x)) atTop
      (𝓝 (∑ a ∈ S_A, α / (a : ℝ) ^ 2)) := by
    have hsum := tendsto_finsetSum S_A fun a ha ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      exact hg_lim a ha.1.1 ha.2
    refine hsum.congr' ?_
    filter_upwards with x
    rw [Finset.sum_div]
  have hev_SA : ∀ᶠ x : ℝ in atTop,
      |(∑ a ∈ S_A, g a x) / (x / Real.log x) - ∑ a ∈ S_A, α / (a : ℝ) ^ 2| < ε / 4 := by
    rw [eventually_atTop]
    simpa [Real.dist_eq] using Metric.tendsto_atTop.mp hS_A_lim (ε / 4) (by positivity)
  obtain ⟨C, hC_pos, hPNT_tail⟩ :=
    exists_abs_sum_primeCounting_div_sq_sub_le (A + 1) (by omega) 1 le_rfl
  have hev_C : ∀ᶠ x : ℝ in atTop, C / Real.log x < ε / 8 :=
    (tendsto_order.1 (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)).2
      (ε / 8) (by positivity)
  rw [← eventually_atTop]
  filter_upwards [eventually_ge_atTop (max 2 (2 * (A : ℝ) ^ 2)), hev_SA, hev_C]
    with x hx hSA hCbd
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hxA : 2 * (A : ℝ) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hdiv_pos : 0 < x / Real.log x := _root_.div_pos hx_pos hlogx_pos
  set N : ℕ := ⌊Real.sqrt (x / 2)⌋₊
  have hAN : A ≤ N := by
    refine Nat.le_floor ?_
    rw [Real.le_sqrt (by positivity) (by positivity)]
    linarith
  have hsplit : (Finset.Icc 2 N).filter (fun a ↦ Nat.Coprime a 10) =
      S_A ∪ (Finset.Icc (A + 1) N).filter (fun a ↦ Nat.Coprime a 10) := by
    ext a
    simp only [S_A, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    omega
  have hdisj : Disjoint S_A ((Finset.Icc (A + 1) N).filter (fun a ↦ Nat.Coprime a 10)) :=
    Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      simp only [S_A, Finset.mem_filter, Finset.mem_Icc] at h1 h2
      omega
  have hsum_split :
      (∑ a ∈ (Finset.Icc 2 N).filter (fun a ↦ Nat.Coprime a 10), g a x) / (x / Real.log x) =
        (∑ a ∈ S_A, g a x) / (x / Real.log x) +
        (∑ a ∈ (Finset.Icc (A + 1) N).filter (fun a ↦ Nat.Coprime a 10), g a x) /
          (x / Real.log x) := by
    rw [hsplit, Finset.sum_union hdisj, add_div]
  have htail_nn :
      0 ≤ (∑ a ∈ (Finset.Icc (A + 1) N).filter (fun a ↦ Nat.Coprime a 10), g a x) /
        (x / Real.log x) :=
    div_nonneg (Finset.sum_nonneg fun a _ ↦ hg_nn a x) hdiv_pos.le
  have htail_bd :
      (∑ a ∈ (Finset.Icc (A + 1) N).filter (fun a ↦ Nat.Coprime a 10), g a x) /
        (x / Real.log x) < ε / 4 := by
    have hle1 :
        ∑ a ∈ (Finset.Icc (A + 1) N).filter (fun a ↦ Nat.Coprime a 10), g a x ≤
          ∑ a ∈ Finset.Icc (A + 1) N, (Nat.primeCounting ⌊x / (1 * (a : ℝ) ^ 2)⌋₊ : ℝ) := by
      calc ∑ a ∈ (Finset.Icc (A + 1) N).filter (fun a ↦ Nat.Coprime a 10), g a x
          ≤ ∑ a ∈ (Finset.Icc (A + 1) N).filter (fun a ↦ Nat.Coprime a 10),
              (Nat.primeCounting ⌊x / (1 * (a : ℝ) ^ 2)⌋₊ : ℝ) := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            rw [Finset.mem_filter, Finset.mem_Icc] at ha
            simpa [one_mul] using hg_le a x (by omega)
        _ ≤ ∑ a ∈ Finset.Icc (A + 1) N, (Nat.primeCounting ⌊x / (1 * (a : ℝ) ^ 2)⌋₊ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ by positivity
    have hbd_N := hPNT_tail x hx2
    simp only [mul_one, div_one] at hbd_N
    have hbd_upper :
        (∑ a ∈ Finset.Icc (A + 1) N, (Nat.primeCounting ⌊x / (1 * (a : ℝ) ^ 2)⌋₊ : ℝ)) /
          (x / Real.log x) ≤
          (∑' a : ℕ, if A + 1 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) + C / Real.log x := by
      have h1 := (abs_le.mp hbd_N).2
      have hdiv1 :
          ((∑ a ∈ Finset.Icc (A + 1) N, (Nat.primeCounting ⌊x / (1 * (a : ℝ) ^ 2)⌋₊ : ℝ)) -
            (∑' a : ℕ, if A + 1 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) * (x / Real.log x)) /
            (x / Real.log x) ≤
            (C * (x / (Real.log x) ^ 2)) / (x / Real.log x) :=
        div_le_div_of_nonneg_right h1 hdiv_pos.le
      have heqL :
          ((∑ a ∈ Finset.Icc (A + 1) N, (Nat.primeCounting ⌊x / (1 * (a : ℝ) ^ 2)⌋₊ : ℝ)) -
            (∑' a : ℕ, if A + 1 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) * (x / Real.log x)) /
            (x / Real.log x) =
            (∑ a ∈ Finset.Icc (A + 1) N, (Nat.primeCounting ⌊x / (1 * (a : ℝ) ^ 2)⌋₊ : ℝ)) /
              (x / Real.log x) -
              (∑' a : ℕ, if A + 1 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) := by
        field_simp [hdiv_pos.ne']
      have heqR : (C * (x / (Real.log x) ^ 2)) / (x / Real.log x) = C / Real.log x := by
        field_simp [hx_pos.ne', hlogx_pos.ne']
      rw [heqL, heqR] at hdiv1
      linarith
    have hdiv_le :
        (∑ a ∈ (Finset.Icc (A + 1) N).filter (fun a ↦ Nat.Coprime a 10), g a x) /
          (x / Real.log x) ≤
          (∑ a ∈ Finset.Icc (A + 1) N, (Nat.primeCounting ⌊x / (1 * (a : ℝ) ^ 2)⌋₊ : ℝ)) /
            (x / Real.log x) :=
      div_le_div_of_nonneg_right hle1 hdiv_pos.le
    have hts := tsum_tail_one_div_sq_le A (by omega)
    linarith
  have hSA_approx :
      |(∑ a ∈ S_A, α / (a : ℝ) ^ 2) - α * (3 * Real.pi ^ 2 / 25 - 1)| < ε / 8 := by
    have hsum_α : ∑ a ∈ S_A, α / (a : ℝ) ^ 2 = α * ∑ a ∈ S_A, (1 : ℝ) / (a : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have heq : (∑ a ∈ S_A, α / (a : ℝ) ^ 2) - α * (3 * Real.pi ^ 2 / 25 - 1) =
        α * ((∑ a ∈ S_A, (1 : ℝ) / (a : ℝ) ^ 2) - (3 * Real.pi ^ 2 / 25 - 1)) := by
      rw [hsum_α]; ring
    rw [heq, abs_mul, abs_of_nonneg hα]
    have h1 := mul_le_mul_of_nonneg_left (abs_sum_coprime10_Icc_sub_le A (by omega)) hα
    have h2 : α * (1 / (A : ℝ)) = α / (A : ℝ) := by ring
    linarith
  rw [Real.dist_eq, hsum_split]
  have htri :
      |((∑ a ∈ S_A, g a x) / (x / Real.log x) +
          (∑ a ∈ (Finset.Icc (A + 1) N).filter (fun a ↦ Nat.Coprime a 10), g a x) /
            (x / Real.log x)) - α * (3 * Real.pi ^ 2 / 25 - 1)| ≤
        |(∑ a ∈ S_A, g a x) / (x / Real.log x) - ∑ a ∈ S_A, α / (a : ℝ) ^ 2| +
        |(∑ a ∈ S_A, α / (a : ℝ) ^ 2) - α * (3 * Real.pi ^ 2 / 25 - 1)| +
        |(∑ a ∈ (Finset.Icc (A + 1) N).filter (fun a ↦ Nat.Coprime a 10), g a x) /
          (x / Real.log x)| := by
    have hdecomp :
        ((∑ a ∈ S_A, g a x) / (x / Real.log x) +
          (∑ a ∈ (Finset.Icc (A + 1) N).filter (fun a ↦ Nat.Coprime a 10), g a x) /
            (x / Real.log x)) - α * (3 * Real.pi ^ 2 / 25 - 1) =
          ((∑ a ∈ S_A, g a x) / (x / Real.log x) - ∑ a ∈ S_A, α / (a : ℝ) ^ 2) +
          ((∑ a ∈ S_A, α / (a : ℝ) ^ 2) - α * (3 * Real.pi ^ 2 / 25 - 1)) +
          (∑ a ∈ (Finset.Icc (A + 1) N).filter (fun a ↦ Nat.Coprime a 10), g a x) /
            (x / Real.log x) := by ring
    rw [hdecomp]
    exact (abs_add_le _ _).trans (_root_.add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_of_nonneg htail_nn] at htri
  linarith

end Papers.arxiv_2210_04622
