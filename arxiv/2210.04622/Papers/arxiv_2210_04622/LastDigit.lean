module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghavendra N. Bhat, "Sequences, Series and Uniform distribution of Square-Prime numbers",
arXiv:2210.04622, https://arxiv.org/abs/2210.04622. Original paper copyright (c) 2022
Raghavendra N. Bhat, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2210_04622.LastDigitZeta

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Last-Digit-1 SP Distribution and Hurwitz Zeta Constant (Section 1)

This module formalizes (under standard Lean axioms) the Section 1 decimal-digit asymptotic from
`main.tex` (arXiv:2210.04622), together with the re-exported
Hurwitz zeta sum evaluation from `Papers.arxiv_2210_04622.LastDigitZeta` and the exact
refutation/repair of the constant `- 4` vs `- 100`:

- **Hurwitz zeta evaluation** (`hurwitzZeta_ten_units_sum_re`, via `LastDigitZeta`):
  $$\mathrm{Re}\bigl(\zeta(2, 1/10) + \zeta(2, 9/10) + \zeta(2, 3/10) + \zeta(2, 7/10)\bigr)
    = 12\pi^2.$$
- **Coprime-to-10 SP density** (`spBelowCoprime10Count`,
  `tendsto_spBelowCoprime10Count_div`): SP numbers `< x` coprime to `10` have density
  $\frac{3\pi^2}{25} - 1 \approx 0.1844$ relative to $x / \log x$.
- **Repaired last-digit-1 SP asymptotic** (`spBelowLastDigitOneCount`,
  `tendsto_spBelowLastDigitOneCount_div`): SP numbers `< x` ending in `1` have density
  $$\frac{1}{400}\bigl(\zeta(2,1/10) + \zeta(2,9/10) + \zeta(2,3/10) + \zeta(2,7/10) - 100\bigr)
    = \frac{3\pi^2 - 25}{100} \approx 0.0461.$$
- **Refutation of Section 1 summary constant**
  (`not_tendsto_spBelowLastDigitOneCount_paper_formula`):
  the summary value $\frac{1}{400}(\dots - 4) = \frac{3\pi^2 - 1}{100} \approx 0.2861$ strictly
  exceeds even the density of all SP numbers coprime to `10`.

## Main declarations

- `hurwitzZeta_ten_units_sum_re` (re-exported from `LastDigitZeta`)
- `spBelowCoprime10Count`, `spBelowLastDigitOneCount`
- `tendsto_spBelowCoprime10Count_div`
- `tendsto_spBelowLastDigitOneCount_div`
- `not_tendsto_spBelowLastDigitOneCount_paper_formula`

## Source correspondence

- `main.tex` (arXiv:2210.04622), Section 1 (line 40).

## Formalization Notes

- Line 40 of `main.tex` records `- 4` instead of `- 100` inside the Hurwitz zeta combination for SP
  numbers ending in `1`; refuted by `not_tendsto_spBelowLastDigitOneCount_paper_formula` and
  repaired by `tendsto_spBelowLastDigitOneCount_div`.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2210_04622

/-! ### 1. Coprime-10 and Last-Digit-1 SP Counting Functions -/

/-- Count of SP numbers strictly less than `x` that are coprime to `10`. -/
noncomputable def spBelowCoprime10Count (x : ℝ) : ℕ :=
  ((spBelowFinset ⌈x⌉₊).filter (fun m ↦ Nat.Coprime m 10)).card

/-- Definitional unfolding of `spBelowCoprime10Count`. -/
lemma spBelowCoprime10Count_def (x : ℝ) :
    spBelowCoprime10Count x = ((spBelowFinset ⌈x⌉₊).filter (fun m ↦ Nat.Coprime m 10)).card := by
  rfl

/-- Count of SP numbers strictly less than `x` ending in decimal digit `1` (`m % 10 = 1`). -/
noncomputable def spBelowLastDigitOneCount (x : ℝ) : ℕ :=
  ((spBelowFinset ⌈x⌉₊).filter (fun m ↦ m % 10 = 1)).card

/-- Definitional unfolding of `spBelowLastDigitOneCount`. -/
lemma spBelowLastDigitOneCount_def (x : ℝ) :
    spBelowLastDigitOneCount x = ((spBelowFinset ⌈x⌉₊).filter (fun m ↦ m % 10 = 1)).card := by
  rfl

/-- Every SP number ending in `1` is coprime to `10`, so
`spBelowLastDigitOneCount x ≤ spBelowCoprime10Count x`. -/
lemma spBelowLastDigitOneCount_le_spBelowCoprime10Count (x : ℝ) :
    spBelowLastDigitOneCount x ≤ spBelowCoprime10Count x := by
  rw [spBelowLastDigitOneCount_def, spBelowCoprime10Count_def]
  refine Finset.card_le_card fun m hm ↦ ?_
  rw [Finset.mem_filter] at hm ⊢
  refine ⟨hm.1, ?_⟩
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hm.2]
  decide

/-! ### 2. Coprime-10 SP Decomposition and Limiting Density -/

private lemma nat_sqrt_floor_div_two {x : ℝ} (hx : 0 ≤ x) :
    Nat.sqrt (⌊x⌋₊ / 2) = ⌊Real.sqrt (x / 2)⌋₊ := by
  have hdiv : ⌊x⌋₊ / 2 = ⌊x / 2⌋₊ := by simpa using (Nat.floor_div_natCast x 2).symm
  rw [hdiv]
  refine Nat.eq_iff_le_and_ge.mpr ⟨?_, ?_⟩
  · rw [Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt (by positivity) (by positivity)]
    exact (by exact_mod_cast Nat.sqrt_le' ⌊x / 2⌋₊ :
      ((Nat.sqrt ⌊x / 2⌋₊ : ℕ) : ℝ) ^ 2 ≤ (⌊x / 2⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  · rw [Nat.le_sqrt]
    have h1 : (⌊Real.sqrt (x / 2)⌋₊ : ℝ) ≤ Real.sqrt (x / 2) := Nat.floor_le (Real.sqrt_nonneg _)
    have h2 : (⌊Real.sqrt (x / 2)⌋₊ : ℝ) ^ 2 ≤ x / 2 := by
      calc (⌊Real.sqrt (x / 2)⌋₊ : ℝ) ^ 2
          ≤ (Real.sqrt (x / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = x / 2 := Real.sq_sqrt (by linarith)
    exact Nat.le_floor (by simpa [sq] using h2)

private lemma spLECoprime10_eq_sum (x : ℝ) (hx : 0 ≤ x) :
    (((spLEFinset ⌊x⌋₊).filter (fun m ↦ Nat.Coprime m 10)).card : ℝ) =
      ∑ a ∈ (Finset.Icc 2 ⌊Real.sqrt (x / 2)⌋₊).filter (fun a ↦ Nat.Coprime a 10),
        (((Nat.primesLE ⌊x / (a : ℝ) ^ 2⌋₊).filter (fun p ↦ p ≠ 2 ∧ p ≠ 5)).card : ℝ) := by
  have hsqrt_eq := nat_sqrt_floor_div_two hx
  have hset : (spLEFinset ⌊x⌋₊).filter (fun m ↦ Nat.Coprime m 10) =
      ((Finset.Icc 2 ⌊Real.sqrt (x / 2)⌋₊).filter (fun a ↦ Nat.Coprime a 10)).biUnion fun a ↦
        ((Nat.primesLE ⌊x / (a : ℝ) ^ 2⌋₊).filter (fun p ↦ p ≠ 2 ∧ p ≠ 5)).image
          (fun p ↦ p * a ^ 2) := by
    ext m
    simp only [Finset.mem_filter, mem_spLEFinset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_image, Nat.mem_primesLE]
    have hdiv_eq : ∀ a : ℕ, ⌊x⌋₊ / a ^ 2 = ⌊x / (a : ℝ) ^ 2⌋₊ := fun a ↦ by
      have h := Nat.floor_div_natCast x (a ^ 2)
      push_cast at h; exact h.symm
    constructor
    · rintro ⟨⟨hm_le, p, a, hp, ha2, rfl⟩, hcop⟩
      have hcop_p : Nat.Coprime p 10 := hcop.coprime_dvd_left (dvd_mul_right p (a ^ 2))
      have hcop_a : Nat.Coprime a 10 :=
        hcop.coprime_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self a (by decide)) p)
      have hp25 : p ≠ 2 ∧ p ≠ 5 :=
        ⟨fun h ↦ by subst h; norm_num at hcop_p, fun h ↦ by subst h; norm_num at hcop_p⟩
      have ha_sqrt : a ≤ ⌊Real.sqrt (x / 2)⌋₊ := by
        rw [← hsqrt_eq, Nat.le_sqrt]
        have hp2 : 2 ≤ p := hp.two_le
        exact (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
      have hp_div : p ≤ ⌊x / (a : ℝ) ^ 2⌋₊ := by
        rw [← hdiv_eq a, Nat.le_div_iff_mul_le (by positivity)]
        exact hm_le
      exact ⟨a, ⟨⟨ha2, ha_sqrt⟩, hcop_a⟩, p, ⟨⟨hp_div, hp⟩, hp25⟩, rfl⟩
    · rintro ⟨a, ⟨⟨ha2, _⟩, hcop_a⟩, p, ⟨⟨hp_div, hp⟩, hp25⟩, rfl⟩
      have hm_le : p * a ^ 2 ≤ ⌊x⌋₊ := by
        rw [← hdiv_eq a, Nat.le_div_iff_mul_le (by positivity)] at hp_div
        exact hp_div
      have hcop_p : Nat.Coprime p 10 := by
        rw [Nat.coprime_comm, show (10 : ℕ) = 2 * 5 by norm_num, Nat.coprime_mul_iff_left]
        exact ⟨Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr fun hd ↦
            hp25.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm,
          Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5) |>.mpr fun hd ↦
            hp25.2 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp hd).symm⟩
      exact ⟨⟨hm_le, p, a, hp, ha2, rfl⟩, hcop_p.mul_left (hcop_a.pow_left 2)⟩
  rw [hset, Finset.card_biUnion]
  · rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_pos : 0 < a := by rw [Finset.mem_filter, Finset.mem_Icc] at ha; omega
    rw [Finset.card_image_of_injective _ (mul_left_injective₀ (pow_ne_zero 2 ha_pos.ne'))]
  · intro a₁ ha₁ a₂ ha₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rw [Finset.mem_image] at hm₁ hm₂
    rcases hm₁ with ⟨p₁, hp₁, rfl⟩
    rcases hm₂ with ⟨p₂, hp₂, heq⟩
    rw [Finset.mem_filter, Nat.mem_primesLE] at hp₁ hp₂
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
    have huniq := IsSquarePrime.eq_of_prime_mul_sq hp₂.1.2 hp₁.1.2 (by omega) (by omega) heq
    exact hne huniq.2.symm

private lemma tendsto_below_of_tendsto_LE_filter (P : ℕ → Prop) [DecidablePred P] {L : ℝ}
    (hL : Tendsto (fun x : ℝ ↦ (((spLEFinset ⌊x⌋₊).filter P).card : ℝ) / (x / Real.log x))
      atTop (𝓝 L)) :
    Tendsto (fun x : ℝ ↦ (((spBelowFinset ⌈x⌉₊).filter P).card : ℝ) / (x / Real.log x))
      atTop (𝓝 L) := by
  have hdiff : Tendsto (fun x : ℝ ↦
      (((spBelowFinset ⌈x⌉₊).filter P).card : ℝ) / (x / Real.log x) -
        (((spLEFinset ⌊x⌋₊).filter P).card : ℝ) / (x / Real.log x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hden_pos : 0 < x / Real.log x := _root_.div_pos hx_pos hlogx_pos
    have hsub1 : (spBelowFinset ⌈x⌉₊).filter P ⊆ (spLEFinset ⌊x⌋₊).filter P :=
      Finset.filter_subset_filter _ fun m hm ↦ by
        rw [mem_spBelowFinset] at hm
        rw [mem_spLEFinset]
        exact ⟨Nat.le_floor (Nat.lt_ceil.mp hm.1).le, hm.2⟩
    have hsub2 : (spLEFinset ⌊x⌋₊).filter P ⊆ insert ⌊x⌋₊ ((spBelowFinset ⌈x⌉₊).filter P) :=
      fun m hm ↦ by
        rw [Finset.mem_filter, mem_spLEFinset] at hm
        rw [Finset.mem_insert, Finset.mem_filter, mem_spBelowFinset]
        rcases eq_or_lt_of_le hm.1.1 with rfl | hlt
        · exact Or.inl rfl
        · refine Or.inr ⟨⟨Nat.lt_ceil.mpr ?_, hm.1.2⟩, hm.2⟩
          exact lt_of_lt_of_le (by exact_mod_cast hlt) (Nat.floor_le hx_pos.le)
    have hc1 : (((spBelowFinset ⌈x⌉₊).filter P).card : ℝ) ≤
        (((spLEFinset ⌊x⌋₊).filter P).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub1
    have hc2 : (((spLEFinset ⌊x⌋₊).filter P).card : ℝ) ≤
        (((spBelowFinset ⌈x⌉₊).filter P).card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)
    have habs : |(((spBelowFinset ⌈x⌉₊).filter P).card : ℝ) -
        (((spLEFinset ⌊x⌋₊).filter P).card : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hden_pos, id_eq]
    calc |(((spBelowFinset ⌈x⌉₊).filter P).card : ℝ) -
            (((spLEFinset ⌊x⌋₊).filter P).card : ℝ)| / (x / Real.log x)
        ≤ 1 / (x / Real.log x) := div_le_div_of_nonneg_right habs hden_pos.le
      _ = Real.log x / x := one_div_div x (Real.log x)
  have hadd := hdiff.add hL
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards with x
  ring

/-- Limiting density of SP numbers `< x` coprime to `10` is `3 * π^2 / 25 - 1`. -/
theorem tendsto_spBelowCoprime10Count_div :
    Tendsto (fun x : ℝ ↦ (spBelowCoprime10Count x : ℝ) / (x / Real.log x)) atTop
      (𝓝 (3 * Real.pi ^ 2 / 25 - 1)) := by
  let g : ℕ → ℝ → ℝ := fun a x ↦
    (((Nat.primesLE ⌊x / (a : ℝ) ^ 2⌋₊).filter (fun p ↦ p ≠ 2 ∧ p ≠ 5)).card : ℝ)
  have hsum : Tendsto (fun x : ℝ ↦
      (∑ a ∈ (Finset.Icc 2 ⌊Real.sqrt (x / 2)⌋₊).filter (fun a ↦ Nat.Coprime a 10), g a x) /
        (x / Real.log x)) atTop (𝓝 (1 * (3 * Real.pi ^ 2 / 25 - 1))) := by
    refine tendsto_coprime10_sum_div g 1 zero_le_one (fun _ _ ↦ by positivity) ?_ ?_
    · intro a x _
      have hc := Finset.card_le_card (Finset.filter_subset
        (fun p ↦ p ≠ 2 ∧ p ≠ 5) (Nat.primesLE ⌊x / (a : ℝ) ^ 2⌋₊))
      rw [Nat.primesLE_card_eq_primeCounting] at hc
      simpa [g] using (Nat.cast_le (α := ℝ)).mpr hc
    · intro a ha2 _
      have ha_sq_pos : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
      have h1 : Tendsto (fun x : ℝ ↦
          (Nat.primeCounting ⌊x / (a : ℝ) ^ 2⌋₊ : ℝ) /
            ((x / (a : ℝ) ^ 2) / Real.log (x / (a : ℝ) ^ 2))) atTop (𝓝 1) :=
        tendsto_primeCounting_div_div_log.comp (tendsto_id.atTop_div_const ha_sq_pos)
      have hprod : Tendsto (fun x : ℝ ↦
          (Nat.primeCounting ⌊x / (a : ℝ) ^ 2⌋₊ : ℝ) / (x / Real.log x))
          atTop (𝓝 (1 * (1 / (a : ℝ) ^ 2))) := by
        refine (h1.mul (tendsto_div_log_scaled ((a : ℝ) ^ 2) ha_sq_pos)).congr' ?_
        filter_upwards [eventually_gt_atTop (Real.exp 1 * (a : ℝ) ^ 2)] with x hx
        have hxc : Real.exp 1 < x / (a : ℝ) ^ 2 := (lt_div_iff₀ ha_sq_pos).mpr hx
        have hlogxc : Real.log (x / (a : ℝ) ^ 2) ≠ 0 :=
          (Real.log_pos (lt_trans (by linarith [Real.add_one_le_exp 1]) hxc)).ne'
        have hx_pos : 0 < x := by
          have : 0 < Real.exp 1 * (a : ℝ) ^ 2 := by positivity
          linarith
        have hxa_ne : x / (a : ℝ) ^ 2 ≠ 0 := (_root_.div_pos hx_pos ha_sq_pos).ne'
        have hdiv_ne : (x / (a : ℝ) ^ 2) / Real.log (x / (a : ℝ) ^ 2) ≠ 0 :=
          div_ne_zero hxa_ne hlogxc
        field_simp
      rw [one_mul] at hprod
      have hdiff0 : Tendsto (fun x : ℝ ↦
          (g a x - (Nat.primeCounting ⌊x / (a : ℝ) ^ 2⌋₊ : ℝ)) / (x / Real.log x))
          atTop (𝓝 0) := by
        have h2lim : Tendsto (fun x : ℝ ↦ 2 * (Real.log x / x)) atTop (𝓝 0) := by
          simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (2 : ℝ)
        refine squeeze_zero_norm' ?_ h2lim
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
        have hx_pos : 0 < x := by linarith
        have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
        have hden_pos : 0 < x / Real.log x := _root_.div_pos hx_pos hlogx_pos
        have hsub1 : (Nat.primesLE ⌊x / (a : ℝ) ^ 2⌋₊).filter (fun p ↦ p ≠ 2 ∧ p ≠ 5) ⊆
            Nat.primesLE ⌊x / (a : ℝ) ^ 2⌋₊ := Finset.filter_subset _ _
        have hsub2 : Nat.primesLE ⌊x / (a : ℝ) ^ 2⌋₊ ⊆
            insert 2 (insert 5
              ((Nat.primesLE ⌊x / (a : ℝ) ^ 2⌋₊).filter (fun p ↦ p ≠ 2 ∧ p ≠ 5))) := by
          intro p hp
          by_cases h2 : p = 2
          · subst h2; simp
          · by_cases h5 : p = 5
            · subst h5; simp
            · simp [hp, h2, h5]
        have hc1 : g a x ≤ (Nat.primeCounting ⌊x / (a : ℝ) ^ 2⌋₊ : ℝ) := by
          rw [← Nat.primesLE_card_eq_primeCounting]
          simpa [g] using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub1)
        have hc2 : (Nat.primeCounting ⌊x / (a : ℝ) ^ 2⌋₊ : ℝ) ≤ g a x + 2 := by
          rw [← Nat.primesLE_card_eq_primeCounting]
          have hcard := (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)
          have hcard2 := hcard.trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
          have hcast := (Nat.cast_le (α := ℝ)).mpr hcard2
          push_cast at hcast
          dsimp only [g]
          linarith
        have habs : |g a x - (Nat.primeCounting ⌊x / (a : ℝ) ^ 2⌋₊ : ℝ)| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
        calc |g a x - (Nat.primeCounting ⌊x / (a : ℝ) ^ 2⌋₊ : ℝ)| / (x / Real.log x)
            ≤ 2 / (x / Real.log x) := div_le_div_of_nonneg_right habs hden_pos.le
          _ = 2 * (Real.log x / x) := by field_simp [hx_pos.ne', hlogx_pos.ne']
      have hadd := hdiff0.add hprod
      rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards with x
      ring
  rw [one_mul] at hsum
  have hLE : Tendsto (fun x : ℝ ↦
      (((spLEFinset ⌊x⌋₊).filter (fun m ↦ Nat.Coprime m 10)).card : ℝ) / (x / Real.log x))
      atTop (𝓝 (3 * Real.pi ^ 2 / 25 - 1)) := by
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [spLECoprime10_eq_sum x hx]
  simpa [spBelowCoprime10Count_def] using
    tendsto_below_of_tendsto_LE_filter (fun m ↦ Nat.Coprime m 10) hLE

/-! ### 3. Last-Digit-1 SP Asymptotic and Refutation of the `- 4` Constant -/

private lemma mod_ten_mul_sq_eq_one_iff (p a : ℕ) :
    (p * a ^ 2) % 10 = 1 ↔
      Nat.Coprime a 10 ∧ p % 10 = if a % 10 = 1 ∨ a % 10 = 9 then 1 else 9 := by
  have hmod : (p * a ^ 2) % 10 = ((p % 10) * (a % 10) ^ 2) % 10 := by
    simp [sq, Nat.mul_mod]
  have hcop : Nat.Coprime a 10 ↔ Nat.Coprime (a % 10) 10 := by
    rw [Nat.coprime_comm, Nat.coprime_comm (n := a % 10),
      Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, Nat.gcd_comm]
  have hp10 : p % 10 < 10 := Nat.mod_lt p (by decide)
  have ha10 : a % 10 < 10 := Nat.mod_lt a (by decide)
  rw [hmod, hcop]
  revert hp10 ha10
  generalize p % 10 = r
  generalize a % 10 = s
  intro ha10 hp10
  interval_cases s <;> interval_cases r <;> decide

private lemma spLELastDigitOne_eq_sum (x : ℝ) (hx : 0 ≤ x) :
    (((spLEFinset ⌊x⌋₊).filter (fun m ↦ m % 10 = 1)).card : ℝ) =
      ∑ a ∈ (Finset.Icc 2 ⌊Real.sqrt (x / 2)⌋₊).filter (fun a ↦ Nat.Coprime a 10),
        (((Nat.primesLE ⌊x / (a : ℝ) ^ 2⌋₊).filter
          (fun p ↦ p % 10 = if a % 10 = 1 ∨ a % 10 = 9 then 1 else 9)).card : ℝ) := by
  have hsqrt_eq := nat_sqrt_floor_div_two hx
  have hset : (spLEFinset ⌊x⌋₊).filter (fun m ↦ m % 10 = 1) =
      ((Finset.Icc 2 ⌊Real.sqrt (x / 2)⌋₊).filter (fun a ↦ Nat.Coprime a 10)).biUnion fun a ↦
        ((Nat.primesLE ⌊x / (a : ℝ) ^ 2⌋₊).filter
          (fun p ↦ p % 10 = if a % 10 = 1 ∨ a % 10 = 9 then 1 else 9)).image
          (fun p ↦ p * a ^ 2) := by
    ext m
    simp only [Finset.mem_filter, mem_spLEFinset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_image, Nat.mem_primesLE]
    have hdiv_eq : ∀ a : ℕ, ⌊x⌋₊ / a ^ 2 = ⌊x / (a : ℝ) ^ 2⌋₊ := fun a ↦ by
      have h := Nat.floor_div_natCast x (a ^ 2)
      push_cast at h; exact h.symm
    constructor
    · rintro ⟨⟨hm_le, p, a, hp, ha2, rfl⟩, hmod⟩
      obtain ⟨hcop_a, hmod_p⟩ := (mod_ten_mul_sq_eq_one_iff p a).mp hmod
      have ha_sqrt : a ≤ ⌊Real.sqrt (x / 2)⌋₊ := by
        rw [← hsqrt_eq, Nat.le_sqrt]
        have hp2 : 2 ≤ p := hp.two_le
        exact (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
      have hp_div : p ≤ ⌊x / (a : ℝ) ^ 2⌋₊ := by
        rw [← hdiv_eq a, Nat.le_div_iff_mul_le (by positivity)]
        exact hm_le
      exact ⟨a, ⟨⟨ha2, ha_sqrt⟩, hcop_a⟩, p, ⟨⟨hp_div, hp⟩, hmod_p⟩, rfl⟩
    · rintro ⟨a, ⟨⟨ha2, _⟩, hcop_a⟩, p, ⟨⟨hp_div, hp⟩, hmod_p⟩, rfl⟩
      have hm_le : p * a ^ 2 ≤ ⌊x⌋₊ := by
        rw [← hdiv_eq a, Nat.le_div_iff_mul_le (by positivity)] at hp_div
        exact hp_div
      exact ⟨⟨hm_le, p, a, hp, ha2, rfl⟩,
        (mod_ten_mul_sq_eq_one_iff p a).mpr ⟨hcop_a, hmod_p⟩⟩
  rw [hset, Finset.card_biUnion]
  · rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_pos : 0 < a := by rw [Finset.mem_filter, Finset.mem_Icc] at ha; omega
    rw [Finset.card_image_of_injective _ (mul_left_injective₀ (pow_ne_zero 2 ha_pos.ne'))]
  · intro a₁ ha₁ a₂ ha₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rw [Finset.mem_image] at hm₁ hm₂
    rcases hm₁ with ⟨p₁, hp₁, rfl⟩
    rcases hm₂ with ⟨p₂, hp₂, heq⟩
    rw [Finset.mem_filter, Nat.mem_primesLE] at hp₁ hp₂
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
    have huniq := IsSquarePrime.eq_of_prime_mul_sq hp₂.1.2 hp₁.1.2 (by omega) (by omega) heq
    exact hne huniq.2.symm

/-- Asymptotic limit for the count of SP numbers `< x` ending in decimal digit `1`:
`spBelowLastDigitOneCount x / (x / log x) → (1 / 400) * (12 * π^2 - 100) = (3 * π^2 - 25) / 100`. -/
theorem tendsto_spBelowLastDigitOneCount_div :
    Tendsto (fun x : ℝ ↦ (spBelowLastDigitOneCount x : ℝ) / (x / Real.log x)) atTop
      (𝓝 ((1 / 400 : ℝ) *
        ((HurwitzZeta.hurwitzZeta ((1 / 10 : ℝ) : UnitAddCircle) 2 +
          HurwitzZeta.hurwitzZeta ((9 / 10 : ℝ) : UnitAddCircle) 2 +
          HurwitzZeta.hurwitzZeta ((3 / 10 : ℝ) : UnitAddCircle) 2 +
          HurwitzZeta.hurwitzZeta ((7 / 10 : ℝ) : UnitAddCircle) 2).re - 100))) := by
  rw [hurwitzZeta_ten_units_sum_re]
  have hlim_eq :
      (1 / 400 : ℝ) * (12 * Real.pi ^ 2 - 100) = (1 / 4 : ℝ) * (3 * Real.pi ^ 2 / 25 - 1) := by
    ring
  rw [hlim_eq]
  let g : ℕ → ℝ → ℝ := fun a x ↦
    (((Nat.primesLE ⌊x / (a : ℝ) ^ 2⌋₊).filter
      (fun p ↦ p % 10 = if a % 10 = 1 ∨ a % 10 = 9 then 1 else 9)).card : ℝ)
  have hsum : Tendsto (fun x : ℝ ↦
      (∑ a ∈ (Finset.Icc 2 ⌊Real.sqrt (x / 2)⌋₊).filter (fun a ↦ Nat.Coprime a 10), g a x) /
        (x / Real.log x)) atTop (𝓝 ((1 / 4 : ℝ) * (3 * Real.pi ^ 2 / 25 - 1))) := by
    refine tendsto_coprime10_sum_div g (1 / 4) (by norm_num) (fun _ _ ↦ by positivity) ?_ ?_
    · intro a x _
      have hc := Finset.card_le_card (Finset.filter_subset
        (fun p ↦ p % 10 = if a % 10 = 1 ∨ a % 10 = 9 then 1 else 9)
        (Nat.primesLE ⌊x / (a : ℝ) ^ 2⌋₊))
      rw [Nat.primesLE_card_eq_primeCounting] at hc
      simpa [g] using (Nat.cast_le (α := ℝ)).mpr hc
    · intro a ha2 _
      have ha_sq_pos : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
      let r : ℕ := if a % 10 = 1 ∨ a % 10 = 9 then 1 else 9
      have hr_unit : IsUnit (r : ZMod 10) := by
        dsimp only [r]
        split_ifs <;> decide
      have hr_mod : r % 10 = r := by
        dsimp only [r]
        split_ifs <;> decide
      have h1 : Tendsto (fun x : ℝ ↦
          (((Nat.primesLE ⌊x / (a : ℝ) ^ 2⌋₊).filter (fun p ↦ p % 10 = r)).card : ℝ) /
            ((x / (a : ℝ) ^ 2) / Real.log (x / (a : ℝ) ^ 2))) atTop (𝓝 (1 / 4 : ℝ)) := by
        have hcomp :=
          (tendsto_primesCongruent_card_div r hr_unit).comp (tendsto_id.atTop_div_const ha_sq_pos)
        rw [hr_mod] at hcomp
        exact hcomp
      have hprod : Tendsto (fun x : ℝ ↦ g a x / (x / Real.log x))
          atTop (𝓝 ((1 / 4 : ℝ) * (1 / (a : ℝ) ^ 2))) := by
        refine (h1.mul (tendsto_div_log_scaled ((a : ℝ) ^ 2) ha_sq_pos)).congr' ?_
        filter_upwards [eventually_gt_atTop (max 2 (Real.exp 1 * (a : ℝ) ^ 2))] with x hx
        have hx2 : 2 < x := lt_of_le_of_lt (le_max_left _ _) hx
        have hx_exp : Real.exp 1 * (a : ℝ) ^ 2 < x := lt_of_le_of_lt (le_max_right _ _) hx
        have hxc : Real.exp 1 < x / (a : ℝ) ^ 2 := (lt_div_iff₀ ha_sq_pos).mpr hx_exp
        have hlogxc : Real.log (x / (a : ℝ) ^ 2) ≠ 0 :=
          (Real.log_pos (lt_trans (by linarith [Real.add_one_le_exp 1]) hxc)).ne'
        have hdiv_ne : (x / (a : ℝ) ^ 2) / Real.log (x / (a : ℝ) ^ 2) ≠ 0 :=
          div_ne_zero (_root_.div_pos (by linarith) ha_sq_pos).ne' hlogxc
        dsimp only [Function.comp_apply, Pi.mul_apply, g, r]
        exact div_mul_div_cancel₀ hdiv_ne
      rwa [mul_one_div] at hprod
  have hLE : Tendsto (fun x : ℝ ↦
      (((spLEFinset ⌊x⌋₊).filter (fun m ↦ m % 10 = 1)).card : ℝ) / (x / Real.log x))
      atTop (𝓝 ((1 / 4 : ℝ) * (3 * Real.pi ^ 2 / 25 - 1))) := by
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [spLELastDigitOne_eq_sum x hx]
  simpa [spBelowLastDigitOneCount_def] using
    tendsto_below_of_tendsto_LE_filter (fun m ↦ m % 10 = 1) hLE

/-- Refutation of `(1 / 400) * (ζ(2, 1/10) + ζ(2, 9/10) + ζ(2, 3/10) + ζ(2, 7/10) - 4)` as the
limiting density of SP numbers ending in `1`: that constant (`(3 * π^2 - 1) / 100 ≈ 0.2861`)
strictly exceeds `3 * π^2 / 25 - 1 ≈ 0.1844`, the density of all SP numbers coprime to `10`. -/
theorem not_tendsto_spBelowLastDigitOneCount_paper_formula :
    ¬ Tendsto (fun x : ℝ ↦ (spBelowLastDigitOneCount x : ℝ) / (x / Real.log x)) atTop
      (𝓝 ((1 / 400 : ℝ) *
        ((HurwitzZeta.hurwitzZeta ((1 / 10 : ℝ) : UnitAddCircle) 2 +
          HurwitzZeta.hurwitzZeta ((9 / 10 : ℝ) : UnitAddCircle) 2 +
          HurwitzZeta.hurwitzZeta ((3 / 10 : ℝ) : UnitAddCircle) 2 +
          HurwitzZeta.hurwitzZeta ((7 / 10 : ℝ) : UnitAddCircle) 2).re - 4))) := by
  intro hlim
  rw [hurwitzZeta_ten_units_sum_re] at hlim
  have hle : (fun x : ℝ ↦ (spBelowLastDigitOneCount x : ℝ) / (x / Real.log x)) ≤ᶠ[atTop]
      (fun x : ℝ ↦ (spBelowCoprime10Count x : ℝ) / (x / Real.log x)) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    gcongr
    exact spBelowLastDigitOneCount_le_spBelowCoprime10Count x
  have hlim_le := le_of_tendsto_of_tendsto hlim tendsto_spBelowCoprime10Count_div hle
  have h0 := Real.pi_pos
  have h1 := Real.pi_lt_d4
  nlinarith

end Papers.arxiv_2210_04622
