module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Buzek, Junaid Hasan, Jason Liu, Michael Naehrig, and Anthony Vigil, "Finding twin smooth
integers by solving Pell equations", arXiv:2211.04315 (v1), https://arxiv.org/abs/2211.04315.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Simple Continued Fractions and Convergents of `√D`

This module formalizes the simple continued fraction expansion `cfQuot D i` and convergent
sequences `cfNum D i`, `cfDen D i` of `√D` from Subsection 2.2 of Buzek, Hasan, Liu, Naehrig, and
Vigil, *Finding twin smooth integers by solving Pell equations* (`arXiv:2211.04315v1`).

## Main declarations

* `Papers.arxiv_2211_04315.cfQuot`: the `i`-th partial quotient `aᵢ` of `√D`.
* `Papers.arxiv_2211_04315.cfNum`, `Papers.arxiv_2211_04315.cfDen`: the `i`-th convergent
  numerator `Aᵢ` and denominator `Bᵢ` of `√D`, bridged to `GenContFract.of (Real.sqrt D)`.
* `Papers.arxiv_2211_04315.cfNum_one`, `Papers.arxiv_2211_04315.cfDen_one`,
  `Papers.arxiv_2211_04315.cfNum_add_two`, `Papers.arxiv_2211_04315.cfDen_add_two`:
  convergent recurrence relations and coprimality (`cfNum_coprime_cfDen`).
* `Papers.arxiv_2211_04315.cfDen_lt_succ`, `Papers.arxiv_2211_04315.cfNum_lt_succ`,
  `Papers.arxiv_2211_04315.cfNum_strictMono`, `Papers.arxiv_2211_04315.fib_succ_le_cfDen`,
  `Papers.arxiv_2211_04315.fib_succ_le_cfNum`: monotonicity and Fibonacci lower bounds.

## Source correspondence

* `pell-twins.tex`, Subsection 2.2 (`\label{sec:cf}`, lines
  225–243): partial quotients `aᵢ`, convergents `Aᵢ / Bᵢ`, recurrence relations, strict
  monotonicity, and Fibonacci lower bounds.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_04315

/-! ### Partial Quotients and Convergents of `√D` -/

/-- The `i`-th partial quotient `aᵢ` in the simple continued fraction expansion of `√D`. -/
noncomputable def cfQuot (D : ℕ) (i : ℕ) : ℤ :=
  ((GenContFract.IntFractPair.stream (Real.sqrt D) i).map
    GenContFract.IntFractPair.b).getD 0

/-- Definitional equation for `cfQuot D i`. -/
theorem cfQuot_def (D i : ℕ) :
    cfQuot D i = ((GenContFract.IntFractPair.stream (Real.sqrt D) i).map
      GenContFract.IntFractPair.b).getD 0 := by
  rfl

@[simp, grind =]
theorem cfQuot_zero (D : ℕ) : cfQuot D 0 = ⌊Real.sqrt D⌋ := by
  rfl

/-- For non-square `D`, `√D` is irrational. -/
theorem irrational_sqrt_of_not_isSquare {D : ℕ} (hD : ¬ IsSquare D) :
    Irrational (Real.sqrt D) :=
  irrational_sqrt_natCast_iff.mpr hD

/-- Any non-square natural number `D` satisfies `2 ≤ D`. -/
theorem two_le_of_not_isSquare {D : ℕ} (hD : ¬ IsSquare D) : 2 ≤ D := by
  by_contra h
  have hlt : D < 2 := Nat.lt_of_not_le h
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | rfl
  · obtain rfl : D = 0 := Nat.lt_one_iff.mp h0
    exact hD ⟨0, rfl⟩
  · exact hD ⟨1, rfl⟩

/-- For non-square `D`, the integer-fractional stream of `√D` never terminates. -/
theorem stream_ne_none_of_not_isSquare {D : ℕ} (hD : ¬ IsSquare D) (i : ℕ) :
    GenContFract.IntFractPair.stream (Real.sqrt D) i ≠ none := by
  cases i with
  | zero => simp [GenContFract.IntFractPair.stream]
  | succ k =>
    intro hnone
    have hterm : (GenContFract.of (Real.sqrt D)).Terminates :=
      ⟨k, GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr hnone⟩
    obtain ⟨q, hq⟩ := (GenContFract.terminates_iff_rat (Real.sqrt D)).mp hterm
    exact irrational_sqrt_of_not_isSquare hD ⟨q, hq.symm⟩

/-- For non-square `D`, `IntFractPair.stream (Real.sqrt D) i` equals
`some p` with `p.b = cfQuot D i`. -/
theorem exists_stream_some_of_not_isSquare {D : ℕ} (hD : ¬ IsSquare D) (i : ℕ) :
    ∃ p : GenContFract.IntFractPair ℝ,
      GenContFract.IntFractPair.stream (Real.sqrt D) i = some p ∧ p.b = cfQuot D i := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp (stream_ne_none_of_not_isSquare hD i)
  refine ⟨p, hp, ?_⟩
  simp [cfQuot_def, hp]

/-- For non-square `D`, the `k`-th partial denominator of `GenContFract.of (√D)` equals
`cfQuot D (k + 1)`. -/
theorem gcf_partDens_get?_eq_some {D : ℕ} (hD : ¬ IsSquare D) (k : ℕ) :
    (GenContFract.of (Real.sqrt D)).partDens.get? k = some (cfQuot D (k + 1) : ℝ) := by
  obtain ⟨p, hp, hpb⟩ := exists_stream_some_of_not_isSquare hD (k + 1)
  have hs := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream hp
  rw [GenContFract.partDen_eq_s_b hs, hpb]

/-- For non-square `D`, the zeroth partial quotient `a₀ = ⌊√D⌋` is positive. -/
theorem cfQuot_zero_pos {D : ℕ} (hD : ¬ IsSquare D) : 0 < cfQuot D 0 := by
  have h2 : (1 : ℝ) < D := by exact_mod_cast (two_le_of_not_isSquare hD)
  have h1 : (1 : ℝ) < Real.sqrt D := by
    simpa using Real.sqrt_lt_sqrt zero_le_one h2
  rw [cfQuot_zero]
  exact Int.floor_pos.mpr h1.le

/-- For non-square `D` and `i ≥ 1`, the partial quotient `aᵢ` satisfies `1 ≤ aᵢ`. -/
theorem one_le_cfQuot_of_pos {D : ℕ} (hD : ¬ IsSquare D) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ cfQuot D i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
  obtain ⟨p, hp, hpb⟩ := exists_stream_some_of_not_isSquare hD (k + 1)
  rw [← hpb]
  exact GenContFract.IntFractPair.one_le_succ_nth_stream_b hp

/-- For non-square `D`, every partial quotient `aᵢ` (`i ≥ 0`) satisfies `1 ≤ aᵢ`. -/
theorem one_le_cfQuot {D : ℕ} (hD : ¬ IsSquare D) (i : ℕ) : 1 ≤ cfQuot D i := by
  cases i with
  | zero => exact cfQuot_zero_pos hD
  | succ k => exact one_le_cfQuot_of_pos hD (Nat.succ_pos k)

/-- For non-square `D`, every entry of `(GenContFract.of (√D)).partDens` is a positive integer
at least `1`. -/
theorem gcf_partDens_pos {D : ℕ} (hD : ¬ IsSquare D) {k : ℕ} {b : ℝ}
    (hb : (GenContFract.of (Real.sqrt D)).partDens.get? k = some b) :
    ∃ z : ℤ, 1 ≤ z ∧ b = (z : ℝ) := by
  rw [gcf_partDens_get?_eq_some hD k, Option.some.injEq] at hb
  exact ⟨cfQuot D (k + 1), one_le_cfQuot_of_pos hD (Nat.succ_pos k), hb.symm⟩

private lemma one_le_natAbs_cfQuot {D : ℕ} (hD : ¬ IsSquare D) (i : ℕ) :
    1 ≤ Int.natAbs (cfQuot D i) := by
  have h1 : 1 ≤ cfQuot D i := one_le_cfQuot hD i
  have habs : ((cfQuot D i).natAbs : ℤ) = cfQuot D i :=
    Int.ofNat_natAbs_of_nonneg (le_trans zero_le_one h1)
  omega

/-- Auxiliary continuant pair `(Aₙ₋₁, Bₙ₋₁)` in `ℕ × ℕ` for the simple continued fraction of
`√D`. -/
noncomputable def cfContsAux (D : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | 1 => ((cfQuot D 0).natAbs, 1)
  | n + 2 =>
    match GenContFract.IntFractPair.stream (Real.sqrt D) (n + 1) with
    | none => cfContsAux D (n + 1)
    | some p =>
      (p.b.natAbs * (cfContsAux D (n + 1)).1 + (cfContsAux D n).1,
       p.b.natAbs * (cfContsAux D (n + 1)).2 + (cfContsAux D n).2)

@[simp, grind =]
theorem cfContsAux_zero (D : ℕ) : cfContsAux D 0 = (1, 0) := by
  rfl

@[simp, grind =]
theorem cfContsAux_one (D : ℕ) : cfContsAux D 1 = ((cfQuot D 0).natAbs, 1) := by
  rfl

/-- Recurrence equation for `cfContsAux D (n + 2)`. -/
theorem cfContsAux_add_two (D n : ℕ) :
    cfContsAux D (n + 2) =
      match GenContFract.IntFractPair.stream (Real.sqrt D) (n + 1) with
      | none => cfContsAux D (n + 1)
      | some p =>
        (p.b.natAbs * (cfContsAux D (n + 1)).1 + (cfContsAux D n).1,
         p.b.natAbs * (cfContsAux D (n + 1)).2 + (cfContsAux D n).2) := by
  rfl

/-- The `i`-th convergent numerator `Aᵢ` in the simple continued fraction expansion of `√D`. -/
noncomputable def cfNum (D i : ℕ) : ℕ :=
  (cfContsAux D (i + 1)).1

/-- Definitional equation for `cfNum D i`. -/
theorem cfNum_def (D i : ℕ) : cfNum D i = (cfContsAux D (i + 1)).1 := by
  rfl

/-- The `i`-th convergent denominator `Bᵢ` in the simple continued fraction expansion of `√D`. -/
noncomputable def cfDen (D i : ℕ) : ℕ :=
  (cfContsAux D (i + 1)).2

/-- Definitional equation for `cfDen D i`. -/
theorem cfDen_def (D i : ℕ) : cfDen D i = (cfContsAux D (i + 1)).2 := by
  rfl

@[simp, grind =]
theorem cfNum_zero (D : ℕ) : cfNum D 0 = Int.natAbs (cfQuot D 0) := by
  rfl

@[simp, grind =]
theorem cfDen_zero (D : ℕ) : cfDen D 0 = 1 := by
  rfl

private lemma coe_cfContsAux_eq_gcf_contsAux (D n : ℕ) :
    ((cfContsAux D n).1 : ℝ) = ((GenContFract.of (Real.sqrt D)).contsAux n).a ∧
      ((cfContsAux D n).2 : ℝ) = ((GenContFract.of (Real.sqrt D)).contsAux n).b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp [cfContsAux]
    · have h0 : (0 : ℤ) ≤ cfQuot D 0 := Int.floor_nonneg.mpr (Real.sqrt_nonneg D)
      have habs : ((cfQuot D 0).natAbs : ℝ) = (cfQuot D 0 : ℝ) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg h0]
      simp only [Nat.zero_add, cfContsAux_one, GenContFract.first_contAux_eq_h_one,
        GenContFract.of_h_eq_floor, cfQuot_zero, Nat.cast_one]
      exact ⟨habs, trivial⟩
    · obtain ⟨ih1a, ih1b⟩ := ih (n + 1) (Nat.lt_add_one (n + 1))
      obtain ⟨ih0a, ih0b⟩ := ih n (Nat.lt_trans (Nat.lt_add_one n) (Nat.lt_add_one (n + 1)))
      cases hstream : GenContFract.IntFractPair.stream (Real.sqrt D) (n + 1) with
      | none =>
        have hterm : (GenContFract.of (Real.sqrt D)).TerminatedAt n :=
          GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr hstream
        have hstab :
            (GenContFract.of (Real.sqrt D)).contsAux (n + 2) =
              (GenContFract.of (Real.sqrt D)).contsAux (n + 1) :=
          GenContFract.contsAux_stable_of_terminated (n + 1).le_succ hterm
        simp [cfContsAux, hstream, hstab, ih1a, ih1b]
      | some p =>
        have hs := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream hstream
        have hrec := GenContFract.contsAux_recurrence hs rfl rfl
        have hp0 : (0 : ℤ) ≤ p.b :=
          le_trans zero_le_one (GenContFract.IntFractPair.one_le_succ_nth_stream_b hstream)
        have habs : (p.b.natAbs : ℝ) = (p.b : ℝ) := by
          rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hp0]
        simp only [cfContsAux, hstream, hrec]
        constructor
        · push_cast
          rw [habs, ih1a, ih0a]
          ring
        · push_cast
          rw [habs, ih1b, ih0b]
          ring

/-- Casting `cfNum D i` to `ℝ` equals `(GenContFract.of (Real.sqrt D)).nums i`. -/
theorem coe_cfNum_eq_gcf_nums (D i : ℕ) :
    (cfNum D i : ℝ) = (GenContFract.of (Real.sqrt D)).nums i := by
  rw [cfNum_def, GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux]
  exact (coe_cfContsAux_eq_gcf_contsAux D (i + 1)).1

/-- Casting `cfDen D i` to `ℝ` equals `(GenContFract.of (Real.sqrt D)).dens i`. -/
theorem coe_cfDen_eq_gcf_dens (D i : ℕ) :
    (cfDen D i : ℝ) = (GenContFract.of (Real.sqrt D)).dens i := by
  rw [cfDen_def, GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux]
  exact (coe_cfContsAux_eq_gcf_contsAux D (i + 1)).2

/-- The `i`-th convergent `(cfNum D i : ℚ) / (cfDen D i : ℚ)` agrees with
`(GenContFract.of (Real.sqrt D)).convs i`. -/
theorem cfNum_div_cfDen_eq_gcf_convs (D i : ℕ) :
    (((cfNum D i : ℚ) / (cfDen D i : ℚ) : ℚ) : ℝ) =
      (GenContFract.of (Real.sqrt D)).convs i := by
  rw [GenContFract.conv_eq_num_div_den, ← coe_cfNum_eq_gcf_nums, ← coe_cfDen_eq_gcf_dens]
  push_cast
  rfl

/-- Coprimality criterion from an integer Bézout relation `a * x + b * y = 1`. -/
theorem nat_coprime_of_int_linear {x y : ℕ} (a b : ℤ)
    (h : a * (x : ℤ) + b * (y : ℤ) = 1) : Nat.Coprime x y := by
  refine Nat.coprime_of_dvd fun k hk hkx hky ↦ ?_
  have hkx' : (k : ℤ) ∣ (x : ℤ) := Int.natCast_dvd_natCast.mpr hkx
  have hky' : (k : ℤ) ∣ (y : ℤ) := Int.natCast_dvd_natCast.mpr hky
  have hk1 : (k : ℤ) ∣ 1 :=
    h ▸ dvd_add (dvd_mul_of_dvd_right hkx' a) (dvd_mul_of_dvd_right hky' b)
  exact hk.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hk1))

private lemma cfContsAux_det_aux (D n : ℕ) :
    (GenContFract.IntFractPair.stream (Real.sqrt D) n = none →
      cfContsAux D (n + 1) = cfContsAux D n) ∧
    (GenContFract.IntFractPair.stream (Real.sqrt D) n ≠ none →
      ((cfContsAux D n).1 : ℤ) * ((cfContsAux D (n + 1)).2 : ℤ) -
        ((cfContsAux D n).2 : ℤ) * ((cfContsAux D (n + 1)).1 : ℤ) = (-1) ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun h ↦ by simp [GenContFract.IntFractPair.stream] at h, fun _ ↦ ?_⟩
    simp
  | succ n ih =>
    constructor
    · intro hnone
      simp [cfContsAux, hnone]
    · intro hne
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hne
      have hne_n : GenContFract.IntFractPair.stream (Real.sqrt D) n ≠ none := by
        intro hnone_n
        exact hne (GenContFract.IntFractPair.stream_isSeq (Real.sqrt D) hnone_n)
      have hdet := ih.2 hne_n
      simp only [cfContsAux, hp]
      push_cast
      linear_combination -hdet

private lemma cfContsAux_coprime (D n : ℕ) :
    Nat.Coprime (cfContsAux D n).1 (cfContsAux D n).2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases hstream : GenContFract.IntFractPair.stream (Real.sqrt D) n with
    | none =>
      rw [(cfContsAux_det_aux D n).1 hstream]
      exact ih
    | some p =>
      have hne : GenContFract.IntFractPair.stream (Real.sqrt D) n ≠ none := by simp [hstream]
      have hdet := (cfContsAux_det_aux D n).2 hne
      refine nat_coprime_of_int_linear
        (-((-1) ^ n * ((cfContsAux D n).2 : ℤ))) ((-1) ^ n * ((cfContsAux D n).1 : ℤ)) ?_
      calc
        -((-1) ^ n * ((cfContsAux D n).2 : ℤ)) * ((cfContsAux D (n + 1)).1 : ℤ) +
            (-1) ^ n * ((cfContsAux D n).1 : ℤ) * ((cfContsAux D (n + 1)).2 : ℤ)
          = (-1) ^ n * (((cfContsAux D n).1 : ℤ) * ((cfContsAux D (n + 1)).2 : ℤ) -
              ((cfContsAux D n).2 : ℤ) * ((cfContsAux D (n + 1)).1 : ℤ)) := by ring
        _ = (-1) ^ n * (-1) ^ n := by rw [hdet]
        _ = ((-1 : ℤ) * (-1)) ^ n := by rw [mul_pow]
        _ = 1 := by norm_num

/-- For all `D` and `i`, the convergent numerator `cfNum D i` and denominator `cfDen D i` are
coprime. -/
theorem cfNum_coprime_cfDen (D i : ℕ) : Nat.Coprime (cfNum D i) (cfDen D i) :=
  cfContsAux_coprime D (i + 1)

/-- For non-square `D`, `cfNum D 1 = Int.natAbs (cfQuot D 1) * cfNum D 0 + 1`. -/
theorem cfNum_one {D : ℕ} (hD : ¬ IsSquare D) :
    cfNum D 1 = Int.natAbs (cfQuot D 1) * cfNum D 0 + 1 := by
  obtain ⟨p, hp, hpb⟩ := exists_stream_some_of_not_isSquare hD 1
  simp [cfNum_def, cfContsAux, hp, hpb]

/-- For non-square `D`, `cfDen D 1 = Int.natAbs (cfQuot D 1)`. -/
theorem cfDen_one {D : ℕ} (hD : ¬ IsSquare D) :
    cfDen D 1 = Int.natAbs (cfQuot D 1) := by
  obtain ⟨p, hp, hpb⟩ := exists_stream_some_of_not_isSquare hD 1
  simp [cfDen_def, cfContsAux, hp, hpb]

/-- For non-square `D`, `cfNum D (i + 2) = Int.natAbs (cfQuot D (i + 2)) * cfNum D (i + 1) +
cfNum D i`. -/
theorem cfNum_add_two {D : ℕ} (hD : ¬ IsSquare D) (i : ℕ) :
    cfNum D (i + 2) = Int.natAbs (cfQuot D (i + 2)) * cfNum D (i + 1) + cfNum D i := by
  obtain ⟨p, hp, hpb⟩ := exists_stream_some_of_not_isSquare hD (i + 2)
  simp [cfNum_def, cfContsAux, hp, hpb]

/-- For non-square `D`, `cfDen D (i + 2) = Int.natAbs (cfQuot D (i + 2)) * cfDen D (i + 1) +
cfDen D i`. -/
theorem cfDen_add_two {D : ℕ} (hD : ¬ IsSquare D) (i : ℕ) :
    cfDen D (i + 2) = Int.natAbs (cfQuot D (i + 2)) * cfDen D (i + 1) + cfDen D i := by
  obtain ⟨p, hp, hpb⟩ := exists_stream_some_of_not_isSquare hD (i + 2)
  simp [cfDen_def, cfContsAux, hp, hpb]

private lemma cfContsAux_snd_pos (D n : ℕ) (hn : 1 ≤ n) : 0 < (cfContsAux D n).2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · omega
    · simp
    · cases hstream : GenContFract.IntFractPair.stream (Real.sqrt D) (n + 1) with
      | none =>
        simp only [cfContsAux, hstream]
        exact ih (n + 1) (Nat.lt_add_one (n + 1)) (Nat.succ_pos n)
      | some p =>
        simp only [cfContsAux, hstream]
        have hp1 : 1 ≤ p.b.natAbs := by
          have := GenContFract.IntFractPair.one_le_succ_nth_stream_b hstream
          omega
        have hpos := ih (n + 1) (Nat.lt_add_one (n + 1)) (Nat.succ_pos n)
        exact Nat.add_pos_left (Nat.mul_pos hp1 hpos) _

/-- Every convergent denominator `cfDen D i` is positive. -/
theorem cfDen_pos (D i : ℕ) : 0 < cfDen D i :=
  cfContsAux_snd_pos D (i + 1) (Nat.succ_pos i)

/-- For non-square `D`, every convergent numerator `cfNum D i` is positive. -/
theorem cfNum_pos {D : ℕ} (hD : ¬ IsSquare D) (i : ℕ) : 0 < cfNum D i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | i
    · rw [cfNum_zero]
      exact one_le_natAbs_cfQuot hD 0
    · rw [cfNum_one hD]
      exact Nat.add_pos_right _ zero_lt_one
    · rw [cfNum_add_two hD]
      exact Nat.add_pos_right _ (ih i (Nat.lt_trans (Nat.lt_add_one i) (Nat.lt_add_one (i + 1))))

/-- For non-square `D`, `cfDen D 0 ≤ cfDen D 1`. -/
theorem cfDen_zero_le_one {D : ℕ} (hD : ¬ IsSquare D) : cfDen D 0 ≤ cfDen D 1 := by
  rw [cfDen_zero, cfDen_one hD]
  exact one_le_natAbs_cfQuot hD 1

/-- For non-square `D` and `1 ≤ i`, `cfDen D i < cfDen D (i + 1)`. -/
theorem cfDen_lt_succ {D : ℕ} (hD : ¬ IsSquare D) {i : ℕ} (hi : 1 ≤ i) :
    cfDen D i < cfDen D (i + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
  rw [cfDen_add_two hD]
  have hq : 1 ≤ Int.natAbs (cfQuot D (k + 2)) := one_le_natAbs_cfQuot hD (k + 2)
  have hmul : cfDen D (k + 1) ≤ Int.natAbs (cfQuot D (k + 2)) * cfDen D (k + 1) :=
    Nat.le_mul_of_pos_left _ hq
  have hpos : 0 < cfDen D k := cfDen_pos D k
  omega

/-- For non-square `D`, `cfNum D 0 ≤ cfNum D 1`. -/
theorem cfNum_zero_le_one {D : ℕ} (hD : ¬ IsSquare D) : cfNum D 0 ≤ cfNum D 1 := by
  rw [cfNum_one hD]
  have h1 : 1 ≤ Int.natAbs (cfQuot D 1) := one_le_natAbs_cfQuot hD 1
  have hmul : cfNum D 0 ≤ Int.natAbs (cfQuot D 1) * cfNum D 0 := Nat.le_mul_of_pos_left _ h1
  omega

/-- For non-square `D`, `cfNum D i < cfNum D (i + 1)` for all `i : ℕ`. -/
theorem cfNum_lt_succ {D : ℕ} (hD : ¬ IsSquare D) (i : ℕ) :
    cfNum D i < cfNum D (i + 1) := by
  cases i with
  | zero =>
    rw [cfNum_one hD]
    have h1 : 1 ≤ Int.natAbs (cfQuot D 1) := one_le_natAbs_cfQuot hD 1
    have hmul : cfNum D 0 ≤ Int.natAbs (cfQuot D 1) * cfNum D 0 := Nat.le_mul_of_pos_left _ h1
    omega
  | succ k =>
    rw [cfNum_add_two hD]
    have hq : 1 ≤ Int.natAbs (cfQuot D (k + 2)) := one_le_natAbs_cfQuot hD (k + 2)
    have hmul : cfNum D (k + 1) ≤ Int.natAbs (cfQuot D (k + 2)) * cfNum D (k + 1) :=
      Nat.le_mul_of_pos_left _ hq
    have hpos : 0 < cfNum D k := cfNum_pos hD k
    omega

/-- For non-square `D`, `cfNum D` is strictly increasing. -/
theorem cfNum_strictMono {D : ℕ} (hD : ¬ IsSquare D) : StrictMono (cfNum D) :=
  strictMono_nat_of_lt_succ (cfNum_lt_succ hD)

/-- For non-square `D`, the convergent denominators satisfy the Fibonacci lower bound
`Nat.fib (i + 1) ≤ cfDen D i`. -/
theorem fib_succ_le_cfDen {D : ℕ} (hD : ¬ IsSquare D) (i : ℕ) :
    Nat.fib (i + 1) ≤ cfDen D i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | i
    · simp
    · rw [cfDen_one hD]
      have h1 := one_le_natAbs_cfQuot hD 1
      norm_num
      exact h1
    · rw [Nat.fib_add_two, cfDen_add_two hD]
      have ih0 := ih i (Nat.lt_trans (Nat.lt_add_one i) (Nat.lt_add_one (i + 1)))
      have ih1 := ih (i + 1) (Nat.lt_add_one (i + 1))
      have hq : 1 ≤ Int.natAbs (cfQuot D (i + 2)) := one_le_natAbs_cfQuot hD (i + 2)
      have hmul : cfDen D (i + 1) ≤ Int.natAbs (cfQuot D (i + 2)) * cfDen D (i + 1) :=
        Nat.le_mul_of_pos_left _ hq
      omega

/-- For non-square `D`, the convergent numerators satisfy the Fibonacci lower bound
`Nat.fib (i + 1) ≤ cfNum D i`. -/
theorem fib_succ_le_cfNum {D : ℕ} (hD : ¬ IsSquare D) (i : ℕ) :
    Nat.fib (i + 1) ≤ cfNum D i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | i
    · simp only [Nat.reduceAdd, Nat.fib_one, cfNum_zero]
      exact one_le_natAbs_cfQuot hD 0
    · rw [cfNum_one hD]
      have h0 := cfNum_pos hD 0
      have h1 : 1 ≤ Int.natAbs (cfQuot D 1) := one_le_natAbs_cfQuot hD 1
      have hmul : 1 ≤ Int.natAbs (cfQuot D 1) * cfNum D 0 := Nat.mul_pos h1 h0
      simp only [Nat.reduceAdd, Nat.fib_two]
      omega
    · rw [Nat.fib_add_two, cfNum_add_two hD]
      have ih0 := ih i (Nat.lt_trans (Nat.lt_add_one i) (Nat.lt_add_one (i + 1)))
      have ih1 := ih (i + 1) (Nat.lt_add_one (i + 1))
      have hq : 1 ≤ Int.natAbs (cfQuot D (i + 2)) := one_le_natAbs_cfQuot hD (i + 2)
      have hmul : cfNum D (i + 1) ≤ Int.natAbs (cfQuot D (i + 2)) * cfNum D (i + 1) :=
        Nat.le_mul_of_pos_left _ hq
      omega

end Papers.arxiv_2211_04315
