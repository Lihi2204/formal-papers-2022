module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Buzek, Junaid Hasan, Jason Liu, Michael Naehrig, and Anthony Vigil, "Finding twin smooth
integers by solving Pell equations", arXiv:2211.04315 (v1), https://arxiv.org/abs/2211.04315.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Papers.arxiv_2211_04315.ContinuedFractions

import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Rosen's Continued Fraction Recurrence and Pell Convergents

This module formalizes Rosen's integer recurrence `(Pₖ, Qₖ, aₖ)` for the simple continued fraction
of `√D`, the convergent theorem for Pell equations `x^2 - D * y^2 = 1`, and the bounded search
cutoff from Subsection 2.2 of Buzek, Hasan, Liu, Naehrig, and Vigil, *Finding twin smooth integers
by solving Pell equations* (`arXiv:2211.04315v1`).

## Main declarations

* `Papers.arxiv_2211_04315.cfCompleteQuot`: the `k`-th complete quotient `ξₖ` of `√D`.
* `Papers.arxiv_2211_04315.rosenCFNext`, `Papers.arxiv_2211_04315.rosenCFStep`: Rosen's
  integer triple `(Pₖ, Qₖ, aₖ)` with `0 < Qₖ`, `Qₖ ∣ D - Pₖ^2`, and `(rosenCFStep D k).2.2 =
  cfQuot D k`.
* `Papers.arxiv_2211_04315.exists_cfConvergent_eq_of_pell_sol`,
  `Papers.arxiv_2211_04315.exists_convergent_eq_of_pell_sol`,
  `Papers.arxiv_2211_04315.exists_cfConvergent_eq_of_int_pell_sol`: every positive solution
  `(x, y)` to `x^2 - D * y^2 = 1` for non-square `D > 0` is a convergent `Aᵢ / Bᵢ` of `√D`.
* `Papers.arxiv_2211_04315.pell_sol_le_of_cfNum_gt`,
  `Papers.arxiv_2211_04315.fib_le_of_first_cfNum_gt`,
  `Papers.arxiv_2211_04315.exists_first_cfNum_gt`: bounded search cutoff and Fibonacci bound on
  the cutoff index.
* `Papers.arxiv_2211_04315.cfConvergents_two_examples`,
  `Papers.arxiv_2211_04315.cfConvergent_seven_example`: concrete convergent evaluations at `D = 2`
  and `D = 7`.

## Source correspondence

* `pell-twins.tex`, Subsection 2.2 (`\label{sec:cf}`, lines
  244–260): Rosen's integer recurrence (`\cite[Theorem 10.19]{Rosen}`), Theorem 2, and the
  bounded search cutoff.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_04315

/-- The `i`-th convergent `(cfNum D i : ℚ) / (cfDen D i : ℚ)` equals
`(Real.sqrt D).convergent i`. -/
theorem cfNum_div_cfDen_eq_convergent (D i : ℕ) :
    (cfNum D i : ℚ) / (cfDen D i : ℚ) = (Real.sqrt D).convergent i := by
  apply Rat.cast_injective (α := ℝ)
  rw [cfNum_div_cfDen_eq_gcf_convs, Real.convs_eq_convergent]

/-! ### Rosen's Integer Recurrence for Continued Fractions of `√D` -/

/-- The `k`-th complete quotient `ξₖ` in the continued fraction expansion of `√D`, starting at
`ξ₀ = √D` and iterating `ξₖ₊₁ = (Int.fract ξₖ)⁻¹`. -/
noncomputable def cfCompleteQuot (D k : ℕ) : ℝ :=
  (fun x : ℝ ↦ (Int.fract x)⁻¹)^[k] (Real.sqrt D)

/-- Definitional equation for `cfCompleteQuot D k`. -/
theorem cfCompleteQuot_def (D k : ℕ) :
    cfCompleteQuot D k = (fun x : ℝ ↦ (Int.fract x)⁻¹)^[k] (Real.sqrt D) := by
  rfl

@[simp, grind =]
theorem cfCompleteQuot_zero (D : ℕ) : cfCompleteQuot D 0 = Real.sqrt D := by
  rfl

@[simp, grind =]
theorem cfCompleteQuot_succ (D k : ℕ) :
    cfCompleteQuot D (k + 1) = (Int.fract (cfCompleteQuot D k))⁻¹ :=
  Function.iterate_succ_apply' _ _ _

/-- For non-square `D`, `IntFractPair.stream (Real.sqrt D) k` equals
`some (IntFractPair.of (cfCompleteQuot D k))`. -/
theorem stream_eq_of_completeQuot {D : ℕ} (hD : ¬ IsSquare D) (k : ℕ) :
    GenContFract.IntFractPair.stream (Real.sqrt D) k =
      some (GenContFract.IntFractPair.of (cfCompleteQuot D k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hne : GenContFract.IntFractPair.stream (Real.sqrt D) (k + 1) ≠ none :=
      stream_ne_none_of_not_isSquare hD (k + 1)
    have hfr : Int.fract (cfCompleteQuot D k) ≠ 0 := by
      intro hz
      apply hne
      rw [GenContFract.IntFractPair.stream, ih]
      simp [GenContFract.IntFractPair.of, hz]
    rw [GenContFract.IntFractPair.stream_succ_of_some ih hfr, cfCompleteQuot_succ]
    rfl

/-- For non-square `D`, the `k`-th partial quotient `cfQuot D k` equals
`⌊cfCompleteQuot D k⌋`. -/
theorem cfQuot_eq_floor_completeQuot {D : ℕ} (hD : ¬ IsSquare D) (k : ℕ) :
    cfQuot D k = ⌊cfCompleteQuot D k⌋ := by
  rw [cfQuot_def, stream_eq_of_completeQuot hD k]
  rfl

/-- Single transition step `(Pₖ, Qₖ, aₖ) ↦ (Pₖ₊₁, Qₖ₊₁, aₖ₊₁)` in Rosen's integer recurrence for
the continued fraction of `√D`. -/
noncomputable def rosenCFNext (D : ℕ) (st : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let pNext := st.2.2 * st.2.1 - st.1
  let qNext := ((D : ℤ) - pNext ^ 2) / st.2.1
  (pNext, qNext, ⌊((pNext : ℝ) + Real.sqrt D) / qNext⌋)

/-- Definitional equation for `rosenCFNext D st`. -/
theorem rosenCFNext_def (D : ℕ) (st : ℤ × ℤ × ℤ) :
    rosenCFNext D st =
      let pNext := st.2.2 * st.2.1 - st.1
      let qNext := ((D : ℤ) - pNext ^ 2) / st.2.1
      (pNext, qNext, ⌊((pNext : ℝ) + Real.sqrt D) / qNext⌋) := by
  rfl

/-- Rosen's integer recurrence state `(Pₖ, Qₖ, aₖ)` at step `k` for `√D`, starting with
`P₀ = 0`, `Q₀ = 1`, `a₀ = ⌊√D⌋`. -/
noncomputable def rosenCFStep (D k : ℕ) : ℤ × ℤ × ℤ :=
  (rosenCFNext D)^[k] (0, 1, ⌊Real.sqrt D⌋)

/-- Definitional equation for `rosenCFStep D k`. -/
theorem rosenCFStep_def (D k : ℕ) :
    rosenCFStep D k = (rosenCFNext D)^[k] (0, 1, ⌊Real.sqrt D⌋) := by
  rfl

@[simp, grind =]
theorem rosenCFStep_zero (D : ℕ) : rosenCFStep D 0 = (0, 1, ⌊Real.sqrt D⌋) := by
  rfl

@[simp, grind =]
theorem rosenCFStep_succ (D k : ℕ) :
    rosenCFStep D (k + 1) = rosenCFNext D (rosenCFStep D k) :=
  Function.iterate_succ_apply' _ _ _

/-- Recurrence `P_{k+1} = a_k * Q_k - P_k` for the first coordinate of `rosenCFStep`. -/
theorem rosenCFStep_p_succ (D k : ℕ) :
    (rosenCFStep D (k + 1)).1 =
      (rosenCFStep D k).2.2 * (rosenCFStep D k).2.1 - (rosenCFStep D k).1 := by
  rw [rosenCFStep_succ, rosenCFNext_def]

/-- Recurrence `Q_{k+1} = (D - P_{k+1}^2) / Q_k` for the second coordinate of `rosenCFStep`. -/
theorem rosenCFStep_q_succ (D k : ℕ) :
    (rosenCFStep D (k + 1)).2.1 =
      ((D : ℤ) - (rosenCFStep D (k + 1)).1 ^ 2) / (rosenCFStep D k).2.1 := by
  rw [rosenCFStep_p_succ, rosenCFStep_succ, rosenCFNext_def]

/-- Floor formula `a_k = ⌊(P_k + √D) / Q_k⌋` for the third coordinate of `rosenCFStep`. -/
theorem rosenCFStep_a_eq_floor (D k : ℕ) :
    (rosenCFStep D k).2.2 =
      ⌊(((rosenCFStep D k).1 : ℝ) + Real.sqrt D) / (rosenCFStep D k).2.1⌋ := by
  cases k with
  | zero => simp
  | succ k => rw [rosenCFStep_p_succ, rosenCFStep_q_succ, rosenCFStep_succ, rosenCFNext_def]

private lemma rosenCFStep_invariant {D : ℕ} (hD : ¬ IsSquare D) (k : ℕ) :
    0 ≤ (rosenCFStep D k).1 ∧
      ((rosenCFStep D k).1 : ℝ) < Real.sqrt D ∧
      0 < (rosenCFStep D k).2.1 ∧
      (rosenCFStep D k).2.1 ∣ (D : ℤ) - (rosenCFStep D k).1 ^ 2 ∧
      (Real.sqrt D + (rosenCFStep D k).1) / (rosenCFStep D k).2.1 = cfCompleteQuot D k ∧
      (rosenCFStep D k).2.2 = cfQuot D k := by
  have hirr : Irrational (Real.sqrt D) := irrational_sqrt_of_not_isSquare hD
  have hsqrt_pos : 0 < Real.sqrt D := by
    have h2 : (0 : ℝ) < D :=
      by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two (two_le_of_not_isSquare hD))
    exact Real.sqrt_pos.mpr h2
  have hsqrt_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (Nat.cast_nonneg D)
  induction k with
  | zero =>
    refine ⟨le_rfl, ?_, zero_lt_one, one_dvd _, ?_, ?_⟩
    · simp [hsqrt_pos]
    · simp
    · simp
  | succ k ih =>
    obtain ⟨_, _, hQ_pos, hQ_dvd, hxi, ha⟩ := ih
    set st := rosenCFStep D k
    set P := st.1
    set Q := st.2.1
    set a := st.2.2
    set P' := a * Q - P
    set Q' := ((D : ℤ) - P' ^ 2) / Q
    have hQ_real : (0 : ℝ) < Q := Int.cast_pos.mpr hQ_pos
    have ha_ge_one : 1 ≤ a := ha ▸ one_le_cfQuot hD k
    have hQ_dvd' : Q ∣ (D : ℤ) - P' ^ 2 := by
      obtain ⟨m, hm⟩ := hQ_dvd
      refine ⟨m - a ^ 2 * Q + 2 * a * P, ?_⟩
      calc
        (D : ℤ) - P' ^ 2 = ((D : ℤ) - P ^ 2) - Q * (a ^ 2 * Q - 2 * a * P) := by
          dsimp [P']; ring
        _ = Q * (m - a ^ 2 * Q + 2 * a * P) := by rw [hm]; ring
    have hmul_eq : Q' * Q = (D : ℤ) - P' ^ 2 := Int.ediv_mul_cancel hQ_dvd'
    have hQ'_dvd : Q' ∣ (D : ℤ) - P' ^ 2 := ⟨Q, hmul_eq.symm⟩
    have ha_floor : a = ⌊(Real.sqrt D + P) / Q⌋ := by
      rw [ha, cfQuot_eq_floor_completeQuot hD k, hxi]
    have hfl : (a : ℝ) ≤ (Real.sqrt D + P) / Q := ha_floor ▸ Int.floor_le _
    have hmul : (a : ℝ) * Q ≤ Real.sqrt D + P := (le_div_iff₀ hQ_real).mp hfl
    have hP'_le : (P' : ℝ) ≤ Real.sqrt D := by dsimp [P']; push_cast; linarith
    have hP'_lt : (P' : ℝ) < Real.sqrt D :=
      lt_of_le_of_ne hP'_le (hirr.ne_int P').symm
    have hP'_pos : 0 < P' := by
      by_cases ha1 : a = 1
      · have hlt2 : (Real.sqrt D + P) / Q < 2 := by
          have := Int.lt_floor_add_one ((Real.sqrt D + P) / Q)
          rw [← ha_floor, ha1] at this
          norm_num at this
          exact this
        have hlt2' : Real.sqrt D + P < 2 * Q := (div_lt_iff₀ hQ_real).mp hlt2
        have hPQ_int : P < Q := Int.cast_lt.mp (by linarith : (P : ℝ) < Q)
        dsimp [P']
        rw [ha1, one_mul]
        omega
      · have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
        have h2Q : 2 * (Q : ℝ) ≤ (a : ℝ) * Q := mul_le_mul_of_nonneg_right ha2 hQ_real.le
        have hQ_lt : (Q : ℝ) < Real.sqrt D := by linarith
        have hlt_succ : (Real.sqrt D + P) / Q < (a : ℝ) + 1 :=
          ha_floor ▸ Int.lt_floor_add_one _
        have hmul_succ : Real.sqrt D + P < ((a : ℝ) + 1) * Q :=
          (div_lt_iff₀ hQ_real).mp hlt_succ
        exact Int.cast_pos.mp (by dsimp [P']; push_cast; linarith : 0 < (P' : ℝ))
    have hQ'_pos : 0 < Q' := by
      have hP'_real : (0 : ℝ) < P' := Int.cast_pos.mpr hP'_pos
      have hP'_sq : (P' : ℝ) ^ 2 < Real.sqrt D ^ 2 := by nlinarith
      have hD_gt : P' ^ 2 < (D : ℤ) := by
        have hlt : ((P' ^ 2 : ℤ) : ℝ) < ((D : ℤ) : ℝ) := by
          push_cast; rw [← hsqrt_sq]; exact hP'_sq
        exact Int.cast_lt.mp hlt
      nlinarith
    have hQ'_real : (0 : ℝ) < Q' := Int.cast_pos.mpr hQ'_pos
    have hxi_next : (Real.sqrt D + P') / Q' = cfCompleteQuot D (k + 1) := by
      rw [cfCompleteQuot_succ, ← hxi, Int.fract, ← ha_floor]
      have hfract : (Real.sqrt D + P) / Q - a = (Real.sqrt D - P') / Q := by
        rw [eq_comm, div_eq_iff hQ_real.ne', sub_mul, div_mul_cancel₀ _ hQ_real.ne']
        dsimp [P']; push_cast; ring
      have hsub_pos : 0 < Real.sqrt D - P' := sub_pos.mpr hP'_lt
      have hmul_real : (Q' : ℝ) * Q = Real.sqrt D ^ 2 - (P' : ℝ) ^ 2 := by
        have : (Q' : ℝ) * Q = D - (P' : ℝ) ^ 2 := by exact_mod_cast hmul_eq
        rw [this, hsqrt_sq]
      rw [hfract, inv_div, div_eq_div_iff hQ'_real.ne' hsub_pos.ne']
      calc
        (Real.sqrt D + P') * (Real.sqrt D - P') = Real.sqrt D ^ 2 - (P' : ℝ) ^ 2 := by ring
        _ = (Q' : ℝ) * Q := hmul_real.symm
        _ = (Q : ℝ) * Q' := mul_comm _ _
    have ha_next : ⌊((P' : ℝ) + Real.sqrt D) / Q'⌋ = cfQuot D (k + 1) := by
      rw [cfQuot_eq_floor_completeQuot hD (k + 1), ← hxi_next, add_comm]
    rw [rosenCFStep_succ D k, rosenCFNext_def]
    exact ⟨hP'_pos.le, hP'_lt, hQ'_pos, hQ'_dvd, hxi_next, ha_next⟩

/-- For non-square `D`, the denominator sequence `Qₖ = (rosenCFStep D k).2.1` is strictly
positive for all `k`. -/
theorem rosenCFStep_q_pos {D : ℕ} (hD : ¬ IsSquare D) (k : ℕ) :
    0 < (rosenCFStep D k).2.1 :=
  (rosenCFStep_invariant hD k).2.2.1

/-- For non-square `D`, `Qₖ` divides `D - Pₖ ^ 2` for all `k`, so Rosen's integer division is
exact. -/
theorem rosenCFStep_q_dvd {D : ℕ} (hD : ¬ IsSquare D) (k : ℕ) :
    (rosenCFStep D k).2.1 ∣ (D : ℤ) - (rosenCFStep D k).1 ^ 2 :=
  (rosenCFStep_invariant hD k).2.2.2.1

/-- Exact product relation `Q_{k+1} * Q_k = D - P_{k+1}^2` for Rosen's recurrence. -/
theorem rosenCFStep_q_mul_succ {D : ℕ} (hD : ¬ IsSquare D) (k : ℕ) :
    (rosenCFStep D (k + 1)).2.1 * (rosenCFStep D k).2.1 =
      (D : ℤ) - (rosenCFStep D (k + 1)).1 ^ 2 := by
  have hdvd := rosenCFStep_q_dvd hD k
  set st := rosenCFStep D k
  set P' := st.2.2 * st.2.1 - st.1
  have hdiv : st.2.1 ∣ (D : ℤ) - P' ^ 2 := by
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m - st.2.2 ^ 2 * st.2.1 + 2 * st.2.2 * st.1, ?_⟩
    calc
      (D : ℤ) - P' ^ 2 =
          ((D : ℤ) - st.1 ^ 2) - st.2.1 * (st.2.2 ^ 2 * st.2.1 - 2 * st.2.2 * st.1) := by
        dsimp [P']; ring
      _ = st.2.1 * (m - st.2.2 ^ 2 * st.2.1 + 2 * st.2.2 * st.1) := by rw [hm]; ring
  rw [rosenCFStep_succ, rosenCFNext_def]
  exact Int.ediv_mul_cancel hdiv

/-- For non-square `D`, `(Real.sqrt D + Pₖ) / Qₖ` equals the `k`-th complete quotient
`cfCompleteQuot D k` of `√D`. -/
theorem rosenCFStep_completeQuot_eq {D : ℕ} (hD : ¬ IsSquare D) (k : ℕ) :
    (Real.sqrt D + (rosenCFStep D k).1) / (rosenCFStep D k).2.1 = cfCompleteQuot D k :=
  (rosenCFStep_invariant hD k).2.2.2.2.1

/-- For non-square `D`, Rosen's partial quotient `(rosenCFStep D k).2.2` equals `cfQuot D k` for
all `k : ℕ`. -/
theorem rosenCFStep_a_eq_cfQuot {D : ℕ} (hD : ¬ IsSquare D) (k : ℕ) :
    (rosenCFStep D k).2.2 = cfQuot D k :=
  (rosenCFStep_invariant hD k).2.2.2.2.2

/-! ### Pell Equations, Convergents, and Bounded Search Cutoff -/

/-- Any positive solution `(x, y)` to `x ^ 2 - D * y ^ 2 = 1` for non-square `D` satisfies the
Legendre approximation bound `|√D - x / y| < 1 / (2 * y ^ 2)`. -/
theorem abs_sqrt_sub_div_lt_of_pell_sol {D : ℕ} (hD : ¬ IsSquare D)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : (x : ℤ) ^ 2 - D * (y : ℤ) ^ 2 = 1) :
    |Real.sqrt D - (x : ℝ) / y| < 1 / (2 * (y : ℝ) ^ 2) := by
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have h2 : (1 : ℝ) < D := by exact_mod_cast (two_le_of_not_isSquare hD)
  have hsqrt_gt : (1 : ℝ) < Real.sqrt D := by
    simpa using Real.sqrt_lt_sqrt zero_le_one h2
  have hsqrt_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (Nat.cast_nonneg D)
  have hpell_real : ((x : ℝ) - y * Real.sqrt D) * ((x : ℝ) + y * Real.sqrt D) = 1 := by
    have hcast : (x : ℝ) ^ 2 - D * (y : ℝ) ^ 2 = 1 := by exact_mod_cast hxy
    calc
      ((x : ℝ) - y * Real.sqrt D) * ((x : ℝ) + y * Real.sqrt D)
        = (x : ℝ) ^ 2 - Real.sqrt D ^ 2 * (y : ℝ) ^ 2 := by ring
      _ = (x : ℝ) ^ 2 - D * (y : ℝ) ^ 2 := by rw [hsqrt_sq]
      _ = 1 := hcast
  have hsum_pos : 0 < (x : ℝ) + y * Real.sqrt D := by positivity
  have hdiff_pos : 0 < (x : ℝ) - y * Real.sqrt D :=
    pos_of_mul_pos_left (by rw [hpell_real]; exact zero_lt_one) hsum_pos.le
  have habs : |Real.sqrt D - (x : ℝ) / y| = 1 / ((y : ℝ) * ((x : ℝ) + y * Real.sqrt D)) := by
    have hsub_pos : 0 < (x : ℝ) / y - Real.sqrt D := by
      rw [sub_pos, lt_div_iff₀ hy_pos]
      linarith
    rw [abs_sub_comm, abs_of_pos hsub_pos]
    have h1 : (x : ℝ) / y - Real.sqrt D = ((x : ℝ) - y * Real.sqrt D) / y := by
      rw [eq_comm, div_eq_iff hy_pos.ne', sub_mul, div_mul_cancel₀ _ hy_pos.ne']
      ring
    rw [h1, div_eq_div_iff hy_pos.ne' (mul_pos hy_pos hsum_pos).ne']
    calc
      ((x : ℝ) - y * Real.sqrt D) * ((y : ℝ) * ((x : ℝ) + y * Real.sqrt D))
        = (y : ℝ) * (((x : ℝ) - y * Real.sqrt D) * ((x : ℝ) + y * Real.sqrt D)) := by ring
      _ = 1 * (y : ℝ) := by rw [hpell_real]; ring
  rw [habs]
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  have hx_gt : (y : ℝ) * Real.sqrt D < x := by linarith
  have hsum_gt : 2 * (y : ℝ) < (x : ℝ) + y * Real.sqrt D := by nlinarith
  nlinarith

/-- For any non-square positive integer `D` and any positive integers `x, y` satisfying the Pell
equation `x ^ 2 - D * y ^ 2 = 1`, `x / y` is a convergent `(GenContFract.of (Real.sqrt D)).convs i`
of the continued fraction expansion of `√D`, with `cfNum D i = x` and `cfDen D i = y`. -/
theorem exists_cfConvergent_eq_of_pell_sol {D : ℕ} (hD : ¬ IsSquare D)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : (x : ℤ) ^ 2 - D * (y : ℤ) ^ 2 = 1) :
    ∃ i : ℕ, (((x : ℚ) / y : ℚ) : ℝ) = (GenContFract.of (Real.sqrt D)).convs i ∧
      cfNum D i = x ∧ cfDen D i = y := by
  let q : ℚ := (x : ℚ) / y
  have hden_le : q.den ≤ y := by
    have hdvd : (q.den : ℤ) ∣ (y : ℤ) := by
      simpa [q, Rat.divInt_eq_div] using Rat.den_dvd (x : ℤ) (y : ℤ)
    exact Nat.le_of_dvd hy (Int.natCast_dvd_natCast.mp hdvd)
  have hden_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
  have happrox : |Real.sqrt D - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    have h1 := abs_sqrt_sub_div_lt_of_pell_sol hD hx hy hxy
    have hcast : (q : ℝ) = (x : ℝ) / y := by dsimp [q]; push_cast; rfl
    rw [hcast]
    refine h1.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    have hden_real : (q.den : ℝ) ≤ y := Nat.cast_le.mpr hden_le
    nlinarith
  obtain ⟨i, hi⟩ := Real.exists_convs_eq_rat happrox
  have hq_eq : (cfNum D i : ℚ) / (cfDen D i : ℚ) = q := by
    apply Rat.cast_injective (α := ℝ)
    rw [cfNum_div_cfDen_eq_gcf_convs, hi]
  have hcop_xy : Nat.Coprime x y :=
    nat_coprime_of_int_linear (x : ℤ) (-D * y) (by linear_combination hxy)
  have hcop_cf : Nat.Coprime (cfNum D i) (cfDen D i) := cfNum_coprime_cfDen D i
  have hcfDen_pos : 0 < cfDen D i := cfDen_pos D i
  have hcross : cfNum D i * y = x * cfDen D i := by
    have hcfDen_ne : (cfDen D i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcfDen_pos.ne'
    have hy_ne : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    exact_mod_cast (div_eq_div_iff hcfDen_ne hy_ne).mp hq_eq
  have hdvd1 : cfDen D i ∣ y :=
    hcop_cf.symm.dvd_of_dvd_mul_left ⟨x, by rw [hcross, mul_comm]⟩
  have hdvd2 : y ∣ cfDen D i :=
    hcop_xy.symm.dvd_of_dvd_mul_left ⟨cfNum D i, by rw [← hcross, mul_comm]⟩
  have hden_eq : cfDen D i = y := Nat.dvd_antisymm hdvd1 hdvd2
  have hnum_eq : cfNum D i = x := Nat.mul_right_cancel hy (hden_eq ▸ hcross)
  exact ⟨i, hi.symm, hnum_eq, hden_eq⟩

/-- Rational-convergent form: for any non-square positive integer `D` and positive integers
`x, y` with `x ^ 2 - D * y ^ 2 = 1`, `(x : ℚ) / y = (Real.sqrt D).convergent i` with
`cfNum D i = x` and `cfDen D i = y`. -/
theorem exists_convergent_eq_of_pell_sol {D : ℕ} (hD : ¬ IsSquare D)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : (x : ℤ) ^ 2 - D * (y : ℤ) ^ 2 = 1) :
    ∃ i : ℕ, (x : ℚ) / y = (Real.sqrt D).convergent i ∧
      cfNum D i = x ∧ cfDen D i = y := by
  obtain ⟨i, hi, hnum, hden⟩ := exists_cfConvergent_eq_of_pell_sol hD hx hy hxy
  refine ⟨i, ?_, hnum, hden⟩
  apply Rat.cast_injective (α := ℝ)
  rw [hi, Real.convs_eq_convergent]

/-- Integer-parameter form: for any positive non-square integer `D : ℤ` and positive integers
`x y : ℤ` satisfying `x ^ 2 - D * y ^ 2 = 1`, `x / y` is a convergent of `√(D.toNat)` with
numerator `x` and denominator `y`. -/
theorem exists_cfConvergent_eq_of_int_pell_sol {D : ℤ} (hD0 : 0 < D) (hD : ¬ IsSquare D)
    {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (hxy : x ^ 2 - D * y ^ 2 = 1) :
    ∃ i : ℕ, (((x : ℚ) / y : ℚ) : ℝ) = (GenContFract.of (Real.sqrt D.toNat)).convs i ∧
      (cfNum D.toNat i : ℤ) = x ∧ (cfDen D.toNat i : ℤ) = y := by
  have hDn : ¬ IsSquare D.toNat := by
    rintro ⟨r, hr⟩
    refine hD ⟨(r : ℤ), ?_⟩
    have hcast : (D.toNat : ℤ) = (r : ℤ) * (r : ℤ) := by exact_mod_cast hr
    rwa [Int.toNat_of_nonneg hD0.le] at hcast
  have hx' : 0 < x.toNat := Int.lt_toNat.mpr hx
  have hy' : 0 < y.toNat := Int.lt_toNat.mpr hy
  have hxy' : (x.toNat : ℤ) ^ 2 - D.toNat * (y.toNat : ℤ) ^ 2 = 1 := by
    rw [Int.toNat_of_nonneg hx.le, Int.toNat_of_nonneg hy.le, Int.toNat_of_nonneg hD0.le]
    exact hxy
  obtain ⟨i, hi, hnum, hden⟩ := exists_cfConvergent_eq_of_pell_sol hDn hx' hy' hxy'
  refine ⟨i, ?_, ?_, ?_⟩
  · have hqx : (x.toNat : ℚ) = x := by exact_mod_cast Int.toNat_of_nonneg hx.le
    have hqy : (y.toNat : ℚ) = y := by exact_mod_cast Int.toNat_of_nonneg hy.le
    rw [hqx, hqy] at hi
    exact hi
  · rw [hnum, Int.toNat_of_nonneg hx.le]
  · rw [hden, Int.toNat_of_nonneg hy.le]

/-- Bounded search cutoff: if `M < cfNum D i₀` for some index `i₀`, then any positive
solution `(x, y)` to `x ^ 2 - D * y ^ 2 = 1` with `x ≤ M` occurs at an index `i < i₀`. -/
theorem pell_sol_le_of_cfNum_gt {D : ℕ} (hD : ¬ IsSquare D) {M i₀ : ℕ}
    (hM : M < cfNum D i₀) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxy : (x : ℤ) ^ 2 - D * (y : ℤ) ^ 2 = 1) (hxM : x ≤ M) :
    ∃ i < i₀, cfNum D i = x ∧ cfDen D i = y := by
  obtain ⟨i, _, hnum, hden⟩ := exists_cfConvergent_eq_of_pell_sol hD hx hy hxy
  refine ⟨i, ?_, hnum, hden⟩
  by_contra hle
  have hi0 : i₀ ≤ i := Nat.le_of_not_lt hle
  have hmono : cfNum D i₀ ≤ cfNum D i := (cfNum_strictMono hD).monotone hi0
  omega

/-- If every index `j < i₀` satisfies `cfNum D j ≤ M`, then `Nat.fib i₀ ≤ M`, bounding the
search cutoff index by the Fibonacci sequence. -/
theorem fib_le_of_first_cfNum_gt {D : ℕ} (hD : ¬ IsSquare D) {M i₀ : ℕ}
    (hmin : ∀ j < i₀, cfNum D j ≤ M) :
    Nat.fib i₀ ≤ M := by
  cases i₀ with
  | zero => simp only [Nat.fib_zero, Nat.zero_le]
  | succ k =>
    exact le_trans (fib_succ_le_cfNum hD k) (hmin k (Nat.lt_add_one k))

/-- For any non-square `D` and bound `M`, there exists a first cutoff index `i₀` with
`M < cfNum D i₀`, and it satisfies `Nat.fib i₀ ≤ M`. -/
theorem exists_first_cfNum_gt {D : ℕ} (hD : ¬ IsSquare D) (M : ℕ) :
    ∃ i₀ : ℕ, (∀ j < i₀, cfNum D j ≤ M) ∧ M < cfNum D i₀ ∧ Nat.fib i₀ ≤ M := by
  classical
  have hex : ∃ n : ℕ, M < cfNum D n := by
    refine ⟨M + 1, ?_⟩
    have hid : ∀ n : ℕ, n < cfNum D n := by
      intro n
      induction n with
      | zero => exact cfNum_pos hD 0
      | succ n ih => exact Nat.lt_of_le_of_lt ih (cfNum_lt_succ hD n)
    exact lt_of_le_of_lt (Nat.le_succ M) (hid (M + 1))
  let i₀ := Nat.find hex
  have hM : M < cfNum D i₀ := Nat.find_spec hex
  have hmin : ∀ j < i₀, cfNum D j ≤ M := fun j hj ↦ Nat.le_of_not_lt (Nat.find_min hex hj)
  exact ⟨i₀, hmin, hM, fib_le_of_first_cfNum_gt hD hmin⟩

/-! ### Concrete Examples -/

private lemma not_isSquare_two : ¬ IsSquare 2 := by
  rintro ⟨r, hr⟩
  obtain _ | _ | r := r <;> nlinarith

private lemma not_isSquare_seven : ¬ IsSquare 7 := by
  rintro ⟨r, hr⟩
  obtain _ | _ | _ | r := r <;> nlinarith

private lemma floor_add_sqrt_div_eq {D : ℕ} {P Q a : ℤ} (hQ : 0 < Q)
    (hlo : a * Q - P ≤ 0 ∨ (a * Q - P) ^ 2 ≤ D)
    (hhi : 0 < (a + 1) * Q - P ∧ (D : ℤ) < ((a + 1) * Q - P) ^ 2) :
    ⌊((P : ℝ) + Real.sqrt D) / Q⌋ = a := by
  have hQ_real : (0 : ℝ) < Q := Int.cast_pos.mpr hQ
  rw [Int.floor_eq_iff, le_div_iff₀ hQ_real, div_lt_iff₀ hQ_real]
  constructor
  · rcases hlo with hle | hsq
    · have hle_real : (a : ℝ) * Q - P ≤ 0 := by exact_mod_cast hle
      linarith [Real.sqrt_nonneg D]
    · have hsq_real : ((a : ℝ) * Q - P) ^ 2 ≤ D := by exact_mod_cast hsq
      have hle_sqrt : (a : ℝ) * Q - P ≤ Real.sqrt D := Real.le_sqrt_of_sq_le hsq_real
      linarith
  · have hpos_real : (0 : ℝ) < ((a : ℝ) + 1) * Q - P := by exact_mod_cast hhi.1
    have hsq_real : (D : ℝ) < (((a : ℝ) + 1) * Q - P) ^ 2 := by exact_mod_cast hhi.2
    have hlt_sqrt : Real.sqrt D < ((a : ℝ) + 1) * Q - P :=
      (Real.sqrt_lt' hpos_real).mpr hsq_real
    linarith

private lemma rosenCFStep_zero_eq_of_bounds {D : ℕ} {a₀ : ℤ}
    (hlo : a₀ ≤ 0 ∨ a₀ ^ 2 ≤ D)
    (hhi : 0 < a₀ + 1 ∧ (D : ℤ) < (a₀ + 1) ^ 2) :
    rosenCFStep D 0 = (0, 1, a₀) := by
  rw [rosenCFStep_zero]
  simp only [Prod.mk.injEq, true_and]
  have h := floor_add_sqrt_div_eq (D := D) (P := 0) (Q := 1) (a := a₀)
    zero_lt_one (by simpa using hlo) (by simpa using hhi)
  simpa using h

private lemma rosenCFNext_eq_of_bounds {D : ℕ} {P Q a P' Q' a' : ℤ}
    (hP' : P' = a * Q - P) (hQ' : Q' = ((D : ℤ) - P' ^ 2) / Q) (hQ'_pos : 0 < Q')
    (hlo : a' * Q' - P' ≤ 0 ∨ (a' * Q' - P') ^ 2 ≤ D)
    (hhi : 0 < (a' + 1) * Q' - P' ∧ (D : ℤ) < ((a' + 1) * Q' - P') ^ 2) :
    rosenCFNext D (P, Q, a) = (P', Q', a') := by
  simp only [rosenCFNext_def, ← hP', ← hQ', Prod.mk.injEq, true_and]
  exact floor_add_sqrt_div_eq hQ'_pos hlo hhi

private lemma rosenCFStep_two_eval :
    rosenCFStep 2 0 = (0, 1, 1) ∧
      rosenCFStep 2 1 = (1, 1, 2) ∧
      rosenCFStep 2 2 = (1, 1, 2) ∧
      rosenCFStep 2 3 = (1, 1, 2) := by
  have h0 : rosenCFStep 2 0 = (0, 1, 1) :=
    rosenCFStep_zero_eq_of_bounds (Or.inr (by norm_num)) ⟨by norm_num, by norm_num⟩
  have hnext : rosenCFNext 2 (1, 1, 2) = (1, 1, 2) :=
    rosenCFNext_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (by norm_num)) ⟨by norm_num, by norm_num⟩
  have h1 : rosenCFStep 2 1 = (1, 1, 2) := by
    rw [rosenCFStep_succ, h0]
    exact rosenCFNext_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (by norm_num)) ⟨by norm_num, by norm_num⟩
  have h2 : rosenCFStep 2 2 = (1, 1, 2) := by rw [rosenCFStep_succ, h1, hnext]
  have h3 : rosenCFStep 2 3 = (1, 1, 2) := by rw [rosenCFStep_succ, h2, hnext]
  exact ⟨h0, h1, h2, h3⟩

/-- Concrete evaluation for `D = 2`: the first and third convergents of `√2` are `(3, 2)` and
`(17, 12)`, both solving `x ^ 2 - 2 * y ^ 2 = 1`. -/
theorem cfConvergents_two_examples :
    (cfNum 2 1 = 3 ∧ cfDen 2 1 = 2 ∧ (3 : ℤ) ^ 2 - 2 * (2 : ℤ) ^ 2 = 1) ∧
      (cfNum 2 3 = 17 ∧ cfDen 2 3 = 12 ∧ (17 : ℤ) ^ 2 - 2 * (12 : ℤ) ^ 2 = 1) := by
  have hnsq := not_isSquare_two
  obtain ⟨hr0, hr1, hr2, hr3⟩ := rosenCFStep_two_eval
  have ha0 : cfQuot 2 0 = 1 := by rw [← rosenCFStep_a_eq_cfQuot hnsq 0, hr0]
  have ha1 : cfQuot 2 1 = 2 := by rw [← rosenCFStep_a_eq_cfQuot hnsq 1, hr1]
  have ha2 : cfQuot 2 2 = 2 := by rw [← rosenCFStep_a_eq_cfQuot hnsq 2, hr2]
  have ha3 : cfQuot 2 3 = 2 := by rw [← rosenCFStep_a_eq_cfQuot hnsq 3, hr3]
  have hA0 : cfNum 2 0 = 1 := by simp [ha0]
  have hB0 : cfDen 2 0 = 1 := by simp
  have hA1 : cfNum 2 1 = 3 := by rw [cfNum_one hnsq, ha1, hA0]; norm_num
  have hB1 : cfDen 2 1 = 2 := by rw [cfDen_one hnsq, ha1]; norm_num
  have hA2 : cfNum 2 2 = 7 := by rw [cfNum_add_two hnsq 0, ha2, hA1, hA0]; norm_num
  have hB2 : cfDen 2 2 = 5 := by rw [cfDen_add_two hnsq 0, ha2, hB1, hB0]; norm_num
  have hA3 : cfNum 2 3 = 17 := by rw [cfNum_add_two hnsq 1, ha3, hA2, hA1]; norm_num
  have hB3 : cfDen 2 3 = 12 := by rw [cfDen_add_two hnsq 1, ha3, hB2, hB1]; norm_num
  exact ⟨⟨hA1, hB1, by norm_num⟩, ⟨hA3, hB3, by norm_num⟩⟩

private lemma rosenCFStep_seven_eval :
    rosenCFStep 7 0 = (0, 1, 2) ∧
      rosenCFStep 7 1 = (2, 3, 1) ∧
      rosenCFStep 7 2 = (1, 2, 1) ∧
      rosenCFStep 7 3 = (1, 3, 1) := by
  have h0 : rosenCFStep 7 0 = (0, 1, 2) :=
    rosenCFStep_zero_eq_of_bounds (Or.inr (by norm_num)) ⟨by norm_num, by norm_num⟩
  have h1 : rosenCFStep 7 1 = (2, 3, 1) := by
    rw [rosenCFStep_succ, h0]
    exact rosenCFNext_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (by norm_num)) ⟨by norm_num, by norm_num⟩
  have h2 : rosenCFStep 7 2 = (1, 2, 1) := by
    rw [rosenCFStep_succ, h1]
    exact rosenCFNext_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (by norm_num)) ⟨by norm_num, by norm_num⟩
  have h3 : rosenCFStep 7 3 = (1, 3, 1) := by
    rw [rosenCFStep_succ, h2]
    exact rosenCFNext_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (by norm_num)) ⟨by norm_num, by norm_num⟩
  exact ⟨h0, h1, h2, h3⟩

/-- Concrete evaluation for `D = 7`: the third convergent of `√7` is `(8, 3)`, which solves
`x ^ 2 - 7 * y ^ 2 = 1`, and `rosenCFStep 7` exhibits non-unit denominators `Qₖ`. -/
theorem cfConvergent_seven_example :
    cfNum 7 3 = 8 ∧ cfDen 7 3 = 3 ∧ (8 : ℤ) ^ 2 - 7 * (3 : ℤ) ^ 2 = 1 ∧
      (((8 : ℚ) / 3 : ℚ) : ℝ) = (GenContFract.of (Real.sqrt 7)).convs 3 := by
  have hnsq := not_isSquare_seven
  obtain ⟨hr0, hr1, hr2, hr3⟩ := rosenCFStep_seven_eval
  have ha0 : cfQuot 7 0 = 2 := by rw [← rosenCFStep_a_eq_cfQuot hnsq 0, hr0]
  have ha1 : cfQuot 7 1 = 1 := by rw [← rosenCFStep_a_eq_cfQuot hnsq 1, hr1]
  have ha2 : cfQuot 7 2 = 1 := by rw [← rosenCFStep_a_eq_cfQuot hnsq 2, hr2]
  have ha3 : cfQuot 7 3 = 1 := by rw [← rosenCFStep_a_eq_cfQuot hnsq 3, hr3]
  have hA0 : cfNum 7 0 = 2 := by simp [ha0]
  have hB0 : cfDen 7 0 = 1 := by simp
  have hA1 : cfNum 7 1 = 3 := by rw [cfNum_one hnsq, ha1, hA0]; norm_num
  have hB1 : cfDen 7 1 = 1 := by rw [cfDen_one hnsq, ha1]; norm_num
  have hA2 : cfNum 7 2 = 5 := by rw [cfNum_add_two hnsq 0, ha2, hA1, hA0]; norm_num
  have hB2 : cfDen 7 2 = 2 := by rw [cfDen_add_two hnsq 0, ha2, hB1, hB0]; norm_num
  have hA3 : cfNum 7 3 = 8 := by rw [cfNum_add_two hnsq 1, ha3, hA2, hA1]; norm_num
  have hB3 : cfDen 7 3 = 3 := by rw [cfDen_add_two hnsq 1, ha3, hB2, hB1]; norm_num
  have hconv : (((8 : ℚ) / 3 : ℚ) : ℝ) = (GenContFract.of (Real.sqrt 7)).convs 3 := by
    have hq : ((8 : ℚ) / 3 : ℚ) = (cfNum 7 3 : ℚ) / (cfDen 7 3 : ℚ) := by
      rw [hA3, hB3]
      norm_num
    rw [hq, cfNum_div_cfDen_eq_gcf_convs]
    simp only [Nat.cast_ofNat]
  exact ⟨hA3, hB3, by norm_num, hconv⟩

end Papers.arxiv_2211_04315
