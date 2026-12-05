module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov and Alexey Slizkov,
   "Feynman checkers: number-theoretic properties", arXiv:2210.07306 (main.tex),
   https://arxiv.org/abs/2210.07306v1 (Reviews in Mathematical Physics, 2023,
   DOI: https://doi.org/10.1142/S0129055X23500228). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/

public import Papers.arxiv_2210_07306.EqualTimeRecurrence
public import Papers.arxiv_2210_07306.CheckersYoungBijection

import Mathlib.Analysis.Real.Sqrt

/-!
# Behaviour of Feynman Checkers and Young Diagrams Outside the Peaks

This module formalizes Section 3 (`\label{behaviour-outside-section}`, Theorem 3) and Theorem 1 of
Fedor Kuyanov and Alexey Slizkov, *"Feynman checkers: number-theoretic properties"*
(`arXiv:2210.07306v1`):

1. **Sign alternation and damping outside the peaks (§3, Theorem 3)**:
   For `k ∈ {1, 2}`, `m > 0`, `ε > 0`, and lattice coordinates `(nx · ε, nt · ε)` with `0 < nt`
   and `1 / √(1 + m²ε²) ≤ (nx · ε) / (nt · ε) ≤ 1`:
   - When `nx + nt + k` is even (`tildeA_sign_outside`),
     `Real.sign (tildeA k (nx · ε) (nt · ε) m ε) = (-1) ^ (((nt - nx + k).toNat / 2) - 1)`.
   - When `nx + nt + k` is odd (`tildeA_abs_lt_outside`),
     `|tildeA k (nx · ε - ε) (nt · ε) m ε| > |tildeA k (nx · ε + ε) (nt · ε) m ε|`.
2. **Comparison of odd-step and even-step Young diagrams for large aspect ratio (§1, Theorem 1)**:
   For `w, h : ℕ` with `0 < w` and `(h : ℝ) / (w : ℝ) > 3 + 2 * √2`, the number of `w × h` Young
   diagrams with an odd number of steps (outer corners) exceeds the number with an even number of
   steps if and only if `w` is odd (`oddStepCount_gt_evenStepCount_iff_odd_of_ratio_gt` and
   `card_oddCornerYoungDiagrams_gt_even_iff_odd_of_ratio_gt`).

## Main declarations

- `Papers.arxiv_2210_07306.tildeA_sign_outside_eps1`
- `Papers.arxiv_2210_07306.tildeA_abs_lt_outside_eps1`
- `Papers.arxiv_2210_07306.tildeA_sign_outside`
- `Papers.arxiv_2210_07306.tildeA_abs_lt_outside`
- `Papers.arxiv_2210_07306.tildeA_oscillation_outside`
- `Papers.arxiv_2210_07306.oddStepCount_gt_evenStepCount_iff_odd_of_ratio_gt`
- `Papers.arxiv_2210_07306.card_oddCornerYoungDiagrams_gt_even_iff_odd_of_ratio_gt`

## Source correspondence

- §3, Theorem 3: `tildeA_sign_outside`,
  `tildeA_abs_lt_outside`, `tildeA_oscillation_outside` (and unit-step forms
  `tildeA_sign_outside_eps1`, `tildeA_abs_lt_outside_eps1`).
- §1, Theorem 1:
  `oddStepCount_gt_evenStepCount_iff_odd_of_ratio_gt`,
  `card_oddCornerYoungDiagrams_gt_even_iff_odd_of_ratio_gt`.

## Formalization Notes

None in the theorem statements of this module. (In the intermediate display on line 232 of
`main.tex`, the monotonicity claim is written with strict lower bound
`t / √(1 + m²ε²) + ε < x`, whereas lines 249 and 270 prove and use the non-strict lower bound
`t / √(1 + m²ε²) + ε ≤ x`, which also covers the boundary case `x / t = 1 / √(1 + m²ε²)` of the
odd-parity damping inequality at `x + ε`.)
-/

public section

namespace Papers.arxiv_2210_07306

/-! ### Private sign-rectified sequence `b_k` and algebraic helpers -/

/-- Sign-rectified sequence `b_k(nx) = (-1)^((nt - nx + k)/2 - 1) * ã_k(nx, nt, M, 1)` written
with shifted natural exponent `(nt - nx + k + 2).toNat / 2` so that parity alternation holds
uniformly up to `nx = nt + 1`. -/
private noncomputable def bSeq (nt : ℤ) (M : ℝ) (k : ℕ) (nx : ℤ) : ℝ :=
  (-1 : ℝ) ^ ((nt - nx + (k : ℤ) + 2).toNat / 2) * tildeA k (nx : ℝ) (nt : ℝ) M 1

private lemma neg_one_pow_sq (n : ℕ) : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma tildeA_eq_sign_mul_bSeq (nt : ℤ) (M : ℝ) (k : ℕ) (nx : ℤ) :
    tildeA k (nx : ℝ) (nt : ℝ) M 1 =
      (-1 : ℝ) ^ ((nt - nx + (k : ℤ) + 2).toNat / 2) * bSeq nt M k nx := by
  dsimp [bSeq]
  rw [← mul_assoc, neg_one_pow_sq, one_mul]

private lemma abs_tildeA_eq_bSeq_of_nonneg {nt : ℤ} {M : ℝ} {k : ℕ} {nx : ℤ}
    (h : 0 ≤ bSeq nt M k nx) :
    |tildeA k (nx : ℝ) (nt : ℝ) M 1| = bSeq nt M k nx := by
  rw [tildeA_eq_sign_mul_bSeq nt M k nx, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg h]

private lemma sign_step_two {nt nx : ℤ} {k : ℕ} (hk : 1 ≤ k) (hle : nx ≤ nt + 1)
    (hev : Even (nx + nt + (k : ℤ))) :
    (-1 : ℝ) ^ ((nt - (nx - 2) + (k : ℤ) + 2).toNat / 2) =
      -((-1 : ℝ) ^ ((nt - nx + (k : ℤ) + 2).toNat / 2)) := by
  rcases hev with ⟨q, hq⟩
  have h1 : (nt - (nx - 2) + (k : ℤ) + 2).toNat / 2 =
      (nt - nx + (k : ℤ) + 2).toNat / 2 + 1 := by omega
  rw [h1, pow_succ]
  ring

private lemma sign_exp_eq_sub_one {nt nx : ℤ} {k : ℕ} (hk : 1 ≤ k) (hle : nx ≤ nt)
    (hev : Even (nx + nt + (k : ℤ))) :
    (-1 : ℝ) ^ ((nt - nx + (k : ℤ) + 2).toNat / 2) =
      (-1 : ℝ) ^ (((nt - nx + (k : ℤ)).toNat / 2) - 1) := by
  rcases hev with ⟨q, hq⟩
  have h1 : (nt - nx + (k : ℤ) + 2).toNat / 2 =
      ((nt - nx + (k : ℤ)).toNat / 2 - 1) + 2 := by omega
  rw [h1, pow_add]
  norm_num

private lemma sign_neg_one_pow_mul_of_pos (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Real.sign ((-1 : ℝ) ^ n * r) = (-1 : ℝ) ^ n := by
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have h1 : (-1 : ℝ) ^ (q + q) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [h1, one_mul, Real.sign_of_pos hr]
  · have h1 : (-1 : ℝ) ^ (2 * q + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [h1, neg_one_mul, Real.sign_neg, Real.sign_of_pos hr]

private lemma complex_add_I_mul_ofReal_re (a b c : ℝ) :
    (((a : ℂ) + Complex.I * (b : ℂ)) * (c : ℂ)).re = a * c := by
  simp

private lemma complex_add_I_mul_ofReal_im (a b c : ℝ) :
    (((a : ℂ) + Complex.I * (b : ℂ)) * (c : ℂ)).im = b * c := by
  simp

private lemma complex_I_mul_ofReal_re (r : ℝ) : (Complex.I * (r : ℂ)).re = 0 := by
  simp

private lemma complex_I_mul_ofReal_im (r : ℝ) : (Complex.I * (r : ℂ)).im = r := by
  simp

/-! ### Boundary values of `b_1` and `b_2` at `nx = nt + 1` and `nx = nt` -/

private lemma tildeA1_eps1_nt_add_one {M : ℝ} {nt : ℤ} (hnt : 0 < nt) :
    tildeA1 ((nt + 1 : ℤ) : ℝ) (nt : ℝ) M 1 = 0 := by
  rw [tildeA1_def]
  have hdiag := waveFunction_diag (m := M) (ε := 1) zero_lt_one (nt := nt + 1) (by omega)
  have hx : ((nt + 1 : ℤ) : ℝ) * 1 = ((nt + 1 : ℤ) : ℝ) := mul_one _
  have ht : (nt : ℝ) + 1 = ((nt + 1 : ℤ) : ℝ) := by push_cast; ring
  rw [hx] at hdiag
  rw [ht, hdiag, complex_I_mul_ofReal_re]

private lemma tildeA1_eps1_nt_sub_one {M : ℝ} {nt : ℤ} (hnt : 0 < nt) :
    tildeA1 ((nt - 1 : ℤ) : ℝ) (nt : ℝ) M 1 = M * (1 + M ^ 2) ^ (-(nt : ℝ) / 2) := by
  rw [tildeA1_def]
  have hsub := waveFunction_sub_two_eps (m := M) (ε := 1) zero_lt_one (nt := nt + 1) (by omega)
  have hx : ((nt + 1 : ℤ) : ℝ) * 1 - 2 * 1 = ((nt - 1 : ℤ) : ℝ) := by push_cast; ring
  have ht : ((nt + 1 : ℤ) : ℝ) * 1 = (nt : ℝ) + 1 := by push_cast; ring
  have hexp : (1 - ((nt + 1 : ℤ) : ℝ)) / 2 = -(nt : ℝ) / 2 := by push_cast; ring
  rw [hx, ht, hexp] at hsub
  simp only [Complex.ofReal_one, mul_one, one_pow] at hsub
  rw [hsub, complex_add_I_mul_ofReal_re]

private lemma bSeq_one_base {M : ℝ} (hM : 0 < M) {nt : ℤ} (hnt : 0 < nt) :
    bSeq nt M 1 (nt + 1) = 0 ∧ 0 < bSeq nt M 1 (nt - 1) := by
  constructor
  · rw [bSeq, tildeA_one, tildeA1_eps1_nt_add_one hnt, mul_zero]
  · rw [bSeq, tildeA_one, tildeA1_eps1_nt_sub_one hnt]
    simp only [Nat.cast_one]
    have hexp : (nt - (nt - 1) + 1 + 2).toNat / 2 = 2 := by omega
    have hpow : 0 < (1 + M ^ 2) ^ (-(nt : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    rw [hexp]
    have h1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
    rw [h1, one_mul]
    exact mul_pos hM hpow

private lemma tildeA2_eps1_nt {M : ℝ} {nt : ℤ} (hnt : 0 < nt) :
    tildeA2 (nt : ℝ) (nt : ℝ) M 1 = (1 + M ^ 2) ^ (-(nt : ℝ) / 2) := by
  rw [tildeA2_def]
  have hdiag := waveFunction_diag (m := M) (ε := 1) zero_lt_one (nt := nt + 1) (by omega)
  have hx : ((nt + 1 : ℤ) : ℝ) * 1 = (nt : ℝ) + 1 := by push_cast; ring
  have hexp : (1 - ((nt + 1 : ℤ) : ℝ)) / 2 = -(nt : ℝ) / 2 := by push_cast; ring
  rw [hx, hexp] at hdiag
  rw [hdiag, complex_I_mul_ofReal_im]
  simp

private lemma tildeA2_eps1_nt_sub_two {M : ℝ} {nt : ℤ} (hnt : 0 < nt) :
    tildeA2 ((nt - 2 : ℤ) : ℝ) (nt : ℝ) M 1 =
      (1 - (nt : ℝ)) * M ^ 2 * (1 + M ^ 2) ^ (-(nt : ℝ) / 2) := by
  rw [tildeA2_def]
  have hsub := waveFunction_sub_two_eps (m := M) (ε := 1) zero_lt_one (nt := nt + 1) (by omega)
  have hx : ((nt + 1 : ℤ) : ℝ) * 1 - 2 * 1 = ((nt - 2 : ℤ) : ℝ) + 1 := by push_cast; ring
  have ht : ((nt + 1 : ℤ) : ℝ) * 1 = (nt : ℝ) + 1 := by push_cast; ring
  have hexp : (1 - ((nt + 1 : ℤ) : ℝ)) / 2 = -(nt : ℝ) / 2 := by push_cast; ring
  have hcoef : (2 - ((nt + 1 : ℤ) : ℝ)) = 1 - (nt : ℝ) := by push_cast; ring
  rw [hx, ht, hexp, hcoef] at hsub
  simp only [Complex.ofReal_one, mul_one, one_pow] at hsub
  rw [hsub, complex_add_I_mul_ofReal_im]

private lemma bSeq_two_nt_pos {M : ℝ} {nt : ℤ} (hnt : 0 < nt) :
    0 < bSeq nt M 2 nt := by
  rw [bSeq, tildeA_two, tildeA2_eps1_nt hnt]
  simp only [Nat.cast_ofNat]
  have hexp : (nt - nt + 2 + 2).toNat / 2 = 2 := by omega
  have hpow : 0 < (1 + M ^ 2) ^ (-(nt : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [hexp]
  have h1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rw [h1, one_mul]
  exact hpow

private lemma bSeq_two_base {M : ℝ} (hM : 0 < M) {nt : ℤ} (hnt : 0 < nt)
    (hlo : (nt : ℝ) / Real.sqrt (1 + M ^ 2) + 1 ≤ (nt : ℝ)) :
    bSeq nt M 2 (nt - 2) > bSeq nt M 2 nt ∧ 0 ≤ bSeq nt M 2 nt := by
  have hpos_nt : 0 < bSeq nt M 2 nt := bSeq_two_nt_pos hnt
  refine ⟨?_, hpos_nt.le⟩
  rw [bSeq, bSeq, tildeA_two, tildeA_two, tildeA2_eps1_nt_sub_two hnt, tildeA2_eps1_nt hnt]
  simp only [Nat.cast_ofNat]
  have hexp_m : (nt - (nt - 2) + 2 + 2).toNat / 2 = 3 := by omega
  have hexp_0 : (nt - nt + 2 + 2).toNat / 2 = 2 := by omega
  rw [hexp_m, hexp_0]
  set S : ℝ := Real.sqrt (1 + M ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = 1 + M ^ 2 := Real.sq_sqrt (by positivity)
  have hS_gt_one : 1 < S := by nlinarith
  have ht_mul : (nt : ℝ) + S ≤ (nt : ℝ) * S := by
    have h1 := (div_le_iff₀ hS_pos).mp (by linarith : (nt : ℝ) / S ≤ (nt : ℝ) - 1)
    linarith
  have hfactor : 1 < ((nt : ℝ) - 1) * M ^ 2 := by
    have h_id : ((nt : ℝ) - 1) * M ^ 2 = (((nt : ℝ) * S - (nt : ℝ) - S) + 1) * (S + 1) := by
      have hM2 : M ^ 2 = S ^ 2 - 1 := by linarith
      rw [hM2]
      ring
    rw [h_id]
    nlinarith
  have hpow : 0 < (1 + M ^ 2) ^ (-(nt : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hm3 : (-1 : ℝ) ^ 3 = -1 := by norm_num
  have hm2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hm3, hm2]
  nlinarith

/-! ### Three-term recurrences in terms of `b_k` and polynomial step inequalities -/

private lemma bSeq_one_recurrence {M : ℝ} {nt nx : ℤ} (hnt : 0 < nt) (hle : nx ≤ nt - 1)
    (hev : Even (nx + nt + 1)) :
    ((nx : ℝ) + 1) * ((nt : ℝ) ^ 2 - ((nx : ℝ) - 1) ^ 2) * bSeq nt M 1 (nx - 2) =
      2 * (nx : ℝ) * ((1 + 2 * M ^ 2) * ((nx : ℝ) ^ 2 - 1) - (nt : ℝ) ^ 2) * bSeq nt M 1 nx -
        ((nx : ℝ) - 1) * ((nt : ℝ) ^ 2 - ((nx : ℝ) + 1) ^ 2) * bSeq nt M 1 (nx + 2) := by
  have hrec := tildeA1_recurrence (m := M) (ε := 1) zero_lt_one (nx := nx) hnt
  simp only [mul_one, one_pow] at hrec
  rw [show (nx : ℝ) - 2 = ((nx - 2 : ℤ) : ℝ) by push_cast; ring,
    show (nx : ℝ) + 2 = ((nx + 2 : ℤ) : ℝ) by push_cast; ring] at hrec
  have ht0 := tildeA_eq_sign_mul_bSeq nt M 1 nx
  have htm := tildeA_eq_sign_mul_bSeq nt M 1 (nx - 2)
  have htp := tildeA_eq_sign_mul_bSeq nt M 1 (nx + 2)
  simp only [tildeA_one] at ht0 htm htp
  have hs_m := sign_step_two (nt := nt) (nx := nx) (k := 1) le_rfl (by omega)
    (by simpa using hev)
  have hev_p : Even ((nx + 2) + nt + ((1 : ℕ) : ℤ)) := by
    rcases hev with ⟨q, hq⟩
    exact ⟨q + 1, by omega⟩
  have hs_p_inv := sign_step_two (nt := nt) (nx := nx + 2) (k := 1) le_rfl (by omega) hev_p
  have hsub_add : (nx + 2) - 2 = nx := by omega
  rw [hsub_add] at hs_p_inv
  set s : ℝ := (-1 : ℝ) ^ ((nt - nx + ((1 : ℕ) : ℤ) + 2).toNat / 2)
  have hs_p : (-1 : ℝ) ^ ((nt - (nx + 2) + ((1 : ℕ) : ℤ) + 2).toNat / 2) = -s := by linarith
  have hs_sq : s * s = 1 := neg_one_pow_sq _
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_mul] at hs_sq; norm_num at hs_sq
  rw [ht0, htm, htp, hs_m, hs_p] at hrec
  have hcancel :
      -((nx : ℝ) + 1) * (((nx : ℝ) - 1) ^ 2 - (nt : ℝ) ^ 2) * bSeq nt M 1 (nx - 2) -
          ((nx : ℝ) - 1) * (((nx : ℝ) + 1) ^ 2 - (nt : ℝ) ^ 2) * bSeq nt M 1 (nx + 2) =
        2 * (nx : ℝ) * ((1 + 2 * M ^ 2) * ((nx : ℝ) ^ 2 - 1) - (nt : ℝ) ^ 2) *
          bSeq nt M 1 nx := by
    apply mul_left_cancel₀ hs_ne
    linear_combination hrec
  linarith

private lemma bSeq_two_recurrence {M : ℝ} {nt nx : ℤ} (hnt : 0 < nt) (hle : nx ≤ nt - 2)
    (hev : Even (nx + nt + 2)) :
    ((nx : ℝ) + 1) * (((nt : ℝ) + 1) ^ 2 - ((nx : ℝ) - 1) ^ 2) * bSeq nt M 2 (nx - 2) =
      2 * (nx : ℝ) * ((1 + 2 * M ^ 2) * ((nx : ℝ) ^ 2 - 1) - (nt : ℝ) ^ 2 + 1) * bSeq nt M 2 nx -
        ((nx : ℝ) - 1) * (((nt : ℝ) - 1) ^ 2 - ((nx : ℝ) + 1) ^ 2) * bSeq nt M 2 (nx + 2) := by
  have hrec := tildeA2_recurrence (m := M) (ε := 1) zero_lt_one (nx := nx) hnt
  simp only [mul_one, one_pow] at hrec
  rw [show (nx : ℝ) - 2 = ((nx - 2 : ℤ) : ℝ) by push_cast; ring,
    show (nx : ℝ) + 2 = ((nx + 2 : ℤ) : ℝ) by push_cast; ring] at hrec
  have ht0 := tildeA_eq_sign_mul_bSeq nt M 2 nx
  have htm := tildeA_eq_sign_mul_bSeq nt M 2 (nx - 2)
  have htp := tildeA_eq_sign_mul_bSeq nt M 2 (nx + 2)
  simp only [tildeA_two] at ht0 htm htp
  have hs_m := sign_step_two (nt := nt) (nx := nx) (k := 2) (by omega) (by omega)
    (by simpa using hev)
  have hev_p : Even ((nx + 2) + nt + ((2 : ℕ) : ℤ)) := by
    rcases hev with ⟨q, hq⟩
    exact ⟨q + 1, by omega⟩
  have hs_p_inv := sign_step_two (nt := nt) (nx := nx + 2) (k := 2) (by omega) (by omega) hev_p
  have hsub_add : (nx + 2) - 2 = nx := by omega
  rw [hsub_add] at hs_p_inv
  set s : ℝ := (-1 : ℝ) ^ ((nt - nx + ((2 : ℕ) : ℤ) + 2).toNat / 2)
  have hs_p : (-1 : ℝ) ^ ((nt - (nx + 2) + ((2 : ℕ) : ℤ) + 2).toNat / 2) = -s := by linarith
  have hs_sq : s * s = 1 := neg_one_pow_sq _
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_mul] at hs_sq; norm_num at hs_sq
  rw [ht0, htm, htp, hs_m, hs_p] at hrec
  have hcancel :
      -((nx : ℝ) + 1) * (((nx : ℝ) - 1) ^ 2 - ((nt : ℝ) + 1) ^ 2) * bSeq nt M 2 (nx - 2) -
          ((nx : ℝ) - 1) * (((nx : ℝ) + 1) ^ 2 - ((nt : ℝ) - 1) ^ 2) * bSeq nt M 2 (nx + 2) =
        2 * (nx : ℝ) * ((1 + 2 * M ^ 2) * ((nx : ℝ) ^ 2 - 1) - (nt : ℝ) ^ 2 + 1) *
          bSeq nt M 2 nx := by
    apply mul_left_cancel₀ hs_ne
    linear_combination hrec
  linarith

private lemma step_ineq_one {M x t : ℝ} (hM : 0 < M) (ht : 0 < t)
    (hlo : t / Real.sqrt (1 + M ^ 2) + 1 ≤ x) :
    1 < x ∧ t ^ 2 < (1 + M ^ 2) * (x ^ 2 - 1) := by
  set S : ℝ := Real.sqrt (1 + M ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = 1 + M ^ 2 := Real.sq_sqrt (by positivity)
  have hdiv_pos : 0 < t / S := div_pos ht hS_pos
  have hx1 : 1 < x := by linarith
  refine ⟨hx1, ?_⟩
  have hSx : t + S ≤ S * x := by
    have h1 := (div_le_iff₀ hS_pos).mp (by linarith : t / S ≤ x - 1)
    linarith
  have hsq : (t + S) ^ 2 ≤ (S * x) ^ 2 := by nlinarith
  nlinarith

private lemma step_ineq_two {M x t : ℝ} (hM : 0 < M) (ht : 0 < t)
    (hlo : t / Real.sqrt (1 + M ^ 2) + 1 ≤ x) :
    1 < x ∧ x * t ^ 2 + t < x * (1 + M ^ 2) * (x ^ 2 - 1) := by
  set S : ℝ := Real.sqrt (1 + M ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = 1 + M ^ 2 := Real.sq_sqrt (by positivity)
  have hS_gt_one : 1 < S := by nlinarith
  have hdiv_pos : 0 < t / S := div_pos ht hS_pos
  have hx1 : 1 < x := by linarith
  refine ⟨hx1, ?_⟩
  have hSx : t + S ≤ S * x := by
    have h1 := (div_le_iff₀ hS_pos).mp (by linarith : t / S ≤ x - 1)
    linarith
  have hsq : t ^ 2 + 2 * t * S ≤ (1 + M ^ 2) * (x ^ 2 - 1) := by nlinarith
  have hmul : x * (t ^ 2 + 2 * t * S) ≤ x * ((1 + M ^ 2) * (x ^ 2 - 1)) :=
    mul_le_mul_of_nonneg_left hsq (by linarith)
  have h2tSx : t < 2 * x * t * S := by
    have h2xS : 1 < 2 * x * S := by nlinarith
    nlinarith
  nlinarith

/-! ### Descending step-2 induction for `b_1` and `b_2` -/

private lemma bSeq_one_strictAnti {M : ℝ} (hM : 0 < M) {nt : ℤ} (hnt : 0 < nt) :
    ∀ d : ℕ, ∀ nx : ℤ, (nt + 1 - nx).toNat = d →
      Even (nx + nt + 1) →
      (nt : ℝ) / Real.sqrt (1 + M ^ 2) + 1 ≤ (nx : ℝ) →
      nx ≤ nt + 1 →
      bSeq nt M 1 (nx - 2) > bSeq nt M 1 nx ∧ 0 ≤ bSeq nt M 1 nx := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro nx hd hev hlo hhi
    rcases eq_or_lt_of_le hhi with rfl | hlt
    · obtain ⟨hb0, hbm⟩ := bSeq_one_base hM hnt
      rw [show (nt + 1) - 2 = nt - 1 by omega, hb0]
      exact ⟨hbm, le_rfl⟩
    · have hle_m1 : nx ≤ nt - 1 := by rcases hev with ⟨q, hq⟩; omega
      have hev_p : Even ((nx + 2) + nt + 1) := by rcases hev with ⟨q, hq⟩; exact ⟨q + 1, by omega⟩
      have hlo_p : (nt : ℝ) / Real.sqrt (1 + M ^ 2) + 1 ≤ ((nx + 2 : ℤ) : ℝ) := by
        push_cast; linarith
      obtain ⟨h_gt_p, h_nonneg_p⟩ := ih _ (by omega) (nx + 2) rfl hev_p hlo_p (by omega)
      rw [show (nx + 2) - 2 = nx by omega] at h_gt_p
      have h_pos_0 : 0 < bSeq nt M 1 nx := lt_of_le_of_lt h_nonneg_p h_gt_p
      refine ⟨?_, h_pos_0.le⟩
      have hrec := bSeq_one_recurrence (M := M) hnt hle_m1 hev
      obtain ⟨hx1, hpoly⟩ := step_ineq_one hM (Int.cast_pos.mpr hnt) hlo
      have hx_le_t1 : (nx : ℝ) + 1 ≤ (nt : ℝ) := by
        have : (nx : ℝ) ≤ ((nt - 1 : ℤ) : ℝ) := Int.cast_le.mpr hle_m1
        push_cast at this; linarith
      have ht2_xp1 : 0 ≤ (nt : ℝ) ^ 2 - ((nx : ℝ) + 1) ^ 2 := by nlinarith
      have ht2_xm1 : 0 < (nt : ℝ) ^ 2 - ((nx : ℝ) - 1) ^ 2 := by nlinarith
      have hD_pos : 0 < ((nx : ℝ) + 1) * ((nt : ℝ) ^ 2 - ((nx : ℝ) - 1) ^ 2) := by positivity
      have hsub_term :
          ((nx : ℝ) - 1) * ((nt : ℝ) ^ 2 - ((nx : ℝ) + 1) ^ 2) * bSeq nt M 1 (nx + 2) ≤
            ((nx : ℝ) - 1) * ((nt : ℝ) ^ 2 - ((nx : ℝ) + 1) ^ 2) * bSeq nt M 1 nx :=
        mul_le_mul_of_nonneg_left h_gt_p.le (mul_nonneg (by linarith) ht2_xp1)
      have hdelta :
          2 * (nx : ℝ) * ((1 + 2 * M ^ 2) * ((nx : ℝ) ^ 2 - 1) - (nt : ℝ) ^ 2) -
              ((nx : ℝ) - 1) * ((nt : ℝ) ^ 2 - ((nx : ℝ) + 1) ^ 2) -
              ((nx : ℝ) + 1) * ((nt : ℝ) ^ 2 - ((nx : ℝ) - 1) ^ 2) =
            4 * (nx : ℝ) * ((1 + M ^ 2) * ((nx : ℝ) ^ 2 - 1) - (nt : ℝ) ^ 2) := by ring
      have hdelta_pos :
          0 < (4 * (nx : ℝ) * ((1 + M ^ 2) * ((nx : ℝ) ^ 2 - 1) - (nt : ℝ) ^ 2)) *
            bSeq nt M 1 nx :=
        mul_pos (mul_pos (by linarith) (by linarith)) h_pos_0
      have hD_lt :
          ((nx : ℝ) + 1) * ((nt : ℝ) ^ 2 - ((nx : ℝ) - 1) ^ 2) * bSeq nt M 1 nx <
            ((nx : ℝ) + 1) * ((nt : ℝ) ^ 2 - ((nx : ℝ) - 1) ^ 2) *
              bSeq nt M 1 (nx - 2) := by nlinarith
      exact lt_of_mul_lt_mul_left hD_lt hD_pos.le

private lemma bSeq_two_strictAnti {M : ℝ} (hM : 0 < M) {nt : ℤ} (hnt : 0 < nt) :
    ∀ d : ℕ, ∀ nx : ℤ, (nt - nx).toNat = d →
      Even (nx + nt + 2) →
      (nt : ℝ) / Real.sqrt (1 + M ^ 2) + 1 ≤ (nx : ℝ) →
      nx ≤ nt + 1 →
      bSeq nt M 2 (nx - 2) > bSeq nt M 2 nx ∧ 0 ≤ bSeq nt M 2 nx := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro nx hd hev hlo hhi
    have hle_nt : nx ≤ nt := by rcases hev with ⟨q, hq⟩; omega
    rcases eq_or_lt_of_le hle_nt with rfl | hlt
    · exact bSeq_two_base hM hnt hlo
    · have hle_m2 : nx ≤ nt - 2 := by rcases hev with ⟨q, hq⟩; omega
      have hev_p : Even ((nx + 2) + nt + 2) := by rcases hev with ⟨q, hq⟩; exact ⟨q + 1, by omega⟩
      have hlo_p : (nt : ℝ) / Real.sqrt (1 + M ^ 2) + 1 ≤ ((nx + 2 : ℤ) : ℝ) := by
        push_cast; linarith
      obtain ⟨h_gt_p, h_nonneg_p⟩ := ih _ (by omega) (nx + 2) rfl hev_p hlo_p (by omega)
      rw [show (nx + 2) - 2 = nx by omega] at h_gt_p
      have h_pos_0 : 0 < bSeq nt M 2 nx := lt_of_le_of_lt h_nonneg_p h_gt_p
      refine ⟨?_, h_pos_0.le⟩
      have hrec := bSeq_two_recurrence (M := M) hnt hle_m2 hev
      obtain ⟨hx1, hpoly⟩ := step_ineq_two hM (Int.cast_pos.mpr hnt) hlo
      have hx_le_t2 : (nx : ℝ) + 1 ≤ (nt : ℝ) - 1 := by
        have : (nx : ℝ) ≤ ((nt - 2 : ℤ) : ℝ) := Int.cast_le.mpr hle_m2
        push_cast at this; linarith
      have ht_m1_xp1 : 0 ≤ ((nt : ℝ) - 1) ^ 2 - ((nx : ℝ) + 1) ^ 2 := by nlinarith
      have ht_p1_xm1 : 0 < ((nt : ℝ) + 1) ^ 2 - ((nx : ℝ) - 1) ^ 2 := by nlinarith
      have hD_pos : 0 < ((nx : ℝ) + 1) * (((nt : ℝ) + 1) ^ 2 - ((nx : ℝ) - 1) ^ 2) := by
        positivity
      have hsub_term :
          ((nx : ℝ) - 1) * (((nt : ℝ) - 1) ^ 2 - ((nx : ℝ) + 1) ^ 2) * bSeq nt M 2 (nx + 2) ≤
            ((nx : ℝ) - 1) * (((nt : ℝ) - 1) ^ 2 - ((nx : ℝ) + 1) ^ 2) * bSeq nt M 2 nx :=
        mul_le_mul_of_nonneg_left h_gt_p.le (mul_nonneg (by linarith) ht_m1_xp1)
      have hdelta :
          2 * (nx : ℝ) * ((1 + 2 * M ^ 2) * ((nx : ℝ) ^ 2 - 1) - (nt : ℝ) ^ 2 + 1) -
              ((nx : ℝ) - 1) * (((nt : ℝ) - 1) ^ 2 - ((nx : ℝ) + 1) ^ 2) -
              ((nx : ℝ) + 1) * (((nt : ℝ) + 1) ^ 2 - ((nx : ℝ) - 1) ^ 2) =
            4 * ((nx : ℝ) * (1 + M ^ 2) * ((nx : ℝ) ^ 2 - 1) - (nx : ℝ) * (nt : ℝ) ^ 2 -
              (nt : ℝ)) := by ring
      have hdelta_pos :
          0 < (4 * ((nx : ℝ) * (1 + M ^ 2) * ((nx : ℝ) ^ 2 - 1) - (nx : ℝ) * (nt : ℝ) ^ 2 -
            (nt : ℝ))) * bSeq nt M 2 nx :=
        mul_pos (by linarith) h_pos_0
      have hD_lt :
          ((nx : ℝ) + 1) * (((nt : ℝ) + 1) ^ 2 - ((nx : ℝ) - 1) ^ 2) * bSeq nt M 2 nx <
            ((nx : ℝ) + 1) * (((nt : ℝ) + 1) ^ 2 - ((nx : ℝ) - 1) ^ 2) *
              bSeq nt M 2 (nx - 2) := by nlinarith
      exact lt_of_mul_lt_mul_left hD_lt hD_pos.le

private lemma bSeq_strictAnti {k : ℕ} (hk : k = 1 ∨ k = 2) {M : ℝ} (hM : 0 < M)
    {nt nx : ℤ} (hnt : 0 < nt) (hev : Even (nx + nt + (k : ℤ)))
    (hlo : (nt : ℝ) / Real.sqrt (1 + M ^ 2) + 1 ≤ (nx : ℝ)) (hhi : nx ≤ nt + 1) :
    bSeq nt M k (nx - 2) > bSeq nt M k nx ∧ 0 ≤ bSeq nt M k nx := by
  rcases hk with rfl | rfl
  · exact bSeq_one_strictAnti hM hnt _ nx rfl hev hlo hhi
  · exact bSeq_two_strictAnti hM hnt _ nx rfl hev hlo hhi

private lemma bSeq_pos_outside {k : ℕ} (hk : k = 1 ∨ k = 2) {M : ℝ} (hM : 0 < M)
    {nt nx : ℤ} (hnt : 0 < nt) (hev : Even (nx + nt + (k : ℤ)))
    (hlo : (nt : ℝ) / Real.sqrt (1 + M ^ 2) ≤ (nx : ℝ)) (hhi : nx ≤ nt) :
    0 < bSeq nt M k nx := by
  rcases hk with rfl | rfl
  · have hle_m1 : nx ≤ nt - 1 := by rcases hev with ⟨q, hq⟩; omega
    have hev_p : Even ((nx + 2) + nt + (1 : ℤ)) := by
      rcases hev with ⟨q, hq⟩; exact ⟨q + 1, by omega⟩
    have hlo_p : (nt : ℝ) / Real.sqrt (1 + M ^ 2) + 1 ≤ ((nx + 2 : ℤ) : ℝ) := by
      push_cast; linarith
    obtain ⟨hgt, hnonneg⟩ := bSeq_strictAnti (Or.inl rfl) hM hnt hev_p hlo_p (by omega)
    rw [show (nx + 2) - 2 = nx by omega] at hgt
    exact lt_of_le_of_lt hnonneg hgt
  · rcases eq_or_lt_of_le hhi with rfl | hlt
    · exact bSeq_two_nt_pos hnt
    · have hle_m2 : nx ≤ nt - 2 := by rcases hev with ⟨q, hq⟩; omega
      have hev_p : Even ((nx + 2) + nt + (2 : ℤ)) := by
        rcases hev with ⟨q, hq⟩; exact ⟨q + 1, by omega⟩
      have hlo_p : (nt : ℝ) / Real.sqrt (1 + M ^ 2) + 1 ≤ ((nx + 2 : ℤ) : ℝ) := by
        push_cast; linarith
      obtain ⟨hgt, hnonneg⟩ := bSeq_strictAnti (Or.inr rfl) hM hnt hev_p hlo_p (by omega)
      rw [show (nx + 2) - 2 = nx by omega] at hgt
      exact lt_of_le_of_lt hnonneg hgt

/-! ### Section 3: Sign alternation and damping outside the peaks -/

/-- Unit-step (`ε = 1`) sign alternation outside the peaks: for `k ∈ {1, 2}`, `M > 0`, and
integers `nx, nt` with `0 < nt`, `1 / √(1 + M²) ≤ nx / nt ≤ 1`, and `nx + nt + k` even,
`Real.sign (tildeA k nx nt M 1) = (-1) ^ (((nt - nx + k).toNat / 2) - 1)`. -/
theorem tildeA_sign_outside_eps1 {k : ℕ} (hk : k = 1 ∨ k = 2) {M : ℝ} (hM : 0 < M)
    {nx nt : ℤ} (hnt : 0 < nt)
    (hlo : 1 / Real.sqrt (1 + M ^ 2) ≤ (nx : ℝ) / (nt : ℝ))
    (hhi : (nx : ℝ) / (nt : ℝ) ≤ 1)
    (heven : Even (nx + nt + (k : ℤ))) :
    Real.sign (tildeA k (nx : ℝ) (nt : ℝ) M 1) =
      (-1 : ℝ) ^ (((nt - nx + (k : ℤ)).toNat / 2) - 1) := by
  have ht_pos : (0 : ℝ) < (nt : ℝ) := Int.cast_pos.mpr hnt
  have hnx_le_nt_r : (nx : ℝ) ≤ (nt : ℝ) := (div_le_one ht_pos).mp hhi
  have hnx_le_nt : nx ≤ nt := Int.cast_le.mp hnx_le_nt_r
  have hlo_mul : (nt : ℝ) / Real.sqrt (1 + M ^ 2) ≤ (nx : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hlo ht_pos.le
    rw [div_mul_cancel₀ _ ht_pos.ne'] at h1
    linarith [show (1 / Real.sqrt (1 + M ^ 2)) * (nt : ℝ) =
      (nt : ℝ) / Real.sqrt (1 + M ^ 2) by ring]
  have hb_pos : 0 < bSeq nt M k nx := bSeq_pos_outside hk hM hnt heven hlo_mul hnx_le_nt
  have hk1 : 1 ≤ k := by rcases hk with rfl | rfl <;> omega
  rw [tildeA_eq_sign_mul_bSeq nt M k nx, sign_neg_one_pow_mul_of_pos _ hb_pos,
    sign_exp_eq_sub_one hk1 hnx_le_nt heven]

/-- Unit-step (`ε = 1`) strict damping outside the peaks: for `k ∈ {1, 2}`, `M > 0`, and integers
`nx, nt` with `0 < nt`, `1 / √(1 + M²) ≤ nx / nt ≤ 1`, and `nx + nt + k` odd,
`|tildeA k (nx - 1) nt M 1| > |tildeA k (nx + 1) nt M 1|`. -/
theorem tildeA_abs_lt_outside_eps1 {k : ℕ} (hk : k = 1 ∨ k = 2) {M : ℝ} (hM : 0 < M)
    {nx nt : ℤ} (hnt : 0 < nt)
    (hlo : 1 / Real.sqrt (1 + M ^ 2) ≤ (nx : ℝ) / (nt : ℝ))
    (hhi : (nx : ℝ) / (nt : ℝ) ≤ 1)
    (hodd : Odd (nx + nt + (k : ℤ))) :
    |tildeA k ((nx : ℝ) - 1) (nt : ℝ) M 1| > |tildeA k ((nx : ℝ) + 1) (nt : ℝ) M 1| := by
  have ht_pos : (0 : ℝ) < (nt : ℝ) := Int.cast_pos.mpr hnt
  have hnx_le_nt_r : (nx : ℝ) ≤ (nt : ℝ) := (div_le_one ht_pos).mp hhi
  have hnx_le_nt : nx ≤ nt := Int.cast_le.mp hnx_le_nt_r
  have hlo_mul : (nt : ℝ) / Real.sqrt (1 + M ^ 2) ≤ (nx : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hlo ht_pos.le
    rw [div_mul_cancel₀ _ ht_pos.ne'] at h1
    linarith [show (1 / Real.sqrt (1 + M ^ 2)) * (nt : ℝ) =
      (nt : ℝ) / Real.sqrt (1 + M ^ 2) by ring]
  have hev_p1 : Even ((nx + 1) + nt + (k : ℤ)) := by
    rcases hodd with ⟨q, hq⟩
    exact ⟨q + 1, by omega⟩
  have hlo_p1 : (nt : ℝ) / Real.sqrt (1 + M ^ 2) + 1 ≤ ((nx + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  obtain ⟨hgt, hnonneg⟩ := bSeq_strictAnti hk hM hnt hev_p1 hlo_p1 (by omega)
  have hsub : (nx + 1) - 2 = nx - 1 := by omega
  rw [hsub] at hgt
  have hnonneg_m1 : 0 ≤ bSeq nt M k (nx - 1) := le_trans hnonneg hgt.le
  have hcast_m1 : (nx : ℝ) - 1 = ((nx - 1 : ℤ) : ℝ) := by push_cast; ring
  have hcast_p1 : (nx : ℝ) + 1 = ((nx + 1 : ℤ) : ℝ) := by push_cast; ring
  rw [hcast_m1, hcast_p1, abs_tildeA_eq_bSeq_of_nonneg hnonneg_m1,
    abs_tildeA_eq_bSeq_of_nonneg hnonneg]
  exact hgt

/-- Sign alternation of `ã_k` outside the peaks: for `k ∈ {1, 2}`, `m > 0`, `ε > 0`, and lattice
point `(nx · ε, nt · ε)` with `0 < nt`, `1 / √(1 + m²ε²) ≤ (nx · ε) / (nt · ε) ≤ 1`, and
`nx + nt + k` even, `Real.sign (tildeA k (nx · ε) (nt · ε) m ε)` equals
`(-1) ^ (((nt - nx + k).toNat / 2) - 1)`. -/
theorem tildeA_sign_outside {k : ℕ} (hk : k = 1 ∨ k = 2) {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε)
    {nx nt : ℤ} (hnt : 0 < nt)
    (hlo : 1 / Real.sqrt (1 + m ^ 2 * ε ^ 2) ≤ ((nx : ℝ) * ε) / ((nt : ℝ) * ε))
    (hhi : ((nx : ℝ) * ε) / ((nt : ℝ) * ε) ≤ 1)
    (heven : Even (nx + nt + (k : ℤ))) :
    Real.sign (tildeA k ((nx : ℝ) * ε) ((nt : ℝ) * ε) m ε) =
      (-1 : ℝ) ^ (((nt - nx + (k : ℤ)).toNat / 2) - 1) := by
  rw [tildeA_eps_scaling k hε, mul_div_cancel_right₀ _ hε.ne', mul_div_cancel_right₀ _ hε.ne']
  have hquot : ((nx : ℝ) * ε) / ((nt : ℝ) * ε) = (nx : ℝ) / (nt : ℝ) :=
    mul_div_mul_right (nx : ℝ) (nt : ℝ) hε.ne'
  rw [hquot] at hlo hhi
  have hm_sq : 1 + m ^ 2 * ε ^ 2 = 1 + (m * ε) ^ 2 := by ring
  rw [hm_sq] at hlo
  exact tildeA_sign_outside_eps1 hk (mul_pos hm hε) hnt hlo hhi heven

/-- Strict spatial damping of `|ã_k|` outside the peaks: for `k ∈ {1, 2}`, `m > 0`, `ε > 0`, and
lattice point `(nx · ε, nt · ε)` with `0 < nt`, `1 / √(1 + m²ε²) ≤ (nx · ε) / (nt · ε) ≤ 1`, and
`nx + nt + k` odd,
`|tildeA k (nx · ε - ε) (nt · ε) m ε| > |tildeA k (nx · ε + ε) (nt · ε) m ε|`. -/
theorem tildeA_abs_lt_outside {k : ℕ} (hk : k = 1 ∨ k = 2) {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε)
    {nx nt : ℤ} (hnt : 0 < nt)
    (hlo : 1 / Real.sqrt (1 + m ^ 2 * ε ^ 2) ≤ ((nx : ℝ) * ε) / ((nt : ℝ) * ε))
    (hhi : ((nx : ℝ) * ε) / ((nt : ℝ) * ε) ≤ 1)
    (hodd : Odd (nx + nt + (k : ℤ))) :
    |tildeA k ((nx : ℝ) * ε - ε) ((nt : ℝ) * ε) m ε| >
      |tildeA k ((nx : ℝ) * ε + ε) ((nt : ℝ) * ε) m ε| := by
  rw [tildeA_eps_scaling k hε, tildeA_eps_scaling k hε]
  have hxm : ((nx : ℝ) * ε - ε) / ε = (nx : ℝ) - 1 := by field_simp [hε.ne']
  have hxp : ((nx : ℝ) * ε + ε) / ε = (nx : ℝ) + 1 := by field_simp [hε.ne']
  have ht0 : ((nt : ℝ) * ε) / ε = (nt : ℝ) := mul_div_cancel_right₀ _ hε.ne'
  rw [hxm, hxp, ht0]
  have hquot : ((nx : ℝ) * ε) / ((nt : ℝ) * ε) = (nx : ℝ) / (nt : ℝ) :=
    mul_div_mul_right (nx : ℝ) (nt : ℝ) hε.ne'
  rw [hquot] at hlo hhi
  have hm_sq : 1 + m ^ 2 * ε ^ 2 = 1 + (m * ε) ^ 2 := by ring
  rw [hm_sq] at hlo
  exact tildeA_abs_lt_outside_eps1 hk (mul_pos hm hε) hnt hlo hhi hodd

/-- Combined sign-alternation and damping theorem outside the peaks: for `k ∈ {1, 2}`, `m > 0`,
`ε > 0`, and `(nx, nt) ∈ ℤ²` with `0 < nt` and `1 / √(1 + m²ε²) ≤ (nx · ε) / (nt · ε) ≤ 1`,
`tildeA k` alternates sign according to `(-1) ^ (((nt - nx + k).toNat / 2) - 1)` when
`nx + nt + k` is even and satisfies strict spatial damping
`|tildeA k (nx · ε - ε) (nt · ε) m ε| > |tildeA k (nx · ε + ε) (nt · ε) m ε|` when `nx + nt + k`
is odd. -/
theorem tildeA_oscillation_outside {k : ℕ} (hk : k = 1 ∨ k = 2) {m ε : ℝ} (hm : 0 < m)
    (hε : 0 < ε) {nx nt : ℤ} (hnt : 0 < nt)
    (hlo : 1 / Real.sqrt (1 + m ^ 2 * ε ^ 2) ≤ ((nx : ℝ) * ε) / ((nt : ℝ) * ε))
    (hhi : ((nx : ℝ) * ε) / ((nt : ℝ) * ε) ≤ 1) :
    (Even (nx + nt + (k : ℤ)) →
      Real.sign (tildeA k ((nx : ℝ) * ε) ((nt : ℝ) * ε) m ε) =
        (-1 : ℝ) ^ (((nt - nx + (k : ℤ)).toNat / 2) - 1)) ∧
    (Odd (nx + nt + (k : ℤ)) →
      |tildeA k ((nx : ℝ) * ε - ε) ((nt : ℝ) * ε) m ε| >
        |tildeA k ((nx : ℝ) * ε + ε) ((nt : ℝ) * ε) m ε|) :=
  ⟨tildeA_sign_outside hk hm hε hnt hlo hhi, tildeA_abs_lt_outside hk hm hε hnt hlo hhi⟩

/-! ### Section 1: Comparison of odd-step and even-step Young diagrams for `h / w > 3 + 2√2` -/

private lemma real_pos_iff_sign_eq_one {r : ℝ} : 0 < r ↔ Real.sign r = 1 := by
  refine ⟨Real.sign_of_pos, fun h ↦ ?_⟩
  obtain hn | rfl | hp := lt_trichotomy r 0
  · rw [Real.sign_of_neg hn] at h
    norm_num at h
  · rw [Real.sign_zero] at h
    norm_num at h
  · exact hp

private lemma neg_one_pow_sub_one_eq_one_iff_odd {w : ℕ} (hw : 1 ≤ w) :
    (-1 : ℝ) ^ (w - 1) = 1 ↔ Odd w := by
  rcases Nat.even_or_odd w with hev | hodd
  · refine ⟨fun h ↦ ?_, fun h ↦ (Nat.not_odd_iff_even.mpr hev h).elim⟩
    rcases hev with ⟨q, rfl⟩
    have hq : 1 ≤ q := by omega
    have hexp : q + q - 1 = 2 * (q - 1) + 1 := by omega
    rw [hexp, pow_add, pow_mul] at h
    norm_num at h
  · refine ⟨fun _ ↦ hodd, fun _ ↦ ?_⟩
    rcases hodd with ⟨q, rfl⟩
    have hexp : 2 * q + 1 - 1 = 2 * q := by omega
    rw [hexp, pow_mul]
    norm_num

/-- For `w, h : ℕ` with `0 < w` and `(h : ℝ) / (w : ℝ) > 3 + 2 * √2`, the number of `w × h` Young
stripe diagrams with an odd number of steps exceeds the number with an even number of steps if and
only if `w` is odd. -/
theorem oddStepCount_gt_evenStepCount_iff_odd_of_ratio_gt {w h : ℕ} (hw : 0 < w)
    (hratio : (h : ℝ) / (w : ℝ) > 3 + 2 * Real.sqrt 2) :
    oddStepCount w h > evenStepCount w h ↔ Odd w := by
  have hw_pos_r : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hsqrt2_gt_one : 1 < Real.sqrt 2 := by nlinarith
  have hh_gt_mul : (3 + 2 * Real.sqrt 2) * (w : ℝ) < (h : ℝ) :=
    (lt_div_iff₀ hw_pos_r).mp hratio
  have hh_gt_w_r : (w : ℝ) < (h : ℝ) := by nlinarith
  have hw_lt_h : w < h := Nat.cast_lt.mp hh_gt_w_r
  have hw1 : 1 ≤ w := hw
  have hh1 : 1 ≤ h := by omega
  rw [oddStepCount_gt_evenStepCount_iff_tildeA1_pos hw1 hh1]
  set nx : ℤ := (h : ℤ) - (w : ℤ)
  set nt : ℤ := (h : ℤ) + (w : ℤ) - 1
  have hnt_pos : 0 < nt := by dsimp [nt]; omega
  have heven : Even (nx + nt + ((1 : ℕ) : ℤ)) := ⟨(h : ℤ), by dsimp [nx, nt]; omega⟩
  have hnt_pos_r : (0 : ℝ) < (nt : ℝ) := Int.cast_pos.mpr hnt_pos
  have hnx_r : (nx : ℝ) = (h : ℝ) - (w : ℝ) := by dsimp [nx]; push_cast; ring
  have hnt_r : (nt : ℝ) = (h : ℝ) + (w : ℝ) - 1 := by dsimp [nt]; push_cast; ring
  have hlo : 1 / Real.sqrt (1 + (1 : ℝ) ^ 2) ≤ (nx : ℝ) / (nt : ℝ) := by
    have h12 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
    rw [h12, div_le_div_iff₀ hsqrt2_pos hnt_pos_r, one_mul, hnx_r, hnt_r]
    have h_alg : ((h : ℝ) - (w : ℝ)) * Real.sqrt 2 - ((h : ℝ) + (w : ℝ)) =
        (Real.sqrt 2 - 1) * ((h : ℝ) - (3 + 2 * Real.sqrt 2) * (w : ℝ)) +
          (2 * Real.sqrt 2 ^ 2 - 4) * (w : ℝ) := by ring
    nlinarith
  have hhi : (nx : ℝ) / (nt : ℝ) ≤ 1 := by
    rw [div_le_one hnt_pos_r, hnx_r, hnt_r]
    have : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
    linarith
  have hsign := tildeA_sign_outside_eps1 (k := 1) (Or.inl rfl) zero_lt_one hnt_pos hlo hhi heven
  simp only [Nat.cast_one] at hsign
  have hexp : ((nt - nx + 1).toNat / 2) - 1 = w - 1 := by
    dsimp [nx, nt]
    omega
  have hcast_t : ((h + w - 1 : ℕ) : ℝ) = (nt : ℝ) := by
    have hle : 1 ≤ h + w := by omega
    rw [Nat.cast_sub hle, hnt_r]
    push_cast
    ring
  have hcast_x : ((h : ℤ) : ℝ) - ((w : ℤ) : ℝ) = (nx : ℝ) := by
    rw [hnx_r]
    push_cast
    rfl
  rw [tildeA_one, hexp] at hsign
  rw [hcast_x, hcast_t, real_pos_iff_sign_eq_one, hsign, neg_one_pow_sub_one_eq_one_iff_odd hw1]

/-- For `w, h : ℕ` with `0 < w` and `(h : ℝ) / (w : ℝ) > 3 + 2 * √2`, there are strictly more
canonical `w × h` `YoungDiagram`s with an odd number of outer corners than with an even number of
outer corners if and only if `w` is odd. -/
theorem card_oddCornerYoungDiagrams_gt_even_iff_odd_of_ratio_gt {w h : ℕ} (hw : 0 < w)
    (hratio : (h : ℝ) / (w : ℝ) > 3 + 2 * Real.sqrt 2) :
    (oddCornerYoungDiagrams w h).card > (evenCornerYoungDiagrams w h).card ↔ Odd w := by
  have hw_pos_r : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hh_gt_mul : (3 + 2 * Real.sqrt 2) * (w : ℝ) < (h : ℝ) :=
    (lt_div_iff₀ hw_pos_r).mp hratio
  have hh_gt_w_r : (w : ℝ) < (h : ℝ) := by nlinarith
  have hw_lt_h : w < h := Nat.cast_lt.mp hh_gt_w_r
  have hh1 : 1 ≤ h := by omega
  rw [card_oddCornerYoungDiagrams_gt_even_iff_tildeA1_pos hw hh1,
    ← oddStepCount_gt_evenStepCount_iff_tildeA1_pos hw hh1]
  exact oddStepCount_gt_evenStepCount_iff_odd_of_ratio_gt hw hratio

end Papers.arxiv_2210_07306
