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

public import PaperLib.Analysis.Fourier.DiracWalkFourier
public import Papers.arxiv_2210_07306.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2210_07306.BoundaryValues
import Papers.arxiv_2210_07306.CheckersYoungBijection
import Papers.arxiv_2210_07306.EqualTimeRecurrence
import Papers.arxiv_2210_07306.MiddleValues

/-!
# Feynman Checkers: Dirac Walk Kernel Bridge, Neighbour Relation, and Open Conjecture

This module formalizes:
1. The exact bridge between the unit-step Feynman checkers wave function `waveFunction x t M 1`
   (and shifted components `tildeA1`, `tildeA2`) and the discrete Dirac walk kernels
   `Fourier.diracWalkKernel` and `Fourier.diracWalkDiagKernel`, together with the equivalence
   between `Fourier.DiracWalkNonvanishingConjecture` and Conjecture 1 of the Open Problems section
   and its four explicit vanishing witnesses.
2. Section 4, Lemma 1: existence and strict inequality `> 1`
   of the neighbour ratio limit `lim_{t → ∞, t ≡ 3 (mod 4)} ã_1(x + 2, t) / ã_1(x, t)` for every
   even `x ≥ 2`, together with the `t ≡ 3 (mod 4)` half of Theorem 4.
3. Exact diagonal (`h = w`, `d = 0`) step-parity characterization for Young diagrams and compiling
   counterexamples for the boundary / omitted-hypothesis cases documented in
   `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2210_07306.tildeA1_eps1_eq_diracWalkKernel`
- `Papers.arxiv_2210_07306.re_waveFunction_eps1_eq_diracWalkKernel`
- `Papers.arxiv_2210_07306.im_waveFunction_eps1_eq_diracWalkDiagKernel`
- `Papers.arxiv_2210_07306.diracWalkNonvanishingConjecture_iff_waveFunctionStd`
- `Papers.arxiv_2210_07306.im_waveFunctionStd_neg_three_eleven`,
  `Papers.arxiv_2210_07306.im_waveFunctionStd_five_eleven`,
  `Papers.arxiv_2210_07306.re_waveFunctionStd_zero_four`,
  `Papers.arxiv_2210_07306.im_waveFunctionStd_two_six`
- `Papers.arxiv_2210_07306.neighbourLimit`,
  `Papers.arxiv_2210_07306.one_lt_neighbourLimit`,
  `Papers.arxiv_2210_07306.neighbour_relation_lemma`,
  `Papers.arxiv_2210_07306.neighbour_relation_lemma_subtype`,
  `Papers.arxiv_2210_07306.tildeA1Std_sign_four_mul_add_three`
- `Papers.arxiv_2210_07306.oddStepCount_gt_evenStepCount_diag_iff`,
  `Papers.arxiv_2210_07306.young_middle_d_zero_counterexample`,
  `Papers.arxiv_2210_07306.waveFunction_two_eps_sub_at_eps_ne`,
  `Papers.arxiv_2210_07306.waveFunction_sub_two_eps_at_eps_ne`,
  `Papers.arxiv_2210_07306.tildeA1_two_one_ne_zero_formula`

## Source correspondence

- §1, p. 2 (diagonal `h = w` Young diagram observations): `oddStepCount_eq_evenStepCount_of_even`,
  `oddStepCount_sub_evenStepCount_odd_diag`, `oddStepCount_gt_evenStepCount_diag_iff`.
- §4, Lemma 1 and `t ≡ 3 (mod 4)` half of Theorem 4: `neighbourLimit`, `one_lt_neighbourLimit`,
  `neighbour_relation_lemma`, `neighbour_relation_lemma_subtype`,
  `tildeA1Std_sign_four_mul_add_three`.
- Open problems, Conjecture 1: `diracWalkNonvanishingConjecture_iff_waveFunctionStd`,
  `im_waveFunctionStd_neg_three_eleven`, `im_waveFunctionStd_five_eleven`,
  `re_waveFunctionStd_zero_four`, `im_waveFunctionStd_two_six`.

## Formalization Notes

- Theorem 2 omits `d ≠ 0`: refuted at `d = 0` by
  `young_middle_d_zero_counterexample`.
- Example 1, 2nd and 3rd boundary formulas at `t = ε`
  (`nt = 1`): refuted by `waveFunction_two_eps_sub_at_eps_ne` and
  `waveFunction_sub_two_eps_at_eps_ne`.
- Proposition 1, formula for `ã_1(2, 4n + 1)` at `n = 0`:
  refuted by `tildeA1_two_one_ne_zero_formula`.
-/

public section

namespace Papers.arxiv_2210_07306

/-! ### Part 1: Bridge to `Fourier.diracWalkKernel`, `diracWalkDiagKernel`, and Conjecture 1 -/

/-- For `1 ≤ t` and any `x : ℤ`, `M : ℝ`, the unit-step shifted real amplitude
`ã_1(x, t, M, 1)` coincides identically with `Fourier.diracWalkKernel M x t` on all of `ℤ`. -/
theorem tildeA1_eps1_eq_diracWalkKernel {M : ℝ} (x : ℤ) {t : ℕ} (ht : 1 ≤ t) :
    tildeA1 (x : ℝ) (t : ℝ) M 1 = Fourier.diracWalkKernel M x t := by
  by_cases hodd : Odd (x + (t : ℤ))
  · by_cases hcone : |x| < (t : ℤ)
    · have hxl : -(t : ℤ) < x := (abs_lt.mp hcone).1
      have hxr : x < (t : ℤ) := (abs_lt.mp hcone).2
      set k : ℕ := ((t : ℤ) + x - 1).toNat / 2
      have hkt : k < t := by rcases hodd with ⟨q, hq⟩; omega
      have hx_eq : x = -(t : ℤ) + 2 * (k : ℤ) + 1 := by rcases hodd with ⟨q, hq⟩; omega
      have hx_cast : (x : ℝ) = ((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ) := by exact_mod_cast hx_eq
      rw [Fourier.diracWalkKernel_def]
      simp only [ht, hcone, hodd, and_self, ↓reduceIte]
      rw [hx_cast]
      exact tildeA1_eps1_eq_sum hkt
    · have hle : (t : ℤ) ≤ |x| := not_lt.mp hcone
      rw [Fourier.diracWalkKernel_of_le_abs M hle, tildeA1_def]
      have hout_z : (t : ℤ) + 1 ≤ x ∨ x ≤ -((t : ℤ) + 1) := by
        rcases hodd with ⟨q, hq⟩
        rcases le_abs.mp hle with h1 | h2 <;> omega
      rcases hout_z with hge | hlow
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · have hdiag := waveFunction_diag (m := M) (ε := 1) zero_lt_one (nt := (t : ℤ) + 1)
            (by omega)
          simp only [mul_one, Int.cast_add, Int.cast_natCast, Int.cast_one] at hdiag ⊢
          rw [hdiag]
          simp
        · have hout := waveFunction_out_of_cone (x := (x : ℝ)) (t := (t : ℝ) + 1) (m := M)
            (ε := 1) zero_lt_one (Or.inl (by exact_mod_cast hgt))
          rw [hout, Complex.zero_re]
      · have hout := waveFunction_out_of_cone (x := (x : ℝ)) (t := (t : ℝ) + 1) (m := M) (ε := 1)
          zero_lt_one (Or.inr (by exact_mod_cast hlow))
        rw [hout, Complex.zero_re]
  · have hev : Even (x + (t : ℤ)) := Int.not_odd_iff_even.mp hodd
    rw [tildeA1_eps1_eq_zero_of_even_add hev, Fourier.diracWalkKernel_of_not_odd M hodd]

/-- For `1 ≤ t`, the real part of the unit-step wave function `a(x, t, M, 1)` equals
`Fourier.diracWalkKernel M x (t - 1)`. -/
theorem re_waveFunction_eps1_eq_diracWalkKernel {M : ℝ} (x : ℤ) {t : ℕ} (ht : 1 ≤ t) :
    (waveFunction (x : ℝ) (t : ℝ) M 1).re = Fourier.diracWalkKernel M x (t - 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · simp only [Nat.sub_self, Fourier.diracWalkKernel_zero_right]
    by_cases hx1 : x = 1
    · subst hx1
      have hdiag := waveFunction_diag (m := M) (ε := 1) zero_lt_one (nt := 1) zero_lt_one
      simpa using congrArg Complex.re hdiag
    · by_cases hx0 : x = 0
      · subst hx0
        have hz := waveFunction_eps1_eq_zero_of_even_add (x := 0) (t := 0) (m := M) ⟨0, rfl⟩
        simpa using congrArg Complex.re hz
      · have hout_z : (1 : ℤ) < x ∨ x ≤ -1 := by omega
        have hout_r : (x : ℝ) > ((1 : ℕ) : ℝ) ∨ (x : ℝ) ≤ -((1 : ℕ) : ℝ) := by
          rcases hout_z with h1 | h2
          · exact Or.inl (by exact_mod_cast h1)
          · exact Or.inr (by exact_mod_cast h2)
        rw [waveFunction_out_of_cone zero_lt_one hout_r, Complex.zero_re]
  · set s : ℕ := t - 1
    have hs : 1 ≤ s := by omega
    have ht_eq : (t : ℝ) = (s : ℝ) + 1 := by
      have : t = s + 1 := by omega
      exact_mod_cast this
    rw [ht_eq, ← tildeA1_def]
    exact tildeA1_eps1_eq_diracWalkKernel x hs

/-- For `1 ≤ t`, the imaginary part of the unit-step wave function `a(x, t, M, 1)` equals
`Fourier.diracWalkDiagKernel M x t`. -/
theorem im_waveFunction_eps1_eq_diracWalkDiagKernel {M : ℝ} (x : ℤ) {t : ℕ} (ht : 1 ≤ t) :
    (waveFunction (x : ℝ) (t : ℝ) M 1).im = Fourier.diracWalkDiagKernel M x t := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · by_cases hx1 : x = 1
    · subst hx1
      rw [Fourier.diracWalkDiagKernel_one_one]
      have hdiag := waveFunction_diag (m := M) (ε := 1) zero_lt_one (nt := 1) zero_lt_one
      simpa using congrArg Complex.im hdiag
    · have hrhs : Fourier.diracWalkDiagKernel M x 1 = 0 := by
        rw [Fourier.diracWalkDiagKernel_def]
        exact ite_eq_right_iff.mpr fun hc ↦ (hx1 (by omega)).elim
      rw [hrhs]
      by_cases hx0 : x = 0
      · subst hx0
        have hz := waveFunction_eps1_eq_zero_of_even_add (x := 0) (t := 0) (m := M) ⟨0, rfl⟩
        simpa using congrArg Complex.im hz
      · have hout_r : (x : ℝ) > ((1 : ℕ) : ℝ) ∨ (x : ℝ) ≤ -((1 : ℕ) : ℝ) := by
          rcases (by omega : (1 : ℤ) < x ∨ x ≤ -1) with h1 | h2
          · exact Or.inl (by exact_mod_cast h1)
          · exact Or.inr (by exact_mod_cast h2)
        rw [waveFunction_out_of_cone zero_lt_one hout_r, Complex.zero_im]
  · set s : ℕ := t - 1
    have hs : 1 ≤ s := by omega
    have ht_nat : t = s + 1 := by omega
    have ht_eq : (t : ℝ) = (s : ℝ) + 1 := by exact_mod_cast ht_nat
    by_cases hev : Even (x + (t : ℤ))
    · by_cases hrange : -(t : ℤ) + 2 ≤ x ∧ x ≤ (t : ℤ)
      · rcases eq_or_lt_of_le hrange.2 with rfl | hlt
        · rw [Fourier.diracWalkDiagKernel_diag M ht]
          have hdiag := waveFunction_diag (m := M) (ε := 1) zero_lt_one (nt := (t : ℤ)) (by omega)
          simp only [mul_one, Int.cast_natCast] at hdiag ⊢
          rw [hdiag]
          simp
        · set k : ℕ := ((t : ℤ) + x - 2).toNat / 2
          have hks : k < s := by rcases hev with ⟨q, hq⟩; omega
          have hx_sub : x - 1 = -(s : ℤ) + 2 * (k : ℤ) := by rcases hev with ⟨q, hq⟩; omega
          have hx_eq : (x : ℝ) = ((-(s : ℤ) + 2 * (k : ℤ) : ℤ) : ℝ) + 1 := by
            have : x = (-(s : ℤ) + 2 * (k : ℤ)) + 1 := by omega
            exact_mod_cast this
          have hne_t : x ≠ (t : ℤ) := ne_of_lt hlt
          rw [Fourier.diracWalkDiagKernel_def]
          simp only [ht, hrange.1, hrange.2, hev, and_self, ↓reduceIte, hne_t]
          rw [hx_eq, ht_eq, ← tildeA2_def, tildeA2_eps1_eq_sum hks]
          have hexp : -(s : ℝ) / 2 = (1 - ((s : ℝ) + 1)) / 2 := by ring
          rw [hexp]
          congr 1
          have hsub : Finset.Icc 1 (min k (s - k)) ⊆ Finset.Icc 1 (k + 1) := by
            intro r hr
            rw [Finset.mem_Icc] at hr ⊢
            omega
          have hsum_eq : ∑ r ∈ Finset.Icc 1 (min k (s - k)),
                (-M ^ 2) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (s - k - 1) (r - 1) : ℝ) =
              ∑ r ∈ Finset.Icc 1 (k + 1),
                (-M ^ 2) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (s - k - 1) (r - 1) : ℝ) :=
            Finset.sum_subset hsub fun r _ hnot ↦ by
              rw [Finset.mem_Icc] at hnot
              by_cases hr0 : r = 0
              · subst hr0; simp [show ¬ (1 ≤ 0) by omega] at *
              · rcases min_lt_iff.mp (by omega : min k (s - k) < r) with h1 | h2
                · rw [Nat.choose_eq_zero_of_lt h1]; simp
                · rw [Nat.choose_eq_zero_of_lt (by omega : s - k - 1 < r - 1)]; simp
          rw [hsum_eq]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hs_sub : s - k - 1 = t - 2 - k := by omega
          have hpow : (-M ^ 2) ^ r = (-1 : ℝ) ^ r * M ^ (2 * r) := by
            rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
          rw [hs_sub, hpow]
      · rw [Fourier.diracWalkDiagKernel_def]
        have hnot : ¬ (1 ≤ t ∧ -(t : ℤ) + 2 ≤ x ∧ x ≤ (t : ℤ) ∧ Even (x + (t : ℤ))) :=
          fun hc ↦ hrange ⟨hc.2.1, hc.2.2.1⟩
        simp only [hnot, ↓reduceIte]
        have hout_z : (t : ℤ) < x ∨ x ≤ -(t : ℤ) := by
          rcases hev with ⟨q, hq⟩
          omega
        have hout_r : (x : ℝ) > (t : ℝ) ∨ (x : ℝ) ≤ -(t : ℝ) := by
          rcases hout_z with h1 | h2
          · exact Or.inl (by exact_mod_cast h1)
          · exact Or.inr (by exact_mod_cast h2)
        rw [waveFunction_out_of_cone zero_lt_one hout_r, Complex.zero_im]
    · rw [Fourier.diracWalkDiagKernel_def]
      simp only [hev, and_false, ↓reduceIte]
      have hx_eq : (x : ℝ) = ((x - 1 : ℤ) : ℝ) + 1 := by push_cast; ring
      have hodd_s : Odd ((x - 1) + (s : ℤ)) := by
        have hodd_xt : Odd (x + (t : ℤ)) := Int.not_even_iff_odd.mp hev
        rcases hodd_xt with ⟨q, hq⟩
        exact ⟨q - 1, by omega⟩
      rw [hx_eq, ht_eq, ← tildeA2_def, tildeA2_eps1_eq_zero_of_odd_add hodd_s]

/-- Companion identity expressing `ã_2(x, t, M, 1)` directly via `Fourier.diracWalkDiagKernel`. -/
theorem tildeA2_eps1_eq_diracWalkDiagKernel {M : ℝ} (x : ℤ) (t : ℕ) :
    tildeA2 (x : ℝ) (t : ℝ) M 1 = Fourier.diracWalkDiagKernel M (x + 1) (t + 1) := by
  rw [tildeA2_def]
  have hx : (x : ℝ) + 1 = ((x + 1 : ℤ) : ℝ) := by push_cast; ring
  have ht : (t : ℝ) + 1 = ((t + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hx, ht]
  exact im_waveFunction_eps1_eq_diracWalkDiagKernel (x + 1) (Nat.succ_pos t)

/-- Equivalence between `Fourier.DiracWalkNonvanishingConjecture` and Conjecture 1 of the Open
Problems section (`main.tex:512-514`) stated directly on `waveFunctionStd`. -/
theorem diracWalkNonvanishingConjecture_iff_waveFunctionStd :
    Fourier.DiracWalkNonvanishingConjecture ↔
      ∀ (x : ℤ) (t : ℕ), 1 ≤ t → -(t : ℤ) + 2 < x → x < (t : ℤ) → Even (x + (t : ℤ)) →
        (x, (t : ℤ)) ≠ (-3, 11) → (x, (t : ℤ)) ≠ (5, 11) → x ≠ 0 → x ≠ 2 →
        (waveFunctionStd (x : ℝ) (t : ℝ)).re ≠ 0 ∧
          (waveFunctionStd (x : ℝ) (t : ℝ)).im ≠ 0 := by
  rw [Fourier.diracWalkNonvanishingConjecture_iff]
  refine forall_congr' fun x ↦ forall_congr' fun t ↦ imp_congr_right fun ht ↦ ?_
  rw [re_waveFunction_eps1_eq_diracWalkKernel x ht,
    im_waveFunction_eps1_eq_diracWalkDiagKernel x ht]

/-- Integer-time restatement of `diracWalkNonvanishingConjecture_iff_waveFunctionStd` matching
`Let x, t be integers, t ≥ 1` verbatim. -/
theorem diracWalkNonvanishingConjecture_iff_waveFunctionStd_int :
    Fourier.DiracWalkNonvanishingConjecture ↔
      ∀ (x t : ℤ), 1 ≤ t → -t + 2 < x → x < t → Even (x + t) →
        (x, t) ≠ (-3, 11) → (x, t) ≠ (5, 11) → x ≠ 0 → x ≠ 2 →
        (waveFunctionStd (x : ℝ) (t : ℝ)).re ≠ 0 ∧
          (waveFunctionStd (x : ℝ) (t : ℝ)).im ≠ 0 := by
  rw [diracWalkNonvanishingConjecture_iff_waveFunctionStd]
  constructor
  · intro h x t ht
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ t)
    exact h x n (by omega)
  · intro h x n hn
    exact h x (n : ℤ) (by omega)

/-- First sporadic exception witness of Conjecture 1: `Im a(-3, 11) = 0`. -/
theorem im_waveFunctionStd_neg_three_eleven :
    (waveFunctionStd (-3) 11).im = 0 := by
  have hx : (-3 : ℝ) = ((-3 : ℤ) : ℝ) := by norm_num
  have ht : (11 : ℝ) = ((11 : ℕ) : ℝ) := by norm_num
  rw [show (waveFunctionStd (-3) 11).im = (waveFunction (-3) 11 1 1).im from rfl, hx, ht,
    im_waveFunction_eps1_eq_diracWalkDiagKernel (-3) (t := 11) (by decide),
    Fourier.diracWalkDiagKernel_def]
  have hcond : 1 ≤ (11 : ℕ) ∧ -((11 : ℕ) : ℤ) + 2 ≤ -3 ∧ (-3 : ℤ) ≤ ((11 : ℕ) : ℤ) ∧
      Even ((-3 : ℤ) + ((11 : ℕ) : ℤ)) := ⟨by decide, by decide, by decide, ⟨4, by decide⟩⟩
  have hne : ((-3 : ℤ) ≠ ((11 : ℕ) : ℤ)) := by decide
  simp only [hcond, and_self, ↓reduceIte, hne]
  have hk : (((11 : ℕ) : ℤ) + -3 - 2).toNat / 2 = 3 := by decide
  have hIcc : Finset.Icc 1 (3 + 1) = insert 1 (insert 2 (insert 3 {4})) := by decide
  rw [hk, show 11 - 2 - 3 = 6 from rfl, hIcc, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [Nat.choose]

/-- Second sporadic exception witness of Conjecture 1: `Im a(5, 11) = 0`. -/
theorem im_waveFunctionStd_five_eleven :
    (waveFunctionStd 5 11).im = 0 := by
  have hx : (5 : ℝ) = ((5 : ℤ) : ℝ) := by norm_num
  have ht : (11 : ℝ) = ((11 : ℕ) : ℝ) := by norm_num
  rw [show (waveFunctionStd 5 11).im = (waveFunction 5 11 1 1).im from rfl, hx, ht,
    im_waveFunction_eps1_eq_diracWalkDiagKernel 5 (t := 11) (by decide),
    Fourier.diracWalkDiagKernel_def]
  have hcond : 1 ≤ (11 : ℕ) ∧ -((11 : ℕ) : ℤ) + 2 ≤ 5 ∧ (5 : ℤ) ≤ ((11 : ℕ) : ℤ) ∧
      Even ((5 : ℤ) + ((11 : ℕ) : ℤ)) := ⟨by decide, by decide, by decide, ⟨8, by decide⟩⟩
  have hne : ((5 : ℤ) ≠ ((11 : ℕ) : ℤ)) := by decide
  simp only [hcond, and_self, ↓reduceIte, hne]
  have hk : (((11 : ℕ) : ℤ) + 5 - 2).toNat / 2 = 7 := by decide
  have hIcc : Finset.Icc 1 (7 + 1) =
      insert 1 (insert 2 (insert 3 (insert 4 (insert 5 (insert 6 (insert 7 {8})))))) := by decide
  rw [hk, show 11 - 2 - 7 = 2 from rfl, hIcc,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [Nat.choose]

/-- Third exception-locus witness of Conjecture 1 (`x = 0`): `Re a(0, 4) = 0` at the interior
parity-admissible point `(0, 4)`. -/
theorem re_waveFunctionStd_zero_four :
    (waveFunctionStd 0 4).re = 0 := by
  have h := tildeA1_zero_four_mul_add_three 0
  rw [tildeA1_def] at h
  have h4 : (((4 * 0 + 3 : ℕ) : ℝ) + 1) = 4 := by norm_num
  rw [h4] at h
  exact h

/-- Fourth exception-locus witness of Conjecture 1 (`x = 2`): `Im a(2, 6) = 0` at the interior
parity-admissible point `(2, 6)`. -/
theorem im_waveFunctionStd_two_six :
    (waveFunctionStd 2 6).im = 0 := by
  have hx : (2 : ℝ) = ((2 : ℤ) : ℝ) := by norm_num
  have ht : (6 : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
  rw [show (waveFunctionStd 2 6).im = (waveFunction 2 6 1 1).im from rfl, hx, ht,
    im_waveFunction_eps1_eq_diracWalkDiagKernel 2 (t := 6) (by decide),
    Fourier.diracWalkDiagKernel_def]
  have hcond : 1 ≤ (6 : ℕ) ∧ -((6 : ℕ) : ℤ) + 2 ≤ 2 ∧ (2 : ℤ) ≤ ((6 : ℕ) : ℤ) ∧
      Even ((2 : ℤ) + ((6 : ℕ) : ℤ)) := ⟨by decide, by decide, by decide, ⟨4, by decide⟩⟩
  have hne : ((2 : ℤ) ≠ ((6 : ℕ) : ℤ)) := by decide
  simp only [hcond, and_self, ↓reduceIte, hne]
  have hk : (((6 : ℕ) : ℤ) + 2 - 2).toNat / 2 = 3 := by decide
  have hIcc : Finset.Icc 1 (3 + 1) = insert 1 (insert 2 (insert 3 {4})) := by decide
  rw [hk, show 6 - 2 - 3 = 1 from rfl, hIcc, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [Nat.choose]

/-! ### Part 2: Section 4, Lemma 1 (`neighbour_relation_lemma`) and `t ≡ 3 (mod 4)` Sign -/

/-- Exact limit sequence `k(2m)` (`m ≥ 1`) of the neighbour ratio
`lim_{n → ∞} ã_1(2m + 2, 4n + 3) / ã_1(2m, 4n + 3)` in Lemma 1. -/
noncomputable def neighbourLimit : ℕ → ℝ
  | 0 => 0
  | 1 => 4
  | m + 2 =>
    let x : ℝ := 2 * ((m + 2 : ℕ) : ℝ)
    (2 * x * neighbourLimit (m + 1) - x - 1) / ((x - 1) * neighbourLimit (m + 1))

@[simp, grind =]
theorem neighbourLimit_zero : neighbourLimit 0 = 0 := by rfl

@[simp, grind =]
theorem neighbourLimit_one : neighbourLimit 1 = 4 := by rfl

/-- Recurrence step for `neighbourLimit` for `1 ≤ m` (`x = 2 * (m + 1) ≥ 4`). -/
theorem neighbourLimit_succ {m : ℕ} (hm : 1 ≤ m) :
    neighbourLimit (m + 1) =
      (2 * (2 * (m + 1) : ℝ) * neighbourLimit m - (2 * (m + 1) : ℝ) - 1) /
        (((2 * (m + 1) : ℝ) - 1) * neighbourLimit m) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hx : 2 * ((k + 2 : ℕ) : ℝ) = (2 * ((k + 1 : ℕ) + 1) : ℝ) := by push_cast; ring
  change (2 * (2 * ((k + 2 : ℕ) : ℝ)) * neighbourLimit (k + 1) -
      2 * ((k + 2 : ℕ) : ℝ) - 1) /
    ((2 * ((k + 2 : ℕ) : ℝ) - 1) * neighbourLimit (k + 1)) = _
  rw [hx]

/-- Every term `neighbourLimit m` (`1 ≤ m`) strictly exceeds `1`. -/
theorem one_lt_neighbourLimit {m : ℕ} (hm : 1 ≤ m) : 1 < neighbourLimit m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h1 | hgt
    · have hm0 : m = 0 := by omega
      subst hm0
      norm_num
    · have hm1 : 1 ≤ m := by omega
      have ihm := ih hm1
      rw [neighbourLimit_succ hm1]
      set X : ℝ := (2 * (m + 1) : ℝ)
      have hX : 4 ≤ X := by
        have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        dsimp only [X]
        linarith
      have hden : 0 < (X - 1) * neighbourLimit m := mul_pos (by linarith) (by linarith)
      rw [one_lt_div hden]
      have hdiff : (2 * X * neighbourLimit m - X - 1) - (X - 1) * neighbourLimit m =
          (X + 1) * (neighbourLimit m - 1) := by ring
      have hpos : 0 < (X + 1) * (neighbourLimit m - 1) := mul_pos (by linarith) (by linarith)
      linarith

private lemma choose_two_mul_succ_lt (n : ℕ) :
    Nat.choose (2 * n) (n + 1) < Nat.choose (2 * n) n := by
  have hpos : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
  have hid := Nat.choose_succ_right_eq (2 * n) n
  rw [show 2 * n - n = n by omega] at hid
  nlinarith

private lemma tildeA1Std_two_four_mul_add_three_sign_and_ne_zero (n : ℕ) :
    Real.sign (tildeA1Std 2 ((4 * n + 3 : ℕ) : ℝ)) = (-1 : ℝ) ^ n ∧
      tildeA1Std 2 ((4 * n + 3 : ℕ) : ℝ) ≠ 0 := by
  have hval := tildeA1_two_four_mul_add_three n
  set c : ℝ := ((Nat.choose (2 * n) n : ℝ) - (Nat.choose (2 * n) (n + 1) : ℝ)) /
    (2 : ℝ) ^ ((4 * (n : ℝ) + 3) / 2)
  have hc_num : 0 < (Nat.choose (2 * n) n : ℝ) - (Nat.choose (2 * n) (n + 1) : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr (choose_two_mul_succ_lt n))
  have hc_den : 0 < (2 : ℝ) ^ ((4 * (n : ℝ) + 3) / 2) := Real.rpow_pos_of_pos two_pos _
  have hc_pos : 0 < c := div_pos hc_num hc_den
  have heq : tildeA1Std 2 ((4 * n + 3 : ℕ) : ℝ) = (-1 : ℝ) ^ n * c := by
    change tildeA1 2 ((4 * n + 3 : ℕ) : ℝ) 1 1 = _
    rw [hval]
    dsimp only [c]
    ring
  rw [heq]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow : (-1 : ℝ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [hpow, one_mul]
    exact ⟨Real.sign_of_pos hc_pos, hc_pos.ne'⟩
  · have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hpow, neg_one_mul]
    exact ⟨Real.sign_of_neg (neg_lt_zero.mpr hc_pos), neg_ne_zero.mpr hc_pos.ne'⟩

private lemma tendsto_inv_four_mul_add_three_sq :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((4 * n + 3 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ by positivity) (fun n ↦ ?_)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : (n : ℝ) + 1 ≤ ((4 * n + 3 : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith
  exact one_div_le_one_div_of_le hpos hle

private lemma neighbour_relation_aux {m : ℕ} (hm : 1 ≤ m) :
    (∀ᶠ n : ℕ in Filter.atTop,
      tildeA1Std ((2 * (m : ℤ) : ℤ) : ℝ) ((4 * n + 3 : ℕ) : ℝ) ≠ 0) ∧
    Filter.Tendsto
      (fun n : ℕ ↦
        tildeA1Std ((2 * (m : ℤ) + 2 : ℤ) : ℝ) ((4 * n + 3 : ℕ) : ℝ) /
          tildeA1Std ((2 * (m : ℤ) : ℤ) : ℝ) ((4 * n + 3 : ℕ) : ℝ))
      Filter.atTop (nhds (neighbourLimit m)) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hm with h1 | hgt
    · have hk0 : k = 0 := by omega
      subst hk0
      have hne2 : ∀ n : ℕ,
          tildeA1Std ((2 * ((1 : ℕ) : ℤ) : ℤ) : ℝ) ((4 * n + 3 : ℕ) : ℝ) ≠ 0 := fun n ↦ by
        simpa using (tildeA1Std_two_four_mul_add_three_sign_and_ne_zero n).2
      refine ⟨Filter.Eventually.of_forall hne2, ?_⟩
      rw [neighbourLimit_one]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hrec := tildeA1_recurrence (m := 1) (ε := 1) zero_lt_one (nx := 2)
        (nt := (4 * n + 3 : ℕ)) (by omega)
      simp only [mul_one, one_pow, Int.cast_ofNat, Int.cast_natCast] at hrec
      have hz0 : tildeA1 (2 - 2) ((4 * n + 3 : ℕ) : ℝ) 1 1 = 0 := by
        simpa using tildeA1_zero_four_mul_add_three n
      rw [hz0] at hrec
      set t : ℝ := ((4 * n + 3 : ℕ) : ℝ)
      have ht7 : 7 ≤ t := by
        have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp only [t]
        push_cast
        linarith
      have h9 : (9 : ℝ) - t ^ 2 ≠ 0 := by nlinarith
      have h4_eq : tildeA1Std ((2 * ((1 : ℕ) : ℤ) + 2 : ℤ) : ℝ) t =
          4 * tildeA1Std ((2 * ((1 : ℕ) : ℤ) : ℤ) : ℝ) t := by
        have h4z : ((2 * ((1 : ℕ) : ℤ) + 2 : ℤ) : ℝ) = 4 := by norm_num
        have h2z : ((2 * ((1 : ℕ) : ℤ) : ℤ) : ℝ) = 2 := by norm_num
        have h22 : (2 : ℝ) + 2 = 4 := by norm_num
        rw [h4z, h2z]
        rw [h22] at hrec
        have hlin : (9 - t ^ 2) * tildeA1 4 t 1 1 = (9 - t ^ 2) * (4 * tildeA1 2 t 1 1) := by
          linear_combination hrec
        exact mul_left_cancel₀ h9 hlin
      rw [h4_eq, mul_div_cancel_right₀ _ (hne2 n)]
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨_, htend_prev⟩ := ih hk1
      have hL_gt : 1 < neighbourLimit k := one_lt_neighbourLimit hk1
      have hL_ne : neighbourLimit k ≠ 0 := by linarith
      have hpos_prev : ∀ᶠ n : ℕ in Filter.atTop,
          0 < tildeA1Std ((2 * (k : ℤ) + 2 : ℤ) : ℝ) ((4 * n + 3 : ℕ) : ℝ) /
            tildeA1Std ((2 * (k : ℤ) : ℤ) : ℝ) ((4 * n + 3 : ℕ) : ℝ) :=
        htend_prev.eventually (Ioi_mem_nhds (by linarith))
      have hcast_curr : ((2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = ((2 * (k : ℤ) + 2 : ℤ) : ℝ) := by
        push_cast; ring
      have hne_curr : ∀ᶠ n : ℕ in Filter.atTop,
          tildeA1Std ((2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) ((4 * n + 3 : ℕ) : ℝ) ≠ 0 := by
        filter_upwards [hpos_prev] with n hpos hzero
        rw [hcast_curr] at hzero
        rw [hzero, zero_div] at hpos
        exact lt_irrefl 0 hpos
      refine ⟨hne_curr, ?_⟩
      set X : ℝ := (2 * (k + 1) : ℝ)
      have hX4 : 4 ≤ X := by
        have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        dsimp only [X]
        linarith
      have hXm1_ne : X - 1 ≠ 0 := by linarith
      set q : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((4 * n + 3 : ℕ) : ℝ) ^ 2
      set r : ℕ → ℝ := fun n ↦
        tildeA1Std ((2 * (k : ℤ) + 2 : ℤ) : ℝ) ((4 * n + 3 : ℕ) : ℝ) /
          tildeA1Std ((2 * (k : ℤ) : ℤ) : ℝ) ((4 * n + 3 : ℕ) : ℝ)
      set G : ℕ → ℝ := fun n ↦
        (2 * X * (1 - 3 * (X ^ 2 - 1) * q n) -
          (X + 1) * (1 - (X - 1) ^ 2 * q n) * (r n)⁻¹) /
          ((X - 1) * (1 - (X + 1) ^ 2 * q n))
      have hq : Filter.Tendsto q Filter.atTop (nhds 0) := tendsto_inv_four_mul_add_three_sq
      have hr_inv : Filter.Tendsto (fun n ↦ (r n)⁻¹) Filter.atTop (nhds (neighbourLimit k)⁻¹) :=
        htend_prev.inv₀ hL_ne
      have hG_num : Filter.Tendsto
          (fun n ↦ 2 * X * (1 - 3 * (X ^ 2 - 1) * q n) -
            (X + 1) * (1 - (X - 1) ^ 2 * q n) * (r n)⁻¹)
          Filter.atTop
          (nhds (2 * X * (1 - 3 * (X ^ 2 - 1) * 0) -
            (X + 1) * (1 - (X - 1) ^ 2 * 0) * (neighbourLimit k)⁻¹)) := by
        refine Filter.Tendsto.sub ?_ ?_
        · exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hq))
        · exact (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hq))).mul
            hr_inv
      have hG_den : Filter.Tendsto (fun n ↦ (X - 1) * (1 - (X + 1) ^ 2 * q n))
          Filter.atTop (nhds ((X - 1) * (1 - (X + 1) ^ 2 * 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hq))
      have hG_den_ne : (X - 1) * (1 - (X + 1) ^ 2 * 0) ≠ 0 := by simpa using hXm1_ne
      have hG_lim : Filter.Tendsto G Filter.atTop (nhds (neighbourLimit (k + 1))) := by
        have hlim := hG_num.div hG_den hG_den_ne
        have heq_lim : (2 * X * (1 - 3 * (X ^ 2 - 1) * 0) -
              (X + 1) * (1 - (X - 1) ^ 2 * 0) * (neighbourLimit k)⁻¹) /
              ((X - 1) * (1 - (X + 1) ^ 2 * 0)) = neighbourLimit (k + 1) := by
          rw [neighbourLimit_succ hk1]
          dsimp only [X]
          field_simp [hXm1_ne, hL_ne]
          ring
        rwa [heq_lim] at hlim
      refine hG_lim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (k + 1), hne_curr] with n hn hAc
      set t : ℝ := ((4 * n + 3 : ℕ) : ℝ)
      have ht_gt : X + 1 < t := by
        have hk_n : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp only [X, t]
        push_cast
        linarith
      have ht_pos : 0 < t := by linarith
      have ht2_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_pos.ne'
      have hdiff_ne : (X + 1) ^ 2 - t ^ 2 ≠ 0 := by nlinarith
      have hrec := tildeA1_recurrence (m := 1) (ε := 1) zero_lt_one
        (nx := 2 * ((k + 1 : ℕ) : ℤ)) (nt := (4 * n + 3 : ℕ)) (by omega)
      simp only [mul_one, one_pow, Int.cast_natCast] at hrec
      have hx0 : (((2 : ℤ) * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = X := by
        dsimp only [X]; push_cast; ring
      have hxm : (((2 : ℤ) * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) - 2 = ((2 * (k : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      have hxp : (((2 : ℤ) * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 2 =
          ((2 * ((k + 1 : ℕ) : ℤ) + 2 : ℤ) : ℝ) := by
        push_cast; ring
      rw [hxm, hxp, hx0] at hrec
      set Ap : ℝ := tildeA1Std ((2 * (k : ℤ) : ℤ) : ℝ) t
      set Ac : ℝ := tildeA1Std ((2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) t
      set An : ℝ := tildeA1Std ((2 * ((k + 1 : ℕ) : ℤ) + 2 : ℤ) : ℝ) t
      have hAc_eq : tildeA1Std ((2 * (k : ℤ) + 2 : ℤ) : ℝ) t = Ac := by
        dsimp only [Ac]; rw [hcast_curr]
      have hrec' : (X + 1) * ((X - 1) ^ 2 - t ^ 2) * Ap +
          (X - 1) * ((X + 1) ^ 2 - t ^ 2) * An =
          2 * X * (3 * (X ^ 2 - 1) - t ^ 2) * Ac := by
        change _ = _ at hrec
        have hx_c : tildeA1 X t 1 1 = Ac := by dsimp only [Ac]; rw [← hx0]
        rw [hx_c] at hrec
        linear_combination hrec
      have hrinv : (r n)⁻¹ = Ap / Ac := by
        dsimp only [r]
        rw [hAc_eq, inv_div]
      have hden_eq : ((X - 1) * (1 - (X + 1) ^ 2 * q n)) * (-t ^ 2) =
          (X - 1) * ((X + 1) ^ 2 - t ^ 2) := by
        dsimp only [q]
        field_simp [ht2_ne]
        ring
      have hden_G_ne : (X - 1) * (1 - (X + 1) ^ 2 * q n) ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hden_eq
        exact mul_ne_zero hXm1_ne hdiff_ne hden_eq.symm
      have hnum_eq : (2 * X * (1 - 3 * (X ^ 2 - 1) * q n) -
            (X + 1) * (1 - (X - 1) ^ 2 * q n) * (r n)⁻¹) * (-t ^ 2 * Ac) =
          (X - 1) * ((X + 1) ^ 2 - t ^ 2) * An := by
        rw [hrinv]
        dsimp only [q]
        have halg : (2 * X * (1 - 3 * (X ^ 2 - 1) * (1 / t ^ 2)) -
              (X + 1) * (1 - (X - 1) ^ 2 * (1 / t ^ 2)) * (Ap / Ac)) * (-t ^ 2 * Ac) =
            2 * X * (3 * (X ^ 2 - 1) - t ^ 2) * Ac -
              (X + 1) * ((X - 1) ^ 2 - t ^ 2) * Ap := by
          field_simp [ht2_ne, hAc]
          ring
        rw [halg]
        linear_combination -hrec'
      dsimp only [G]
      rw [div_eq_div_iff hden_G_ne hAc]
      apply mul_right_cancel₀ (neg_ne_zero.mpr ht2_ne)
      calc (2 * X * (1 - 3 * (X ^ 2 - 1) * q n) -
              (X + 1) * (1 - (X - 1) ^ 2 * q n) * (r n)⁻¹) * Ac * -t ^ 2
          = (2 * X * (1 - 3 * (X ^ 2 - 1) * q n) -
              (X + 1) * (1 - (X - 1) ^ 2 * q n) * (r n)⁻¹) * (-t ^ 2 * Ac) := by ring
        _ = (X - 1) * ((X + 1) ^ 2 - t ^ 2) * An := hnum_eq
        _ = An * ((X - 1) * (1 - (X + 1) ^ 2 * q n)) * -t ^ 2 := by
            rw [← hden_eq]; ring

/-- Explicit form of Lemma 1: for every even `x : ℤ` with
`2 ≤ x`, the neighbour ratio `ã_1(x + 2, 4n + 3) / ã_1(x, 4n + 3)` converges to
`neighbourLimit (x.toNat / 2) > 1`. -/
theorem neighbour_relation_lemma_eq {x : ℤ} (heven : Even x) (hx : 2 ≤ x) :
    1 < neighbourLimit (x.toNat / 2) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          tildeA1Std ((x + 2 : ℤ) : ℝ) ((4 * n + 3 : ℕ) : ℝ) /
            tildeA1Std (x : ℝ) ((4 * n + 3 : ℕ) : ℝ))
        Filter.atTop (nhds (neighbourLimit (x.toNat / 2))) := by
  set m : ℕ := x.toNat / 2
  have hm : 1 ≤ m := by rcases heven with ⟨q, hq⟩; omega
  have hx_eq : x = 2 * (m : ℤ) := by rcases heven with ⟨q, hq⟩; omega
  refine ⟨one_lt_neighbourLimit hm, ?_⟩
  have haux := (neighbour_relation_aux hm).2
  rwa [← hx_eq] at haux

/-- **Lemma 1** (`\label{neighbour-relation-lemma}`, `main.tex:315-332`): for each fixed even
integer `x ≥ 2`, there exists `L > 1` such that
`lim_{n → ∞} ã_1(x + 2, 4n + 3) / ã_1(x, 4n + 3) = L`. -/
theorem neighbour_relation_lemma {x : ℤ} (heven : Even x) (hx : 2 ≤ x) :
    ∃ L : ℝ, 1 < L ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          tildeA1Std ((x + 2 : ℤ) : ℝ) ((4 * n + 3 : ℕ) : ℝ) /
            tildeA1Std (x : ℝ) ((4 * n + 3 : ℕ) : ℝ))
        Filter.atTop (nhds L) :=
  ⟨neighbourLimit (x.toNat / 2), neighbour_relation_lemma_eq heven hx⟩

/-- Subtype / `Filter.comap` form of **Lemma 1** indexed
directly by `{t : ℕ // t % 4 = 3}` along `Filter.comap Subtype.val Filter.atTop` (which equals
`Filter.atTop` on `{t : ℕ // t % 4 = 3}`). -/
theorem neighbour_relation_lemma_subtype {x : ℤ} (heven : Even x) (hx : 2 ≤ x) :
    ∃ L : ℝ, 1 < L ∧
      Filter.Tendsto
        (fun t : {t : ℕ // t % 4 = 3} ↦
          tildeA1Std ((x + 2 : ℤ) : ℝ) (t.1 : ℝ) / tildeA1Std (x : ℝ) (t.1 : ℝ))
        (Filter.comap Subtype.val Filter.atTop) (nhds L) ∧
      Filter.Tendsto
        (fun t : {t : ℕ // t % 4 = 3} ↦
          tildeA1Std ((x + 2 : ℤ) : ℝ) (t.1 : ℝ) / tildeA1Std (x : ℝ) (t.1 : ℝ))
        Filter.atTop (nhds L) := by
  obtain ⟨L, hL, htend⟩ := neighbour_relation_lemma heven hx
  have hdiv_nat : Filter.Tendsto (fun n : ℕ ↦ n / 4) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    exact Filter.eventually_atTop.mpr ⟨4 * b, fun n hn ↦ by omega⟩
  have hval_atTop : Filter.Tendsto (Subtype.val : {t : ℕ // t % 4 = 3} → ℕ)
      Filter.atTop Filter.atTop := by
    have : Nonempty {t : ℕ // t % 4 = 3} := ⟨⟨3, rfl⟩⟩
    rw [Filter.tendsto_atTop]
    intro b
    refine Filter.eventually_atTop.mpr ⟨⟨4 * b + 3, by omega⟩, fun t ht ↦ ?_⟩
    change 4 * b + 3 ≤ t.1 at ht
    omega
  have hcongr : ∀ t : {t : ℕ // t % 4 = 3},
      tildeA1Std ((x + 2 : ℤ) : ℝ) ((4 * (t.1 / 4) + 3 : ℕ) : ℝ) /
        tildeA1Std (x : ℝ) ((4 * (t.1 / 4) + 3 : ℕ) : ℝ) =
      tildeA1Std ((x + 2 : ℤ) : ℝ) (t.1 : ℝ) / tildeA1Std (x : ℝ) (t.1 : ℝ) := fun t ↦ by
    have ht_eq : 4 * (t.1 / 4) + 3 = t.1 := by have := t.2; omega
    rw [ht_eq]
  exact ⟨L, hL,
    (htend.comp (hdiv_nat.comp Filter.tendsto_comap)).congr hcongr,
    (htend.comp (hdiv_nat.comp hval_atTop)).congr hcongr⟩

private lemma sign_eq_of_div_pos {a b : ℝ} (h : 0 < a / b) :
    Real.sign a = Real.sign b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have ha : a < 0 := by
      have hmul : (a / b) * b < 0 := mul_neg_of_pos_of_neg h hb
      rwa [div_mul_cancel₀ _ hb.ne] at hmul
    rw [Real.sign_of_neg ha, Real.sign_of_neg hb]
  · simp at h
  · have ha : 0 < a := by
      have hmul : 0 < (a / b) * b := mul_pos h hb
      rwa [div_mul_cancel₀ _ hb.ne'] at hmul
    rw [Real.sign_of_pos ha, Real.sign_of_pos hb]

private lemma tildeA1Std_sign_pos_even {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.sign (tildeA1Std ((2 * (m : ℤ) : ℤ) : ℝ) ((4 * n + 3 : ℕ) : ℝ)) = (-1 : ℝ) ^ n := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hm with h1 | hgt
    · have hk0 : k = 0 := by omega
      subst hk0
      exact Filter.Eventually.of_forall fun n ↦ by
        simpa using (tildeA1Std_two_four_mul_add_three_sign_and_ne_zero n).1
    · have hk1 : 1 ≤ k := by omega
      have ihk := ih hk1
      have hpos : ∀ᶠ n : ℕ in Filter.atTop,
          0 < tildeA1Std ((2 * (k : ℤ) + 2 : ℤ) : ℝ) ((4 * n + 3 : ℕ) : ℝ) /
            tildeA1Std ((2 * (k : ℤ) : ℤ) : ℝ) ((4 * n + 3 : ℕ) : ℝ) :=
        (neighbour_relation_aux hk1).2.eventually
          (Ioi_mem_nhds (by linarith [one_lt_neighbourLimit hk1]))
      filter_upwards [ihk, hpos] with n hsign hdiv
      have hcast : ((2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = ((2 * (k : ℤ) + 2 : ℤ) : ℝ) := by
        push_cast; ring
      rw [hcast, sign_eq_of_div_pos hdiv, hsign]

/-- The `t ≡ 3 (mod 4)` half of **Theorem 4** (`\label{oscillation-middle-theorem}`,
`main.tex:312`): for every fixed nonzero even integer `x`, eventually as `n → ∞`,
`sgn(ã_1(x, 4n + 3)) = (-1)^n`. -/
theorem tildeA1Std_sign_four_mul_add_three {x : ℤ} (heven : Even x) (hx : x ≠ 0) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.sign (tildeA1Std (x : ℝ) ((4 * n + 3 : ℕ) : ℝ)) = (-1 : ℝ) ^ n := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · set m : ℕ := (-x).toNat / 2
    have hm : 1 ≤ m := by rcases heven with ⟨q, hq⟩; omega
    have hnx : -x = 2 * (m : ℤ) := by rcases heven with ⟨q, hq⟩; omega
    filter_upwards [tildeA1Std_sign_pos_even hm] with n hsign
    have hsymm := tildeA1_neg (m := 1) zero_lt_one (nx := x) (nt := (4 * n + 3 : ℕ)) (by omega)
    simp only [mul_one, Int.cast_natCast] at hsymm
    have hneg_cast : -(x : ℝ) = ((2 * (m : ℤ) : ℤ) : ℝ) := by
      have : (-x : ℝ) = ((2 * (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast hnx
      linarith
    change Real.sign (tildeA1 (x : ℝ) ((4 * n + 3 : ℕ) : ℝ) 1 1) = _
    rw [hsymm, hneg_cast]
    exact hsign
  · set m : ℕ := x.toNat / 2
    have hm : 1 ≤ m := by rcases heven with ⟨q, hq⟩; omega
    have hx_eq : x = 2 * (m : ℤ) := by rcases heven with ⟨q, hq⟩; omega
    rw [hx_eq]
    exact tildeA1Std_sign_pos_even hm

/-! ### Part 3: Diagonal `d = 0` Young Diagrams & Compiling `README.md#formalization-notes`
Counterexamples -/

/-- For even `w ≥ 1`, a square `w × w` Young diagram has equally many odd-step and even-step
diagrams (`main.tex:80`). -/
theorem oddStepCount_eq_evenStepCount_of_even {w : ℕ} (hw : 1 ≤ w) (heven : Even w) :
    oddStepCount w w = evenStepCount w w := by
  have heq := two_pow_mul_tildeA1_eq hw hw
  rcases heven with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have ht : k + k + (k + k) - 1 = 4 * (k - 1) + 3 := by omega
  have hsub0 : (((k + k : ℕ) : ℤ) - ((k + k : ℕ) : ℤ) : ℝ) = 0 := by ring
  rw [hsub0, ht, tildeA1_zero_four_mul_add_three (k - 1), mul_zero] at heq
  have hcast : (oddStepCount (k + k) (k + k) : ℝ) = (evenStepCount (k + k) (k + k) : ℝ) := by
    linarith
  exact_mod_cast hcast

/-- For odd `w = 2n + 1`, the difference between odd-step and even-step `(2n + 1) × (2n + 1)` Young
diagram counts equals `(-1)^n * C(2n, n)` (`main.tex:80`). -/
theorem oddStepCount_sub_evenStepCount_odd_diag (n : ℕ) :
    (oddStepCount (2 * n + 1) (2 * n + 1) : ℤ) - (evenStepCount (2 * n + 1) (2 * n + 1) : ℤ) =
      (-1 : ℤ) ^ n * (Nat.choose (2 * n) n : ℤ) := by
  have hw : 1 ≤ 2 * n + 1 := by omega
  have heq := two_pow_mul_tildeA1_eq hw hw
  have hsub0 : (((2 * n + 1 : ℕ) : ℤ) - ((2 * n + 1 : ℕ) : ℤ) : ℝ) = 0 := by ring
  have ht : (2 * n + 1) + (2 * n + 1) - 1 = 4 * n + 1 := by omega
  have hexp : (((2 * n + 1 + (2 * n + 1) : ℕ) : ℝ) / 2 - 1 / 2) = (4 * (n : ℝ) + 1) / 2 := by
    push_cast; ring
  have hpow_ne : (2 : ℝ) ^ ((4 * (n : ℝ) + 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos two_pos _).ne'
  rw [hsub0, ht, hexp, tildeA1_zero_four_mul_add_one n] at heq
  have hreal : (oddStepCount (2 * n + 1) (2 * n + 1) : ℝ) -
      (evenStepCount (2 * n + 1) (2 * n + 1) : ℝ) =
      (-1 : ℝ) ^ n * (Nat.choose (2 * n) n : ℝ) := by
    rw [← heq]
    field_simp [hpow_ne]
  exact_mod_cast hreal

/-- Exact characterization of diagonal (`d = 0`, `h = w`) Young diagram step-parity dominance:
for `1 ≤ w`, `oddStepCount w w > evenStepCount w w` holds if and only if `w % 4 = 1`. -/
theorem oddStepCount_gt_evenStepCount_diag_iff {w : ℕ} (hw : 1 ≤ w) :
    oddStepCount w w > evenStepCount w w ↔ w % 4 = 1 := by
  rcases Nat.even_or_odd w with hev | ⟨n, rfl⟩
  · have heq := oddStepCount_eq_evenStepCount_of_even hw hev
    rcases hev with ⟨k, rfl⟩
    rw [heq]
    exact ⟨fun h ↦ (lt_irrefl _ h).elim, fun h ↦ by omega⟩
  · have hdiff := oddStepCount_sub_evenStepCount_odd_diag n
    have hgt_iff : oddStepCount (2 * n + 1) (2 * n + 1) >
          evenStepCount (2 * n + 1) (2 * n + 1) ↔
        (0 : ℤ) < (oddStepCount (2 * n + 1) (2 * n + 1) : ℤ) -
          (evenStepCount (2 * n + 1) (2 * n + 1) : ℤ) := by omega
    rw [hgt_iff, hdiff]
    have hch : (0 : ℤ) < (Nat.choose (2 * n) n : ℤ) :=
      Int.ofNat_lt.mpr (Nat.choose_pos (by omega))
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hpow : (-1 : ℤ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [hpow, one_mul]
      exact ⟨fun _ ↦ by omega, fun _ ↦ hch⟩
    · have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      rw [hpow, neg_one_mul]
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Canonical `YoungDiagram` outer-corner version of `oddStepCount_gt_evenStepCount_diag_iff`. -/
theorem card_oddCornerYoungDiagrams_gt_even_diag_iff {w : ℕ} (hw : 1 ≤ w) :
    (oddCornerYoungDiagrams w w).card > (evenCornerYoungDiagrams w w).card ↔ w % 4 = 1 := by
  rw [← oddStepCount_eq_card_oddCornerYoungDiagrams hw hw,
    ← evenStepCount_eq_card_evenCornerYoungDiagrams hw hw]
  exact oddStepCount_gt_evenStepCount_diag_iff hw

/-- Compiling counterexample refuting the `d = 0` instance of Theorem 2
(`\label{young-middle-theorem}`, `main.tex:72-74`): for every threshold `w₀`, `w = 4 * w₀ + 2 > w₀`
satisfies `(2 * w) % 8 = 4 ∈ {1, 2, 3, 4}` while `oddStepCount w w = evenStepCount w w`. -/
theorem young_middle_d_zero_counterexample :
    ¬ ∃ w₀ : ℕ, ∀ w : ℕ, w₀ < w →
      (oddStepCount w w > evenStepCount w w ↔ (2 * w) % 8 ∈ ({1, 2, 3, 4} : Finset ℕ)) := by
  rintro ⟨w₀, hw₀⟩
  set w : ℕ := 4 * w₀ + 2
  have hlt : w₀ < w := by omega
  have hw1 : 1 ≤ w := by omega
  have hmod8 : (2 * w) % 8 ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    have : (2 * w) % 8 = 4 := by dsimp only [w]; omega
    rw [this]
    decide
  have hgt : oddStepCount w w > evenStepCount w w := (hw₀ w hlt).mpr hmod8
  have hmod4 : w % 4 = 1 := (oddStepCount_gt_evenStepCount_diag_iff hw1).mp hgt
  dsimp only [w] at hmod4
  omega

/-- Compiling counterexample refuting the `t = ε` (`nt = 1`) boundary case of the second formula
in Example 1 (`\label{boundary-values-example}`, `main.tex:145`): for `ε > 0`,
`a(2ε - ε, ε, m, ε) = i`, whereas `mε (1 + m²ε²)^((1 - ε/ε)/2) = mε ∈ ℝ`. -/
theorem waveFunction_two_eps_sub_at_eps_ne {m ε : ℝ} (hε : 0 < ε) :
    waveFunction (2 * ε - ε) ε m ε ≠
      ((m * ε * (1 + m ^ 2 * ε ^ 2) ^ ((1 - ε / ε) / 2) : ℝ) : ℂ) := by
  have hsub : 2 * ε - ε = ε := by ring
  have hdiag := waveFunction_diag (m := m) hε (nt := 1) zero_lt_one
  simp only [Int.cast_one, one_mul, sub_self, zero_div, Real.rpow_zero, Complex.ofReal_one,
    mul_one] at hdiag
  intro heq
  have him := congrArg Complex.im heq
  rw [hsub, hdiag] at him
  simp at him

/-- Compiling counterexample refuting the `t = ε` (`nt = 1`) boundary case of the third formula
in Example 1 (`\label{boundary-values-example}`, `main.tex:146`): for `m > 0` and `ε > 0`,
`a(ε - 2ε, ε, m, ε) = a(-ε, ε, m, ε) = 0`, whereas the stated formula evaluates to
`mε + i m²ε² ≠ 0`. -/
theorem waveFunction_sub_two_eps_at_eps_ne {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    waveFunction (ε - 2 * ε) ε m ε ≠
      ((m * ε : ℂ) + Complex.I * ((2 - ε / ε) * m ^ 2 * ε ^ 2 : ℝ)) *
        ((1 + m ^ 2 * ε ^ 2 : ℝ) ^ ((1 - ε / ε) / 2) : ℝ) := by
  have hout := waveFunction_out_of_cone (x := ε - 2 * ε) (t := ε) (m := m) (ε := ε) hε
    (Or.inr (by linarith))
  rw [hout, div_self hε.ne', sub_self, zero_div, Real.rpow_zero]
  intro heq
  have hre := congrArg Complex.re heq.symm
  simp only [Complex.ofReal_one, mul_one, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, Complex.zero_re] at hre
  linarith [mul_pos hm hε]

/-- At `(x, t) = (2, 1)` (`n = 0` in `4n + 1`), `ã_1(2, 1) = Re a(2, 2) = 0`. -/
theorem tildeA1Std_two_one : tildeA1Std 2 1 = 0 := by
  rw [show tildeA1Std 2 1 = tildeA1 2 1 1 1 from rfl, tildeA1_def]
  have h2 : (1 : ℝ) + 1 = ((2 : ℤ) : ℝ) * 1 := by norm_num
  have hx2 : (2 : ℝ) = ((2 : ℤ) : ℝ) * 1 := by norm_num
  rw [hx2, h2, waveFunction_diag zero_lt_one (nt := 2) (by decide)]
  simp

/-- Compiling counterexample refuting the `n = 0` boundary case of Proposition 1's formula for
`ã_1(2, 4n + 1)` (`\label{middle-values-proposition}`, `main.tex:164`): `ã_1(2, 1) = 0`, whereas
`(-1)^0 / 2^((-1)/2) * 1 = √2 > 0`. -/
theorem tildeA1_two_one_ne_zero_formula :
    tildeA1Std 2 1 ≠ (-1 : ℝ) ^ (0 : ℕ) / (2 : ℝ) ^ ((-1 : ℝ) / 2) * (1 : ℝ) := by
  rw [tildeA1Std_two_one]
  have hpos : 0 < (-1 : ℝ) ^ (0 : ℕ) / (2 : ℝ) ^ ((-1 : ℝ) / 2) * (1 : ℝ) := by
    simp only [pow_zero, mul_one]
    exact div_pos zero_lt_one (Real.rpow_pos_of_pos two_pos _)
  exact hpos.ne
end Papers.arxiv_2210_07306
