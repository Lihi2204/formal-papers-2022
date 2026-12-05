module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shoan, "Enumeration of Tableaux of
   Unusual Shapes", arXiv:2206.11901, https://arxiv.org/abs/2206.11901. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11901.Defs
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedSummation

import Mathlib.Analysis.PSeries

/-!
# Hypergeometric Identities and Contiguous Relations for Tableaux Enumeration

Formalizes Sections 3.2 and 4.2 of Amir Shoan, *Enumeration of Tableaux of Unusual Shapes*
(`arXiv:2206.11901`, `main.tex`):

1. **Theorem 3.6** (`main.tex:433-443`): Gauss's `₂F₁(1)` summation in the convergent regime
   (`gauss_hypergeometric_one_of_re_pos`), terminating regime
   (`gauss_hypergeometric_one_terminating`), non-vacuity check (`thm3_6_nonvacuous`), and
   divergence witness (`thm3_6_divergent_witness`).
2. **Theorem 3.7** (`main.tex:447-666`):
   `terminating_two_one_neg_natCast_one`, `two_one_neg_natCast_one`.
3. **Theorem 3.8** (`main.tex:669-692`): `three_two_contiguous_complex` (DLMF 16.4.13),
   non-vacuity check (`thm3_8_nonvacuous`), and divergence witness (`thm3_8_divergent_witness`).
4. **Lemmas 3.10–3.11 & Theorem 3.9** (`main.tex:696-1040`): `lemma_3_10`,
   `lemma_3_11`, `three_two_contiguous_neg_natCast`, `three_two_contiguous_neg_natCast_generalized`.
   (Theorem 3.9's `0 ≤ c ≤ e` tacitly requires `1 ≤ e` so `d * e ≠ 0`; `lemma_3_11` takes `1 ≤ c`
   to divide by `c / (de)`.)
5. **Section 4.2** (`main.tex:1192-1289`): terminating forms `three_two_iter_{one,two,three}` and
   complex forms `three_two_iter_{one,two,three}_complex`.

## Formalization Notes

- **`main.tex:434-443` (Theorem 3.6)**: Definition 3.2 defines `₂F₁(a, b; c; 1)` strictly as an
  infinite series (`ordinaryHypergeometric`) without analytic continuation, whereas Theorem 3.6
  omits the DLMF Theorem 15.4.20 convergence condition `0 < (c - a - b).re`
  (`thm3_6_divergent_witness` at `(1, 2, 3/2)`); `gauss_hypergeometric_one_of_re_pos` proves the
  repaired convergent statement.
- **`main.tex:670-692` (Theorem 3.8)**: states `0 < (e - a).re` and `d + e - b - c ∉ {0, -1, ...}`
  (for analytic continuation) rather than the Definition 3.2 series-convergence condition
  `0 < (d + e - a - b - c).re` (`thm3_8_divergent_witness` at `(1, 0, 2, 1, 2)` where LHS = `1`
  while both RHS series diverge); `three_two_contiguous_complex` proves the repaired form.
-/

public section

namespace Papers.arxiv_2206_11901

open Filter Finset Polynomial
open scoped Asymptotics Nat Topology

section Helpers

private lemma ascPochhammer_ne_zero {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k < n, c + (k : K) ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma ascPochhammer_shift_ne_zero {K : Type*} [Field K] {c : K} {m : ℕ}
    (hc : ∀ j ≤ m, c + (j : K) ≠ 0) : (ascPochhammer K m).eval (c + 1) ≠ 0 :=
  ascPochhammer_ne_zero fun j hj ↦ by
    simpa [add_assoc, add_comm, add_left_comm, Nat.cast_add, Nat.cast_one] using
      hc (j + 1) (by omega)

private lemma natCast_add_ne_zero {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 1 ≤ d) (k : ℕ) : (d : K) + (k : K) ≠ 0 := by
  exact_mod_cast (show d + k ≠ 0 by omega)

private lemma natCast_sub_ne_zero {K : Type*} [Field K] [CharZero K]
    {e k : ℕ} (hke : k < e) : (e : K) - (k : K) ≠ 0 := by
  have h : ((e - k : ℕ) : K) ≠ 0 := by exact_mod_cast (show e - k ≠ 0 by omega)
  rwa [Nat.cast_sub hke.le] at h

private lemma neg_natCast_add_ne_zero_of_lt {K : Type*} [Field K] [CharZero K]
    {e k : ℕ} (hke : k < e) : -(e : K) + (k : K) ≠ 0 := fun h ↦
  absurd (Nat.cast_injective (by linear_combination h : ((k : ℕ) : K) = (e : K))) (by omega)

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a : ℕ) :
    ∑ t ∈ Finset.Icc 1 a, f t = ∑ s ∈ Finset.range a, f (s + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le a)), Finset.sum_range_succ, ih]

private lemma ascPochhammer_eval_natCast_eq_sum_Icc {R : Type*} [CommRing R] (a m : ℕ) :
    (ascPochhammer R (m + 1)).eval (a : R) =
      ((m + 1 : ℕ) : R) * ∑ t ∈ Finset.Icc 1 a, (ascPochhammer R m).eval (t : R) := by
  rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]
  have hstep : ∀ s : ℕ, ((m + 1 : ℕ) : R) * (ascPochhammer R m).eval ((s + 1 : ℕ) : R) =
      (ascPochhammer R (m + 1)).eval ((s + 1 : ℕ) : R) -
        (ascPochhammer R (m + 1)).eval (s : R) := fun s ↦ by
    rw [ascPochhammer_succ_eval, Hypergeometric.ascPochhammer_eval_succ_left]; push_cast; ring
  simp_rw [hstep, Finset.sum_range_sub (fun s ↦ (ascPochhammer R (m + 1)).eval (s : R)) a]
  rw [Nat.cast_zero, Hypergeometric.ascPochhammer_eval_succ_left m (0 : R), zero_mul, sub_zero]

private noncomputable def teleAux {K : Type*} [Field K] (A B C D E : K) : ℕ → K
  | 0 => 0
  | k + 1 =>
      (A * C / (D * E)) *
        Hypergeometric.generalizedCoeff ![A + 1, B + 1, C + 1] ![D + 1, E + 1] 1 k

private lemma three_two_coeff_tele {K : Type*} [Field K] [CharZero K]
    (A B C D E : K) (k : ℕ)
    (hD : ∀ j ≤ k, D + (j : K) ≠ 0) (hE : ∀ j ≤ k, E + (j : K) ≠ 0) :
    Hypergeometric.generalizedCoeff ![A, B, C] ![D, E] 1 k -
        ((C * (E - A) / (D * E)) *
            Hypergeometric.generalizedCoeff ![A, B + 1, C + 1] ![D + 1, E + 1] 1 k +
          ((D - C) / D) * Hypergeometric.generalizedCoeff ![A, B + 1, C] ![D + 1, E] 1 k) =
      teleAux A B C D E (k + 1) - teleAux A B C D E k := by
  have hD0 : D ≠ 0 := by simpa using hD 0 (Nat.zero_le k)
  have hE0 : E ≠ 0 := by simpa using hE 0 (Nat.zero_le k)
  cases k with
  | zero =>
    simp only [teleAux, Hypergeometric.generalizedCoeff_zero, mul_one, sub_zero]
    field_simp [hD0, hE0]; ring
  | succ m =>
    have hDm : (ascPochhammer K m).eval (D + 1) ≠ 0 :=
      ascPochhammer_shift_ne_zero fun j hj ↦ hD j (Nat.le_succ_of_le hj)
    have hEm : (ascPochhammer K m).eval (E + 1) ≠ 0 :=
      ascPochhammer_shift_ne_zero fun j hj ↦ hE j (Nat.le_succ_of_le hj)
    have hDm1 : D + 1 + (m : K) ≠ 0 := by
      simpa [add_assoc, add_comm, add_left_comm, Nat.cast_succ] using hD (m + 1) (le_refl _)
    have hEm1 : E + 1 + (m : K) ≠ 0 := by
      simpa [add_assoc, add_comm, add_left_comm, Nat.cast_succ] using hE (m + 1) (le_refl _)
    have hm1 : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hmf : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    simp only [teleAux, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    rw [Hypergeometric.ascPochhammer_eval_succ_left m A,
      Hypergeometric.ascPochhammer_eval_succ_left m B,
      Hypergeometric.ascPochhammer_eval_succ_left m C,
      Hypergeometric.ascPochhammer_eval_succ_left m D,
      Hypergeometric.ascPochhammer_eval_succ_left m E,
      ascPochhammer_succ_eval m (A + 1), ascPochhammer_succ_eval m (B + 1),
      ascPochhammer_succ_eval m (C + 1), ascPochhammer_succ_eval m (D + 1),
      ascPochhammer_succ_eval m (E + 1), Nat.factorial_succ m, Nat.cast_mul, Nat.cast_succ]
    field_simp [hD0, hE0, hDm, hEm, hDm1, hEm1, hm1, hmf]; ring

private lemma three_two_coeff_tele_last {K : Type*} [Field K] [CharZero K]
    (A B D E : K) (m : ℕ)
    (hD : ∀ j ≤ m + 1, D + (j : K) ≠ 0) (hE : ∀ j ≤ m, E + (j : K) ≠ 0) :
    Hypergeometric.generalizedCoeff ![A, B, -((m + 1 : ℕ) : K)] ![D, E] 1 (m + 1) -
        ((D - (-((m + 1 : ℕ) : K))) / D) *
          Hypergeometric.generalizedCoeff
            ![A, B + 1, -((m + 1 : ℕ) : K)] ![D + 1, E] 1 (m + 1) =
      -(teleAux A B (-((m + 1 : ℕ) : K)) D E (m + 1)) := by
  have hD0 : D ≠ 0 := by simpa using hD 0 (Nat.zero_le _)
  have hE0 : E ≠ 0 := by simpa using hE 0 (Nat.zero_le _)
  have hDm : (ascPochhammer K m).eval (D + 1) ≠ 0 :=
    ascPochhammer_shift_ne_zero fun j hj ↦ hD j (Nat.le_succ_of_le hj)
  have hEm : (ascPochhammer K m).eval (E + 1) ≠ 0 := ascPochhammer_shift_ne_zero hE
  have hDm1 : D + 1 + (m : K) ≠ 0 := by
    simpa [add_assoc, add_comm, add_left_comm, Nat.cast_succ] using hD (m + 1) (le_refl _)
  have hm1 : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hmf : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  simp only [teleAux, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  rw [Hypergeometric.ascPochhammer_eval_succ_left m A,
    Hypergeometric.ascPochhammer_eval_succ_left m B,
    Hypergeometric.ascPochhammer_eval_succ_left m (-((m + 1 : ℕ) : K)),
    Hypergeometric.ascPochhammer_eval_succ_left m D,
    Hypergeometric.ascPochhammer_eval_succ_left m E,
    ascPochhammer_succ_eval m (B + 1), ascPochhammer_succ_eval m (D + 1),
    Nat.factorial_succ m, Nat.cast_mul, Nat.cast_succ]
  field_simp [hD0, hE0, hDm, hEm, hDm1, hm1, hmf]; ring

end Helpers

/-! ### 1. Gauss's Theorem at `z = 1` (Theorems 3.6 and 3.7) -/

section GaussAtOne

/-- **Gauss's hypergeometric summation theorem at `z = 1` (convergent regime)**: for `a, b, c : ℂ`
with `c + n ≠ 0` (`∀ n : ℕ`) and `0 < (c - a - b).re`,
`₂F₁(a, b; c; 1) = Γ(c) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b))`. -/
theorem gauss_hypergeometric_one_of_re_pos (a b c : ℂ)
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    ordinaryHypergeometric a b c (1 : ℂ) =
      Complex.Gamma c * Complex.Gamma (c - a - b) /
        (Complex.Gamma (c - a) * Complex.Gamma (c - b)) := by
  rw [ordinaryHypergeometric_eq_tsum]
  simpa only [one_pow, smul_eq_mul, mul_one] using
    Complex.tsum_ordinaryHypergeometricCoefficient hc hcab

/-- **Gauss's hypergeometric summation theorem at `z = 1` (terminating regime)**: when
`a = -(m : ℂ)` (`m : ℕ`), `c + n ≠ 0` (`∀ n : ℕ`), and `c - b + n ≠ 0` (`∀ n : ℕ`),
`₂F₁(-m, b; c; 1) = Γ(c) * Γ(c + m - b) / (Γ(c + m) * Γ(c - b))`. -/
theorem gauss_hypergeometric_one_terminating (m : ℕ) (b c : ℂ)
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcb : ∀ n : ℕ, c - b + n ≠ 0) :
    ordinaryHypergeometric (-(m : ℂ)) b c (1 : ℂ) =
      Complex.Gamma c * Complex.Gamma (c - (-(m : ℂ)) - b) /
        (Complex.Gamma (c - (-(m : ℂ))) * Complex.Gamma (c - b)) := by
  have hc' : ∀ k : ℕ, c ≠ -(k : ℂ) := fun k hk ↦ hc k (by linear_combination hk)
  have hcb' : ∀ k : ℕ, c - b ≠ -(k : ℂ) := fun k hk ↦ hcb k (by linear_combination hk)
  have hGc : Complex.Gamma c ≠ 0 := Complex.Gamma_ne_zero hc'
  have hGcb : Complex.Gamma (c - b) ≠ 0 := Complex.Gamma_ne_zero hcb'
  have hpoch_c : (ascPochhammer ℂ m).eval c ≠ 0 := ascPochhammer_ne_zero fun k _ ↦ hc k
  have hGcm : Complex.Gamma (c + (m : ℂ)) = (ascPochhammer ℂ m).eval c * Complex.Gamma c :=
    (div_eq_iff hGc).mp (Complex.Gamma_add_nat_div_Gamma_eq c hc')
  have hGcbm : Complex.Gamma ((c - b) + (m : ℂ)) =
      (ascPochhammer ℂ m).eval (c - b) * Complex.Gamma (c - b) :=
    (div_eq_iff hGcb).mp (Complex.Gamma_add_nat_div_Gamma_eq (c - b) hcb')
  rw [ordinaryHypergeometric_neg_natCast_one m b (fun k _ ↦ hc k),
    show c - (-(m : ℂ)) - b = (c - b) + (m : ℂ) by ring,
    show c - (-(m : ℂ)) = c + (m : ℂ) by ring, hGcm, hGcbm]
  field_simp [hGc, hGcb, hpoch_c]

/-- Divergence witness for Gauss's `₂F₁(1)` summation formula without convergence assumption: at
`(a, b, c) = (1, 2, 3/2)`, all four pole exclusions `c, c - a, c - b, c - a - b ∉ {0, -1, -2, ...}`
hold, yet the defining infinite series fails to converge (`¬ Summable`). -/
theorem thm3_6_divergent_witness :
    let a : ℂ := 1
    let b : ℂ := 2
    let c : ℂ := (3 : ℂ) / 2
    (∀ n : ℕ, c ≠ -(n : ℂ)) ∧ (∀ n : ℕ, c - a ≠ -(n : ℂ)) ∧
      (∀ n : ℕ, c - b ≠ -(n : ℂ)) ∧ (∀ n : ℕ, c - a - b ≠ -(n : ℂ)) ∧
      ¬ Summable (ordinaryHypergeometricCoefficient a b c) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n h; have := congrArg Complex.re h; norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro n h; have := congrArg Complex.re h; norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro n h
    have h2 := congrArg (fun z : ℂ ↦ 2 * z.re) h
    norm_num at h2
    have hZ : (1 : ℤ) = 2 * (n : ℤ) := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (n : ℝ))
    omega
  · intro n h
    have h2 := congrArg (fun z : ℂ ↦ 2 * z.re) h
    norm_num at h2
    have hZ : (3 : ℤ) = 2 * (n : ℤ) := by exact_mod_cast (by linarith : (3 : ℝ) = 2 * (n : ℝ))
    omega
  · intro hs
    have hge : ∀ n : ℕ,
        ∃ r : ℝ, 1 ≤ r ∧ ordinaryHypergeometricCoefficient (1 : ℂ) 2 ((3 : ℂ) / 2) n = r := by
      intro n
      induction n with
      | zero => exact ⟨1, le_rfl, by simp [ordinaryHypergeometricCoefficient]⟩
      | succ k ih =>
        obtain ⟨r, hr, hck⟩ := ih
        have hrec : ordinaryHypergeometricCoefficient (1 : ℂ) 2 ((3 : ℂ) / 2) (k + 1) =
            ordinaryHypergeometricCoefficient (1 : ℂ) 2 ((3 : ℂ) / 2) k *
              (((2 : ℂ) + k) / ((3 : ℂ) / 2 + k)) := by
          have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
          have hk3 : ((3 : ℂ) / 2 + k) ≠ 0 := by
            intro h; have := congrArg Complex.re h; norm_num at this
            linarith [Nat.cast_nonneg (α := ℝ) k]
          have hpk : (ascPochhammer ℂ k).eval ((3 : ℂ) / 2) ≠ 0 :=
            ascPochhammer_ne_zero fun j _ h ↦ by
              have := congrArg Complex.re h; norm_num at this
              linarith [Nat.cast_nonneg (α := ℝ) j]
          simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, ascPochhammer_succ_eval,
            Nat.cast_mul, mul_inv_rev]
          field_simp [hk1, hkf, hk3, hpk]
          push_cast; ring
        have hstep_pos : (0 : ℝ) < ((3 : ℝ) / 2 + k) := by positivity
        have hstep_ge : 1 ≤ ((2 : ℝ) + k) / ((3 : ℝ) / 2 + k) :=
          (one_le_div hstep_pos).mpr (by linarith)
        refine ⟨r * (((2 : ℝ) + k) / ((3 : ℝ) / 2 + k)), by nlinarith, ?_⟩
        rw [hrec, hck]; push_cast; ring
    have hre := (Complex.reCLM.summable hs).tendsto_atTop_zero
    have hle : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hre
      (Eventually.of_forall fun n ↦ by
        obtain ⟨r, hr, hc⟩ := hge n
        simpa [hc, Complex.reCLM_apply] using hr)
    linarith

/-- Joint non-vacuity check for `gauss_hypergeometric_one_of_re_pos`: `(1, 1, 3)` satisfies all
hypotheses and gives `₂F₁(1, 1; 3; 1) = 2`. -/
theorem thm3_6_nonvacuous :
    (∀ n : ℕ, (3 : ℂ) + n ≠ 0) ∧ 0 < ((3 : ℂ) - 1 - 1).re ∧
      ordinaryHypergeometric (1 : ℂ) 1 (3 : ℂ) (1 : ℂ) = 2 := by
  refine ⟨fun n h ↦ ?_, by norm_num, ?_⟩
  · have := congrArg Complex.re h; norm_num at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [ordinaryHypergeometric_eq_tsum]
    simpa only [one_pow, smul_eq_mul, mul_one] using
      Complex.tsum_ordinaryHypergeometricCoefficient_one_one_three

private lemma two_one_neg_natCast_term {K : Type*} [Field K] [CharZero K]
    {a b c n : ℕ} (hb : 1 ≤ b) (hac : a ≤ c) (hna : n ≤ a) :
    Hypergeometric.generalizedCoeff ![-(a : K), (b : K)] ![-(c : K)] 1 n =
      (((n + b - 1).choose n : K) * (a.choose n : K)) / (c.choose n : K) := by
  have hnf : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hcn : (c.choose n : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hna.trans hac)).ne'
  have hneg_a : (ascPochhammer K n).eval (-(a : K)) =
      (-1 : K) ^ n * (a.choose n : K) * (n ! : K) :=
    (div_eq_iff hnf).mp (Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial a n)
  have hneg_c : (ascPochhammer K n).eval (-(c : K)) =
      (-1 : K) ^ n * (c.choose n : K) * (n ! : K) :=
    (div_eq_iff hnf).mp (Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial c n)
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  rw [hneg_a, hneg_c, pochhammer_eq_choose_mul_factorial hb n, Nat.add_comm n b]
  field_simp [hnf, hcn, pow_ne_zero n (by norm_num : (-1 : K) ≠ 0)]

private lemma terminating_two_one_neg_natCast_pascal {K : Type*} [Field K] [CharZero K]
    (a b c : ℕ) (hb : 1 ≤ b) (hac : a + 1 ≤ c) :
    Hypergeometric.terminatingGeneralized (a + 1) ![-(↑(a + 1) : K), (b : K)] ![-(c : K)] 1 -
        Hypergeometric.terminatingGeneralized a ![-(a : K), (b : K)] ![-(c : K)] 1 =
      ((b : K) / (c : K)) *
        Hypergeometric.terminatingGeneralized a
          ![-(a : K), ((b + 1 : ℕ) : K)] ![-((c - 1 : ℕ) : K)] 1 := by
  have hsum_a1 :
      Hypergeometric.terminatingGeneralized (a + 1) ![-(↑(a + 1) : K), (b : K)] ![-(c : K)] 1 =
        ∑ n ∈ range (a + 2), (((n + b - 1).choose n : K) * ((a + 1).choose n : K)) /
          (c.choose n : K) :=
    Finset.sum_congr rfl fun n hn ↦
      two_one_neg_natCast_term hb hac (Nat.lt_succ_iff.mp (mem_range.mp hn))
  have hsum_a :
      Hypergeometric.terminatingGeneralized a ![-(a : K), (b : K)] ![-(c : K)] 1 =
        ∑ n ∈ range (a + 2), (((n + b - 1).choose n : K) * (a.choose n : K)) /
          (c.choose n : K) := by
    rw [Hypergeometric.terminatingGeneralized_def,
      Finset.sum_range_succ (fun n ↦ (((n + b - 1).choose n : K) * (a.choose n : K)) /
        (c.choose n : K)) (a + 1),
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self a), Nat.cast_zero, mul_zero, zero_div, add_zero]
    exact Finset.sum_congr rfl fun n hn ↦
      two_one_neg_natCast_term hb (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hn))
  have hsum_rhs :
      Hypergeometric.terminatingGeneralized a
          ![-(a : K), ((b + 1 : ℕ) : K)] ![-((c - 1 : ℕ) : K)] 1 =
        ∑ m ∈ range (a + 1), (((m + (b + 1) - 1).choose m : K) * (a.choose m : K)) /
          ((c - 1).choose m : K) :=
    Finset.sum_congr rfl fun m hm ↦
      two_one_neg_natCast_term (by omega) (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hm))
  rw [hsum_a1, hsum_a, hsum_rhs, ← Finset.sum_sub_distrib,
    Finset.sum_range_succ' (fun n ↦
      (((n + b - 1).choose n : K) * ((a + 1).choose n : K)) / (c.choose n : K) -
      (((n + b - 1).choose n : K) * (a.choose n : K)) / (c.choose n : K)) (a + 1)]
  simp_rw [Nat.choose_zero_right]; rw [sub_self, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hma : m ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hpascal : ((a + 1).choose (m + 1) : K) - (a.choose (m + 1) : K) = (a.choose m : K) := by
    rw [Nat.choose_succ_succ a m, Nat.cast_add, add_sub_cancel_right]
  have hcho_b : ((m + b).choose (m + 1) : K) * ((m + 1 : ℕ) : K) =
      ((m + b).choose m : K) * (b : K) := by
    have h := Nat.choose_succ_right_eq (m + b) m
    rw [Nat.add_sub_cancel_left] at h; exact_mod_cast h
  have hcho_c : (c.choose (m + 1) : K) * ((m + 1 : ℕ) : K) =
      ((c - 1).choose m : K) * (c : K) := by
    have h := Nat.add_one_mul_choose_eq (c - 1) m
    rw [Nat.sub_add_cancel (by omega), mul_comm c] at h; exact_mod_cast h.symm
  rw [show m + 1 + b - 1 = m + b by omega, show m + (b + 1) - 1 = m + b by omega,
    ← sub_div, ← mul_sub, hpascal]
  field_simp [(by exact_mod_cast (show c ≠ 0 by omega) : (c : K) ≠ 0),
    (by exact_mod_cast (Nat.choose_pos (show m + 1 ≤ c by omega)).ne' :
      (c.choose (m + 1) : K) ≠ 0),
    (by exact_mod_cast (Nat.choose_pos (show m ≤ c - 1 by omega)).ne' :
      ((c - 1).choose m : K) ≠ 0)]
  apply mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m : ((m + 1 : ℕ) : K) ≠ 0)
  linear_combination (a.choose m : K) * ((c - 1).choose m : K) * (c : K) * hcho_b -
    (b : K) * (a.choose m : K) * ((m + b).choose m : K) * hcho_c

/-- **Terminating `₂F₁(-a, b; -c; 1)` binomial ratio identity**: over any characteristic-zero
field `K`, for `a, b, c : ℕ` with `1 ≤ b` and `a ≤ c`,
`₂F₁(-a, b; -c; 1) = binom(c + b, a) / binom(c, a)`. -/
theorem terminating_two_one_neg_natCast_one {K : Type*} [Field K] [CharZero K]
    (a b c : ℕ) (hb : 1 ≤ b) (hac : a ≤ c) :
    Hypergeometric.terminatingGeneralized a ![-(a : K), (b : K)] ![-(c : K)] (1 : K) =
      ((c + b).choose a : K) / (c.choose a : K) := by
  induction a generalizing b c with
  | zero => simp
  | succ a ih =>
    have h_eq := eq_add_of_sub_eq' (terminating_two_one_neg_natCast_pascal (K := K) a b c hb hac)
    rw [h_eq, ih b c hb (by omega), ih (b + 1) (c - 1) (by omega) (by omega),
      show c - 1 + (b + 1) = c + b by omega]
    have h1 : (c.choose (a + 1) : K) * ((a + 1 : ℕ) : K) =
        (c.choose a : K) * ((c : K) - (a : K)) := by
      rw [← Nat.cast_sub (by omega)]; exact_mod_cast Nat.choose_succ_right_eq c a
    have h2 : (c.choose (a + 1) : K) * ((a + 1 : ℕ) : K) =
        ((c - 1).choose a : K) * (c : K) := by
      have h := Nat.add_one_mul_choose_eq (c - 1) a
      rw [Nat.sub_add_cancel (by omega), mul_comm c] at h; exact_mod_cast h.symm
    have h3 : ((c + b).choose (a + 1) : K) * ((a + 1 : ℕ) : K) =
        ((c + b).choose a : K) * ((c : K) + (b : K) - (a : K)) := by
      rw [← Nat.cast_add, ← Nat.cast_sub (by omega)]
      exact_mod_cast Nat.choose_succ_right_eq (c + b) a
    field_simp [(by exact_mod_cast (show c ≠ 0 by omega) : (c : K) ≠ 0),
      (by exact_mod_cast (Nat.choose_pos (show a ≤ c by omega)).ne' : (c.choose a : K) ≠ 0),
      (by exact_mod_cast (Nat.choose_pos (show a ≤ c - 1 by omega)).ne' :
        ((c - 1).choose a : K) ≠ 0),
      (by exact_mod_cast (Nat.choose_pos hac).ne' : (c.choose (a + 1) : K) ≠ 0)]
    apply mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero a : ((a + 1 : ℕ) : K) ≠ 0)
    linear_combination ((c + b).choose a : K) * ((c - 1).choose a : K) * (c : K) * h1 +
      ((c + b).choose a : K) * (b : K) * (c.choose a : K) * h2 -
      (c.choose a : K) * ((c - 1).choose a : K) * (c : K) * h3

/-- **Infinite-series `₂F₁(-a, b; -c; 1)` binomial ratio identity** for
`ordinaryHypergeometric`. -/
theorem two_one_neg_natCast_one {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (a b c : ℕ) (hb : 1 ≤ b) (hac : a ≤ c) :
    ordinaryHypergeometric (-(a : K)) (b : K) (-(c : K)) (1 : K) =
      ((c + b).choose a : K) / (c.choose a : K) := by
  rw [← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
    ← Hypergeometric.terminatingGeneralized_eq_generalized _ (1 : K) (m := a) (i₀ := 0) rfl]
  exact terminating_two_one_neg_natCast_one a b c hb hac

end GaussAtOne

/-! ### 2. Contiguous `₃F₂(1)` Relations (Theorems 3.8–3.9 and Lemmas 3.10–3.11) -/

section ContiguousThreeTwo

private lemma nonResonantLower_two {d e : ℂ}
    (hd : ∀ n : ℕ, d + n ≠ 0) (he : ∀ n : ℕ, e + n ≠ 0) :
    Hypergeometric.NonResonantLower ![d, e] := by
  rw [Hypergeometric.nonResonantLower_iff]; intro j m; fin_cases j <;> [exact hd m; exact he m]

private lemma balanceExcess_three_two {K : Type*} [AddCommGroup K] (a b c d e : K) :
    Hypergeometric.balanceExcess ![a, b, c] ![d, e] = d + e - a - b - c := by
  rw [Hypergeometric.balanceExcess_def, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  abel

/-- **Complex `₃F₂(1)` contiguous relation** (DLMF 16.4.13): for `a, b, c, d, e : ℂ` with
`d + n ≠ 0`, `e + n ≠ 0` (`∀ n : ℕ`), and `0 < (d + e - a - b - c).re`,
`₃F₂(a, b, c; d, e; 1) = (c * (e - a) / (d * e)) * ₃F₂(a, b + 1, c + 1; d + 1, e + 1; 1) +`
`((d - c) / d) * ₃F₂(a, b + 1, c; d + 1, e; 1)`. -/
theorem three_two_contiguous_complex (a b c d e : ℂ)
    (hd : ∀ n : ℕ, d + n ≠ 0) (he : ∀ n : ℕ, e + n ≠ 0)
    (hconv : 0 < (d + e - a - b - c).re) :
    Hypergeometric.generalized ![a, b, c] ![d, e] (1 : ℂ) =
      (c * (e - a) / (d * e)) *
          Hypergeometric.generalized ![a, b + 1, c + 1] ![d + 1, e + 1] (1 : ℂ) +
        ((d - c) / d) * Hypergeometric.generalized ![a, b + 1, c] ![d + 1, e] (1 : ℂ) := by
  have hd1 : ∀ n : ℕ, d + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hd (n + 1)
  have he1 : ∀ n : ℕ, e + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using he (n + 1)
  have hnr0 := nonResonantLower_two hd he
  have hnr1 := nonResonantLower_two hd1 he1
  have hnr2 := nonResonantLower_two hd1 he
  have hex0 : 0 < (Hypergeometric.balanceExcess ![a, b, c] ![d, e]).re := by
    rwa [balanceExcess_three_two]
  have hex1 : 0 < (Hypergeometric.balanceExcess ![a, b + 1, c + 1] ![d + 1, e + 1]).re := by
    rw [balanceExcess_three_two]; simpa only [show (d + 1) + (e + 1) - a - (b + 1) - (c + 1) =
      d + e - a - b - c by ring] using hconv
  have hex2 : 0 < (Hypergeometric.balanceExcess ![a, b + 1, c] ![d + 1, e]).re := by
    rw [balanceExcess_three_two]; simpa only [show (d + 1) + e - a - (b + 1) - c =
      d + e - a - b - c by ring] using hconv
  have hs0 := Hypergeometric.hasSum_generalized_one ![a, b, c] hnr0 hex0
  have hs1 := (Hypergeometric.hasSum_generalized_one ![a, b + 1, c + 1] hnr1 hex1).mul_left
    (c * (e - a) / (d * e))
  have hs2 := (Hypergeometric.hasSum_generalized_one ![a, b + 1, c] hnr2 hex2).mul_left
    ((d - c) / d)
  have htele : ∀ k : ℕ,
      Hypergeometric.generalizedCoeff ![a, b, c] ![d, e] 1 k -
        ((c * (e - a) / (d * e)) *
            Hypergeometric.generalizedCoeff ![a, b + 1, c + 1] ![d + 1, e + 1] 1 k +
          ((d - c) / d) * Hypergeometric.generalizedCoeff ![a, b + 1, c] ![d + 1, e] 1 k) =
        teleAux a b c d e (k + 1) - teleAux a b c d e k :=
    fun k ↦ three_two_coeff_tele a b c d e k (fun j _ ↦ hd j) (fun j _ ↦ he j)
  have hU_tend : Tendsto (teleAux a b c d e) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    suffices hc_lim : Tendsto
        (fun k : ℕ ↦ Hypergeometric.generalizedCoeff ![a + 1, b + 1, c + 1] ![d + 1, e + 1] 1 k)
        atTop (𝓝 0) by
      simpa only [teleAux, mul_zero] using hc_lim.const_mul (a * c / (d * e))
    by_cases hneg : ∃ i : Fin 3, ∃ m : ℕ, ![a + 1, b + 1, c + 1] i = -(m : ℂ)
    · obtain ⟨i, m, hi⟩ := hneg
      exact tendsto_atTop_of_eventually_const (i₀ := m + 1) fun k hk ↦
        Hypergeometric.generalizedCoeff_neg_natCast_eq_zero_of_lt ![d + 1, e + 1] 1 hi (by omega)
    · push Not at hneg
      have heq := Hypergeometric.isEquivalent_generalizedCoeff_one ![a + 1, b + 1, c + 1]
        hneg hnr1
      have hbal :
          -Hypergeometric.balanceExcess ![a + 1, b + 1, c + 1] ![d + 1, e + 1] - 1 =
            -(d + e - a - b - c) := by
        rw [balanceExcess_three_two]; ring
      have hpow_lim : Tendsto (fun k : ℕ ↦ (k : ℂ) ^ (-(d + e - a - b - c))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine ((tendsto_rpow_neg_atTop hconv).comp tendsto_natCast_atTop_atTop).congr' ?_
        filter_upwards [eventually_ne_atTop 0] with k hk
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        rw [Function.comp_apply, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hk_pos, Complex.neg_re]
      have hconst_lim := hpow_lim.const_mul
        ((∏ j : Fin 2, Complex.Gamma (![d + 1, e + 1] j)) /
          ∏ i : Fin 3, Complex.Gamma (![a + 1, b + 1, c + 1] i))
      rw [mul_zero] at hconst_lim
      exact heq.symm.tendsto_nhds (by simpa only [hbal] using hconst_lim)
  have hsum_lim :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ range N,
          (Hypergeometric.generalizedCoeff ![a, b, c] ![d, e] 1 k -
            ((c * (e - a) / (d * e)) *
                Hypergeometric.generalizedCoeff ![a, b + 1, c + 1] ![d + 1, e + 1] 1 k +
              ((d - c) / d) *
                Hypergeometric.generalizedCoeff ![a, b + 1, c] ![d + 1, e] 1 k)))
        atTop (𝓝 0) := by
    have hU0 : teleAux a b c d e 0 = 0 := by rfl
    simp_rw [htele, Finset.sum_range_sub (teleAux a b c d e), hU0, sub_zero]; exact hU_tend
  exact sub_eq_zero.mp (tendsto_nhds_unique (hs0.sub (hs1.add hs2)).tendsto_sum_nat hsum_lim)

/-- Divergence witness for the complex `₃F₂(1)` contiguous relation without series-convergence
assumption: at `(a, b, c, d, e) = (1, 0, 2, 1, 2)`, the analytic-continuation hypotheses
`0 < (e - a).re` and `d + e - b - c ∉ {0, -1, ...}` and standing non-resonance
`d, e ∉ {0, -1, ...}` hold, and the LHS converges to `1`, yet both RHS infinite series equal the
divergent harmonic series (`¬ Summable`). -/
theorem thm3_8_divergent_witness :
    let a : ℂ := 1
    let b : ℂ := 0
    let c : ℂ := 2
    let d : ℂ := 1
    let e : ℂ := 2
    0 < (e - a).re ∧ (∀ n : ℕ, d + e - b - c ≠ -(n : ℂ)) ∧
      (∀ n : ℕ, d + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, e + (n : ℂ) ≠ 0) ∧
      HasSum (Hypergeometric.generalizedCoeff ![a, b, c] ![d, e] (1 : ℂ)) 1 ∧
      ¬ Summable (Hypergeometric.generalizedCoeff ![a, b + 1, c + 1] ![d + 1, e + 1] (1 : ℂ)) ∧
      ¬ Summable (Hypergeometric.generalizedCoeff ![a, b + 1, c] ![d + 1, e] (1 : ℂ)) := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n h; have := congrArg Complex.re h; norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro n h; have := congrArg Complex.re h; norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro n h; have := congrArg Complex.re h; norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · have hterm : ∀ k : ℕ, k ≠ 0 →
        Hypergeometric.generalizedCoeff ![(1 : ℂ), 0, 2] ![1, 2] (1 : ℂ) k = 0 := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three]
      simp [Hypergeometric.ascPochhammer_eval_succ_left]
    convert hasSum_single (0 : ℕ) hterm
    simp
  · intro hs
    have hre := Complex.reCLM.summable hs
    have hterm : (fun n : ℕ ↦ Complex.reCLM
        (Hypergeometric.generalizedCoeff ![(1 : ℂ), 0 + 1, 2 + 1] ![1 + 1, 2 + 1] 1 n)) =
        fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) := by
      funext n
      have hc : Hypergeometric.generalizedCoeff
          ![(1 : ℂ), 0 + 1, 2 + 1] ![1 + 1, 2 + 1] (1 : ℂ) n = ((n : ℂ) + 1)⁻¹ := by
        have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
        have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have h3_ne : (ascPochhammer ℂ n).eval (3 : ℂ) ≠ 0 :=
          ascPochhammer_ne_zero fun k _ ↦ by exact_mod_cast (show 3 + k ≠ 0 by omega)
        have h1 : (ascPochhammer ℂ n).eval (1 : ℂ) = (n ! : ℂ) := ascPochhammer_eval_one ℂ n
        have h2 : (ascPochhammer ℂ n).eval (2 : ℂ) = (n ! : ℂ) * ((n : ℂ) + 1) := by
          have hsuc := ascPochhammer_eval_succ (S := ℂ) n 1
          rw [one_mul, h1, show (1 : ℂ) + 1 = 2 by norm_num, add_comm (1 : ℂ) (n : ℂ)] at hsuc
          exact hsuc
        rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, one_pow, mul_one, zero_add, show (2 : ℂ) + 1 = 3 by norm_num,
          show (1 : ℂ) + 1 = 2 by norm_num, h1, h2]
        field_simp [hn_ne, hn1_ne, h3_ne]
      rw [hc, Complex.reCLM_apply]
      simp only [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rw [hterm] at hre
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hre))
  · intro hs
    have hre := Complex.reCLM.summable hs
    have hterm : (fun n : ℕ ↦ Complex.reCLM
        (Hypergeometric.generalizedCoeff ![(1 : ℂ), 0 + 1, 2] ![1 + 1, 2] 1 n)) =
        fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) := by
      funext n
      have hc : Hypergeometric.generalizedCoeff
          ![(1 : ℂ), 0 + 1, 2] ![1 + 1, 2] (1 : ℂ) n = ((n : ℂ) + 1)⁻¹ := by
        have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
        have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have h1 : (ascPochhammer ℂ n).eval (1 : ℂ) = (n ! : ℂ) := ascPochhammer_eval_one ℂ n
        have h2 : (ascPochhammer ℂ n).eval (2 : ℂ) = (n ! : ℂ) * ((n : ℂ) + 1) := by
          have hsuc := ascPochhammer_eval_succ (S := ℂ) n 1
          rw [one_mul, h1, show (1 : ℂ) + 1 = 2 by norm_num, add_comm (1 : ℂ) (n : ℂ)] at hsuc
          exact hsuc
        rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, one_pow, mul_one, zero_add, show (1 : ℂ) + 1 = 2 by norm_num, h1, h2]
        field_simp [hn_ne, hn1_ne]
      rw [hc, Complex.reCLM_apply]
      simp only [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rw [hterm] at hre
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hre))

/-- Joint non-vacuity check for `three_two_contiguous_complex`: parameters `(1, 1, 1, 2, 3)` satisfy
both `0 < (d + e - a - b - c).re` and the non-resonant lower-parameter hypotheses. -/
theorem thm3_8_nonvacuous :
    ∃ a b c d e : ℂ, (∀ n : ℕ, d + n ≠ 0) ∧ (∀ n : ℕ, e + n ≠ 0) ∧
      0 < (d + e - a - b - c).re := by
  refine ⟨1, 1, 1, 2, 3, ?_, ?_, by norm_num⟩
  · intro n h; have := congrArg Complex.re h; norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro n h; have := congrArg Complex.re h; norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Reduction of `₃F₂(a, b, -c; d, -e; 1)` (`1 ≤ d`, `1 ≤ e`, `c ≤ e`) to a sum of shifted
`₃F₂(t, b + 1, -c + 1; d + 1, -e + 1; 1)` terms over `t ∈ [1, a]`. -/
theorem lemma_3_10 {K : Type*} [Field K] [CharZero K]
    (a c d e : ℕ) (b : ℤ) (hd : 1 ≤ d) (he : 1 ≤ e) (hce : c ≤ e) :
    Hypergeometric.terminatingGeneralized c ![(a : K), (b : K), -(c : K)]
        ![(d : K), -(e : K)] 1 =
      1 + ((b : K) * (c : K) / ((d : K) * (e : K))) *
        ∑ t ∈ Finset.Icc 1 a,
          Hypergeometric.terminatingGeneralized (c - 1)
            ![(t : K), (b : K) + 1, -(c : K) + 1] ![(d : K) + 1, -(e : K) + 1] 1 := by
  cases c with
  | zero => simp
  | succ m =>
    have hd0 : (d : K) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have he0 : (e : K) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
    rw [Hypergeometric.terminatingGeneralized_def, Nat.succ_sub_one,
      Finset.sum_range_succ'
        (fun k ↦ Hypergeometric.generalizedCoeff ![(a : K), (b : K), -(↑(m + 1) : K)]
          ![(d : K), -(e : K)] 1 k) (m + 1),
      Hypergeometric.generalizedCoeff_zero, add_comm]
    congr 1
    have hterm : ∀ k ∈ range (m + 1),
        Hypergeometric.generalizedCoeff ![(a : K), (b : K), -(↑(m + 1) : K)]
            ![(d : K), -(e : K)] 1 (k + 1) =
          ((b : K) * (↑(m + 1) : K) / ((d : K) * (e : K))) *
            ∑ t ∈ Finset.Icc 1 a,
              Hypergeometric.generalizedCoeff ![(t : K), (b : K) + 1, -(↑(m + 1) : K) + 1]
                ![(d : K) + 1, -(e : K) + 1] 1 k := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hk1 : ((k + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hdk : (ascPochhammer K k).eval ((d : K) + 1) ≠ 0 :=
        ascPochhammer_shift_ne_zero fun j _ ↦ natCast_add_ne_zero (K := K) hd j
      have hek : (ascPochhammer K k).eval (-(e : K) + 1) ≠ 0 :=
        ascPochhammer_shift_ne_zero fun j hj ↦ neg_natCast_add_ne_zero_of_lt (K := K) (by omega)
      rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one]
      rw [ascPochhammer_eval_natCast_eq_sum_Icc a k,
        Hypergeometric.ascPochhammer_eval_succ_left k (b : K),
        Hypergeometric.ascPochhammer_eval_succ_left k (-(↑(m + 1) : K)),
        Hypergeometric.ascPochhammer_eval_succ_left k (d : K),
        Hypergeometric.ascPochhammer_eval_succ_left k (-(e : K)),
        Nat.factorial_succ k, Nat.cast_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one]
      field_simp [hd0, he0, hkf, hk1, hdk, hek]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    exact congrArg _ Finset.sum_comm

/-- When `1 ≤ c ≤ e` and `1 ≤ d`, the terminating `₃F₂(a, b, -c; d, -e; 1)` contiguous identity
is equivalent to the summed relation on `1 ≤ n ≤ a`. -/
theorem lemma_3_11 {K : Type*} [Field K] [CharZero K]
    (a c d e : ℕ) (b : ℤ) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hce : c ≤ e) :
    (Hypergeometric.terminatingGeneralized c ![(a : K), (b : K), -(c : K)]
        ![(d : K), -(e : K)] 1 =
      (-(c : K) * ((e : K) + (a : K)) / ((d : K) * (e : K))) *
          Hypergeometric.terminatingGeneralized (c - 1)
            ![(a : K), (b : K) + 1, -(c : K) + 1] ![(d : K) + 1, -(e : K) + 1] 1 +
        (((d : K) + (c : K)) / (d : K)) *
          Hypergeometric.terminatingGeneralized c
            ![(a : K), (b : K) + 1, -(c : K)] ![(d : K) + 1, -(e : K)] 1) ↔
    ((a : K) + (b : K) *
        ∑ n ∈ Finset.Icc 1 a,
          Hypergeometric.terminatingGeneralized (c - 1)
            ![(n : K), (b : K) + 1, -(c : K) + 1] ![(d : K) + 1, -(e : K) + 1] 1 =
      ∑ n ∈ Finset.Icc 1 a,
        (((b : K) + 1) * ((d : K) + (c : K)) / ((d : K) + 1)) *
          Hypergeometric.terminatingGeneralized (c - 1)
            ![(n : K), (b : K) + 2, -(c : K) + 1] ![(d : K) + 2, -(e : K) + 1] 1 +
      ∑ n ∈ Finset.Icc 1 a,
        (((b : K) + 1) * (-(e : K) - (a : K)) * (1 - (c : K)) /
            (((d : K) + 1) * (-(e : K) + 1))) *
          Hypergeometric.terminatingGeneralized (c - 2)
            ![(n : K), (b : K) + 2, -(c : K) + 2] ![(d : K) + 2, -(e : K) + 2] 1) := by
  have hc0 : (c : K) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have hd0 : (d : K) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd1 : ((d : K) + 1) ≠ 0 := by exact_mod_cast (show d + 1 ≠ 0 by omega)
  have he0 : (e : K) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have hL := lemma_3_10 (K := K) a c d e b hd he hce
  have hR2 := lemma_3_10 (K := K) a c (d + 1) e (b + 1) (by omega) he hce
  simp only [Int.cast_add, Int.cast_one, Nat.cast_add, Nat.cast_one] at hR2
  have hR1 :
      Hypergeometric.terminatingGeneralized (c - 1)
          ![(a : K), (b : K) + 1, -(c : K) + 1] ![(d : K) + 1, -(e : K) + 1] 1 =
        1 + (((b : K) + 1) * (1 - (c : K)) / (((d : K) + 1) * (-(e : K) + 1))) *
          ∑ n ∈ Finset.Icc 1 a,
            Hypergeometric.terminatingGeneralized (c - 2)
              ![(n : K), (b : K) + 2, -(c : K) + 2] ![(d : K) + 2, -(e : K) + 2] 1 := by
    rcases Nat.eq_or_lt_of_le hc with rfl | hc2
    · simp
    · have hsub := lemma_3_10 (K := K) a (c - 1) (d + 1) (e - 1) (b + 1)
        (by omega) (by omega) (by omega)
      simp only [Int.cast_add, Int.cast_one, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub hc, Nat.cast_sub he] at hsub
      rw [show -((c : K) - 1) = -(c : K) + 1 by ring,
        show -((e : K) - 1) = -(e : K) + 1 by ring] at hsub
      rw [hsub, show c - 1 - 1 = c - 2 by omega, show ((b : K) + 1 + 1) = (b : K) + 2 by ring,
        show (-(c : K) + 1 + 1) = -(c : K) + 2 by ring,
        show ((d : K) + 1 + 1) = (d : K) + 2 by ring,
        show (-(e : K) + 1 + 1) = -(e : K) + 2 by ring]
      have he1' : ((e : K) - 1) ≠ 0 := by
        simpa using natCast_sub_ne_zero (K := K) (show 1 < e by omega)
      have he1 : (-(e : K) + 1) ≠ 0 := fun h ↦ he1' (by linear_combination -h)
      congr 2; field_simp [hd1, he1, he1']; ring
  let S0 := ∑ n ∈ Finset.Icc 1 a, Hypergeometric.terminatingGeneralized (c - 1)
    ![(n : K), (b : K) + 1, -(c : K) + 1] ![(d : K) + 1, -(e : K) + 1] 1
  let S1 := ∑ n ∈ Finset.Icc 1 a, Hypergeometric.terminatingGeneralized (c - 1)
    ![(n : K), (b : K) + 2, -(c : K) + 1] ![(d : K) + 2, -(e : K) + 1] 1
  let S2 := ∑ n ∈ Finset.Icc 1 a, Hypergeometric.terminatingGeneralized (c - 2)
    ![(n : K), (b : K) + 2, -(c : K) + 2] ![(d : K) + 2, -(e : K) + 2] 1
  have hscale :
      Hypergeometric.terminatingGeneralized c ![(a : K), (b : K), -(c : K)] ![(d : K), -(e : K)] 1 -
        ((-(c : K) * ((e : K) + (a : K)) / ((d : K) * (e : K))) *
            Hypergeometric.terminatingGeneralized (c - 1)
              ![(a : K), (b : K) + 1, -(c : K) + 1] ![(d : K) + 1, -(e : K) + 1] 1 +
          (((d : K) + (c : K)) / (d : K)) *
            Hypergeometric.terminatingGeneralized c
              ![(a : K), (b : K) + 1, -(c : K)] ![(d : K) + 1, -(e : K)] 1) =
        ((c : K) / ((d : K) * (e : K))) *
          (((a : K) + (b : K) * S0) -
            ((((b : K) + 1) * ((d : K) + (c : K)) / ((d : K) + 1)) * S1 +
              (((b : K) + 1) * (-(e : K) - (a : K)) * (1 - (c : K)) /
                (((d : K) + 1) * (-(e : K) + 1))) * S2)) := by
    rw [hL, hR1, hR2, show ((b : K) + 1 + 1) = (b : K) + 2 by ring,
      show ((d : K) + 1 + 1) = (d : K) + 2 by ring]
    change 1 + _ * S0 - (_ * (1 + _ * S2) + _ * (1 + _ * S1)) = _
    by_cases he1 : (-(e : K) + 1) = 0
    · have hce1 : e = 1 := Nat.cast_injective (by linear_combination -he1 : (e : K) = (1 : ℕ))
      have hc1_eq : c = 1 := by omega
      subst hc1_eq
      simp only [Nat.cast_one, sub_self, mul_zero, zero_div, mul_add]
      field_simp [hd0, hd1, he0]; ring
    · field_simp [hc0, hd0, hd1, he0, he1]; ring
  change _ ↔ (a : K) + (b : K) * S0 = _
  simp_rw [← Finset.mul_sum]
  change _ ↔ (a : K) + (b : K) * S0 = _ * S1 + _ * S2
  rw [← sub_eq_zero, hscale, mul_eq_zero,
    or_iff_right (div_ne_zero hc0 (mul_ne_zero hd0 he0)), sub_eq_zero]

/-- **Contiguous relation for terminating `₃F₂(a, b, -c; d, -e; 1)`**: over any
characteristic-zero field `K`, for `a, c, d, e : ℕ` (`1 ≤ d`, `1 ≤ e`, `c ≤ e`) and any `b : K`,
`₃F₂(a, b, -c; d, -e; 1) = (-c(e + a) / (de)) * ₃F₂(a, b + 1, -c + 1; d + 1, -e + 1; 1) +`
`((d + c) / d) * ₃F₂(a, b + 1, -c; d + 1, -e; 1)`. -/
theorem three_two_contiguous_neg_natCast {K : Type*} [Field K] [CharZero K]
    (a : ℕ) (b : K) (c d e : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) (hce : c ≤ e) :
    Hypergeometric.terminatingGeneralized c ![(a : K), b, -(c : K)] ![(d : K), -(e : K)] 1 =
      (-(c : K) * ((e : K) + (a : K)) / ((d : K) * (e : K))) *
          Hypergeometric.terminatingGeneralized (c - 1)
            ![(a : K), b + 1, -(c : K) + 1] ![(d : K) + 1, -(e : K) + 1] 1 +
        (((d : K) + (c : K)) / (d : K)) *
          Hypergeometric.terminatingGeneralized c
            ![(a : K), b + 1, -(c : K)] ![(d : K) + 1, -(e : K)] 1 := by
  cases c with
  | zero => simp [div_self (by exact_mod_cast (show d ≠ 0 by omega) : (d : K) ≠ 0)]
  | succ m =>
    have hc_coeff :
        -(↑(m + 1) : K) * ((e : K) + (a : K)) / ((d : K) * (e : K)) =
          (-(↑(m + 1) : K) * (-(e : K) - (a : K)) / ((d : K) * -(e : K))) := by
      field_simp [(by exact_mod_cast (show d ≠ 0 by omega) : (d : K) ≠ 0),
        (by exact_mod_cast (show e ≠ 0 by omega) : (e : K) ≠ 0)]; ring
    have hd_coeff : ((d : K) + (↑(m + 1) : K)) / (d : K) =
        ((d : K) - (-(↑(m + 1) : K))) / (d : K) := by ring
    rw [hc_coeff, hd_coeff, ← sub_eq_zero,
      Hypergeometric.terminatingGeneralized_def, Hypergeometric.terminatingGeneralized_def,
      Hypergeometric.terminatingGeneralized_def, Nat.succ_sub_one,
      Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1),
      mul_add, Finset.mul_sum, Finset.mul_sum]
    have hD : ∀ j ≤ m + 1, (d : K) + (j : K) ≠ 0 := fun j _ ↦ natCast_add_ne_zero hd j
    have hE : ∀ j ≤ m, -(e : K) + (j : K) ≠ 0 := fun j hj ↦
      neg_natCast_add_ne_zero_of_lt (by omega)
    have htele_sum :
        ∑ k ∈ range (m + 1),
            (Hypergeometric.generalizedCoeff ![(a : K), b, -(↑(m + 1) : K)]
                ![(d : K), -(e : K)] 1 k -
              ((-(↑(m + 1) : K) * (-(e : K) - (a : K)) / ((d : K) * -(e : K))) *
                  Hypergeometric.generalizedCoeff ![(a : K), b + 1, -(↑(m + 1) : K) + 1]
                    ![(d : K) + 1, -(e : K) + 1] 1 k +
                ((d : K) - -(↑(m + 1) : K)) / (d : K) *
                  Hypergeometric.generalizedCoeff ![(a : K), b + 1, -(↑(m + 1) : K)]
                    ![(d : K) + 1, -(e : K)] 1 k)) =
          teleAux (a : K) b (-(↑(m + 1) : K)) (d : K) (-(e : K)) (m + 1) := by
      have hcongr : ∀ k ∈ range (m + 1), _ =
          teleAux (a : K) b (-(↑(m + 1) : K)) (d : K) (-(e : K)) (k + 1) -
            teleAux (a : K) b (-(↑(m + 1) : K)) (d : K) (-(e : K)) k := fun k hk ↦
        three_two_coeff_tele (a : K) b (-(↑(m + 1) : K)) (d : K) (-(e : K)) k
          (fun j hj ↦ hD j (by have := mem_range.mp hk; omega))
          (fun j hj ↦ hE j (by have := mem_range.mp hk; omega))
      rw [Finset.sum_congr rfl hcongr,
        Finset.sum_range_sub (teleAux (a : K) b (-(↑(m + 1) : K)) (d : K) (-(e : K))) (m + 1)]
      simp [teleAux]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at htele_sum
    linear_combination htele_sum + three_two_coeff_tele_last (a : K) b (d : K) (-(e : K)) m hD hE

/-- **Infinite-series `Hypergeometric.generalized` form** of the terminating `₃F₂(1)` contiguous
relation over any topological characteristic-zero field `K`. -/
theorem three_two_contiguous_neg_natCast_generalized {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] (a : ℕ) (b : K) (c d e : ℕ)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hce : c ≤ e) :
    Hypergeometric.generalized ![(a : K), b, -(c : K)] ![(d : K), -(e : K)] 1 =
      (-(c : K) * ((e : K) + (a : K)) / ((d : K) * (e : K))) *
          Hypergeometric.generalized
            ![(a : K), b + 1, -(c : K) + 1] ![(d : K) + 1, -(e : K) + 1] 1 +
        (((d : K) + (c : K)) / (d : K)) *
          Hypergeometric.generalized
            ![(a : K), b + 1, -(c : K)] ![(d : K) + 1, -(e : K)] 1 := by
  rw [← Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (m := c) (i₀ := 2) rfl,
    ← Hypergeometric.terminatingGeneralized_eq_generalized
      ![(d : K) + 1, -(e : K)] 1 (m := c) (i₀ := 2) rfl,
    three_two_contiguous_neg_natCast a b c d e hd he hce]
  cases c with
  | zero => simp
  | succ m =>
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized
      ![(d : K) + 1, -(e : K) + 1] 1 (m := m) (i₀ := 2) (by push_cast; ring)]
    simp

end ContiguousThreeTwo

/-! ### 3. Section 4.2 Computational Algorithm (1-, 2-, and 3-Step Iterations) -/

section ComputationalAlgorithm

/-- **One-step reduction** of terminating `₃F₂(a, b, -c; d, -e; 1)` for `1 ≤ c ≤ e` and
`1 ≤ d`, keeping upper parameters in `-ℕ`. -/
theorem three_two_iter_one {K : Type*} [Field K] [CharZero K]
    (a : ℕ) (b : K) (c d e : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d) (hce : c ≤ e) :
    Hypergeometric.terminatingGeneralized c ![(a : K), b, -(c : K)] ![(d : K), -(e : K)] 1 =
      (-(c : K) * ((e : K) + (a : K)) / ((d : K) * (e : K))) *
          Hypergeometric.terminatingGeneralized (c - 1)
            ![(a : K), b + 1, -((c - 1 : ℕ) : K)] ![(d : K) + 1, -((e - 1 : ℕ) : K)] 1 +
        (((d : K) + (c : K)) / (d : K)) *
          Hypergeometric.terminatingGeneralized c
            ![(a : K), b + 1, -(c : K)] ![(d : K) + 1, -(e : K)] 1 := by
  have he : 1 ≤ e := hc.trans hce
  have hc1 : -(c : K) + 1 = -((c - 1 : ℕ) : K) := by rw [Nat.cast_sub hc]; ring
  have he1 : -(e : K) + 1 = -((e - 1 : ℕ) : K) := by rw [Nat.cast_sub he]; ring
  simpa only [hc1, he1] using three_two_contiguous_neg_natCast a b c d e hd he hce

/-- **Two-step reduction** of terminating `₃F₂(a, b, -c; d, -e; 1)` for `2 ≤ c ≤ e` and
`1 ≤ d`. -/
theorem three_two_iter_two {K : Type*} [Field K] [CharZero K]
    (a : ℕ) (b : K) (c d e : ℕ) (hc : 2 ≤ c) (hd : 1 ≤ d) (hce : c ≤ e) :
    Hypergeometric.terminatingGeneralized c ![(a : K), b, -(c : K)] ![(d : K), -(e : K)] 1 =
      (((c : K) * ((e : K) + (a : K)) * ((c : K) - 1) * ((e : K) + (a : K) - 1)) /
          ((d : K) * (e : K) * ((d : K) + 1) * ((e : K) - 1))) *
          Hypergeometric.terminatingGeneralized (c - 2)
            ![(a : K), b + 2, -((c - 2 : ℕ) : K)] ![(d : K) + 2, -((e - 2 : ℕ) : K)] 1 +
        (-(2 * ((d : K) + (c : K)) * (c : K) * ((e : K) + (a : K)) /
            (((d : K) + 1) * (d : K) * (e : K)))) *
          Hypergeometric.terminatingGeneralized (c - 1)
            ![(a : K), b + 2, -((c - 1 : ℕ) : K)] ![(d : K) + 2, -((e - 1 : ℕ) : K)] 1 +
        (((d : K) + (c : K)) * ((d : K) + (c : K) + 1) / ((d : K) * ((d : K) + 1))) *
          Hypergeometric.terminatingGeneralized c
            ![(a : K), b + 2, -(c : K)] ![(d : K) + 2, -(e : K)] 1 := by
  have h1 := three_two_iter_one a b c d e (by omega) hd hce
  have h2a := three_two_iter_one a (b + 1) (c - 1) (d + 1) (e - 1) (by omega) (by omega) (by omega)
  have h2b := three_two_iter_one a (b + 1) c (d + 1) e (by omega) (by omega) hce
  simp only [Nat.cast_add, Nat.cast_one, Nat.sub_sub, show (1 : ℕ) + 1 = 2 by rfl,
    show b + 1 + 1 = b + 2 by ring, show (d : K) + 1 + 1 = (d : K) + 2 by ring] at h2a h2b
  have hc1 : ((c - 1 : ℕ) : K) = (c : K) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have he1 : ((e - 1 : ℕ) : K) = (e : K) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [h1, h2a, h2b]; simp_rw [hc1, he1]
  field_simp [natCast_add_ne_zero (K := K) hd 0, natCast_add_ne_zero (K := K) hd 1,
    natCast_sub_ne_zero (K := K) (show 0 < e by omega),
    natCast_sub_ne_zero (K := K) (show 1 < e by omega)]; ring

/-- **Three-step reduction** of terminating `₃F₂(a, b, -c; d, -e; 1)` for `3 ≤ c ≤ e` and
`1 ≤ d`. -/
theorem three_two_iter_three {K : Type*} [Field K] [CharZero K]
    (a : ℕ) (b : K) (c d e : ℕ) (hc : 3 ≤ c) (hd : 1 ≤ d) (hce : c ≤ e) :
    Hypergeometric.terminatingGeneralized c ![(a : K), b, -(c : K)] ![(d : K), -(e : K)] 1 =
      (-((c : K) * ((e : K) + (a : K)) * ((c : K) - 1) * ((c : K) - 2) *
            ((e : K) + (a : K) - 1) * ((e : K) + (a : K) - 2)) /
          ((d : K) * (e : K) * ((d : K) + 1) * ((e : K) - 1) *
            ((d : K) + 2) * ((e : K) - 2))) *
          Hypergeometric.terminatingGeneralized (c - 3)
            ![(a : K), b + 3, -((c - 3 : ℕ) : K)] ![(d : K) + 3, -((e - 3 : ℕ) : K)] 1 +
        (3 * (c : K) * ((e : K) + (a : K)) * ((c : K) - 1) * ((e : K) + (a : K) - 1) *
            ((d : K) + (c : K)) /
          ((d : K) * (e : K) * ((d : K) + 1) * ((e : K) - 1) * ((d : K) + 2))) *
          Hypergeometric.terminatingGeneralized (c - 2)
            ![(a : K), b + 3, -((c - 2 : ℕ) : K)] ![(d : K) + 3, -((e - 2 : ℕ) : K)] 1 +
        (-(3 * ((d : K) + (c : K)) * (c : K) * ((e : K) + (a : K)) *
            ((d : K) + (c : K) + 1) /
          (((d : K) + 1) * (d : K) * (e : K) * ((d : K) + 2)))) *
          Hypergeometric.terminatingGeneralized (c - 1)
            ![(a : K), b + 3, -((c - 1 : ℕ) : K)] ![(d : K) + 3, -((e - 1 : ℕ) : K)] 1 +
        (((d : K) + (c : K)) * ((d : K) + (c : K) + 1) * ((d : K) + (c : K) + 2) /
          ((d : K) * ((d : K) + 1) * ((d : K) + 2))) *
          Hypergeometric.terminatingGeneralized c
            ![(a : K), b + 3, -(c : K)] ![(d : K) + 3, -(e : K)] 1 := by
  have h2 := three_two_iter_two a b c d e (by omega) hd hce
  have h3a := three_two_iter_one a (b + 2) (c - 2) (d + 2) (e - 2) (by omega) (by omega) (by omega)
  have h3b := three_two_iter_one a (b + 2) (c - 1) (d + 2) (e - 1) (by omega) (by omega) (by omega)
  have h3c := three_two_iter_one a (b + 2) c (d + 2) e (by omega) (by omega) hce
  simp only [Nat.cast_add, Nat.cast_two, Nat.sub_sub, show (2 : ℕ) + 1 = 3 by rfl,
    show (1 : ℕ) + 1 = 2 by rfl, show b + 2 + 1 = b + 3 by ring,
    show (d : K) + 2 + 1 = (d : K) + 3 by ring] at h3a h3b h3c
  have hc1 : ((c - 1 : ℕ) : K) = (c : K) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hc2 : ((c - 2 : ℕ) : K) = (c : K) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_two]
  have he1 : ((e - 1 : ℕ) : K) = (e : K) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have he2 : ((e - 2 : ℕ) : K) = (e : K) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_two]
  rw [h2, h3a, h3b, h3c]; simp_rw [hc1, hc2, he1, he2]
  field_simp [natCast_add_ne_zero (K := K) hd 0, natCast_add_ne_zero (K := K) hd 1,
    natCast_add_ne_zero (K := K) hd 2, natCast_sub_ne_zero (K := K) (show 0 < e by omega),
    natCast_sub_ne_zero (K := K) (show 1 < e by omega),
    natCast_sub_ne_zero (K := K) (show 2 < e by omega)]; ring

/-- **One-step reduction (complex parameters)**: literal `(a, b, c; d, e)` one-step contiguous
expansion for `₃F₂(a, b, c; d, e; 1)` under series convergence. -/
theorem three_two_iter_one_complex (a b c d e : ℂ)
    (hd : ∀ n : ℕ, d + n ≠ 0) (he : ∀ n : ℕ, e + n ≠ 0)
    (hconv : 0 < (d + e - a - b - c).re) :
    Hypergeometric.generalized ![a, b, c] ![d, e] (1 : ℂ) =
      (c * (e - a) / (d * e)) *
          Hypergeometric.generalized ![a, b + 1, c + 1] ![d + 1, e + 1] (1 : ℂ) +
        ((d - c) / d) * Hypergeometric.generalized ![a, b + 1, c] ![d + 1, e] (1 : ℂ) :=
  three_two_contiguous_complex a b c d e hd he hconv

/-- **Two-step reduction (complex parameters)**: literal `(a, b, c; d, e)` two-step contiguous
expansion for `₃F₂(a, b, c; d, e; 1)` under series convergence. -/
theorem three_two_iter_two_complex (a b c d e : ℂ)
    (hd : ∀ n : ℕ, d + n ≠ 0) (he : ∀ n : ℕ, e + n ≠ 0)
    (hconv : 0 < (d + e - a - b - c).re) :
    Hypergeometric.generalized ![a, b, c] ![d, e] (1 : ℂ) =
      (c * (e - a) * (c + 1) * (e + 1 - a) / (d * e * (d + 1) * (e + 1))) *
          Hypergeometric.generalized ![a, b + 2, c + 2] ![d + 2, e + 2] (1 : ℂ) +
        (2 * (d - c) * c * (e - a) / ((d + 1) * d * e)) *
          Hypergeometric.generalized ![a, b + 2, c + 1] ![d + 2, e + 1] (1 : ℂ) +
        ((d - c) * (d + 1 - c) / (d * (d + 1))) *
          Hypergeometric.generalized ![a, b + 2, c] ![d + 2, e] (1 : ℂ) := by
  have hd1 : ∀ n : ℕ, (d + 1) + n ≠ 0 := fun n ↦ by
    rw [show (d + 1) + (n : ℂ) = d + ((n + 1 : ℕ) : ℂ) by push_cast; ring]; exact hd (n + 1)
  have he1 : ∀ n : ℕ, (e + 1) + n ≠ 0 := fun n ↦ by
    rw [show (e + 1) + (n : ℂ) = e + ((n + 1 : ℕ) : ℂ) by push_cast; ring]; exact he (n + 1)
  have h1 := three_two_contiguous_complex a b c d e hd he hconv
  have h2a := three_two_contiguous_complex a (b + 1) (c + 1) (d + 1) (e + 1) hd1 he1 (by
    simpa only [show (d + 1) + (e + 1) - a - (b + 1) - (c + 1) =
      d + e - a - b - c by ring] using hconv)
  have h2b := three_two_contiguous_complex a (b + 1) c (d + 1) e hd1 he (by
    simpa only [show (d + 1) + e - a - (b + 1) - c = d + e - a - b - c by ring] using hconv)
  simp only [show b + 1 + 1 = b + 2 by ring, show c + 1 + 1 = c + 2 by ring,
    show d + 1 + 1 = d + 2 by ring, show e + 1 + 1 = e + 2 by ring] at h2a h2b
  rw [h1, h2a, h2b]
  have hd0 : d ≠ 0 := by simpa using hd 0
  have hd1' : d + 1 ≠ 0 := by simpa using hd 1
  have he0 : e ≠ 0 := by simpa using he 0
  have he1' : e + 1 ≠ 0 := by simpa using he 1
  field_simp [hd0, hd1', he0, he1']; ring

/-- **Three-step reduction (complex parameters)**: literal `(a, b, c; d, e)` three-step contiguous
expansion for `₃F₂(a, b, c; d, e; 1)` under series convergence. -/
theorem three_two_iter_three_complex (a b c d e : ℂ)
    (hd : ∀ n : ℕ, d + n ≠ 0) (he : ∀ n : ℕ, e + n ≠ 0)
    (hconv : 0 < (d + e - a - b - c).re) :
    Hypergeometric.generalized ![a, b, c] ![d, e] (1 : ℂ) =
      (c * (e - a) * (c + 1) * (c + 2) * (e + 1 - a) * (e + 2 - a) /
          (d * e * (d + 1) * (e + 1) * (d + 2) * (e + 2))) *
          Hypergeometric.generalized ![a, b + 3, c + 3] ![d + 3, e + 3] (1 : ℂ) +
        (3 * c * (e - a) * (c + 1) * (e + 1 - a) * (d - c) /
          (d * e * (d + 1) * (e + 1) * (d + 2))) *
          Hypergeometric.generalized ![a, b + 3, c + 2] ![d + 3, e + 2] (1 : ℂ) +
        (3 * (d - c) * c * (e - a) * (d - c + 1) / ((d + 1) * d * e * (d + 2))) *
          Hypergeometric.generalized ![a, b + 3, c + 1] ![d + 3, e + 1] (1 : ℂ) +
        ((d - c) * (d - c + 1) * (d - c + 2) / (d * (d + 1) * (d + 2))) *
          Hypergeometric.generalized ![a, b + 3, c] ![d + 3, e] (1 : ℂ) := by
  have hd1 : ∀ n : ℕ, (d + 1) + n ≠ 0 := fun n ↦ by
    rw [show (d + 1) + (n : ℂ) = d + ((n + 1 : ℕ) : ℂ) by push_cast; ring]; exact hd (n + 1)
  have he1 : ∀ n : ℕ, (e + 1) + n ≠ 0 := fun n ↦ by
    rw [show (e + 1) + (n : ℂ) = e + ((n + 1 : ℕ) : ℂ) by push_cast; ring]; exact he (n + 1)
  have hd2 : ∀ n : ℕ, (d + 2) + n ≠ 0 := fun n ↦ by
    rw [show (d + 2) + (n : ℂ) = d + ((n + 2 : ℕ) : ℂ) by push_cast; ring]; exact hd (n + 2)
  have he2 : ∀ n : ℕ, (e + 2) + n ≠ 0 := fun n ↦ by
    rw [show (e + 2) + (n : ℂ) = e + ((n + 2 : ℕ) : ℂ) by push_cast; ring]; exact he (n + 2)
  have h2 := three_two_iter_two_complex a b c d e hd he hconv
  have h3a := three_two_contiguous_complex a (b + 2) (c + 2) (d + 2) (e + 2) hd2 he2 (by
    simpa only [show (d + 2) + (e + 2) - a - (b + 2) - (c + 2) =
      d + e - a - b - c by ring] using hconv)
  have h3b := three_two_contiguous_complex a (b + 2) (c + 1) (d + 2) (e + 1) hd2 he1 (by
    simpa only [show (d + 2) + (e + 1) - a - (b + 2) - (c + 1) =
      d + e - a - b - c by ring] using hconv)
  have h3c := three_two_contiguous_complex a (b + 2) c (d + 2) e hd2 he (by
    simpa only [show (d + 2) + e - a - (b + 2) - c = d + e - a - b - c by ring] using hconv)
  simp only [show b + 2 + 1 = b + 3 by ring, show c + 2 + 1 = c + 3 by ring,
    show c + 1 + 1 = c + 2 by ring, show d + 2 + 1 = d + 3 by ring,
    show e + 2 + 1 = e + 3 by ring, show e + 1 + 1 = e + 2 by ring] at h3a h3b h3c
  rw [h2, h3a, h3b, h3c]
  have hd0 : d ≠ 0 := by simpa using hd 0
  have hd1' : d + 1 ≠ 0 := by simpa using hd 1
  have hd2' : d + 2 ≠ 0 := by simpa using hd 2
  have he0 : e ≠ 0 := by simpa using he 0
  have he1' : e + 1 ≠ 0 := by simpa using he 1
  have he2' : e + 2 ≠ 0 := by simpa using he 2
  field_simp [hd0, hd1', hd2', he0, he1', he2']; ring

end ComputationalAlgorithm

end Papers.arxiv_2206_11901
