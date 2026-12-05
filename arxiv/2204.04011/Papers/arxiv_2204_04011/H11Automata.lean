module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, Maciej Ulas, "Solutions
   of certain meta-Fibonacci recurrences", arXiv:2204.04011, https://arxiv.org/abs/2204.04011,
   DOI: https://doi.org/10.4064/aa220613-19-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.Decimation
public import PaperLib.Computability.RegularSequence.Basic
public import PaperLib.RingTheory.PowerSeries.DFinite
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2204_04011.GeneralRecurrence
public import Papers.arxiv_2204_04011.H11Sequence

import PaperLib.Computability.RegularSequence.Growth
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Mod-`2` Automaticity, Periodicity, and Explicit DFAOs for `h_{1,1}` (`arXiv:2204.04011`)

Formalizes the automatic-sequence and `k`-regular background results from Section 2 together with
the mod-`2` automaticity, dyadic periodicity, and explicit DFAO constructions for
`r(n) = h_{1,1}(n) mod 2` from Section 3 of Bartosz Sobolewski and Maciej Ulas, *Solutions of
certain meta-Fibonacci recurrences* (`arXiv:2204.04011`, DOI `10.4064/aa220613-19-1`,
*Acta Arithmetica*, 2023), inside `namespace Papers.arxiv_2204_04011` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_04011.kernel_thueMorseSign`,
  `Papers.arxiv_2204_04011.isAutomatic_iff_isAlgebraic_ratFunc`,
  `Papers.arxiv_2204_04011.isKRegular_complex_exists_isBigO_pow`: Section 2 background results.
- `Papers.arxiv_2204_04011.isAutomatic_rMod2`, `Papers.arxiv_2204_04011.isAutomatic_rSeq`,
  `Papers.arxiv_2204_04011.h11ModAutomaticQuestionProp_two`: `2`-automaticity of `r(n)`.
- `Papers.arxiv_2204_04011.rSeq_two_mul_add_one`,
  `Papers.arxiv_2204_04011.rSeq_two_mul_add_two_mod`,
  `Papers.arxiv_2204_04011.rSeq_eight_mul_add_two`,
  `Papers.arxiv_2204_04011.rSeq_eight_mul_add_six`,
  `Papers.arxiv_2204_04011.rSeq_eight_mul_add_four`,
  `Papers.arxiv_2204_04011.rSeq_sixteen_mul_add_eight`,
  `Papers.arxiv_2204_04011.rSeq_thirtyTwo_mul`,
  `Papers.arxiv_2204_04011.rSeq_thirtyTwo_mul_add_sixteen`: dyadic recurrences and periodicities.
- `Papers.arxiv_2204_04011.Fig2State`, `Papers.arxiv_2204_04011.fig2RawDFAO`,
  `Papers.arxiv_2204_04011.fig2RawDFAO_counterexample_seven`,
  `Papers.arxiv_2204_04011.rEvenDFAO`, `Papers.arxiv_2204_04011.rEvenDFAO_eval_digits`,
  `Papers.arxiv_2204_04011.RFullState`, `Papers.arxiv_2204_04011.rFullDFAO`,
  `Papers.arxiv_2204_04011.rFullDFAO_eval_digits`,
  `Papers.arxiv_2204_04011.isAutomatic_rSeq_of_dfao`: Figure 2 DFAOs.

## Source correspondence

- Section 2 (`main.tex:159-192`): `kernel_thueMorseSign`, `isAutomatic_iff_isAlgebraic_ratFunc`
  (Theorem 2.1), `isKRegular_complex_exists_isBigO_pow` (Theorem 2.2).
- Section 3 (`main.tex:391-490`): Theorem 3.8 (`isAutomatic_rMod2`, `isAutomatic_rSeq`,
  `h11ModAutomaticQuestionProp_two`), Theorem 3.9 (, ,
  `rMod2_two_mul_add_one` through `rSeq_thirtyTwo_mul_add_sixteen`), Figure 2 (,
  `Fig2State` through `isAutomatic_rSeq_of_dfao`).

## Formalization notes

In Figure 2 (, `main.tex:447-486`), states `(16n_4)`, `(16n_12)`, `(32n_4)`,
`(32n_12)` carry outputs `1, 0, 1, 0` (instead of `0, 1, 0, 1`) and `(16n_8)`, `(16n_10)` step on
`0, 1` to `(16n_12)`, `(16n_4)` (instead of `(16n_4)`, `(16n_12)`). At the palindrome `n = 7`
(`[1, 1, 1]`, `h_{1,1}(14) = 23`, `r(14) = 1`), `fig2RawDFAO` outputs `0` under both LSD-first and
MSB-first readings (`fig2RawDFAO_counterexample_seven`; cf. `fig2RawDFAO_counterexample_six` at
`n = 6`); restoring those labels gives `rEvenDFAO` (`rEvenDFAO_eval_digits`).
-/

namespace Papers.arxiv_2204_04011.TauCeti
export PaperLib.Computability (IsKRegular)
end Papers.arxiv_2204_04011.TauCeti

public section

namespace Papers.arxiv_2204_04011

open PaperLib

open scoped PowerSeries LaurentSeries Polynomial RatFunc

/-! ### Section 2: Background recalls on automatic and `k`-regular sequences -/

section Section2Recalls

/-- The `2`-kernel of the `±1`-valued Prouhet–Thue–Morse sequence `t` consists of `t` and `-t`. -/
theorem kernel_thueMorseSign :
    TauCeti.kernel 2 TauCeti.thueMorseSign =
      {TauCeti.thueMorseSign, -TauCeti.thueMorseSign} := by
  refine Set.Subset.antisymm (TauCeti.kernel_subset_of_mem_of_forall (Set.mem_insert _ _) ?_) ?_
  · rintro b (rfl | rfl) d hd <;> (obtain rfl | rfl : d = 0 ∨ d = 1 := by omega) <;>
      simp [funext_iff]
  · rintro b (rfl | rfl)
    · exact TauCeti.self_mem_kernel 2 TauCeti.thueMorseSign
    · rw [show -TauCeti.thueMorseSign = fun n ↦ TauCeti.thueMorseSign (2 * n + 1) from
        funext fun n ↦ (TauCeti.thueMorseSign_two_mul_add_one n).symm]
      exact TauCeti.apply_mul_add_mem_kernel one_lt_two

/-- Christol's theorem over `RatFunc K` for a finite field `K` of prime characteristic `p`:
`a : ℕ → K` is `p`-automatic iff `∑_{n ≥ 0} a_n X^n ∈ K⸨X⸩` is algebraic over `RatFunc K`. -/
theorem isAutomatic_iff_isAlgebraic_ratFunc (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [Finite K] [CharP K p] (a : ℕ → K) :
    TauCeti.IsAutomatic p a ↔
      IsAlgebraic (RatFunc K) ((PowerSeries.mk a : K⟦X⟧) : K⸨X⸩) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [PowerSeries.isAlgebraic_coe_iff (k := K) (K := K),
    PowerSeries.isAlgebraic_iff_isAutomatic_char_coeff (K := K) p]
  simp

/-- Allouche–Shallit polynomial growth bound for complex-valued `k`-regular sequences (`k ≥ 2`):
every `k`-regular sequence `a : ℕ → ℂ` satisfies `a_n = O(n^C)` as `n → ∞` for some `C : ℕ`. -/
theorem isKRegular_complex_exists_isBigO_pow {k : ℕ} (hk : 2 ≤ k) {a : ℕ → ℂ}
    (ha : TauCeti.IsKRegular ℤ k a) :
    ∃ C : ℕ, a =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ C :=
  Computability.isKRegular_exists_isBigO_pow hk ha

end Section2Recalls

/-! ### Section 3, Theorem 3.8: `2`-automaticity of `r(n)` via Christol's theorem -/

section Theorem38

private lemma h11Series_zmod2_quad_eq :
    (1 - PowerSeries.X ^ 2 : (ZMod 2)⟦X⟧) * h11Series (ZMod 2) ^ 2 +
        (1 - PowerSeries.X ^ 2 : (ZMod 2)⟦X⟧) ^ 2 * h11Series (ZMod 2) +
      PowerSeries.X = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcl := h11Series_functional_eq_cleared (ZMod 2)
  have hexp : PowerSeries.expand 2 (by decide) (h11Series (ZMod 2)) = h11Series (ZMod 2) ^ 2 := by
    simpa [ZMod.card 2] using FiniteField.PowerSeries.expand_card (h11Series (ZMod 2))
  have hneg : ∀ f : (ZMod 2)⟦X⟧, -f = f := fun f ↦ by
    ext n; rw [map_neg]; generalize PowerSeries.coeff n f = c; fin_cases c <;> rfl
  rwa [hexp, sub_eq_add_neg, hneg] at hcl

private lemma isAlgebraic_h11Series_zmod2 : IsAlgebraic (ZMod 2)[X] (h11Series (ZMod 2)) := by
  let P : Polynomial (ZMod 2)[X] :=
    Polynomial.C (1 - Polynomial.X ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C ((1 - Polynomial.X ^ 2) ^ 2) * Polynomial.X + Polynomial.C Polynomial.X
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hc := congr_arg (fun q : Polynomial (ZMod 2)[X] ↦ (q.coeff 0).coeff 1) h0; simp [P] at hc
  refine ⟨P, hP_ne, ?_⟩
  have haX : algebraMap (ZMod 2)[X] (ZMod 2)⟦X⟧ Polynomial.X = PowerSeries.X := by
    rw [PowerSeries.algebraMap_apply', Polynomial.coe_X, PowerSeries.map_X]
  simp only [P, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_sub,
    map_one, haX]
  exact h11Series_zmod2_quad_eq

/-- The `ZMod 2`-valued parity sequence `rMod2` (`n ↦ h_{1,1}(n) mod 2`) is `2`-automatic. -/
theorem isAutomatic_rMod2 : TauCeti.IsAutomatic 2 rMod2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha := (PowerSeries.isAlgebraic_iff_isAutomatic_char_coeff (K := ZMod 2) 2
    (f := h11Series (ZMod 2))).mp isAlgebraic_h11Series_zmod2
  rwa [show (fun n ↦ PowerSeries.coeff n (h11Series (ZMod 2))) = rMod2 from
    funext fun n ↦ by rw [coeff_h11Series, rMod2_def]] at ha

/-- The `{0, 1}`-valued parity sequence `rSeq` (`r(n) = h_{1,1}(n) mod 2`) is `2`-automatic. -/
theorem isAutomatic_rSeq : TauCeti.IsAutomatic 2 rSeq := by
  rw [show rSeq = fun n ↦ (rMod2 n).val from funext fun n ↦ (val_rMod2 n).symm]
  exact isAutomatic_rMod2.map ZMod.val

/-- Affirmative resolution of `H11ModAutomaticQuestionProp` at modulus `m = 2`. -/
theorem h11ModAutomaticQuestionProp_two : H11ModAutomaticQuestionProp 2 := by
  rw [h11ModAutomaticQuestionProp_iff]
  change TauCeti.IsAutomatic 2 fun n : ℕ ↦ metaH 1 1 (n : ℤ) % 2
  rw [← funext rSeq_def]
  exact isAutomatic_rSeq

end Theorem38

/-! ### Section 3, Theorem 3.9: Exact periodicity and `2`-adic relations for `r(n)` -/

section Theorem39

private lemma val_one_sub_zmod2 (x : ZMod 2) : (1 - x).val = 1 - x.val := by fin_cases x <;> rfl
private lemma zmod2_add_one_eq_one_sub (x : ZMod 2) : x + 1 = 1 - x := by fin_cases x <;> rfl
private lemma zmod2_one_add_eq_one_sub (x : ZMod 2) : 1 + x = 1 - x := by fin_cases x <;> rfl

private lemma rSeq_eq_mod_of_rMod2_eq_natCast {a b : ℕ} (h : rMod2 a = (b : ZMod 2)) :
    rSeq a = b % 2 :=
  (val_rMod2 a).symm.trans ((congrArg ZMod.val h).trans (ZMod.val_natCast (n := 2) b))

private lemma rSeq_eq_one_sub_of_rMod2 {a b : ℕ} (h : rMod2 a = 1 - rMod2 b) :
    rSeq a = 1 - rSeq b :=
  (val_rMod2 a).symm.trans ((congrArg ZMod.val h).trans
    ((val_one_sub_zmod2 (rMod2 b)).trans (congrArg (1 - ·) (val_rMod2 b))))

private lemma periodic_four_mod {α : Type*} {f : ℕ → α} (hf : Function.Periodic f 4) (n : ℕ) :
    f n = f (n % 4) := by
  have hmul : ∀ k r : ℕ, f (4 * k + r) = f r := fun k r ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [show 4 * (k + 1) + r = (4 * k + r) + 4 by ring, hf, ih]
  conv_lhs => rw [← Nat.div_add_mod n 4]
  exact hmul (n / 4) (n % 4)

/-- Odd-index mod-`2` formula in `ZMod 2`: `rMod2 (2 * n + 1) = n + 1`. -/
theorem rMod2_two_mul_add_one (n : ℕ) : rMod2 (2 * n + 1) = (n + 1 : ZMod 2) := by
  rw [rMod2_def, show ((2 * n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 by push_cast; ring,
    h11_two_mul_add_one n, Nat.cast_add, Nat.cast_one]

/-- Odd-index mod-`2` formula in `ℕ`: `rSeq (2 * n + 1) = (n + 1) % 2`. -/
theorem rSeq_two_mul_add_one (n : ℕ) : rSeq (2 * n + 1) = (n + 1) % 2 :=
  rSeq_eq_mod_of_rMod2_eq_natCast ((rMod2_two_mul_add_one n).trans (by push_cast; rfl))

/-- Even-index mod-`2` recurrence `rMod2 (2 * n + 2) = rMod2 (2 * n) + rMod2 (n + 1)`. -/
theorem rMod2_two_mul_add_two (n : ℕ) :
    rMod2 (2 * n + 2) = rMod2 (2 * n) + rMod2 (n + 1) := by
  rw [rMod2_def, rMod2_def, rMod2_def,
    show ((2 * n + 2 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by push_cast; ring, h11_two_mul_add_two n,
    Nat.cast_add, show ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; ring,
    show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring]

/-- Even-index mod-`2` recurrence `rSeq (2 * n + 2) = (rSeq (2 * n) + rSeq (n + 1)) % 2`. -/
theorem rSeq_two_mul_add_two_mod (n : ℕ) :
    rSeq (2 * n + 2) = (rSeq (2 * n) + rSeq (n + 1)) % 2 :=
  rSeq_eq_mod_of_rMod2_eq_natCast <| by
    rw [rMod2_two_mul_add_two, Nat.cast_add, natCast_rSeq, natCast_rSeq]

/-- Mod-`2` complementation relation `rMod2 (8 * n + 2) = 1 - rMod2 (8 * n)`. -/
theorem rMod2_eight_mul_add_two (n : ℕ) : rMod2 (8 * n + 2) = 1 - rMod2 (8 * n) := by
  rw [show 8 * n + 2 = 2 * (4 * n) + 2 by ring, rMod2_two_mul_add_two,
    show 2 * (4 * n) = 8 * n by ring, show 4 * n + 1 = 2 * (2 * n) + 1 by ring,
    rMod2_two_mul_add_one]
  push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add, zmod2_add_one_eq_one_sub]

/-- Exact complementation relation `r(8n + 2) = 1 - r(8n)` for all `n : ℕ`. -/
theorem rSeq_eight_mul_add_two (n : ℕ) : rSeq (8 * n + 2) = 1 - rSeq (8 * n) :=
  rSeq_eq_one_sub_of_rMod2 (rMod2_eight_mul_add_two n)

/-- Mod-`2` equality `rMod2 (8 * n + 6) = rMod2 (8 * n + 4)` for all `n : ℕ`. -/
theorem rMod2_eight_mul_add_six (n : ℕ) : rMod2 (8 * n + 6) = rMod2 (8 * n + 4) := by
  rw [show 8 * n + 6 = 2 * (4 * n + 2) + 2 by ring, rMod2_two_mul_add_two,
    show 2 * (4 * n + 2) = 8 * n + 4 by ring, show 4 * n + 2 + 1 = 2 * (2 * n + 1) + 1 by ring,
    rMod2_two_mul_add_one]
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add, show (1 : ZMod 2) + 1 = 0 by decide,
    add_zero]

/-- Exact equality `r(8n + 6) = r(8n + 4)` for all `n : ℕ`. -/
theorem rSeq_eight_mul_add_six (n : ℕ) : rSeq (8 * n + 6) = rSeq (8 * n + 4) := by
  rw [← val_rMod2 (8 * n + 6), ← val_rMod2 (8 * n + 4), rMod2_eight_mul_add_six]

private lemma rMod2_two_mul_add_iter (m₀ k : ℕ) :
    rMod2 (2 * (m₀ + k)) = rMod2 (2 * m₀) + ∑ j ∈ Finset.range k, rMod2 (m₀ + 1 + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (m₀ + (k + 1)) = 2 * (m₀ + k) + 2 by ring, rMod2_two_mul_add_two, ih,
      Finset.sum_range_succ, add_assoc, show m₀ + 1 + k = m₀ + k + 1 by ring]

private lemma rMod2_eight_add_four_step_sum (m : ℕ) :
    rMod2 (8 * (m + 4) + 4) =
      rMod2 (8 * m + 4) + ∑ i ∈ Finset.range 16, rMod2 (4 * m + 18 - i) := by
  have h := rMod2_two_mul_add_iter (4 * m + 2) 16
  rw [show 2 * (4 * m + 2 + 16) = 8 * (m + 4) + 4 by ring,
    show 2 * (4 * m + 2) = 8 * m + 4 by ring] at h
  rw [h, ← Finset.sum_range_reflect]
  refine congrArg (rMod2 (8 * m + 4) + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  have : i < 16 := Finset.mem_range.mp hi
  exact congrArg rMod2 (by omega)

/-- Sixteen-step mod-`2` recurrence increment for `rMod2 (32 * (n + 1) + 8 * j + 4)`. -/
theorem rMod2_thirtyTwo_succ_add_eight_mul_add_four (n j : ℕ) :
    rMod2 (32 * (n + 1) + 8 * j + 4) =
      rMod2 (32 * n + 8 * j + 4) +
        ∑ i ∈ Finset.range 16, rMod2 (16 * (n + 1) + 4 * j + 2 - i) := by
  have h := rMod2_eight_add_four_step_sum (4 * n + j)
  rwa [show 8 * (4 * n + j + 4) + 4 = 32 * (n + 1) + 8 * j + 4 by ring,
    show 8 * (4 * n + j) + 4 = 32 * n + 8 * j + 4 by ring,
    show 4 * (4 * n + j) + 18 = 16 * (n + 1) + 4 * j + 2 by ring] at h

private lemma thueMorseSign_cast_zmod2 (i : ℕ) : (TauCeti.thueMorseSign i : ZMod 2) = 1 := by
  rw [TauCeti.thueMorseSign_def]; cases TauCeti.thueMorse i <;> decide

private lemma ptmF_three_cast_zmod2 {N : ℕ} (hN : 14 ≤ N) :
    (ptmF 3 (N : ℤ) : ZMod 2) = ∑ i ∈ Finset.range 8, rMod2 (N - 2 * i) := by
  rw [ptmF_def, show (2 : ℕ) ^ 3 = 8 by norm_num, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have : i < 8 := Finset.mem_range.mp hi
  rw [Int.cast_mul, thueMorseSign_cast_zmod2, one_mul,
    show (N : ℤ) - 2 * (i : ℤ) = ((N - 2 * i : ℕ) : ℤ) by omega, Int.cast_natCast, rMod2_def]

private lemma sum_range_sixteen_rMod2_eq_ptmF (M : ℕ) (hM : 15 ≤ M) :
    ∑ i ∈ Finset.range 16, rMod2 (M - i) =
      (ptmF 3 (M : ℤ) : ZMod 2) + (ptmF 3 ((M - 1 : ℕ) : ℤ) : ZMod 2) := by
  rw [ptmF_three_cast_zmod2 (by omega), ptmF_three_cast_zmod2 (by omega)]
  have h1 : ∀ i < 8, M - 1 - 2 * i = M - (2 * i + 1) := fun i _ ↦ by omega
  rw [Finset.sum_congr rfl fun i hi ↦ congrArg rMod2 (h1 i (Finset.mem_range.mp hi))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring

/-- The sequence `n ↦ rMod2 (8 * n + 4)` is periodic with period `4`. -/
theorem rMod2_eight_mul_add_four_periodic :
    Function.Periodic (fun n ↦ rMod2 (8 * n + 4)) 4 := by
  intro m; dsimp only
  rw [rMod2_eight_add_four_step_sum m, sum_range_sixteen_rMod2_eq_ptmF (4 * m + 18) (by omega)]
  have heven : ptmF 3 ((4 * m + 18 : ℕ) : ℤ) = 0 := by
    rw [show ((4 * m + 18 : ℕ) : ℤ) = 2 * ((2 * m + 9 : ℕ) : ℤ) by push_cast; ring,
      ptmF_two_mul_of_two_pow_sub_one_le (k := 3) (n := 2 * m + 9) (by omega),
      ite_eq_right (by decide : (3 : ℕ) ≠ 0), show (3 : ℕ) - 1 = 2 from rfl,
      show ((2 * m + 9 : ℕ) : ℤ) = 2 * ((m + 4 : ℕ) : ℤ) + 1 by push_cast; ring,
      ptmF_two_mul_add_one_of_two_pow_sub_one_le (k := 2) (n := m + 4) (by omega)]
    norm_num
  have hodd : ptmF 3 ((4 * m + 18 - 1 : ℕ) : ℤ) = 0 := by
    rw [show 4 * m + 18 - 1 = 4 * m + 17 by omega,
      show ((4 * m + 17 : ℕ) : ℤ) = 2 * ((2 * m + 8 : ℕ) : ℤ) + 1 by push_cast; ring,
      ptmF_two_mul_add_one_of_two_pow_sub_one_le (k := 3) (n := 2 * m + 8) (by omega)]
    norm_num
  rw [heven, hodd]; simp

/-- The sequence `n ↦ rSeq (8 * n + 4)` is periodic with period `4`. -/
theorem rSeq_eight_mul_add_four_periodic :
    Function.Periodic (fun n ↦ rSeq (8 * n + 4)) 4 := fun m ↦ by
  dsimp only; rw [← val_rMod2 (8 * (m + 4) + 4), ← val_rMod2 (8 * m + 4)]
  exact congrArg ZMod.val (rMod2_eight_mul_add_four_periodic m)

private lemma rMod2_base_eight_mul_add_four :
    rMod2 4 = 0 ∧ rMod2 12 = 1 ∧ rMod2 20 = 1 ∧ rMod2 28 = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h2 : rMod2 2 = 0 := by simpa using rMod2_eight_mul_add_two 0
  have h4 : rMod2 4 = 0 := by simpa [h2] using rMod2_two_mul_add_two 1
  have h6 : rMod2 6 = 0 := by simpa [h4] using rMod2_eight_mul_add_six 0
  have h8 : rMod2 8 = 0 := by simpa [h6, h4] using rMod2_two_mul_add_two 3
  have h10 : rMod2 10 = 1 := by simpa [h8] using rMod2_eight_mul_add_two 1
  have h12 : rMod2 12 = 1 := by simpa [h10, h6] using rMod2_two_mul_add_two 5
  have h14 : rMod2 14 = 1 := by simpa [h12] using rMod2_eight_mul_add_six 1
  have h16 : rMod2 16 = 1 := by simpa [h14, h8] using rMod2_two_mul_add_two 7
  have h18 : rMod2 18 = 0 := by simpa [h16] using rMod2_eight_mul_add_two 2
  have h20 : rMod2 20 = 1 := by simpa [h18, h10] using rMod2_two_mul_add_two 9
  have h22 : rMod2 22 = 1 := by simpa [h20] using rMod2_eight_mul_add_six 2
  have h24 : rMod2 24 = 0 := by simpa [h22, h12, h11] using rMod2_two_mul_add_two 11
  have h26 : rMod2 26 = 1 := by simpa [h24] using rMod2_eight_mul_add_two 3
  have h28 : rMod2 28 = 0 := by simpa [h26, h14, h11] using rMod2_two_mul_add_two 13
  exact ⟨h4, h12, h20, h28⟩

/-- Explicit period-`4` evaluation `(rMod2 (8 * n + 4))_{n ∈ ℕ} = \overline{0, 1, 1, 0}`. -/
theorem rMod2_eight_mul_add_four (n : ℕ) :
    rMod2 (8 * n + 4) = ![0, 1, 1, 0] (Fin.ofNat 4 n) := by
  obtain ⟨h4, h12, h20, h28⟩ := rMod2_base_eight_mul_add_four
  rw [periodic_four_mod rMod2_eight_mul_add_four_periodic n]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by omega)
  change rMod2 (8 * (n % 4) + 4) = (![0, 1, 1, 0] : Fin 4 → ZMod 2) ⟨n % 4, hlt⟩
  interval_cases n % 4 <;> simp [h4, h12, h20, h28]

/-- Explicit period-`4` evaluation `(r(8n + 4))_{n ∈ ℕ} = \overline{0, 1, 1, 0}` in tuple form. -/
theorem rSeq_eight_mul_add_four (n : ℕ) :
    rSeq (8 * n + 4) = ![0, 1, 1, 0] (Fin.ofNat 4 n) := by
  rw [← val_rMod2, rMod2_eight_mul_add_four]; generalize Fin.ofNat 4 n = j; fin_cases j <;> rfl

/-- Explicit residue-class formula for `r(8n + 4)`: `1` when `n % 4 ∈ {1, 2}` and `0` otherwise. -/
theorem rSeq_eight_mul_add_four_ite (n : ℕ) :
    rSeq (8 * n + 4) = if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0 := by
  rw [rSeq_eight_mul_add_four]; have hlt : n % 4 < 4 := Nat.mod_lt n (by omega)
  change (![0, 1, 1, 0] : Fin 4 → ℕ) ⟨n % 4, hlt⟩ = _; interval_cases n % 4 <;> simp

/-- Explicit period-`4` evaluation `(rMod2 (16 * n + 8))_{n ∈ ℕ} = \overline{0, 0, 1, 1}`. -/
theorem rMod2_sixteen_mul_add_eight (n : ℕ) :
    rMod2 (16 * n + 8) = ![0, 0, 1, 1] (Fin.ofNat 4 n) := by
  rw [show 16 * n + 8 = 2 * (8 * n + 3) + 2 by ring, rMod2_two_mul_add_two,
    show 2 * (8 * n + 3) = 8 * (2 * n) + 6 by ring, show 8 * n + 3 + 1 = 8 * n + 4 by ring,
    rMod2_eight_mul_add_six, rMod2_eight_mul_add_four, rMod2_eight_mul_add_four]
  have h2 : Fin.ofNat 4 (2 * n) = 2 * Fin.ofNat 4 n := by
    ext; simp only [Fin.ofNat, Fin.val_mul]; omega
  rw [h2]; generalize Fin.ofNat 4 n = j; fin_cases j <;> decide

/-- Explicit period-`4` evaluation `(r(16n + 8))_{n ∈ ℕ} = \overline{0, 0, 1, 1}` in tuple form. -/
theorem rSeq_sixteen_mul_add_eight (n : ℕ) :
    rSeq (16 * n + 8) = ![0, 0, 1, 1] (Fin.ofNat 4 n) := by
  rw [← val_rMod2, rMod2_sixteen_mul_add_eight]; generalize Fin.ofNat 4 n = j; fin_cases j <;> rfl

/-- Explicit residue-class formula for `r(16n + 8)`: `1` when `n % 4 ∈ {2, 3}` and `0` otherwise. -/
theorem rSeq_sixteen_mul_add_eight_ite (n : ℕ) :
    rSeq (16 * n + 8) = if n % 4 = 2 ∨ n % 4 = 3 then 1 else 0 := by
  rw [rSeq_sixteen_mul_add_eight]; have hlt : n % 4 < 4 := Nat.mod_lt n (by omega)
  change (![0, 0, 1, 1] : Fin 4 → ℕ) ⟨n % 4, hlt⟩ = _; interval_cases n % 4 <;> simp

/-- The sequence `n ↦ rMod2 (16 * n + 8)` is periodic with period `4`. -/
theorem rMod2_sixteen_mul_add_eight_periodic :
    Function.Periodic (fun n ↦ rMod2 (16 * n + 8)) 4 := fun n ↦ by
  dsimp only; rw [rMod2_sixteen_mul_add_eight, rMod2_sixteen_mul_add_eight]
  congr 1; ext; simp [Fin.ofNat]

/-- The sequence `n ↦ rSeq (16 * n + 8)` is periodic with period `4`. -/
theorem rSeq_sixteen_mul_add_eight_periodic :
    Function.Periodic (fun n ↦ rSeq (16 * n + 8)) 4 := fun n ↦ by
  dsimp only; rw [← val_rMod2 (16 * (n + 4) + 8), ← val_rMod2 (16 * n + 8)]
  exact congrArg ZMod.val (rMod2_sixteen_mul_add_eight_periodic n)

/-- Mod-`2` dyadic compression identity `rMod2 (32 * n) = rMod2 (16 * n)` for all `n : ℕ`. -/
theorem rMod2_thirtyTwo_mul (n : ℕ) : rMod2 (32 * n) = rMod2 (16 * n) := by
  rcases n with _ | m
  · rfl
  · rw [show 32 * (m + 1) = 2 * (16 * m + 15) + 2 by ring, rMod2_two_mul_add_two,
      show 2 * (16 * m + 15) = 8 * (4 * m + 3) + 6 by ring,
      show 16 * m + 15 + 1 = 16 * (m + 1) by ring, rMod2_eight_mul_add_six,
      rMod2_eight_mul_add_four]
    have hfin : Fin.ofNat 4 (4 * m + 3) = 3 := by ext; simp [Fin.ofNat]
    rw [hfin]; simp

/-- Exact dyadic compression identity `r(32n) = r(16n)` for all `n : ℕ`. -/
theorem rSeq_thirtyTwo_mul (n : ℕ) : rSeq (32 * n) = rSeq (16 * n) := by
  rw [← val_rMod2 (32 * n), ← val_rMod2 (16 * n), rMod2_thirtyTwo_mul]

/-- Mod-`2` dyadic complementation `rMod2 (32 * n + 16) = 1 - rMod2 (16 * n + 8)`. -/
theorem rMod2_thirtyTwo_mul_add_sixteen (n : ℕ) :
    rMod2 (32 * n + 16) = 1 - rMod2 (16 * n + 8) := by
  rw [show 32 * n + 16 = 2 * (16 * n + 7) + 2 by ring, rMod2_two_mul_add_two,
    show 2 * (16 * n + 7) = 8 * (4 * n + 1) + 6 by ring, show 16 * n + 7 + 1 = 16 * n + 8 by ring,
    rMod2_eight_mul_add_six, rMod2_eight_mul_add_four]
  have hfin : Fin.ofNat 4 (4 * n + 1) = 1 := by ext; simp [Fin.ofNat]
  rw [hfin]; simpa using zmod2_one_add_eq_one_sub (rMod2 (16 * n + 8))

/-- Exact dyadic complementation identity `r(32n + 16) = 1 - r(16n + 8)` for all `n : ℕ`. -/
theorem rSeq_thirtyTwo_mul_add_sixteen (n : ℕ) :
    rSeq (32 * n + 16) = 1 - rSeq (16 * n + 8) :=
  rSeq_eq_one_sub_of_rMod2 (rMod2_thirtyTwo_mul_add_sixteen n)

end Theorem39

/-! ### Section 3, Figure 2: Raw counterexample, repaired `r(2n)` DFAO, and
full `r(n)` DFAO -/

section Figure2DFAO

/-- The `14` states of the DFAO diagram for `n ↦ r(2n)`, named after the progressions
`m ↦ r(A * m + b)` represented by each node. -/
inductive Fig2State : Type
  | s2n | s4n | s4n2 | s8n | s8n2 | s8n4
  | s16n | s16n2 | s16n4 | s16n8 | s16n10 | s16n12 | s32n4 | s32n12
  deriving DecidableEq, Repr

/-- Finite-type instance on the `14`-element state space `Fig2State`. -/
scoped instance instFintypeFig2State : Fintype Fig2State :=
  Fintype.ofEquiv (Fin 14)
    { toFun := fun
        | ⟨0, _⟩ => .s2n | ⟨1, _⟩ => .s4n | ⟨2, _⟩ => .s4n2 | ⟨3, _⟩ => .s8n | ⟨4, _⟩ => .s8n2
        | ⟨5, _⟩ => .s8n4 | ⟨6, _⟩ => .s16n | ⟨7, _⟩ => .s16n2 | ⟨8, _⟩ => .s16n4
        | ⟨9, _⟩ => .s16n8 | ⟨10, _⟩ => .s16n10 | ⟨11, _⟩ => .s16n12 | ⟨12, _⟩ => .s32n4
        | ⟨13, _⟩ => .s32n12
      invFun := fun
        | .s2n => 0 | .s4n => 1 | .s4n2 => 2 | .s8n => 3 | .s8n2 => 4 | .s8n4 => 5 | .s16n => 6
        | .s16n2 => 7 | .s16n4 => 8 | .s16n8 => 9 | .s16n10 => 10 | .s16n12 => 11 | .s32n4 => 12
        | .s32n12 => 13
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun q ↦ by cases q <;> rfl }

/-- Repaired `14`-state DFAO on `Fig2State` generating `n ↦ rSeq (2 * n)` (LSD-first). -/
def rEvenDFAO : TauCeti.DFAO (Fin 2) Fig2State ℕ where
  step q d :=
    match q, d with
    | .s2n, 0 => .s4n | .s2n, _ => .s4n2 | .s4n, 0 => .s8n | .s4n, _ => .s8n4
    | .s4n2, 0 => .s8n2 | .s4n2, _ => .s8n4 | .s8n, 0 => .s16n | .s8n, _ => .s16n8
    | .s8n2, 0 => .s16n2 | .s8n2, _ => .s16n10 | .s8n4, 0 => .s16n4 | .s8n4, _ => .s16n12
    | .s16n, 0 => .s16n | .s16n, _ => .s16n10 | .s16n2, 0 => .s16n2 | .s16n2, _ => .s16n8
    | .s16n4, 0 => .s32n4 | .s16n4, _ => .s32n12 | .s16n8, _ => .s16n4 | .s16n10, _ => .s16n12
    | .s16n12, 0 => .s32n12 | .s16n12, _ => .s32n4 | .s32n4, _ => .s32n4 | .s32n12, _ => .s32n12
  start := .s2n
  output
    | .s2n | .s4n | .s8n | .s16n | .s16n10 | .s16n12 | .s32n12 => 1
    | .s4n2 | .s8n2 | .s8n4 | .s16n2 | .s16n4 | .s16n8 | .s32n4 => 0

/-- Initial state of `rEvenDFAO`. -/
@[simp] theorem rEvenDFAO_start : rEvenDFAO.start = .s2n := by unfold rEvenDFAO; rfl

/-- Output function of `rEvenDFAO`. -/
@[simp] theorem rEvenDFAO_output (q : Fig2State) :
    rEvenDFAO.output q =
      match q with
      | .s2n | .s4n | .s8n | .s16n | .s16n10 | .s16n12 | .s32n12 => 1
      | .s4n2 | .s8n2 | .s8n4 | .s16n2 | .s16n4 | .s16n8 | .s32n4 => 0 := by
  unfold rEvenDFAO; rfl

/-- Transition function of `rEvenDFAO`. -/
@[simp] theorem rEvenDFAO_step (q : Fig2State) (d : Fin 2) :
    rEvenDFAO.step q d =
      match q, d with
      | .s2n, 0 => .s4n | .s2n, _ => .s4n2 | .s4n, 0 => .s8n | .s4n, _ => .s8n4
      | .s4n2, 0 => .s8n2 | .s4n2, _ => .s8n4 | .s8n, 0 => .s16n | .s8n, _ => .s16n8
      | .s8n2, 0 => .s16n2 | .s8n2, _ => .s16n10 | .s8n4, 0 => .s16n4 | .s8n4, _ => .s16n12
      | .s16n, 0 => .s16n | .s16n, _ => .s16n10 | .s16n2, 0 => .s16n2 | .s16n2, _ => .s16n8
      | .s16n4, 0 => .s32n4 | .s16n4, _ => .s32n12 | .s16n8, _ => .s16n4 | .s16n10, _ => .s16n12
      | .s16n12, 0 => .s32n12 | .s16n12, _ => .s32n4 | .s32n4, _ => .s32n4
      | .s32n12, _ => .s32n12 := by
  unfold rEvenDFAO; rfl

/-- Unfolding identity for `rEvenDFAO`. -/
theorem rEvenDFAO_def :
    rEvenDFAO =
      { step := fun q d ↦
          match q, d with
          | .s2n, 0 => .s4n | .s2n, _ => .s4n2 | .s4n, 0 => .s8n | .s4n, _ => .s8n4
          | .s4n2, 0 => .s8n2 | .s4n2, _ => .s8n4 | .s8n, 0 => .s16n | .s8n, _ => .s16n8
          | .s8n2, 0 => .s16n2 | .s8n2, _ => .s16n10 | .s8n4, 0 => .s16n4 | .s8n4, _ => .s16n12
          | .s16n, 0 => .s16n | .s16n, _ => .s16n10 | .s16n2, 0 => .s16n2 | .s16n2, _ => .s16n8
          | .s16n4, 0 => .s32n4 | .s16n4, _ => .s32n12 | .s16n8, _ => .s16n4
          | .s16n10, _ => .s16n12 | .s16n12, 0 => .s32n12 | .s16n12, _ => .s32n4
          | .s32n4, _ => .s32n4 | .s32n12, _ => .s32n12
        start := .s2n
        output := fun
          | .s2n | .s4n | .s8n | .s16n | .s16n10 | .s16n12 | .s32n12 => 1
          | .s4n2 | .s8n2 | .s8n4 | .s16n2 | .s16n4 | .s16n8 | .s32n4 => 0 } := by
  unfold rEvenDFAO; rfl

/-- Verbatim transcription of the `14`-state TikZ DFAO printed in the source diagram for
`n ↦ r(2n)`, preserving the printed outputs at `s16n4, s16n12, s32n4, s32n12` (`1, 0, 1, 0`) and
printed transitions from `s16n8` (`→ s16n12`) and `s16n10` (`→ s16n4`). -/
def fig2RawDFAO : TauCeti.DFAO (Fin 2) Fig2State ℕ where
  step q d := match q with | .s16n8 => .s16n12 | .s16n10 => .s16n4 | _ => rEvenDFAO.step q d
  start := .s2n
  output
    | .s2n | .s4n | .s8n | .s16n | .s16n4 | .s16n10 | .s32n4 => 1
    | .s4n2 | .s8n2 | .s8n4 | .s16n2 | .s16n8 | .s16n12 | .s32n12 => 0

/-- Initial state of `fig2RawDFAO`. -/
@[simp] theorem fig2RawDFAO_start : fig2RawDFAO.start = .s2n := by unfold fig2RawDFAO; rfl

/-- Output function of `fig2RawDFAO`. -/
@[simp] theorem fig2RawDFAO_output (q : Fig2State) :
    fig2RawDFAO.output q =
      match q with
      | .s2n | .s4n | .s8n | .s16n | .s16n4 | .s16n10 | .s32n4 => 1
      | .s4n2 | .s8n2 | .s8n4 | .s16n2 | .s16n8 | .s16n12 | .s32n12 => 0 := by
  unfold fig2RawDFAO; rfl

/-- Transition function of `fig2RawDFAO`. -/
@[simp] theorem fig2RawDFAO_step (q : Fig2State) (d : Fin 2) :
    fig2RawDFAO.step q d =
      match q with | .s16n8 => .s16n12 | .s16n10 => .s16n4 | _ => rEvenDFAO.step q d := by
  unfold fig2RawDFAO; rfl

/-- Unfolding identity for `fig2RawDFAO`. -/
theorem fig2RawDFAO_def :
    fig2RawDFAO =
      { step := fun q d ↦
          match q with | .s16n8 => .s16n12 | .s16n10 => .s16n4 | _ => rEvenDFAO.step q d
        start := .s2n
        output := fun
          | .s2n | .s4n | .s8n | .s16n | .s16n4 | .s16n10 | .s32n4 => 1
          | .s4n2 | .s8n2 | .s8n4 | .s16n2 | .s16n8 | .s16n12 | .s32n12 => 0 } := by
  unfold fig2RawDFAO; rfl

/-- Discrepancy witness at `n = 7` (`Nat.digits 2 7 = [1, 1, 1]`, a palindrome): `fig2RawDFAO`
outputs `0` under both LSD-first and MSB-first readings, whereas `h_{1,1}(14) = 23` and
`rSeq (2 * 7) = 1`. -/
theorem fig2RawDFAO_counterexample_seven :
    fig2RawDFAO.output (fig2RawDFAO.eval ((Nat.digits 2 7).map (Fin.ofNat 2))) = 0 ∧
      fig2RawDFAO.output (fig2RawDFAO.eval (((Nat.digits 2 7).map (Fin.ofNat 2)).reverse)) = 0 ∧
      metaH 1 1 14 = 23 ∧
      rSeq (2 * 7) = 1 := by
  have hdig : (Nat.digits 2 7).map (Fin.ofNat 2) = [1, 1, 1] := by decide
  have h2 : metaH 1 1 2 = 2 := by simpa [Finset.sum_range_succ] using h11_two_mul_eq_sum 1
  have h3 : metaH 1 1 3 = 2 := by simpa using h11_two_mul_add_one 1
  have h4 : metaH 1 1 4 = 4 := by simpa [Finset.sum_range_succ, h2] using h11_two_mul_eq_sum 2
  have h5 : metaH 1 1 5 = 3 := by simpa using h11_two_mul_add_one 2
  have h6 : metaH 1 1 6 = 6 := by simpa [Finset.sum_range_succ, h2, h3] using h11_two_mul_eq_sum 3
  have h7 : metaH 1 1 7 = 4 := by simpa using h11_two_mul_add_one 3
  have h14 : metaH 1 1 14 = 23 := by
    simpa [Finset.sum_range_succ, h2, h3, h4, h5, h6, h7] using h11_two_mul_eq_sum 7
  refine ⟨by rw [hdig]; simp, by rw [hdig]; simp, h14, ?_⟩
  rw [rSeq_def, show ((2 * 7 : ℕ) : ℤ) = 14 by norm_num, h14]

/-- Discrepancy witness at `n = 6` (`Nat.digits 2 6 = [0, 1, 1]`): under LSD-first reading,
`fig2RawDFAO` outputs `0` whereas `rSeq (2 * 6) = 1`. -/
theorem fig2RawDFAO_counterexample_six :
    fig2RawDFAO.output (fig2RawDFAO.eval ((Nat.digits 2 6).map (Fin.ofNat 2))) = 0 ∧
      rSeq (2 * 6) = 1 := by
  have hdig : (Nat.digits 2 6).map (Fin.ofNat 2) = [0, 1, 1] := by decide
  refine ⟨by rw [hdig]; simp, ?_⟩
  have h := rSeq_eight_mul_add_four_ite 1; norm_num at h; exact h

private def stateSeq : Fig2State → ℕ → ℕ
  | .s2n, m => rSeq (2 * m) | .s4n, m => rSeq (4 * m) | .s4n2, m => rSeq (4 * m + 2)
  | .s8n, m => rSeq (8 * m) | .s8n2, m => rSeq (8 * m + 2) | .s8n4, m => rSeq (8 * m + 4)
  | .s16n, m => rSeq (16 * m) | .s16n2, m => rSeq (16 * m + 2) | .s16n4, m => rSeq (16 * m + 4)
  | .s16n8, m => rSeq (16 * m + 8) | .s16n10, m => rSeq (16 * m + 10)
  | .s16n12, m => rSeq (16 * m + 12) | .s32n4, m => rSeq (32 * m + 4)
  | .s32n12, m => rSeq (32 * m + 12)

private lemma rSeq_sixteen_mul_add_two (m : ℕ) : rSeq (16 * m + 2) = 1 - rSeq (16 * m) := by
  simpa [show 8 * (2 * m) + 2 = 16 * m + 2 by ring, show 8 * (2 * m) = 16 * m by ring] using
    rSeq_eight_mul_add_two (2 * m)
private lemma rSeq_sixteen_mul_add_ten (m : ℕ) : rSeq (16 * m + 10) = 1 - rSeq (16 * m + 8) := by
  simpa [show 8 * (2 * m + 1) + 2 = 16 * m + 10 by ring,
    show 8 * (2 * m + 1) = 16 * m + 8 by ring] using rSeq_eight_mul_add_two (2 * m + 1)
private lemma rSeq_sixteen_mul_add_four_eq_mod_two (m : ℕ) : rSeq (16 * m + 4) = m % 2 := by
  have h := rSeq_eight_mul_add_four_ite (2 * m)
  rw [show 8 * (2 * m) + 4 = 16 * m + 4 by ring] at h; rw [h]; split_ifs <;> omega
private lemma rSeq_sixteen_mul_add_twelve_eq (m : ℕ) : rSeq (16 * m + 12) = 1 - m % 2 := by
  have h := rSeq_eight_mul_add_four_ite (2 * m + 1)
  rw [show 8 * (2 * m + 1) + 4 = 16 * m + 12 by ring] at h; rw [h]; split_ifs <;> omega
private lemma rSeq_thirtyTwo_mul_add_four (m : ℕ) : rSeq (32 * m + 4) = 0 := by
  simpa [show 16 * (2 * m) + 4 = 32 * m + 4 by ring] using
    rSeq_sixteen_mul_add_four_eq_mod_two (2 * m)
private lemma rSeq_thirtyTwo_mul_add_twelve (m : ℕ) : rSeq (32 * m + 12) = 1 := by
  simpa [show 16 * (2 * m) + 12 = 32 * m + 12 by ring] using rSeq_sixteen_mul_add_twelve_eq (2 * m)

private lemma stateSeq_zero (q : Fig2State) : stateSeq q 0 = rEvenDFAO.output q := by
  have h2 : rSeq 2 = 0 := by simpa using rSeq_eight_mul_add_two 0
  have h4 : rSeq 4 = 0 := by simpa using rSeq_eight_mul_add_four_ite 0
  have h8 : rSeq 8 = 0 := by simpa using rSeq_sixteen_mul_add_eight_ite 0
  have h10 : rSeq 10 = 1 := by simpa [h8] using rSeq_sixteen_mul_add_ten 0
  have h12 : rSeq 12 = 1 := by simpa using rSeq_sixteen_mul_add_twelve_eq 0
  cases q <;> simp only [stateSeq, rEvenDFAO_output, mul_zero, zero_add] <;>
    first | exact rSeq_zero | exact h2 | exact h4 | exact h8 | exact h10 | exact h12

private lemma stateSeq_step (q : Fig2State) (d : Fin 2) (m : ℕ) :
    stateSeq (rEvenDFAO.step q d) m = stateSeq q (2 * m + d.val) := by
  fin_cases d <;> cases q <;>
    (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one];
      simp only [rEvenDFAO_step, stateSeq, add_zero])
  all_goals try (congr 1; omega)
  all_goals try (rw [rSeq_thirtyTwo_mul_add_four, rSeq_thirtyTwo_mul_add_four])
  all_goals try (rw [rSeq_thirtyTwo_mul_add_twelve, rSeq_thirtyTwo_mul_add_twelve])
  all_goals try
    (rw [rSeq_sixteen_mul_add_four_eq_mod_two, rSeq_sixteen_mul_add_eight_ite]; split_ifs <;> omega)
  all_goals try
    (rw [rSeq_sixteen_mul_add_twelve_eq, rSeq_sixteen_mul_add_ten, rSeq_sixteen_mul_add_eight_ite];
      split_ifs <;> omega)
  · rw [show 16 * (2 * m) = 32 * m by ring, rSeq_thirtyTwo_mul]
  · rw [rSeq_sixteen_mul_add_two m, rSeq_sixteen_mul_add_two (2 * m),
      show 16 * (2 * m) = 32 * m by ring, rSeq_thirtyTwo_mul]
  · rw [show 4 * (2 * m + 1) + 2 = 8 * m + 6 by ring, rSeq_eight_mul_add_six]
  · rw [rSeq_sixteen_mul_add_ten, show 16 * (2 * m + 1) = 32 * m + 16 by ring,
      rSeq_thirtyTwo_mul_add_sixteen]
  · rw [rSeq_sixteen_mul_add_two (2 * m + 1), show 16 * (2 * m + 1) = 32 * m + 16 by ring,
      rSeq_thirtyTwo_mul_add_sixteen]
    have := rSeq_lt_two (16 * m + 8); omega
  · rw [rSeq_thirtyTwo_mul_add_twelve, rSeq_sixteen_mul_add_four_eq_mod_two]; omega
  · rw [rSeq_thirtyTwo_mul_add_four, rSeq_sixteen_mul_add_twelve_eq]; omega

private lemma dfao_output_evalFrom_of_invariant {σ : Type*} (M : TauCeti.DFAO (Fin 2) σ ℕ)
    (seq : σ → ℕ → ℕ) (h0 : ∀ q, seq q 0 = M.output q)
    (hstep : ∀ q d m, seq (M.step q d) m = seq q (2 * m + d.val)) (q : σ) (w : List (Fin 2)) :
    M.output (M.evalFrom q w) = seq q (Nat.ofDigits 2 (w.map Fin.val)) := by
  induction w generalizing q with
  | nil => simp [h0]
  | cons d ws ih =>
    rw [TauCeti.DFAO.evalFrom_cons, ih, hstep, List.map_cons, Nat.ofDigits_cons, add_comm]

private lemma map_val_map_fin_ofNat_two_eq :
    ∀ (l : List ℕ), (∀ d ∈ l, d < 2) → (l.map (Fin.ofNat 2)).map Fin.val = l
  | [], _ => rfl
  | d :: ds, h => by
    rw [List.map_cons, List.map_cons, Fin.val_ofNat, Nat.mod_eq_of_lt (h d List.mem_cons_self),
      map_val_map_fin_ofNat_two_eq ds fun x hx ↦ h x (List.mem_cons_of_mem d hx)]

private lemma map_val_map_fin_ofNat_digits_two (n : ℕ) :
    ((Nat.digits 2 n).map (Fin.ofNat 2)).map Fin.val = Nat.digits 2 n :=
  map_val_map_fin_ofNat_two_eq _ fun _ hd ↦ Nat.digits_lt_base (by omega) hd

/-- Evaluating the repaired `14`-state automaton `rEvenDFAO` on the canonical base-`2` digits of
`n` (least significant digit first) produces `rSeq (2 * n)` for every `n : ℕ`. -/
theorem rEvenDFAO_eval_digits (n : ℕ) :
    rEvenDFAO.output (rEvenDFAO.eval ((Nat.digits 2 n).map (Fin.ofNat 2))) = rSeq (2 * n) := by
  rw [TauCeti.DFAO.eval_eq_evalFrom,
    dfao_output_evalFrom_of_invariant rEvenDFAO stateSeq stateSeq_zero stateSeq_step,
    rEvenDFAO_start, map_val_map_fin_ofNat_digits_two, Nat.ofDigits_digits]; rfl

/-- State space for the explicit `18`-state DFAO `rFullDFAO` generating `n ↦ rSeq n`, adjoining
`sStart`, `sOdd`, `sOddEven`, and `sOddOdd` to `Fig2State`. -/
inductive RFullState : Type
  | sStart | sOdd | sOddEven | sOddOdd | even (q : Fig2State)
  deriving DecidableEq, Repr

/-- Finite-type instance on `RFullState`. -/
scoped instance instFintypeRFullState : Fintype RFullState :=
  Fintype.ofEquiv (Fin 4 ⊕ Fig2State)
    { toFun := fun
        | .inl ⟨0, _⟩ => .sStart | .inl ⟨1, _⟩ => .sOdd
        | .inl ⟨2, _⟩ => .sOddEven | .inl ⟨3, _⟩ => .sOddOdd | .inr q => .even q
      invFun := fun
        | .sStart => .inl 0 | .sOdd => .inl 1
        | .sOddEven => .inl 2 | .sOddOdd => .inl 3 | .even q => .inr q
      left_inv := fun | .inl i => by fin_cases i <;> rfl | .inr _ => rfl
      right_inv := fun q ↦ by cases q <;> rfl }

/-- Explicit DFAO on `RFullState` generating the full parity sequence `n ↦ rSeq n` (LSD-first). -/
def rFullDFAO : TauCeti.DFAO (Fin 2) RFullState ℕ where
  step q d := match q, d with
    | .sStart, 0 => .even .s2n | .sStart, _ => .sOdd | .sOdd, 0 => .sOddEven
    | .sOdd, _ => .sOddOdd | .sOddEven, _ => .sOddEven | .sOddOdd, _ => .sOddOdd
    | .even c, d => .even (rEvenDFAO.step c d)
  start := .sStart
  output | .sStart | .sOdd | .sOddEven => 1 | .sOddOdd => 0 | .even c => rEvenDFAO.output c

/-- Initial state of `rFullDFAO`. -/
@[simp] theorem rFullDFAO_start : rFullDFAO.start = .sStart := by unfold rFullDFAO; rfl

/-- Output function of `rFullDFAO`. -/
@[simp] theorem rFullDFAO_output (q : RFullState) :
    rFullDFAO.output q = match q with
      | .sStart | .sOdd | .sOddEven => 1 | .sOddOdd => 0 | .even q₀ => rEvenDFAO.output q₀ := by
  unfold rFullDFAO; rfl

/-- Transition function of `rFullDFAO`. -/
@[simp] theorem rFullDFAO_step (q : RFullState) (d : Fin 2) :
    rFullDFAO.step q d = match q, d with
      | .sStart, 0 => .even .s2n | .sStart, _ => .sOdd | .sOdd, 0 => .sOddEven
      | .sOdd, _ => .sOddOdd | .sOddEven, _ => .sOddEven | .sOddOdd, _ => .sOddOdd
      | .even q₀, d => .even (rEvenDFAO.step q₀ d) := by
  unfold rFullDFAO; rfl

/-- Unfolding identity for `rFullDFAO`. -/
theorem rFullDFAO_def :
    rFullDFAO =
      { step := fun q d ↦ match q, d with
          | .sStart, 0 => .even .s2n | .sStart, _ => .sOdd | .sOdd, 0 => .sOddEven
          | .sOdd, _ => .sOddOdd | .sOddEven, _ => .sOddEven | .sOddOdd, _ => .sOddOdd
          | .even q₀, d => .even (rEvenDFAO.step q₀ d)
        start := .sStart
        output := fun
          | .sStart | .sOdd | .sOddEven => 1 | .sOddOdd => 0 | .even c => rEvenDFAO.output c } := by
  unfold rFullDFAO; rfl

private def fullStateSeq : RFullState → ℕ → ℕ
  | .sStart, m => rSeq m | .sOdd, m => rSeq (2 * m + 1)
  | .sOddEven, _ => 1 | .sOddOdd, _ => 0 | .even q₀, m => stateSeq q₀ m

private lemma fullStateSeq_zero (q : RFullState) : fullStateSeq q 0 = rFullDFAO.output q := by
  cases q with
  | sStart => exact rSeq_zero | sOdd => exact rSeq_one | sOddEven | sOddOdd => rfl
  | even q₀ => exact stateSeq_zero q₀

private lemma fullStateSeq_step (q : RFullState) (d : Fin 2) (m : ℕ) :
    fullStateSeq (rFullDFAO.step q d) m = fullStateSeq q (2 * m + d.val) := by
  cases q with
  | sStart => fin_cases d <;> rfl
  | sOdd =>
    fin_cases d <;>
      (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one];
        simp only [rFullDFAO_step, fullStateSeq, add_zero, rSeq_two_mul_add_one]) <;> omega
  | sOddEven | sOddOdd => rfl
  | even q₀ => exact stateSeq_step q₀ d m

/-- Evaluating `rFullDFAO` on the canonical base-`2` digits of `n` (least significant digit first)
produces `rSeq n` for every `n : ℕ`. -/
theorem rFullDFAO_eval_digits (n : ℕ) :
    rFullDFAO.output (rFullDFAO.eval ((Nat.digits 2 n).map (Fin.ofNat 2))) = rSeq n := by
  rw [TauCeti.DFAO.eval_eq_evalFrom,
    dfao_output_evalFrom_of_invariant rFullDFAO fullStateSeq fullStateSeq_zero fullStateSeq_step,
    rFullDFAO_start, map_val_map_fin_ofNat_digits_two, Nat.ofDigits_digits]; rfl

/-- Direct automaton proof that `rSeq` is `2`-automatic via `rFullDFAO`, complementing the
Christol-theorem proof `isAutomatic_rSeq`. -/
theorem isAutomatic_rSeq_of_dfao : TauCeti.IsAutomatic 2 rSeq := by
  rw [show rSeq = fun n ↦ rFullDFAO.output (rFullDFAO.eval ((Nat.digits 2 n).map (Fin.ofNat 2)))
    from funext fun n ↦ (rFullDFAO_eval_digits n).symm]; exact rFullDFAO.isAutomatic

end Figure2DFAO

end Papers.arxiv_2204_04011
