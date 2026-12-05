module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Lai, Cezar Lupu, Derek Orr, "Elementary
   proofs of Zagier’s formula for multiple zeta values and its odd variant", arXiv:2201.09262,
   https://arxiv.org/abs/2201.09262, DOI: https://doi.org/10.1090/proc/17128. Original paper
   copyright (c) 2022, 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.MultipleTValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Even Moments of Arccosine and Odd Tail Multiple Harmonic Sums

Formalization of the arccosine even-moment lemma (`\label{Lemma_arccos_even_moments}`) and its
supporting cosine odd-moment evaluation (`\label{Equation_Jnb}`, `\label{Equation_Jnb_1}`,
`\label{Equation_Jnb_2}`) from Section 4 (`\label{Section_odd_variant}`,
`main.tex` lines 455–513) of Li Lai, Cezar Lupu, and Derek Orr,
*Elementary proofs of Zagier's formula for multiple zeta values and its odd variant*
(`arXiv:2201.09262`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2201_09262` under standard Lean axioms:

- **Odd tail multiple harmonic sums**: `oddTailHarmonic`, `oddTailHarmonic_def`,
  `oddTailTupleEquiv`, `oddTailTupleEquiv_apply`, `oddTailTupleEquiv_symm_apply`,
  `summable_oddTailHarmonic`, `summable_oddTailHarmonic_gt`, `oddTailHarmonic_eq_tsum_gt`,
  `oddTailHarmonic_zero`, `oddTailHarmonic_nonneg`, `oddTailHarmonic_pos`,
  `oddTailHarmonic_le_multipleTValue_replicate_two`, `oddTailHarmonic_succ_zero`,
  `oddTailHarmonic_succ_sub`, `oddTailHarmonic_succ_sub_of_one_le`.
- **Cosine odd moments and arccosine even moments**: `cosOddMoment`, `cosOddMoment_def`,
  `intervalIntegrable_cosOddMoment`, `cosOddMoment_zero_zero`, `cosOddMoment_zero_succ`,
  `cosOddMoment_zero_left`, `cosOddMoment_zero_right`,
  `intervalIntegrable_cos_pow_mul_sin_mul_pow_odd`, `cosOddMoment_step_one`,
  `cosOddMoment_step_two`, `cosOddMoment_recurrence`, `cosOddMoment_eq_oddTailHarmonic`,
  `intervalIntegrable_pow_two_mul_mul_arccos_odd`, `integral_pow_two_mul_mul_arccos_odd`,
  `integral_pow_two_mul_mul_arccos_odd_eq_tsum`.

## Source correspondence

`main.tex` (Section 4 `\label{Section_odd_variant}`,
lines 455–513):
- `\label{Lemma_arccos_even_moments}` (lines 455–460):
  `integral_pow_two_mul_mul_arccos_odd`, `integral_pow_two_mul_mul_arccos_odd_eq_tsum`.
- Definition of $J_{n, b}$ and `\label{Equation_Jnb}` (lines 468–473):
  `cosOddMoment`, `cosOddMoment_eq_oddTailHarmonic`.
- Boundary evaluations at $n = 0$ and $b = 0$ (lines 476–489):
  `cosOddMoment_zero_zero`, `cosOddMoment_zero_succ`, `oddTailHarmonic_succ_zero`,
  `cosOddMoment_zero_left`, `cosOddMoment_zero_right`.
- Integration-by-parts identities `\label{Equation_Jnb_1}`, `\label{Equation_Jnb_2}`, and
  two-parameter recurrence (lines 491–512): `cosOddMoment_step_one`, `cosOddMoment_step_two`,
  `cosOddMoment_recurrence`, `oddTailHarmonic_succ_sub`, `oddTailHarmonic_succ_sub_of_one_le`.

## Formalization Notes

In the intermediate display line preceding (10) (`main.tex` line 493), the
factor $x^{2b} / (2b)!$ is omitted from the first integrand by a typographical slip; the resulting
identity (10) (line 494) and all theorem statements are unaffected.
-/

public section

namespace Papers.arxiv_2201_09262

open Filter Finset MeasureTheory MultipleZeta Set

/-! ### 1. Odd Tail Multiple Harmonic Sums -/

section OddTailHarmonic

private def strictMonoFinZeroEquiv : {m : Fin 0 → ℕ // StrictMono m} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  left_inv _ := Subtype.ext (funext fun i ↦ i.elim0)
  right_inv _ := rfl

private def replicateTwoTupleEquiv (b : ℕ) :
    {u : Fin (List.replicate b 2).length → ℕ // StrictMono u} ≃
      {m : Fin b → ℕ // StrictMono m} where
  toFun u := ⟨fun i ↦ u.1 (i.cast List.length_replicate.symm), fun _ _ hij ↦ u.2 hij⟩
  invFun m := ⟨fun i ↦ m.1 (i.cast List.length_replicate), fun _ _ hij ↦ m.2 hij⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma prod_replicateTwoTupleEquiv (b : ℕ) (m : {m : Fin b → ℕ // StrictMono m}) :
    (∏ j : Fin (List.replicate b 2).length,
        (1 : ℝ) / ((2 * ((((replicateTwoTupleEquiv b).symm m).1 j) : ℝ) + 1) ^
          (List.replicate b 2)[j])) =
      ∏ i : Fin b, (1 : ℝ) / ((2 * (m.1 i : ℝ) + 1) ^ 2) := by
  rw [← (finCongr List.length_replicate).prod_comp
    (fun i : Fin b ↦ (1 : ℝ) / ((2 * (m.1 i : ℝ) + 1) ^ 2))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change (1 : ℝ) / ((2 * (m.1 (j.cast List.length_replicate) : ℝ) + 1) ^ (List.replicate b 2)[j]) =
    (1 : ℝ) / ((2 * (m.1 ((finCongr List.length_replicate) j) : ℝ) + 1) ^ 2)
  simp

private lemma summable_multipleTValue_replicate_two_tuple (b : ℕ) :
    Summable (fun m : {m : Fin b → ℕ // StrictMono m} ↦
      ∏ i : Fin b, (1 : ℝ) / ((2 * (m.1 i : ℝ) + 1) ^ 2)) := by
  have hadm1 : ∀ c ∈ List.replicate b 2, 1 ≤ c := fun c hc ↦ by
    rw [List.eq_of_mem_replicate hc]; omega
  have hadm2 : ∀ h : List.replicate b 2 ≠ [], 2 ≤ (List.replicate b 2).getLast h := by
    cases b <;> [exact fun h ↦ (h rfl).elim; exact fun _ ↦ by simp]
  exact ((replicateTwoTupleEquiv b).symm.summable_iff.mpr
    (summable_multipleTValue hadm1 hadm2)).congr (prod_replicateTwoTupleEquiv b)

private lemma multipleTValue_replicate_two_eq_tsum_tuple (b : ℕ) :
    multipleTValue (List.replicate b 2) =
      ∑' m : {m : Fin b → ℕ // StrictMono m},
        ∏ i : Fin b, (1 : ℝ) / ((2 * (m.1 i : ℝ) + 1) ^ 2) := by
  rw [multipleTValue_def, ← (replicateTwoTupleEquiv b).symm.tsum_eq]
  exact tsum_congr (prod_replicateTwoTupleEquiv b)

/-- The odd tail multiple harmonic sum
$\sum_{n < m_1 < \dots < m_b} \prod_{i=1}^b (2 m_i + 1)^{-2}$, modeled over strictly monotone
tuples $m : \mathrm{Fin}\,b \to \mathbb{N}$ via the shift $m_i \mapsto m_i + n + 1$ (evaluating to
$1$ when $b = 0$). -/
noncomputable def oddTailHarmonic (b n : ℕ) : ℝ :=
  ∑' m : {m : Fin b → ℕ // StrictMono m},
    ∏ i : Fin b, (1 : ℝ) / ((2 * ((m.1 i + n + 1 : ℕ) : ℝ) + 1) ^ 2)

/-- Explicit series definition of `oddTailHarmonic`. -/
theorem oddTailHarmonic_def (b n : ℕ) :
    oddTailHarmonic b n =
      ∑' m : {m : Fin b → ℕ // StrictMono m},
        ∏ i : Fin b, (1 : ℝ) / ((2 * ((m.1 i + n + 1 : ℕ) : ℝ) + 1) ^ 2) := by
  rfl

/-- Shift bijection between strictly monotone tuples $m : \mathrm{Fin}\,b \to \mathbb{N}$ and
strictly monotone tuples satisfying $n < m(i)$ for all $i$. -/
def oddTailTupleEquiv (b n : ℕ) :
    {m : Fin b → ℕ // StrictMono m} ≃ {m : Fin b → ℕ // StrictMono m ∧ ∀ i, n < m i} where
  toFun m :=
    ⟨fun i ↦ m.1 i + n + 1,
      ⟨fun _ _ hij ↦ Nat.add_lt_add_right (Nat.add_lt_add_right (m.2 hij) n) 1,
        fun _ ↦ by dsimp only; omega⟩⟩
  invFun m :=
    ⟨fun i ↦ m.1 i - (n + 1), fun i j hij ↦ by
      dsimp only
      have hi := m.2.2 i
      have hj := m.2.2 j
      have hlt := m.2.1 hij
      omega⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ by dsimp only; omega)
  right_inv m := Subtype.ext (funext fun i ↦ by have := m.2.2 i; dsimp only; omega)

/-- Evaluating `oddTailTupleEquiv` at coordinate $i$ shifts by $n + 1$. -/
@[simp, grind =]
theorem oddTailTupleEquiv_apply (b n : ℕ) (m : {m : Fin b → ℕ // StrictMono m}) (i : Fin b) :
    (oddTailTupleEquiv b n m).1 i = m.1 i + n + 1 := by
  rfl

/-- Evaluating the inverse of `oddTailTupleEquiv` at coordinate $i$ subtracts $n + 1$. -/
@[simp, grind =]
theorem oddTailTupleEquiv_symm_apply (b n : ℕ)
    (m : {m : Fin b → ℕ // StrictMono m ∧ ∀ i, n < m i}) (i : Fin b) :
    ((oddTailTupleEquiv b n).symm m).1 i = m.1 i - (n + 1) := by
  rfl

/-- Unconditional summability of the series defining `oddTailHarmonic b n`. -/
theorem summable_oddTailHarmonic (b n : ℕ) :
    Summable (fun m : {m : Fin b → ℕ // StrictMono m} ↦
      ∏ i : Fin b, (1 : ℝ) / ((2 * ((m.1 i + n + 1 : ℕ) : ℝ) + 1) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    (fun m ↦ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_)
    (summable_multipleTValue_replicate_two_tuple b)
  refine one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) ?_ 2)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Unconditional summability of $\sum_{n < m_1 < \dots < m_b} \prod_{i=1}^b (2 m_i + 1)^{-2}$. -/
theorem summable_oddTailHarmonic_gt (b n : ℕ) :
    Summable (fun m : {m : Fin b → ℕ // StrictMono m ∧ ∀ i, n < m i} ↦
      ∏ i : Fin b, (1 : ℝ) / ((2 * (m.1 i : ℝ) + 1) ^ 2)) := by
  refine (oddTailTupleEquiv b n).summable_iff.mp
    ((summable_oddTailHarmonic b n).congr fun m ↦ Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [oddTailTupleEquiv_apply]

/-- Equivalence of `oddTailHarmonic b n` with the `tsum` over strictly monotone tuples satisfying
$n < m(i)$ for all $i$. -/
theorem oddTailHarmonic_eq_tsum_gt (b n : ℕ) :
    oddTailHarmonic b n =
      ∑' m : {m : Fin b → ℕ // StrictMono m ∧ ∀ i, n < m i},
        ∏ i : Fin b, (1 : ℝ) / ((2 * (m.1 i : ℝ) + 1) ^ 2) := by
  rw [oddTailHarmonic_def, ← (oddTailTupleEquiv b n).tsum_eq]
  exact tsum_congr fun m ↦ Finset.prod_congr rfl fun i _ ↦ by rw [oddTailTupleEquiv_apply]

/-- At depth $b = 0$, `oddTailHarmonic 0 n` equals $1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem oddTailHarmonic_zero (n : ℕ) : oddTailHarmonic 0 n = 1 := by
  rw [oddTailHarmonic_def, ← strictMonoFinZeroEquiv.symm.tsum_eq, tsum_fintype]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.sum_const, Finset.card_singleton, one_smul]

/-- Every odd tail multiple harmonic sum `oddTailHarmonic b n` is nonnegative. -/
theorem oddTailHarmonic_nonneg (b n : ℕ) : 0 ≤ oddTailHarmonic b n := by
  rw [oddTailHarmonic_def]
  exact tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- Every odd tail multiple harmonic sum `oddTailHarmonic b n` is strictly positive. -/
theorem oddTailHarmonic_pos (b n : ℕ) : 0 < oddTailHarmonic b n := by
  rw [oddTailHarmonic_def]
  let m₀ : {m : Fin b → ℕ // StrictMono m} := ⟨fun i ↦ i.1, fun _ _ h ↦ h⟩
  have hpos : (0 : ℝ) < ∏ i : Fin b, (1 : ℝ) / ((2 * ((m₀.1 i + n + 1 : ℕ) : ℝ) + 1) ^ 2) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  exact hpos.trans_le ((summable_oddTailHarmonic b n).le_tsum m₀ fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- Upper bound `oddTailHarmonic b n ≤ multipleTValue (List.replicate b 2)`. -/
theorem oddTailHarmonic_le_multipleTValue_replicate_two (b n : ℕ) :
    oddTailHarmonic b n ≤ multipleTValue (List.replicate b 2) := by
  rw [oddTailHarmonic_def, multipleTValue_replicate_two_eq_tsum_tuple]
  refine (summable_oddTailHarmonic b n).tsum_le_tsum
    (fun m ↦ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_)
    (summable_multipleTValue_replicate_two_tuple b)
  refine one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) ?_ 2)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

private def oddTailStepEquiv (b : ℕ) :
    ({u : Fin b → ℕ // StrictMono u} ⊕ {v : Fin (b + 1) → ℕ // StrictMono v}) ≃
      {m : Fin (b + 1) → ℕ // StrictMono m} where
  toFun
    | Sum.inl u =>
      ⟨Fin.cons 0 (fun j ↦ u.1 j + 1), fun i j ↦ by
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
          refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
        · exact (lt_irrefl _ hij).elim
        · simp
        · exact (not_lt_of_gt (Fin.succ_pos i') hij).elim
        · simp only [Fin.cons_succ]
          exact Nat.succ_lt_succ (u.2 (Fin.succ_lt_succ_iff.mp hij))⟩
    | Sum.inr v => ⟨fun i ↦ v.1 i + 1, fun _ _ hij ↦ Nat.succ_lt_succ (v.2 hij)⟩
  invFun m :=
    if h0 : m.1 0 = 0 then
      Sum.inl ⟨fun j ↦ m.1 j.succ - 1, fun j₁ j₂ hj ↦ by
        dsimp only
        have := lt_of_le_of_lt (Nat.zero_le _) (m.2 (Fin.succ_pos j₁))
        have := m.2 (Fin.succ_lt_succ_iff.mpr hj)
        omega⟩
    else
      Sum.inr ⟨fun i ↦ m.1 i - 1, fun i₁ i₂ hi ↦ by
        dsimp only
        have := Nat.pos_of_ne_zero h0
        have := m.2.monotone (Fin.zero_le i₁)
        have := m.2 hi
        omega⟩
  left_inv x := by rcases x with u | v <;> simp
  right_inv m := by
    dsimp only
    split_ifs with h0
    · refine Subtype.ext (funext fun i ↦ Fin.cases (by simp [h0]) (fun j ↦ ?_) i)
      simp only [Fin.cons_succ]
      have : 0 < m.1 j.succ := h0 ▸ m.2 (Fin.succ_pos j)
      omega
    · refine Subtype.ext (funext fun i ↦ ?_)
      dsimp only
      have := lt_of_lt_of_le (Nat.pos_of_ne_zero h0) (m.2.monotone (Fin.zero_le i))
      omega

/-- Base-index splitting identity at $n = 0$: separating $m_1 = 0$ from $m_1 > 0$ in
$t(\{2\}^{b + 1})$ yields `oddTailHarmonic (b + 1) 0 = t({2}^{b + 1}) - oddTailHarmonic b 0`. -/
theorem oddTailHarmonic_succ_zero (b : ℕ) :
    oddTailHarmonic (b + 1) 0 =
      multipleTValue (List.replicate (b + 1) 2) - oddTailHarmonic b 0 := by
  let f : ({u : Fin b → ℕ // StrictMono u} ⊕ {v : Fin (b + 1) → ℕ // StrictMono v}) → ℝ :=
    fun s ↦ ∏ i : Fin (b + 1), (1 : ℝ) / ((2 * (((oddTailStepEquiv b s).1 i : ℕ) : ℝ) + 1) ^ 2)
  have hinl_eq : (f ∘ Sum.inl) = fun u : {u : Fin b → ℕ // StrictMono u} ↦
      ∏ j : Fin b, (1 : ℝ) / ((2 * ((u.1 j + 0 + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    funext u
    dsimp only [f, Function.comp_apply, oddTailStepEquiv, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_zero, mul_zero, zero_add, one_pow, div_one,
      one_mul, Nat.add_zero]
  have hinr_eq : (f ∘ Sum.inr) = fun v : {v : Fin (b + 1) → ℕ // StrictMono v} ↦
      ∏ i : Fin (b + 1), (1 : ℝ) / ((2 * ((v.1 i + 0 + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    funext v
    dsimp only [f, Function.comp_apply, oddTailStepEquiv, Equiv.coe_fn_mk]
  have hinl : Summable (f ∘ Sum.inl) := hinl_eq ▸ summable_oddTailHarmonic b 0
  have hinr : Summable (f ∘ Sum.inr) := hinr_eq ▸ summable_oddTailHarmonic (b + 1) 0
  have htot : multipleTValue (List.replicate (b + 1) 2) =
      oddTailHarmonic b 0 + oddTailHarmonic (b + 1) 0 := by
    rw [multipleTValue_replicate_two_eq_tsum_tuple, ← (oddTailStepEquiv b).tsum_eq]
    change (∑' s, f s) = _
    rw [hinl.tsum_sum hinr]
    change (∑' u, (f ∘ Sum.inl) u) + (∑' v, (f ∘ Sum.inr) v) = _
    rw [hinl_eq, hinr_eq, oddTailHarmonic_def, oddTailHarmonic_def]
  linarith

/-- First-index splitting recurrence for `oddTailHarmonic`: separating $m_1 = n + 1$ from
$m_1 > n + 1$. -/
theorem oddTailHarmonic_succ_sub (b n : ℕ) :
    oddTailHarmonic (b + 1) n -
        (1 : ℝ) / ((2 * (n : ℝ) + 3) ^ 2) * oddTailHarmonic b (n + 1) =
      oddTailHarmonic (b + 1) (n + 1) := by
  let f : ({u : Fin b → ℕ // StrictMono u} ⊕ {v : Fin (b + 1) → ℕ // StrictMono v}) → ℝ :=
    fun s ↦ ∏ i : Fin (b + 1),
      (1 : ℝ) / ((2 * (((oddTailStepEquiv b s).1 i + n + 1 : ℕ) : ℝ) + 1) ^ 2)
  have hinl_eq : (f ∘ Sum.inl) = fun u : {u : Fin b → ℕ // StrictMono u} ↦
      ((1 : ℝ) / ((2 * (n : ℝ) + 3) ^ 2)) *
        ∏ j : Fin b, (1 : ℝ) / ((2 * ((u.1 j + (n + 1) + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    funext u
    dsimp only [f, Function.comp_apply, oddTailStepEquiv, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    congr 1
    · simp only [Fin.cons_zero, zero_add]
      push_cast
      ring_nf
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [Fin.cons_succ, show u.1 j + 1 + n + 1 = u.1 j + (n + 1) + 1 by omega]
  have hinr_eq : (f ∘ Sum.inr) = fun v : {v : Fin (b + 1) → ℕ // StrictMono v} ↦
      ∏ i : Fin (b + 1), (1 : ℝ) / ((2 * ((v.1 i + (n + 1) + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    funext v
    dsimp only [f, Function.comp_apply, oddTailStepEquiv, Equiv.coe_fn_mk]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [show v.1 i + 1 + n + 1 = v.1 i + (n + 1) + 1 by omega]
  have hinl : Summable (f ∘ Sum.inl) := hinl_eq ▸ (summable_oddTailHarmonic b (n + 1)).mul_left _
  have hinr : Summable (f ∘ Sum.inr) := hinr_eq ▸ summable_oddTailHarmonic (b + 1) (n + 1)
  have htot : oddTailHarmonic (b + 1) n =
      ((1 : ℝ) / ((2 * (n : ℝ) + 3) ^ 2)) * oddTailHarmonic b (n + 1) +
        oddTailHarmonic (b + 1) (n + 1) := by
    rw [oddTailHarmonic_def, ← (oddTailStepEquiv b).tsum_eq]
    change (∑' s, f s) = _
    rw [hinl.tsum_sum hinr]
    change (∑' u, (f ∘ Sum.inl) u) + (∑' v, (f ∘ Sum.inr) v) = _
    rw [hinl_eq, hinr_eq, tsum_mul_left, ← oddTailHarmonic_def, ← oddTailHarmonic_def]
  linarith

/-- Shifted form of the `oddTailHarmonic` step recurrence for $n \ge 1$. -/
theorem oddTailHarmonic_succ_sub_of_one_le (b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    oddTailHarmonic (b + 1) (n - 1) -
        (1 : ℝ) / ((2 * (n : ℝ) + 1) ^ 2) * oddTailHarmonic b n =
      oddTailHarmonic (b + 1) n := by
  have h := oddTailHarmonic_succ_sub b (n - 1)
  have hcast : 2 * ((n - 1 : ℕ) : ℝ) + 3 = 2 * (n : ℝ) + 1 := by
    have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    linarith
  rwa [Nat.sub_add_cancel hn, hcast] at h

end OddTailHarmonic

/-! ### 2. Cosine Odd Moments and Arccosine Even Moments -/

section ArccosEvenMoments

/-- The odd-power cosine polynomial moment
$J_{n, b} := \int_0^{\pi / 2} \cos^{2n + 1}(x) \frac{x^{2b}}{(2b)!}\,dx$. -/
noncomputable def cosOddMoment (n b : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(Real.pi / 2),
    Real.cos x ^ (2 * n + 1) * (x ^ (2 * b) / ((2 * b).factorial : ℝ))

/-- Explicit integral definition of `cosOddMoment`. -/
theorem cosOddMoment_def (n b : ℕ) :
    cosOddMoment n b =
      ∫ x in (0 : ℝ)..(Real.pi / 2),
        Real.cos x ^ (2 * n + 1) * (x ^ (2 * b) / ((2 * b).factorial : ℝ)) := by
  rfl

/-- Interval integrability of the `cosOddMoment n b` integrand on $[0, \pi / 2]$. -/
theorem intervalIntegrable_cosOddMoment (n b : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ Real.cos x ^ (2 * n + 1) * (x ^ (2 * b) / ((2 * b).factorial : ℝ)))
      MeasureTheory.volume 0 (Real.pi / 2) :=
  (by fun_prop : Continuous fun x : ℝ ↦
    Real.cos x ^ (2 * n + 1) * (x ^ (2 * b) / ((2 * b).factorial : ℝ))).intervalIntegrable _ _

/-- Base value $J_{0, 0} = \int_0^{\pi / 2} \cos x\,dx = 1$. -/
@[simp, grind =]
theorem cosOddMoment_zero_zero : cosOddMoment 0 0 = 1 := by
  simp [cosOddMoment_def]

private lemma hasDerivAt_pow_div_factorial (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) / ((k + 1).factorial : ℝ))
      (x ^ k / (k.factorial : ℝ)) x := by
  refine (((hasDerivAt_id x).pow (k + 1)).div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
  rw [Nat.factorial_succ]
  have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  simp only [id_eq]
  push_cast
  field_simp [hk_ne, hfac_ne]

private lemma hasDerivAt_cos_pow_succ (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos t ^ (k + 1))
      (-((k + 1 : ℕ) : ℝ) * Real.cos x ^ k * Real.sin x) x :=
  ((Real.hasDerivAt_cos x).pow (k + 1)).congr_deriv (by simp only [Nat.add_sub_cancel]; ring)

private lemma central_binom_odd_ratio (n : ℕ) :
    (2 * ((n + 1 : ℕ) : ℝ)) / (2 * ((n + 1 : ℕ) : ℝ) + 1) *
        ((4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) =
      (4 : ℝ) ^ (n + 1) /
        ((2 * ((n + 1 : ℕ) : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ)) := by
  have hrec := Real.two_mul_succ_mul_centralBinomHalf_succ n
  rw [Real.centralBinomHalf_def, Real.centralBinomHalf_def,
    Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hrec
  have h1 : (2 * ((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h3 : ((2 * n).choose n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_eq_two_mul_choose n ▸ (Nat.centralBinom_pos n).ne')
  have h4 : ((2 * (n + 1)).choose (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.centralBinom_eq_two_mul_choose (n + 1) ▸ (Nat.centralBinom_pos (n + 1)).ne')
  have h5 : (4 : ℝ) ^ n ≠ 0 := by positivity
  have h6 : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have hmul : 2 * ((n : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ) * (4 : ℝ) ^ n =
      (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) * (4 : ℝ) ^ (n + 1) := by
    field_simp [h5, h6] at hrec
    linarith
  push_cast at h1 ⊢
  field_simp [h1, h2, h3, h4]
  linarith

/-- Interval integrability on $[0, \pi / 2]$ of
$x \mapsto \cos^{2n}(x) \sin(x) \cdot x^{2b - 1} / (2b - 1)!$. -/
theorem intervalIntegrable_cos_pow_mul_sin_mul_pow_odd (n b : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦
        Real.cos x ^ (2 * n) * Real.sin x * (x ^ (2 * b - 1) / ((2 * b - 1).factorial : ℝ)))
      MeasureTheory.volume 0 (Real.pi / 2) :=
  (by fun_prop : Continuous fun x : ℝ ↦
    Real.cos x ^ (2 * n) * Real.sin x *
      (x ^ (2 * b - 1) / ((2 * b - 1).factorial : ℝ))).intervalIntegrable _ _

private lemma integral_cos_pow_mul_sin_mul_pow_odd (n b : ℕ) :
    (∫ x in (0 : ℝ)..(Real.pi / 2),
        Real.cos x ^ (2 * n) * Real.sin x * (x ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ))) =
      (1 : ℝ) / (2 * (n : ℝ) + 1) * cosOddMoment n b := by
  let Q : ℝ → ℝ := fun t ↦
    Real.cos t ^ (2 * n + 1) * (t ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ))
  let dQ : ℝ → ℝ := fun t ↦
    Real.cos t ^ (2 * n + 1) * (t ^ (2 * b) / ((2 * b).factorial : ℝ)) -
      (2 * (n : ℝ) + 1) * (Real.cos t ^ (2 * n) * Real.sin t *
        (t ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ)))
  have hdQ : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt Q (dQ x) x := fun x _ ↦ by
    refine ((hasDerivAt_cos_pow_succ (2 * n) x).mul
      (hasDerivAt_pow_div_factorial (2 * b) x)).congr_deriv ?_
    dsimp only [dQ]
    push_cast
    ring
  have hint1 := intervalIntegrable_cosOddMoment n b
  have hint2 := (intervalIntegrable_cos_pow_mul_sin_mul_pow_odd n (b + 1)).const_mul
    (2 * (n : ℝ) + 1)
  simp only [show 2 * (b + 1) - 1 = 2 * b + 1 by omega] at hint2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdQ (hint1.sub hint2)
  have hQ_end : Q (Real.pi / 2) - Q 0 = 0 := by
    simp [Q, Real.cos_pi_div_two, zero_pow (by omega : 2 * n + 1 ≠ 0),
      zero_pow (by omega : 2 * b + 1 ≠ 0)]
  rw [hQ_end, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    ← cosOddMoment_def] at hftc
  set J := ∫ x in (0 : ℝ)..(Real.pi / 2),
    Real.cos x ^ (2 * n) * Real.sin x * (x ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ))
  have h2n1_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [h2n1_ne]
  linarith

/-- Two-step integration-by-parts recurrence for $J_{0, b}$:
$J_{0, b + 1} = \frac{\pi^{2(b + 1)}}{2^{2(b + 1)} (2(b + 1))!} - J_{0, b}$. -/
theorem cosOddMoment_zero_succ (b : ℕ) :
    cosOddMoment 0 (b + 1) =
      Real.pi ^ (2 * (b + 1)) / ((2 : ℝ) ^ (2 * (b + 1)) * ((2 * (b + 1)).factorial : ℝ)) -
        cosOddMoment 0 b := by
  let F : ℝ → ℝ := fun t ↦
    Real.sin t * (t ^ (2 * b + 2) / ((2 * b + 2).factorial : ℝ))
  let dF : ℝ → ℝ := fun t ↦
    Real.cos t ^ (2 * 0 + 1) * (t ^ (2 * (b + 1)) / ((2 * (b + 1)).factorial : ℝ)) +
      Real.cos t ^ (2 * 0) * Real.sin t * (t ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ))
  have hdF : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt F (dF x) x := fun x _ ↦ by
    refine ((Real.hasDerivAt_sin x).mul
      (hasDerivAt_pow_div_factorial (2 * b + 1) x)).congr_deriv ?_
    dsimp only [dF]
    rw [show 2 * (b + 1) = 2 * b + 2 by omega]
    simp only [mul_zero, zero_add, pow_one, pow_zero, one_mul]
  have hint1 := intervalIntegrable_cosOddMoment 0 (b + 1)
  have hint2 := intervalIntegrable_cos_pow_mul_sin_mul_pow_odd 0 (b + 1)
  simp only [show 2 * (b + 1) - 1 = 2 * b + 1 by omega] at hint2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdF (hint1.add hint2)
  have hF_end : F (Real.pi / 2) - F 0 =
      Real.pi ^ (2 * (b + 1)) / ((2 : ℝ) ^ (2 * (b + 1)) * ((2 * (b + 1)).factorial : ℝ)) := by
    simp only [F, Real.sin_pi_div_two, one_mul, Real.sin_zero, zero_mul, sub_zero,
      show 2 * b + 2 = 2 * (b + 1) by omega, div_pow, div_div]
  have hstep2 := integral_cos_pow_mul_sin_mul_pow_odd 0 b
  rw [show (1 : ℝ) / (2 * ((0 : ℕ) : ℝ) + 1) * cosOddMoment 0 b = cosOddMoment 0 b by norm_num]
    at hstep2
  rw [hF_end, intervalIntegral.integral_add hint1 hint2, ← cosOddMoment_def, hstep2] at hftc
  linarith

/-- Boundary evaluation $J_{0, b} = \mathrm{oddTailHarmonic}\,b\,0$ for all $b \in \mathbb{N}$. -/
theorem cosOddMoment_zero_left (b : ℕ) : cosOddMoment 0 b = oddTailHarmonic b 0 := by
  induction b with
  | zero => rw [cosOddMoment_zero_zero, oddTailHarmonic_zero]
  | succ b ih =>
    rw [cosOddMoment_zero_succ, ih, ← multipleTValue_replicate_two (b + 1),
      oddTailHarmonic_succ_zero]

/-- Wallis evaluation
$J_{n, 0} = \frac{4^n}{(2n + 1)\binom{2n}{n}}$ for all $n \in \mathbb{N}$. -/
theorem cosOddMoment_zero_right (n : ℕ) :
    cosOddMoment n 0 = (4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) := by
  have hcongr : ∀ m : ℕ,
      cosOddMoment m 0 = ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ (2 * m + 1) :=
    fun m ↦ by simp [cosOddMoment_def]
  induction n with
  | zero => simp [cosOddMoment_zero_zero]
  | succ n ih =>
    rw [hcongr (n + 1), show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, integral_cos_pow,
      Real.cos_pi_div_two, Real.sin_zero, zero_pow (by omega : 2 * n + 1 + 1 ≠ 0), zero_mul,
      mul_zero, sub_zero, zero_div, zero_add, ← hcongr n, ih]
    have hcoeff : ((2 * n + 1 : ℕ) + 1 : ℝ) / ((2 * n + 1 : ℕ) + 2 : ℝ) =
        (2 * ((n + 1 : ℕ) : ℝ)) / (2 * ((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      ring_nf
    rw [hcoeff, central_binom_odd_ratio]

/-- First integration-by-parts identity for `cosOddMoment` ($n, b \ge 1$). -/
theorem cosOddMoment_step_one {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) :
    cosOddMoment n b =
      2 * (n : ℝ) * cosOddMoment (n - 1) b - 2 * (n : ℝ) * cosOddMoment n b -
        ∫ x in (0 : ℝ)..(Real.pi / 2),
          Real.cos x ^ (2 * n) * Real.sin x * (x ^ (2 * b - 1) / ((2 * b - 1).factorial : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb
  simp only [Nat.add_sub_cancel, show 2 * (c + 1) - 1 = 2 * c + 1 by omega]
  let P : ℝ → ℝ := fun t ↦
    (Real.cos t ^ (2 * (m + 1)) * Real.sin t) * (t ^ (2 * c + 2) / ((2 * c + 2).factorial : ℝ))
  let dP : ℝ → ℝ := fun t ↦
    (2 * ((m + 1 : ℕ) : ℝ) + 1) *
        (Real.cos t ^ (2 * (m + 1) + 1) *
          (t ^ (2 * (c + 1)) / ((2 * (c + 1)).factorial : ℝ))) -
      (2 * ((m + 1 : ℕ) : ℝ)) *
        (Real.cos t ^ (2 * m + 1) * (t ^ (2 * (c + 1)) / ((2 * (c + 1)).factorial : ℝ))) +
      Real.cos t ^ (2 * (m + 1)) * Real.sin t * (t ^ (2 * c + 1) / ((2 * c + 1).factorial : ℝ))
  have hdP : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt P (dP x) x := fun x _ ↦ by
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos t ^ (2 * (m + 1)))
        (-((2 * m + 2 : ℕ) : ℝ) * Real.cos x ^ (2 * m + 1) * Real.sin x) x := by
      simpa only [show 2 * (m + 1) = (2 * m + 1) + 1 by omega] using
        hasDerivAt_cos_pow_succ (2 * m + 1) x
    have htrig : HasDerivAt (fun t : ℝ ↦ Real.cos t ^ (2 * (m + 1)) * Real.sin t)
        ((2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.cos x ^ (2 * (m + 1) + 1) -
          (2 * ((m + 1 : ℕ) : ℝ)) * Real.cos x ^ (2 * m + 1)) x := by
      refine (hcos.mul (Real.hasDerivAt_sin x)).congr_deriv ?_
      have hsc := Real.sin_sq_add_cos_sq x
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_add, pow_succ]
      push_cast
      linear_combination -((2 * ((m : ℝ) + 1)) * Real.cos x ^ (2 * m + 1)) * hsc
    refine (htrig.mul (hasDerivAt_pow_div_factorial (2 * c + 1) x)).congr_deriv ?_
    dsimp only [dP]
    rw [show 2 * (c + 1) = 2 * c + 2 by omega]
    ring
  have hint1 := (intervalIntegrable_cosOddMoment (m + 1) (c + 1)).const_mul
    (2 * ((m + 1 : ℕ) : ℝ) + 1)
  have hint2 := (intervalIntegrable_cosOddMoment m (c + 1)).const_mul (2 * ((m + 1 : ℕ) : ℝ))
  have hint3 := intervalIntegrable_cos_pow_mul_sin_mul_pow_odd (m + 1) (c + 1)
  simp only [show 2 * (c + 1) - 1 = 2 * c + 1 by omega] at hint3
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdP ((hint1.sub hint2).add hint3)
  have hP_end : P (Real.pi / 2) - P 0 = 0 := by
    simp [P, Real.cos_pi_div_two, zero_pow (by omega : 2 * (m + 1) ≠ 0)]
  rw [hP_end, intervalIntegral.integral_add (hint1.sub hint2) hint3,
    intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← cosOddMoment_def, ← cosOddMoment_def] at hftc
  linarith

/-- Second integration-by-parts identity for `cosOddMoment` ($n, b \ge 1$). -/
theorem cosOddMoment_step_two {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) :
    (∫ x in (0 : ℝ)..(Real.pi / 2),
        Real.cos x ^ (2 * n) * Real.sin x * (x ^ (2 * b - 1) / ((2 * b - 1).factorial : ℝ))) =
      (1 : ℝ) / (2 * (n : ℝ) + 1) * cosOddMoment n (b - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb
  simp only [Nat.add_sub_cancel, show 2 * (c + 1) - 1 = 2 * c + 1 by omega]
  exact integral_cos_pow_mul_sin_mul_pow_odd (m + 1) c

/-- Combined two-parameter recurrence
$J_{n, b} = \frac{2n}{2n + 1} J_{n - 1, b} - \frac{1}{(2n + 1)^2} J_{n, b - 1}$ for $n, b \ge 1$.
-/
theorem cosOddMoment_recurrence {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) :
    cosOddMoment n b =
      (2 * (n : ℝ)) / (2 * (n : ℝ) + 1) * cosOddMoment (n - 1) b -
        (1 : ℝ) / ((2 * (n : ℝ) + 1) ^ 2) * cosOddMoment n (b - 1) := by
  have h1 := cosOddMoment_step_one hn hb
  have h2 := cosOddMoment_step_two hn hb
  rw [h2] at h1
  have h2n1_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [h2n1_ne] at h1 ⊢
  linarith

/-- Exact evaluation
$J_{n, b} = \frac{4^n}{(2n + 1)\binom{2n}{n}}\,\mathrm{oddTailHarmonic}\,b\,n$
for all $n, b \in \mathbb{N}$. -/
theorem cosOddMoment_eq_oddTailHarmonic (n b : ℕ) :
    cosOddMoment n b =
      (4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) * oddTailHarmonic b n := by
  induction n generalizing b with
  | zero =>
    rw [cosOddMoment_zero_left]
    simp
  | succ n ih_n =>
    induction b with
    | zero =>
      rw [cosOddMoment_zero_right, oddTailHarmonic_zero, mul_one]
    | succ b ih_b =>
      rw [cosOddMoment_recurrence (Nat.succ_pos n) (Nat.succ_pos b)]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [ih_n (b + 1), ih_b]
      have hratio := central_binom_odd_ratio n
      have htail := oddTailHarmonic_succ_sub_of_one_le b (Nat.succ_pos n)
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at htail
      calc
        (2 * ((n + 1 : ℕ) : ℝ)) / (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            ((4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) *
              oddTailHarmonic (b + 1) n) -
          (1 : ℝ) / ((2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 2) *
            ((4 : ℝ) ^ (n + 1) /
              ((2 * ((n + 1 : ℕ) : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
              oddTailHarmonic b (n + 1))
          = (4 : ℝ) ^ (n + 1) /
              ((2 * ((n + 1 : ℕ) : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
              (oddTailHarmonic (b + 1) n -
                (1 : ℝ) / ((2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 2) * oddTailHarmonic b (n + 1)) := by
            linear_combination oddTailHarmonic (b + 1) n * hratio
        _ = (4 : ℝ) ^ (n + 1) /
              ((2 * ((n + 1 : ℕ) : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
              oddTailHarmonic (b + 1) (n + 1) := by
            rw [htail]

/-- Interval integrability on $[0, 1]$ of
$x \mapsto x^{2n}\,\arccos^{2b + 1}(x) / (2b + 1)!$. -/
theorem intervalIntegrable_pow_two_mul_mul_arccos_odd (n b : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ (2 * n) * (Real.arccos x ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ)))
      MeasureTheory.volume 0 1 :=
  (by fun_prop : Continuous fun x : ℝ ↦
    x ^ (2 * n) * (Real.arccos x ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ))).intervalIntegrable
      _ _

/-- Even-power moments of odd powers of $\arccos x$ on $[0, 1]$ in terms of central binomial
coefficients and `oddTailHarmonic` ($n, b \in \mathbb{N}$). -/
theorem integral_pow_two_mul_mul_arccos_odd (n b : ℕ) :
    ∫ x in (0 : ℝ)..1,
        x ^ (2 * n) * (Real.arccos x ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ)) =
      (4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) ^ 2 * ((2 * n).choose n : ℝ)) * oddTailHarmonic b n := by
  let g : ℝ → ℝ := fun u ↦
    u ^ (2 * n) * (Real.arccos u ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ))
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi / 2) (f := Real.cos) (f' := fun t ↦ -Real.sin t) (g := g)
    (fun t _ ↦ Real.hasDerivAt_cos t) (by fun_prop) (by fun_prop)
  rw [Real.cos_zero, Real.cos_pi_div_two, intervalIntegral.integral_symm (0 : ℝ) 1] at hsub
  have hlhs : ∫ x in (0 : ℝ)..1, g x =
      ∫ t in (0 : ℝ)..(Real.pi / 2),
        Real.cos t ^ (2 * n) * Real.sin t * (t ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ)) := by
    have hneg : ∫ x in (0 : ℝ)..1, g x =
        -∫ t in (0 : ℝ)..(Real.pi / 2), (g ∘ Real.cos) t * (-Real.sin t) := by linarith
    rw [hneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at ht
    dsimp only [Function.comp_apply, g]
    rw [Real.arccos_cos ht.1 (by linarith [ht.2, Real.pi_pos])]
    ring
  change ∫ x in (0 : ℝ)..1, g x = _
  rw [hlhs, integral_cos_pow_mul_sin_mul_pow_odd, cosOddMoment_eq_oddTailHarmonic]
  have h2n1_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hch_ne : ((2 * n).choose n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_eq_two_mul_choose n ▸ (Nat.centralBinom_pos n).ne')
  field_simp [h2n1_ne, hch_ne]

/-- Expanded `tsum` form of `integral_pow_two_mul_mul_arccos_odd` over strictly monotone tuples
satisfying $n < m_1 < \dots < m_b$. -/
theorem integral_pow_two_mul_mul_arccos_odd_eq_tsum (n b : ℕ) :
    ∫ x in (0 : ℝ)..1,
        x ^ (2 * n) * (Real.arccos x ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ)) =
      (4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) ^ 2 * ((2 * n).choose n : ℝ)) *
        ∑' m : {m : Fin b → ℕ // StrictMono m ∧ ∀ i, n < m i},
          ∏ i : Fin b, (1 : ℝ) / ((2 * (m.1 i : ℝ) + 1) ^ 2) := by
  rw [integral_pow_two_mul_mul_arccos_odd, oddTailHarmonic_eq_tsum_gt]

end ArccosEvenMoments

end Papers.arxiv_2201_09262
