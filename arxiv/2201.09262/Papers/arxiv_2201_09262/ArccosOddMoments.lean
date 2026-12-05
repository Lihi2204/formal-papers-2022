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
# Odd Moments of Arccosine and Even Tail Multiple Harmonic Sums

Formalization of the arccosine odd-moment lemma (`\label{Lemma_arccos_odd_moments}`) and its
supporting cosine even-moment evaluation (`\label{Equation_Inb}`, `\label{Equation_Inb_1}`,
`\label{Equation_Inb_2}`) from Section 3 (`\label{Section_Zagier_formula}`,
`main.tex` lines 291–344) of Li Lai, Cezar Lupu, and Derek Orr,
*Elementary proofs of Zagier's formula for multiple zeta values and its odd variant*
(`arXiv:2201.09262`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2201_09262` under standard Lean axioms:

- **Tail multiple harmonic sums**: `evenTailHarmonic`, `evenTailHarmonic_def`,
  `evenTailTupleEquiv`, `evenTailTupleEquiv_apply`, `evenTailTupleEquiv_symm_apply`,
  `summable_evenTailHarmonic`, `hasSum_evenTailHarmonic`, `summable_evenTailHarmonic_gt`,
  `evenTailHarmonic_eq_tsum_gt`, `evenTailHarmonic_eq_multipleHurwitzZeta`,
  `evenTailHarmonic_zero`, `evenTailHarmonic_zero_right`, `evenTailHarmonic_nonneg`,
  `evenTailHarmonic_pos`, `evenTailHarmonic_le_mzv_replicate_two`, `evenTailHarmonic_succ_sub`,
  `evenTailHarmonic_succ_sub_of_one_le`.
- **Cosine even moments and arccosine odd moments**: `cosEvenMoment`, `cosEvenMoment_def`,
  `intervalIntegrable_cosEvenMoment`, `cosEvenMoment_zero_zero`, `cosEvenMoment_zero_right`,
  `cosEvenMoment_zero_left`, `intervalIntegrable_cos_pow_mul_sin_mul_two_pow_odd`,
  `cosEvenMoment_step_one`, `cosEvenMoment_step_two`, `cosEvenMoment_recurrence`,
  `cosEvenMoment_eq_evenTailHarmonic`,
  `intervalIntegrable_pow_two_mul_sub_one_mul_two_arccos_odd`,
  `integral_pow_two_mul_sub_one_mul_two_arccos_odd`,
  `integral_pow_two_mul_sub_one_mul_two_arccos_odd_eq_tsum`.

## Source correspondence

`main.tex` (Section 3 `\label{Section_Zagier_formula}`,
lines 291–344):
- `\label{Lemma_arccos_odd_moments}` (lines 291–296):
  `integral_pow_two_mul_sub_one_mul_two_arccos_odd`,
  `integral_pow_two_mul_sub_one_mul_two_arccos_odd_eq_tsum`.
- Definition of $I_{n, b}$ and `\label{Equation_Inb}` (lines 305–311):
  `cosEvenMoment`, `cosEvenMoment_eq_evenTailHarmonic`.
- Boundary evaluations at $b = 0$ (Wallis' formula) and $n = 0$ (lines 311–312):
  `cosEvenMoment_zero_zero`, `cosEvenMoment_zero_right`, `cosEvenMoment_zero_left`.
- Integration-by-parts identities `\label{Equation_Inb_1}`, `\label{Equation_Inb_2}`, and
  two-parameter recurrence (lines 313–344): `cosEvenMoment_step_one`, `cosEvenMoment_step_two`,
  `cosEvenMoment_recurrence`, `evenTailHarmonic_succ_sub`,
  `evenTailHarmonic_succ_sub_of_one_le`.

-/

public section

namespace Papers.arxiv_2201_09262

open Filter Finset MeasureTheory MultipleZeta Set

/-! ### 1. Tail Multiple Harmonic Sums -/

section TailHarmonic

private def replicateTwoTupleEquiv (b : ℕ) :
    {u : Fin (List.replicate b 2).length → ℕ // StrictMono u} ≃
      {m : Fin b → ℕ // StrictMono m} where
  toFun u := ⟨fun i ↦ u.1 (i.cast List.length_replicate.symm), fun _ _ hij ↦ u.2 hij⟩
  invFun m := ⟨fun i ↦ m.1 (i.cast List.length_replicate), fun _ _ hij ↦ m.2 hij⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma prod_replicateTwoTupleEquiv (b : ℕ) (m : {m : Fin b → ℕ // StrictMono m}) :
    (∏ j : Fin (List.replicate b 2).length,
        (1 : ℝ) / ((((replicateTwoTupleEquiv b).symm m).1 j : ℝ) + 1) ^
          (List.replicate b 2)[j]) =
      ∏ i : Fin b, 1 / (((m.1 i : ℝ) + 1) ^ 2) := by
  rw [← (finCongr List.length_replicate).prod_comp
    (fun i : Fin b ↦ 1 / (((m.1 i : ℝ) + 1) ^ 2))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change 1 / (((m.1 (j.cast List.length_replicate) : ℝ) + 1) ^ (List.replicate b 2)[j]) =
    1 / (((m.1 ((finCongr List.length_replicate) j) : ℝ) + 1) ^ 2)
  simp

private lemma summable_mzv_replicate_two_tuple (b : ℕ) :
    Summable (fun m : {m : Fin b → ℕ // StrictMono m} ↦
      ∏ i : Fin b, 1 / (((m.1 i : ℝ) + 1) ^ 2)) := by
  have hadm1 : ∀ c ∈ List.replicate b 2, 1 ≤ c := fun c hc ↦ by
    rw [List.eq_of_mem_replicate hc]; omega
  have hadm2 : ∀ h : List.replicate b 2 ≠ [], 2 ≤ (List.replicate b 2).getLast h := by
    cases b <;> [exact fun h ↦ (h rfl).elim; exact fun _ ↦ by simp]
  exact ((replicateTwoTupleEquiv b).symm.summable_iff.mpr
    (summable_mzv hadm1 hadm2)).congr (prod_replicateTwoTupleEquiv b)

private lemma mzv_replicate_two_eq_tsum_tuple (b : ℕ) :
    mzv (List.replicate b 2) =
      ∑' m : {m : Fin b → ℕ // StrictMono m}, ∏ i : Fin b, 1 / (((m.1 i : ℝ) + 1) ^ 2) := by
  rw [mzv_eq_tsum, ← (replicateTwoTupleEquiv b).symm.tsum_eq]
  exact tsum_congr (prod_replicateTwoTupleEquiv b)

/-- The tail multiple harmonic sum $\sum_{n < m_1 < \dots < m_b} \prod_{i=1}^b m_i^{-2}$, modeled
over strictly monotone tuples $m : \mathrm{Fin}\,b \to \mathbb{N}$ via $m_i \mapsto m_i + n + 1$
(evaluating to $1$ when $b = 0$). -/
noncomputable def evenTailHarmonic (b n : ℕ) : ℝ :=
  ∑' m : {m : Fin b → ℕ // StrictMono m},
    ∏ i : Fin b, 1 / (((m.1 i : ℝ) + (n : ℝ) + 1) ^ 2)

/-- Explicit series definition of `evenTailHarmonic`. -/
theorem evenTailHarmonic_def (b n : ℕ) :
    evenTailHarmonic b n =
      ∑' m : {m : Fin b → ℕ // StrictMono m},
        ∏ i : Fin b, 1 / (((m.1 i : ℝ) + (n : ℝ) + 1) ^ 2) := by
  rfl

/-- Shift bijection between strictly monotone tuples $m : \mathrm{Fin}\,b \to \mathbb{N}$ and
strictly monotone tuples satisfying $n < m(i)$ for all $i$. -/
def evenTailTupleEquiv (b n : ℕ) :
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

/-- Evaluating `evenTailTupleEquiv` at coordinate $i$ shifts by $n + 1$. -/
@[simp, grind =]
theorem evenTailTupleEquiv_apply (b n : ℕ) (m : {m : Fin b → ℕ // StrictMono m}) (i : Fin b) :
    (evenTailTupleEquiv b n m).1 i = m.1 i + n + 1 := by
  rfl

/-- Evaluating the inverse of `evenTailTupleEquiv` at coordinate $i$ subtracts $n + 1$. -/
@[simp, grind =]
theorem evenTailTupleEquiv_symm_apply (b n : ℕ)
    (m : {m : Fin b → ℕ // StrictMono m ∧ ∀ i, n < m i}) (i : Fin b) :
    ((evenTailTupleEquiv b n).symm m).1 i = m.1 i - (n + 1) := by
  rfl

/-- Unconditional summability of the series defining `evenTailHarmonic b n`. -/
theorem summable_evenTailHarmonic (b n : ℕ) :
    Summable (fun m : {m : Fin b → ℕ // StrictMono m} ↦
      ∏ i : Fin b, 1 / (((m.1 i : ℝ) + (n : ℝ) + 1) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    (fun m ↦ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_)
    (summable_mzv_replicate_two_tuple b)
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) 2)

/-- `HasSum` characterization of the series defining `evenTailHarmonic b n`. -/
theorem hasSum_evenTailHarmonic (b n : ℕ) :
    HasSum (fun m : {m : Fin b → ℕ // StrictMono m} ↦
      ∏ i : Fin b, 1 / (((m.1 i : ℝ) + (n : ℝ) + 1) ^ 2)) (evenTailHarmonic b n) := by
  rw [evenTailHarmonic_def]
  exact (summable_evenTailHarmonic b n).hasSum

/-- Unconditional summability of $\sum_{n < m_1 < \dots < m_b} \prod_{i=1}^b m_i^{-2}$. -/
theorem summable_evenTailHarmonic_gt (b n : ℕ) :
    Summable (fun m : {m : Fin b → ℕ // StrictMono m ∧ ∀ i, n < m i} ↦
      ∏ i : Fin b, 1 / ((m.1 i : ℝ) ^ 2)) := by
  refine (evenTailTupleEquiv b n).summable_iff.mp
    ((summable_evenTailHarmonic b n).congr fun m ↦ Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [evenTailTupleEquiv_apply]; push_cast; rfl

/-- Equivalence of `evenTailHarmonic` with the `tsum` over strictly monotone tuples satisfying
$n < m(i)$ for all $i$. -/
theorem evenTailHarmonic_eq_tsum_gt (b n : ℕ) :
    evenTailHarmonic b n =
      ∑' m : {m : Fin b → ℕ // StrictMono m ∧ ∀ i, n < m i},
        ∏ i : Fin b, 1 / ((m.1 i : ℝ) ^ 2) := by
  rw [evenTailHarmonic_def, ← (evenTailTupleEquiv b n).tsum_eq]
  exact tsum_congr fun m ↦ Finset.prod_congr rfl fun i _ ↦ by
    rw [evenTailTupleEquiv_apply]; push_cast; rfl

/-- Identification of `evenTailHarmonic b n` with the ascending multiple Hurwitz zeta value
$\zeta(\{2\}^b; n, \dots, n)$. -/
theorem evenTailHarmonic_eq_multipleHurwitzZeta (b n : ℕ) :
    evenTailHarmonic b n =
      multipleHurwitzZeta (List.replicate b 2) (List.replicate b (n : ℝ)) := by
  rw [evenTailHarmonic_def, multipleHurwitzZeta_def, ← (replicateTwoTupleEquiv b).symm.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [← (finCongr List.length_replicate).prod_comp
    (fun i : Fin b ↦ 1 / (((m.1 i : ℝ) + (n : ℝ) + 1) ^ 2))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hlt : (j : ℕ) < (List.replicate b (n : ℝ)).length := by
    have hj := j.2; simp only [List.length_replicate] at hj ⊢; exact hj
  have hget : (List.replicate b (n : ℝ)).getD (j : ℕ) 0 = (n : ℝ) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_replicate]
  change 1 / (((m.1 ((finCongr List.length_replicate) j) : ℝ) + (n : ℝ) + 1) ^ 2) =
    1 / (((m.1 (j.cast List.length_replicate) : ℝ) + 1 +
      (List.replicate b (n : ℝ)).getD (j : ℕ) 0) ^ (List.replicate b 2)[j])
  rw [hget]; simp only [finCongr_apply, Fin.getElem_fin, List.getElem_replicate]; ring_nf

/-- At depth $b = 0$, `evenTailHarmonic 0 n` equals $1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem evenTailHarmonic_zero (n : ℕ) : evenTailHarmonic 0 n = 1 := by
  rw [evenTailHarmonic_eq_multipleHurwitzZeta, List.replicate_zero, multipleHurwitzZeta_nil]

/-- At lower bound $n = 0$, `evenTailHarmonic b 0` equals $\zeta(\{2\}^b)$. -/
theorem evenTailHarmonic_zero_right (b : ℕ) :
    evenTailHarmonic b 0 = mzv (List.replicate b 2) := by
  rw [evenTailHarmonic_def, mzv_replicate_two_eq_tsum_tuple]
  exact tsum_congr fun m ↦ Finset.prod_congr rfl fun i _ ↦ by simp

/-- Every tail multiple harmonic sum `evenTailHarmonic b n` is nonnegative. -/
theorem evenTailHarmonic_nonneg (b n : ℕ) : 0 ≤ evenTailHarmonic b n := by
  rw [evenTailHarmonic_def]
  exact tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- Every tail multiple harmonic sum `evenTailHarmonic b n` is strictly positive. -/
theorem evenTailHarmonic_pos (b n : ℕ) : 0 < evenTailHarmonic b n := by
  rw [evenTailHarmonic_def]
  let m₀ : {m : Fin b → ℕ // StrictMono m} := ⟨fun i ↦ i.1, fun _ _ h ↦ h⟩
  have hpos : (0 : ℝ) < ∏ i : Fin b, 1 / (((m₀.1 i : ℝ) + (n : ℝ) + 1) ^ 2) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  exact hpos.trans_le ((summable_evenTailHarmonic b n).le_tsum m₀ fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- Upper bound `evenTailHarmonic b n ≤ MultipleZeta.mzv (List.replicate b 2)`. -/
theorem evenTailHarmonic_le_mzv_replicate_two (b n : ℕ) :
    evenTailHarmonic b n ≤ mzv (List.replicate b 2) := by
  rw [evenTailHarmonic_def, mzv_replicate_two_eq_tsum_tuple]
  refine (summable_evenTailHarmonic b n).tsum_le_tsum
    (fun m ↦ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_)
    (summable_mzv_replicate_two_tuple b)
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) 2)

private def evenTailStepEquiv (b : ℕ) :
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
    dsimp only; split_ifs with h0
    · refine Subtype.ext (funext fun i ↦ Fin.cases (by simp [h0]) (fun j ↦ ?_) i)
      simp only [Fin.cons_succ]
      have : 0 < m.1 j.succ := h0 ▸ m.2 (Fin.succ_pos j)
      omega
    · refine Subtype.ext (funext fun i ↦ ?_); dsimp only
      have := lt_of_lt_of_le (Nat.pos_of_ne_zero h0) (m.2.monotone (Fin.zero_le i))
      omega

/-- First-index splitting recurrence for `evenTailHarmonic`. -/
theorem evenTailHarmonic_succ_sub (b n : ℕ) :
    evenTailHarmonic (b + 1) n - (1 / ((n + 1 : ℝ) ^ 2)) * evenTailHarmonic b (n + 1) =
      evenTailHarmonic (b + 1) (n + 1) := by
  let f : ({u : Fin b → ℕ // StrictMono u} ⊕ {v : Fin (b + 1) → ℕ // StrictMono v}) → ℝ :=
    fun s ↦ ∏ i : Fin (b + 1), 1 / ((((evenTailStepEquiv b s).1 i : ℝ) + (n : ℝ) + 1) ^ 2)
  have hinl_eq : (f ∘ Sum.inl) = fun u : {u : Fin b → ℕ // StrictMono u} ↦
      (1 / ((n + 1 : ℝ) ^ 2)) *
        ∏ j : Fin b, 1 / (((u.1 j : ℝ) + ((n + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    funext u; dsimp only [f, Function.comp_apply, evenTailStepEquiv, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]; congr 1
    · simp
    · exact Finset.prod_congr rfl fun j _ ↦ by
        simp only [Fin.cons_succ]; congr 2; push_cast; ring
  have hinr_eq : (f ∘ Sum.inr) = fun v : {v : Fin (b + 1) → ℕ // StrictMono v} ↦
      ∏ i : Fin (b + 1), 1 / (((v.1 i : ℝ) + ((n + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    funext v; dsimp only [f, Function.comp_apply, evenTailStepEquiv, Equiv.coe_fn_mk]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 2; push_cast; ring
  have hinl : Summable (f ∘ Sum.inl) :=
    hinl_eq ▸ (summable_evenTailHarmonic b (n + 1)).mul_left _
  have hinr : Summable (f ∘ Sum.inr) := hinr_eq ▸ summable_evenTailHarmonic (b + 1) (n + 1)
  have htot : evenTailHarmonic (b + 1) n =
      (1 / ((n + 1 : ℝ) ^ 2)) * evenTailHarmonic b (n + 1) +
        evenTailHarmonic (b + 1) (n + 1) := by
    rw [evenTailHarmonic_def, ← (evenTailStepEquiv b).tsum_eq]
    change (∑' s, f s) = _; rw [hinl.tsum_sum hinr]
    change (∑' u, (f ∘ Sum.inl) u) + (∑' v, (f ∘ Sum.inr) v) = _
    rw [hinl_eq, hinr_eq, tsum_mul_left, ← evenTailHarmonic_def, ← evenTailHarmonic_def]
  linarith

/-- Shifted form of the `evenTailHarmonic` step recurrence for $n \ge 1$. -/
theorem evenTailHarmonic_succ_sub_of_one_le (b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    evenTailHarmonic (b + 1) (n - 1) - (1 / ((n : ℝ) ^ 2)) * evenTailHarmonic b n =
      evenTailHarmonic (b + 1) n := by
  have h := evenTailHarmonic_succ_sub b (n - 1)
  rwa [Nat.sub_add_cancel hn,
    show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast Nat.sub_add_cancel hn] at h

end TailHarmonic

/-! ### 2. Cosine Even Moments and Arccosine Odd Moments -/

section ArccosOddMoments

/-- The cosine-polynomial moment
$I_{n, b} := \int_0^{\pi / 2} \cos^{2n}(x) \frac{(2x)^{2b}}{(2b)!}\,dx$. -/
noncomputable def cosEvenMoment (n b : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ (2 * n) * ((2 * x) ^ (2 * b) / (2 * b).factorial)

/-- Explicit integral definition of `cosEvenMoment`. -/
theorem cosEvenMoment_def (n b : ℕ) :
    cosEvenMoment n b =
      ∫ x in (0 : ℝ)..(Real.pi / 2),
        Real.cos x ^ (2 * n) * ((2 * x) ^ (2 * b) / (2 * b).factorial) := by
  rfl

/-- Interval integrability of the `cosEvenMoment n b` integrand on $[0, \pi / 2]$. -/
theorem intervalIntegrable_cosEvenMoment (n b : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ Real.cos x ^ (2 * n) * ((2 * x) ^ (2 * b) / (2 * b).factorial))
      MeasureTheory.volume 0 (Real.pi / 2) :=
  (by fun_prop : Continuous fun x : ℝ ↦
    Real.cos x ^ (2 * n) * ((2 * x) ^ (2 * b) / (2 * b).factorial)).intervalIntegrable _ _

/-- Base evaluation $I_{0, 0} = \pi / 2$. -/
@[simp, grind =]
theorem cosEvenMoment_zero_zero : cosEvenMoment 0 0 = Real.pi / 2 := by
  simp [cosEvenMoment_def]

private lemma hasDerivAt_two_mul_pow_div_factorial (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (2 * t) ^ (k + 1) / (k + 1).factorial)
      (2 * (2 * x) ^ k / k.factorial) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  refine ((hd.pow (k + 1)).div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
  rw [Nat.factorial_succ]
  have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  push_cast; field_simp [hk_ne, hfac_ne]

private lemma hasDerivAt_cos_pow_succ (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos t ^ (k + 1))
      (-((k + 1 : ℕ) : ℝ) * Real.cos x ^ k * Real.sin x) x :=
  ((Real.hasDerivAt_cos x).pow (k + 1)).congr_deriv (by simp only [Nat.add_sub_cancel]; ring)

/-- Wallis evaluation $I_{n, 0} = \binom{2n}{n} 4^{-n} (\pi / 2)$ for all $n \in \mathbb{N}$. -/
theorem cosEvenMoment_zero_right (n : ℕ) :
    cosEvenMoment n 0 = ((2 * n).choose n : ℝ) / (4 : ℝ) ^ n * (Real.pi / 2) := by
  have hcongr : ∀ m : ℕ,
      cosEvenMoment m 0 = ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ (2 * m) :=
    fun m ↦ by simp [cosEvenMoment_def]
  induction n with
  | zero => simp [cosEvenMoment_zero_zero]
  | succ n ih =>
    rw [hcongr (n + 1), show 2 * (n + 1) = 2 * n + 2 by omega, integral_cos_pow,
      Real.cos_pi_div_two, Real.sin_zero, zero_pow (by omega : 2 * n + 1 ≠ 0), zero_mul,
      mul_zero, sub_zero, zero_div, zero_add, ← hcongr n, ih]
    have hrec := Real.centralBinomHalf_succ n
    rw [Real.centralBinomHalf_def, Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose,
      Nat.centralBinom_eq_two_mul_choose] at hrec
    push_cast at hrec ⊢; linear_combination (Real.pi / 2) * hrec.symm

/-- Polynomial evaluation $I_{0, b} = (\pi / 2)\,\zeta(\{2\}^b)$ for all $b \in \mathbb{N}$. -/
theorem cosEvenMoment_zero_left (b : ℕ) :
    cosEvenMoment 0 b = (Real.pi / 2) * mzv (List.replicate b 2) := by
  rw [cosEvenMoment_def, mzv_replicate_two]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ((2 * t) ^ (2 * b + 1) / (2 * b + 1).factorial))
        (Real.cos x ^ (2 * 0) * ((2 * x) ^ (2 * b) / (2 * b).factorial)) x := fun x _ ↦ by
    refine ((hasDerivAt_two_mul_pow_div_factorial (2 * b) x).const_mul
      (1 / 2 : ℝ)).congr_deriv ?_
    simp only [mul_zero, pow_zero, one_mul]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_cosEvenMoment 0 b)]
  simp only [mul_zero, zero_pow (by omega : 2 * b + 1 ≠ 0), zero_div, sub_zero,
    show 2 * (Real.pi / 2) = Real.pi by ring, pow_succ Real.pi (2 * b)]; ring

/-- Interval integrability on $[0, \pi / 2]$ of
$x \mapsto \cos^{2n-1}(x) \sin(x) \cdot 2 (2x)^{2b-1} / (2b - 1)!$. -/
theorem intervalIntegrable_cos_pow_mul_sin_mul_two_pow_odd (n b : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ Real.cos x ^ (2 * n - 1) * Real.sin x *
        (2 * (2 * x) ^ (2 * b - 1) / (2 * b - 1).factorial))
      MeasureTheory.volume 0 (Real.pi / 2) :=
  (by fun_prop : Continuous fun x : ℝ ↦ Real.cos x ^ (2 * n - 1) * Real.sin x *
    (2 * (2 * x) ^ (2 * b - 1) / (2 * b - 1).factorial)).intervalIntegrable _ _

/-- First integration-by-parts identity for `cosEvenMoment` ($n, b \ge 1$). -/
theorem cosEvenMoment_step_one {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) :
    cosEvenMoment n b =
      (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) * cosEvenMoment (n - 1) b -
        1 / (2 * (n : ℝ)) *
          ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ (2 * n - 1) * Real.sin x *
            (2 * (2 * x) ^ (2 * b - 1) / (2 * b - 1).factorial) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb
  simp only [Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show 2 * (c + 1) - 1 = 2 * c + 1 by omega]
  let P : ℝ → ℝ := fun t ↦
    (Real.cos t ^ (2 * m + 1) * Real.sin t) * ((2 * t) ^ (2 * c + 2) / (2 * c + 2).factorial)
  let dP : ℝ → ℝ := fun t ↦
    ((2 * (m + 1) : ℕ) : ℝ) *
        (Real.cos t ^ (2 * (m + 1)) * ((2 * t) ^ (2 * (c + 1)) / (2 * (c + 1)).factorial)) -
      ((2 * m + 1 : ℕ) : ℝ) *
        (Real.cos t ^ (2 * m) * ((2 * t) ^ (2 * (c + 1)) / (2 * (c + 1)).factorial)) +
      Real.cos t ^ (2 * m + 1) * Real.sin t *
        (2 * (2 * t) ^ (2 * c + 1) / (2 * c + 1).factorial)
  have hdP : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt P (dP x) x := fun x _ ↦ by
    have htrig : HasDerivAt (fun t : ℝ ↦ Real.cos t ^ (2 * m + 1) * Real.sin t)
        (((2 * (m + 1) : ℕ) : ℝ) * Real.cos x ^ (2 * (m + 1)) -
          ((2 * m + 1 : ℕ) : ℝ) * Real.cos x ^ (2 * m)) x := by
      refine ((hasDerivAt_cos_pow_succ (2 * m) x).mul (Real.hasDerivAt_sin x)).congr_deriv ?_
      have hsc := Real.sin_sq_add_cos_sq x
      rw [show 2 * (m + 1) = (2 * m) + 2 by omega, pow_add]; push_cast
      linear_combination -((2 * (m : ℝ) + 1) * Real.cos x ^ (2 * m)) * hsc
    refine (htrig.mul (hasDerivAt_two_mul_pow_div_factorial (2 * c + 1) x)).congr_deriv ?_
    dsimp only [dP]; rw [show 2 * (c + 1) = 2 * c + 2 by omega]; ring
  have hint1 := (intervalIntegrable_cosEvenMoment (m + 1) (c + 1)).const_mul
    ((2 * (m + 1) : ℕ) : ℝ)
  have hint2 := (intervalIntegrable_cosEvenMoment m (c + 1)).const_mul ((2 * m + 1 : ℕ) : ℝ)
  have hint3 := intervalIntegrable_cos_pow_mul_sin_mul_two_pow_odd (m + 1) (c + 1)
  simp only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show 2 * (c + 1) - 1 = 2 * c + 1 by omega] at hint3
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdP ((hint1.sub hint2).add hint3)
  have hP_end : P (Real.pi / 2) - P 0 = 0 := by
    simp [P, Real.cos_pi_div_two, zero_pow (by omega : 2 * m + 1 ≠ 0)]
  rw [hP_end, intervalIntegral.integral_add (hint1.sub hint2) hint3,
    intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← cosEvenMoment_def, ← cosEvenMoment_def] at hftc
  set J := ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ (2 * m + 1) * Real.sin x *
    (2 * (2 * x) ^ (2 * c + 1) / (2 * c + 1).factorial)
  have h2m2_ne : (2 * ((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  push_cast at hftc ⊢; field_simp [h2m2_ne]; linarith

/-- Second integration-by-parts identity for `cosEvenMoment` ($n, b \ge 1$). -/
theorem cosEvenMoment_step_two {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) :
    (∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ (2 * n - 1) * Real.sin x *
        (2 * (2 * x) ^ (2 * b - 1) / (2 * b - 1).factorial)) =
      2 / (n : ℝ) * cosEvenMoment n (b - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb
  simp only [Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show 2 * (c + 1) - 1 = 2 * c + 1 by omega]
  let Q : ℝ → ℝ := fun t ↦
    Real.cos t ^ (2 * (m + 1)) * ((2 * t) ^ (2 * c + 1) / (2 * c + 1).factorial)
  let dQ : ℝ → ℝ := fun t ↦
    2 * (Real.cos t ^ (2 * (m + 1)) * ((2 * t) ^ (2 * c) / (2 * c).factorial)) -
      ((m + 1 : ℕ) : ℝ) * (Real.cos t ^ (2 * m + 1) * Real.sin t *
        (2 * (2 * t) ^ (2 * c + 1) / (2 * c + 1).factorial))
  have hdQ : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt Q (dQ x) x := fun x _ ↦ by
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos t ^ (2 * (m + 1)))
        (-((2 * m + 2 : ℕ) : ℝ) * Real.cos x ^ (2 * m + 1) * Real.sin x) x := by
      simpa only [show 2 * (m + 1) = (2 * m + 1) + 1 by omega] using
        hasDerivAt_cos_pow_succ (2 * m + 1) x
    refine (hcos.mul (hasDerivAt_two_mul_pow_div_factorial (2 * c) x)).congr_deriv ?_
    dsimp only [dQ]; push_cast; ring
  have hint1 := (intervalIntegrable_cosEvenMoment (m + 1) c).const_mul 2
  have hint2 := (intervalIntegrable_cos_pow_mul_sin_mul_two_pow_odd (m + 1) (c + 1)).const_mul
    ((m + 1 : ℕ) : ℝ)
  simp only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show 2 * (c + 1) - 1 = 2 * c + 1 by omega] at hint2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdQ (hint1.sub hint2)
  have hQ_end : Q (Real.pi / 2) - Q 0 = 0 := by
    simp [Q, Real.cos_pi_div_two, zero_pow (by omega : 2 * (m + 1) ≠ 0),
      zero_pow (by omega : 2 * c + 1 ≠ 0)]
  rw [hQ_end, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← cosEvenMoment_def] at hftc
  set J := ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ (2 * m + 1) * Real.sin x *
    (2 * (2 * x) ^ (2 * c + 1) / (2 * c + 1).factorial)
  have hm1_ne : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [hm1_ne]; linarith

/-- Combined two-parameter recurrence
$I_{n, b} = \frac{2n - 1}{2n} I_{n - 1, b} - \frac{1}{n^2} I_{n, b - 1}$ for $n, b \ge 1$. -/
theorem cosEvenMoment_recurrence {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) :
    cosEvenMoment n b =
      (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) * cosEvenMoment (n - 1) b -
        1 / (n : ℝ) ^ 2 * cosEvenMoment n (b - 1) := by
  rw [cosEvenMoment_step_one hn hb, cosEvenMoment_step_two hn hb]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

/-- Exact evaluation
$I_{n, b} = \frac{\binom{2n}{n}}{4^n} \frac{\pi}{2}\,\mathrm{evenTailHarmonic}\,b\,n$
for all $n, b \in \mathbb{N}$. -/
theorem cosEvenMoment_eq_evenTailHarmonic (n b : ℕ) :
    cosEvenMoment n b =
      ((2 * n).choose n : ℝ) / (4 : ℝ) ^ n * (Real.pi / 2) * evenTailHarmonic b n := by
  induction n generalizing b with
  | zero => rw [cosEvenMoment_zero_left, evenTailHarmonic_zero_right]; simp
  | succ n ih_n =>
    induction b with
    | zero => rw [cosEvenMoment_zero_right, evenTailHarmonic_zero, mul_one]
    | succ b ih_b =>
      rw [cosEvenMoment_recurrence (Nat.succ_pos n) (Nat.succ_pos b)]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [ih_n (b + 1), ih_b]
      have hrec := Real.centralBinomHalf_succ n
      rw [Real.centralBinomHalf_def, Real.centralBinomHalf_def,
        Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hrec
      have hratio : (2 * ((n + 1 : ℕ) : ℝ) - 1) / (2 * ((n + 1 : ℕ) : ℝ)) *
          (((2 * n).choose n : ℝ) / (4 : ℝ) ^ n) =
          ((2 * (n + 1)).choose (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1) := by
        push_cast at hrec ⊢
        rw [show 2 * ((n : ℝ) + 1) - 1 = 2 * (n : ℝ) + 1 by ring, hrec]
      have htail := evenTailHarmonic_succ_sub b n
      calc
        (2 * ((n + 1 : ℕ) : ℝ) - 1) / (2 * ((n + 1 : ℕ) : ℝ)) *
            (((2 * n).choose n : ℝ) / (4 : ℝ) ^ n * (Real.pi / 2) *
              evenTailHarmonic (b + 1) n) -
          1 / ((n + 1 : ℕ) : ℝ) ^ 2 *
            (((2 * (n + 1)).choose (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1) * (Real.pi / 2) *
              evenTailHarmonic b (n + 1))
          = ((2 * (n + 1)).choose (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1) * (Real.pi / 2) *
              (evenTailHarmonic (b + 1) n -
                (1 / ((n : ℝ) + 1) ^ 2) * evenTailHarmonic b (n + 1)) := by
            push_cast at hratio ⊢
            linear_combination (Real.pi / 2) * evenTailHarmonic (b + 1) n * hratio
        _ = ((2 * (n + 1)).choose (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1) * (Real.pi / 2) *
              evenTailHarmonic (b + 1) (n + 1) := by rw [htail]

/-- Interval integrability on $[0, 1]$ of
$x \mapsto x^{2n - 1} (2 \arccos x)^{2b + 1} / (2b + 1)!$. -/
theorem intervalIntegrable_pow_two_mul_sub_one_mul_two_arccos_odd (n b : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ (2 * n - 1) * ((2 * Real.arccos x) ^ (2 * b + 1) / (2 * b + 1).factorial))
      MeasureTheory.volume 0 1 :=
  (by fun_prop : Continuous fun x : ℝ ↦ x ^ (2 * n - 1) *
    ((2 * Real.arccos x) ^ (2 * b + 1) / (2 * b + 1).factorial)).intervalIntegrable _ _

/-- Odd moments of $\arccos x$ on $[0, 1]$ in terms of central binomial coefficients and
`evenTailHarmonic` ($n \ge 1, b \ge 0$). -/
theorem integral_pow_two_mul_sub_one_mul_two_arccos_odd {n : ℕ} (hn : 1 ≤ n) (b : ℕ) :
    ∫ x in (0 : ℝ)..1,
        x ^ (2 * n - 1) * ((2 * Real.arccos x) ^ (2 * b + 1) / (2 * b + 1).factorial) =
      ((2 * n).choose n : ℝ) / ((n : ℝ) * (4 : ℝ) ^ n) * (Real.pi / 2) *
        evenTailHarmonic b n := by
  let g : ℝ → ℝ := fun u ↦
    u ^ (2 * n - 1) * ((2 * Real.arccos u) ^ (2 * b + 1) / (2 * b + 1).factorial)
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi / 2) (f := Real.cos) (f' := fun t ↦ -Real.sin t) (g := g)
    (fun t _ ↦ Real.hasDerivAt_cos t) (by fun_prop) (by fun_prop)
  rw [Real.cos_zero, Real.cos_pi_div_two, intervalIntegral.integral_symm (0 : ℝ) 1] at hsub
  have hlhs : ∫ x in (0 : ℝ)..1, g x =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t ^ (2 * n - 1) * Real.sin t *
        (2 * (2 * t) ^ (2 * b + 1) / (2 * b + 1).factorial) := by
    have hneg : ∫ x in (0 : ℝ)..1, g x =
        -∫ t in (0 : ℝ)..(Real.pi / 2), (g ∘ Real.cos) t * (-Real.sin t) := by linarith
    rw [hneg, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at ht
    dsimp only [Function.comp_apply, g]
    rw [Real.arccos_cos ht.1 (by linarith [ht.2, Real.pi_pos])]; ring
  have hstep2 := cosEvenMoment_step_two hn (Nat.succ_pos b)
  simp only [show 2 * (b + 1) - 1 = 2 * b + 1 by omega] at hstep2
  change ∫ x in (0 : ℝ)..1, g x = _
  rw [hlhs, hstep2]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [cosEvenMoment_eq_evenTailHarmonic]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h4_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hn_ne, h4_ne]

/-- Expanded `tsum` form of `integral_pow_two_mul_sub_one_mul_two_arccos_odd` over strictly
monotone tuples satisfying $n < m_1 < \dots < m_b$. -/
theorem integral_pow_two_mul_sub_one_mul_two_arccos_odd_eq_tsum {n : ℕ} (hn : 1 ≤ n) (b : ℕ) :
    ∫ x in (0 : ℝ)..1,
        x ^ (2 * n - 1) * ((2 * Real.arccos x) ^ (2 * b + 1) / (2 * b + 1).factorial) =
      ((2 * n).choose n : ℝ) / ((n : ℝ) * (4 : ℝ) ^ n) * (Real.pi / 2) *
        ∑' m : {m : Fin b → ℕ // StrictMono m ∧ ∀ i, n < m i},
          ∏ i : Fin b, 1 / ((m.1 i : ℝ) ^ 2) := by
  rw [integral_pow_two_mul_sub_one_mul_two_arccos_odd hn b, evenTailHarmonic_eq_tsum_gt]

end ArccosOddMoments

end Papers.arxiv_2201_09262
