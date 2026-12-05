module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Noah Kravitz, "Cats in cubes",
   arXiv:2211.14887v1, https://arxiv.org/abs/2211.14887v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_14887.Defs
public import Papers.arxiv_2211_14887.PatchellSpiro
public import Papers.arxiv_2211_14887.Spectral

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral cut bounds and the maximum number of `CAT`s in discrete tori

Binary-cut spectral bounds on `(i : Fin d) → ZMod (n i)`, the corrected quadratic-form pair
expansion at `main.tex:163` (with an explicit counterexample to the literal factor-of-2 display
and Equation (1)), Lemma 2, and Theorem 1 (both asymmetric and symmetric discrete tori,
together with `zmodStepVectors` corollaries for `3 ≤ n`).

## Main declarations

- `Papers.arxiv_2211_14887.quadForm_predicate_eq`, `countSetPair_le`, `countSetPair_eq_iff`,
  `countSetPair_disjoint_le`, `countSetPair_disjoint_eq_iff`: general binary-cut spectral bounds.
- `Papers.arxiv_2211_14887.quadForm_letter_eq_pairCounts`, `main_tex_line163_counterexample`,
  `quadForm_letter_eq_quadratic_form`: exact `main.tex:163` pair expansion and Equation (1).
- `Papers.arxiv_2211_14887.lem_eigenval_asymm`, `lem_eigenval_asymm_eq_iff`,
  `lem_eigenval_symm`, `lem_eigenval_symm_eq_iff`, `lem_eigenval_zmod`: Lemma 2.
- `Papers.arxiv_2211_14887.two_mul_countCat_le_pair`, `thm_multi_asymm_le`,
  `thm_multi_asymm_eq_iff`, `thm_multi_le`, `thm_multi_eq_iff`, `thm_multi_zmod`:
  Theorem 1 and equality characterization.

## Source correspondence

Formalizes `main.tex` (Theorem 1, lines 121--126, and
Section 2, lines 153--201), proved under standard Lean axioms.

## Quadratic-form pair expansion at `main.tex:163`

At `main.tex:163`, the display omits the distinction between ordered monochromatic pairs (`AA`,
`CC`, `TT`) and ordered bichromatic pairs (`CT`, `AC`, `AT`), writing an overall factor `2`.
`quadForm_letter_eq_pairCounts` proves the exact identity and `main_tex_line163_counterexample`
exhibits a counterexample to the literal `main.tex:163` formula.
-/

public section

namespace Papers.arxiv_2211_14887

/-! ### General binary-cut spectral bounds -/

private lemma card_univ_torus {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)] :
    (Finset.univ : Finset ((i : Fin d) → ZMod (n i))).card = ∏ i, n i := by
  rw [Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]

private lemma zpow_sub_one_of_pos {d : ℕ} (hd : 1 ≤ d) :
    (3 : ℝ) ^ ((d : ℤ) - 1) = (3 : ℝ) ^ (d - 1) := by
  rw [show (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) by omega, zpow_natCast]

private lemma prod_natCast_pos {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)] :
    (0 : ℝ) < ∏ i, (n i : ℝ) :=
  Finset.prod_pos fun i _ ↦ Nat.cast_pos.2 (NeZero.pos (n i))

private lemma val_add_one_mod_two {m : ℕ} [NeZero m] (hm : Even m) (a : ZMod m) :
    (a + 1).val % 2 = (a.val + 1) % 2 := by
  obtain ⟨k, hk⟩ := hm; simpa using val_add_natCast_mod_of_dvd ⟨k, by omega⟩ a 1

private lemma mod2_sub_val_eq_zero_iff {m : ℕ} [NeZero m] (hm : 2 ∣ m) (a : ZMod m)
    (ε : ZMod 2) :
    ZMod.castHom hm (ZMod 2) (a - (ε.val : ZMod m)) = 0 ↔ a.val % 2 = ε.val := by
  rw [castHom_eq_zero_iff_mod]
  have hadd := val_add_natCast_mod_of_dvd hm (a - (ε.val : ZMod m)) ε.val
  rw [sub_add_cancel] at hadd; have hε := ZMod.val_lt ε; rw [hadd, Nat.add_mod]; omega

private lemma countSetPair_dim_zero {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)] {α : Type*}
    (L : ((i : Fin d) → ZMod (n i)) → α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hd : d = 0) : countSetPair L P Q = 0 := by
  rw [countSetPair_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have hcard : stepVectors d = ∅ := by rw [← Finset.card_eq_zero, card_stepVectors, hd]; simp
  intro p hp; rw [Finset.mem_product, hcard] at hp; exact absurd hp.2 (Finset.notMem_empty _)

private lemma three_pow_sub_one_mul {d : ℕ} (hd : 1 ≤ d) (p : ℝ) :
    ((3 ^ d - 1 : ℕ) : ℝ) * p = 3 * ((3 : ℝ) ^ ((d : ℤ) - 1) * p) - p := by
  have hpow : ((3 ^ d - 1 : ℕ) : ℝ) = (3 : ℝ) ^ d - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
  have h3 : (3 : ℝ) ^ d = 3 * (3 : ℝ) ^ ((d : ℤ) - 1) := by
    rw [zpow_sub_one_of_pos hd, show (3 : ℝ) ^ d = (3 : ℝ) ^ ((d - 1) + 1) by congr 1; omega,
      pow_succ']
  rw [hpow, sub_mul, one_mul, h3]; ring

/-- Quadratic form of the `{-1, 1}` indicator `f` of a predicate `P ∘ L` against `stepMatrix`. -/
theorem quadForm_predicate_eq {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)] {α : Type*}
    (L : ((i : Fin d) → ZMod (n i)) → α) (P : α → Prop) [DecidablePred P] :
    let f : ((i : Fin d) → ZMod (n i)) → ℝ := fun x ↦ if P (L x) then 1 else -1
    (∑ x, ∑ z, f x * (stepMatrix n x z).re * f z) =
      ((3 ^ d - 1 : ℕ) : ℝ) * (∏ i, (n i : ℝ)) -
        4 * (countSetPair L P (fun a ↦ ¬ P a) : ℝ) := by
  intro f; rw [quadForm_eq_sum_stepVectors]
  let U := (Finset.univ : Finset ((i : Fin d) → ZMod (n i))) ×ˢ stepVectors d
  have hterm (x : (i : Fin d) → ZMod (n i)) (v : Fin d → ℤ) :
      f x * f (x + castStep n v) =
        (1 : ℝ) - (if P (L x) ∧ ¬ P (L (x + castStep n v)) then 2 else 0) -
          (if ¬ P (L x) ∧ P (L (x + castStep n v)) then 2 else 0) := by
    dsimp [f]
    by_cases h1 : P (L x) <;> by_cases h2 : P (L (x + castStep n v)) <;>
      simp [h1, h2] <;> norm_num
  have hprod : ∑ x, ∑ v ∈ stepVectors d, f x * f (x + castStep n v) =
      ∑ p ∈ U, f p.1 * f (p.1 + castStep n p.2) := by
    dsimp only [U]; rw [← Finset.sum_product']
  have hc1 : (U.filter fun p ↦ P (L p.1) ∧ ¬ P (L (p.1 + castStep n p.2))).card =
      countSetPair L P (fun a ↦ ¬ P a) := by rw [countSetPair_def]
  have hc2 : (U.filter fun p ↦ ¬ P (L p.1) ∧ P (L (p.1 + castStep n p.2))).card =
      countSetPair L (fun a ↦ ¬ P a) P := by rw [countSetPair_def]
  rw [hprod, Finset.sum_congr rfl fun p _ ↦ hterm p.1 p.2]
  simp_rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hc1, hc2, countSetPair_comm L (fun a ↦ ¬ P a) P]
  dsimp only [U]; rw [Finset.card_product, card_univ_torus, card_stepVectors]
  push_cast; ring

/-- Spectral upper bound on the number of edges crossing a binary vertex partition `P ∘ L`. -/
theorem countSetPair_le {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)] {α : Type*}
    (L : ((i : Fin d) → ZMod (n i)) → α) (P : α → Prop) [DecidablePred P] :
    (countSetPair L P (fun a ↦ ¬ P a) : ℝ) ≤ (3 : ℝ) ^ ((d : ℤ) - 1) * ∏ i, (n i : ℝ) := by
  by_cases hd : d = 0
  · rw [countSetPair_dim_zero L _ _ hd, Nat.cast_zero]; positivity
  · have hquad := quadForm_predicate_eq L P; dsimp only at hquad
    have hge := quadForm_ge n (fun x ↦ if P (L x) then (1 : ℝ) else -1) fun x ↦ by
      split_ifs <;> simp
    rw [three_pow_sub_one_mul (Nat.one_le_iff_ne_zero.2 hd)] at hquad; linarith

/-- Equality characterization for `countSetPair_le`. -/
theorem countSetPair_eq_iff {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)] {α : Type*}
    (L : ((i : Fin d) → ZMod (n i)) → α) (P : α → Prop) [DecidablePred P] :
    (countSetPair L P (fun a ↦ ¬ P a) : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) * ∏ i, (n i : ℝ) ↔
      ∃ (r : Fin d) (ε : ZMod 2), Even (n r) ∧ ∀ x, P (L x) ↔ (x r).val % 2 = ε.val := by
  by_cases hd : d = 0
  · rw [countSetPair_dim_zero L _ _ hd, Nat.cast_zero]
    have hpos : (0 : ℝ) < (3 : ℝ) ^ ((d : ℤ) - 1) * ∏ i, (n i : ℝ) := by
      have := prod_natCast_pos n; positivity
    subst hd; simp
  · let f : ((i : Fin d) → ZMod (n i)) → ℝ := fun x ↦ if P (L x) then 1 else -1
    have hf : ∀ x, f x = 1 ∨ f x = -1 := fun x ↦ by dsimp [f]; split_ifs <;> simp
    have hquad := quadForm_predicate_eq L P; dsimp only at hquad
    rw [three_pow_sub_one_mul (Nat.one_le_iff_ne_zero.2 hd)] at hquad
    have hiff : (countSetPair L P (fun a ↦ ¬ P a) : ℝ) =
          (3 : ℝ) ^ ((d : ℤ) - 1) * ∏ i, (n i : ℝ) ↔
        (∑ x, ∑ z, f x * (stepMatrix n x z).re * f z) =
          -((1 + (3 : ℝ) ^ ((d : ℤ) - 1)) * ∏ i, (n i : ℝ)) := by
      constructor <;> intro h <;> linarith
    rw [hiff, quadForm_eq_iff n f hf]
    refine exists_congr fun r ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
    refine forall_congr' fun x ↦ iff_congr ?_ Iff.rfl
    dsimp [f]; split_ifs with hp <;> simp [hp]; norm_num

/-- Spectral upper bound for `countSetPair L P Q` when `P` and `Q` are disjoint. -/
theorem countSetPair_disjoint_le {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)] {α : Type*}
    (L : ((i : Fin d) → ZMod (n i)) → α) {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hdisj : ∀ a, ¬ (P a ∧ Q a)) :
    (countSetPair L P Q : ℝ) ≤ (3 : ℝ) ^ ((d : ℤ) - 1) * ∏ i, (n i : ℝ) := by
  have hle : countSetPair L P Q ≤ countSetPair L P (fun a ↦ ¬ P a) := by
    rw [countSetPair_def, countSetPair_def]
    refine Finset.card_le_card fun p hp ↦ ?_
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, fun hP ↦ hdisj _ ⟨hP, hp.2.2⟩⟩
  exact le_trans (Nat.cast_le.2 hle) (countSetPair_le L P)

/-- Equality characterization for `countSetPair_disjoint_le`. -/
theorem countSetPair_disjoint_eq_iff {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)] {α : Type*}
    (L : ((i : Fin d) → ZMod (n i)) → α) {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hdisj : ∀ a, ¬ (P a ∧ Q a)) :
    (countSetPair L P Q : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) * ∏ i, (n i : ℝ) ↔
      ∃ (r : Fin d) (ε : ZMod 2), Even (n r) ∧
        (∀ x, P (L x) ↔ (x r).val % 2 = ε.val) ∧
        (∀ x, (x r).val % 2 ≠ ε.val → Q (L x)) := by
  let U := (Finset.univ : Finset ((i : Fin d) → ZMod (n i))) ×ˢ stepVectors d
  let S_Q := U.filter fun p ↦ P (L p.1) ∧ Q (L (p.1 + castStep n p.2))
  let S_notP := U.filter fun p ↦ P (L p.1) ∧ ¬ P (L (p.1 + castStep n p.2))
  have hsub : S_Q ⊆ S_notP := fun p hp ↦ by
    simp only [S_Q, S_notP, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, fun hP ↦ hdisj _ ⟨hP, hp.2.2⟩⟩
  have hSQ_card : S_Q.card = countSetPair L P Q := by rw [countSetPair_def]
  have hSnotP_card : S_notP.card = countSetPair L P (fun a ↦ ¬ P a) := by rw [countSetPair_def]
  constructor
  · intro heq
    have hcut_eq : (countSetPair L P (fun a ↦ ¬ P a) : ℝ) =
        (3 : ℝ) ^ ((d : ℤ) - 1) * ∏ i, (n i : ℝ) :=
      le_antisymm (countSetPair_le L P) (by
        have hle := Nat.cast_le (α := ℝ).2 (Finset.card_le_card hsub)
        rw [hSQ_card, hSnotP_card, heq] at hle; exact hle)
    obtain ⟨r, ε, hr_even, hP⟩ := (countSetPair_eq_iff L P).1 hcut_eq
    have hS_eq : S_Q = S_notP := Finset.eq_of_subset_of_card_le hsub (by
      exact_mod_cast (show (S_notP.card : ℝ) ≤ (S_Q.card : ℝ) by
        rw [hSQ_card, hSnotP_card]; linarith))
    refine ⟨r, ε, hr_even, hP, fun z hz ↦ ?_⟩
    let x := Function.update z r (z r + 1)
    let v : Fin d → ℤ := Function.update 0 r (-1)
    have hv : v ∈ stepVectors d := by
      rw [mem_stepVectors]
      refine ⟨fun i ↦ by by_cases hi : i = r <;> simp [v, hi],
        fun h0 ↦ by simpa [v] using congrFun h0 r⟩
    have hxz : x + castStep n v = z := by
      ext i; rcases eq_or_ne i r with rfl | hi <;>
        [simp [x, v, castStep_apply]; simp [x, v, hi, castStep_apply]]
    have hPx : P (L x) := by
      rw [hP, show (x r).val % 2 = (z r + 1).val % 2 by simp [x], val_add_one_mod_two hr_even]
      have hε := ZMod.val_lt ε; have hz2 : (z r).val % 2 < 2 := Nat.mod_lt _ (by decide); omega
    have hmem : (x, v) ∈ S_notP := Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, hv⟩, hPx, by rwa [hxz, hP]⟩
    rw [← hS_eq, Finset.mem_filter] at hmem; exact hxz ▸ hmem.2.2
  · rintro ⟨r, ε, hr_even, hP, hQ⟩
    have hS_eq : S_Q = S_notP := Finset.Subset.antisymm hsub fun p hp ↦ by
      simp only [S_Q, S_notP, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1, hQ _ (mt (hP _).2 hp.2.2)⟩
    have hcard : countSetPair L P Q = countSetPair L P (fun a ↦ ¬ P a) := by
      rw [← hSQ_card, ← hSnotP_card, hS_eq]
    rw [hcard]; exact (countSetPair_eq_iff L P).2 ⟨r, ε, hr_even, hP⟩

/-! ### Quadratic-form pair expansion at `main.tex:163` and Equation (1) -/

private lemma sum_letter_nat (h : Letter → ℕ) :
    ∑ a : Letter, h a = h Letter.C + h Letter.A + h Letter.T := by
  have huniv : (Finset.univ : Finset Letter) = {Letter.C, Letter.A, Letter.T} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma countSetPair_A_ne_A {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter) :
    countSetPair L (· = Letter.A) (fun a ↦ ¬ a = Letter.A) =
      countPair L Letter.A Letter.C + countPair L Letter.A Letter.T := by
  simp only [countPair_def, countSetPair_def]
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_union]
    cases L (p.1 + castStep n p.2) <;> simp
  · rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    exact absurd (hp1.2.2.symm.trans hp2.2.2) (by decide)

private lemma prod_card_eq_sum_countPair {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter) :
    (3 ^ d - 1) * (∏ i, n i) =
      countPair L Letter.A Letter.A + countPair L Letter.C Letter.C +
        countPair L Letter.T Letter.T +
        2 * (countPair L Letter.C Letter.T + countPair L Letter.A Letter.C +
          countPair L Letter.A Letter.T) := by
  let U := (Finset.univ : Finset ((i : Fin d) → ZMod (n i))) ×ˢ stepVectors d
  let g : ((i : Fin d) → ZMod (n i)) × (Fin d → ℤ) → Letter × Letter :=
    fun p ↦ (L p.1, L (p.1 + castStep n p.2))
  have hcard : U.card = ∑ ab ∈ (Finset.univ : Finset (Letter × Letter)),
      (U.filter fun p ↦ g p = ab).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  have hU : U.card = (3 ^ d - 1) * (∏ i, n i) := by
    rw [Finset.card_product, card_univ_torus, card_stepVectors, mul_comm]
  have hfib (ab : Letter × Letter) :
      (U.filter fun p ↦ g p = ab).card = countPair L ab.1 ab.2 := by
    rw [countPair_def, countSetPair_def]; congr 1
  rw [hU] at hcard; simp_rw [hfib] at hcard; rw [Fintype.sum_prod_type] at hcard
  simp_rw [sum_letter_nat] at hcard
  rw [countPair_comm L Letter.C Letter.A, countPair_comm L Letter.T Letter.A,
    countPair_comm L Letter.T Letter.C] at hcard
  omega

/-- Repaired quadratic-form expansion in terms of ordered letter-pair counts (`main.tex:163`). -/
theorem quadForm_letter_eq_pairCounts {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter) :
    let f : ((i : Fin d) → ZMod (n i)) → ℝ := fun x ↦ if L x = Letter.A then 1 else -1
    (∑ x, ∑ z, f x * (stepMatrix n x z).re * f z) =
      ((countPair L Letter.A Letter.A + countPair L Letter.C Letter.C +
        countPair L Letter.T Letter.T : ℕ) : ℝ) +
      2 * ((countPair L Letter.C Letter.T : ℝ) - (countPair L Letter.A Letter.C : ℝ) -
        (countPair L Letter.A Letter.T : ℝ)) := by
  intro f; have hq := quadForm_predicate_eq L (· = Letter.A); dsimp only at hq
  rw [countSetPair_A_ne_A] at hq
  have htot := congrArg (Nat.cast (R := ℝ)) (prod_card_eq_sum_countPair L)
  push_cast at hq htot ⊢; linarith

/-- Explicit counterexample (`d = 1`, `n = 3`, all-`A` labeling) refuting the literal factor-of-2
display at `main.tex:163`. -/
theorem main_tex_line163_counterexample :
    let d : ℕ := 1
    let n : Fin d → ℕ := fun _ ↦ 3
    let L : ((i : Fin d) → ZMod (n i)) → Letter := fun _ ↦ Letter.A
    let f : ((i : Fin d) → ZMod (n i)) → ℝ := fun x ↦ if L x = Letter.A then 1 else -1
    (∑ x, ∑ z, f x * (stepMatrix n x z).re * f z) = 6 ∧
      2 * (((countPair L Letter.A Letter.A + countPair L Letter.C Letter.C +
        countPair L Letter.T Letter.T + countPair L Letter.C Letter.T : ℕ) : ℝ) -
        (countPair L Letter.A Letter.C : ℝ) - (countPair L Letter.A Letter.T : ℝ)) = 12 ∧
      (∑ x, ∑ z, f x * (stepMatrix n x z).re * f z) ≠
        2 * (((countPair L Letter.A Letter.A + countPair L Letter.C Letter.C +
          countPair L Letter.T Letter.T + countPair L Letter.C Letter.T : ℕ) : ℝ) -
          (countPair L Letter.A Letter.C : ℝ) - (countPair L Letter.A Letter.T : ℝ)) := by
  intro d n L f
  have hAA : countPair L Letter.A Letter.A = 6 := by
    rw [countPair_def, countSetPair_def]
    have hflt : ((Finset.univ : Finset ((i : Fin d) → ZMod (n i))) ×ˢ stepVectors d).filter
        (fun p ↦ L p.1 = Letter.A ∧ L (p.1 + castStep n p.2) = Letter.A) =
        Finset.univ ×ˢ stepVectors d := Finset.filter_true_of_mem fun _ _ ↦ ⟨rfl, rfl⟩
    rw [hflt, Finset.card_product, card_univ_torus, card_stepVectors]; norm_num [d, n]
  have hz (a b : Letter) (hab : a ≠ Letter.A ∨ b ≠ Letter.A) : countPair L a b = 0 := by
    rw [countPair_def, countSetPair_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ h; rcases hab with ha | hb <;> [exact ha h.1.symm; exact hb h.2.symm]
  have hCC : countPair L Letter.C Letter.C = 0 := hz _ _ (Or.inl (by decide))
  have hTT : countPair L Letter.T Letter.T = 0 := hz _ _ (Or.inl (by decide))
  have hCT : countPair L Letter.C Letter.T = 0 := hz _ _ (Or.inl (by decide))
  have hAC : countPair L Letter.A Letter.C = 0 := hz _ _ (Or.inr (by decide))
  have hAT : countPair L Letter.A Letter.T = 0 := hz _ _ (Or.inr (by decide))
  have hq : (∑ x, ∑ z, f x * (stepMatrix n x z).re * f z) = 6 := by
    rw [quadForm_letter_eq_pairCounts L, hAA, hCC, hTT, hCT, hAC, hAT]; norm_num
  have hlit : 2 * (((countPair L Letter.A Letter.A + countPair L Letter.C Letter.C +
      countPair L Letter.T Letter.T + countPair L Letter.C Letter.T : ℕ) : ℝ) -
      (countPair L Letter.A Letter.C : ℝ) - (countPair L Letter.A Letter.T : ℝ)) = 12 := by
    rw [hAA, hCC, hTT, hCT, hAC, hAT]; norm_num
  refine ⟨hq, hlit, ?_⟩; rw [hq, hlit]; norm_num

/-- Equation `eq:quadratic-form` (`main.tex:168`): `#(AC) + #(AT)` expressed via `f^T M f`. -/
theorem quadForm_letter_eq_quadratic_form {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter) :
    let f : ((i : Fin d) → ZMod (n i)) → ℝ := fun x ↦ if L x = Letter.A then 1 else -1
    ((countPair L Letter.A Letter.C + countPair L Letter.A Letter.T : ℕ) : ℝ) =
      (((3 ^ d - 1 : ℕ) : ℝ) * (∏ i, (n i : ℝ)) -
        ∑ x, ∑ z, f x * (stepMatrix n x z).re * f z) / 4 := by
  intro f; have h := quadForm_predicate_eq L (· = Letter.A)
  dsimp only at h; rw [countSetPair_A_ne_A] at h; linarith

/-! ### Lemma `lem:eigenval` (`main.tex:155-159`) -/

/-- Asymmetric form of Lemma `lem:eigenval`: `#(AC) + #(AT) ≤ 3^(d - 1) ∏ n_i`. -/
theorem lem_eigenval_asymm {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter) :
    (countPair L Letter.A Letter.C + countPair L Letter.A Letter.T : ℝ) ≤
      (3 : ℝ) ^ ((d : ℤ) - 1) * ∏ i, (n i : ℝ) := by
  have h := countSetPair_le L (· = Letter.A); rw [countSetPair_A_ne_A, Nat.cast_add] at h; exact h

/-- Equality characterization for `lem_eigenval_asymm`. -/
theorem lem_eigenval_asymm_eq_iff {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter) :
    (countPair L Letter.A Letter.C + countPair L Letter.A Letter.T : ℝ) =
        (3 : ℝ) ^ ((d : ℤ) - 1) * ∏ i, (n i : ℝ) ↔
      ∃ (r : Fin d) (ε : ZMod 2), Even (n r) ∧
        ∀ x, L x = Letter.A ↔ (x r).val % 2 = ε.val := by
  have h := countSetPair_eq_iff L (· = Letter.A)
  rwa [countSetPair_A_ne_A, Nat.cast_add] at h

/-- Lemma `lem:eigenval` on `(Z/nZ)^d`: `#(AC) + #(AT) ≤ 3^(d - 1) n^d`. -/
theorem lem_eigenval_symm {d n : ℕ} [NeZero n] (L : (Fin d → ZMod n) → Letter) :
    (countPair L Letter.A Letter.C + countPair L Letter.A Letter.T : ℝ) ≤
      (3 : ℝ) ^ ((d : ℤ) - 1) * (n : ℝ) ^ d := by
  simpa [Finset.prod_const, Finset.card_fin] using lem_eigenval_asymm L

/-- Equality characterization for `lem_eigenval_symm`. -/
theorem lem_eigenval_symm_eq_iff {d n : ℕ} [NeZero n] (L : (Fin d → ZMod n) → Letter) :
    (countPair L Letter.A Letter.C + countPair L Letter.A Letter.T : ℝ) =
        (3 : ℝ) ^ ((d : ℤ) - 1) * (n : ℝ) ^ d ↔
      ∃ (r : Fin d) (ε : ZMod 2), Even n ∧ ∀ x, L x = Letter.A ↔ (x r).val % 2 = ε.val := by
  simpa [Finset.prod_const, Finset.card_fin] using lem_eigenval_asymm_eq_iff L

/-- `zmodStepVectors` form of Lemma `lem:eigenval` on `(Z/nZ)^d` for `3 ≤ n`. -/
theorem lem_eigenval_zmod {d n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (L : (Fin d → ZMod n) → Letter) :
    let pairs (a b : Letter) : ℕ :=
      (((Finset.univ : Finset (Fin d → ZMod n)) ×ˢ zmodStepVectors (fun _ ↦ n)).filter
        fun p ↦ L p.1 = a ∧ L (p.1 + p.2) = b).card
    (pairs Letter.A Letter.C + pairs Letter.A Letter.T : ℝ) ≤
        (3 : ℝ) ^ ((d : ℤ) - 1) * (n : ℝ) ^ d ∧
      ((pairs Letter.A Letter.C + pairs Letter.A Letter.T : ℝ) =
          (3 : ℝ) ^ ((d : ℤ) - 1) * (n : ℝ) ^ d ↔
        ∃ (r : Fin d) (ε : ZMod 2), Even n ∧ ∀ x, L x = Letter.A ↔ (x r).val % 2 = ε.val) := by
  dsimp only
  rw [← countPair_eq_zmod (fun _ ↦ hn) L Letter.A Letter.C,
    ← countPair_eq_zmod (fun _ ↦ hn) L Letter.A Letter.T]
  exact ⟨lem_eigenval_symm L, lem_eigenval_symm_eq_iff L⟩

/-! ### Theorem `thm:multi` (`main.tex:121-126`) -/

private lemma countCat_le_countPair_CA {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter) :
    countCat L ≤ countPair L Letter.C Letter.A := by
  rw [countCat_def, countWord_def, countPair_def, countSetPair_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_wordOccurrences, isWordAt_cat_iff] at hp
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, hp.1⟩, hp.2.1, hp.2.2.1⟩

private lemma countCat_le_countPair_AT {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter) :
    countCat L ≤ countPair L Letter.A Letter.T := by
  rw [countCat_def, countWord_def, countPair_def, countSetPair_def]
  refine Finset.card_le_card_of_injOn (fun p ↦ (p.1 + castStep n p.2, p.2)) ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, mem_wordOccurrences, isWordAt_cat_iff] at hp
    refine Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, hp.1⟩, hp.2.2.1, ?_⟩)
    rw [show p.1 + castStep n p.2 + castStep n p.2 = p.1 + (2 : ℤ) • castStep n p.2 by
      rw [two_zsmul, add_assoc]]; exact hp.2.2.2
  · intro p₁ _ p₂ _ h
    have h2 := congrArg Prod.snd h; dsimp only at h2
    have h1 := congrArg Prod.fst h; dsimp only at h1
    rw [h2] at h1; exact Prod.ext (add_right_cancel h1) h2

/-- Twice the number of `CAT`s is at most `#(AC) + #(AT)`. -/
theorem two_mul_countCat_le_pair {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter) :
    2 * countCat L ≤ countPair L Letter.A Letter.C + countPair L Letter.A Letter.T := by
  have h1 := countCat_le_countPair_CA L; rw [countPair_comm] at h1
  have h2 := countCat_le_countPair_AT L; omega

/-- Asymmetric form of Theorem `thm:multi`: `#(CAT) ≤ (3^(d - 1) / 2) ∏ n_i`. -/
theorem thm_multi_asymm_le {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter) :
    (countCat L : ℝ) ≤ (3 : ℝ) ^ ((d : ℤ) - 1) / 2 * ∏ i, (n i : ℝ) := by
  have h1 : (2 * countCat L : ℝ) ≤
      (countPair L Letter.A Letter.C + countPair L Letter.A Letter.T : ℝ) := by
    exact_mod_cast two_mul_countCat_le_pair L
  linarith [lem_eigenval_asymm L]

private lemma asymm_ext_at_equality {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter)
    (hCA : countCat L = countPair L Letter.C Letter.A)
    (hAT : countCat L = countPair L Letter.A Letter.T) :
    (∀ x y, y ∈ stepVectors d → L x = Letter.C → L (x + castStep n y) = Letter.A →
      L (x + (2 : ℤ) • castStep n y) = Letter.T) ∧
    (∀ x y, y ∈ stepVectors d → L x = Letter.T → L (x + castStep n y) = Letter.A →
      L (x + (2 : ℤ) • castStep n y) = Letter.C) := by
  let U := (Finset.univ : Finset ((i : Fin d) → ZMod (n i))) ×ˢ stepVectors d
  let W := wordOccurrences [Letter.C, Letter.A, Letter.T] L
  let S_CA := U.filter fun p ↦ L p.1 = Letter.C ∧ L (p.1 + castStep n p.2) = Letter.A
  let S_AT := U.filter fun p ↦ L p.1 = Letter.A ∧ L (p.1 + castStep n p.2) = Letter.T
  have hSCA_card : S_CA.card = countPair L Letter.C Letter.A := by
    rw [countPair_def, countSetPair_def]
  have hSAT_card : S_AT.card = countPair L Letter.A Letter.T := by
    rw [countPair_def, countSetPair_def]
  have hW_CA : W = S_CA := Finset.eq_of_subset_of_card_le
    (fun p hp ↦ by
      have hcat := (isWordAt_cat_iff L p.1 p.2).1 (mem_wordOccurrences.1 hp)
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, hcat.1⟩,
        hcat.2.1, hcat.2.2.1⟩)
    (by rw [hSCA_card, ← countWord_def, ← countCat_def]; exact hCA.ge)
  have hW_AT : W.image (fun p ↦ (p.1 + castStep n p.2, p.2)) = S_AT := by
    refine Finset.eq_of_subset_of_card_le (fun q hq ↦ ?_) ?_
    · rcases Finset.mem_image.1 hq with ⟨p, hp, rfl⟩
      have hcat := (isWordAt_cat_iff L p.1 p.2).1 (mem_wordOccurrences.1 hp)
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, hcat.1⟩,
        hcat.2.2.1, ?_⟩
      have hadd : p.1 + castStep n p.2 + castStep n p.2 = p.1 + (2 : ℤ) • castStep n p.2 := by
        rw [two_zsmul, add_assoc]
      rw [hadd]; exact hcat.2.2.2
    · rw [Finset.card_image_of_injective _ fun p₁ p₂ h ↦ by
        have h2 := congrArg Prod.snd h; dsimp only at h2
        have h1 := congrArg Prod.fst h; dsimp only at h1
        rw [h2] at h1; exact Prod.ext (add_right_cancel h1) h2]
      rw [hSAT_card, ← countWord_def, ← countCat_def]; exact hAT.ge
  refine ⟨fun x y hy hxC hxyA ↦ ?_, fun x y hy hxT hxyA ↦ ?_⟩
  · have hmem : (x, y) ∈ S_CA :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, hy⟩, hxC, hxyA⟩
    rw [← hW_CA, mem_wordOccurrences, isWordAt_cat_iff] at hmem; exact hmem.2.2.2
  · have hmem : (x + castStep n y, -y) ∈ S_AT := by
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_univ _, neg_mem_stepVectors.2 hy⟩, hxyA, ?_⟩
      simpa [add_assoc] using hxT
    rw [← hW_AT, Finset.mem_image] at hmem; rcases hmem with ⟨p, hp, hpeq⟩
    have hcat := (isWordAt_cat_iff L p.1 p.2).1 (mem_wordOccurrences.1 hp)
    have h2 : p.2 = -y := congrArg Prod.snd hpeq
    have h1 : p.1 + castStep n p.2 = x + castStep n y := congrArg Prod.fst hpeq
    have hp1 : p.1 = x + (2 : ℤ) • castStep n y := by
      rw [h2, castStep_neg] at h1
      calc p.1 = (p.1 + -castStep n y) + castStep n y := by abel
        _ = (x + castStep n y) + castStep n y := by rw [h1]
        _ = x + (2 : ℤ) • castStep n y := by rw [two_zsmul, add_assoc]
    exact hp1 ▸ hcat.2.1

private lemma step2_alt_of_swap {d : ℕ} {n : Fin d → ℕ}
    (L : ((i : Fin d) → ZMod (n i)) → Letter) (r : Fin d)
    (hswapC : ∀ x, L x = Letter.C → L (Function.update x r (x r + 2)) = Letter.T)
    (hswapT : ∀ x, L x = Letter.T → L (Function.update x r (x r + 2)) = Letter.C)
    (x : (i : Fin d) → ZMod (n i)) (hxA : L x ≠ Letter.A) :
    ∀ m : ℕ, L (Function.update x r (x r + ((2 * m : ℕ) : ZMod (n r)))) =
      if Even m then L x else if L x = Letter.C then Letter.T else Letter.C := by
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    let w := Function.update x r (x r + ((2 * m : ℕ) : ZMod (n r)))
    have hw_eq : Function.update x r (x r + ((2 * (m + 1) : ℕ) : ZMod (n r))) =
        Function.update w r (w r + 2) := by
      rw [Function.update_idem]; congr 1; dsimp [w]
      rw [Function.update_self, show 2 * (m + 1) = 2 * m + 2 by ring]; push_cast; ring
    rw [hw_eq]
    have hLxm : L x = Letter.C ∨ L x = Letter.T := by
      cases h : L x <;> [exact Or.inl rfl; exact absurd h hxA; exact Or.inr rfl]
    by_cases hm : Even m
    · have hm1 : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.2 hm
      simp only [hm, ↓reduceIte, hm1] at ih ⊢
      rcases hLxm with h | h
      · simp [h, hswapC w (ih.trans h)]
      · simp [h, hswapT w (ih.trans h)]
    · have hm1 : Even (m + 1) := by rw [Nat.even_add_one]; exact hm
      simp only [hm, ↓reduceIte, hm1] at ih ⊢
      rcases hLxm with h | h
      · simp only [h, ↓reduceIte] at ih; exact (hswapT w ih).trans h.symm
      · simp only [h, show Letter.T ≠ Letter.C by decide, ↓reduceIte] at ih
        exact (hswapC w ih).trans h.symm

private lemma asymm_swap_and_inv {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter) (r : Fin d) (s : ZMod 2)
    (hr_even : Even (n r)) (hA : ∀ x, L x = Letter.A ↔ (x r).val % 2 = s.val)
    (hCAT : ∀ x y, y ∈ stepVectors d → L x = Letter.C → L (x + castStep n y) = Letter.A →
      L (x + (2 : ℤ) • castStep n y) = Letter.T)
    (hTAC : ∀ x y, y ∈ stepVectors d → L x = Letter.T → L (x + castStep n y) = Letter.A →
      L (x + (2 : ℤ) • castStep n y) = Letter.C) :
    (∀ x, L x = Letter.C → L (Function.update x r (x r + 2)) = Letter.T) ∧
    (∀ x, L x = Letter.T → L (Function.update x r (x r + 2)) = Letter.C) ∧
    (∀ x j, j ≠ r → L (Function.update x j (x j + 2)) = L x) := by
  let e (i : Fin d) : Fin d → ℤ := fun k ↦ if k = i then 1 else 0
  have he_mem (i : Fin d) : e i ∈ stepVectors d := by
    rw [mem_stepVectors]
    refine ⟨fun k ↦ by by_cases hk : k = i <;> simp [e, hk],
      fun h0 ↦ by simpa [e] using congrFun h0 i⟩
  have he2_mem {j : Fin d} (hj : j ≠ r) : e r + e j ∈ stepVectors d := by
    rw [mem_stepVectors]
    refine ⟨fun k ↦ ?_, fun h0 ↦ by have hr0 := congrFun h0 r; simp [e, hj.symm] at hr0⟩
    rcases eq_or_ne k r with rfl | hkr
    · simp [e, hj.symm]
    · rcases eq_or_ne k j with rfl | hkj <;> [simp [e, hkr]; simp [e, hkr, hkj]]
  have hupd_e (x : (i : Fin d) → ZMod (n i)) :
      x + castStep n (e r) = Function.update x r (x r + 1) := by
    ext i; rcases eq_or_ne i r with rfl | hi <;>
      [simp [e, castStep_apply]; simp [e, hi, castStep_apply]]
  have hupd_2e (x : (i : Fin d) → ZMod (n i)) :
      x + (2 : ℤ) • castStep n (e r) = Function.update x r (x r + 2) := by
    ext i; rcases eq_or_ne i r with rfl | hi <;>
      [simp [e, castStep_apply, zsmul_eq_mul]; simp [e, hi, castStep_apply, zsmul_eq_mul]]
  have hA_step (x : (i : Fin d) → ZMod (n i)) (hxA : L x ≠ Letter.A) :
      L (x + castStep n (e r)) = Letter.A := by
    rw [hupd_e, hA, Function.update_self, val_add_one_mod_two hr_even]
    have hx_ne : (x r).val % 2 ≠ s.val := mt (hA x).2 hxA
    have hs := ZMod.val_lt s; have hx2 : (x r).val % 2 < 2 := Nat.mod_lt _ (by decide); omega
  have hswapC : ∀ x, L x = Letter.C → L (Function.update x r (x r + 2)) = Letter.T := fun x hxC ↦
    hupd_2e x ▸ hCAT x (e r) (he_mem r) hxC (hA_step x (by rw [hxC]; decide))
  have hswapT : ∀ x, L x = Letter.T → L (Function.update x r (x r + 2)) = Letter.C := fun x hxT ↦
    hupd_2e x ▸ hTAC x (e r) (he_mem r) hxT (hA_step x (by rw [hxT]; decide))
  refine ⟨hswapC, hswapT, fun x j hj ↦ ?_⟩
  let w := Function.update x j (x j + 2)
  have hw_r : w r = x r := Function.update_of_ne hj.symm _ _
  have hw_e : x + castStep n (e r + e j) =
      Function.update (Function.update x j (x j + 1)) r (x r + 1) := by
    ext k; rcases eq_or_ne k r with rfl | hkr
    · simp [e, hj.symm, castStep_apply]
    · rcases eq_or_ne k j with rfl | hkj <;>
        [simp [e, hkr, castStep_apply]; simp [e, hkr, hkj, castStep_apply]]
  have hw_2e : x + (2 : ℤ) • castStep n (e r + e j) = Function.update w r (w r + 2) := by
    ext k; rcases eq_or_ne k r with rfl | hkr
    · simp [w, e, hj.symm, castStep_apply, zsmul_eq_mul]
    · rcases eq_or_ne k j with rfl | hkj <;>
        [simp [w, e, hkr, castStep_apply, zsmul_eq_mul];
         simp [w, e, hkr, hkj, castStep_apply, zsmul_eq_mul]]
  have hmidA (hxA : L x ≠ Letter.A) : L (x + castStep n (e r + e j)) = Letter.A := by
    rw [hw_e, hA, Function.update_self, val_add_one_mod_two hr_even]
    have hx_ne : (x r).val % 2 ≠ s.val := mt (hA x).2 hxA
    have hs := ZMod.val_lt s; have hx2 : (x r).val % 2 < 2 := Nat.mod_lt _ (by decide); omega
  have hw_neA (hxA : L x ≠ Letter.A) : L w ≠ Letter.A := fun hwA ↦
    hxA ((hA _).2 (by rw [← hw_r, ← hA]; exact hwA))
  cases hx : L x
  · have hT : L (Function.update w r (w r + 2)) = Letter.T :=
      hw_2e ▸ hCAT x (e r + e j) (he2_mem hj) hx (hmidA (by rw [hx]; decide))
    cases hw : L w
    · rfl
    · exact absurd hw (hw_neA (by rw [hx]; decide))
    · rw [hswapT w hw] at hT; exact absurd hT (by decide)
  · exact (hA w).2 (by rw [hw_r, ← hA]; exact hx)
  · have hC : L (Function.update w r (w r + 2)) = Letter.C :=
      hw_2e ▸ hTAC x (e r + e j) (he2_mem hj) hx (hmidA (by rw [hx]; decide))
    cases hw : L w
    · rw [hswapC w hw] at hC; exact absurd hC (by decide)
    · exact absurd hw (hw_neA (by rw [hx]; decide))
    · rfl

/-- Equality characterization for `thm_multi_asymm_le`. -/
theorem thm_multi_asymm_eq_iff {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter) :
    (countCat L : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) / 2 * ∏ i, (n i : ℝ) ↔
      IsGenPatchellSpiroCATAsymm L := by
  constructor
  · intro heq
    have hd : 1 ≤ d := by
      by_contra hd0; have hd_eq : d = 0 := by omega
      have h0 : countCat L = 0 := Nat.eq_zero_of_le_zero <| by
        have h := countCat_le_countPair_CA L
        rwa [countPair_def, countSetPair_dim_zero L _ _ hd_eq] at h
      have hpos : (0 : ℝ) < (3 : ℝ) ^ ((d : ℤ) - 1) / 2 * ∏ i, (n i : ℝ) := by
        have := prod_natCast_pos n; positivity
      linarith [show (countCat L : ℝ) = 0 by simp [h0]]
    have h2cat : (2 * countCat L : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) * ∏ i, (n i : ℝ) := by linarith
    have hpair_eq : (countPair L Letter.A Letter.C + countPair L Letter.A Letter.T : ℝ) =
        (3 : ℝ) ^ ((d : ℤ) - 1) * ∏ i, (n i : ℝ) :=
      le_antisymm (lem_eigenval_asymm L)
        (le_trans (le_of_eq h2cat.symm) (by exact_mod_cast two_mul_countCat_le_pair L))
    have hle1 := countCat_le_countPair_CA L; rw [countPair_comm] at hle1
    have hle2 := countCat_le_countPair_AT L
    have hpair_nat : countPair L Letter.A Letter.C + countPair L Letter.A Letter.T =
        2 * countCat L := by exact_mod_cast hpair_eq.trans h2cat.symm
    have hCA : countCat L = countPair L Letter.C Letter.A := by rw [countPair_comm]; omega
    have hAT : countCat L = countPair L Letter.A Letter.T := by omega
    obtain ⟨r, s, hr_even, hA⟩ := (lem_eigenval_asymm_eq_iff L).1 hpair_eq
    obtain ⟨hCAT, hTAC⟩ := asymm_ext_at_equality L hCA hAT
    obtain ⟨hswapC, hswapT, hinv_j⟩ := asymm_swap_and_inv L r s hr_even hA hCAT hTAC
    have hstep2 := step2_alt_of_swap L r hswapC hswapT
    have hn4 : 4 ∣ n r := by
      obtain ⟨k, hk⟩ := hr_even
      have : Fact (1 < n r) := ⟨by have := NeZero.pos (n r); omega⟩
      let x₀ : (i : Fin d) → ZMod (n i) := Function.update 0 r (if s.val = 0 then 1 else 0)
      have hx₀_ne : L x₀ ≠ Letter.A := by
        rw [ne_eq, hA]; dsimp [x₀]; rw [Function.update_self]
        by_cases hs0 : s.val = 0
        · simp [hs0, ZMod.val_one]
        · have hs := ZMod.val_lt s; simp [hs0]; omega
      have hx₀_fix : Function.update x₀ r (x₀ r + ((2 * k : ℕ) : ZMod (n r))) = x₀ := by
        rw [show ((2 * k : ℕ) : ZMod (n r)) = 0 by
          rw [show 2 * k = n r by omega, ZMod.natCast_self]]
        simp
      have hk_even : Even k := by
        by_contra hodd; have hbad := hstep2 x₀ hx₀_ne k
        rw [hx₀_fix] at hbad; simp only [hodd, ↓reduceIte] at hbad
        cases h0 : L x₀ <;> [rw [h0] at hbad; exact hx₀_ne h0; rw [h0] at hbad] <;>
          exact absurd hbad (by decide)
      obtain ⟨m, hm⟩ := hk_even; exact ⟨m, by omega⟩
    let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn4) (ZMod 2)
    let mod4 := ZMod.castHom hn4 (ZMod 4)
    let ε : ((i : Fin d) → ZMod (n i)) → Bool :=
      fun x ↦ decide (L (Function.update x r ((s.val + 1 : ℕ) : ZMod (n r))) = Letter.C)
    rw [isGenPatchellSpiroCATAsymm_iff]; refine ⟨r, hn4, s, ε, ?_, ?_⟩
    · intro x j; rcases eq_or_ne j r with rfl | hj
      · simp [ε, Function.update_idem]
      · dsimp only [ε]
        rw [Function.update_comm hj, ← Function.update_of_ne hj _ x, hinv_j _ j hj]
    · intro x; dsimp only
      by_cases hxr2 : mod2 (x r - (s.val : ZMod (n r))) = 0
      · dsimp only [mod2] at hxr2; simp only [hxr2, ↓reduceIte]
        exact (hA x).2 ((mod2_sub_val_eq_zero_iff (dvd_trans (by decide : 2 ∣ 4) hn4) _ s).1 hxr2)
      · dsimp only [mod2] at hxr2; simp only [hxr2, ↓reduceIte]
        let x₀ : (i : Fin d) → ZMod (n i) :=
          Function.update x r ((s.val + 1 : ℕ) : ZMod (n r))
        have hx₀_neA : L x₀ ≠ Letter.A := by
          rw [ne_eq, hA]
          have hlt : s.val + 1 < n r := by
            have := ZMod.val_lt s; have := Nat.le_of_dvd (NeZero.pos (n r)) hn4; omega
          have hx0r : (x₀ r).val = s.val + 1 := by
            dsimp [x₀]; rw [Function.update_self, ZMod.val_natCast_of_lt hlt]
          rw [hx0r]; have := ZMod.val_lt s; omega
        have hx_upd : x = Function.update x₀ r (x₀ r + ((x r - x₀ r).val : ZMod (n r))) := by
          ext i; rcases eq_or_ne i r with rfl | hi <;> [simp [add_sub_cancel]; simp [x₀, hi]]
        have hmod4_diff : mod4 (x r - x₀ r) = mod4 (x r - (s.val : ZMod (n r))) - 1 := by
          dsimp [x₀]; rw [Function.update_self, show x r - ((s.val + 1 : ℕ) : ZMod (n r)) =
            (x r - (s.val : ZMod (n r))) - 1 by push_cast; ring, map_sub, map_one]
        have hmod2_4 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
            (mod4 (x r - (s.val : ZMod (n r)))) ≠ 0 := by
          rw [← RingHom.comp_apply, ZMod.castHom_comp]; exact hxr2
        have hcase : mod4 (x r - (s.val : ZMod (n r))) = 1 ∨
            mod4 (x r - (s.val : ZMod (n r))) = 3 := by
          generalize hu : mod4 (x r - (s.val : ZMod (n r))) = u; rw [hu] at hmod2_4
          fin_cases u <;> [exact absurd (by decide) hmod2_4; exact Or.inl rfl;
            exact absurd (by decide) hmod2_4; exact Or.inr rfl]
        have hεx : ε x = decide (L x₀ = Letter.C) := rfl
        rcases hcase with h1 | h3
        · have hdvd4 : (x r - x₀ r).val % 4 = 0 := by
            rw [← val_castHom_of_dvd hn4, hmod4_diff, h1]; decide
          obtain ⟨q, hq⟩ : ∃ q : ℕ, (x r - x₀ r).val = 2 * (2 * q) :=
            ⟨(x r - x₀ r).val / 4, by omega⟩
          have hLx : L x = L x₀ := by
            conv_lhs => rw [hx_upd, hq]
            rw [hstep2 x₀ hx₀_neA (2 * q)]
            simp only [show Even (2 * q) from ⟨q, by omega⟩, ↓reduceIte]
          rw [hLx, h1, hεx]; cases hx0 : L x₀ <;> [decide; exact absurd hx0 hx₀_neA; decide]
        · have hdvd4 : (x r - x₀ r).val % 4 = 2 := by
            rw [← val_castHom_of_dvd hn4, hmod4_diff, h3]; decide
          obtain ⟨q, hq⟩ : ∃ q : ℕ, (x r - x₀ r).val = 2 * (2 * q + 1) :=
            ⟨(x r - x₀ r).val / 4, by omega⟩
          have hodd : ¬ Even (2 * q + 1) := by rintro ⟨m, hm⟩; omega
          have hLx : L x = if L x₀ = Letter.C then Letter.T else Letter.C := by
            conv_lhs => rw [hx_upd, hq]
            rw [hstep2 x₀ hx₀_neA (2 * q + 1)]; simp only [hodd, ↓reduceIte]
          rw [hLx, h3, hεx]; cases hx0 : L x₀ <;> [decide; exact absurd hx0 hx₀_neA; decide]
  · exact genPatchellSpiroCATAsymm_countCat

private lemma eps_eq_of_mod2_eq {d n : ℕ} [NeZero n] (hn : 4 ∣ n)
    (ε : (Fin d → ZMod n) → Bool) (hε : ∀ x j, ε (Function.update x j (x j + 2)) = ε x)
    {x z : Fin d → ZMod n}
    (hmod : ∀ i, ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2) (x i) =
      ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2) (z i)) :
    ε x = ε z := by
  have hstep_i (w : Fin d → ZMod n) (i : Fin d) (m : ℕ) :
      ε (Function.update w i (w i + ((2 * m : ℕ) : ZMod n))) = ε w := by
    induction m with
    | zero => simp
    | succ m ih =>
      let w' := Function.update w i (w i + ((2 * m : ℕ) : ZMod n))
      rw [show Function.update w i (w i + ((2 * (m + 1) : ℕ) : ZMod n)) =
          Function.update w' i (w' i + 2) by
        rw [Function.update_idem]; congr 1; dsimp [w']
        rw [Function.update_self, show 2 * (m + 1) = 2 * m + 2 by ring]; push_cast; ring,
        hε w' i, ih]
  have hpref : ∀ k : ℕ, k ≤ d →
      ε (fun i : Fin d ↦ if i.1 < k then x i else z i) = ε z := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      let i₀ : Fin d := ⟨k, hk⟩
      let w : Fin d → ZMod n := fun i ↦ if i.1 < k then x i else z i
      have hupd : (fun i : Fin d ↦ if i.1 < k + 1 then x i else z i) =
          Function.update w i₀ (x i₀) := by
        ext i; rcases eq_or_ne i i₀ with rfl | hi
        · simp [i₀]
        · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
          simp [w, Function.update_of_ne hi, show i.1 < k + 1 ↔ i.1 < k by omega]
      have hdiff2 : (x i₀ - z i₀).val % 2 = 0 := by
        rw [← castHom_eq_zero_iff_mod (dvd_trans (by decide : 2 ∣ 4) hn), map_sub, sub_eq_zero]
        exact hmod i₀
      obtain ⟨m, hm⟩ : ∃ m : ℕ, x i₀ = w i₀ + ((2 * m : ℕ) : ZMod n) :=
        ⟨(x i₀ - z i₀).val / 2, by
          rw [show 2 * ((x i₀ - z i₀).val / 2) = (x i₀ - z i₀).val by omega,
            ZMod.natCast_zmod_val, show w i₀ = z i₀ by simp [w, i₀], add_sub_cancel]⟩
      rw [hupd, hm, hstep_i w i₀ m, ih (by omega)]
  simpa [Fin.isLt] using hpref d le_rfl

private lemma zmod2_eq_add_one_of_sub_ne_zero (a s : ZMod 2)
    (h : a - (s.val : ZMod 2) ≠ 0) : a = (s.val : ZMod 2) + 1 := by
  rw [ZMod.natCast_zmod_val] at h ⊢; revert h a s; decide

private lemma isGenPatchellSpiroCAT_of_asymm {d n : ℕ} [NeZero n]
    {L : (Fin d → ZMod n) → Letter} (hL : IsGenPatchellSpiroCATAsymm L) :
    IsGenPatchellSpiroCAT L := by
  rcases (isGenPatchellSpiroCATAsymm_iff L).1 hL with ⟨r, hn, s, ε, hε, hLx⟩
  let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2)
  let lift (y : {j : Fin d // j ≠ r} → ZMod 2) : Fin d → ZMod n :=
    fun i ↦ if hi : i = r then ((s.val + 1 : ℕ) : ZMod n) else ((y ⟨i, hi⟩).val : ZMod n)
  let ε' : ({j : Fin d // j ≠ r} → ZMod 2) → Bool := fun y ↦ ε (lift y)
  refine (isGenPatchellSpiroCAT_iff L).2 ⟨hn, r, s, ε', funext fun x ↦ ?_⟩
  rw [hLx x, genPatchellSpiroCAT_def]; dsimp only
  by_cases hxr : mod2 (x r - (s.val : ZMod n)) = 0
  · dsimp only [mod2] at hxr; simp only [hxr, ↓reduceIte]
  · dsimp only [mod2] at hxr; simp only [hxr, ↓reduceIte]
    have heq : ε x = ε' (fun j ↦ mod2 (x j.1)) := by
      refine eps_eq_of_mod2_eq hn ε hε fun i ↦ ?_
      by_cases hi : i = r
      · subst hi
        have hx2 : mod2 (x i) - (s.val : ZMod 2) ≠ 0 := by
          rw [← map_natCast mod2 s.val, ← map_sub]; exact hxr
        have hlift_r : lift (fun j ↦ mod2 (x j.1)) i = ((s.val + 1 : ℕ) : ZMod n) := by
          simp [lift]
        rw [hlift_r, map_natCast, Nat.cast_add, Nat.cast_one]
        exact zmod2_eq_add_one_of_sub_ne_zero _ _ hx2
      · simp only [lift, hi, ↓reduceDIte, map_natCast, ZMod.natCast_zmod_val]; rfl
    rw [heq]

/-- Theorem `thm:multi` on `(Z/nZ)^d`: `#(CAT) ≤ (3^(d - 1) / 2) n^d`. -/
theorem thm_multi_le {d n : ℕ} [NeZero n] (L : (Fin d → ZMod n) → Letter) :
    (countCat L : ℝ) ≤ (3 : ℝ) ^ ((d : ℤ) - 1) / 2 * (n : ℝ) ^ d := by
  simpa [Finset.prod_const, Finset.card_fin] using thm_multi_asymm_le L

/-- Equality characterization for `thm_multi_le`: `4 ∣ n` and `IsGenPatchellSpiroCAT L`. -/
theorem thm_multi_eq_iff {d n : ℕ} [NeZero n] (L : (Fin d → ZMod n) → Letter) :
    (countCat L : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) / 2 * (n : ℝ) ^ d ↔
      IsGenPatchellSpiroCAT L := by
  constructor
  · intro heq
    have heq' : (countCat L : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) / 2 * ∏ _i : Fin d, (n : ℝ) := by
      simpa [Finset.prod_const, Finset.card_fin] using heq
    exact isGenPatchellSpiroCAT_of_asymm ((thm_multi_asymm_eq_iff L).1 heq')
  · rw [isGenPatchellSpiroCAT_iff]; rintro ⟨hn, r, s, ε, rfl⟩
    exact genPatchellSpiroCAT_countCat hn r s ε

/-- `zmodStepVectors` form of Theorem `thm:multi` on `(Z/nZ)^d` for `3 ≤ n`. -/
theorem thm_multi_zmod {d n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (L : (Fin d → ZMod n) → Letter) :
    let cats : ℕ :=
      (((Finset.univ : Finset (Fin d → ZMod n)) ×ˢ zmodStepVectors (fun _ ↦ n)).filter
        fun p ↦ L p.1 = Letter.C ∧ L (p.1 + p.2) = Letter.A ∧
          L (p.1 + (2 : ℤ) • p.2) = Letter.T).card
    (cats : ℝ) ≤ (3 : ℝ) ^ ((d : ℤ) - 1) / 2 * (n : ℝ) ^ d ∧
      ((cats : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) / 2 * (n : ℝ) ^ d ↔
        IsGenPatchellSpiroCAT L) := by
  dsimp only
  rw [← countCat_eq_zmod (fun _ ↦ hn) L]
  exact ⟨thm_multi_le L, thm_multi_eq_iff L⟩

end Papers.arxiv_2211_14887
