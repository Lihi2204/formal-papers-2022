module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jungtaek Oh, "Distribution of runs and
   patterns in four state trials", arXiv:2211.00774v2, https://arxiv.org/abs/2211.00774, DOI:
   https://doi.org/10.5666/KMJ.2024.64.2.287. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00774.FourStateTrials
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multinomial Fiber Enumeration and Probability Ratio Weights

This module provides the combinatorial and algebraic bridge connecting cylinder-word sums over
`TrialState` to the multinomial probability mass formulas of Jungtaek Oh,
*"Distribution of runs and patterns in four state trials"* (`arXiv:2211.00774v2`):

1. **Probability ratio weights** (`ratioWeight`, `pow_counts_eq_pb_pow_mul_ratioWeight`,
   `word_prob_eq_pb_pow_mul_ratioWeight`, `ratioWeight_twoState`): algebraic rewriting of
   $P_a^{c_A} P_b^{c_B} P_c^{c_C} P_d^{c_D}$ as
   $P_b^n (P_a/P_b)^{c_A} (P_c/P_b)^{c_C} (P_d/P_b)^{c_D}$ when $c_A + c_B + c_C + c_D = n$ and
   $P_b > 0$.
2. **Finite multiplicity profile boxes** (`profileBox`, `tripleProfiles`,
   `mem_tripleProfiles_of_weighted_le`): decidable finite sets of nonnegative integer profiles
   $(x_1, \dots, x_M, y_1, \dots, y_M, z_1, \dots, z_M)$ constrained by weighted length equations.
3. **Separator-token multinomial fibers** (`SepToken`, `sepTokenFinset`, `tripleCount`,
   `tripleMultinomial`, `sepTokensOfProfile`, `sum_sepToken_fibers`): factorial identities and
   bijective fiber summation for `List.separatorTokenEquiv`.
4. **Order-`k` split-block multinomial fibers** (`orderKCount`, `orderKMultinomial`,
   `orderKTokensOfProfile`, `sum_orderKToken_fibers`, `sum_orderKWaiting_fibers`): factorial
   identities and bijective fiber summation for `List.orderKTokenEquiv` and renewal waiting-time
   decompositions.

## Main declarations

- `ratioWeight`, `pow_counts_eq_pb_pow_mul_ratioWeight`, `word_prob_eq_pb_pow_mul_ratioWeight`,
  `ratioWeight_twoState`.
- `profileBox`, `tripleProfiles`, `mem_tripleProfiles_of_weighted_le`.
- `SepToken`, `sepTokenFinset`, `tripleCount`, `tripleMultinomial`,
  `tripleMultinomial_mul_prod_factorial`, `tripleMultinomial_mul_prod_factorial_subset`,
  `tripleMultinomial_twoState`, `sepTokensOfProfile`, `sum_sepToken_fibers`.
- `orderKCount`, `orderKMultinomial`, `orderKMultinomial_mul_prod_factorial`,
  `orderKMultinomial_twoState`, `orderKTokensOfProfile`, `sum_orderKToken_fibers`,
  `sum_orderKWaiting_fibers`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2211_00774

private lemma count_beq_eq_count_dec {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (a : α) (l : List α) :
    @List.count α ‹BEq α› a l = @List.count α instBEqOfDecidableEq a l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.count_cons, ih, beq_iff_eq]

/-! ### 1. Probability Ratio Weights and Word-Count Identities -/

/-- The ratio product $(P_a / P_b)^{c_A} (P_c / P_b)^{c_C} (P_d / P_b)^{c_D}$. -/
noncomputable def ratioWeight (Pa Pb Pc Pd : ℝ) (cA cC cD : ℕ) : ℝ :=
  (Pa / Pb) ^ cA * (Pc / Pb) ^ cC * (Pd / Pb) ^ cD

lemma ratioWeight_def (Pa Pb Pc Pd : ℝ) (cA cC cD : ℕ) :
    ratioWeight Pa Pb Pc Pd cA cC cD = (Pa / Pb) ^ cA * (Pc / Pb) ^ cC * (Pd / Pb) ^ cD := rfl

/-- When $P_b > 0$ and $c_A + c_B + c_C + c_D = n$, the product
$P_a^{c_A} P_b^{c_B} P_c^{c_C} P_d^{c_D}$ factors as $P_b^n$ times `ratioWeight`. -/
theorem pow_counts_eq_pb_pow_mul_ratioWeight {Pa Pb Pc Pd : ℝ} (hPb : 0 < Pb)
    {n cA cB cC cD : ℕ} (hlen : cA + cB + cC + cD = n) :
    Pa ^ cA * Pb ^ cB * Pc ^ cC * Pd ^ cD =
      Pb ^ n * ratioWeight Pa Pb Pc Pd cA cC cD := by
  have hPb_ne : Pb ≠ 0 := hPb.ne'
  rw [ratioWeight_def, div_pow, div_pow, div_pow]
  field_simp [hPb_ne]
  rw [← hlen]
  simp only [pow_add]
  ring

/-- The four symbol counts in any finite word `w : List TrialState` sum to `w.length`. -/
lemma count_A_add_B_add_C_add_D (w : List TrialState) :
    w.count .A + w.count .B + w.count .C + w.count .D = w.length := by
  have hsum := List.length_eq_sum_count_of_mem (s := (Finset.univ : Finset TrialState))
    (L := w) (fun _ _ ↦ Finset.mem_univ _)
  have huniv : (Finset.univ : Finset TrialState) = {.A, .B, .C, .D} := by decide
  rw [huniv] at hsum
  simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_singleton, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton] at hsum
  omega

/-- Cylinder-word probability weight in ratio form for any word `w : List TrialState`. -/
theorem word_prob_eq_pb_pow_mul_ratioWeight {Pa Pb Pc Pd : ℝ} (hPb : 0 < Pb)
    (w : List TrialState) :
    Pa ^ (w.count .A) * Pb ^ (w.count .B) * Pc ^ (w.count .C) * Pd ^ (w.count .D) =
      Pb ^ w.length * ratioWeight Pa Pb Pc Pd (w.count .A) (w.count .C) (w.count .D) :=
  pow_counts_eq_pb_pow_mul_ratioWeight hPb (count_A_add_B_add_C_add_D w)

/-- Two-state specialization of `ratioWeight` when $P_c = P_d = 0$. -/
theorem ratioWeight_twoState (q p : ℝ) (cA cC cD : ℕ) :
    ratioWeight q p 0 0 cA cC cD = if cC = 0 ∧ cD = 0 then (q / p) ^ cA else 0 := by
  simp only [ratioWeight_def, zero_div]
  by_cases hC : cC = 0
  · by_cases hD : cD = 0
    · simp [hC, hD]
    · simp [hC, hD, zero_pow hD]
  · simp [hC, zero_pow hC]

/-! ### 2. Finite Multiplicity Profile Boxes -/

/-- Finite box of triples `(x, y, z)` of functions `Fin M → ℕ` bounded entrywise by `n`. -/
def profileBox (M n : ℕ) : Finset ((Fin M → ℕ) × (Fin M → ℕ) × (Fin M → ℕ)) :=
  let box : Finset (Fin M → ℕ) := Fintype.piFinset fun _ ↦ Finset.range (n + 1)
  box ×ˢ (box ×ˢ box)

lemma mem_profileBox {M n : ℕ} (x y z : Fin M → ℕ) :
    (x, y, z) ∈ profileBox M n ↔ (∀ j, x j ≤ n) ∧ (∀ j, y j ≤ n) ∧ (∀ j, z j ≤ n) := by
  simp [profileBox, Fintype.mem_piFinset, Finset.mem_range]

/-- Finite set of triples `(x, y, z)` in `profileBox M n` satisfying a decidable predicate `P`. -/
def tripleProfiles (M n : ℕ) (P : (Fin M → ℕ) → (Fin M → ℕ) → (Fin M → ℕ) → Prop)
    [DecidablePred fun p : (Fin M → ℕ) × (Fin M → ℕ) × (Fin M → ℕ) ↦ P p.1 p.2.1 p.2.2] :
    Finset ((Fin M → ℕ) × (Fin M → ℕ) × (Fin M → ℕ)) :=
  (profileBox M n).filter fun p ↦ P p.1 p.2.1 p.2.2

@[simp, grind =] lemma mem_tripleProfiles {M n : ℕ}
    {P : (Fin M → ℕ) → (Fin M → ℕ) → (Fin M → ℕ) → Prop}
    [DecidablePred fun p : (Fin M → ℕ) × (Fin M → ℕ) × (Fin M → ℕ) ↦ P p.1 p.2.1 p.2.2]
    (x y z : Fin M → ℕ) :
    (x, y, z) ∈ tripleProfiles M n P ↔
      (∀ j, x j ≤ n) ∧ (∀ j, y j ≤ n) ∧ (∀ j, z j ≤ n) ∧ P x y z := by
  simp [tripleProfiles, mem_profileBox, and_assoc]

/-- Whenever `P x y z` implies `∑ j : Fin M, (j.1 + 1) * (x j + y j + z j) ≤ n`, membership in
`tripleProfiles M n P` is equivalent to `P x y z` without an explicit box bound. -/
theorem mem_tripleProfiles_of_weighted_le {M n : ℕ}
    {P : (Fin M → ℕ) → (Fin M → ℕ) → (Fin M → ℕ) → Prop}
    [DecidablePred fun p : (Fin M → ℕ) × (Fin M → ℕ) × (Fin M → ℕ) ↦ P p.1 p.2.1 p.2.2]
    (hbound : ∀ x y z, P x y z → ∑ j : Fin M, (j.1 + 1) * (x j + y j + z j) ≤ n)
    (x y z : Fin M → ℕ) :
    (x, y, z) ∈ tripleProfiles M n P ↔ P x y z := by
  rw [tripleProfiles, Finset.mem_filter, and_iff_right_iff_imp]
  intro hP
  have hsum := hbound x y z hP
  rw [mem_profileBox]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
  · have hle : (j.1 + 1) * (x j + y j + z j) ≤ n :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hsum
    have h1 : x j + y j + z j ≤ n := (Nat.le_mul_of_pos_left _ (Nat.succ_pos j.1)).trans hle
    omega

/-! ### 3. Separator-Token Multinomial Coefficients and Fiber Sums -/

/-- Separator-terminated `B`-run token `(r, a)` encoding `B^r ++ [a]`. -/
abbrev SepToken : Type := ℕ × {s : TrialState // s ≠ .B}

/-- Finite set of separator tokens `(r, a)` with `r < M` (block lengths $t = r + 1 \le M$). -/
def sepTokenFinset (M : ℕ) : Finset SepToken :=
  Finset.range M ×ˢ Finset.univ

/-- Token multiplicity function on `SepToken` induced by profiles `x, y, z : Fin M → ℕ`. -/
def tripleCount {M : ℕ} (x y z : Fin M → ℕ) (p : SepToken) : ℕ :=
  if h : p.1 < M then
    match p.2.1 with
    | .A => x ⟨p.1, h⟩
    | .C => y ⟨p.1, h⟩
    | .D => z ⟨p.1, h⟩
    | .B => 0
  else 0

/-- The $(3M)$-nomial coefficient
$\binom{\sum_{t=1}^M (x_t + y_t + z_t)}{x_1, \dots, x_M, y_1, \dots, y_M, z_1, \dots, z_M}$. -/
def tripleMultinomial {M : ℕ} (x y z : Fin M → ℕ) : ℕ :=
  Nat.multinomial (sepTokenFinset M) (tripleCount x y z)

private lemma nonBEquivFin3_symm_zero :
    nonBEquivFin3.symm 0 = ⟨.A, by decide⟩ := rfl

private lemma nonBEquivFin3_symm_one :
    nonBEquivFin3.symm 1 = ⟨.C, by decide⟩ := rfl

private lemma nonBEquivFin3_symm_two :
    nonBEquivFin3.symm 2 = ⟨.D, by decide⟩ := rfl

private lemma sum_nonB_tripleCount {M : ℕ} (x y z : Fin M → ℕ) (j : Fin M) :
    (∑ a : {s : TrialState // s ≠ .B}, tripleCount x y z (j.1, a)) = x j + y j + z j := by
  rw [Fintype.sum_equiv nonBEquivFin3 (fun a ↦ tripleCount x y z (j.1, a))
    (fun k ↦ tripleCount x y z (j.1, nonBEquivFin3.symm k)) (fun a ↦ by simp)]
  rw [Fin.sum_univ_three, nonBEquivFin3_symm_zero, nonBEquivFin3_symm_one, nonBEquivFin3_symm_two]
  simp [tripleCount, j.2, add_assoc]

private lemma prod_nonB_tripleCount_factorial {M : ℕ} (x y z : Fin M → ℕ) (j : Fin M) :
    (∏ a : {s : TrialState // s ≠ .B}, (tripleCount x y z (j.1, a)).factorial) =
      (x j).factorial * (y j).factorial * (z j).factorial := by
  rw [Fintype.prod_equiv nonBEquivFin3 (fun a ↦ (tripleCount x y z (j.1, a)).factorial)
    (fun k ↦ (tripleCount x y z (j.1, nonBEquivFin3.symm k)).factorial) (fun a ↦ by simp)]
  rw [Fin.prod_univ_three, nonBEquivFin3_symm_zero, nonBEquivFin3_symm_one, nonBEquivFin3_symm_two]
  simp [tripleCount, j.2, mul_assoc]

/-- Sum of `tripleCount x y z` over `sepTokenFinset M`. -/
lemma sum_tripleCount {M : ℕ} (x y z : Fin M → ℕ) :
    ∑ p ∈ sepTokenFinset M, tripleCount x y z p = ∑ j : Fin M, (x j + y j + z j) := by
  rw [sepTokenFinset, Finset.sum_product, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrM : r < M := Finset.mem_range.mp hr
  rw [dite_eq_left hrM]
  exact sum_nonB_tripleCount x y z ⟨r, hrM⟩

private lemma prod_tripleCount_factorial {M : ℕ} (x y z : Fin M → ℕ) :
    ∏ p ∈ sepTokenFinset M, (tripleCount x y z p).factorial =
      ∏ j : Fin M, ((x j).factorial * (y j).factorial * (z j).factorial) := by
  rw [sepTokenFinset, Finset.prod_product, Finset.prod_fin_eq_prod_range]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hrM : r < M := Finset.mem_range.mp hr
  rw [dite_eq_left hrM]
  exact prod_nonB_tripleCount_factorial x y z ⟨r, hrM⟩

/-- Factorial characterization of `tripleMultinomial x y z`. -/
theorem tripleMultinomial_mul_prod_factorial {M : ℕ} (x y z : Fin M → ℕ) :
    tripleMultinomial x y z *
        (∏ j : Fin M, ((x j).factorial * (y j).factorial * (z j).factorial)) =
      (∑ j : Fin M, (x j + y j + z j)).factorial := by
  rw [tripleMultinomial, ← prod_tripleCount_factorial, ← sum_tripleCount, Nat.mul_comm]
  exact Nat.multinomial_spec (sepTokenFinset M) (tripleCount x y z)

/-- Sparse-support factorial characterization of `tripleMultinomial x y z` when
$x_j = y_j = z_j = 0$ outside a subset `S : Finset (Fin M)`. -/
theorem tripleMultinomial_mul_prod_factorial_subset {M : ℕ} {S : Finset (Fin M)}
    (x y z : Fin M → ℕ) (hsupp : ∀ j ∉ S, x j = 0 ∧ y j = 0 ∧ z j = 0) :
    tripleMultinomial x y z *
        (∏ j ∈ S, ((x j).factorial * (y j).factorial * (z j).factorial)) =
      (∑ j ∈ S, (x j + y j + z j)).factorial := by
  have hsum : (∑ j ∈ S, (x j + y j + z j)) = ∑ j : Fin M, (x j + y j + z j) := by
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
    obtain ⟨hx, hy, hz⟩ := hsupp j hj
    simp [hx, hy, hz]
  have hprod : (∏ j ∈ S, ((x j).factorial * (y j).factorial * (z j).factorial)) =
      ∏ j : Fin M, ((x j).factorial * (y j).factorial * (z j).factorial) := by
    refine Finset.prod_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
    obtain ⟨hx, hy, hz⟩ := hsupp j hj
    simp [hx, hy, hz]
  rw [hsum, hprod]
  exact tripleMultinomial_mul_prod_factorial x y z

/-- Two-state factorial characterization of `tripleMultinomial x 0 0`. -/
theorem tripleMultinomial_twoState {M : ℕ} (x : Fin M → ℕ) :
    tripleMultinomial x 0 0 * (∏ j : Fin M, (x j).factorial) = (∑ j : Fin M, x j).factorial := by
  simpa using tripleMultinomial_mul_prod_factorial x 0 0

/-- Finite set of separator-token lists realizing profile `(x, y, z)`. -/
def sepTokensOfProfile {M : ℕ} (x y z : Fin M → ℕ) : Finset (List SepToken) :=
  List.wordsWithCount (sepTokenFinset M) (tripleCount x y z)

lemma card_sepTokensOfProfile {M : ℕ} (x y z : Fin M → ℕ) :
    (sepTokensOfProfile x y z).card = tripleMultinomial x y z :=
  List.card_wordsWithCount (sepTokenFinset M) (tripleCount x y z)

lemma count_fst_of_mem_sepTokensOfProfile {M : ℕ} {x y z : Fin M → ℕ}
    {tokens : List SepToken} (htok : tokens ∈ sepTokensOfProfile x y z) (r : ℕ) :
    (tokens.map Prod.fst).count r =
      if hr : r < M then x ⟨r, hr⟩ + y ⟨r, hr⟩ + z ⟨r, hr⟩ else 0 := by
  obtain ⟨hsupp, hcnt⟩ := List.mem_wordsWithCount.mp htok
  by_cases hr : r < M
  · rw [dite_eq_left hr]
    have haux : ∀ ts : List SepToken, (∀ p ∈ ts, p ∈ sepTokenFinset M) →
        (ts.map Prod.fst).count r =
          ∑ a : {s : TrialState // s ≠ .B}, ts.count (r, a) := by
      intro ts hts
      induction ts with
      | nil => simp
      | cons p ps ih =>
        have hps : ∀ q ∈ ps, q ∈ sepTokenFinset M := fun q hq ↦ hts q (List.mem_cons_of_mem p hq)
        rw [List.map_cons, List.count_cons, ih hps]
        by_cases hpr : p.1 = r
        · have hcongr : ∀ a : {s : TrialState // s ≠ .B},
              (p :: ps).count (r, a) = ps.count (r, a) + if p.2 = a then 1 else 0 := by
            intro a
            by_cases hpa : p.2 = a
            · have hp_eq : p = (r, a) := Prod.ext hpr hpa
              subst hp_eq
              simp
            · have hp_ne : p ≠ (r, a) := fun h ↦ hpa (congrArg Prod.snd h)
              simp [List.count_cons_of_ne hp_ne, hpa]
          rw [Finset.sum_congr rfl (fun a _ ↦ hcongr a), Finset.sum_add_distrib]
          simp [hpr, Nat.add_comm]
        · have hcongr : ∀ a : {s : TrialState // s ≠ .B},
              (p :: ps).count (r, a) = ps.count (r, a) := fun a ↦
            List.count_cons_of_ne (fun h ↦ hpr (congrArg Prod.fst h))
          rw [Finset.sum_congr rfl (fun a _ ↦ hcongr a)]
          simp [hpr]
    rw [haux tokens hsupp]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_) |>.trans (sum_nonB_tripleCount x y z ⟨r, hr⟩)
    rw [count_beq_eq_count_dec]
    exact hcnt (r, a) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr, Finset.mem_univ a⟩)
  · rw [dite_eq_right hr]
    rw [List.count_eq_zero]
    intro hmem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
    exact hr (Finset.mem_range.mp (Finset.mem_product.mp (hsupp p hp)).1)

lemma length_reconstructFromTokens_of_mem_sepTokensOfProfile {M : ℕ} {x y z : Fin M → ℕ}
    {tokens : List SepToken} (htok : tokens ∈ sepTokensOfProfile x y z) (i : ℕ) :
    (List.reconstructFromTokens TrialState.B tokens i).length =
      (∑ j : Fin M, (j.1 + 1) * (x j + y j + z j)) + i := by
  rw [List.length_reconstructFromTokens]
  congr 1
  have hsupp := (List.mem_wordsWithCount.mp htok).1
  have haux : ∀ ts : List SepToken, (∀ p ∈ ts, p ∈ sepTokenFinset M) →
      (ts.map (fun p ↦ p.1 + 1)).sum = ∑ j : Fin M, (j.1 + 1) * (ts.map Prod.fst).count j.1 := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons p ps ih =>
      have hp : p ∈ sepTokenFinset M := hts p List.mem_cons_self
      have hps : ∀ q ∈ ps, q ∈ sepTokenFinset M := fun q hq ↦ hts q (List.mem_cons_of_mem p hq)
      have hpM : p.1 < M := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      rw [List.map_cons, List.sum_cons, ih hps]
      have hcongr : ∀ j : Fin M,
          (j.1 + 1) * ((p :: ps).map Prod.fst).count j.1 =
            (j.1 + 1) * (ps.map Prod.fst).count j.1 + if j = ⟨p.1, hpM⟩ then p.1 + 1 else 0 := by
        intro j
        by_cases hj : j = ⟨p.1, hpM⟩
        · subst hj; simp [Nat.mul_add]
        · have hne : p.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
          simp [List.count_cons_of_ne hne, hj]
      rw [Finset.sum_congr rfl (fun j _ ↦ hcongr j), Finset.sum_add_distrib]
      simp [Nat.add_comm]
  rw [haux tokens hsupp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [count_fst_of_mem_sepTokensOfProfile htok j.1, dite_eq_left j.2]

lemma counts_reconstructFromTokens_of_mem_sepTokensOfProfile {M : ℕ} {x y z : Fin M → ℕ}
    {tokens : List SepToken} (htok : tokens ∈ sepTokensOfProfile x y z) (i : ℕ) :
    (List.reconstructFromTokens TrialState.B tokens i).count .A = (∑ j : Fin M, x j) ∧
      (List.reconstructFromTokens TrialState.B tokens i).count .C = (∑ j : Fin M, y j) ∧
      (List.reconstructFromTokens TrialState.B tokens i).count .D = (∑ j : Fin M, z j) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.count_ne_reconstructFromTokens_product (by decide : TrialState.A ≠ TrialState.B)
      (Finset.mem_univ _) htok i, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrM : r < M := Finset.mem_range.mp hr
    simp [tripleCount, hrM]
  · rw [List.count_ne_reconstructFromTokens_product (by decide : TrialState.C ≠ TrialState.B)
      (Finset.mem_univ _) htok i, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrM : r < M := Finset.mem_range.mp hr
    simp [tripleCount, hrM]
  · rw [List.count_ne_reconstructFromTokens_product (by decide : TrialState.D ≠ TrialState.B)
      (Finset.mem_univ _) htok i, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrM : r < M := Finset.mem_range.mp hr
    simp [tripleCount, hrM]

/-- Every separator-token list `tokens` with all run lengths `< M` belongs to
`sepTokensOfProfile x y z` for its empirical symbol-count profile `(x, y, z)`. -/
theorem exists_sepProfile_of_lt {M : ℕ} (tokens : List SepToken)
    (hM : ∀ p ∈ tokens, p.1 < M) :
    ∃ x y z : Fin M → ℕ, tokens ∈ sepTokensOfProfile x y z := by
  refine ⟨fun j ↦ tokens.count (j.1, ⟨.A, by decide⟩),
    fun j ↦ tokens.count (j.1, ⟨.C, by decide⟩),
    fun j ↦ tokens.count (j.1, ⟨.D, by decide⟩), ?_⟩
  rw [sepTokensOfProfile, List.mem_wordsWithCount]
  refine ⟨fun p hp ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hM p hp), Finset.mem_univ _⟩,
    ?_⟩
  rintro ⟨r, ⟨s, hs⟩⟩ hp
  have hrM : r < M := Finset.mem_range.mp (Finset.mem_product.mp hp).1
  rw [← count_beq_eq_count_dec]
  cases s with
  | A => simp [tripleCount, hrM]
  | B => exact absurd rfl hs
  | C => simp [tripleCount, hrM]
  | D => simp [tripleCount, hrM]

private lemma reconstructFromTokens_inj {t₁ t₂ : List SepToken} {i₁ i₂ : ℕ}
    (h : List.reconstructFromTokens TrialState.B t₁ i₁ =
      List.reconstructFromTokens TrialState.B t₂ i₂) : t₁ = t₂ ∧ i₁ = i₂ := by
  have heq := congrArg (List.separatorTokenEquiv TrialState.B) h
  rw [List.separatorTokenEquiv_apply, List.separatorTokenEquiv_apply,
    List.separatorTokens_reconstructFromTokens, List.trailingRun_reconstructFromTokens,
    List.separatorTokens_reconstructFromTokens, List.trailingRun_reconstructFromTokens] at heq
  exact Prod.mk.inj heq

private lemma pairwiseDisjoint_tripleFiber {M : ℕ} {τ : Type}
    (s : Finset ((Fin M → ℕ) × (Fin M → ℕ) × (Fin M → ℕ)))
    (S : (Fin M → ℕ) × (Fin M → ℕ) × (Fin M → ℕ) → Finset (List τ))
    (f : List τ → List TrialState) (hf : Function.Injective f)
    (huniq : ∀ {p₁ p₂ t}, t ∈ S p₁ → t ∈ S p₂ → p₁ = p₂) :
    Set.PairwiseDisjoint (↑s : Set ((Fin M → ℕ) × (Fin M → ℕ) × (Fin M → ℕ)))
      fun p ↦ (S p).attach.map ⟨fun tok ↦ f tok.1, fun _ _ hab ↦ Subtype.ext (hf hab)⟩ := by
  intro p₁ _ p₂ _ hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro w hw₁ hw₂
  simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hw₁ hw₂
  obtain ⟨t₁, ht₁, rfl⟩ := hw₁
  obtain ⟨t₂, ht₂, heq⟩ := hw₂
  obtain rfl : t₁ = t₂ := hf heq.symm
  exact hne (huniq ht₁ ht₂)

/-- **Master Fiber-Counting Theorem (Separator Tokens)**: evaluates the probability sum of any
predicate `Q` on length-`n` words in terms of `tripleMultinomial` and `ratioWeight`. -/
theorem sum_sepToken_fibers {Pa Pb Pc Pd : ℝ} (hPb : 0 < Pb) (n M : ℕ) (I : Finset ℕ)
    (R : ℕ → (Fin M → ℕ) → (Fin M → ℕ) → (Fin M → ℕ) → Prop)
    [∀ i, DecidablePred fun p : (Fin M → ℕ) × (Fin M → ℕ) × (Fin M → ℕ) ↦ R i p.1 p.2.1 p.2.2]
    (Q : List TrialState → Prop) [DecidablePred Q]
    (hR_len : ∀ i ∈ I, ∀ x y z, R i x y z →
      (∑ j : Fin M, (j.1 + 1) * (x j + y j + z j)) + i = n)
    (hiff : ∀ (tokens : List SepToken) (i : ℕ),
      (List.reconstructFromTokens TrialState.B tokens i).length = n →
        (Q (List.reconstructFromTokens TrialState.B tokens i) ↔
          ∃ (_hi : i ∈ I) (x y z : Fin M → ℕ),
            tokens ∈ sepTokensOfProfile x y z ∧ R i x y z)) :
    (∑ w ∈ (List.wordsOfLength TrialState n).filter Q,
        Pa ^ (w.count .A) * Pb ^ (w.count .B) * Pc ^ (w.count .C) * Pd ^ (w.count .D)) =
      Pb ^ n * ∑ i ∈ I, ∑ p ∈ tripleProfiles M n (R i),
        (tripleMultinomial p.1 p.2.1 p.2.2 : ℝ) *
          ratioWeight Pa Pb Pc Pd (∑ j, p.1 j) (∑ j, p.2.1 j) (∑ j, p.2.2 j) := by
  classical
  let weight : List TrialState → ℝ := fun w ↦
    Pa ^ (w.count .A) * Pb ^ (w.count .B) * Pc ^ (w.count .C) * Pd ^ (w.count .D)
  let fiber : (i : ℕ) → (Fin M → ℕ) × (Fin M → ℕ) × (Fin M → ℕ) → Finset (List TrialState) :=
    fun i p ↦ (sepTokensOfProfile p.1 p.2.1 p.2.2).attach.map
      ⟨fun tok ↦ List.reconstructFromTokens TrialState.B tok.1 i,
        fun a b hab ↦ Subtype.ext (reconstructFromTokens_inj hab).1⟩
  have hpart : (List.wordsOfLength TrialState n).filter Q =
      I.biUnion fun i ↦ (tripleProfiles M n (R i)).biUnion fun p ↦ fiber i p := by
    ext w
    simp only [Finset.mem_filter, List.mem_wordsOfLength, Finset.mem_biUnion, fiber,
      Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨hlen, hQ⟩
      set i := List.trailingRun TrialState.B w
      have hw : List.reconstructFromTokens TrialState.B (List.separatorTokens TrialState.B w) i =
          w := List.reconstructFromTokens_separatorTokens TrialState.B w
      rw [← hw] at hlen hQ
      obtain ⟨hi, x, y, z, htok, hR⟩ := (hiff _ _ hlen).mp hQ
      have hp_mem : (x, y, z) ∈ tripleProfiles M n (R i) := by
        rw [mem_tripleProfiles_of_weighted_le fun x' y' z' hR' ↦ by
          have := hR_len i hi x' y' z' hR'; omega]
        exact hR
      exact ⟨i, hi, (x, y, z), hp_mem, List.separatorTokens TrialState.B w, htok, hw⟩
    · rintro ⟨i, hi, ⟨x, y, z⟩, hp_mem, tokens, htok, rfl⟩
      have hR : R i x y z := by
        rwa [mem_tripleProfiles_of_weighted_le fun x' y' z' hR' ↦ by
          have := hR_len i hi x' y' z' hR'; omega] at hp_mem
      have hlen : (List.reconstructFromTokens TrialState.B tokens i).length = n := by
        rw [length_reconstructFromTokens_of_mem_sepTokensOfProfile htok i]
        exact hR_len i hi x y z hR
      exact ⟨hlen, (hiff tokens i hlen).mpr ⟨hi, x, y, z, htok, hR⟩⟩
  have hdisj_i : Set.PairwiseDisjoint (↑I : Set ℕ)
      (fun i ↦ (tripleProfiles M n (R i)).biUnion fun p ↦ fiber i p) := by
    intro i₁ _ i₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_biUnion, fiber, Finset.mem_map, Finset.mem_attach, true_and,
      Subtype.exists] at hw₁ hw₂
    obtain ⟨_, _, t₁, _, rfl⟩ := hw₁
    obtain ⟨_, _, t₂, _, heq⟩ := hw₂
    exact hne (reconstructFromTokens_inj heq).2.symm
  rw [hpart, Finset.sum_biUnion hdisj_i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hdisj_p : Set.PairwiseDisjoint (↑(tripleProfiles M n (R i)) :
      Set ((Fin M → ℕ) × (Fin M → ℕ) × (Fin M → ℕ))) (fiber i) :=
    pairwiseDisjoint_tripleFiber (tripleProfiles M n (R i))
      (fun p ↦ sepTokensOfProfile p.1 p.2.1 p.2.2)
      (fun tok ↦ List.reconstructFromTokens TrialState.B tok i)
      (fun _ _ hab ↦ (reconstructFromTokens_inj hab).1)
      fun {p₁ p₂ t} ht₁ ht₂ ↦ by
        rcases p₁ with ⟨x₁, y₁, z₁⟩; rcases p₂ with ⟨x₂, y₂, z₂⟩
        have hx : x₁ = x₂ := funext fun j ↦ by
          have h1 := (List.mem_wordsWithCount.mp ht₁).2 (j.1, ⟨.A, by decide⟩)
            (Finset.mem_product.mpr ⟨Finset.mem_range.mpr j.2, Finset.mem_univ _⟩)
          have h2 := (List.mem_wordsWithCount.mp ht₂).2 (j.1, ⟨.A, by decide⟩)
            (Finset.mem_product.mpr ⟨Finset.mem_range.mpr j.2, Finset.mem_univ _⟩)
          simpa [tripleCount, j.2] using h1.symm.trans h2
        have hy : y₁ = y₂ := funext fun j ↦ by
          have h1 := (List.mem_wordsWithCount.mp ht₁).2 (j.1, ⟨.C, by decide⟩)
            (Finset.mem_product.mpr ⟨Finset.mem_range.mpr j.2, Finset.mem_univ _⟩)
          have h2 := (List.mem_wordsWithCount.mp ht₂).2 (j.1, ⟨.C, by decide⟩)
            (Finset.mem_product.mpr ⟨Finset.mem_range.mpr j.2, Finset.mem_univ _⟩)
          simpa [tripleCount, j.2] using h1.symm.trans h2
        have hz : z₁ = z₂ := funext fun j ↦ by
          have h1 := (List.mem_wordsWithCount.mp ht₁).2 (j.1, ⟨.D, by decide⟩)
            (Finset.mem_product.mpr ⟨Finset.mem_range.mpr j.2, Finset.mem_univ _⟩)
          have h2 := (List.mem_wordsWithCount.mp ht₂).2 (j.1, ⟨.D, by decide⟩)
            (Finset.mem_product.mpr ⟨Finset.mem_range.mpr j.2, Finset.mem_univ _⟩)
          simpa [tripleCount, j.2] using h1.symm.trans h2
        subst hx hy hz; rfl
  rw [Finset.sum_biUnion hdisj_p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨x, y, z⟩ hp_mem ↦ ?_
  have hR : R i x y z := by
    rwa [mem_tripleProfiles_of_weighted_le fun x' y' z' hR' ↦ by
      have := hR_len i hi x' y' z' hR'; omega] at hp_mem
  dsimp only [fiber]
  rw [Finset.sum_map]
  have hsum_eq : ∑ tok ∈ (sepTokensOfProfile x y z).attach,
      weight (List.reconstructFromTokens TrialState.B tok.1 i) =
        ∑ _tok ∈ (sepTokensOfProfile x y z).attach,
          (Pb ^ n * ratioWeight Pa Pb Pc Pd (∑ j, x j) (∑ j, y j) (∑ j, z j)) := by
    refine Finset.sum_congr rfl fun tok _ ↦ ?_
    have hlen : (List.reconstructFromTokens TrialState.B tok.1 i).length = n := by
      rw [length_reconstructFromTokens_of_mem_sepTokensOfProfile tok.2 i]
      exact hR_len i hi x y z hR
    obtain ⟨hcA, hcC, hcD⟩ := counts_reconstructFromTokens_of_mem_sepTokensOfProfile tok.2 i
    dsimp only [weight]
    rw [word_prob_eq_pb_pow_mul_ratioWeight hPb, hlen, hcA, hcC, hcD]
  change ∑ tok ∈ (sepTokensOfProfile x y z).attach,
    weight (List.reconstructFromTokens TrialState.B tok.1 i) = _
  rw [hsum_eq, Finset.sum_const, Finset.card_attach, card_sepTokensOfProfile, nsmul_eq_mul]
  ring

/-! ### 4. Order-`k` Split-Block Multinomial Coefficients and Fiber Sums -/

/-- Token multiplicity function on `List.OrderKToken TrialState .B k` induced by profiles
`x, y, z : Fin k → ℕ` and pure-block multiplicity `cNone : ℕ`. -/
def orderKCount {k : ℕ} (x y z : Fin k → ℕ) (cNone : ℕ) :
    List.OrderKToken TrialState .B k → ℕ
  | none => cNone
  | some (rem, a) =>
    match a.1 with
    | .A => x rem
    | .C => y rem
    | .D => z rem
    | .B => 0

/-- The $(3k+1)$-nomial coefficient
$\binom{\sum_{t=1}^k (x_t + y_t + z_t) + c_{\mathrm{none}}}
{x_1, \dots, x_k, y_1, \dots, y_k, z_1, \dots, z_k, c_{\mathrm{none}}}$. -/
def orderKMultinomial {k : ℕ} (x y z : Fin k → ℕ) (cNone : ℕ) : ℕ :=
  Nat.multinomial Finset.univ (orderKCount x y z cNone)

private lemma sum_orderKCount {k : ℕ} (x y z : Fin k → ℕ) (cNone : ℕ) :
    ∑ tok : List.OrderKToken TrialState .B k, orderKCount x y z cNone tok =
      (∑ j : Fin k, (x j + y j + z j)) + cNone := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have hinner : ∀ j : Fin k,
      (∑ a : {s : TrialState // s ≠ .B}, orderKCount x y z cNone (some (j, a))) =
        x j + y j + z j := by
    intro j
    refine (Fintype.sum_equiv nonBEquivFin3
      (fun a ↦ orderKCount x y z cNone (some (j, a)))
      (fun m ↦ orderKCount x y z cNone (some (j, nonBEquivFin3.symm m))) (fun a ↦ by simp)).trans ?_
    rw [Fin.sum_univ_three, nonBEquivFin3_symm_zero, nonBEquivFin3_symm_one,
      nonBEquivFin3_symm_two]
    simp [orderKCount, add_assoc]
  rw [Finset.sum_congr rfl (fun j _ ↦ hinner j)]
  simp only [orderKCount]
  omega

private lemma prod_orderKCount_factorial {k : ℕ} (x y z : Fin k → ℕ) (cNone : ℕ) :
    ∏ tok : List.OrderKToken TrialState .B k, (orderKCount x y z cNone tok).factorial =
      (∏ j : Fin k, ((x j).factorial * (y j).factorial * (z j).factorial)) * cNone.factorial := by
  rw [Fintype.prod_option, Fintype.prod_prod_type]
  have hinner : ∀ j : Fin k,
      (∏ a : {s : TrialState // s ≠ .B}, (orderKCount x y z cNone (some (j, a))).factorial) =
        (x j).factorial * (y j).factorial * (z j).factorial := by
    intro j
    refine (Fintype.prod_equiv nonBEquivFin3
      (fun a ↦ (orderKCount x y z cNone (some (j, a))).factorial)
      (fun m ↦ (orderKCount x y z cNone (some (j, nonBEquivFin3.symm m))).factorial)
      (fun a ↦ by simp)).trans ?_
    rw [Fin.prod_univ_three, nonBEquivFin3_symm_zero, nonBEquivFin3_symm_one,
      nonBEquivFin3_symm_two]
    simp [orderKCount, mul_assoc]
  rw [Finset.prod_congr rfl (fun j _ ↦ hinner j)]
  simp only [orderKCount]
  ring

/-- Factorial characterization of `orderKMultinomial x y z cNone`. -/
theorem orderKMultinomial_mul_prod_factorial {k : ℕ} (x y z : Fin k → ℕ) (cNone : ℕ) :
    orderKMultinomial x y z cNone *
        ((∏ j : Fin k, ((x j).factorial * (y j).factorial * (z j).factorial)) *
          cNone.factorial) =
      ((∑ j : Fin k, (x j + y j + z j)) + cNone).factorial := by
  rw [orderKMultinomial, ← prod_orderKCount_factorial, ← sum_orderKCount, Nat.mul_comm]
  exact Nat.multinomial_spec Finset.univ (orderKCount x y z cNone)

/-- Two-state factorial characterization of `orderKMultinomial x 0 0 cNone`. -/
theorem orderKMultinomial_twoState {k : ℕ} (x : Fin k → ℕ) (cNone : ℕ) :
    orderKMultinomial x 0 0 cNone * ((∏ j : Fin k, (x j).factorial) * cNone.factorial) =
      ((∑ j : Fin k, x j) + cNone).factorial := by
  simpa using orderKMultinomial_mul_prod_factorial x 0 0 cNone

/-- Finite set of order-`k` split-block token lists realizing `(x, y, z)` and `cNone`. -/
def orderKTokensOfProfile {k : ℕ} (x y z : Fin k → ℕ) (cNone : ℕ) :
    Finset (List (List.OrderKToken TrialState .B k)) :=
  List.wordsWithCount Finset.univ (orderKCount x y z cNone)

lemma card_orderKTokensOfProfile {k : ℕ} (x y z : Fin k → ℕ) (cNone : ℕ) :
    (orderKTokensOfProfile x y z cNone).card = orderKMultinomial x y z cNone :=
  List.card_wordsWithCount Finset.univ (orderKCount x y z cNone)

lemma count_none_of_mem_orderKTokensOfProfile {k : ℕ} {x y z : Fin k → ℕ} {cNone : ℕ}
    {tokens : List (List.OrderKToken TrialState .B k)}
    (htok : tokens ∈ orderKTokensOfProfile x y z cNone) :
    tokens.count none = cNone := by
  rw [count_beq_eq_count_dec]
  simpa [orderKCount] using (List.mem_wordsWithCount.mp htok).2 none (Finset.mem_univ none)

lemma length_reconstructOrderK_of_mem_orderKTokensOfProfile {k : ℕ} {x y z : Fin k → ℕ}
    {cNone : ℕ} {tokens : List (List.OrderKToken TrialState .B k)}
    (htok : tokens ∈ orderKTokensOfProfile x y z cNone) (i : Fin k) :
    (List.reconstructOrderK TrialState.B tokens i).length =
      (∑ j : Fin k, (j.1 + 1) * (x j + y j + z j)) + k * cNone + i.1 := by
  rw [List.length_reconstructOrderK]
  congr 1
  have hcnt := (List.mem_wordsWithCount.mp htok).2
  have haux : ∀ ts : List (List.OrderKToken TrialState .B k),
      (ts.map (Option.elim · k fun p ↦ p.1.1 + 1)).sum =
        (∑ tok : List.OrderKToken TrialState .B k,
          ts.count tok * Option.elim tok k fun p ↦ p.1.1 + 1) := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ps ih =>
      rw [List.map_cons, List.sum_cons, ih]
      have hcongr : ∀ tok : List.OrderKToken TrialState .B k,
          (t :: ps).count tok * (Option.elim tok k fun p ↦ p.1.1 + 1) =
            ps.count tok * (Option.elim tok k fun p ↦ p.1.1 + 1) +
              if tok = t then (Option.elim t k fun p ↦ p.1.1 + 1) else 0 := by
        intro tok
        by_cases htok_eq : tok = t
        · subst htok_eq; simp [Nat.add_mul]
        · simp [List.count_cons_of_ne (Ne.symm htok_eq), htok_eq]
      rw [Finset.sum_congr rfl (fun tok _ ↦ hcongr tok), Finset.sum_add_distrib]
      simp [Nat.add_comm]
  rw [haux tokens]
  have hcongr : ∀ tok : List.OrderKToken TrialState .B k,
      tokens.count tok * (Option.elim tok k fun p ↦ p.1.1 + 1) =
        orderKCount x y z cNone tok * (Option.elim tok k fun p ↦ p.1.1 + 1) := fun tok ↦ by
    rw [count_beq_eq_count_dec, hcnt tok (Finset.mem_univ tok)]
  rw [Finset.sum_congr rfl (fun tok _ ↦ hcongr tok), Fintype.sum_option, Fintype.sum_prod_type]
  have hinner : ∀ j : Fin k,
      (∑ a : {s : TrialState // s ≠ .B},
        orderKCount x y z cNone (some (j, a)) * (j.1 + 1)) =
        (j.1 + 1) * (x j + y j + z j) := by
    intro j
    refine (Fintype.sum_equiv nonBEquivFin3
      (fun a ↦ orderKCount x y z cNone (some (j, a)) * (j.1 + 1))
      (fun m ↦ orderKCount x y z cNone (some (j, nonBEquivFin3.symm m)) * (j.1 + 1))
      (fun a ↦ by simp)).trans ?_
    rw [Fin.sum_univ_three, nonBEquivFin3_symm_zero, nonBEquivFin3_symm_one,
      nonBEquivFin3_symm_two]
    simp only [orderKCount]
    ring
  simp only [Option.elim_some, Option.elim_none]
  rw [Finset.sum_congr rfl (fun j _ ↦ hinner j)]
  simp only [orderKCount]
  ring

private lemma count_ne_reconstructOrderK_of_mem {k : ℕ}
    (tokens : List (List.OrderKToken TrialState .B k)) {a : TrialState} (ha : a ≠ .B)
    (i : Fin k) :
    (List.reconstructOrderK TrialState.B tokens i).count a =
      ∑ j : Fin k, tokens.count (some (j, ⟨a, ha⟩)) := by
  rw [List.count_ne_reconstructOrderK ha]
  induction tokens with
  | nil => simp
  | cons t ps ih =>
    rw [List.filter_cons]
    cases t with
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [List.count_cons_of_ne (by simp)]
    | some pa =>
      rcases pa with ⟨rem, q⟩
      by_cases hqa : q.1 = a
      · have hq_eq : q = ⟨a, ha⟩ := Subtype.ext hqa
        subst hq_eq
        simp only [decide_true, ↓reduceIte, List.length_cons, ih]
        have hcongr : ∀ j : Fin k,
            (some (rem, ⟨a, ha⟩) :: ps).count (some (j, ⟨a, ha⟩)) =
              ps.count (some (j, ⟨a, ha⟩)) + if j = rem then 1 else 0 := by
          intro j
          by_cases hj : j = rem
          · subst hj; simp
          · have hne : (some (rem, ⟨a, ha⟩) : List.OrderKToken TrialState .B k) ≠
                some (j, ⟨a, ha⟩) := fun h ↦ hj (Prod.mk.inj (Option.some.inj h)).1.symm
            simp [List.count_cons_of_ne hne, hj]
        rw [Finset.sum_congr rfl (fun j _ ↦ hcongr j), Finset.sum_add_distrib]
        simp [Nat.add_comm]
      · simp only [hqa, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hne : (some (rem, q) : List.OrderKToken TrialState .B k) ≠
            some (j, ⟨a, ha⟩) := fun h ↦
          hqa (congrArg Subtype.val (Prod.mk.inj (Option.some.inj h)).2)
        rw [List.count_cons_of_ne hne]

lemma counts_reconstructOrderK_of_mem_orderKTokensOfProfile {k : ℕ} {x y z : Fin k → ℕ}
    {cNone : ℕ} {tokens : List (List.OrderKToken TrialState .B k)}
    (htok : tokens ∈ orderKTokensOfProfile x y z cNone) (i : Fin k) :
    (List.reconstructOrderK TrialState.B tokens i).count .A = (∑ j : Fin k, x j) ∧
      (List.reconstructOrderK TrialState.B tokens i).count .C = (∑ j : Fin k, y j) ∧
      (List.reconstructOrderK TrialState.B tokens i).count .D = (∑ j : Fin k, z j) := by
  have hcnt := (List.mem_wordsWithCount.mp htok).2
  refine ⟨?_, ?_, ?_⟩
  · rw [count_ne_reconstructOrderK_of_mem tokens (by decide : TrialState.A ≠ TrialState.B) i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [count_beq_eq_count_dec]
    simpa [orderKCount] using hcnt (some (j, ⟨.A, by decide⟩)) (Finset.mem_univ _)
  · rw [count_ne_reconstructOrderK_of_mem tokens (by decide : TrialState.C ≠ TrialState.B) i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [count_beq_eq_count_dec]
    simpa [orderKCount] using hcnt (some (j, ⟨.C, by decide⟩)) (Finset.mem_univ _)
  · rw [count_ne_reconstructOrderK_of_mem tokens (by decide : TrialState.D ≠ TrialState.B) i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [count_beq_eq_count_dec]
    simpa [orderKCount] using hcnt (some (j, ⟨.D, by decide⟩)) (Finset.mem_univ _)

/-- Every order-`k` token list belongs to `orderKTokensOfProfile x y z (tokens.count none)` for
its empirical profile `(x, y, z)`. -/
theorem exists_orderKProfile {k : ℕ} (tokens : List (List.OrderKToken TrialState .B k)) :
    ∃ x y z : Fin k → ℕ, tokens ∈ orderKTokensOfProfile x y z (tokens.count none) := by
  refine ⟨fun j ↦ tokens.count (some (j, ⟨.A, by decide⟩)),
    fun j ↦ tokens.count (some (j, ⟨.C, by decide⟩)),
    fun j ↦ tokens.count (some (j, ⟨.D, by decide⟩)), ?_⟩
  rw [orderKTokensOfProfile, List.mem_wordsWithCount]
  refine ⟨fun t _ ↦ Finset.mem_univ t, ?_⟩
  rintro (none | ⟨rem, ⟨s, hs⟩⟩) _
  · rw [← count_beq_eq_count_dec]; rfl
  · rw [← count_beq_eq_count_dec]
    cases s with
    | A => rfl
    | B => exact absurd rfl hs
    | C => rfl
    | D => rfl

private lemma orderKProfile_unique {k : ℕ} {x₁ y₁ z₁ x₂ y₂ z₂ : Fin k → ℕ} {c₁ c₂ : ℕ}
    {tokens : List (List.OrderKToken TrialState .B k)}
    (ht₁ : tokens ∈ orderKTokensOfProfile x₁ y₁ z₁ c₁)
    (ht₂ : tokens ∈ orderKTokensOfProfile x₂ y₂ z₂ c₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_, funext fun j ↦ ?_⟩
  · have h1 := (List.mem_wordsWithCount.mp ht₁).2 (some (j, ⟨.A, by decide⟩)) (Finset.mem_univ _)
    have h2 := (List.mem_wordsWithCount.mp ht₂).2 (some (j, ⟨.A, by decide⟩)) (Finset.mem_univ _)
    simpa [orderKCount] using h1.symm.trans h2
  · have h1 := (List.mem_wordsWithCount.mp ht₁).2 (some (j, ⟨.C, by decide⟩)) (Finset.mem_univ _)
    have h2 := (List.mem_wordsWithCount.mp ht₂).2 (some (j, ⟨.C, by decide⟩)) (Finset.mem_univ _)
    simpa [orderKCount] using h1.symm.trans h2
  · have h1 := (List.mem_wordsWithCount.mp ht₁).2 (some (j, ⟨.D, by decide⟩)) (Finset.mem_univ _)
    have h2 := (List.mem_wordsWithCount.mp ht₂).2 (some (j, ⟨.D, by decide⟩)) (Finset.mem_univ _)
    simpa [orderKCount] using h1.symm.trans h2

/-- **Master Fiber-Counting Theorem (Order-`k` Split-Block Tokens)**: evaluates the probability
sum of any predicate `Q` on length-`n` words via `orderKMultinomial` and `ratioWeight`. -/
theorem sum_orderKToken_fibers {Pa Pb Pc Pd : ℝ} (hPb : 0 < Pb) {k : ℕ} (hk : 0 < k)
    (n cNone : ℕ) (R : Fin k → (Fin k → ℕ) → (Fin k → ℕ) → (Fin k → ℕ) → Prop)
    [∀ i, DecidablePred fun p : (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → ℕ) ↦ R i p.1 p.2.1 p.2.2]
    (Q : List TrialState → Prop) [DecidablePred Q]
    (hR_len : ∀ (i : Fin k) x y z, R i x y z →
      (∑ j : Fin k, (j.1 + 1) * (x j + y j + z j)) + k * cNone + i.1 = n)
    (hiff : ∀ (tokens : List (List.OrderKToken TrialState .B k)) (i : Fin k),
      (List.reconstructOrderK TrialState.B tokens i).length = n →
        (Q (List.reconstructOrderK TrialState.B tokens i) ↔
          ∃ x y z : Fin k → ℕ, tokens ∈ orderKTokensOfProfile x y z cNone ∧ R i x y z)) :
    (∑ w ∈ (List.wordsOfLength TrialState n).filter Q,
        Pa ^ (w.count .A) * Pb ^ (w.count .B) * Pc ^ (w.count .C) * Pd ^ (w.count .D)) =
      Pb ^ n * ∑ i : Fin k, ∑ p ∈ tripleProfiles k n (R i),
        (orderKMultinomial p.1 p.2.1 p.2.2 cNone : ℝ) *
          ratioWeight Pa Pb Pc Pd (∑ j, p.1 j) (∑ j, p.2.1 j) (∑ j, p.2.2 j) := by
  classical
  let weight : List TrialState → ℝ := fun w ↦
    Pa ^ (w.count .A) * Pb ^ (w.count .B) * Pc ^ (w.count .C) * Pd ^ (w.count .D)
  let fiber : Fin k → (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → ℕ) → Finset (List TrialState) :=
    fun i p ↦ (orderKTokensOfProfile p.1 p.2.1 p.2.2 cNone).attach.map
      ⟨fun tok ↦ List.reconstructOrderK TrialState.B tok.1 i,
        fun a b hab ↦ Subtype.ext
          (Prod.mk.inj ((List.orderKTokenEquiv TrialState.B hk).symm.injective
            (by simpa using hab))).1⟩
  have hpart : (List.wordsOfLength TrialState n).filter Q =
      Finset.univ.biUnion fun i : Fin k ↦ (tripleProfiles k n (R i)).biUnion fun p ↦ fiber i p := by
    ext w
    simp only [Finset.mem_filter, List.mem_wordsOfLength, Finset.mem_biUnion, Finset.mem_univ,
      true_and, fiber, Finset.mem_map, Finset.mem_attach, Subtype.exists]
    constructor
    · rintro ⟨hlen, hQ⟩
      set enc := List.encodeOrderK TrialState.B hk w
      have hw : List.reconstructOrderK TrialState.B enc.1 enc.2 = w :=
        List.reconstructOrderK_encodeOrderK TrialState.B hk w
      rw [← hw] at hlen hQ
      obtain ⟨x, y, z, htok, hR⟩ := (hiff enc.1 enc.2 hlen).mp hQ
      have hp_mem : (x, y, z) ∈ tripleProfiles k n (R enc.2) := by
        rw [mem_tripleProfiles_of_weighted_le fun x' y' z' hR' ↦ by
          have := hR_len enc.2 x' y' z' hR'; omega]
        exact hR
      exact ⟨enc.2, (x, y, z), hp_mem, enc.1, htok, hw⟩
    · rintro ⟨i, ⟨x, y, z⟩, hp_mem, tokens, htok, rfl⟩
      have hR : R i x y z := by
        rwa [mem_tripleProfiles_of_weighted_le fun x' y' z' hR' ↦ by
          have := hR_len i x' y' z' hR'; omega] at hp_mem
      have hlen : (List.reconstructOrderK TrialState.B tokens i).length = n := by
        rw [length_reconstructOrderK_of_mem_orderKTokensOfProfile htok i]
        exact hR_len i x y z hR
      exact ⟨hlen, (hiff tokens i hlen).mpr ⟨x, y, z, htok, hR⟩⟩
  have hdisj_i : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set (Fin k))
      (fun i ↦ (tripleProfiles k n (R i)).biUnion fun p ↦ fiber i p) := by
    intro i₁ _ i₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_biUnion, fiber, Finset.mem_map, Finset.mem_attach, true_and,
      Subtype.exists] at hw₁ hw₂
    obtain ⟨_, _, t₁, _, rfl⟩ := hw₁
    obtain ⟨_, _, t₂, _, heq⟩ := hw₂
    change List.reconstructOrderK TrialState.B t₂ i₂ =
      List.reconstructOrderK TrialState.B t₁ i₁ at heq
    have heq' := (Prod.mk.inj ((List.orderKTokenEquiv TrialState.B hk).symm.injective
      (by simpa using heq))).2
    exact hne heq'.symm
  rw [hpart, Finset.sum_biUnion hdisj_i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdisj_p : Set.PairwiseDisjoint (↑(tripleProfiles k n (R i)) :
      Set ((Fin k → ℕ) × (Fin k → ℕ) × (Fin k → ℕ))) (fiber i) :=
    pairwiseDisjoint_tripleFiber (tripleProfiles k n (R i))
      (fun p ↦ orderKTokensOfProfile p.1 p.2.1 p.2.2 cNone)
      (fun tok ↦ List.reconstructOrderK TrialState.B tok i)
      (fun _ _ hab ↦
        (Prod.mk.inj ((List.orderKTokenEquiv TrialState.B hk).symm.injective
          (by simpa using hab))).1)
      fun {p₁ p₂ t} ht₁ ht₂ ↦ by
        rcases p₁ with ⟨x₁, y₁, z₁⟩; rcases p₂ with ⟨x₂, y₂, z₂⟩
        obtain ⟨hx, hy, hz⟩ := orderKProfile_unique ht₁ ht₂
        subst hx hy hz; rfl
  rw [Finset.sum_biUnion hdisj_p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨x, y, z⟩ hp_mem ↦ ?_
  have hR : R i x y z := by
    rwa [mem_tripleProfiles_of_weighted_le fun x' y' z' hR' ↦ by
      have := hR_len i x' y' z' hR'; omega] at hp_mem
  dsimp only [fiber]
  rw [Finset.sum_map]
  have hsum_eq : ∑ tok ∈ (orderKTokensOfProfile x y z cNone).attach,
      weight (List.reconstructOrderK TrialState.B tok.1 i) =
        ∑ _tok ∈ (orderKTokensOfProfile x y z cNone).attach,
          (Pb ^ n * ratioWeight Pa Pb Pc Pd (∑ j, x j) (∑ j, y j) (∑ j, z j)) := by
    refine Finset.sum_congr rfl fun tok _ ↦ ?_
    have hlen : (List.reconstructOrderK TrialState.B tok.1 i).length = n := by
      rw [length_reconstructOrderK_of_mem_orderKTokensOfProfile tok.2 i]
      exact hR_len i x y z hR
    obtain ⟨hcA, hcC, hcD⟩ := counts_reconstructOrderK_of_mem_orderKTokensOfProfile tok.2 i
    dsimp only [weight]
    rw [word_prob_eq_pb_pow_mul_ratioWeight hPb, hlen, hcA, hcC, hcD]
  change ∑ tok ∈ (orderKTokensOfProfile x y z cNone).attach,
    weight (List.reconstructOrderK TrialState.B tok.1 i) = _
  rw [hsum_eq, Finset.sum_const, Finset.card_attach, card_orderKTokensOfProfile, nsmul_eq_mul]
  ring

/-- **Master Fiber-Counting Theorem (Order-`k` Waiting-Time Renewal)**: evaluates the
probability sum of any waiting-time prefix predicate `Q` on length-`n` words via
`orderKMultinomial` and `ratioWeight`. -/
theorem sum_orderKWaiting_fibers {Pa Pb Pc Pd : ℝ} (hPb : 0 < Pb) {k r : ℕ}
    (hk : 0 < k) (hr : 0 < r) (n : ℕ)
    (R : (Fin k → ℕ) → (Fin k → ℕ) → (Fin k → ℕ) → Prop)
    [DecidablePred fun p : (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → ℕ) ↦ R p.1 p.2.1 p.2.2]
    (Q : List TrialState → Prop) [DecidablePred Q]
    (hR_len : ∀ x y z, R x y z →
      (∑ j : Fin k, (j.1 + 1) * (x j + y j + z j)) + k * r = n)
    (hiff : ∀ w : List TrialState, w.length = n →
      (Q w ↔ ∃ (tokens : List (List.OrderKToken TrialState .B k)) (x y z : Fin k → ℕ),
        tokens ∈ orderKTokensOfProfile x y z (r - 1) ∧
          w = List.reconstructOrderK TrialState.B (tokens ++ [none]) ⟨0, hk⟩ ∧ R x y z)) :
    (∑ w ∈ (List.wordsOfLength TrialState n).filter Q,
        Pa ^ (w.count .A) * Pb ^ (w.count .B) * Pc ^ (w.count .C) * Pd ^ (w.count .D)) =
      Pb ^ n * ∑ p ∈ tripleProfiles k n R,
        (orderKMultinomial p.1 p.2.1 p.2.2 (r - 1) : ℝ) *
          ratioWeight Pa Pb Pc Pd (∑ j, p.1 j) (∑ j, p.2.1 j) (∑ j, p.2.2 j) := by
  classical
  let weight : List TrialState → ℝ := fun w ↦
    Pa ^ (w.count .A) * Pb ^ (w.count .B) * Pc ^ (w.count .C) * Pd ^ (w.count .D)
  have hinj : Function.Injective (fun tok : List (List.OrderKToken TrialState .B k) ↦
      List.reconstructOrderK TrialState.B (tok ++ [none]) ⟨0, hk⟩) := by
    intro t₁ t₂ heq
    have henc := congrArg (List.encodeOrderK TrialState.B hk) heq
    rw [List.encodeOrderK_reconstructOrderK, List.encodeOrderK_reconstructOrderK] at henc
    exact List.append_cancel_right (Prod.mk.inj henc).1
  let fiber : (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → ℕ) → Finset (List TrialState) :=
    fun p ↦ (orderKTokensOfProfile p.1 p.2.1 p.2.2 (r - 1)).attach.map
      ⟨fun tok ↦ List.reconstructOrderK TrialState.B (tok.1 ++ [none]) ⟨0, hk⟩,
        fun a b hab ↦ Subtype.ext (hinj hab)⟩
  have hpart : (List.wordsOfLength TrialState n).filter Q =
      (tripleProfiles k n R).biUnion fiber := by
    ext w
    simp only [Finset.mem_filter, List.mem_wordsOfLength, Finset.mem_biUnion, fiber,
      Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨hlen, hQ⟩
      obtain ⟨tokens, x, y, z, htok, hw, hR⟩ := (hiff w hlen).mp hQ
      have hp_mem : (x, y, z) ∈ tripleProfiles k n R := by
        rw [mem_tripleProfiles_of_weighted_le fun x' y' z' hR' ↦ by
          have := hR_len x' y' z' hR'; omega]
        exact hR
      exact ⟨(x, y, z), hp_mem, tokens, htok, hw.symm⟩
    · rintro ⟨⟨x, y, z⟩, hp_mem, tokens, htok, rfl⟩
      have hR : R x y z := by
        rwa [mem_tripleProfiles_of_weighted_le fun x' y' z' hR' ↦ by
          have := hR_len x' y' z' hR'; omega] at hp_mem
      have hlen : (List.reconstructOrderK TrialState.B (tokens ++ [none]) ⟨0, hk⟩).length = n := by
        rw [List.reconstructOrderK_append TrialState.B hk, List.length_append,
          length_reconstructOrderK_of_mem_orderKTokensOfProfile htok ⟨0, hk⟩]
        simp only [List.reconstructOrderK_cons_none, List.reconstructOrderK_nil,
          List.length_append, List.length_replicate, Nat.add_zero]
        have hkr : k * (r - 1) + k = k * r := by
          have hr1 : (r - 1) + 1 = r := Nat.sub_add_cancel hr
          calc k * (r - 1) + k = k * ((r - 1) + 1) := by ring
            _ = k * r := by rw [hr1]
        have hlenR := hR_len x y z hR
        omega
      exact ⟨hlen, (hiff _ hlen).mpr ⟨tokens, x, y, z, htok, rfl, hR⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(tripleProfiles k n R) :
      Set ((Fin k → ℕ) × (Fin k → ℕ) × (Fin k → ℕ))) fiber :=
    pairwiseDisjoint_tripleFiber (tripleProfiles k n R)
      (fun p ↦ orderKTokensOfProfile p.1 p.2.1 p.2.2 (r - 1))
      (fun tok ↦ List.reconstructOrderK TrialState.B (tok ++ [none]) ⟨0, hk⟩) hinj
      fun {p₁ p₂ t} ht₁ ht₂ ↦ by
        rcases p₁ with ⟨x₁, y₁, z₁⟩; rcases p₂ with ⟨x₂, y₂, z₂⟩
        obtain ⟨hx, hy, hz⟩ := orderKProfile_unique ht₁ ht₂
        subst hx hy hz; rfl
  rw [hpart, Finset.sum_biUnion hdisj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨x, y, z⟩ hp_mem ↦ ?_
  have hR : R x y z := by
    rwa [mem_tripleProfiles_of_weighted_le fun x' y' z' hR' ↦ by
      have := hR_len x' y' z' hR'; omega] at hp_mem
  dsimp only [fiber]
  rw [Finset.sum_map]
  have hsum_eq : ∑ tok ∈ (orderKTokensOfProfile x y z (r - 1)).attach,
      weight (List.reconstructOrderK TrialState.B (tok.1 ++ [none]) ⟨0, hk⟩) =
        ∑ _tok ∈ (orderKTokensOfProfile x y z (r - 1)).attach,
          (Pb ^ n * ratioWeight Pa Pb Pc Pd (∑ j, x j) (∑ j, y j) (∑ j, z j)) := by
    refine Finset.sum_congr rfl fun tok _ ↦ ?_
    have hrec_eq : List.reconstructOrderK TrialState.B (tok.1 ++ [none]) ⟨0, hk⟩ =
        List.reconstructOrderK TrialState.B tok.1 ⟨0, hk⟩ ++ List.replicate k .B := by
      rw [List.reconstructOrderK_append TrialState.B hk]; simp
    have hlen : (List.reconstructOrderK TrialState.B (tok.1 ++ [none]) ⟨0, hk⟩).length = n := by
      rw [hrec_eq, List.length_append, List.length_replicate,
        length_reconstructOrderK_of_mem_orderKTokensOfProfile tok.2 ⟨0, hk⟩]
      have hkr : k * (r - 1) + k = k * r := by
        have hr1 : (r - 1) + 1 = r := Nat.sub_add_cancel hr
        calc k * (r - 1) + k = k * ((r - 1) + 1) := by ring
          _ = k * r := by rw [hr1]
      have hlenR := hR_len x y z hR
      have h0 : (⟨0, hk⟩ : Fin k).1 = 0 := rfl
      rw [h0] at *
      omega
    obtain ⟨hcA, hcC, hcD⟩ := counts_reconstructOrderK_of_mem_orderKTokensOfProfile tok.2 ⟨0, hk⟩
    have hcA' : (List.reconstructOrderK TrialState.B (tok.1 ++ [none]) ⟨0, hk⟩).count .A =
        ∑ j, x j := by
      rw [hrec_eq, List.count_append, List.count_replicate]
      simp [hcA]
    have hcC' : (List.reconstructOrderK TrialState.B (tok.1 ++ [none]) ⟨0, hk⟩).count .C =
        ∑ j, y j := by
      rw [hrec_eq, List.count_append, List.count_replicate]
      simp [hcC]
    have hcD' : (List.reconstructOrderK TrialState.B (tok.1 ++ [none]) ⟨0, hk⟩).count .D =
        ∑ j, z j := by
      rw [hrec_eq, List.count_append, List.count_replicate]
      simp [hcD]
    dsimp only [weight]
    rw [word_prob_eq_pb_pow_mul_ratioWeight hPb, hlen, hcA', hcC', hcD']
  change ∑ tok ∈ (orderKTokensOfProfile x y z (r - 1)).attach,
    weight (List.reconstructOrderK TrialState.B (tok.1 ++ [none]) ⟨0, hk⟩) = _
  rw [hsum_eq, Finset.sum_const, Finset.card_attach, card_orderKTokensOfProfile, nsmul_eq_mul]
  ring

/-- Collapse of a `tripleProfiles k n P` sum when $P_c = P_d = 0$, restricting to profiles
with $y = z = 0$. -/
theorem sum_tripleProfiles_twoState {k n cNone : ℕ} (q p : ℝ)
    (P : (Fin k → ℕ) → (Fin k → ℕ) → (Fin k → ℕ) → Prop)
    [DecidablePred fun u : (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → ℕ) ↦ P u.1 u.2.1 u.2.2]
    [DecidablePred fun x : Fin k → ℕ ↦ P x 0 0] :
    (∑ u ∈ tripleProfiles k n P,
        (orderKMultinomial u.1 u.2.1 u.2.2 cNone : ℝ) *
          ratioWeight q p 0 0 (∑ j, u.1 j) (∑ j, u.2.1 j) (∑ j, u.2.2 j)) =
      ∑ x ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter (fun x ↦ P x 0 0),
        (orderKMultinomial x 0 0 cNone : ℝ) * (q / p) ^ (∑ j, x j) := by
  classical
  let box1 : Finset (Fin k → ℕ) := Fintype.piFinset fun _ ↦ Finset.range (n + 1)
  have hzero_mem : (0 : Fin k → ℕ) ∈ box1 := by
    simp [box1, Fintype.mem_piFinset]
  let S₀ : Finset ((Fin k → ℕ) × (Fin k → ℕ) × (Fin k → ℕ)) :=
    (tripleProfiles k n P).filter fun u ↦ u.2.1 = 0 ∧ u.2.2 = 0
  have hsum_sub :
      (∑ u ∈ tripleProfiles k n P,
          (orderKMultinomial u.1 u.2.1 u.2.2 cNone : ℝ) *
            ratioWeight q p 0 0 (∑ j, u.1 j) (∑ j, u.2.1 j) (∑ j, u.2.2 j)) =
        ∑ u ∈ S₀,
          (orderKMultinomial u.1 u.2.1 u.2.2 cNone : ℝ) *
            ratioWeight q p 0 0 (∑ j, u.1 j) (∑ j, u.2.1 j) (∑ j, u.2.2 j) := by
    rw [Finset.sum_subset (Finset.filter_subset _ _)]
    intro u _ huS
    simp only [Finset.mem_filter, not_and] at huS
    rw [ratioWeight_twoState]
    have hnot : ¬ ((∑ j, u.2.1 j) = 0 ∧ (∑ j, u.2.2 j) = 0) := by
      rintro ⟨hy, hz⟩
      rw [Finset.sum_eq_zero_iff] at hy hz
      exact huS ‹_› (funext fun j ↦ hy j (Finset.mem_univ j))
        (funext fun j ↦ hz j (Finset.mem_univ j))
    rw [ite_eq_right hnot, mul_zero]
  rw [hsum_sub]
  symm
  refine Finset.sum_nbij (fun x : Fin k → ℕ ↦
      ((x, 0, 0) : (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → ℕ))) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx
    simp only [S₀, tripleProfiles, profileBox, Finset.mem_filter, Finset.mem_product, and_true]
    exact ⟨⟨hx.1, hzero_mem, hzero_mem⟩, hx.2⟩
  · intro _ _ _ _ h
    exact (Prod.mk.inj h).1
  · intro u hu
    simp only [Finset.mem_coe, S₀, tripleProfiles, profileBox, Finset.mem_filter,
      Finset.mem_product] at hu
    rcases u with ⟨x, y, z⟩
    obtain ⟨⟨⟨hxbox, _, _⟩, hP⟩, rfl, rfl⟩ := hu
    exact ⟨x, Finset.mem_filter.mpr ⟨hxbox, hP⟩, rfl⟩
  · intro x _
    rw [ratioWeight_twoState]
    simp

end Papers.arxiv_2211_00774
