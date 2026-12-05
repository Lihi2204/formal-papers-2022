module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Anshelevich, Austin Pritchett,
   "Product of exponentials concentrates around the exponential of the sum", arXiv:2207.00613v3,
   https://arxiv.org/abs/2207.00613. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

/-!
# Two-Letter Balanced Words, Lattice Paths, Word Metrics, and Exponential Products

Core two-generator carriers and definitions for Michael Anshelevich and Austin Pritchett,
*Product of exponentials concentrates around the exponential of the sum* (`arXiv:2207.00613v3`,
`Revision3-arXiv.tex`).

## Main declarations

* `Papers.«arxiv-2207.00613».Letter2`, `Papers.«arxiv-2207.00613».BalancedWord2`: two-letter
  alphabet and balanced words of length `2 * n` containing `n` copies of `A` and `n` copies of `B`.
* `Papers.«arxiv-2207.00613».stdWord2`, `Papers.«arxiv-2207.00613».prefixCountA`,
  `Papers.«arxiv-2207.00613».prefixCountB`: the alternating standard word `ABAB...AB` and prefix
  letter counts.
* `Papers.«arxiv-2207.00613».swapAt2`, `Papers.«arxiv-2207.00613».AdjSwap2`,
  `Papers.«arxiv-2207.00613».SwapSteps2`, `Papers.«arxiv-2207.00613».swapDist2`: adjacent letter
  swaps and minimal swap distance on `BalancedWord2 n`.
* `Papers.«arxiv-2207.00613».latticePathVertex`, `Papers.«arxiv-2207.00613».latticePath`,
  `Papers.«arxiv-2207.00613».posA`, `Papers.«arxiv-2207.00613».heightB`,
  `Papers.«arxiv-2207.00613».stepFun`: normalized lattice paths in `[0, 1] × [0, 1]`, heights of
  `A`-steps, and associated monotone step functions on `[0, 1]`.
* `Papers.«arxiv-2207.00613».regionBetweenPaths`, `Papers.«arxiv-2207.00613».rho1`,
  `Papers.«arxiv-2207.00613».rhoInfty`: unsigned area metric `ρ₁` between lattice paths and
  supremum metric `ρ_∞`.
* `Papers.«arxiv-2207.00613».wordExpProd`: exponential product `∏_{i=1}^{2n} exp(w[i] / n)`.
* `Papers.«arxiv-2207.00613».uniformWordMeasure2`, `Papers.«arxiv-2207.00613».productWordMeasure2`:
  uniform probability measures on `BalancedWord2 n` and countable product measure across lengths.

## Source correspondence

* `Revision3-arXiv.tex:105-107` (Definition of `\mathcal{W}_n`) -> `BalancedWord2`
* `Revision3-arXiv.tex:131-133` (Swap distance `\rho_{swap}`) -> `AdjSwap2`, `swapDist2`
* `Revision3-arXiv.tex:152-165` (Normalized lattice path) -> `latticePathVertex`, `latticePath`
* `Revision3-arXiv.tex:175-177` (Unsigned area metric `\rho_1`) -> `regionBetweenPaths`, `rho1`
* `Revision3-arXiv.tex:220-231` (Supremum metric `\rho_\infty`) -> `rhoInfty`
* `Revision3-arXiv.tex:254-257` (Standard word `\overline{w}`) -> `stdWord2`
* `Revision3-arXiv.tex:450-457` (Product map `F`) -> `wordExpProd`
* `Revision3-arXiv.tex:475-479, 740-742` (Step function `L_w`, heights `h_i(w)`) -> `heightB`,
  `stepFun`
* `Revision3-arXiv.tex:536-542` (Uniform and product measures) -> `uniformWordMeasure2`,
  `productWordMeasure2`
-/

public section

namespace Papers.arxiv_2207_00613

open Finset MeasureTheory ProbabilityTheory

/-! ### Two-letter alphabet and balanced words -/

/-- Formal two-letter alphabet representing the two generators `A` and `B`. -/
inductive Letter2 : Type
  /-- First formal generator letter `A`. -/
  | A : Letter2
  /-- Second formal generator letter `B`. -/
  | B : Letter2
  deriving DecidableEq, Repr

/-- Finite enumeration of the two-letter alphabet `{A, B}`. -/
instance instFintypeLetter2 : Fintype Letter2 where
  elems := {.A, .B}
  complete x := by cases x <;> simp

@[simp]
theorem card_letter2 : Fintype.card Letter2 = 2 := by rfl

/-- Involution interchanging `Letter2.A` and `Letter2.B`. -/
def Letter2.flip : Letter2 → Letter2
  | .A => .B
  | .B => .A

@[simp] theorem Letter2.flip_A : Letter2.A.flip = .B := by rfl
@[simp] theorem Letter2.flip_B : Letter2.B.flip = .A := by rfl

@[simp]
theorem Letter2.flip_flip (x : Letter2) : x.flip.flip = x := by
  cases x <;> rfl

theorem Letter2.flip_ne_self (x : Letter2) : x.flip ≠ x := by
  cases x <;> decide

theorem Letter2.eq_B_iff_ne_A {x : Letter2} : x = .B ↔ x ≠ .A := by
  cases x <;> decide

theorem Letter2.eq_A_iff_ne_B {x : Letter2} : x = .A ↔ x ≠ .B := by
  cases x <;> decide

/-- Evaluates a formal letter `Letter2` at concrete elements `a, b : α`. -/
def Letter2.select {α : Type*} (a b : α) : Letter2 → α
  | .A => a
  | .B => b

@[simp] theorem Letter2.select_A {α : Type*} (a b : α) : Letter2.A.select a b = a := by rfl
@[simp] theorem Letter2.select_B {α : Type*} (a b : α) : Letter2.B.select a b = b := by rfl

/-- A balanced word of parameter `n` (`\mathcal{W}_n`): a word of length `2 * n` over `{A, B}`
containing exactly `n` occurrences of `A` (and hence `n` occurrences of `B`). -/
@[ext]
structure BalancedWord2 (n : ℕ) : Type where
  /-- The letter at each `0`-indexed position in `Fin (2 * n)`. -/
  letter : Fin (2 * n) → Letter2
  /-- Exactly `n` positions carry the letter `Letter2.A`. -/
  card_A : (Finset.univ.filter fun i : Fin (2 * n) ↦ letter i = .A).card = n
  deriving DecidableEq

/-- Equivalence between balanced words in `BalancedWord2 n` and `n`-element subsets of
`Fin (2 * n)` recording the positions of `Letter2.A`. -/
def balancedWord2EquivPowersetCard (n : ℕ) :
    BalancedWord2 n ≃ (Finset.univ : Finset (Fin (2 * n))).powersetCard n where
  toFun w :=
    ⟨Finset.univ.filter fun i : Fin (2 * n) ↦ w.letter i = .A,
      mem_powersetCard.mpr ⟨subset_univ _, w.card_A⟩⟩
  invFun S :=
    { letter := fun i ↦ if i ∈ S.1 then .A else .B
      card_A := by
        have hS : S.1.card = n := (mem_powersetCard.mp S.2).2
        have hfilter :
            (Finset.univ.filter fun i : Fin (2 * n) ↦ (if i ∈ S.1 then Letter2.A else .B) = .A) =
              S.1 := by
          ext i
          simp
        rw [hfilter, hS] }
  left_inv w := by
    ext i
    change (if i ∈ Finset.univ.filter (fun j : Fin (2 * n) ↦ w.letter j = .A)
      then Letter2.A else .B) = w.letter i
    simp only [mem_filter, mem_univ, true_and]
    cases w.letter i <;> rfl
  right_inv S := by
    ext i
    simp

@[simp]
theorem balancedWord2EquivPowersetCard_apply_coe {n : ℕ} (w : BalancedWord2 n) :
    ((balancedWord2EquivPowersetCard n w : Finset (Fin (2 * n)))) =
      Finset.univ.filter (fun i : Fin (2 * n) ↦ w.letter i = .A) := by rfl

@[simp]
theorem balancedWord2EquivPowersetCard_symm_letter {n : ℕ}
    (S : (Finset.univ : Finset (Fin (2 * n))).powersetCard n) (i : Fin (2 * n)) :
    ((balancedWord2EquivPowersetCard n).symm S).letter i = if i ∈ S.1 then .A else .B := by rfl

/-- Finite enumeration of `BalancedWord2 n` induced by `balancedWord2EquivPowersetCard`. -/
instance instFintypeBalancedWord2 (n : ℕ) : Fintype (BalancedWord2 n) :=
  Fintype.ofEquiv _ (balancedWord2EquivPowersetCard n).symm

/-- The number of balanced words in `BalancedWord2 n` is the central binomial coefficient
`(2 * n).choose n`. -/
@[simp]
theorem card_balancedWord2 (n : ℕ) : Fintype.card (BalancedWord2 n) = (2 * n).choose n := by
  rw [Fintype.card_congr (balancedWord2EquivPowersetCard n), Fintype.card_coe, card_powersetCard,
    card_univ, Fintype.card_fin]

/-- Every word in `BalancedWord2 n` also contains exactly `n` occurrences of `Letter2.B`. -/
@[simp]
theorem BalancedWord2.card_B {n : ℕ} (w : BalancedWord2 n) :
    (Finset.univ.filter fun i : Fin (2 * n) ↦ w.letter i = .B).card = n := by
  have hcompl :
      (Finset.univ.filter fun i : Fin (2 * n) ↦ w.letter i = .B) =
        (Finset.univ.filter fun i : Fin (2 * n) ↦ w.letter i = .A)ᶜ := by
    ext i
    simp [Letter2.eq_B_iff_ne_A]
  rw [hcompl, card_compl, Fintype.card_fin, w.card_A]
  omega

/-- The alternating standard word `ABAB...AB` in `BalancedWord2 n`. -/
def stdWord2 (n : ℕ) : BalancedWord2 n where
  letter i := if Even i.val then .A else .B
  card_A := by
    let f : Fin n → Fin (2 * n) := fun k ↦ ⟨2 * k.val, by omega⟩
    have hf : Function.Injective f := fun a b h ↦ by
      have hv : 2 * a.val = 2 * b.val := congrArg Fin.val h
      exact Fin.ext (by omega)
    have hbij :
        (Finset.univ.filter fun i : Fin (2 * n) ↦
          (if Even i.val then Letter2.A else .B) = .A) = Finset.univ.image f := by
      ext ⟨m, hm⟩
      simp only [mem_filter, mem_univ, true_and, ite_eq_left_iff, reduceCtorEq, imp_false,
        Decidable.not_not, mem_image, Fin.ext_iff, f]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨⟨k, by omega⟩, ?_⟩
        dsimp
        omega
      · rintro ⟨k, hk⟩
        rw [← hk]
        exact even_two_mul k.val
    rw [hbij, card_image_of_injective _ hf, card_univ, Fintype.card_fin]

@[simp]
theorem stdWord2_letter (n : ℕ) (i : Fin (2 * n)) :
    (stdWord2 n).letter i = if Even i.val then .A else .B := by rfl

/-- `BalancedWord2 n` is inhabited by the alternating standard word `stdWord2 n`. -/
instance instInhabitedBalancedWord2 (n : ℕ) : Inhabited (BalancedWord2 n) := ⟨stdWord2 n⟩

/-- Discrete measurable space structure on `BalancedWord2 n`. -/
instance instMeasurableSpaceBalancedWord2 (n : ℕ) : MeasurableSpace (BalancedWord2 n) := ⊤

/-- All subsets of `BalancedWord2 n` are measurable. -/
instance instDiscreteMeasurableSpaceBalancedWord2 (n : ℕ) :
    DiscreteMeasurableSpace (BalancedWord2 n) := ⟨fun _ ↦ trivial⟩

/-! ### Prefix letter counts -/

/-- Number of occurrences of `Letter2.A` among the first `j` letters of `w`. -/
def prefixCountA {n : ℕ} (w : BalancedWord2 n) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < j ∧ w.letter i = .A).card

/-- Number of occurrences of `Letter2.B` among the first `j` letters of `w`. -/
def prefixCountB {n : ℕ} (w : BalancedWord2 n) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < j ∧ w.letter i = .B).card

theorem prefixCountA_def {n : ℕ} (w : BalancedWord2 n) (j : ℕ) :
    prefixCountA w j =
      (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < j ∧ w.letter i = .A).card := by rfl

theorem prefixCountB_def {n : ℕ} (w : BalancedWord2 n) (j : ℕ) :
    prefixCountB w j =
      (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < j ∧ w.letter i = .B).card := by rfl

@[simp]
theorem prefixCountA_zero {n : ℕ} (w : BalancedWord2 n) : prefixCountA w 0 = 0 := by
  simp [prefixCountA]

@[simp]
theorem prefixCountB_zero {n : ℕ} (w : BalancedWord2 n) : prefixCountB w 0 = 0 := by
  simp [prefixCountB]

theorem prefixCountA_of_ge {n : ℕ} (w : BalancedWord2 n) {j : ℕ} (hj : 2 * n ≤ j) :
    prefixCountA w j = n := by
  have hset :
      (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < j ∧ w.letter i = .A) =
        Finset.univ.filter (fun i : Fin (2 * n) ↦ w.letter i = .A) := by
    ext i
    simp [show i.val < j by omega]
  rw [prefixCountA, hset, w.card_A]

theorem prefixCountB_of_ge {n : ℕ} (w : BalancedWord2 n) {j : ℕ} (hj : 2 * n ≤ j) :
    prefixCountB w j = n := by
  have hset :
      (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < j ∧ w.letter i = .B) =
        Finset.univ.filter (fun i : Fin (2 * n) ↦ w.letter i = .B) := by
    ext i
    simp [show i.val < j by omega]
  rw [prefixCountB, hset, w.card_B]

@[simp]
theorem prefixCountA_two_mul {n : ℕ} (w : BalancedWord2 n) : prefixCountA w (2 * n) = n :=
  prefixCountA_of_ge w le_rfl

@[simp]
theorem prefixCountB_two_mul {n : ℕ} (w : BalancedWord2 n) : prefixCountB w (2 * n) = n :=
  prefixCountB_of_ge w le_rfl

theorem prefixCountA_succ {n : ℕ} (w : BalancedWord2 n) {j : ℕ} (hj : j < 2 * n) :
    prefixCountA w (j + 1) = prefixCountA w j + if w.letter ⟨j, hj⟩ = .A then 1 else 0 := by
  rw [prefixCountA_def, prefixCountA_def]
  by_cases hA : w.letter ⟨j, hj⟩ = .A
  · have hins :
        (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < j + 1 ∧ w.letter i = .A) =
          insert ⟨j, hj⟩ (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < j ∧ w.letter i = .A) :=
      by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨hlt, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact Or.inr ⟨hlt', hi⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt', hi⟩)
        · exact ⟨Nat.lt_succ_self j, hA⟩
        · exact ⟨Nat.lt_succ_of_lt hlt', hi⟩
    rw [hins, card_insert_of_notMem]
    · simp [hA]
    · simp
  · have heq :
        (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < j + 1 ∧ w.letter i = .A) =
          Finset.univ.filter (fun i : Fin (2 * n) ↦ i.val < j ∧ w.letter i = .A) := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | hij
        · exact ⟨hlt', hi⟩
        · exfalso
          have hfin : i = ⟨j, hj⟩ := Fin.ext hij
          exact hA (hfin ▸ hi)
      · rintro ⟨hlt', hi⟩
        exact ⟨Nat.lt_succ_of_lt hlt', hi⟩
    rw [heq]
    simp [hA]

theorem prefixCountB_succ {n : ℕ} (w : BalancedWord2 n) {j : ℕ} (hj : j < 2 * n) :
    prefixCountB w (j + 1) = prefixCountB w j + if w.letter ⟨j, hj⟩ = .B then 1 else 0 := by
  rw [prefixCountB_def, prefixCountB_def]
  by_cases hB : w.letter ⟨j, hj⟩ = .B
  · have hins :
        (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < j + 1 ∧ w.letter i = .B) =
          insert ⟨j, hj⟩ (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < j ∧ w.letter i = .B) :=
      by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨hlt, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact Or.inr ⟨hlt', hi⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt', hi⟩)
        · exact ⟨Nat.lt_succ_self j, hB⟩
        · exact ⟨Nat.lt_succ_of_lt hlt', hi⟩
    rw [hins, card_insert_of_notMem]
    · simp [hB]
    · simp
  · have heq :
        (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < j + 1 ∧ w.letter i = .B) =
          Finset.univ.filter (fun i : Fin (2 * n) ↦ i.val < j ∧ w.letter i = .B) := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | hij
        · exact ⟨hlt', hi⟩
        · exfalso
          have hfin : i = ⟨j, hj⟩ := Fin.ext hij
          exact hB (hfin ▸ hi)
      · rintro ⟨hlt', hi⟩
        exact ⟨Nat.lt_succ_of_lt hlt', hi⟩
    rw [heq]
    simp [hB]

/-- Among the first `j ≤ 2 * n` letters, the counts of `A` and `B` sum to `j`. -/
theorem prefixCountA_add_prefixCountB {n : ℕ} (w : BalancedWord2 n) {j : ℕ} (hj : j ≤ 2 * n) :
    prefixCountA w j + prefixCountB w j = j := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hk : k < 2 * n := Nat.lt_of_succ_le hj
    rw [prefixCountA_succ w hk, prefixCountB_succ w hk]
    have ihk := ih (Nat.le_of_lt hk)
    cases w.letter ⟨k, hk⟩ <;> simp <;> omega

theorem prefixCountA_mono {n : ℕ} (w : BalancedWord2 n) : Monotone (prefixCountA w) := by
  intro a b hab
  apply card_le_card
  intro i
  simp only [mem_filter, mem_univ, true_and]
  exact fun ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le h1 hab, h2⟩

theorem prefixCountB_mono {n : ℕ} (w : BalancedWord2 n) : Monotone (prefixCountB w) := by
  intro a b hab
  apply card_le_card
  intro i
  simp only [mem_filter, mem_univ, true_and]
  exact fun ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le h1 hab, h2⟩

theorem prefixCountA_le {n : ℕ} (w : BalancedWord2 n) (j : ℕ) : prefixCountA w j ≤ n := by
  calc prefixCountA w j ≤ prefixCountA w (max j (2 * n)) := prefixCountA_mono w (le_max_left _ _)
    _ = n := prefixCountA_of_ge w (le_max_right _ _)

theorem prefixCountB_le {n : ℕ} (w : BalancedWord2 n) (j : ℕ) : prefixCountB w j ≤ n := by
  calc prefixCountB w j ≤ prefixCountB w (max j (2 * n)) := prefixCountB_mono w (le_max_left _ _)
    _ = n := prefixCountB_of_ge w (le_max_right _ _)

theorem BalancedWord2.eq_iff_forall_prefixCountA {n : ℕ} {w v : BalancedWord2 n} :
    w = v ↔ ∀ j ∈ Finset.Icc 1 (2 * n), prefixCountA w j = prefixCountA v j := by
  constructor
  · rintro rfl _ _; rfl
  · intro h
    ext ⟨k, hk⟩
    have hk1 : prefixCountA w (k + 1) = prefixCountA v (k + 1) :=
      h (k + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hk0 : prefixCountA w k = prefixCountA v k := by
      rcases k with _ | m
      · simp
      · exact h (m + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [prefixCountA_succ w hk, prefixCountA_succ v hk, hk0] at hk1
    cases hw : w.letter ⟨k, hk⟩ <;> cases hv : v.letter ⟨k, hk⟩ <;> simp [hw, hv] at hk1 <;> rfl

theorem prefixCountA_stdWord2 {n j : ℕ} (hj : j ≤ 2 * n) :
    prefixCountA (stdWord2 n) j = (j + 1) / 2 := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hk : k < 2 * n := Nat.lt_of_succ_le hj
    rw [prefixCountA_succ (stdWord2 n) hk, ih (Nat.le_of_lt hk), stdWord2_letter]
    by_cases he : Even k
    · simp [he]
      rcases he with ⟨m, rfl⟩
      omega
    · simp [he]
      rw [Nat.not_even_iff_odd] at he
      rcases he with ⟨m, rfl⟩
      omega

theorem prefixCountB_stdWord2 {n j : ℕ} (hj : j ≤ 2 * n) :
    prefixCountB (stdWord2 n) j = j / 2 := by
  have hsum := prefixCountA_add_prefixCountB (stdWord2 n) hj
  rw [prefixCountA_stdWord2 hj] at hsum
  omega

/-! ### Adjacent swaps and swap distance on `BalancedWord2 n` -/

/-- Interchanges the neighboring letters at `0`-indexed positions `i` and `i + 1` in `w`. -/
def swapAt2 {n : ℕ} (w : BalancedWord2 n) (i : ℕ) (hi : i + 1 < 2 * n) : BalancedWord2 n where
  letter := w.letter ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
  card_A := by
    let σ : Fin (2 * n) ≃ Fin (2 * n) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
    have hmap :
        (Finset.univ.filter fun k : Fin (2 * n) ↦ (w.letter ∘ σ) k = .A) =
          (Finset.univ.filter fun k : Fin (2 * n) ↦ w.letter k = .A).map σ.toEmbedding := by
      ext k
      simp only [Function.comp_apply, mem_filter, mem_univ, true_and, mem_map,
        Equiv.coe_toEmbedding]
      exact ⟨fun h ↦ ⟨σ k, h, Equiv.swap_apply_self _ _ k⟩, fun ⟨a, ha, hka⟩ ↦ by
        rw [← hka, Equiv.swap_apply_self]
        exact ha⟩
    rw [hmap, card_map, w.card_A]

@[simp]
theorem swapAt2_letter {n : ℕ} (w : BalancedWord2 n) (i : ℕ) (hi : i + 1 < 2 * n)
    (k : Fin (2 * n)) :
    (swapAt2 w i hi).letter k = w.letter (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ k) := by rfl

@[simp]
theorem swapAt2_swapAt2 {n : ℕ} (w : BalancedWord2 n) (i : ℕ) (hi : i + 1 < 2 * n) :
    swapAt2 (swapAt2 w i hi) i hi = w := by
  ext k
  simp

theorem prefixCountA_swapAt2_of_ne {n : ℕ} (w : BalancedWord2 n) (i : ℕ) (hi : i + 1 < 2 * n)
    {j : ℕ} (hj : j ≠ i + 1) :
    prefixCountA (swapAt2 w i hi) j = prefixCountA w j := by
  let σ : Fin (2 * n) ≃ Fin (2 * n) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
  have hlt_iff (k : Fin (2 * n)) : (σ k).val < j ↔ k.val < j := by
    by_cases hk1 : k = ⟨i, by omega⟩
    · subst hk1
      simp [σ, Equiv.swap_apply_left]
      omega
    · by_cases hk2 : k = ⟨i + 1, hi⟩
      · subst hk2
        simp [σ, Equiv.swap_apply_right]
        omega
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  have hmap :
      (Finset.univ.filter fun k : Fin (2 * n) ↦ k.val < j ∧ (swapAt2 w i hi).letter k = .A) =
        (Finset.univ.filter fun k : Fin (2 * n) ↦ k.val < j ∧ w.letter k = .A).map
          σ.toEmbedding := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding, swapAt2_letter]
    constructor
    · rintro ⟨hkj, hA⟩
      exact ⟨σ k, ⟨(hlt_iff k).mpr hkj, hA⟩, Equiv.swap_apply_self _ _ k⟩
    · rintro ⟨a, ⟨haj, hA⟩, rfl⟩
      exact ⟨(hlt_iff a).mpr haj, by simpa [σ, Equiv.swap_apply_self] using hA⟩
  rw [prefixCountA_def, prefixCountA_def, hmap, card_map]

theorem prefixCountA_swapAt2_succ {n : ℕ} (w : BalancedWord2 n) (i : ℕ) (hi : i + 1 < 2 * n) :
    prefixCountA (swapAt2 w i hi) (i + 1) =
      prefixCountA w i + if w.letter ⟨i + 1, hi⟩ = .A then 1 else 0 := by
  have hi' : i < 2 * n := by omega
  rw [prefixCountA_succ (swapAt2 w i hi) hi',
    prefixCountA_swapAt2_of_ne w i hi (by omega : i ≠ i + 1)]
  simp [Equiv.swap_apply_left]

/-- One-step adjacent swap relation on `BalancedWord2 n`. -/
def AdjSwap2 {n : ℕ} (w v : BalancedWord2 n) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < 2 * n), v = swapAt2 w i hi

theorem adjSwap2_iff {n : ℕ} {w v : BalancedWord2 n} :
    AdjSwap2 w v ↔ ∃ (i : ℕ) (hi : i + 1 < 2 * n), v = swapAt2 w i hi := by rfl

theorem AdjSwap2.symm {n : ℕ} {w v : BalancedWord2 n} (h : AdjSwap2 w v) : AdjSwap2 v w := by
  rcases h with ⟨i, hi, rfl⟩
  exact ⟨i, hi, (swapAt2_swapAt2 w i hi).symm⟩

/-- `SwapSteps2 k w v` means `w` can be transformed into `v` by `k` neighboring swaps. -/
inductive SwapSteps2 {n : ℕ} : ℕ → BalancedWord2 n → BalancedWord2 n → Prop
  /-- Zero swaps transform any word into itself. -/
  | zero (w : BalancedWord2 n) : SwapSteps2 0 w w
  /-- One neighboring swap followed by `k` neighboring swaps gives `k + 1` swaps. -/
  | succ {k : ℕ} {w u v : BalancedWord2 n} :
      AdjSwap2 w u → SwapSteps2 k u v → SwapSteps2 (k + 1) w v

@[simp]
theorem swapSteps2_zero_iff {n : ℕ} {w v : BalancedWord2 n} :
    SwapSteps2 0 w v ↔ w = v := by
  constructor
  · rintro ⟨⟩; rfl
  · rintro rfl; exact .zero w

theorem SwapSteps2.trans {n k₁ k₂ : ℕ} {w u v : BalancedWord2 n}
    (h₁ : SwapSteps2 k₁ w u) (h₂ : SwapSteps2 k₂ u v) : SwapSteps2 (k₁ + k₂) w v := by
  induction h₁ with
  | zero => simpa using h₂
  | @succ k a b c hab _ ih =>
    rw [Nat.succ_add]
    exact .succ hab (ih h₂)

theorem SwapSteps2.symm {n k : ℕ} {w v : BalancedWord2 n} (h : SwapSteps2 k w v) :
    SwapSteps2 k v w := by
  induction h with
  | zero x => exact .zero x
  | @succ m a b c hab _ ih =>
    simpa [Nat.add_comm] using ih.trans (.succ hab.symm (.zero a))

/-- Minimal number of neighboring letter swaps transforming `w` into `v`. -/
noncomputable def swapDist2 {n : ℕ} (w v : BalancedWord2 n) : ℕ :=
  sInf {k : ℕ | SwapSteps2 k w v}

theorem swapDist2_def {n : ℕ} (w v : BalancedWord2 n) :
    swapDist2 w v = sInf {k : ℕ | SwapSteps2 k w v} := by rfl

theorem swapDist2_le_of_swapSteps2 {n k : ℕ} {w v : BalancedWord2 n} (h : SwapSteps2 k w v) :
    swapDist2 w v ≤ k :=
  Nat.sInf_le h

theorem swapSteps2_swapDist2_of_exists {n : ℕ} {w v : BalancedWord2 n}
    (h : ∃ k, SwapSteps2 k w v) : SwapSteps2 (swapDist2 w v) w v := by
  rcases h with ⟨k, hk⟩
  exact Nat.sInf_mem (s := {m : ℕ | SwapSteps2 m w v}) ⟨k, hk⟩

@[simp]
theorem swapDist2_self {n : ℕ} (w : BalancedWord2 n) : swapDist2 w w = 0 :=
  Nat.le_zero.mp (swapDist2_le_of_swapSteps2 (.zero w))

theorem swapDist2_comm {n : ℕ} (w v : BalancedWord2 n) : swapDist2 w v = swapDist2 v w := by
  have hset : {k : ℕ | SwapSteps2 k w v} = {k : ℕ | SwapSteps2 k v w} := by
    ext k
    exact ⟨SwapSteps2.symm, SwapSteps2.symm⟩
  simp [swapDist2, hset]

/-! ### Normalized lattice paths, heights, step functions, and word metrics -/

/-- Normalized lattice vertex `(w_A[j] / n, w_B[j] / n)` in `[0, 1] × [0, 1]`. -/
noncomputable def latticePathVertex {n : ℕ} (w : BalancedWord2 n) (j : ℕ) : ℝ × ℝ :=
  ((prefixCountA w j : ℝ) / (n : ℝ), (prefixCountB w j : ℝ) / (n : ℝ))

@[simp]
theorem latticePathVertex_fst {n : ℕ} (w : BalancedWord2 n) (j : ℕ) :
    (latticePathVertex w j).1 = (prefixCountA w j : ℝ) / (n : ℝ) := by rfl

@[simp]
theorem latticePathVertex_snd {n : ℕ} (w : BalancedWord2 n) (j : ℕ) :
    (latticePathVertex w j).2 = (prefixCountB w j : ℝ) / (n : ℝ) := by rfl

@[simp]
theorem latticePathVertex_zero {n : ℕ} (w : BalancedWord2 n) :
    latticePathVertex w 0 = (0, 0) := by
  simp [latticePathVertex]

theorem latticePathVertex_two_mul {n : ℕ} (hn : 0 < n) (w : BalancedWord2 n) :
    latticePathVertex w (2 * n) = (1, 1) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [latticePathVertex, div_self hn']

/-- Continuous piecewise-linear normalized lattice path on `[0, 1]` connecting `(0, 0)` to `(1, 1)`
by `n` horizontal and `n` vertical segments of length `1 / n` (`0` when `n = 0`). -/
noncomputable def latticePath {n : ℕ} (w : BalancedWord2 n) (t : ℝ) : ℝ × ℝ :=
  if n = 0 then (0, 0)
  else if t ≤ 0 then (0, 0)
  else if 1 ≤ t then (1, 1)
  else
    let s : ℝ := (2 * n : ℝ) * t
    let j : ℕ := ⌊s⌋₊
    let α : ℝ := s - (j : ℝ)
    let p := latticePathVertex w j
    let q := latticePathVertex w (j + 1)
    ((1 - α) * p.1 + α * q.1, (1 - α) * p.2 + α * q.2)

theorem latticePath_def {n : ℕ} (w : BalancedWord2 n) (t : ℝ) :
    latticePath w t =
      if n = 0 then (0, 0)
      else if t ≤ 0 then (0, 0)
      else if 1 ≤ t then (1, 1)
      else
        let s : ℝ := (2 * n : ℝ) * t
        let j : ℕ := ⌊s⌋₊
        let α : ℝ := s - (j : ℝ)
        let p := latticePathVertex w j
        let q := latticePathVertex w (j + 1)
        ((1 - α) * p.1 + α * q.1, (1 - α) * p.2 + α * q.2) := by rfl

@[simp]
theorem latticePath_zero {n : ℕ} (w : BalancedWord2 n) : latticePath w 0 = (0, 0) := by
  simp [latticePath]

theorem latticePath_one {n : ℕ} (hn : 0 < n) (w : BalancedWord2 n) :
    latticePath w 1 = (1, 1) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hnot : ¬ (1 : ℝ) ≤ 0 := by norm_num
  simp [latticePath, hn0, hnot]

/-- Strictly increasing enumeration of the `n` positions where `Letter2.A` occurs in `w`. -/
def posA {n : ℕ} (w : BalancedWord2 n) : Fin n ↪o Fin (2 * n) :=
  (Finset.univ.filter fun k : Fin (2 * n) ↦ w.letter k = .A).orderEmbOfFin w.card_A

@[simp]
theorem letter_posA {n : ℕ} (w : BalancedWord2 n) (i : Fin n) :
    w.letter (posA w i) = .A := by
  have hmem := Finset.orderEmbOfFin_mem
    (Finset.univ.filter fun k : Fin (2 * n) ↦ w.letter k = .A) w.card_A i
  exact (mem_filter.mp hmem).2

theorem mem_range_posA_iff {n : ℕ} (w : BalancedWord2 n) (k : Fin (2 * n)) :
    k ∈ Set.range (posA w) ↔ w.letter k = .A := by
  rw [posA, Finset.range_orderEmbOfFin]
  simp

theorem prefixCountA_posA_val {n : ℕ} (w : BalancedWord2 n) (i : Fin n) :
    prefixCountA w (posA w i).val = i.val := by
  have himg :
      (Finset.univ.filter fun k : Fin (2 * n) ↦ k.val < (posA w i).val ∧ w.letter k = .A) =
        (Finset.Iio i).map (posA w).toEmbedding := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hlt, hkA⟩
      obtain ⟨j, rfl⟩ := (mem_range_posA_iff w k).mpr hkA
      exact ⟨j, (posA w).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hji, rfl⟩
      exact ⟨(posA w).lt_iff_lt.mpr hji, letter_posA w j⟩
  rw [prefixCountA_def, himg, card_map, Fin.card_Iio]

/-- Number `h_i(w)` of `Letter2.B` occurrences appearing in `w` before the `i`-th `Letter2.A`. -/
def heightB {n : ℕ} (w : BalancedWord2 n) (i : Fin n) : ℕ :=
  prefixCountB w (posA w i).val

theorem heightB_def {n : ℕ} (w : BalancedWord2 n) (i : Fin n) :
    heightB w i = prefixCountB w (posA w i).val := by rfl

theorem posA_val_eq_add_heightB {n : ℕ} (w : BalancedWord2 n) (i : Fin n) :
    (posA w i).val = i.val + heightB w i := by
  have hsum := prefixCountA_add_prefixCountB w (Nat.le_of_lt (posA w i).isLt)
  rw [prefixCountA_posA_val] at hsum
  unfold heightB
  omega

theorem heightB_mono {n : ℕ} (w : BalancedWord2 n) : Monotone (heightB w) :=
  fun _ _ hij ↦ prefixCountB_mono w ((posA w).monotone hij)

theorem heightB_le {n : ℕ} (w : BalancedWord2 n) (i : Fin n) : heightB w i ≤ n :=
  prefixCountB_le w _

/-- Monotone step function `L_w : ℝ → ℝ` taking `[0, 1]` into `[0, 1]`, equal to `heightB w i / n`
on `[i / n, (i + 1) / n)` (`0` when `n = 0`). -/
noncomputable def stepFun {n : ℕ} (w : BalancedWord2 n) (x : ℝ) : ℝ :=
  if hn : n = 0 then 0
  else if hx0 : x < 0 then 0
  else if hx1 : 1 ≤ x then 1
  else
    have hk : ⌊(n : ℝ) * x⌋₊ < n := by
      have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hmul_nonneg : 0 ≤ (n : ℝ) * x := mul_nonneg hpos.le (not_lt.mp hx0)
      have hmul_lt : (n : ℝ) * x < n := by
        simpa using mul_lt_mul_of_pos_left (not_le.mp hx1) hpos
      exact (Nat.floor_lt hmul_nonneg).mpr hmul_lt
    (heightB w ⟨⌊(n : ℝ) * x⌋₊, hk⟩ : ℝ) / (n : ℝ)

theorem stepFun_def {n : ℕ} (w : BalancedWord2 n) (x : ℝ) :
    stepFun w x =
      if hn : n = 0 then 0
      else if hx0 : x < 0 then 0
      else if hx1 : 1 ≤ x then 1
      else
        have hk : ⌊(n : ℝ) * x⌋₊ < n := by
          have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          exact (Nat.floor_lt (mul_nonneg hpos.le (not_lt.mp hx0))).mpr
            (by simpa using mul_lt_mul_of_pos_left (not_le.mp hx1) hpos)
        (heightB w ⟨⌊(n : ℝ) * x⌋₊, hk⟩ : ℝ) / (n : ℝ) := by rfl

@[simp]
theorem stepFun_zero_word (w : BalancedWord2 0) (x : ℝ) : stepFun w x = 0 := by
  simp [stepFun]

theorem stepFun_apply_subinterval {n : ℕ} (w : BalancedWord2 n) (i : Fin n) {x : ℝ}
    (hlo : (i.val : ℝ) / (n : ℝ) ≤ x) (hhi : x < ((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) :
    stepFun w x = (heightB w i : ℝ) / (n : ℝ) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact i.elim0)
  have hn0 : n ≠ 0 := hn.ne'
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx0 : ¬ x < 0 := not_lt.mpr (le_trans (div_nonneg (Nat.cast_nonneg _) hnpos.le) hlo)
  have hx1 : ¬ 1 ≤ x := by
    apply not_le.mpr
    refine lt_of_lt_of_le hhi ?_
    rw [div_le_one hnpos]
    exact_mod_cast i.isLt
  have hfloor : ⌊(n : ℝ) * x⌋₊ = i.val := by
    apply (Nat.floor_eq_iff (mul_nonneg hnpos.le (not_lt.mp hx0))).mpr
    constructor
    · exact (div_le_iff₀' hnpos).mp hlo
    · exact_mod_cast (lt_div_iff₀' hnpos).mp hhi
  simp only [stepFun, hn0, hx0, hx1, ↓reduceDIte]
  have hidx : (⟨⌊(n : ℝ) * x⌋₊,
      (Nat.floor_lt (mul_nonneg hnpos.le (not_lt.mp hx0))).mpr
        (by simpa using mul_lt_mul_of_pos_left (not_le.mp hx1) hnpos)⟩ : Fin n) = i :=
    Fin.ext hfloor
  rw [hidx]

theorem stepFun_nonneg {n : ℕ} (w : BalancedWord2 n) (x : ℝ) : 0 ≤ stepFun w x := by
  unfold stepFun
  split_ifs
  · norm_num
  · norm_num
  · norm_num
  · positivity

theorem stepFun_le_one {n : ℕ} (w : BalancedWord2 n) (x : ℝ) : stepFun w x ≤ 1 := by
  unfold stepFun
  split_ifs with hn
  · norm_num
  · norm_num
  · norm_num
  · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [div_le_one hnpos]
    exact_mod_cast heightB_le w _

theorem stepFun_monotone {n : ℕ} (w : BalancedWord2 n) : Monotone (stepFun w) := by
  intro x y hxy
  by_cases hn : n = 0
  · subst hn; simp
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  by_cases hx0 : x < 0
  · have h0 : stepFun w x = 0 := by simp [stepFun, hn, hx0]
    rw [h0]
    exact stepFun_nonneg w y
  by_cases hy1 : 1 ≤ y
  · have h1 : stepFun w y = 1 := by
      have hy0 : ¬ y < 0 := not_lt.mpr (le_trans (not_lt.mp hx0) hxy)
      simp [stepFun, hn, hy0, hy1]
    rw [h1]
    exact stepFun_le_one w x
  have hy0 : ¬ y < 0 := not_lt.mpr (le_trans (not_lt.mp hx0) hxy)
  have hx1 : ¬ 1 ≤ x := fun h1 ↦ hy1 (le_trans h1 hxy)
  simp only [stepFun, hn, hx0, hx1, hy0, hy1, ↓reduceDIte]
  gcongr
  exact heightB_mono w (Nat.floor_mono (mul_le_mul_of_nonneg_left hxy hnpos.le))

/-- Planar region in `[0, 1] × [0, 1]` lying between the normalized lattice paths of `w` and `v`. -/
def regionBetweenPaths {n : ℕ} (w v : BalancedWord2 n) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧
    min (stepFun w p.1) (stepFun v p.1) ≤ p.2 ∧ p.2 ≤ max (stepFun w p.1) (stepFun v p.1)}

theorem mem_regionBetweenPaths_iff {n : ℕ} {w v : BalancedWord2 n} {p : ℝ × ℝ} :
    p ∈ regionBetweenPaths w v ↔
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        min (stepFun w p.1) (stepFun v p.1) ≤ p.2 ∧ p.2 ≤ max (stepFun w p.1) (stepFun v p.1) :=
  by rfl

/-- Unsigned Lebesgue area `ρ₁(w, v)` of the region between the lattice paths of `w` and `v`. -/
noncomputable def rho1 {n : ℕ} (w v : BalancedWord2 n) : ℝ :=
  (MeasureTheory.volume (regionBetweenPaths w v)).toReal

theorem rho1_def {n : ℕ} (w v : BalancedWord2 n) :
    rho1 w v = (MeasureTheory.volume (regionBetweenPaths w v)).toReal := by rfl

theorem rho1_comm {n : ℕ} (w v : BalancedWord2 n) : rho1 w v = rho1 v w := by
  have hset : regionBetweenPaths w v = regionBetweenPaths v w := by
    ext p
    simp [regionBetweenPaths, min_comm, max_comm]
  simp [rho1, hset]

theorem rho1_nonneg {n : ℕ} (w v : BalancedWord2 n) : 0 ≤ rho1 w v :=
  ENNReal.toReal_nonneg

/-- Supremum distance `ρ_∞(w, v)` between two words in `BalancedWord2 n`. -/
noncomputable def rhoInfty {n : ℕ} (w v : BalancedWord2 n) : ℝ :=
  (1 / (n : ℝ)) *
    (((Finset.Icc 1 (2 * n)).sup fun j ↦
      (|((prefixCountA w j : ℤ) - (prefixCountB w j : ℤ)) -
        ((prefixCountA v j : ℤ) - (prefixCountB v j : ℤ))|).toNat) : ℕ)

theorem rhoInfty_def {n : ℕ} (w v : BalancedWord2 n) :
    rhoInfty w v =
      (1 / (n : ℝ)) *
        (((Finset.Icc 1 (2 * n)).sup fun j ↦
          (|((prefixCountA w j : ℤ) - (prefixCountB w j : ℤ)) -
            ((prefixCountA v j : ℤ) - (prefixCountB v j : ℤ))|).toNat) : ℕ) := by rfl

@[simp]
theorem rhoInfty_self {n : ℕ} (w : BalancedWord2 n) : rhoInfty w w = 0 := by
  simp [rhoInfty]

theorem rhoInfty_comm {n : ℕ} (w v : BalancedWord2 n) : rhoInfty w v = rhoInfty v w := by
  simp only [rhoInfty]
  congr 3
  ext j
  rw [abs_sub_comm]

theorem rhoInfty_nonneg {n : ℕ} (w v : BalancedWord2 n) : 0 ≤ rhoInfty w v := by
  unfold rhoInfty
  positivity

/-! ### Exponential word product and probability spaces for two generators -/

/-- Evaluates a balanced word `w ∈ BalancedWord2 n` as the ordered product
`∏_{i=1}^{2n} exp((1 / n) • w[i])` in a topological ring `𝔸`. -/
noncomputable def wordExpProd {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]
    [Module ℝ 𝔸] (A B : 𝔸) {n : ℕ} (w : BalancedWord2 n) : 𝔸 :=
  (List.ofFn fun i : Fin (2 * n) ↦ NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter i).select A B)).prod

theorem wordExpProd_def {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]
    [Module ℝ 𝔸] (A B : 𝔸) {n : ℕ} (w : BalancedWord2 n) :
    wordExpProd A B w =
      (List.ofFn fun i : Fin (2 * n) ↦
        NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter i).select A B)).prod := by rfl

@[simp]
theorem wordExpProd_zero_word {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]
    [Module ℝ 𝔸] (A B : 𝔸) (w : BalancedWord2 0) : wordExpProd A B w = 1 := by
  simp [wordExpProd]

private theorem prod_ofFn_stdWord2_aux {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] [Module ℝ 𝔸] (A B : 𝔸) (c : ℝ) (m : ℕ) :
    (List.ofFn fun i : Fin (2 * m) ↦
      NormedSpace.exp (c • ((stdWord2 m).letter i).select A B)).prod =
      (NormedSpace.exp (c • A) * NormedSpace.exp (c • B)) ^ m := by
  induction m with
  | zero => simp
  | succ r ihr =>
    have hsplit :
        (List.ofFn fun i : Fin (2 * (r + 1)) ↦
          NormedSpace.exp (c • ((stdWord2 (r + 1)).letter i).select A B)) =
        (List.ofFn fun i : Fin (2 * r) ↦
          NormedSpace.exp (c • ((stdWord2 r).letter i).select A B)) ++
        [NormedSpace.exp (c • A), NormedSpace.exp (c • B)] := by
      apply List.ext_getElem
      · simp
      · intro k hk1 _
        rw [List.getElem_ofFn, stdWord2_letter]
        by_cases hk : k < 2 * r
        · rw [List.getElem_append_left (by simpa using hk), List.getElem_ofFn, stdWord2_letter]
        · rw [List.getElem_append_right (by simpa using not_lt.mp hk)]
          simp only [List.length_ofFn]
          rcases (show k = 2 * r ∨ k = 2 * r + 1 by simp at hk1; omega) with rfl | rfl
          · have hev : Even (2 * r) := even_two_mul r
            simp [hev]
          · have hne : ¬ Even (2 * r + 1) := by rintro ⟨t, ht⟩; omega
            simp [hne, show 2 * r + 1 - 2 * r = 1 by omega]
    rw [hsplit, List.prod_append, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
      pow_succ, ihr]

/-- For the alternating standard word `stdWord2 n = ABAB...AB`, the exponential product is the
Lie-Trotter product `(exp (A / n) * exp (B / n)) ^ n`. -/
theorem wordExpProd_stdWord2 {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]
    [Module ℝ 𝔸] (A B : 𝔸) (n : ℕ) :
    wordExpProd A B (stdWord2 n) =
      (NormedSpace.exp (((n : ℝ)⁻¹) • A) * NormedSpace.exp (((n : ℝ)⁻¹) • B)) ^ n :=
  prod_ofFn_stdWord2_aux A B ((n : ℝ)⁻¹) n

/-- Uniform probability measure on `BalancedWord2 n` assigning mass `1 / (2 * n).choose n` to each
word. -/
noncomputable def uniformWordMeasure2 (n : ℕ) : Measure (BalancedWord2 n) :=
  ProbabilityTheory.uniformOn Set.univ

theorem uniformWordMeasure2_def (n : ℕ) :
    uniformWordMeasure2 n = ProbabilityTheory.uniformOn Set.univ := by rfl

/-- `uniformWordMeasure2 n` is a probability measure for every `n : ℕ`. -/
instance instIsProbabilityMeasureUniformWordMeasure2 (n : ℕ) :
    IsProbabilityMeasure (uniformWordMeasure2 n) := by
  unfold uniformWordMeasure2
  infer_instance

/-- Sequence space `∏_{n : ℕ} BalancedWord2 n` of progressively longer two-letter balanced words. -/
abbrev WordSeq2 : Type := ∀ n : ℕ, BalancedWord2 n

/-- Countable product probability measure on `WordSeq2`. -/
noncomputable def productWordMeasure2 : Measure WordSeq2 :=
  Measure.infinitePi uniformWordMeasure2

theorem productWordMeasure2_def :
    productWordMeasure2 = Measure.infinitePi uniformWordMeasure2 := by rfl

/-- `productWordMeasure2` is a probability measure on `WordSeq2`. -/
instance instIsProbabilityMeasureProductWordMeasure2 :
    IsProbabilityMeasure productWordMeasure2 := by
  unfold productWordMeasure2
  infer_instance

end Papers.arxiv_2207_00613
