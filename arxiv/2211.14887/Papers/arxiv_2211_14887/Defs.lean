module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Noah Kravitz, "Cats in cubes",
   arXiv:2211.14887, https://arxiv.org/abs/2211.14887. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel

/-!
# Definitions for "Cats in cubes"

Core types, step vectors on discrete tori `(Fin d → ZMod n)` and `(i : Fin d) → ZMod (n i)`,
word and pair occurrence counters, and the Patchell--Spiro and generalized Patchell--Spiro
labelings.

## Main declarations

- `Papers.arxiv_2211_14887.Letter`: the three-letter alphabet `C`, `A`, `T`.
- `Papers.arxiv_2211_14887.stepVectors`: nonzero `{-1, 0, 1}` step vectors in `Fin d → ℤ`.
- `Papers.arxiv_2211_14887.countWord`, `countCat`, `countPair`, `countSetPair`: occurrence counts.
- `Papers.arxiv_2211_14887.patchellSpiro2D`, `modifiedPatchellSpiro2D`,
  `genPatchellSpiroCAT`, `IsGenPatchellSpiroCAT`, `IsGenPatchellSpiroWord`: extremal labelings.

## Source correspondence

Formalizes the definitions and constructions from `main.tex`
(`arXiv:2211.14887`, Sections 1 and 3, lines 80--127 and 206--215).

## Formalization Notes

See `README.md#formalization-notes` for the minor factor-of-2 proof-step discrepancy at
`main.tex:163`.
-/

public section

namespace Papers.arxiv_2211_14887

/-- The three-letter alphabet `{C, A, T}` used to label discrete tori. -/
inductive Letter : Type
  | C
  | A
  | T
  deriving DecidableEq, Repr

/-- Finite type instance for the three-element alphabet `Letter`. -/
instance instFintypeLetter : Fintype Letter :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i ↦ match i with | 0 => Letter.C | 1 => Letter.A | 2 => Letter.T
      invFun := fun l ↦ match l with | Letter.C => 0 | Letter.A => 1 | Letter.T => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun l ↦ by cases l <;> rfl }

@[simp]
theorem card_letter : Fintype.card Letter = 3 := by
  decide

/-- The finite set of nonzero `{-1, 0, 1}` step vectors in `Fin d → ℤ`. -/
def stepVectors (d : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ ({-1, 0, 1} : Finset ℤ)).erase 0

theorem stepVectors_def (d : ℕ) :
    stepVectors d = (Fintype.piFinset fun _ : Fin d ↦ ({-1, 0, 1} : Finset ℤ)).erase 0 := by
  rw [stepVectors]

@[simp]
theorem mem_stepVectors {d : ℕ} {y : Fin d → ℤ} :
    y ∈ stepVectors d ↔ (∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1) ∧ y ≠ 0 := by
  rw [stepVectors_def, Finset.mem_erase, Fintype.mem_piFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact and_comm

/-- Cardinality of `stepVectors d`, equal to `3 ^ d - 1`. -/
theorem card_stepVectors (d : ℕ) : (stepVectors d).card = 3 ^ d - 1 := by
  rw [stepVectors_def, Finset.card_erase_of_mem]
  · simp [Fintype.card_piFinset]
  · simp [Fintype.mem_piFinset]

/-- Closure of `stepVectors d` under coordinatewise negation. -/
theorem neg_mem_stepVectors {d : ℕ} {y : Fin d → ℤ} :
    -y ∈ stepVectors d ↔ y ∈ stepVectors d := by
  simp only [mem_stepVectors, Pi.neg_apply, neg_ne_zero]
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨fun i ↦ ?_, hne⟩
    rcases h i with hi | hi | hi <;> omega
  · rintro ⟨h, hne⟩
    refine ⟨fun i ↦ ?_, hne⟩
    rcases h i with hi | hi | hi <;> omega

/-- Project an integer step vector `y : Fin d → ℤ` to the discrete torus `(i : Fin d) → ZMod (n i)`.
-/
def castStep {d : ℕ} (n : Fin d → ℕ) (y : Fin d → ℤ) : (i : Fin d) → ZMod (n i) :=
  fun i ↦ (y i : ZMod (n i))

theorem castStep_def {d : ℕ} (n : Fin d → ℕ) (y : Fin d → ℤ) :
    castStep n y = fun i ↦ (y i : ZMod (n i)) := by
  ext i
  rw [castStep]

@[simp]
theorem castStep_apply {d : ℕ} (n : Fin d → ℕ) (y : Fin d → ℤ) (i : Fin d) :
    castStep n y i = (y i : ZMod (n i)) := by
  rw [castStep]

@[simp]
theorem castStep_zero {d : ℕ} (n : Fin d → ℕ) : castStep n 0 = 0 := by
  ext i
  simp [castStep_apply]

@[simp]
theorem castStep_neg {d : ℕ} (n : Fin d → ℕ) (y : Fin d → ℤ) :
    castStep n (-y) = -castStep n y := by
  ext i
  simp [castStep_apply]

@[simp]
theorem castStep_add {d : ℕ} (n : Fin d → ℕ) (y z : Fin d → ℤ) :
    castStep n (y + z) = castStep n y + castStep n z := by
  ext i
  simp [castStep_apply]

private lemma zmod_intCast_injOn_pm1 {m : ℕ} (hm : 3 ≤ m) :
    Set.InjOn (fun t : ℤ ↦ (t : ZMod m)) ({-1, 0, 1} : Finset ℤ) := by
  intro a ha b hb hab
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have h1 : ((-1 : ℤ) : ZMod m) ≠ ((0 : ℤ) : ZMod m) := by
    intro h
    have h' : ((-1 : ℤ) : ZMod m) + 1 = ((0 : ℤ) : ZMod m) + 1 := congrArg (· + 1) h
    simp only [Int.cast_neg, Int.cast_one, neg_add_cancel, Int.cast_zero, zero_add] at h'
    exact zero_ne_one h'
  have h2 : ((-1 : ℤ) : ZMod m) ≠ ((1 : ℤ) : ZMod m) := by
    intro h
    have h' : ((-1 : ℤ) : ZMod m) + 1 = ((1 : ℤ) : ZMod m) + 1 := congrArg (· + 1) h
    simp only [Int.cast_neg, Int.cast_one, neg_add_cancel] at h'
    have hv := congrArg ZMod.val h'
    have h2val : ((1 : ZMod m) + 1).val = 2 := by
      have : (1 : ZMod m) + 1 = ((2 : ℕ) : ZMod m) := by norm_num
      rw [this, ZMod.val_natCast_of_lt (by omega)]
    rw [ZMod.val_zero, h2val] at hv
    omega
  have h3 : ((0 : ℤ) : ZMod m) ≠ ((1 : ℤ) : ZMod m) := by
    simp only [Int.cast_zero, Int.cast_one, ne_eq]
    exact zero_ne_one
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · rfl
  · exact absurd hab h1
  · exact absurd hab h2
  · exact absurd hab.symm h1
  · rfl
  · exact absurd hab h3
  · exact absurd hab.symm h2
  · exact absurd hab.symm h3
  · rfl

/-- Injectivity of `castStep n` on `{-1, 0, 1}^d` when every side length `n i` is at least
`3`. -/
theorem castStep_injOn_of_three_le {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 3 ≤ n i) :
    Set.InjOn (castStep n) (Fintype.piFinset fun _ : Fin d ↦ ({-1, 0, 1} : Finset ℤ)) := by
  intro y hy z hz hyz
  ext i
  have hy' := Finset.mem_coe.1 hy
  have hz' := Finset.mem_coe.1 hz
  rw [Fintype.mem_piFinset] at hy' hz'
  exact zmod_intCast_injOn_pm1 (hn i) (hy' i) (hz' i) (congrFun hyz i)

/-- Injectivity of `castStep n` on `stepVectors d` when every side length `n i` is at least
`3`. -/
theorem castStep_injOn_stepVectors {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 3 ≤ n i) :
    Set.InjOn (castStep n) (stepVectors d) := by
  intro y hy z hz hyz
  rw [stepVectors_def] at hy hz
  exact castStep_injOn_of_three_le hn
    (Finset.erase_subset _ _ hy) (Finset.erase_subset _ _ hz) hyz

/-- Projection of any vector in `stepVectors d` under `castStep n` is nonzero when every `n i`
is at least `2`. -/
theorem castStep_ne_zero_of_mem_stepVectors {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 2 ≤ n i)
    {y : Fin d → ℤ} (hy : y ∈ stepVectors d) : castStep n y ≠ 0 := by
  rw [mem_stepVectors] at hy
  intro h
  apply hy.2
  ext i
  have hi := congrFun h i
  simp only [castStep_apply, Pi.zero_apply] at hi
  have hni : 2 ≤ n i := hn i
  have : NeZero (n i) := ⟨by omega⟩
  have : Fact (1 < n i) := ⟨by omega⟩
  rcases hy.1 i with h1 | h0 | h1
  · exfalso
    rw [h1, Int.cast_neg, Int.cast_one] at hi
    have h' : (-1 : ZMod (n i)) + 1 = 0 + 1 := congrArg (· + 1) hi
    rw [neg_add_cancel, zero_add] at h'
    exact zero_ne_one h'
  · exact h0
  · exfalso
    rw [h1, Int.cast_one] at hi
    exact one_ne_zero hi

/-- The `{-1, 0, 1}^d \ {0}` step vectors directly inside `(i : Fin d) → ZMod (n i)`. -/
def zmodStepVectors {d : ℕ} (n : Fin d → ℕ) :
    Finset ((i : Fin d) → ZMod (n i)) :=
  (Fintype.piFinset fun i : Fin d ↦ ({-1, 0, 1} : Finset (ZMod (n i)))).erase 0

theorem zmodStepVectors_def {d : ℕ} (n : Fin d → ℕ) :
    zmodStepVectors n =
      (Fintype.piFinset fun i : Fin d ↦ ({-1, 0, 1} : Finset (ZMod (n i)))).erase 0 := by
  rw [zmodStepVectors]

@[simp]
theorem mem_zmodStepVectors {d : ℕ} {n : Fin d → ℕ}
    {v : (i : Fin d) → ZMod (n i)} :
    v ∈ zmodStepVectors n ↔ (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧ v ≠ 0 := by
  rw [zmodStepVectors_def, Finset.mem_erase, Fintype.mem_piFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact and_comm

/-- The image of `stepVectors d` under `castStep n` equals `zmodStepVectors n` whenever
`∀ i, 3 ≤ n i`. -/
theorem image_castStep_stepVectors {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ i, 3 ≤ n i) :
    (stepVectors d).image (castStep n) = zmodStepVectors n := by
  ext v
  simp only [Finset.mem_image, mem_stepVectors, mem_zmodStepVectors]
  constructor
  · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
    refine ⟨fun i ↦ ?_, castStep_ne_zero_of_mem_stepVectors (fun i ↦ by have := hn i; omega)
      (mem_stepVectors.2 ⟨hy, hy0⟩)⟩
    rcases hy i with h | h | h
    · left; simp [h]
    · right; left; simp [h]
    · right; right; simp [h]
  · rintro ⟨hv, hv0⟩
    choose y hy using fun i ↦
      show ∃ t : ℤ, (t = -1 ∨ t = 0 ∨ t = 1) ∧ (t : ZMod (n i)) = v i by
        rcases hv i with h | h | h
        · exact ⟨-1, Or.inl rfl, by simp [h]⟩
        · exact ⟨0, Or.inr (Or.inl rfl), by simp [h]⟩
        · exact ⟨1, Or.inr (Or.inr rfl), by simp [h]⟩
    refine ⟨y, ⟨fun i ↦ (hy i).1, ?_⟩, funext fun i ↦ (hy i).2⟩
    intro hyz
    apply hv0
    ext i
    rw [← (hy i).2, hyz]
    simp

/-- Predicate asserting that the word `w` occurs in labeling `L` starting at `x` with step `y`. -/
def IsWordAt {d : ℕ} {n : Fin d → ℕ} {α : Type*} (w : List α)
    (L : ((i : Fin d) → ZMod (n i)) → α) (x : (i : Fin d) → ZMod (n i)) (y : Fin d → ℤ) : Prop :=
  y ∈ stepVectors d ∧ ∀ k : Fin w.length, L (x + (k : ℤ) • castStep n y) = w[k]

theorem isWordAt_def {d : ℕ} {n : Fin d → ℕ} {α : Type*} (w : List α)
    (L : ((i : Fin d) → ZMod (n i)) → α) (x : (i : Fin d) → ZMod (n i)) (y : Fin d → ℤ) :
    IsWordAt w L x y ↔
      y ∈ stepVectors d ∧ ∀ k : Fin w.length, L (x + (k : ℤ) • castStep n y) = w[k] :=
  Iff.rfl

/-- Decidability of `IsWordAt w L x y` when `α` has decidable equality. -/
instance instDecidableIsWordAt {d : ℕ} {n : Fin d → ℕ} {α : Type*} [DecidableEq α]
    (w : List α) (L : ((i : Fin d) → ZMod (n i)) → α)
    (x : (i : Fin d) → ZMod (n i)) (y : Fin d → ℤ) :
    Decidable (IsWordAt w L x y) := by
  rw [isWordAt_def]
  exact inferInstance

/-- Finset of all occurrences `(x, y)` of word `w` in labeling `L`. -/
def wordOccurrences {d : ℕ} {n : Fin d → ℕ} {α : Type*} [DecidableEq α] [∀ i, NeZero (n i)]
    (w : List α) (L : ((i : Fin d) → ZMod (n i)) → α) :
    Finset (((i : Fin d) → ZMod (n i)) × (Fin d → ℤ)) :=
  ((Finset.univ : Finset ((i : Fin d) → ZMod (n i))) ×ˢ stepVectors d).filter
    fun p ↦ ∀ k : Fin w.length, L (p.1 + (k : ℤ) • castStep n p.2) = w[k]

@[simp]
theorem mem_wordOccurrences {d : ℕ} {n : Fin d → ℕ} {α : Type*} [DecidableEq α]
    [∀ i, NeZero (n i)] {w : List α} {L : ((i : Fin d) → ZMod (n i)) → α}
    {p : ((i : Fin d) → ZMod (n i)) × (Fin d → ℤ)} :
    p ∈ wordOccurrences w L ↔ IsWordAt w L p.1 p.2 := by
  rw [wordOccurrences, isWordAt_def, Finset.mem_filter, Finset.mem_product]
  simp [and_comm]

/-- Number of occurrences of word `w` in labeling `L`. -/
def countWord {d : ℕ} {n : Fin d → ℕ} {α : Type*} [DecidableEq α] [∀ i, NeZero (n i)]
    (w : List α) (L : ((i : Fin d) → ZMod (n i)) → α) : ℕ :=
  (wordOccurrences w L).card

theorem countWord_def {d : ℕ} {n : Fin d → ℕ} {α : Type*} [DecidableEq α] [∀ i, NeZero (n i)]
    (w : List α) (L : ((i : Fin d) → ZMod (n i)) → α) :
    countWord w L = (wordOccurrences w L).card := by
  rw [countWord]

/-- Number of occurrences of `CAT` in labeling `L`. -/
def countCat {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter) : ℕ :=
  countWord [Letter.C, Letter.A, Letter.T] L

theorem countCat_def {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter) :
    countCat L = countWord [Letter.C, Letter.A, Letter.T] L := by
  rw [countCat]

theorem isWordAt_cat_iff {d : ℕ} {n : Fin d → ℕ}
    (L : ((i : Fin d) → ZMod (n i)) → Letter) (x : (i : Fin d) → ZMod (n i)) (y : Fin d → ℤ) :
    IsWordAt [Letter.C, Letter.A, Letter.T] L x y ↔
      y ∈ stepVectors d ∧ L x = Letter.C ∧ L (x + castStep n y) = Letter.A ∧
        L (x + (2 : ℤ) • castStep n y) = Letter.T := by
  rw [isWordAt_def]
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨hy, ?_, ?_, ?_⟩
    · simpa using h ⟨0, by decide⟩
    · simpa using h ⟨1, by decide⟩
    · simpa using h ⟨2, by decide⟩
  · rintro ⟨hy, h0, h1, h2⟩
    refine ⟨hy, fun k ↦ ?_⟩
    fin_cases k
    · simpa using h0
    · simpa using h1
    · simpa using h2

/-- Finset of all `CAT` occurrences in `L` containing point `p`. -/
def catsContaining {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter) (p : (i : Fin d) → ZMod (n i)) :
    Finset (((i : Fin d) → ZMod (n i)) × (Fin d → ℤ)) :=
  (wordOccurrences [Letter.C, Letter.A, Letter.T] L).filter fun q ↦
    p = q.1 ∨ p = q.1 + castStep n q.2 ∨ p = q.1 + (2 : ℤ) • castStep n q.2

@[simp]
theorem mem_catsContaining {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    {L : ((i : Fin d) → ZMod (n i)) → Letter} {p : (i : Fin d) → ZMod (n i)}
    {q : ((i : Fin d) → ZMod (n i)) × (Fin d → ℤ)} :
    q ∈ catsContaining L p ↔
      IsWordAt [Letter.C, Letter.A, Letter.T] L q.1 q.2 ∧
        (p = q.1 ∨ p = q.1 + castStep n q.2 ∨ p = q.1 + (2 : ℤ) • castStep n q.2) := by
  rw [catsContaining, Finset.mem_filter, mem_wordOccurrences]

/-- Number of adjacent pairs `(x, x + y)` with `P (L x)` and `Q (L (x + y))`. -/
def countSetPair {d : ℕ} {n : Fin d → ℕ} {α : Type*} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    ℕ :=
  (((Finset.univ : Finset ((i : Fin d) → ZMod (n i))) ×ˢ stepVectors d).filter
    fun p ↦ P (L p.1) ∧ Q (L (p.1 + castStep n p.2))).card

theorem countSetPair_def {d : ℕ} {n : Fin d → ℕ} {α : Type*} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    countSetPair L P Q =
      (((Finset.univ : Finset ((i : Fin d) → ZMod (n i))) ×ˢ stepVectors d).filter
        fun p ↦ P (L p.1) ∧ Q (L (p.1 + castStep n p.2))).card := by
  rw [countSetPair]

/-- Symmetry of `countSetPair L P Q` under swapping `P` and `Q`. -/
theorem countSetPair_comm {d : ℕ} {n : Fin d → ℕ} {α : Type*} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    countSetPair L P Q = countSetPair L Q P := by
  simp only [countSetPair_def]
  refine Finset.card_bij (fun p _ ↦ (p.1 + castStep n p.2, -p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨neg_mem_stepVectors.2 hp.1, hp.2.2, ?_⟩
    simpa [add_assoc] using hp.2.1
  · intro p₁ _ p₂ _ h
    have h2 : p₁.2 = p₂.2 := neg_inj.1 (congrArg Prod.snd h)
    have h1 : p₁.1 + castStep n p₁.2 = p₂.1 + castStep n p₂.2 := congrArg Prod.fst h
    rw [h2] at h1
    exact Prod.ext (add_right_cancel h1) h2
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    refine ⟨(q.1 + castStep n q.2, -q.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨neg_mem_stepVectors.2 hq.1, hq.2.2, ?_⟩
      simpa [add_assoc] using hq.2.1
    · ext i <;> simp

/-- Number of adjacent pairs `(x, x + y)` with `L x = a` and `L (x + y) = b`. -/
def countPair {d : ℕ} {n : Fin d → ℕ} {α : Type*} [DecidableEq α] [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → α) (a b : α) : ℕ :=
  countSetPair L (· = a) (· = b)

theorem countPair_def {d : ℕ} {n : Fin d → ℕ} {α : Type*} [DecidableEq α] [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → α) (a b : α) :
    countPair L a b = countSetPair L (· = a) (· = b) := by
  rw [countPair]

/-- Symmetry of `countPair L a b` under swapping `a` and `b`. -/
theorem countPair_comm {d : ℕ} {n : Fin d → ℕ} {α : Type*} [DecidableEq α] [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → α) (a b : α) :
    countPair L a b = countPair L b a :=
  countSetPair_comm L (· = a) (· = b)

/-- Equivalence between `countCat L` and counting triples over `zmodStepVectors n` when every
side length `n i` is at least `3`. -/
theorem countCat_eq_zmod {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (hn : ∀ i, 3 ≤ n i) (L : ((i : Fin d) → ZMod (n i)) → Letter) :
    countCat L =
      (((Finset.univ : Finset ((i : Fin d) → ZMod (n i))) ×ˢ zmodStepVectors n).filter
        fun p ↦ L p.1 = Letter.C ∧ L (p.1 + p.2) = Letter.A ∧
          L (p.1 + (2 : ℤ) • p.2) = Letter.T).card := by
  rw [countCat_def, countWord_def]
  refine Finset.card_bij (fun p _ ↦ (p.1, castStep n p.2)) ?_ ?_ ?_
  · intro p hp
    rw [mem_wordOccurrences, isWordAt_cat_iff] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    refine ⟨?_, hp.2⟩
    rw [← image_castStep_stepVectors hn]
    exact Finset.mem_image_of_mem _ hp.1
  · intro p₁ hp₁ p₂ hp₂ h
    rw [mem_wordOccurrences] at hp₁ hp₂
    have h' := Prod.ext_iff.1 h
    exact Prod.ext h'.1 (castStep_injOn_stepVectors hn hp₁.1 hp₂.1 h'.2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    have hmem : q.2 ∈ (stepVectors d).image (castStep n) := by
      rw [image_castStep_stepVectors hn]
      exact hq.1
    rcases Finset.mem_image.1 hmem with ⟨y, hy, hyq⟩
    refine ⟨(q.1, y), ?_, Prod.ext rfl hyq⟩
    rw [mem_wordOccurrences, isWordAt_cat_iff, hyq]
    exact ⟨hy, hq.2⟩

/-- Equivalence between `countPair L a b` and counting adjacent pairs over `zmodStepVectors n`
when every side length `n i` is at least `3`. -/
theorem countPair_eq_zmod {d : ℕ} {n : Fin d → ℕ} {α : Type*} [DecidableEq α] [∀ i, NeZero (n i)]
    (hn : ∀ i, 3 ≤ n i) (L : ((i : Fin d) → ZMod (n i)) → α) (a b : α) :
    countPair L a b =
      (((Finset.univ : Finset ((i : Fin d) → ZMod (n i))) ×ˢ zmodStepVectors n).filter
        fun p ↦ L p.1 = a ∧ L (p.1 + p.2) = b).card := by
  rw [countPair_def, countSetPair_def]
  refine Finset.card_bij (fun p _ ↦ (p.1, castStep n p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨?_, hp.2⟩
    rw [← image_castStep_stepVectors hn]
    exact Finset.mem_image_of_mem _ hp.1
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp₁ hp₂
    have h' := Prod.ext_iff.1 h
    exact Prod.ext h'.1 (castStep_injOn_stepVectors hn hp₁.1 hp₂.1 h'.2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    have hmem : q.2 ∈ (stepVectors d).image (castStep n) := by
      rw [image_castStep_stepVectors hn]
      exact hq.1
    rcases Finset.mem_image.1 hmem with ⟨y, hy, hyq⟩
    refine ⟨(q.1, y), ?_, Prod.ext rfl hyq⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    rw [hyq]
    exact ⟨hy, hq.2⟩

/-- Original 2-dimensional Patchell--Spiro labeling of `(Z/nZ)^2` when `4 ∣ n`. -/
def patchellSpiro2D {n : ℕ} (hn : 4 ∣ n) (x : Fin 2 → ZMod n) : Letter :=
  let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2)
  let mod4 := ZMod.castHom hn (ZMod 4)
  if mod2 (x 0) = 0 then Letter.A
  else if mod4 (x 0) = 1 then Letter.C
  else Letter.T

theorem patchellSpiro2D_def {n : ℕ} (hn : 4 ∣ n) (x : Fin 2 → ZMod n) :
    patchellSpiro2D hn x =
      if ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2) (x 0) = 0 then Letter.A
      else if ZMod.castHom hn (ZMod 4) (x 0) = 1 then Letter.C
      else Letter.T := by
  rw [patchellSpiro2D]

/-- Modified 2-dimensional Patchell--Spiro labeling of `(Z/nZ)^2` when `4 ∣ n`. -/
def modifiedPatchellSpiro2D {n : ℕ} (hn : 4 ∣ n) (x : Fin 2 → ZMod n) : Letter :=
  let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2)
  let mod4 := ZMod.castHom hn (ZMod 4)
  if mod2 (x 0) = 0 then Letter.A
  else if mod4 (x 0 + 2 * x 1) = 1 then Letter.C
  else Letter.T

theorem modifiedPatchellSpiro2D_def {n : ℕ} (hn : 4 ∣ n) (x : Fin 2 → ZMod n) :
    modifiedPatchellSpiro2D hn x =
      if ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2) (x 0) = 0 then Letter.A
      else if ZMod.castHom hn (ZMod 4) (x 0 + 2 * x 1) = 1 then Letter.C
      else Letter.T := by
  rw [modifiedPatchellSpiro2D]

/-- Generalized Patchell--Spiro labeling of `(Z/nZ)^d` (with `4 ∣ n`) determined by
distinguished coordinate `r : Fin d`, parity shift `s : ZMod 2` of the `A`-hyperplanes, and phase
choice `ε : ({j : Fin d // j ≠ r} → ZMod 2) → Bool` on the odd cosets. -/
def genPatchellSpiroCAT {d n : ℕ} (hn : 4 ∣ n) (r : Fin d) (s : ZMod 2)
    (ε : ({j : Fin d // j ≠ r} → ZMod 2) → Bool) (x : Fin d → ZMod n) : Letter :=
  let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2)
  let mod4 := ZMod.castHom hn (ZMod 4)
  let xr := x r - (s.val : ZMod n)
  if mod2 xr = 0 then Letter.A
  else if decide (mod4 xr = 1) = ε (fun j ↦ mod2 (x j.1)) then Letter.C
  else Letter.T

theorem genPatchellSpiroCAT_def {d n : ℕ} (hn : 4 ∣ n) (r : Fin d) (s : ZMod 2)
    (ε : ({j : Fin d // j ≠ r} → ZMod 2) → Bool) (x : Fin d → ZMod n) :
    genPatchellSpiroCAT hn r s ε x =
      let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2)
      let mod4 := ZMod.castHom hn (ZMod 4)
      let xr := x r - (s.val : ZMod n)
      if mod2 xr = 0 then Letter.A
      else if decide (mod4 xr = 1) = ε (fun j ↦ mod2 (x j.1)) then Letter.C
      else Letter.T := by
  rw [genPatchellSpiroCAT]

/-- Predicate characterizing generalized Patchell--Spiro labelings of `(Z/nZ)^d`. -/
def IsGenPatchellSpiroCAT {d n : ℕ} (L : (Fin d → ZMod n) → Letter) : Prop :=
  ∃ (hn : 4 ∣ n) (r : Fin d) (s : ZMod 2) (ε : ({j : Fin d // j ≠ r} → ZMod 2) → Bool),
    L = genPatchellSpiroCAT hn r s ε

theorem isGenPatchellSpiroCAT_iff {d n : ℕ} (L : (Fin d → ZMod n) → Letter) :
    IsGenPatchellSpiroCAT L ↔
      ∃ (hn : 4 ∣ n) (r : Fin d) (s : ZMod 2) (ε : ({j : Fin d // j ≠ r} → ZMod 2) → Bool),
        L = genPatchellSpiroCAT hn r s ε :=
  Iff.rfl

/-- Predicate characterizing generalized Patchell--Spiro labelings on an asymmetric discrete
torus `(i : Fin d) → ZMod (n i)`. -/
def IsGenPatchellSpiroCATAsymm {d : ℕ} {n : Fin d → ℕ}
    (L : ((i : Fin d) → ZMod (n i)) → Letter) : Prop :=
  ∃ (r : Fin d) (hn : 4 ∣ n r) (s : ZMod 2) (ε : ((i : Fin d) → ZMod (n i)) → Bool),
    (∀ x j, ε (Function.update x j (x j + 2)) = ε x) ∧
      ∀ x, L x =
        let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2)
        let mod4 := ZMod.castHom hn (ZMod 4)
        let xr := x r - (s.val : ZMod (n r))
        if mod2 xr = 0 then Letter.A
        else if decide (mod4 xr = 1) = ε x then Letter.C
        else Letter.T

theorem isGenPatchellSpiroCATAsymm_iff {d : ℕ} {n : Fin d → ℕ}
    (L : ((i : Fin d) → ZMod (n i)) → Letter) :
    IsGenPatchellSpiroCATAsymm L ↔
      ∃ (r : Fin d) (hn : 4 ∣ n r) (s : ZMod 2) (ε : ((i : Fin d) → ZMod (n i)) → Bool),
        (∀ x j, ε (Function.update x j (x j + 2)) = ε x) ∧
          ∀ x, L x =
            let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2)
            let mod4 := ZMod.castHom hn (ZMod 4)
            let xr := x r - (s.val : ZMod (n r))
            if mod2 xr = 0 then Letter.A
            else if decide (mod4 xr = 1) = ε x then Letter.C
            else Letter.T :=
  Iff.rfl

/-- Folding index `0, 1, ..., r-1, r-2, ..., 1` of period `2r - 2`. -/
def foldIndex (r k : ℕ) : ℕ :=
  if k < r then k else 2 * r - 2 - k

theorem foldIndex_def (r k : ℕ) :
    foldIndex r k = if k < r then k else 2 * r - 2 - k := by
  rw [foldIndex]

@[simp]
theorem foldIndex_of_lt {r k : ℕ} (hk : k < r) : foldIndex r k = k := by
  simp [foldIndex_def, hk]

/-- Evaluation of `foldIndex r k` on the descending branch `r ≤ k` as `2 * r - 2 - k`. -/
theorem foldIndex_of_le {r k : ℕ} (hk : r ≤ k) : foldIndex r k = 2 * r - 2 - k := by
  simp [foldIndex_def, not_lt.2 hk]

/-- Strict upper bound `foldIndex r k < r` whenever `2 ≤ r`. -/
theorem foldIndex_lt {r k : ℕ} (hr : 2 ≤ r) : foldIndex r k < r := by
  rw [foldIndex_def]
  split_ifs with h
  · exact h
  · omega

@[simp]
theorem foldIndex_eq_zero_iff {r k : ℕ} (hr : 2 ≤ r) (hk : k < 2 * r - 2) :
    foldIndex r k = 0 ↔ k = 0 := by
  rw [foldIndex_def]
  split_ifs with h <;> omega

/-- Generalized Patchell--Spiro labeling for a word `w` of length `r ≥ 2`: for `r = 3` this
permits independent phases `ε_y` on the `2^{d-1}` parity cosets; for `r = 2` and `r ≥ 4` the
labeling is periodic along one coordinate via `foldIndex`. -/
def IsGenPatchellSpiroWord {d n : ℕ} {α : Type*} (w : List α)
    (L : (Fin d → ZMod n) → α) : Prop :=
  ∃ hm : (2 * w.length - 2) ∣ n,
    if hw3 : w.length = 3 then
      have hn4 : 4 ∣ n := by rwa [hw3] at hm
      ∃ (r : Fin d) (s : ZMod 2) (ε : ({j : Fin d // j ≠ r} → ZMod 2) → Bool),
        ∀ x, L x = match genPatchellSpiroCAT hn4 r s ε x with
          | Letter.C => w[0]'(by omega)
          | Letter.A => w[1]'(by omega)
          | Letter.T => w[2]'(by omega)
    else
      ∃ (hw2 : 2 ≤ w.length) (r : Fin d) (c : ZMod n),
        have : NeZero (2 * w.length - 2) := ⟨by omega⟩
        let modM := ZMod.castHom hm (ZMod (2 * w.length - 2))
        ∀ x, L x = w[foldIndex w.length (modM (x r - c)).val]'(foldIndex_lt hw2)

theorem isGenPatchellSpiroWord_iff {d n : ℕ} {α : Type*} (w : List α)
    (L : (Fin d → ZMod n) → α) :
    IsGenPatchellSpiroWord w L ↔
      ∃ hm : (2 * w.length - 2) ∣ n,
        if hw3 : w.length = 3 then
          have hn4 : 4 ∣ n := by rwa [hw3] at hm
          ∃ (r : Fin d) (s : ZMod 2) (ε : ({j : Fin d // j ≠ r} → ZMod 2) → Bool),
            ∀ x, L x = match genPatchellSpiroCAT hn4 r s ε x with
              | Letter.C => w[0]'(by omega)
              | Letter.A => w[1]'(by omega)
              | Letter.T => w[2]'(by omega)
        else
          ∃ (hw2 : 2 ≤ w.length) (r : Fin d) (c : ZMod n),
            have : NeZero (2 * w.length - 2) := ⟨by omega⟩
            let modM := ZMod.castHom hm (ZMod (2 * w.length - 2))
            ∀ x, L x = w[foldIndex w.length (modM (x r - c)).val]'(foldIndex_lt hw2) :=
  Iff.rfl

end Papers.arxiv_2211_14887
