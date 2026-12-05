module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Chi, Long-Tu Yuan, "The Turán number
   for the edge blow-up of trees: The missing case", arXiv:2206.05162,
   https://arxiv.org/abs/2206.05162, DOI: https://doi.org/10.1016/j.disc.2023.113370. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05162.Defs
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic.NormNum

/-!
# Wang–Hou–Liu–Ma (2021) §1 Discrepancy Definitions and Witnesses (`arXiv:2206.05162`)

This module formalizes the Wang–Hou–Liu–Ma (2021) Section 1 piecewise Turán number formula
definitions (`whlmG1`, `whlmG2`, `whlmB0`, `whlmThreshold`, `whlmCase1Cond`..`whlmCase4Cond`,
`whlmCase1Val`..`whlmCase4Val`) and explicit discrepancy witnesses (`whlmTwoLeafStar`,
`whlm_formula_overlap_witness`, `whlm_formula_overlap_contradicts_piecewise`,
`whlm_formula_gap_witness`) discussed in Cheng Chi and Long-Tu Yuan's paper (`arXiv:2206.05162`),
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2206_05162

open SimpleGraph

/-! ### Wang–Hou–Liu–Ma (2021) §1 Discrepancy Definitions and Witnesses -/

/-- The WHLM function $g_1(k)$ from `main.tex:268-272`: `k ^ 2 - 3 * k / 2` for even `k`, and
`k ^ 2 - (3 * k - 1) / 2` for odd `k`. -/
def whlmG1 (k : ℕ) : ℕ :=
  if Even k then k ^ 2 - 3 * k / 2 else k ^ 2 - (3 * k - 1) / 2

/-- Definitional unfolding of `whlmG1`. -/
theorem whlmG1_def :
    whlmG1 = fun k ↦ if Even k then k ^ 2 - 3 * k / 2 else k ^ 2 - (3 * k - 1) / 2 := by
  ext k
  rw [whlmG1]

@[simp]
theorem whlmG1_of_even {k : ℕ} (hk : Even k) : whlmG1 k = k ^ 2 - 3 * k / 2 := by
  rw [whlmG1_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hk h

@[simp]
theorem whlmG1_of_not_even {k : ℕ} (hk : ¬ Even k) : whlmG1 k = k ^ 2 - (3 * k - 1) / 2 := by
  rw [whlmG1_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hk

/-- The WHLM function $g_2(k)$ from `main.tex:274-278`: `k ^ 2 - 3 * k / 2` for even `k`, and
`k ^ 2 - k` for odd `k`. -/
def whlmG2 (k : ℕ) : ℕ :=
  if Even k then k ^ 2 - 3 * k / 2 else k ^ 2 - k

/-- Definitional unfolding of `whlmG2`. -/
theorem whlmG2_def :
    whlmG2 = fun k ↦ if Even k then k ^ 2 - 3 * k / 2 else k ^ 2 - k := by
  ext k
  rw [whlmG2]

@[simp]
theorem whlmG2_of_even {k : ℕ} (hk : Even k) : whlmG2 k = k ^ 2 - 3 * k / 2 := by
  rw [whlmG2_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hk h

@[simp]
theorem whlmG2_of_not_even {k : ℕ} (hk : ¬ Even k) : whlmG2 k = k ^ 2 - k := by
  rw [whlmG2_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hk

/-- The WHLM subset `B₀ ⊆ B` of vertices having at least two neighbors in
`A₀ = {x ∈ A | (T.neighborSet x).ncard = T.minDegreeOn A}` (`main.tex:283`). -/
noncomputable def whlmB0 {W : Type*} (T : SimpleGraph W) (A B : Set W) : Set W :=
  {y ∈ B | 2 ≤ (T.neighborSet y ∩ {x ∈ A | (T.neighborSet x).ncard = T.minDegreeOn A}).ncard}

/-- Definitional unfolding of `whlmB0`. -/
theorem whlmB0_def {W : Type*} (T : SimpleGraph W) (A B : Set W) :
    whlmB0 T A B =
      {y ∈ B |
        2 ≤ (T.neighborSet y ∩ {x ∈ A | (T.neighborSet x).ncard = T.minDegreeOn A}).ncard} := by
  rw [whlmB0]

@[simp, grind =]
theorem mem_whlmB0_iff {W : Type*} {T : SimpleGraph W} {A B : Set W} {y : W} :
    y ∈ whlmB0 T A B ↔
      y ∈ B ∧
        2 ≤ (T.neighborSet y ∩ {x ∈ A | (T.neighborSet x).ncard = T.minDegreeOn A}).ncard := by
  rw [whlmB0_def]
  rfl

/-- The WHLM threshold integer $q - 1 - \lceil (k - 1) / (q - 1) \rceil$ (`main.tex:290-291`).
Case predicates guard `2 ≤ q` so totalized `/ 0 = 0` is never reached. -/
def whlmThreshold (q k : ℕ) : ℤ :=
  (q : ℤ) - 1 - Int.ceil (((k : ℚ) - 1) / ((q : ℚ) - 1))

/-- Definitional unfolding of `whlmThreshold`. -/
theorem whlmThreshold_def :
    whlmThreshold =
      fun q k : ℕ ↦ (q : ℤ) - 1 - Int.ceil (((k : ℚ) - 1) / ((q : ℚ) - 1)) := by
  ext q k
  rw [whlmThreshold]

/-- Pointwise formula for `whlmThreshold`. -/
theorem whlmThreshold_apply (q k : ℕ) :
    whlmThreshold q k = (q : ℤ) - 1 - Int.ceil (((k : ℚ) - 1) / ((q : ℚ) - 1)) := by
  rw [whlmThreshold_def]

@[simp]
theorem whlmThreshold_one_right (q : ℕ) : whlmThreshold q 1 = (q : ℤ) - 1 := by
  rw [whlmThreshold_apply]
  simp

/-- Case 1 condition (`main.tex:288`): `k = T.minDegreeOn A` is even. -/
def whlmCase1Cond {W : Type*} (T : SimpleGraph W) (A : Set W) : Prop :=
  Even (T.minDegreeOn A)

/-- Definitional unfolding of `whlmCase1Cond`. -/
theorem whlmCase1Cond_def {W : Type*} (T : SimpleGraph W) (A : Set W) :
    whlmCase1Cond T A = Even (T.minDegreeOn A) := by
  rw [whlmCase1Cond]

@[simp, grind =]
theorem whlmCase1Cond_iff {W : Type*} {T : SimpleGraph W} {A : Set W} :
    whlmCase1Cond T A ↔ Even (T.minDegreeOn A) := by
  rw [whlmCase1Cond_def]

/-- Case 2 condition (`main.tex:289`): `k = T.minDegreeOn A` is odd and `B₀ = ∅`. -/
def whlmCase2Cond {W : Type*} (T : SimpleGraph W) (A B : Set W) : Prop :=
  ¬ Even (T.minDegreeOn A) ∧ whlmB0 T A B = ∅

/-- Definitional unfolding of `whlmCase2Cond`. -/
theorem whlmCase2Cond_def {W : Type*} (T : SimpleGraph W) (A B : Set W) :
    whlmCase2Cond T A B = (¬ Even (T.minDegreeOn A) ∧ whlmB0 T A B = ∅) := by
  rw [whlmCase2Cond]

@[simp, grind =]
theorem whlmCase2Cond_iff {W : Type*} {T : SimpleGraph W} {A B : Set W} :
    whlmCase2Cond T A B ↔ ¬ Even (T.minDegreeOn A) ∧ whlmB0 T A B = ∅ := by
  rw [whlmCase2Cond_def]

/-- Case 3 condition (`main.tex:290`): `k` is odd, `2 ≤ q`, `B₀.Nonempty`, and
`0 ≤ b ≤ whlmThreshold q k` where `b = T.minDegreeOn B₀ - 2`. -/
def whlmCase3Cond {W : Type*} (T : SimpleGraph W) (A B : Set W) : Prop :=
  let q := A.ncard
  let k := T.minDegreeOn A
  let b : ℤ := (T.minDegreeOn (whlmB0 T A B) : ℤ) - 2
  ¬ Even k ∧ 2 ≤ q ∧ (whlmB0 T A B).Nonempty ∧ 0 ≤ b ∧ b ≤ whlmThreshold q k

/-- Definitional unfolding of `whlmCase3Cond`. -/
theorem whlmCase3Cond_def {W : Type*} (T : SimpleGraph W) (A B : Set W) :
    whlmCase3Cond T A B =
      (¬ Even (T.minDegreeOn A) ∧ 2 ≤ A.ncard ∧ (whlmB0 T A B).Nonempty ∧
        0 ≤ (T.minDegreeOn (whlmB0 T A B) : ℤ) - 2 ∧
        (T.minDegreeOn (whlmB0 T A B) : ℤ) - 2 ≤ whlmThreshold A.ncard (T.minDegreeOn A)) := by
  rw [whlmCase3Cond]

@[simp, grind =]
theorem whlmCase3Cond_iff {W : Type*} {T : SimpleGraph W} {A B : Set W} :
    whlmCase3Cond T A B ↔
      ¬ Even (T.minDegreeOn A) ∧ 2 ≤ A.ncard ∧ (whlmB0 T A B).Nonempty ∧
        0 ≤ (T.minDegreeOn (whlmB0 T A B) : ℤ) - 2 ∧
        (T.minDegreeOn (whlmB0 T A B) : ℤ) - 2 ≤ whlmThreshold A.ncard (T.minDegreeOn A) := by
  rw [whlmCase3Cond_def]

/-- Case 4 condition (`main.tex:291`): `k` is odd, `2 ≤ q`, `B₀.Nonempty`, and
`max 1 (whlmThreshold q k) ≤ b` where `b = T.minDegreeOn B₀ - 2`. -/
def whlmCase4Cond {W : Type*} (T : SimpleGraph W) (A B : Set W) : Prop :=
  let q := A.ncard
  let k := T.minDegreeOn A
  let b : ℤ := (T.minDegreeOn (whlmB0 T A B) : ℤ) - 2
  ¬ Even k ∧ 2 ≤ q ∧ (whlmB0 T A B).Nonempty ∧ max 1 (whlmThreshold q k) ≤ b

/-- Definitional unfolding of `whlmCase4Cond`. -/
theorem whlmCase4Cond_def {W : Type*} (T : SimpleGraph W) (A B : Set W) :
    whlmCase4Cond T A B =
      (¬ Even (T.minDegreeOn A) ∧ 2 ≤ A.ncard ∧ (whlmB0 T A B).Nonempty ∧
        max 1 (whlmThreshold A.ncard (T.minDegreeOn A)) ≤
          (T.minDegreeOn (whlmB0 T A B) : ℤ) - 2) := by
  rw [whlmCase4Cond]

@[simp, grind =]
theorem whlmCase4Cond_iff {W : Type*} {T : SimpleGraph W} {A B : Set W} :
    whlmCase4Cond T A B ↔
      ¬ Even (T.minDegreeOn A) ∧ 2 ≤ A.ncard ∧ (whlmB0 T A B).Nonempty ∧
        max 1 (whlmThreshold A.ncard (T.minDegreeOn A)) ≤
          (T.minDegreeOn (whlmB0 T A B) : ℤ) - 2 := by
  rw [whlmCase4Cond_def]

/-- Case 1 formula value `h(n, p, q) + g_1(k)` (`main.tex:288`). -/
noncomputable def whlmCase1Val {W : Type*} (T : SimpleGraph W) (A : Set W) (n p : ℕ) : ℕ :=
  turanApexEdgeCount n p A.ncard + whlmG1 (T.minDegreeOn A)

/-- Definitional unfolding of `whlmCase1Val`. -/
theorem whlmCase1Val_def {W : Type*} (T : SimpleGraph W) (A : Set W) :
    whlmCase1Val T A = fun n p ↦ turanApexEdgeCount n p A.ncard + whlmG1 (T.minDegreeOn A) := by
  ext n p
  rw [whlmCase1Val]

@[simp]
theorem whlmCase1Val_apply {W : Type*} (T : SimpleGraph W) (A : Set W) (n p : ℕ) :
    whlmCase1Val T A n p = turanApexEdgeCount n p A.ncard + whlmG1 (T.minDegreeOn A) := by
  rw [whlmCase1Val_def]

/-- Case 2 formula value `h(n, p, q) + g_2(k)` (`main.tex:289`). -/
noncomputable def whlmCase2Val {W : Type*} (T : SimpleGraph W) (A : Set W) (n p : ℕ) : ℕ :=
  turanApexEdgeCount n p A.ncard + whlmG2 (T.minDegreeOn A)

/-- Definitional unfolding of `whlmCase2Val`. -/
theorem whlmCase2Val_def {W : Type*} (T : SimpleGraph W) (A : Set W) :
    whlmCase2Val T A = fun n p ↦ turanApexEdgeCount n p A.ncard + whlmG2 (T.minDegreeOn A) := by
  ext n p
  rw [whlmCase2Val]

@[simp]
theorem whlmCase2Val_apply {W : Type*} (T : SimpleGraph W) (A : Set W) (n p : ℕ) :
    whlmCase2Val T A n p = turanApexEdgeCount n p A.ncard + whlmG2 (T.minDegreeOn A) := by
  rw [whlmCase2Val_def]

/-- Case 3 formula value `h(n, p, q) + g_1(k)` (`main.tex:290`). -/
noncomputable def whlmCase3Val {W : Type*} (T : SimpleGraph W) (A : Set W) (n p : ℕ) : ℕ :=
  turanApexEdgeCount n p A.ncard + whlmG1 (T.minDegreeOn A)

/-- Definitional unfolding of `whlmCase3Val`. -/
theorem whlmCase3Val_def {W : Type*} (T : SimpleGraph W) (A : Set W) :
    whlmCase3Val T A = fun n p ↦ turanApexEdgeCount n p A.ncard + whlmG1 (T.minDegreeOn A) := by
  ext n p
  rw [whlmCase3Val]

@[simp]
theorem whlmCase3Val_apply {W : Type*} (T : SimpleGraph W) (A : Set W) (n p : ℕ) :
    whlmCase3Val T A n p = turanApexEdgeCount n p A.ncard + whlmG1 (T.minDegreeOn A) := by
  rw [whlmCase3Val_def]

/-- Case 4 formula value `h'(n, p, q) + g_2(k) + ⌊(q - 1)(b - 1) / 2⌋` (`main.tex:291`). -/
noncomputable def whlmCase4Val {W : Type*} (T : SimpleGraph W) (A B : Set W) (n p : ℕ) : ℕ :=
  let q := A.ncard
  let k := T.minDegreeOn A
  let b := T.minDegreeOn (whlmB0 T A B) - 2
  turanIndepEdgeCount n p q + whlmG2 k + (q - 1) * (b - 1) / 2

/-- Definitional unfolding of `whlmCase4Val`. -/
theorem whlmCase4Val_def {W : Type*} (T : SimpleGraph W) (A B : Set W) :
    whlmCase4Val T A B = fun n p ↦
      turanIndepEdgeCount n p A.ncard + whlmG2 (T.minDegreeOn A) +
        (A.ncard - 1) * (T.minDegreeOn (whlmB0 T A B) - 2 - 1) / 2 := by
  ext n p
  rw [whlmCase4Val]

@[simp]
theorem whlmCase4Val_apply {W : Type*} (T : SimpleGraph W) (A B : Set W) (n p : ℕ) :
    whlmCase4Val T A B n p =
      turanIndepEdgeCount n p A.ncard + whlmG2 (T.minDegreeOn A) +
        (A.ncard - 1) * (T.minDegreeOn (whlmB0 T A B) - 2 - 1) / 2 := by
  rw [whlmCase4Val_def]

/-- Parametrized tree on `Fin m ⊕ Fin (1 + 2 * m)` where `.inr 0` joins every `.inl i`, and
`.inr (1 + 2 * i)` and `.inr (2 + 2 * i)` are leaves attached to `.inl i`. -/
def whlmTwoLeafStar (m : ℕ) : SimpleGraph (Fin m ⊕ Fin (1 + 2 * m)) where
  Adj
    | .inl i, .inr j => j.1 = 0 ∨ (1 ≤ j.1 ∧ (j.1 - 1) / 2 = i.1)
    | .inr j, .inl i => j.1 = 0 ∨ (1 ≤ j.1 ∧ (j.1 - 1) / 2 = i.1)
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => id
    | .inl _, .inr _ | .inr _, .inl _ => id
    | .inr _, .inr _ => id
  loopless.irrefl
    | .inl _ => id
    | .inr _ => id

/-- Definitional unfolding of `whlmTwoLeafStar`. -/
theorem whlmTwoLeafStar_def (m : ℕ) :
    (whlmTwoLeafStar m).Adj = fun x y ↦ match x, y with
      | .inl i, .inr j => j.1 = 0 ∨ (1 ≤ j.1 ∧ (j.1 - 1) / 2 = i.1)
      | .inr j, .inl i => j.1 = 0 ∨ (1 ≤ j.1 ∧ (j.1 - 1) / 2 = i.1)
      | .inl _, .inl _ => False
      | .inr _, .inr _ => False := by
  ext x y
  cases x <;> cases y <;> rfl

@[simp, grind =]
theorem whlmTwoLeafStar_adj_inl_inr {m : ℕ} {i : Fin m} {j : Fin (1 + 2 * m)} :
    (whlmTwoLeafStar m).Adj (.inl i) (.inr j) ↔
      j.1 = 0 ∨ (1 ≤ j.1 ∧ (j.1 - 1) / 2 = i.1) := by
  rw [whlmTwoLeafStar_def]

@[simp, grind =]
theorem whlmTwoLeafStar_adj_inr_inl {m : ℕ} {j : Fin (1 + 2 * m)} {i : Fin m} :
    (whlmTwoLeafStar m).Adj (.inr j) (.inl i) ↔
      j.1 = 0 ∨ (1 ≤ j.1 ∧ (j.1 - 1) / 2 = i.1) := by
  rw [whlmTwoLeafStar_def]

@[simp]
theorem not_whlmTwoLeafStar_adj_inl_inl {m : ℕ} (i₁ i₂ : Fin m) :
    ¬ (whlmTwoLeafStar m).Adj (.inl i₁) (.inl i₂) := by
  rw [whlmTwoLeafStar_def]
  exact id

@[simp]
theorem not_whlmTwoLeafStar_adj_inr_inr {m : ℕ} (j₁ j₂ : Fin (1 + 2 * m)) :
    ¬ (whlmTwoLeafStar m).Adj (.inr j₁) (.inr j₂) := by
  rw [whlmTwoLeafStar_def]
  exact id

/-- Decidability of adjacency in `whlmTwoLeafStar m`. -/
instance instDecidableRelWhlmTwoLeafStarAdj (m : ℕ) :
    DecidableRel (whlmTwoLeafStar m).Adj
  | .inl _, .inl _ => isFalse (not_whlmTwoLeafStar_adj_inl_inl _ _)
  | .inl _, .inr _ => decidable_of_iff' _ whlmTwoLeafStar_adj_inl_inr
  | .inr _, .inl _ => decidable_of_iff' _ whlmTwoLeafStar_adj_inr_inl
  | .inr _, .inr _ => isFalse (not_whlmTwoLeafStar_adj_inr_inr _ _)

private noncomputable def whlmTwoLeafStarEdgeEquiv (m : ℕ) :
    (Fin m ⊕ Fin (2 * m)) ≃ (whlmTwoLeafStar m).edgeSet := by
  let f : Fin m ⊕ Fin (2 * m) → (whlmTwoLeafStar m).edgeSet
    | .inl i =>
      ⟨s(.inl i, .inr ⟨0, by omega⟩), by
        rw [mem_edgeSet, whlmTwoLeafStar_adj_inl_inr]
        exact Or.inl rfl⟩
    | .inr k =>
      ⟨s(.inl ⟨k.1 / 2, by have := k.isLt; omega⟩, .inr ⟨k.1 + 1, by have := k.isLt; omega⟩), by
        rw [mem_edgeSet, whlmTwoLeafStar_adj_inl_inr]
        exact Or.inr ⟨Nat.succ_le_succ (Nat.zero_le _), by simp⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (i₁ | k₁) (i₂ | k₂) h <;>
      have hs := Sym2.eq_iff.mp (congrArg Subtype.val h) <;>
      change _ at hs
    · rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg Sum.inl (Sum.inl.inj h1)
      · cases h1
    · rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
      · have hk : 0 = k₂.1 + 1 := Fin.mk.inj (Sum.inr.inj h2)
        omega
      · cases h1
    · rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
      · have hk : k₁.1 + 1 = 0 := Fin.mk.inj (Sum.inr.inj h2)
        omega
      · cases h1
    · rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
      · have hk : k₁.1 + 1 = k₂.1 + 1 := Fin.mk.inj (Sum.inr.inj h2)
        exact congrArg Sum.inr (Fin.ext (by omega))
      · cases h1
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet] at he
      rcases x with i | j <;> rcases y with i' | j'
      · exact False.elim (not_whlmTwoLeafStar_adj_inl_inl i i' he)
      · rw [whlmTwoLeafStar_adj_inl_inr] at he
        rcases he with hj | ⟨hj1, hj2⟩
        · refine ⟨.inl i, Subtype.ext ?_⟩
          dsimp only [f]
          congr 2
          exact Fin.ext hj.symm
        · have hj'_lt := j'.isLt
          refine ⟨.inr ⟨j'.1 - 1, by omega⟩, Subtype.ext ?_⟩
          dsimp only [f]
          congr 2
          · exact Fin.ext hj2
          · exact Fin.ext (by dsimp; omega)
      · rw [whlmTwoLeafStar_adj_inr_inl] at he
        rcases he with hj | ⟨hj1, hj2⟩
        · refine ⟨.inl i', Subtype.ext ?_⟩
          dsimp only [f]
          conv_rhs => rw [Sym2.eq_swap]
          congr 2
          exact Fin.ext hj.symm
        · have hj_lt := j.isLt
          refine ⟨.inr ⟨j.1 - 1, by omega⟩, Subtype.ext ?_⟩
          dsimp only [f]
          conv_rhs => rw [Sym2.eq_swap]
          congr 2
          · exact Fin.ext hj2
          · exact Fin.ext (by dsimp; omega)
      · exact False.elim (not_whlmTwoLeafStar_adj_inr_inr j j' he)

private theorem isTree_whlmTwoLeafStar (m : ℕ) : (whlmTwoLeafStar m).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have hreach : ∀ x : Fin m ⊕ Fin (1 + 2 * m),
        (whlmTwoLeafStar m).Reachable (.inr ⟨0, by omega⟩) x := by
      rintro (i | j)
      · exact Adj.reachable (whlmTwoLeafStar_adj_inr_inl.mpr (Or.inl rfl))
      · by_cases hj : j.1 = 0
        · have : j = ⟨0, by omega⟩ := Fin.ext hj
          rw [this]
        · have hj_lt := j.isLt
          let i : Fin m := ⟨(j.1 - 1) / 2, by omega⟩
          have h1 : (whlmTwoLeafStar m).Reachable (.inr ⟨0, by omega⟩) (.inl i) :=
            Adj.reachable (whlmTwoLeafStar_adj_inr_inl.mpr (Or.inl rfl))
          have h2 : (whlmTwoLeafStar m).Adj (.inl i) (.inr j) :=
            whlmTwoLeafStar_adj_inl_inr.mpr (Or.inr ⟨by omega, rfl⟩)
          exact h1.trans (Adj.reachable h2)
    have _ : Nonempty (Fin m ⊕ Fin (1 + 2 * m)) := ⟨.inr ⟨0, by omega⟩⟩
    exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩
  · rw [← Nat.card_congr (whlmTwoLeafStarEdgeEquiv m)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega

private theorem whlmTwoLeafStar_props {m : ℕ} (hm : 2 ≤ m) :
    let T := whlmTwoLeafStar m
    let A : Set (Fin m ⊕ Fin (1 + 2 * m)) := Set.range Sum.inl
    let B : Set (Fin m ⊕ Fin (1 + 2 * m)) := Set.range Sum.inr
    T.IsTree ∧
    T.IsBipartiteWith A B ∧
    A ∪ B = Set.univ ∧
    A.ncard = m ∧
    B.ncard = 1 + 2 * m ∧
    T.minDegreeOn A = 3 ∧
    whlmB0 T A B = {.inr ⟨0, by omega⟩} ∧
    T.minDegreeOn (whlmB0 T A B) = m := by
  intro T A B
  have hAB : T.IsBipartiteWith A B := by
    refine ⟨?_, fun {u v} huv ↦ ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, h⟩
      cases h
    · rcases u with i | j <;> rcases v with i' | j'
      · exact False.elim (not_whlmTwoLeafStar_adj_inl_inl i i' huv)
      · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
      · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
      · exact False.elim (not_whlmTwoLeafStar_adj_inr_inr j j' huv)
  have hcov : A ∪ B = Set.univ := by
    ext x
    rcases x with i | j <;> simp [A, B]
  have hA_card : A.ncard = m := by
    rw [← Nat.card_coe_set_eq,
      ← Nat.card_congr (Equiv.ofInjective (Sum.inl : Fin m → _) Sum.inl_injective),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hB_card : B.ncard = 1 + 2 * m := by
    rw [← Nat.card_coe_set_eq,
      ← Nat.card_congr (Equiv.ofInjective (Sum.inr : Fin (1 + 2 * m) → _) Sum.inr_injective),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hdeg_inl : ∀ i : Fin m, (T.neighborSet (.inl i)).ncard = 3 := by
    intro i
    have hi_lt := i.isLt
    let j₀ : Fin (1 + 2 * m) := ⟨0, by omega⟩
    let j₁ : Fin (1 + 2 * m) := ⟨1 + 2 * i.1, by omega⟩
    let j₂ : Fin (1 + 2 * m) := ⟨2 + 2 * i.1, by omega⟩
    have hnbr : T.neighborSet (.inl i) = {.inr j₀, .inr j₁, .inr j₂} := by
      ext x
      rcases x with i' | j
      · simp [T, mem_neighborSet]
      · simp only [T, mem_neighborSet, whlmTwoLeafStar_adj_inl_inr, Set.mem_insert_iff,
          Set.mem_singleton_iff, Sum.inr.injEq, Fin.ext_iff]
        constructor
        · rintro (hj0 | ⟨hj1, hj2⟩)
          · exact Or.inl hj0
          · have hmod : j.1 - 1 = 2 * i.1 ∨ j.1 - 1 = 2 * i.1 + 1 := by omega
            dsimp only [j₁, j₂]
            rcases hmod with h | h <;> [exact Or.inr (Or.inl (by omega));
              exact Or.inr (Or.inr (by omega))]
        · rintro (hj | hj | hj)
          · exact Or.inl (by rw [hj])
          · exact Or.inr ⟨by rw [hj]; dsimp only [j₁]; omega, by rw [hj]; simp [j₁]⟩
          · exact Or.inr ⟨by rw [hj]; dsimp only [j₂]; omega, by rw [hj]; dsimp only [j₂]; omega⟩
    have h01 : (.inr j₀ : Fin m ⊕ Fin (1 + 2 * m)) ≠ .inr j₁ := by
      simp [j₀, j₁, Fin.ext_iff]
      omega
    have h02 : (.inr j₀ : Fin m ⊕ Fin (1 + 2 * m)) ≠ .inr j₂ := by
      simp [j₀, j₂, Fin.ext_iff]
      omega
    have h12 : (.inr j₁ : Fin m ⊕ Fin (1 + 2 * m)) ≠ .inr j₂ := by
      simp [j₁, j₂, Fin.ext_iff]
    rw [hnbr, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [h12]
    · simp [h01, h02]
  have hAne : A.Nonempty := ⟨.inl ⟨0, by omega⟩, ⟨_, rfl⟩⟩
  have hminA : T.minDegreeOn A = 3 := by
    apply le_antisymm
    · obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp (by omega : 0 < m)
      have hle := T.minDegreeOn_le_ncard_neighborSet (show (.inl i : _) ∈ A from ⟨i, rfl⟩)
      rwa [hdeg_inl i] at hle
    · rw [T.le_minDegreeOn_iff hAne]
      rintro _ ⟨i, rfl⟩
      rw [hdeg_inl i]
  have hA0 : {x ∈ A | (T.neighborSet x).ncard = T.minDegreeOn A} = A := by
    ext x
    rcases x with i | j
    · refine ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, ?_⟩⟩
      rw [hdeg_inl i, hminA]
    · simp [A]
  have hnbr_inr0 : T.neighborSet (.inr ⟨0, by omega⟩) = A := by
    ext x
    rcases x with i | j
    · simp [T, A, mem_neighborSet]
    · simp [T, A, mem_neighborSet]
  have hB0 : whlmB0 T A B = {.inr ⟨0, by omega⟩} := by
    ext y
    rw [mem_whlmB0_iff, hA0]
    rcases y with i | j
    · simp [B]
    · simp only [B, Set.mem_range, exists_apply_eq_apply, true_and, Set.mem_singleton_iff,
        Sum.inr.injEq, Fin.ext_iff]
      constructor
      · intro h2
        by_contra hj0
        have hj_lt := j.isLt
        have hnbr_j : T.neighborSet (.inr j) = {.inl ⟨(j.1 - 1) / 2, by omega⟩} := by
          ext x
          rcases x with i' | j'
          · simp only [T, mem_neighborSet, whlmTwoLeafStar_adj_inr_inl, Set.mem_singleton_iff,
              Sum.inl.injEq, Fin.ext_iff]
            exact ⟨fun h ↦ (h.resolve_left hj0).2.symm, fun h ↦ Or.inr ⟨by omega, h.symm⟩⟩
          · simp [T, mem_neighborSet]
        have hle1 : (T.neighborSet (.inr j) ∩ A).ncard ≤ 1 := by
          calc
            (T.neighborSet (.inr j) ∩ A).ncard ≤ (T.neighborSet (.inr j)).ncard :=
              Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
            _ = 1 := by rw [hnbr_j, Set.ncard_singleton]
        omega
      · intro hj0
        have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj, hnbr_inr0, Set.inter_self, hA_card]
        exact hm
  have hminB0 : T.minDegreeOn (whlmB0 T A B) = m := by
    rw [hB0, minDegreeOn_singleton, hnbr_inr0, hA_card]
  exact ⟨isTree_whlmTwoLeafStar m, hAB, hcov, hA_card, hB_card, hminA, hB0, hminB0⟩

/-- **WHLM (2021) §1 Overlap Witness (`main.tex:287-293`)**: on the 13-vertex tree
`whlmTwoLeafStar 4` with covering bipartition `(A, B)` (`|A| = 4`, `|B| = 9`, `k = 3`,
`B₀ = {.inr 0}`, `b = 2`, `whlmThreshold 4 3 = 2`), BOTH Case 3 and Case 4 conditions of the
reported WHLM formula hold simultaneously, yet their formula values differ for all `p, n`
(`turanApexEdgeCount n p 4 + 5 = turanIndepEdgeCount n p 4 + 8 ≠ turanIndepEdgeCount n p 4 + 7`).
-/
theorem whlm_formula_overlap_witness :
    let T := whlmTwoLeafStar 4
    let A : Set (Fin 4 ⊕ Fin 9) := Set.range Sum.inl
    let B : Set (Fin 4 ⊕ Fin 9) := Set.range Sum.inr
    T.IsTree ∧
    T.IsBipartiteWith A B ∧
    A ∪ B = Set.univ ∧
    A.ncard = 4 ∧
    B.ncard = 9 ∧
    A.ncard ≤ B.ncard ∧
    T.minDegreeOn A = 3 ∧
    whlmB0 T A B = {.inr 0} ∧
    T.minDegreeOn (whlmB0 T A B) = 4 ∧
    whlmThreshold 4 3 = 2 ∧
    whlmCase3Cond T A B ∧
    whlmCase4Cond T A B ∧
    ∀ p n : ℕ,
      whlmCase3Val T A n p ≠ whlmCase4Val T A B n p ∧
      whlmCase3Val T A n p = turanIndepEdgeCount n p 4 + 8 ∧
      whlmCase4Val T A B n p = turanIndepEdgeCount n p 4 + 7 := by
  intro T A B
  obtain ⟨hT, hAB, hcov, hA, hB, hminA, hB0, hminB0⟩ :=
    whlmTwoLeafStar_props (m := 4) (by decide)
  have hthr : whlmThreshold 4 3 = 2 := by
    rw [whlmThreshold_apply]
    have hceil : Int.ceil (((3 : ℚ) - 1) / ((4 : ℚ) - 1)) = 1 := by
      rw [Int.ceil_eq_iff]
      norm_num
    simp only [Nat.cast_ofNat]
    rw [hceil]
    norm_num
  have h3notEven : ¬ Even 3 := by decide
  have hg1 : whlmG1 3 = 5 := by
    rw [whlmG1_of_not_even h3notEven]
    norm_num
  have hg2 : whlmG2 3 = 6 := by
    rw [whlmG2_of_not_even h3notEven]
    norm_num
  have hAleB : A.ncard ≤ B.ncard := by
    rw [hA, hB]
    decide
  refine ⟨hT, hAB, hcov, hA, hB, hAleB, hminA, hB0, hminB0, hthr, ?_, ?_, ?_⟩
  · rw [whlmCase3Cond_iff, hminA, hA, hminB0, hB0, hthr]
    exact ⟨h3notEven, by decide, Set.singleton_nonempty _, by norm_num, by norm_num⟩
  · rw [whlmCase4Cond_iff, hminA, hA, hminB0, hB0, hthr]
    exact ⟨h3notEven, by decide, Set.singleton_nonempty _, by norm_num⟩
  · intro p n
    rw [whlmCase3Val_apply, whlmCase4Val_apply, hminA, hA, hminB0, hg1, hg2,
      turanApexEdgeCount_eq_turanIndepEdgeCount_add]
    have hch : Nat.choose (4 - 1) 2 = 3 := by decide
    rw [hch]
    norm_num

/-- **WHLM (2021) §1 Piecewise Formula Contradiction (`main.tex:287-293`)**: on the 13-vertex tree
`whlmTwoLeafStar 4` with covering bipartition `(A, B)`, for every `p : ℕ`, there is no threshold
`N : ℕ` above which both the Case 3 and Case 4 implications of the reported WHLM piecewise formula
hold simultaneously for `extremalNumber n (T.edgeBlowUp (p + 1))`. -/
theorem whlm_formula_overlap_contradicts_piecewise (p : ℕ) :
    let T := whlmTwoLeafStar 4
    let A : Set (Fin 4 ⊕ Fin 9) := Set.range Sum.inl
    let B : Set (Fin 4 ⊕ Fin 9) := Set.range Sum.inr
    ¬ ∃ N : ℕ, ∀ n ≥ N,
      (whlmCase3Cond T A B →
        extremalNumber n (T.edgeBlowUp (p + 1)) = whlmCase3Val T A n p) ∧
      (whlmCase4Cond T A B →
        extremalNumber n (T.edgeBlowUp (p + 1)) = whlmCase4Val T A B n p) := by
  intro T A B ⟨N, hN⟩
  have hw := whlm_formula_overlap_witness
  dsimp only at hw
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, h3, h4, hval⟩
  obtain ⟨h3eq, h4eq⟩ := hN N (le_refl N)
  exact (hval p N).1 ((h3eq h3).symm.trans (h4eq h4))

/-- **WHLM (2021) §1 Gap Witness (`main.tex:287-293`)**: on the 7-vertex tree `whlmTwoLeafStar 2`
with covering bipartition `(A, B)` (`|A| = 2`, `|B| = 5`, `k = 3`, `B₀ = {.inr 0}`, `b = 0`,
`whlmThreshold 2 3 = -1`), ALL FOUR case conditions of the reported WHLM formula are simultaneously
false. -/
theorem whlm_formula_gap_witness :
    let T := whlmTwoLeafStar 2
    let A : Set (Fin 2 ⊕ Fin 5) := Set.range Sum.inl
    let B : Set (Fin 2 ⊕ Fin 5) := Set.range Sum.inr
    T.IsTree ∧
    T.IsBipartiteWith A B ∧
    A ∪ B = Set.univ ∧
    A.ncard = 2 ∧
    B.ncard = 5 ∧
    A.ncard ≤ B.ncard ∧
    T.minDegreeOn A = 3 ∧
    whlmB0 T A B = {.inr 0} ∧
    T.minDegreeOn (whlmB0 T A B) = 2 ∧
    whlmThreshold 2 3 = -1 ∧
    ¬ whlmCase1Cond T A ∧
    ¬ whlmCase2Cond T A B ∧
    ¬ whlmCase3Cond T A B ∧
    ¬ whlmCase4Cond T A B := by
  intro T A B
  obtain ⟨hT, hAB, hcov, hA, hB, hminA, hB0, hminB0⟩ :=
    whlmTwoLeafStar_props (m := 2) (by decide)
  have hthr : whlmThreshold 2 3 = -1 := by
    rw [whlmThreshold_apply]
    have hceil : Int.ceil (((3 : ℚ) - 1) / ((2 : ℚ) - 1)) = 2 := by
      rw [Int.ceil_eq_iff]
      norm_num
    simp only [Nat.cast_ofNat]
    rw [hceil]
    norm_num
  have h3notEven : ¬ Even 3 := by decide
  have hAleB : A.ncard ≤ B.ncard := by
    rw [hA, hB]
    decide
  refine ⟨hT, hAB, hcov, hA, hB, hAleB, hminA, hB0, hminB0, hthr, ?_, ?_, ?_, ?_⟩
  · rw [whlmCase1Cond_iff, hminA]
    exact h3notEven
  · rw [whlmCase2Cond_iff, hB0]
    rintro ⟨_, h⟩
    exact Set.singleton_ne_empty _ h
  · rw [whlmCase3Cond_iff, hminA, hA, hminB0, hthr]
    rintro ⟨_, _, _, _, hle⟩
    norm_num at hle
  · rw [whlmCase4Cond_iff, hminA, hA, hminB0, hthr]
    rintro ⟨_, _, _, hle⟩
    norm_num at hle

end Papers.arxiv_2206_05162
