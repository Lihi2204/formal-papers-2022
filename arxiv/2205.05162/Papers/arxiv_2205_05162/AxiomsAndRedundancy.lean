module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dafa Li, "Simplifying the axiomatization
   for the order affine geometry", arXiv:2205.05162v1, https://arxiv.org/abs/2205.05162v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Affine.OrderedAffine.Basic

/-!
# Directed-Line Axioms and Axiom I.7 Redundancy (`arXiv:2205.05162v1`)

Formalization of the four-clause decomposition `W1`–`W4` of von Plato's directed-line axiom `I.7`
(together with its `Dir`/`Opp` implication forms `W1'`–`W4'`), the opposite-and-equal-direction
transfer axiom `ODO`, the redundancy derivations for `W1'`–`W4'`, and the modified axiomatizations
1 and 2 from Dafa Li, *Simplifying the axiomatization for the order affine geometry*, proved under
standard Lean axioms.

## Main declarations

- Disjunctive clauses of axiom `I.7`: `W1`, `W2`, `W3`, `W4` (with `w1_def`–`w4_def` and
  `w1_iff`–`w4_iff`).
- `Dir`/`Opp` implication forms: `W1'`, `W2'`, `W3'`, `W4'` (with `w1'_def`–`w4'_def` and
  `w1'_iff`–`w4'_iff`).
- Clause and axiom equivalences: `w1_iff_w1'`, `w2_iff_w2'`, `w3_iff_w3'`, `w4_iff_w4'`,
  `axiomI7_iff_w1_w2_w3_w4`, `axiomI7_iff_w1'_w2'_w3'_w4'`.
- New directed-line axiom `ODO`: `AxiomODO`, `axiomODO_def`, `axiomODO_iff`,
  `axiomODO_iff_opp_dir`, `opp_symm_of_axiomI5_axiomODO`, `inopp_symm_of_axiomI5_axiomODO`,
  `axiomODO_comap_iff`.
- Redundancy derivations: `not_dir_and_opp_of_axiomI8`, `dir_of_dir_dir_of_axiomI6`,
  `dir_and_not_opp_of_dir_dir`, `opp_of_dir_opp_of_axiomI5_axiomI6_axiomODO`,
  `opp_and_not_dir_of_dir_opp`, `opp_of_opp_dir_of_axiomI5_axiomI6_axiomODO`,
  `opp_and_not_dir_of_opp_dir`, `dir_of_opp_opp_of_axiomI6`, `dir_and_not_opp_of_opp_opp`.
- Simplified axiomatization bundles: `IsAxiomatization1`, `IsAxiomatization2` (with
  `isAxiomatization1_def`, `isAxiomatization1_iff`, `isAxiomatization2_def`,
  `isAxiomatization2_iff`, component projections, `isAxiomatization1_comap_iff`, and
  `isAxiomatization2_comap_iff`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.05162v1`), Sections 2–4:
- Eq. (1) and Section 3 Eq. (16): axiom `I.5` (`OrderedAffineGeometry.AxiomI5`).
- `\label{I-6}` (Eq. (2)) and Section 3 Eq. (17): axiom `I.6` (`OrderedAffineGeometry.AxiomI6`).
- `\label{I-7}` (Eq. (3)) and `\label{conv}` (Eq. (4)): axiom `I.7` and its convergence form
  (`OrderedAffineGeometry.AxiomI7`, `OrderedAffineGeometry.axiomI7_iff_con`).
- Eq. (5) and Section 3 Eq. (22): axiom `I.8`
  (`OrderedAffineGeometry.AxiomI8`, `OrderedAffineGeometry.axiomI8_iff_inopp`).
- `\label{W-1}`–`\label{W-4}` (Eqs. (6)–(9)) and Section 3 wffs Eqs. (18)–(21):
  `W1`, `W2`, `W3`, `W4`, `axiomI7_iff_w1_w2_w3_w4`.
- `\label{w1}`–`\label{w4}` (Eqs. (10)–(13)): `W1'`, `W2'`, `W3'`, `W4'`,
  `w1_iff_w1'`, `w2_iff_w2'`, `w3_iff_w3'`, `w4_iff_w4'`, `axiomI7_iff_w1'_w2'_w3'_w4'`.
- Section 2.3 Eqs. (14)–(15) and Section 3 Eq. (23): `AxiomODO`, `axiomODO_def`, `axiomODO_iff`,
  `axiomODO_iff_opp_dir`, `opp_symm_of_axiomI5_axiomODO`, `inopp_symm_of_axiomI5_axiomODO`,
  `axiomODO_comap_iff`.
- Section 2.2 redundancy claims: `not_dir_and_opp_of_axiomI8`, `dir_of_dir_dir_of_axiomI6`,
  `dir_and_not_opp_of_dir_dir`, `opp_of_dir_opp_of_axiomI5_axiomI6_axiomODO`,
  `opp_and_not_dir_of_dir_opp`, `opp_of_opp_dir_of_axiomI5_axiomI6_axiomODO`,
  `opp_and_not_dir_of_opp_dir`, `dir_of_opp_opp_of_axiomI6`, `dir_and_not_opp_of_opp_opp`.
- Sections 2.3 and 4 axiomatizations: `IsAxiomatization1`, `IsAxiomatization2`,
  `isAxiomatization1_comap_iff`, `isAxiomatization2_comap_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_05162

open PaperLib.OrderedAffineGeometry

/-! ### Clauses of axiom I.7 and equivalence with Dir/Opp forms -/

section Clauses

variable {L : Type*}

/-- First disjunctive clause `W1` in the four-clause decomposition of axiom `I.7`. -/
def W1 (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ l m n, ¬ Undir l m ∨ ¬ Undir l (rev m) ∨ Undir l n ∨ Undir m n

/-- Definitional unfolding of `W1`. -/
theorem w1_def (Undir : L → L → Prop) (rev : L → L) :
    W1 Undir rev =
      ∀ l m n, ¬ Undir l m ∨ ¬ Undir l (rev m) ∨ Undir l n ∨ Undir m n :=
  (rfl)

@[simp, grind =]
theorem w1_iff {Undir : L → L → Prop} {rev : L → L} :
    W1 Undir rev ↔
      ∀ l m n, ¬ Undir l m ∨ ¬ Undir l (rev m) ∨ Undir l n ∨ Undir m n :=
  Iff.rfl

/-- Second disjunctive clause `W2` in the four-clause decomposition of axiom `I.7`. -/
def W2 (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ l m n, ¬ Undir l m ∨ ¬ Undir l (rev m) ∨ Undir l n ∨ Undir m (rev n)

/-- Definitional unfolding of `W2`. -/
theorem w2_def (Undir : L → L → Prop) (rev : L → L) :
    W2 Undir rev =
      ∀ l m n, ¬ Undir l m ∨ ¬ Undir l (rev m) ∨ Undir l n ∨ Undir m (rev n) :=
  (rfl)

@[simp, grind =]
theorem w2_iff {Undir : L → L → Prop} {rev : L → L} :
    W2 Undir rev ↔
      ∀ l m n, ¬ Undir l m ∨ ¬ Undir l (rev m) ∨ Undir l n ∨ Undir m (rev n) :=
  Iff.rfl

/-- Third disjunctive clause `W3` in the four-clause decomposition of axiom `I.7`. -/
def W3 (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ l m n, ¬ Undir l m ∨ ¬ Undir l (rev m) ∨ Undir l (rev n) ∨ Undir m n

/-- Definitional unfolding of `W3`. -/
theorem w3_def (Undir : L → L → Prop) (rev : L → L) :
    W3 Undir rev =
      ∀ l m n, ¬ Undir l m ∨ ¬ Undir l (rev m) ∨ Undir l (rev n) ∨ Undir m n :=
  (rfl)

@[simp, grind =]
theorem w3_iff {Undir : L → L → Prop} {rev : L → L} :
    W3 Undir rev ↔
      ∀ l m n, ¬ Undir l m ∨ ¬ Undir l (rev m) ∨ Undir l (rev n) ∨ Undir m n :=
  Iff.rfl

/-- Fourth disjunctive clause `W4` in the four-clause decomposition of axiom `I.7`. -/
def W4 (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ l m n, ¬ Undir l m ∨ ¬ Undir l (rev m) ∨ Undir l (rev n) ∨ Undir m (rev n)

/-- Definitional unfolding of `W4`. -/
theorem w4_def (Undir : L → L → Prop) (rev : L → L) :
    W4 Undir rev =
      ∀ l m n, ¬ Undir l m ∨ ¬ Undir l (rev m) ∨ Undir l (rev n) ∨ Undir m (rev n) :=
  (rfl)

@[simp, grind =]
theorem w4_iff {Undir : L → L → Prop} {rev : L → L} :
    W4 Undir rev ↔
      ∀ l m n, ¬ Undir l m ∨ ¬ Undir l (rev m) ∨ Undir l (rev n) ∨ Undir m (rev n) :=
  Iff.rfl

/-- `Dir`/`Opp` implication form `W1'` of the first clause `W1`: if `l` and `m` are both equally
directed with `n`, then `l` and `m` are equally or oppositely directed. -/
def W1' (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ l m n, Dir Undir l n ∧ Dir Undir m n → Dir Undir l m ∨ Opp Undir rev l m

/-- Definitional unfolding of `W1'`. -/
theorem w1'_def (Undir : L → L → Prop) (rev : L → L) :
    W1' Undir rev =
      ∀ l m n, Dir Undir l n ∧ Dir Undir m n → Dir Undir l m ∨ Opp Undir rev l m :=
  (rfl)

@[simp, grind =]
theorem w1'_iff {Undir : L → L → Prop} {rev : L → L} :
    W1' Undir rev ↔
      ∀ l m n, Dir Undir l n ∧ Dir Undir m n → Dir Undir l m ∨ Opp Undir rev l m :=
  Iff.rfl

/-- `Dir`/`Opp` implication form `W2'` of the second clause `W2`: if `l` is equally directed with
`n` and `m` is oppositely directed with `n`, then `l` and `m` are equally or oppositely
directed. -/
def W2' (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ l m n, Dir Undir l n ∧ Opp Undir rev m n → Dir Undir l m ∨ Opp Undir rev l m

/-- Definitional unfolding of `W2'`. -/
theorem w2'_def (Undir : L → L → Prop) (rev : L → L) :
    W2' Undir rev =
      ∀ l m n, Dir Undir l n ∧ Opp Undir rev m n → Dir Undir l m ∨ Opp Undir rev l m :=
  (rfl)

@[simp, grind =]
theorem w2'_iff {Undir : L → L → Prop} {rev : L → L} :
    W2' Undir rev ↔
      ∀ l m n, Dir Undir l n ∧ Opp Undir rev m n → Dir Undir l m ∨ Opp Undir rev l m :=
  Iff.rfl

/-- `Dir`/`Opp` implication form `W3'` of the third clause `W3`: if `l` is oppositely directed
with `n` and `m` is equally directed with `n`, then `l` and `m` are equally or oppositely
directed. -/
def W3' (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ l m n, Opp Undir rev l n ∧ Dir Undir m n → Dir Undir l m ∨ Opp Undir rev l m

/-- Definitional unfolding of `W3'`. -/
theorem w3'_def (Undir : L → L → Prop) (rev : L → L) :
    W3' Undir rev =
      ∀ l m n, Opp Undir rev l n ∧ Dir Undir m n → Dir Undir l m ∨ Opp Undir rev l m :=
  (rfl)

@[simp, grind =]
theorem w3'_iff {Undir : L → L → Prop} {rev : L → L} :
    W3' Undir rev ↔
      ∀ l m n, Opp Undir rev l n ∧ Dir Undir m n → Dir Undir l m ∨ Opp Undir rev l m :=
  Iff.rfl

/-- `Dir`/`Opp` implication form `W4'` of the fourth clause `W4`: if `l` and `m` are both
oppositely directed with `n`, then `l` and `m` are equally or oppositely directed. -/
def W4' (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ l m n, Opp Undir rev l n ∧ Opp Undir rev m n → Dir Undir l m ∨ Opp Undir rev l m

/-- Definitional unfolding of `W4'`. -/
theorem w4'_def (Undir : L → L → Prop) (rev : L → L) :
    W4' Undir rev =
      ∀ l m n, Opp Undir rev l n ∧ Opp Undir rev m n → Dir Undir l m ∨ Opp Undir rev l m :=
  (rfl)

@[simp, grind =]
theorem w4'_iff {Undir : L → L → Prop} {rev : L → L} :
    W4' Undir rev ↔
      ∀ l m n, Opp Undir rev l n ∧ Opp Undir rev m n → Dir Undir l m ∨ Opp Undir rev l m :=
  Iff.rfl

private lemma clause_iff_imp {A B C D : Prop} :
    (¬ A ∨ ¬ B ∨ C ∨ D) ↔ (¬ C ∧ ¬ D → ¬ A ∨ ¬ B) := by
  classical
  constructor
  · rintro (hA | hB | hC | hD) ⟨hnC, hnD⟩
    · exact Or.inl hA
    · exact Or.inr hB
    · exact False.elim (hnC hC)
    · exact False.elim (hnD hD)
  · intro h
    by_cases hC : C
    · exact Or.inr (Or.inr (Or.inl hC))
    · by_cases hD : D
      · exact Or.inr (Or.inr (Or.inr hD))
      · rcases h ⟨hC, hD⟩ with hA | hB
        · exact Or.inl hA
        · exact Or.inr (Or.inl hB)

private lemma conj_imp_iff_four_clauses {A B C₁ C₂ D₁ D₂ : Prop} :
    (A ∧ B → (C₁ ∧ C₂) ∨ (D₁ ∧ D₂)) ↔
      (¬ A ∨ ¬ B ∨ C₁ ∨ D₁) ∧
      (¬ A ∨ ¬ B ∨ C₁ ∨ D₂) ∧
      (¬ A ∨ ¬ B ∨ C₂ ∨ D₁) ∧
      (¬ A ∨ ¬ B ∨ C₂ ∨ D₂) := by
  classical
  constructor
  · intro h
    by_cases hA : A
    · by_cases hB : B
      · rcases h ⟨hA, hB⟩ with ⟨hC₁, hC₂⟩ | ⟨hD₁, hD₂⟩
        · exact ⟨Or.inr (Or.inr (Or.inl hC₁)), Or.inr (Or.inr (Or.inl hC₁)),
            Or.inr (Or.inr (Or.inl hC₂)), Or.inr (Or.inr (Or.inl hC₂))⟩
        · exact ⟨Or.inr (Or.inr (Or.inr hD₁)), Or.inr (Or.inr (Or.inr hD₂)),
            Or.inr (Or.inr (Or.inr hD₁)), Or.inr (Or.inr (Or.inr hD₂))⟩
      · exact ⟨Or.inr (Or.inl hB), Or.inr (Or.inl hB),
          Or.inr (Or.inl hB), Or.inr (Or.inl hB)⟩
    · exact ⟨Or.inl hA, Or.inl hA, Or.inl hA, Or.inl hA⟩
  · rintro ⟨h1, h2, h3, h4⟩ ⟨hA, hB⟩
    rcases h1 with hnA | hnB | hC₁ | hD₁
    · exact False.elim (hnA hA)
    · exact False.elim (hnB hB)
    · rcases h3 with hnA | hnB | hC₂ | hD₁
      · exact False.elim (hnA hA)
      · exact False.elim (hnB hB)
      · exact Or.inl ⟨hC₁, hC₂⟩
      · rcases h4 with hnA | hnB | hC₂ | hD₂
        · exact False.elim (hnA hA)
        · exact False.elim (hnB hB)
        · exact Or.inl ⟨hC₁, hC₂⟩
        · exact Or.inr ⟨hD₁, hD₂⟩
    · rcases h2 with hnA | hnB | hC₁ | hD₂
      · exact False.elim (hnA hA)
      · exact False.elim (hnB hB)
      · rcases h4 with hnA | hnB | hC₂ | hD₂
        · exact False.elim (hnA hA)
        · exact False.elim (hnB hB)
        · exact Or.inl ⟨hC₁, hC₂⟩
        · exact Or.inr ⟨hD₁, hD₂⟩
      · exact Or.inr ⟨hD₁, hD₂⟩

/-- Classically, the disjunctive clause `W1` is equivalent to its `Dir`/`Opp` implication form
`W1'`. -/
theorem w1_iff_w1' {Undir : L → L → Prop} {rev : L → L} :
    W1 Undir rev ↔ W1' Undir rev := by
  rw [w1_iff, w1'_iff]
  simp only [dir_iff, opp_iff]
  exact forall_congr' (fun _ ↦ forall_congr' (fun _ ↦ forall_congr' (fun _ ↦ clause_iff_imp)))

/-- Classically, the disjunctive clause `W2` is equivalent to its `Dir`/`Opp` implication form
`W2'`. -/
theorem w2_iff_w2' {Undir : L → L → Prop} {rev : L → L} :
    W2 Undir rev ↔ W2' Undir rev := by
  rw [w2_iff, w2'_iff]
  simp only [dir_iff, opp_iff]
  exact forall_congr' (fun _ ↦ forall_congr' (fun _ ↦ forall_congr' (fun _ ↦ clause_iff_imp)))

/-- Classically, the disjunctive clause `W3` is equivalent to its `Dir`/`Opp` implication form
`W3'`. -/
theorem w3_iff_w3' {Undir : L → L → Prop} {rev : L → L} :
    W3 Undir rev ↔ W3' Undir rev := by
  rw [w3_iff, w3'_iff]
  simp only [dir_iff, opp_iff]
  exact forall_congr' (fun _ ↦ forall_congr' (fun _ ↦ forall_congr' (fun _ ↦ clause_iff_imp)))

/-- Classically, the disjunctive clause `W4` is equivalent to its `Dir`/`Opp` implication form
`W4'`. -/
theorem w4_iff_w4' {Undir : L → L → Prop} {rev : L → L} :
    W4 Undir rev ↔ W4' Undir rev := by
  rw [w4_iff, w4'_iff]
  simp only [dir_iff, opp_iff]
  exact forall_congr' (fun _ ↦ forall_congr' (fun _ ↦ forall_congr' (fun _ ↦ clause_iff_imp)))

/-- Classically, axiom `I.7` is equivalent to the conjunction of the four clauses `W1`, `W2`,
`W3`, and `W4`. -/
theorem axiomI7_iff_w1_w2_w3_w4 {Undir : L → L → Prop} {rev : L → L} :
    AxiomI7 Undir rev ↔
      W1 Undir rev ∧ W2 Undir rev ∧ W3 Undir rev ∧ W4 Undir rev := by
  rw [axiomI7_iff, w1_iff, w2_iff, w3_iff, w4_iff]
  constructor
  · intro h
    refine ⟨fun l m n ↦ (conj_imp_iff_four_clauses.mp (h l m n)).1,
      fun l m n ↦ (conj_imp_iff_four_clauses.mp (h l m n)).2.1,
      fun l m n ↦ (conj_imp_iff_four_clauses.mp (h l m n)).2.2.1,
      fun l m n ↦ (conj_imp_iff_four_clauses.mp (h l m n)).2.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩ l m n
    exact conj_imp_iff_four_clauses.mpr ⟨h1 l m n, h2 l m n, h3 l m n, h4 l m n⟩

/-- Classically, axiom `I.7` is equivalent to the conjunction of the four `Dir`/`Opp` implication
forms `W1'`, `W2'`, `W3'`, and `W4'`. -/
theorem axiomI7_iff_w1'_w2'_w3'_w4' {Undir : L → L → Prop} {rev : L → L} :
    AxiomI7 Undir rev ↔
      W1' Undir rev ∧ W2' Undir rev ∧ W3' Undir rev ∧ W4' Undir rev := by
  rw [axiomI7_iff_w1_w2_w3_w4, w1_iff_w1', w2_iff_w2', w3_iff_w3', w4_iff_w4']

end Clauses

/-! ### Axiom ODO and symmetry of opposite direction -/

section AxiomODO

variable {L L₁ L₂ : Type*}

/-- Opposite-and-equal-direction transfer axiom `ODO`: for all directed lines `x`, `y`, and `z`,
if `x` is not unequally directed with `rev y` and `x` is not unequally directed with `z`, then `y`
is not unequally directed with `rev z`. -/
def AxiomODO (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ x y z, ¬ Undir x (rev y) ∧ ¬ Undir x z → ¬ Undir y (rev z)

/-- Definitional unfolding of `AxiomODO`. -/
theorem axiomODO_def (Undir : L → L → Prop) (rev : L → L) :
    AxiomODO Undir rev =
      ∀ x y z, ¬ Undir x (rev y) ∧ ¬ Undir x z → ¬ Undir y (rev z) :=
  (rfl)

@[simp, grind =]
theorem axiomODO_iff {Undir : L → L → Prop} {rev : L → L} :
    AxiomODO Undir rev ↔
      ∀ x y z, ¬ Undir x (rev y) ∧ ¬ Undir x z → ¬ Undir y (rev z) :=
  Iff.rfl

/-- Relational reformulation of `AxiomODO` in terms of `Opp` and `Dir`: if `x` and `y` are
oppositely directed and `x` and `z` are equally directed, then `y` and `z` are oppositely
directed. -/
theorem axiomODO_iff_opp_dir {Undir : L → L → Prop} {rev : L → L} :
    AxiomODO Undir rev ↔
      ∀ x y z, Opp Undir rev x y ∧ Dir Undir x z → Opp Undir rev y z := by
  simp only [axiomODO_iff, opp_iff, dir_iff]

/-- Under axioms `I.5` and `ODO`, opposite direction `Opp` is symmetric. -/
theorem opp_symm_of_axiomI5_axiomODO {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hODO : AxiomODO Undir rev) {x y : L}
    (hxy : Opp Undir rev x y) :
    Opp Undir rev y x :=
  (axiomODO_iff_opp_dir.mp hODO) x y x ⟨hxy, dir_refl_of_axiomI5 hI5 x⟩

/-- Classically, under axioms `I.5` and `ODO`, inopposite direction `Inopp` is symmetric. -/
theorem inopp_symm_of_axiomI5_axiomODO {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hODO : AxiomODO Undir rev) {x y : L}
    (hxy : Inopp Undir rev x y) :
    Inopp Undir rev y x := by
  classical
  rw [inopp_iff] at hxy ⊢
  by_contra hyx
  have h_opp_yx : Opp Undir rev y x := opp_iff.mpr hyx
  exact opp_iff.mp (opp_symm_of_axiomI5_axiomODO hI5 hODO h_opp_yx) hxy

/-- Axiom `ODO` is invariant under pullback along an equivalence `e : L₁ ≃ L₂`. -/
theorem axiomODO_comap_iff (e : L₁ ≃ L₂) {Undir : L₂ → L₂ → Prop} {rev : L₂ → L₂} :
    AxiomODO (comapUndir e Undir) (comapRev e rev) ↔ AxiomODO Undir rev := by
  simp only [axiomODO_iff_opp_dir]
  constructor
  · rintro h x y z ⟨hxy, hxz⟩
    have hxy' : Opp (comapUndir e Undir) (comapRev e rev) (e.symm x) (e.symm y) := by
      simpa only [opp_comap_iff, Equiv.apply_symm_apply] using hxy
    have hxz' : Dir (comapUndir e Undir) (e.symm x) (e.symm z) := by
      simpa only [dir_comap_iff, Equiv.apply_symm_apply] using hxz
    simpa only [opp_comap_iff, Equiv.apply_symm_apply] using
      h (e.symm x) (e.symm y) (e.symm z) ⟨hxy', hxz'⟩
  · rintro h x y z ⟨hxy, hxz⟩
    rw [opp_comap_iff]
    exact h (e x) (e y) (e z) ⟨(opp_comap_iff e).mp hxy, (dir_comap_iff e).mp hxz⟩

end AxiomODO

/-! ### Redundancy in the four clauses of axiom I.7 -/

section Redundancy

variable {L : Type*}

/-- Under axiom `I.8`, no two directed lines `l` and `m` are simultaneously equally directed and
oppositely directed. -/
theorem not_dir_and_opp_of_axiomI8 {Undir : L → L → Prop} {rev : L → L}
    (hI8 : AxiomI8 Undir rev) :
    ∀ l m, ¬ (Dir Undir l m ∧ Opp Undir rev l m) :=
  axiomI8_iff_not_dir_and_opp.mp hI8

/-- Under axiom `I.6`, if `l` and `m` are both equally directed with `n`, then `l` and `m` are
equally directed (strengthening `W1'`). -/
theorem dir_of_dir_dir_of_axiomI6 {Undir : L → L → Prop} (hI6 : AxiomI6 Undir) :
    ∀ l m n, Dir Undir l n ∧ Dir Undir m n → Dir Undir l m := by
  rintro l m n ⟨hln, hmn⟩
  rw [dir_iff] at hln hmn ⊢
  intro hlm
  exact ((axiomI6_iff.mp hI6) l m hlm n).elim hln hmn

/-- Under axioms `I.6` and `I.8`, if `l` and `m` are both equally directed with `n`, then `l`
and `m` are equally directed and not oppositely directed. -/
theorem dir_and_not_opp_of_dir_dir {Undir : L → L → Prop} {rev : L → L}
    (hI6 : AxiomI6 Undir) (hI8 : AxiomI8 Undir rev) :
    ∀ l m n, Dir Undir l n ∧ Dir Undir m n → Dir Undir l m ∧ ¬ Opp Undir rev l m := by
  rintro l m n h
  have hdir : Dir Undir l m := dir_of_dir_dir_of_axiomI6 hI6 l m n h
  exact ⟨hdir, fun hopp ↦ not_dir_and_opp_of_axiomI8 hI8 l m ⟨hdir, hopp⟩⟩

/-- Under axioms `I.5`, `I.6`, and `ODO`, if `l` is equally directed with `n` and `m` is
oppositely directed with `n`, then `l` and `m` are oppositely directed (strengthening `W2'`). -/
theorem opp_of_dir_opp_of_axiomI5_axiomI6_axiomODO {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hODO : AxiomODO Undir rev) :
    ∀ l m n, Dir Undir l n ∧ Opp Undir rev m n → Opp Undir rev l m := by
  rintro l m n ⟨hln, hmn⟩
  have hnl : Dir Undir n l := dir_symm_of_axiomI5_axiomI6 hI5 hI6 hln
  have hnm : Opp Undir rev n m := opp_symm_of_axiomI5_axiomODO hI5 hODO hmn
  have hml : Opp Undir rev m l := (axiomODO_iff_opp_dir.mp hODO) n m l ⟨hnm, hnl⟩
  exact opp_symm_of_axiomI5_axiomODO hI5 hODO hml

/-- Under axioms `I.5`, `I.6`, `ODO`, and `I.8`, if `l` is equally directed with `n` and `m` is
oppositely directed with `n`, then `l` and `m` are oppositely directed and not equally
directed. -/
theorem opp_and_not_dir_of_dir_opp {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hODO : AxiomODO Undir rev)
    (hI8 : AxiomI8 Undir rev) :
    ∀ l m n, Dir Undir l n ∧ Opp Undir rev m n → Opp Undir rev l m ∧ ¬ Dir Undir l m := by
  rintro l m n h
  have hopp : Opp Undir rev l m :=
    opp_of_dir_opp_of_axiomI5_axiomI6_axiomODO hI5 hI6 hODO l m n h
  exact ⟨hopp, fun hdir ↦ not_dir_and_opp_of_axiomI8 hI8 l m ⟨hdir, hopp⟩⟩

/-- Under axioms `I.5`, `I.6`, and `ODO`, if `l` is oppositely directed with `n` and `m` is
equally directed with `n`, then `l` and `m` are oppositely directed (strengthening `W3'`). -/
theorem opp_of_opp_dir_of_axiomI5_axiomI6_axiomODO {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hODO : AxiomODO Undir rev) :
    ∀ l m n, Opp Undir rev l n ∧ Dir Undir m n → Opp Undir rev l m := by
  rintro l m n ⟨hln, hmn⟩
  have hnl : Opp Undir rev n l := opp_symm_of_axiomI5_axiomODO hI5 hODO hln
  have hnm : Dir Undir n m := dir_symm_of_axiomI5_axiomI6 hI5 hI6 hmn
  exact (axiomODO_iff_opp_dir.mp hODO) n l m ⟨hnl, hnm⟩

/-- Under axioms `I.5`, `I.6`, `ODO`, and `I.8`, if `l` is oppositely directed with `n` and `m` is
equally directed with `n`, then `l` and `m` are oppositely directed and not equally
directed. -/
theorem opp_and_not_dir_of_opp_dir {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hODO : AxiomODO Undir rev)
    (hI8 : AxiomI8 Undir rev) :
    ∀ l m n, Opp Undir rev l n ∧ Dir Undir m n → Opp Undir rev l m ∧ ¬ Dir Undir l m := by
  rintro l m n h
  have hopp : Opp Undir rev l m :=
    opp_of_opp_dir_of_axiomI5_axiomI6_axiomODO hI5 hI6 hODO l m n h
  exact ⟨hopp, fun hdir ↦ not_dir_and_opp_of_axiomI8 hI8 l m ⟨hdir, hopp⟩⟩

/-- Under axiom `I.6`, if `l` and `m` are both oppositely directed with `n`, then `l` and `m` are
equally directed (strengthening `W4'`). -/
theorem dir_of_opp_opp_of_axiomI6 {Undir : L → L → Prop} {rev : L → L}
    (hI6 : AxiomI6 Undir) :
    ∀ l m n, Opp Undir rev l n ∧ Opp Undir rev m n → Dir Undir l m := by
  rintro l m n ⟨hln, hmn⟩
  rw [opp_iff] at hln hmn
  rw [dir_iff]
  intro hlm
  exact ((axiomI6_iff.mp hI6) l m hlm (rev n)).elim hln hmn

/-- Under axioms `I.6` and `I.8`, if `l` and `m` are both oppositely directed with `n`, then `l`
and `m` are equally directed and not oppositely directed. -/
theorem dir_and_not_opp_of_opp_opp {Undir : L → L → Prop} {rev : L → L}
    (hI6 : AxiomI6 Undir) (hI8 : AxiomI8 Undir rev) :
    ∀ l m n, Opp Undir rev l n ∧ Opp Undir rev m n → Dir Undir l m ∧ ¬ Opp Undir rev l m := by
  rintro l m n h
  have hdir : Dir Undir l m := dir_of_opp_opp_of_axiomI6 hI6 l m n h
  exact ⟨hdir, fun hopp ↦ not_dir_and_opp_of_axiomI8 hI8 l m ⟨hdir, hopp⟩⟩

end Redundancy

/-! ### Modified axiomatizations 1 and 2 -/

section Axiomatizations

variable {L L₁ L₂ : Type*}

/-- Modified directed-line system obtained from von Plato's axioms by replacing axiom `I.7` with
`ODO` (axioms `I.5`, `I.6`, `ODO`, and `I.8`). -/
def IsAxiomatization1 (Undir : L → L → Prop) (rev : L → L) : Prop :=
  AxiomI5 Undir ∧ AxiomI6 Undir ∧ AxiomODO Undir rev ∧ AxiomI8 Undir rev

/-- Definitional unfolding of `IsAxiomatization1`. -/
theorem isAxiomatization1_def (Undir : L → L → Prop) (rev : L → L) :
    IsAxiomatization1 Undir rev =
      (AxiomI5 Undir ∧ AxiomI6 Undir ∧ AxiomODO Undir rev ∧ AxiomI8 Undir rev) :=
  (rfl)

@[simp, grind =]
theorem isAxiomatization1_iff {Undir : L → L → Prop} {rev : L → L} :
    IsAxiomatization1 Undir rev ↔
      AxiomI5 Undir ∧ AxiomI6 Undir ∧ AxiomODO Undir rev ∧ AxiomI8 Undir rev :=
  Iff.rfl

/-- Projection to `AxiomI5` from `IsAxiomatization1`. -/
theorem IsAxiomatization1.axiomI5 {Undir : L → L → Prop} {rev : L → L}
    (h : IsAxiomatization1 Undir rev) : AxiomI5 Undir :=
  h.1

/-- Projection to `AxiomI6` from `IsAxiomatization1`. -/
theorem IsAxiomatization1.axiomI6 {Undir : L → L → Prop} {rev : L → L}
    (h : IsAxiomatization1 Undir rev) : AxiomI6 Undir :=
  h.2.1

/-- Projection to `AxiomODO` from `IsAxiomatization1`. -/
theorem IsAxiomatization1.axiomODO {Undir : L → L → Prop} {rev : L → L}
    (h : IsAxiomatization1 Undir rev) : AxiomODO Undir rev :=
  h.2.2.1

/-- Projection to `AxiomI8` from `IsAxiomatization1`. -/
theorem IsAxiomatization1.axiomI8 {Undir : L → L → Prop} {rev : L → L}
    (h : IsAxiomatization1 Undir rev) : AxiomI8 Undir rev :=
  h.2.2.2

/-- `IsAxiomatization1` is invariant under pullback along an equivalence `e : L₁ ≃ L₂`. -/
theorem isAxiomatization1_comap_iff (e : L₁ ≃ L₂) {Undir : L₂ → L₂ → Prop} {rev : L₂ → L₂} :
    IsAxiomatization1 (comapUndir e Undir) (comapRev e rev) ↔
      IsAxiomatization1 Undir rev := by
  rw [isAxiomatization1_iff, isAxiomatization1_iff, axiomI5_comap_iff, axiomI6_comap_iff,
    axiomODO_comap_iff, axiomI8_comap_iff]

/-- Modified directed-line system obtained from von Plato's axioms by replacing axiom `I.6` with
`ODO` (axioms `I.5`, `ODO`, `I.7`, and `I.8`). -/
def IsAxiomatization2 (Undir : L → L → Prop) (rev : L → L) : Prop :=
  AxiomI5 Undir ∧ AxiomODO Undir rev ∧ AxiomI7 Undir rev ∧ AxiomI8 Undir rev

/-- Definitional unfolding of `IsAxiomatization2`. -/
theorem isAxiomatization2_def (Undir : L → L → Prop) (rev : L → L) :
    IsAxiomatization2 Undir rev =
      (AxiomI5 Undir ∧ AxiomODO Undir rev ∧ AxiomI7 Undir rev ∧ AxiomI8 Undir rev) :=
  (rfl)

@[simp, grind =]
theorem isAxiomatization2_iff {Undir : L → L → Prop} {rev : L → L} :
    IsAxiomatization2 Undir rev ↔
      AxiomI5 Undir ∧ AxiomODO Undir rev ∧ AxiomI7 Undir rev ∧ AxiomI8 Undir rev :=
  Iff.rfl

/-- Projection to `AxiomI5` from `IsAxiomatization2`. -/
theorem IsAxiomatization2.axiomI5 {Undir : L → L → Prop} {rev : L → L}
    (h : IsAxiomatization2 Undir rev) : AxiomI5 Undir :=
  h.1

/-- Projection to `AxiomODO` from `IsAxiomatization2`. -/
theorem IsAxiomatization2.axiomODO {Undir : L → L → Prop} {rev : L → L}
    (h : IsAxiomatization2 Undir rev) : AxiomODO Undir rev :=
  h.2.1

/-- Projection to `AxiomI7` from `IsAxiomatization2`. -/
theorem IsAxiomatization2.axiomI7 {Undir : L → L → Prop} {rev : L → L}
    (h : IsAxiomatization2 Undir rev) : AxiomI7 Undir rev :=
  h.2.2.1

/-- Projection to `AxiomI8` from `IsAxiomatization2`. -/
theorem IsAxiomatization2.axiomI8 {Undir : L → L → Prop} {rev : L → L}
    (h : IsAxiomatization2 Undir rev) : AxiomI8 Undir rev :=
  h.2.2.2

/-- `IsAxiomatization2` is invariant under pullback along an equivalence `e : L₁ ≃ L₂`. -/
theorem isAxiomatization2_comap_iff (e : L₁ ≃ L₂) {Undir : L₂ → L₂ → Prop} {rev : L₂ → L₂} :
    IsAxiomatization2 (comapUndir e Undir) (comapRev e rev) ↔
      IsAxiomatization2 Undir rev := by
  rw [isAxiomatization2_iff, isAxiomatization2_iff, axiomI5_comap_iff, axiomODO_comap_iff,
    axiomI7_comap_iff, axiomI8_comap_iff]

end Axiomatizations

end Papers.arxiv_2205_05162
