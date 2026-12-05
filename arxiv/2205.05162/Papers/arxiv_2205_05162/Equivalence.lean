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

public import PaperLib.Geometry.Affine.OrderedAffine.AxiomIndependence
public import PaperLib.Geometry.Affine.OrderedAffine.PlaneModel
public import Papers.arxiv_2205_05162.Appendices

/-!
# Equivalence of Simplified Directed-Line Axiomatizations (`arXiv:2205.05162v1`)

Formalization of the main equivalence theorems from Dafa Li, *Simplifying the axiomatization for
the order affine geometry*, proved under standard Lean axioms: von Plato's directed-line
axiomatization (`I.5`, `I.6`, `I.7`, `I.8`) is equivalent both to axiomatization 1 (`I.5`, `I.6`,
`ODO`, `I.8`, replacing `I.7` with `ODO`) and to axiomatization 2 (`I.5`, `ODO`, `I.7`, `I.8`,
replacing `I.6` with `ODO`). We also prove the strengthened derivation of `I.7` from `{I.6, ODO}`
alone (without `I.5`), instantiate all three equivalent axiomatizations on directed affine lines
over linearly ordered fields and concrete Euclidean plane witnesses, and establish universe-lifted
independence and cardinality-minimality results for `ODO` and the simplified axiomatizations.

## Main declarations

- Forward and reverse axiom derivations: `axiomODO_of_axiomI5_axiomI6_axiomI7`,
  `axiomODO_of_isVonPlatoDirected`, `axiomI7_of_axiomI5_axiomI6_axiomODO`,
  `w2_of_axiomI6_axiomODO`, `w3_of_axiomI6_axiomODO`, `axiomI7_of_axiomI6_axiomODO`.
- Equivalence of axiomatizations: `isVonPlatoDirected_iff_isAxiomatization1`,
  `isVonPlatoDirected_iff_isAxiomatization2`, `isAxiomatization1_iff_isAxiomatization2`,
  `directedLineAxioms_tfae`.
- Intended-domain geometric realizations: `axiomODO_directedAffineLine`,
  `directedAffineLine_satisfies_all`, `directedAffineLine_euclideanPlane_nonvacuity`.
- Finite sharpness, minimality, and universe-polymorphic independence witnesses:
  `fin2SepODOUndir`, `fin2SepODOUndir_def`, `fin2SepODOUndir_iff`,
  `instDecidableRelFin2SepODOUndir`, `fin2SepODORev`, `fin2SepODORev_def`, `fin2SepODORev_apply`,
  `fin2SepODO_separates_axiomODO`, `axiomODO_of_subsingleton_of_axiomI8`,
  `axiomODO_of_card_le_two`,
  `exists_axiomI6_axiomI7_axiomI8_axiomODO_and_not_axiomI5`,
  `exists_axiomI5_axiomI6_axiomI7_axiomODO_and_not_axiomI8`,
  `exists_axiomI6_axiomI7_axiomI8_and_not_axiomODO`,
  `exists_axiomI5_axiomI6_axiomI8_and_not_axiomI7_and_not_axiomODO`,
  `exists_axiomI5_axiomI7_axiomI8_and_not_axiomI6_and_not_axiomODO`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.05162v1`), Sections 2.3
and 4:
- Section 2.3, Theorem 1 (replacing axiom `I.7` with `ODO`):
  `axiomODO_of_axiomI5_axiomI6_axiomI7`, `axiomODO_of_isVonPlatoDirected`,
  `axiomI7_of_axiomI5_axiomI6_axiomODO`, `w2_of_axiomI6_axiomODO`, `w3_of_axiomI6_axiomODO`,
  `axiomI7_of_axiomI6_axiomODO`, `isVonPlatoDirected_iff_isAxiomatization1`.
- Section 4, Theorem 2 (replacing axiom `I.6` with `ODO`):
  `isVonPlatoDirected_iff_isAxiomatization2`, `isAxiomatization1_iff_isAxiomatization2`,
  `directedLineAxioms_tfae`.
- Geometric realizations and sharpness witnesses: `axiomODO_directedAffineLine`,
  `directedAffineLine_satisfies_all`, `directedAffineLine_euclideanPlane_nonvacuity`,
  `fin2SepODO_separates_axiomODO`, `axiomODO_of_subsingleton_of_axiomI8`,
  `axiomODO_of_card_le_two`,
  `exists_axiomI6_axiomI7_axiomI8_axiomODO_and_not_axiomI5`,
  `exists_axiomI5_axiomI6_axiomI7_axiomODO_and_not_axiomI8`,
  `exists_axiomI6_axiomI7_axiomI8_and_not_axiomODO`,
  `exists_axiomI5_axiomI6_axiomI8_and_not_axiomI7_and_not_axiomODO`,
  `exists_axiomI5_axiomI7_axiomI8_and_not_axiomI6_and_not_axiomODO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_05162

open PaperLib.OrderedAffineGeometry

universe u

/-! ### Equivalence of directed-line axiomatizations -/

section Equivalence

variable {L : Type*}

/-- Constructively, axioms `I.5`, `I.6`, and `I.7` imply axiom `ODO` (without requiring axiom
`I.8`). -/
theorem axiomODO_of_axiomI5_axiomI6_axiomI7 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hI7 : AxiomI7 Undir rev) :
    AxiomODO Undir rev :=
  axiomODO_iff_opp_dir.mpr fun _ _ _ ⟨hxy, hxz⟩ ↦
    opp_of_opp_and_dir_of_axiomI5_axiomI6_axiomI7 hI5 hI6 hI7 hxy hxz

/-- Every von Plato directed-line system (`I.5`, `I.6`, `I.7`, `I.8`) satisfies axiom `ODO`. -/
theorem axiomODO_of_isVonPlatoDirected {Undir : L → L → Prop} {rev : L → L}
    (h : IsVonPlatoDirected Undir rev) : AxiomODO Undir rev :=
  axiomODO_of_axiomI5_axiomI6_axiomI7 h.axiomI5 h.axiomI6 h.axiomI7

/-- Classically, axioms `I.5`, `I.6`, and `ODO` imply axiom `I.7` via its four-clause
decomposition `W1`–`W4`. -/
theorem axiomI7_of_axiomI5_axiomI6_axiomODO {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hODO : AxiomODO Undir rev) :
    AxiomI7 Undir rev :=
  axiomI7_iff_w1_w2_w3_w4.mpr
    ⟨w1_of_axiomI6 hI6,
     w2_of_axiomI5_axiomI6_axiomODO hI5 hI6 hODO,
     w3_of_axiomI5_axiomI6_axiomODO hI5 hI6 hODO,
     w4_of_axiomI6 hI6⟩

/-- Classically, axioms `I.6` and `ODO` alone imply the second disjunctive clause `W2` of axiom
`I.7` (without requiring axiom `I.5`). -/
theorem w2_of_axiomI6_axiomODO {Undir : L → L → Prop} {rev : L → L}
    (hI6 : AxiomI6 Undir) (hODO : AxiomODO Undir rev) : W2 Undir rev := by
  classical
  have h6 : ∀ {x y z}, ¬ Undir x z → ¬ Undir y z → ¬ Undir x y :=
    fun hxz hyz hxy ↦ ((axiomI6_iff.mp hI6) _ _ hxy _).elim hxz hyz
  rw [w2_iff]
  intro l m n
  by_cases hln : Undir l n
  · exact Or.inr (Or.inr (Or.inl hln))
  · by_cases hmrn : Undir m (rev n)
    · exact Or.inr (Or.inr (Or.inr hmrn))
    · have hnmm : ¬ Undir m m := h6 hmrn hmrn
      have hnnrm : ¬ Undir n (rev m) := (axiomODO_iff.mp hODO) m n m ⟨hmrn, hnmm⟩
      have hnnn : ¬ Undir n n := h6 hnnrm hnnrm
      have hnnl : ¬ Undir n l := h6 hnnn hln
      have hnmrl : ¬ Undir m (rev l) := (axiomODO_iff.mp hODO) n m l ⟨hnnrm, hnnl⟩
      exact Or.inr (Or.inl ((axiomODO_iff.mp hODO) m l m ⟨hnmrl, hnmm⟩))

/-- Classically, axioms `I.6` and `ODO` alone imply the third disjunctive clause `W3` of axiom
`I.7` (without requiring axiom `I.5`). -/
theorem w3_of_axiomI6_axiomODO {Undir : L → L → Prop} {rev : L → L}
    (hI6 : AxiomI6 Undir) (hODO : AxiomODO Undir rev) : W3 Undir rev := by
  classical
  have h6 : ∀ {x y z}, ¬ Undir x z → ¬ Undir y z → ¬ Undir x y :=
    fun hxz hyz hxy ↦ ((axiomI6_iff.mp hI6) _ _ hxy _).elim hxz hyz
  rw [w3_iff]
  intro l m n
  by_cases hlrn : Undir l (rev n)
  · exact Or.inr (Or.inr (Or.inl hlrn))
  · by_cases hmn : Undir m n
    · exact Or.inr (Or.inr (Or.inr hmn))
    · have hnll : ¬ Undir l l := h6 hlrn hlrn
      have hnnrl : ¬ Undir n (rev l) := (axiomODO_iff.mp hODO) l n l ⟨hlrn, hnll⟩
      have hnnn : ¬ Undir n n := h6 hnnrl hnnrl
      have hnnm : ¬ Undir n m := h6 hnnn hmn
      exact Or.inr (Or.inl ((axiomODO_iff.mp hODO) n l m ⟨hnnrl, hnnm⟩))

/-- Classically, axioms `I.6` and `ODO` alone imply axiom `I.7` (without requiring axiom
`I.5`). -/
theorem axiomI7_of_axiomI6_axiomODO {Undir : L → L → Prop} {rev : L → L}
    (hI6 : AxiomI6 Undir) (hODO : AxiomODO Undir rev) : AxiomI7 Undir rev :=
  axiomI7_iff_w1_w2_w3_w4.mpr
    ⟨w1_of_axiomI6 hI6,
     w2_of_axiomI6_axiomODO hI6 hODO,
     w3_of_axiomI6_axiomODO hI6 hODO,
     w4_of_axiomI6 hI6⟩

/-- Equivalence between von Plato's directed-line axiomatization (`I.5`, `I.6`, `I.7`, `I.8`) and
`IsAxiomatization1` (`I.5`, `I.6`, `ODO`, `I.8`), obtained by replacing axiom `I.7` with `ODO`. -/
theorem isVonPlatoDirected_iff_isAxiomatization1 {Undir : L → L → Prop} {rev : L → L} :
    IsVonPlatoDirected Undir rev ↔ IsAxiomatization1 Undir rev :=
  ⟨fun h ↦ isAxiomatization1_iff.mpr
      ⟨h.axiomI5, h.axiomI6, axiomODO_of_isVonPlatoDirected h, h.axiomI8⟩,
   fun h ↦ isVonPlatoDirected_iff.mpr
      ⟨h.axiomI5, h.axiomI6,
       axiomI7_of_axiomI5_axiomI6_axiomODO h.axiomI5 h.axiomI6 h.axiomODO,
       h.axiomI8⟩⟩

/-- Equivalence between von Plato's directed-line axiomatization (`I.5`, `I.6`, `I.7`, `I.8`) and
`IsAxiomatization2` (`I.5`, `ODO`, `I.7`, `I.8`), obtained by replacing axiom `I.6` with `ODO`. -/
theorem isVonPlatoDirected_iff_isAxiomatization2 {Undir : L → L → Prop} {rev : L → L} :
    IsVonPlatoDirected Undir rev ↔ IsAxiomatization2 Undir rev :=
  ⟨fun h ↦ isAxiomatization2_iff.mpr
      ⟨h.axiomI5, axiomODO_of_isVonPlatoDirected h, h.axiomI7, h.axiomI8⟩,
   fun h ↦ isVonPlatoDirected_iff.mpr
      ⟨h.axiomI5,
       axiomI6_of_axiomI7_axiomI8_axiomODO h.axiomI7 h.axiomI8 h.axiomODO,
       h.axiomI7, h.axiomI8⟩⟩

/-- `IsAxiomatization1` (`I.5`, `I.6`, `ODO`, `I.8`) and `IsAxiomatization2` (`I.5`, `ODO`, `I.7`,
`I.8`) are equivalent. -/
theorem isAxiomatization1_iff_isAxiomatization2 {Undir : L → L → Prop} {rev : L → L} :
    IsAxiomatization1 Undir rev ↔ IsAxiomatization2 Undir rev :=
  isVonPlatoDirected_iff_isAxiomatization1.symm.trans
    isVonPlatoDirected_iff_isAxiomatization2

/-- Von Plato's directed-line axiomatization, `IsAxiomatization1`, and `IsAxiomatization2` are
pairwise equivalent (`List.TFAE`). -/
theorem directedLineAxioms_tfae {Undir : L → L → Prop} {rev : L → L} :
    List.TFAE
      [IsVonPlatoDirected Undir rev,
       IsAxiomatization1 Undir rev,
       IsAxiomatization2 Undir rev] := by
  refine List.tfae_of_forall (b := IsVonPlatoDirected Undir rev) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact isVonPlatoDirected_iff_isAxiomatization1.symm
  · exact isVonPlatoDirected_iff_isAxiomatization2.symm

end Equivalence

/-! ### Intended-domain geometric realizations -/

section GeometricRealizations

/-- For any linearly ordered field `k`, `k`-vector space `V`, and affine space `P`, the space of
directed affine lines `DirectedAffineLine k V P` satisfies axiom `ODO`. -/
theorem axiomODO_directedAffineLine
    (k V P : Type*) [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] :
    AxiomODO
      (DirectedAffineLine.Undir (k := k) (V := V) (P := P)) DirectedAffineLine.rev :=
  axiomODO_of_isVonPlatoDirected (isVonPlatoDirected_directedAffineLine k V P)

/-- For any linearly ordered field `k`, `k`-vector space `V`, and affine space `P`, the space of
directed affine lines `DirectedAffineLine k V P` jointly satisfies von Plato's directed-line
axioms, `IsAxiomatization1`, `IsAxiomatization2`, and axiom `ODO`. -/
theorem directedAffineLine_satisfies_all
    (k V P : Type*) [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] :
    IsVonPlatoDirected
        (DirectedAffineLine.Undir (k := k) (V := V) (P := P)) DirectedAffineLine.rev ∧
      IsAxiomatization1
        (DirectedAffineLine.Undir (k := k) (V := V) (P := P)) DirectedAffineLine.rev ∧
      IsAxiomatization2
        (DirectedAffineLine.Undir (k := k) (V := V) (P := P)) DirectedAffineLine.rev ∧
      AxiomODO
        (DirectedAffineLine.Undir (k := k) (V := V) (P := P)) DirectedAffineLine.rev := by
  have hvp := isVonPlatoDirected_directedAffineLine k V P
  exact ⟨hvp,
    isVonPlatoDirected_iff_isAxiomatization1.mp hvp,
    isVonPlatoDirected_iff_isAxiomatization2.mp hvp,
    axiomODO_of_isVonPlatoDirected hvp⟩

/-- Non-vacuity of the equivalent directed-line axiomatizations on the Euclidean plane
`DirectedAffineLine ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))`: all three
axiomatizations and axiom `ODO` hold simultaneously, while `xAxisLine`, `shiftedXAxisLine`,
`revXAxisLine`, and `yAxisLine` witness distinct disjoint equally directed parallel lines,
distinct oppositely directed lines, and convergent lines intersecting uniquely at `0`. -/
theorem directedAffineLine_euclideanPlane_nonvacuity :
    IsVonPlatoDirected
        (DirectedAffineLine.Undir (k := ℝ) (V := EuclideanSpace ℝ (Fin 2))
          (P := EuclideanSpace ℝ (Fin 2)))
        DirectedAffineLine.rev ∧
      IsAxiomatization1
        (DirectedAffineLine.Undir (k := ℝ) (V := EuclideanSpace ℝ (Fin 2))
          (P := EuclideanSpace ℝ (Fin 2)))
        DirectedAffineLine.rev ∧
      IsAxiomatization2
        (DirectedAffineLine.Undir (k := ℝ) (V := EuclideanSpace ℝ (Fin 2))
          (P := EuclideanSpace ℝ (Fin 2)))
        DirectedAffineLine.rev ∧
      AxiomODO
        (DirectedAffineLine.Undir (k := ℝ) (V := EuclideanSpace ℝ (Fin 2))
          (P := EuclideanSpace ℝ (Fin 2)))
        DirectedAffineLine.rev ∧
      (xAxisLine ≠ shiftedXAxisLine ∧
        Disjoint (xAxisLine.subspace : Set (EuclideanSpace ℝ (Fin 2)))
          shiftedXAxisLine.subspace ∧
        Dir DirectedAffineLine.Undir xAxisLine shiftedXAxisLine) ∧
      (xAxisLine ≠ revXAxisLine ∧
        Opp DirectedAffineLine.Undir DirectedAffineLine.rev xAxisLine revXAxisLine) ∧
      (Con DirectedAffineLine.Undir DirectedAffineLine.rev xAxisLine yAxisLine ∧
        (xAxisLine.subspace : Set (EuclideanSpace ℝ (Fin 2))) ∩ yAxisLine.subspace = {0} ∧
        ∃! p : EuclideanSpace ℝ (Fin 2), p ∈ xAxisLine.subspace ∧ p ∈ yAxisLine.subspace) := by
  rcases directedAffineLine_satisfies_all ℝ
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) with ⟨hvp, h1, h2, hodo⟩
  exact ⟨hvp, h1, h2, hodo,
    ⟨xAxisLine_ne_shiftedXAxisLine, disjoint_xAxisLine_shiftedXAxisLine,
      dir_xAxisLine_shiftedXAxisLine⟩,
    ⟨xAxisLine_ne_revXAxisLine, opp_xAxisLine_revXAxisLine⟩,
    ⟨con_xAxisLine_yAxisLine, inter_xAxisLine_yAxisLine_eq_singleton_zero,
      existsUnique_mem_xAxisLine_yAxisLine⟩⟩

end GeometricRealizations

/-! ### Axiom independence, minimality, and sharpness witnesses -/

section Independence

/-- Two-element unequal-direction relation on `Fin 2` separating `AxiomODO` from `{I.6, I.7, I.8}`
when axiom `I.5` is dropped. -/
def fin2SepODOUndir (x y : Fin 2) : Prop :=
  x = 1 ∨ y = 1

/-- Definitional unfolding of `fin2SepODOUndir`. -/
theorem fin2SepODOUndir_def (x y : Fin 2) :
    fin2SepODOUndir x y = (x = 1 ∨ y = 1) :=
  (rfl)

@[simp, grind =]
theorem fin2SepODOUndir_iff {x y : Fin 2} :
    fin2SepODOUndir x y ↔ x = 1 ∨ y = 1 :=
  Iff.rfl

/-- Decidability of `fin2SepODOUndir`. -/
instance instDecidableRelFin2SepODOUndir : DecidableRel fin2SepODOUndir :=
  fun x y ↦ inferInstanceAs (Decidable (x = 1 ∨ y = 1))

/-- Line reversal `![1, 0]` on `Fin 2` for the `fin2SepODO` sharpness model. -/
def fin2SepODORev : Fin 2 → Fin 2 :=
  ![1, 0]

/-- Definitional unfolding of `fin2SepODORev`. -/
theorem fin2SepODORev_def : fin2SepODORev = ![1, 0] :=
  (rfl)

@[simp, grind =]
theorem fin2SepODORev_apply (x : Fin 2) : fin2SepODORev x = ![1, 0] x :=
  (rfl)

/-- The `2`-element model `(fin2SepODOUndir, fin2SepODORev)` refutes axioms `I.5` and `ODO` while
satisfying axioms `I.6`, `I.7`, and `I.8`, establishing the necessity of `I.5` in deriving `ODO`
from von Plato's other axioms. -/
theorem fin2SepODO_separates_axiomODO :
    ¬ AxiomI5 fin2SepODOUndir ∧
      AxiomI6 fin2SepODOUndir ∧
      AxiomI7 fin2SepODOUndir fin2SepODORev ∧
      AxiomI8 fin2SepODOUndir fin2SepODORev ∧
      ¬ AxiomODO fin2SepODOUndir fin2SepODORev := by
  rw [axiomI5_iff, axiomI6_iff, axiomI7_iff, axiomI8_iff, axiomODO_iff]
  decide

/-- On any subsingleton carrier (`|L| ≤ 1`), axiom `I.8` automatically implies axiom `ODO`,
showing that `2` elements are minimal to separate `ODO` from `{I.6, I.7, I.8}`. -/
theorem axiomODO_of_subsingleton_of_axiomI8 {L : Type*} [Subsingleton L]
    {Undir : L → L → Prop} {rev : L → L} (hI8 : AxiomI8 Undir rev) :
    AxiomODO Undir rev := by
  rw [axiomODO_iff]
  rintro x y z ⟨_, hnxz⟩
  have hxx : Undir x x := by
    rcases axiomI8_iff.mp hI8 x x with h | h
    · exact h
    · rwa [Subsingleton.elim (rev x) x] at h
  rw [Subsingleton.elim z x] at hnxz
  exact False.elim (hnxz hxx)

/-- Any finite directed-line structure of cardinality at most `2` satisfying axioms `I.5` and
`I.8` automatically satisfies axiom `ODO`. -/
theorem axiomODO_of_card_le_two {L : Type*} [Fintype L]
    (hcard : Fintype.card L ≤ 2) {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI8 : AxiomI8 Undir rev) :
    AxiomODO Undir rev :=
  axiomODO_of_isVonPlatoDirected (isVonPlatoDirected_of_card_le_two hcard hI5 hI8)

/-- Independence of axiom `I.5` from `{I.6, I.7, I.8, ODO}` in any universe `u`: there exists a
directed-line structure satisfying axioms `I.6`, `I.7`, `I.8`, and `ODO` while refuting axiom
`I.5`. -/
theorem exists_axiomI6_axiomI7_axiomI8_axiomODO_and_not_axiomI5 :
    ∃ (L : Type u) (Undir : L → L → Prop) (rev : L → L),
      AxiomI6 Undir ∧ AxiomI7 Undir rev ∧ AxiomI8 Undir rev ∧ AxiomODO Undir rev ∧
        ¬ AxiomI5 Undir := by
  rcases unitTrueUndir_separates_axiomI5 with ⟨hnI5, hI6, hI7, hI8⟩
  have hODO : AxiomODO unitTrueUndir id := by
    rw [axiomODO_iff]
    decide
  refine ⟨ULift.{u} Unit, comapUndir Equiv.ulift unitTrueUndir, comapRev Equiv.ulift id,
    (axiomI6_comap_iff Equiv.ulift).mpr hI6,
    (axiomI7_comap_iff Equiv.ulift).mpr hI7,
    (axiomI8_comap_iff Equiv.ulift).mpr hI8,
    (axiomODO_comap_iff Equiv.ulift).mpr hODO,
    fun h ↦ hnI5 ((axiomI5_comap_iff Equiv.ulift).mp h)⟩

/-- Independence of axiom `I.8` from `{I.5, I.6, I.7, ODO}` in any universe `u`: there exists a
directed-line structure satisfying axioms `I.5`, `I.6`, `I.7`, and `ODO` while refuting axiom
`I.8`. -/
theorem exists_axiomI5_axiomI6_axiomI7_axiomODO_and_not_axiomI8 :
    ∃ (L : Type u) (Undir : L → L → Prop) (rev : L → L),
      AxiomI5 Undir ∧ AxiomI6 Undir ∧ AxiomI7 Undir rev ∧ AxiomODO Undir rev ∧
        ¬ AxiomI8 Undir rev := by
  rcases unitFalseUndir_separates_axiomI8 with ⟨hI5, hI6, hI7, hnI8⟩
  have hODO : AxiomODO unitFalseUndir id := by
    rw [axiomODO_iff]
    decide
  refine ⟨ULift.{u} Unit, comapUndir Equiv.ulift unitFalseUndir, comapRev Equiv.ulift id,
    (axiomI5_comap_iff Equiv.ulift).mpr hI5,
    (axiomI6_comap_iff Equiv.ulift).mpr hI6,
    (axiomI7_comap_iff Equiv.ulift).mpr hI7,
    (axiomODO_comap_iff Equiv.ulift).mpr hODO,
    fun h ↦ hnI8 ((axiomI8_comap_iff Equiv.ulift).mp h)⟩

/-- Sharpness of axiom `I.5` in deriving `ODO` from `{I.5, I.6, I.7}` in any universe `u`: there
exists a directed-line structure satisfying axioms `I.6`, `I.7`, and `I.8` while refuting axiom
`ODO`. -/
theorem exists_axiomI6_axiomI7_axiomI8_and_not_axiomODO :
    ∃ (L : Type u) (Undir : L → L → Prop) (rev : L → L),
      AxiomI6 Undir ∧ AxiomI7 Undir rev ∧ AxiomI8 Undir rev ∧ ¬ AxiomODO Undir rev := by
  rcases fin2SepODO_separates_axiomODO with ⟨_, hI6, hI7, hI8, hnODO⟩
  refine ⟨ULift.{u} (Fin 2), comapUndir Equiv.ulift fin2SepODOUndir,
    comapRev Equiv.ulift fin2SepODORev,
    (axiomI6_comap_iff Equiv.ulift).mpr hI6,
    (axiomI7_comap_iff Equiv.ulift).mpr hI7,
    (axiomI8_comap_iff Equiv.ulift).mpr hI8,
    fun h ↦ hnODO ((axiomODO_comap_iff Equiv.ulift).mp h)⟩

/-- Independence of axioms `I.7` and `ODO` from `{I.5, I.6, I.8}` in any universe `u`: there
exists a directed-line structure satisfying axioms `I.5`, `I.6`, and `I.8` while refuting both
axiom `I.7` and axiom `ODO`. -/
theorem exists_axiomI5_axiomI6_axiomI8_and_not_axiomI7_and_not_axiomODO :
    ∃ (L : Type u) (Undir : L → L → Prop) (rev : L → L),
      AxiomI5 Undir ∧ AxiomI6 Undir ∧ AxiomI8 Undir rev ∧
        ¬ AxiomI7 Undir rev ∧ ¬ AxiomODO Undir rev := by
  rcases fin3SepI7_separates_axiomI7 with ⟨hI5, hI6, hnI7, hI8⟩
  have hnODO : ¬ AxiomODO (L := Fin 3) (· ≠ ·) fin3SepI7Rev :=
    fun hODO ↦ hnI7 (axiomI7_of_axiomI6_axiomODO hI6 hODO)
  refine ⟨ULift.{u} (Fin 3), comapUndir Equiv.ulift (· ≠ ·),
    comapRev Equiv.ulift fin3SepI7Rev,
    (axiomI5_comap_iff Equiv.ulift).mpr hI5,
    (axiomI6_comap_iff Equiv.ulift).mpr hI6,
    (axiomI8_comap_iff Equiv.ulift).mpr hI8,
    fun h ↦ hnI7 ((axiomI7_comap_iff Equiv.ulift).mp h),
    fun h ↦ hnODO ((axiomODO_comap_iff Equiv.ulift).mp h)⟩

/-- Independence of axioms `I.6` and `ODO` from `{I.5, I.7, I.8}` in any universe `u`: there
exists a directed-line structure satisfying axioms `I.5`, `I.7`, and `I.8` while refuting both
axiom `I.6` and axiom `ODO`. -/
theorem exists_axiomI5_axiomI7_axiomI8_and_not_axiomI6_and_not_axiomODO :
    ∃ (L : Type u) (Undir : L → L → Prop) (rev : L → L),
      AxiomI5 Undir ∧ AxiomI7 Undir rev ∧ AxiomI8 Undir rev ∧
        ¬ AxiomI6 Undir ∧ ¬ AxiomODO Undir rev := by
  rcases fin4SepI6_separates_axiomI6 with ⟨hI5, hnI6, hI7, hI8⟩
  have hnODO : ¬ AxiomODO fin4SepI6Undir fin4SepI6Rev :=
    fun hODO ↦ hnI6 (axiomI6_of_axiomI7_axiomI8_axiomODO hI7 hI8 hODO)
  refine ⟨ULift.{u} (Fin 4), comapUndir Equiv.ulift fin4SepI6Undir,
    comapRev Equiv.ulift fin4SepI6Rev,
    (axiomI5_comap_iff Equiv.ulift).mpr hI5,
    (axiomI7_comap_iff Equiv.ulift).mpr hI7,
    (axiomI8_comap_iff Equiv.ulift).mpr hI8,
    fun h ↦ hnI6 ((axiomI6_comap_iff Equiv.ulift).mp h),
    fun h ↦ hnODO ((axiomODO_comap_iff Equiv.ulift).mp h)⟩

end Independence

end Papers.arxiv_2205_05162
