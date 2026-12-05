module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badriah Al Juaid, Marcel Jackson, James
   Koussas, Tomasz Kowalski, "Qualitative representations of chromatic algebras",
   arXiv:2201.03098, https://arxiv.org/abs/2201.03098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03098.ChromaticAlgebra

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases

/-!
# Basic Chromatic Algebra Families (`arxiv-2201.03098`, Section 4)

Formalizes Section 4 of Al Juaid–Jackson–Koussas–Kowalski (`arXiv:2201.03098`), classifying
strong, qualitative, and feeble representability for the four elementary families:

1. `S = ∅`: for `n ≥ 1`, representable (and strongly so) iff `n = 1`, uniquely by `K_2`.
2. `S = {1}`: for `n ≥ 1`, representable (and strongly so) iff `n = 1`, on `K_m` with `m ≥ 3`
   (for qualitative and strong representability; `K_2` also gives a feeble representation).
3. `S = {1, 2}`: strongly (hence qualitatively and feebly) representable for every `n : ℕ` via
   minimum-symmetric-difference coloring on `Finset ℤ`, with a finite qualitative representation
   of size at most `3 * (n + 1) ^ 3`.
4. `S = {1, 2, 3}`: finite strong (hence qualitative and feeble) representability for every
   `n : ℕ`, plus an explicit qualitative representation via disjoint triangles.

## Main declarations

- `Papers.arxiv_2201_03098.coloring_empty_eq_two`,
  `Papers.arxiv_2201_03098.coloring_empty_unique`,
  `Papers.arxiv_2201_03098.strongColoring_empty_finTwo`,
  `Papers.arxiv_2201_03098.isFeeblyRepresentable_empty_iff`,
  `Papers.arxiv_2201_03098.isQualitativelyRepresentable_empty_iff`,
  `Papers.arxiv_2201_03098.isStronglyRepresentable_empty_iff`: Section 4 classification for
  `S = ∅`.
- `Papers.arxiv_2201_03098.card_eq_one_of_isFeebleColoring_singleton_one`,
  `Papers.arxiv_2201_03098.three_le_card_of_isQualColoring_singleton_one`,
  `Papers.arxiv_2201_03098.isQualColoring_singleton_one_iff`,
  `Papers.arxiv_2201_03098.isStrongColoring_singleton_one_iff`,
  `Papers.arxiv_2201_03098.strongColoring_singleton_one_of_three_le`,
  `Papers.arxiv_2201_03098.isFeeblyRepresentable_singleton_one_iff`,
  `Papers.arxiv_2201_03098.isQualitativelyRepresentable_singleton_one_iff`,
  `Papers.arxiv_2201_03098.isStronglyRepresentable_singleton_one_iff`: Section 4 classification
  for `S = {1}`.
- `Papers.arxiv_2201_03098.symmDiffMinColor`,
  `Papers.arxiv_2201_03098.isStrongColoring_symmDiffMinColor`,
  `Papers.arxiv_2201_03098.isStronglyRepresentable_one_two`,
  `Papers.arxiv_2201_03098.isQualitativelyRepresentable_one_two`,
  `Papers.arxiv_2201_03098.exists_finite_qualRep_one_two`: Section 4 constructive strong
  representation and finite qualitative bound for `S = {1, 2}`.
- `Papers.arxiv_2201_03098.disjointTrianglesColoring`,
  `Papers.arxiv_2201_03098.isQualColoring_disjointTrianglesColoring`,
  `Papers.arxiv_2201_03098.isQualitativelyRepresentable_one_two_three`,
  `Papers.arxiv_2201_03098.exists_finite_qualRep_one_two_three`,
  `Papers.arxiv_2201_03098.exists_strongColoring_one_two_three`,
  `Papers.arxiv_2201_03098.exists_finite_strongRep_one_two_three`,
  `Papers.arxiv_2201_03098.isStronglyRepresentable_one_two_three`: Section 4 qualitative and
  finite strong representations for `S = {1, 2, 3}`.
-/

namespace Papers.arxiv_2201_03098

public section

universe u v

open scoped RelationAlgebra SetRel

section Hierarchy

/-- Every strong edge coloring is a qualitative edge coloring. -/
lemma IsStrongColoring.isQualColoring {V : Type v} {C : Type u} {S : Set ℕ}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsStrongColoring S c) :
    IsQualColoring S c := by
  rw [← coloringRep_isStrongSquareRep_iff (S := S) c] at hc
  rw [← coloringRep_isQualRep_iff (S := S) c]
  exact hc.isQualRep

/-- Every strong edge coloring is a feeble edge coloring. -/
lemma IsStrongColoring.isFeebleColoring {V : Type v} {C : Type u} {S : Set ℕ}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsStrongColoring S c) :
    IsFeebleColoring S c := by
  rw [← coloringRep_isStrongSquareRep_iff (S := S) c] at hc
  rw [← coloringRep_isFeebleRep_iff (S := S) c]
  exact hc.isQualRep.isFeebleRep

/-- Every qualitative edge coloring is a feeble edge coloring. -/
lemma IsQualColoring.isFeebleColoring {V : Type v} {C : Type u} {S : Set ℕ}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsQualColoring S c) :
    IsFeebleColoring S c := by
  rw [← coloringRep_isQualRep_iff (S := S) c] at hc
  rw [← coloringRep_isFeebleRep_iff (S := S) c]
  exact hc.isFeebleRep

/-- Trivial complete-graph edge coloring on a subsingleton vertex type `V` with color type `C`. -/
def emptyColoring (V : Type v) (C : Type u) [Subsingleton V] :
    SimpleGraph.TopEdgeLabeling V C :=
  SimpleGraph.EdgeLabeling.mk (fun _ _ h ↦ False.elim (h (Subsingleton.elim _ _)))
    (fun _ _ h ↦ False.elim (h (Subsingleton.elim _ _)))

/-- When the proper color type `C` is empty, `emptyColoring V C` on any subsingleton nonempty
vertex type `V` is a strong `S`-coloring for every `S : Set ℕ`. -/
theorem isStrongColoring_emptyColoring (V : Type v) (C : Type u) (S : Set ℕ)
    [Nonempty V] [Subsingleton V] [hC : IsEmpty C] :
    IsStrongColoring S (emptyColoring V C) := by
  rw [isStrongColoring_iff, isSurjectiveColoring_iff]
  exact ⟨⟨‹Nonempty V›, fun a ↦ hC.elim a⟩,
    fun x _ z hxz _ _ ↦ False.elim (hxz (Subsingleton.elim x z)),
    fun a _ _ _ _ _ _ _ ↦ hC.elim a⟩

/-- For `n = 0` (`C = Fin 0`), the 1-atom algebra `ChromaticAlg (Fin 0) S` is strongly
representable on `Unit` for every `S : Set ℕ`. -/
theorem isStronglyRepresentable_zero (S : Set ℕ) :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 0) S) :=
  (isStronglyRepresentable_iff_coloring S).mpr
    ⟨Unit, emptyColoring Unit (Fin 0), isStrongColoring_emptyColoring Unit (Fin 0) S⟩

end Hierarchy

section EmptyAllowed

/-- If `1 ≤ n` and `c` is a feeble `∅`-coloring on `V`, then `n = 1` and `V ≃ Fin 2`. -/
theorem coloring_empty_eq_two {n : ℕ} (hn : 1 ≤ n) {V : Type v}
    {c : SimpleGraph.TopEdgeLabeling V (Fin n)} (hc : IsFeebleColoring (∅ : Set ℕ) c) :
    n = 1 ∧ Nonempty (V ≃ Fin 2) := by
  classical
  rcases (isFeebleColoring_iff c).mp hc with ⟨hsurj0, hforb⟩
  have hsurj := (isSurjectiveColoring_iff c).mp hsurj0
  have hno_tri : ∀ (x y z : V), x ≠ z → z ≠ y → x ≠ y → False :=
    fun x y z hxz hzy hxy ↦ Set.mem_empty_iff_false _ |>.mp (hforb x y z hxz hzy hxy)
  let c0 : Fin n := ⟨0, hn⟩
  obtain ⟨u, v, huv, hget0⟩ := hsurj.2 c0
  have hcov : ∀ w : V, w = u ∨ w = v := by
    intro w
    by_contra hnot
    push Not at hnot
    have hwu : w ≠ u := hnot.1
    have hwv : w ≠ v := hnot.2
    exact hno_tri u v w hwu.symm hwv huv
  have hn1 : n = 1 := by
    by_contra hne
    have hn2 : 1 < n := by omega
    let c1 : Fin n := ⟨1, hn2⟩
    obtain ⟨x, y, hxy, hget1⟩ := hsurj.2 c1
    rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl
    · exact hxy rfl
    · have heq : c0 = c1 := hget0.symm.trans hget1
      have hval := congrArg Fin.val heq
      simp [c0, c1] at hval
    · have heq : c0 = c1 := by
        rw [← hget0, ← hget1, SimpleGraph.EdgeLabeling.get_comm]
      have hval := congrArg Fin.val heq
      simp [c0, c1] at hval
    · exact hxy rfl
  refine ⟨hn1, ⟨{
    toFun := fun w ↦ if w = u then 0 else 1
    invFun := fun i ↦ if i = 0 then u else v
    left_inv := fun w ↦ by
      rcases hcov w with rfl | rfl
      · simp
      · simp [huv.symm]
    right_inv := fun i ↦ by
      fin_cases i
      · simp
      · simp [huv.symm] }⟩⟩

/-- Constant `1`-coloring on `K_2` is a strong `∅`-coloring. -/
theorem strongColoring_empty_finTwo :
    IsStrongColoring (∅ : Set ℕ) (constantColoring (Fin 2) (0 : Fin 1)) := by
  rw [isStrongColoring_iff, isSurjectiveColoring_iff]
  refine ⟨⟨⟨0⟩, fun a ↦ ⟨0, 1, by decide, by simp [Fin.eq_zero a]⟩⟩, ?_, fun _ _ _ h ↦ h.elim⟩
  intro x y z hxz hzy hxy
  fin_cases x <;> fin_cases y <;> fin_cases z <;> contradiction

/-- Characterization of feeble, qualitative, and strong `∅`-colorings (`1 ≤ n`):
only `n = 1` on a `2`-element vertex set (`K_2`) with the unique `1`-coloring. -/
theorem coloring_empty_unique {n : ℕ} (hn : 1 ≤ n) {V : Type v}
    {c : SimpleGraph.TopEdgeLabeling V (Fin n)} (hc : IsFeebleColoring (∅ : Set ℕ) c) :
    n = 1 ∧ Nonempty (V ≃ Fin 2) ∧ IsStrongColoring (∅ : Set ℕ) c := by
  obtain ⟨hn1, ⟨e⟩⟩ := coloring_empty_eq_two hn hc
  refine ⟨hn1, ⟨e⟩, ?_⟩
  rw [isStrongColoring_iff, isSurjectiveColoring_iff]
  refine ⟨⟨⟨e.symm 0⟩, fun a ↦ ⟨e.symm 0, e.symm 1, e.symm.injective.ne (by decide),
    Fin.ext (by omega)⟩⟩, fun x y z hxz hzy hxy ↦ ?_, fun _ _ _ hmem ↦ False.elim hmem⟩
  have h1 : (e x).val ≠ (e y).val := fun h ↦ hxy (e.injective (Fin.ext h))
  have h2 : (e x).val ≠ (e z).val := fun h ↦ hxz (e.injective (Fin.ext h))
  have h3 : (e z).val ≠ (e y).val := fun h ↦ hzy (e.injective (Fin.ext h))
  have hx := (e x).isLt; have hy := (e y).isLt; have hz := (e z).isLt
  omega

/-- For `1 ≤ n`, `ChromaticAlg (Fin n) ∅` is feebly representable iff `n = 1`. -/
theorem isFeeblyRepresentable_empty_iff {n : ℕ} (hn : 1 ≤ n) :
    RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg (Fin n) ∅) ↔ n = 1 := by
  constructor
  · intro h
    rw [isFeeblyRepresentable_iff_coloring] at h
    obtain ⟨V, c, hc⟩ := h
    exact (coloring_empty_eq_two hn hc).1
  · rintro rfl
    rw [isFeeblyRepresentable_iff_coloring]
    exact ⟨Fin 2, constantColoring (Fin 2) (0 : Fin 1),
      strongColoring_empty_finTwo.isFeebleColoring⟩

/-- For `1 ≤ n`, `ChromaticAlg (Fin n) ∅` is qualitatively representable iff `n = 1`. -/
theorem isQualitativelyRepresentable_empty_iff {n : ℕ} (hn : 1 ≤ n) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin n) ∅) ↔ n = 1 := by
  constructor
  · intro h
    exact (isFeeblyRepresentable_empty_iff hn).mp
      (isFeeblyRepresentable_of_isQualitativelyRepresentable h)
  · rintro rfl
    rw [isQualitativelyRepresentable_iff_coloring]
    exact ⟨Fin 2, constantColoring (Fin 2) (0 : Fin 1),
      strongColoring_empty_finTwo.isQualColoring⟩

/-- For `1 ≤ n`, `ChromaticAlg (Fin n) ∅` is strongly representable iff `n = 1`. -/
theorem isStronglyRepresentable_empty_iff {n : ℕ} (hn : 1 ≤ n) :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin n) ∅) ↔ n = 1 := by
  constructor
  · intro h
    exact (isFeeblyRepresentable_empty_iff hn).mp
      (isFeeblyRepresentable_of_isQualitativelyRepresentable
        (isQualitativelyRepresentable_of_isStronglyRepresentable h))
  · rintro rfl
    rw [isStronglyRepresentable_iff_coloring]
    exact ⟨Fin 2, constantColoring (Fin 2) (0 : Fin 1), strongColoring_empty_finTwo⟩

end EmptyAllowed

section SingletonOne

private lemma adjacent_eq_of_isFeeble_singleton_one {V : Type v} {C : Type u}
    {c : SimpleGraph.TopEdgeLabeling V C} (hc : IsFeebleColoring ({1} : Set ℕ) c)
    {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    c.get x y hxy = c.get x z hxz := by
  have h1 := ((isFeebleColoring_iff c).mp hc).2 x z y hxy hyz hxz
  simp only [Set.mem_singleton_iff, ncard_triple_eq_one] at h1
  exact h1.1.trans h1.2

/-- If `1 ≤ n` and `c` is a feeble `{1}`-coloring on `V`, then `n = 1`. -/
theorem card_eq_one_of_isFeebleColoring_singleton_one {n : ℕ} (hn : 1 ≤ n) {V : Type v}
    {c : SimpleGraph.TopEdgeLabeling V (Fin n)} (hc : IsFeebleColoring ({1} : Set ℕ) c) :
    n = 1 := by
  by_contra hne
  have hn2 : 1 < n := by omega
  have hsurj := (isSurjectiveColoring_iff c).mp ((isFeebleColoring_iff c).mp hc).1
  let c0 : Fin n := ⟨0, hn⟩
  let c1 : Fin n := ⟨1, hn2⟩
  have hc01 : c0 ≠ c1 := by intro h; have := congrArg Fin.val h; simp [c0, c1] at this
  obtain ⟨x, y, hxy, hget0⟩ := hsurj.2 c0
  obtain ⟨u, v, huv, hget1⟩ := hsurj.2 c1
  by_cases hux : u = x
  · subst hux
    by_cases hvy : v = y
    · subst hvy; exact hc01 (hget0.symm.trans hget1)
    · have heq := adjacent_eq_of_isFeeble_singleton_one hc hxy (Ne.symm hvy) huv
      exact hc01 ((hget0.symm.trans heq).trans hget1)
  · by_cases huy : u = y
    · subst huy
      by_cases hvx : v = x
      · subst hvx
        exact hc01 (by rw [← hget0, ← hget1, SimpleGraph.EdgeLabeling.get_comm])
      · have heq := adjacent_eq_of_isFeeble_singleton_one hc hxy.symm (Ne.symm hvx) huv
        rw [SimpleGraph.EdgeLabeling.get_comm] at heq
        exact hc01 ((hget0.symm.trans heq).trans hget1)
    · have hxu : x ≠ u := fun h ↦ hux h.symm
      have hyu : y ≠ u := fun h ↦ huy h.symm
      have hux_col : c.get u x hux = c0 := by
        have h1 := adjacent_eq_of_isFeeble_singleton_one hc hxy hyu hxu
        rw [SimpleGraph.EdgeLabeling.get_comm, ← h1, hget0]
      by_cases hvx : v = x
      · subst hvx; exact hc01 (hux_col.symm.trans hget1)
      · have heq := adjacent_eq_of_isFeeble_singleton_one hc huv hvx hux
        exact hc01 ((hux_col.symm.trans heq.symm).trans hget1)

/-- If `1 ≤ n` and `c` is a qualitative `{1}`-coloring on `V`, then `n = 1` and `V` has at least
three distinct points. -/
theorem three_le_card_of_isQualColoring_singleton_one {n : ℕ} (hn : 1 ≤ n) {V : Type v}
    {c : SimpleGraph.TopEdgeLabeling V (Fin n)} (hc : IsQualColoring ({1} : Set ℕ) c) :
    n = 1 ∧ ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have hn1 : n = 1 := card_eq_one_of_isFeebleColoring_singleton_one hn hc.isFeebleColoring
  have htri := ((isQualColoring_iff c).mp hc).2
  let c0 : Fin n := ⟨0, hn⟩
  have h1 : ({c0, c0, c0} : Set (Fin n)).ncard ∈ ({1} : Set ℕ) := by
    rw [Set.mem_singleton_iff, ncard_triple_eq_one]
    exact ⟨rfl, rfl⟩
  obtain ⟨x, y, z, hxz, hzy, hxy, -⟩ := (htri c0 c0 c0).mp h1
  exact ⟨hn1, x, y, z, hxy, hxz, hzy.symm⟩

/-- Constant `1`-coloring on any vertex type `V` with at least three distinct points is a strong
`{1}`-coloring. -/
theorem strongColoring_singleton_one_of_exists_three {V : Type v}
    (h3 : ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w) :
    IsStrongColoring ({1} : Set ℕ) (constantColoring V (0 : Fin 1)) := by
  obtain ⟨u, v, w, huv, huw, hvw⟩ := h3
  rw [isStrongColoring_iff, isSurjectiveColoring_iff]
  refine ⟨⟨⟨u⟩, fun a ↦ ⟨u, v, huv, by simp [Fin.eq_zero a]⟩⟩, fun _ _ _ _ _ _ ↦ by simp, ?_⟩
  intro a b d _ x y _ _
  have hex : ∃ z : V, x ≠ z ∧ z ≠ y := by
    by_cases hux : x = u
    · subst hux
      by_cases hvy : v = y
      · exact ⟨w, huw, hvy ▸ hvw.symm⟩
      · exact ⟨v, huv, hvy⟩
    · by_cases huy : u = y
      · subst huy
        by_cases hvx : x = v
        · exact ⟨w, hvx ▸ hvw, huw.symm⟩
        · exact ⟨v, hvx, huv.symm⟩
      · exact ⟨u, hux, huy⟩
  obtain ⟨z, hxz, hzy⟩ := hex
  exact ⟨z, hxz, hzy, by simp [Fin.eq_zero a], by simp [Fin.eq_zero b]⟩

/-- Qualitative `{1}`-coloring characterization (`1 ≤ n`): equivalently `n = 1` on a vertex type
with at least `3` distinct points. -/
theorem isQualColoring_singleton_one_iff {n : ℕ} (hn : 1 ≤ n) {V : Type v}
    {c : SimpleGraph.TopEdgeLabeling V (Fin n)} :
    IsQualColoring ({1} : Set ℕ) c ↔ n = 1 ∧ ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  constructor
  · exact three_le_card_of_isQualColoring_singleton_one hn
  · rintro ⟨rfl, h3⟩
    have hc : c = constantColoring V (0 : Fin 1) := by
      ext x y hxy; exact congrArg Fin.val (Subsingleton.elim _ _)
    rw [hc]
    exact (strongColoring_singleton_one_of_exists_three h3).isQualColoring

/-- Strong `{1}`-coloring characterization (`1 ≤ n`): equivalently `n = 1` on a vertex type with
at least `3` distinct points. -/
theorem isStrongColoring_singleton_one_iff {n : ℕ} (hn : 1 ≤ n) {V : Type v}
    {c : SimpleGraph.TopEdgeLabeling V (Fin n)} :
    IsStrongColoring ({1} : Set ℕ) c ↔ n = 1 ∧ ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z :=
  ⟨fun hs ↦ three_le_card_of_isQualColoring_singleton_one hn hs.isQualColoring,
   fun ⟨hn1, h3⟩ ↦ by
     subst hn1
     have hc : c = constantColoring V (0 : Fin 1) := by
       ext x y hxy; exact congrArg Fin.val (Subsingleton.elim _ _)
     rw [hc]
     exact strongColoring_singleton_one_of_exists_three h3⟩

/-- Constant `1`-coloring on `K_m` (`3 ≤ m`) is a strong `{1}`-coloring. -/
theorem strongColoring_singleton_one_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    IsStrongColoring ({1} : Set ℕ) (constantColoring (Fin m) (0 : Fin 1)) := by
  apply strongColoring_singleton_one_of_exists_three
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;>
    intro h <;> simp [Fin.ext_iff] at h

/-- For `1 ≤ n`, `ChromaticAlg (Fin n) {1}` is feebly representable iff `n = 1`. -/
theorem isFeeblyRepresentable_singleton_one_iff {n : ℕ} (hn : 1 ≤ n) :
    RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg (Fin n) {1}) ↔ n = 1 := by
  constructor
  · intro h
    rw [isFeeblyRepresentable_iff_coloring] at h
    obtain ⟨V, c, hc⟩ := h
    exact card_eq_one_of_isFeebleColoring_singleton_one hn hc
  · rintro rfl
    rw [isFeeblyRepresentable_iff_coloring]
    exact ⟨Fin 3, constantColoring (Fin 3) (0 : Fin 1),
      (strongColoring_singleton_one_of_three_le (le_refl 3)).isFeebleColoring⟩

/-- For `1 ≤ n`, `ChromaticAlg (Fin n) {1}` is qualitatively representable iff `n = 1`. -/
theorem isQualitativelyRepresentable_singleton_one_iff {n : ℕ} (hn : 1 ≤ n) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin n) {1}) ↔ n = 1 := by
  constructor
  · intro h
    exact (isFeeblyRepresentable_singleton_one_iff hn).mp
      (isFeeblyRepresentable_of_isQualitativelyRepresentable h)
  · rintro rfl
    rw [isQualitativelyRepresentable_iff_coloring]
    exact ⟨Fin 3, constantColoring (Fin 3) (0 : Fin 1),
      (strongColoring_singleton_one_of_three_le (le_refl 3)).isQualColoring⟩

/-- For `1 ≤ n`, `ChromaticAlg (Fin n) {1}` is strongly representable iff `n = 1`. -/
theorem isStronglyRepresentable_singleton_one_iff {n : ℕ} (hn : 1 ≤ n) :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin n) {1}) ↔ n = 1 := by
  constructor
  · intro h
    exact (isFeeblyRepresentable_singleton_one_iff hn).mp
      (isFeeblyRepresentable_of_isQualitativelyRepresentable
        (isQualitativelyRepresentable_of_isStronglyRepresentable h))
  · rintro rfl
    rw [isStronglyRepresentable_iff_coloring]
    exact ⟨Fin 3, constantColoring (Fin 3) (0 : Fin 1),
      strongColoring_singleton_one_of_three_le (le_refl 3)⟩

end SingletonOne

section OneTwo

/-- 0-based edge `n`-coloring (`n ≥ 1`) of the complete graph on `Finset ℤ` assigning to
distinct `X ≠ Y` the least element of their symmetric difference `X ∆ Y` modulo `n`. -/
def symmDiffMinColor (n : ℕ) [NeZero n] :
    SimpleGraph.TopEdgeLabeling (Finset ℤ) (Fin n) :=
  SimpleGraph.EdgeLabeling.mk
    (fun X Y hXY ↦
      ⟨((symmDiff X Y).min' (Finset.symmDiff_nonempty.mpr hXY)).natMod n,
        Int.natMod_lt (NeZero.ne n)⟩)
    (fun X Y hXY ↦ by
      have hmin : (symmDiff Y X).min' (Finset.symmDiff_nonempty.mpr hXY.symm) =
          (symmDiff X Y).min' (Finset.symmDiff_nonempty.mpr hXY) := by
        refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.min'_le _ _ ?_)
        · rw [symmDiff_comm]; exact Finset.min'_mem _ _
        · rw [symmDiff_comm]; exact Finset.min'_mem _ _
      exact Fin.ext (congrArg (fun d : ℤ ↦ d.natMod n) hmin))

/-- Evaluation of `symmDiffMinColor` on distinct finite sets `X ≠ Y`. -/
@[simp] lemma symmDiffMinColor_get (n : ℕ) [NeZero n] {X Y : Finset ℤ} (hXY : X ≠ Y) :
    (symmDiffMinColor n).get X Y hXY =
      ⟨((symmDiff X Y).min' (Finset.symmDiff_nonempty.mpr hXY)).natMod n,
        Int.natMod_lt (NeZero.ne n)⟩ := by
  unfold symmDiffMinColor
  exact SimpleGraph.EdgeLabeling.get_mk _ _ X Y hXY

private lemma mem_symmDiff_or_of_mem_symmDiff {a : ℤ} {X Y Z : Finset ℤ}
    (ha : a ∈ symmDiff X Z) : a ∈ symmDiff Z Y ∨ a ∈ symmDiff X Y := by
  by_cases haY : a ∈ Y <;> simp only [Finset.mem_symmDiff] at ha ⊢ <;> tauto

private lemma symmDiff_min_eq_pair {X Y Z : Finset ℤ}
    (hXZ : X ≠ Z) (hZY : Z ≠ Y) (hXY : X ≠ Y) :
    let dXZ := (symmDiff X Z).min' (Finset.symmDiff_nonempty.mpr hXZ)
    let dZY := (symmDiff Z Y).min' (Finset.symmDiff_nonempty.mpr hZY)
    let dXY := (symmDiff X Y).min' (Finset.symmDiff_nonempty.mpr hXY)
    dXZ = dZY ∨ dXZ = dXY ∨ dZY = dXY := by
  intro dXZ dZY dXY
  have h1 : dXZ ∈ symmDiff X Z := Finset.min'_mem _ _
  have h2 : dZY ∈ symmDiff Z Y := Finset.min'_mem _ _
  have h3 : dXY ∈ symmDiff X Y := Finset.min'_mem _ _
  rcases le_total dXZ dZY with hxz_zy | hzy_xz
  · rcases le_total dXZ dXY with hxz_xy | hxy_xz
    · rcases mem_symmDiff_or_of_mem_symmDiff (Y := Y) h1 with hmem | hmem
      · exact Or.inl (le_antisymm hxz_zy (Finset.min'_le _ _ hmem))
      · exact Or.inr (Or.inl (le_antisymm hxz_xy (Finset.min'_le _ _ hmem)))
    · have h3' : dXY ∈ symmDiff Y X := by rwa [symmDiff_comm]
      rcases mem_symmDiff_or_of_mem_symmDiff (Y := Z) h3' with hmem | hmem
      · exact Or.inr (Or.inl (le_antisymm (Finset.min'_le _ _ hmem) hxy_xz))
      · rw [symmDiff_comm] at hmem
        exact Or.inr (Or.inr (le_antisymm (Finset.min'_le _ _ hmem) (hxy_xz.trans hxz_zy)))
  · rcases le_total dZY dXY with hzy_xy | hxy_zy
    · have h2' : dZY ∈ symmDiff Y Z := by rwa [symmDiff_comm]
      rcases mem_symmDiff_or_of_mem_symmDiff (Y := X) h2' with hmem | hmem
      · rw [symmDiff_comm] at hmem
        exact Or.inl (le_antisymm (Finset.min'_le _ _ hmem) hzy_xz)
      · rw [symmDiff_comm] at hmem
        exact Or.inr (Or.inr (le_antisymm hzy_xy (Finset.min'_le _ _ hmem)))
    · have h3' : dXY ∈ symmDiff Y X := by rwa [symmDiff_comm]
      rcases mem_symmDiff_or_of_mem_symmDiff (Y := Z) h3' with hmem | hmem
      · exact Or.inr (Or.inl (le_antisymm (Finset.min'_le _ _ hmem) (hxy_zy.trans hzy_xz)))
      · rw [symmDiff_comm] at hmem
        exact Or.inr (Or.inr (le_antisymm (Finset.min'_le _ _ hmem) hxy_zy))

private lemma natMod_mul_add {n : ℕ} (q : ℤ) (r : Fin n) :
    (q * (n : ℤ) + (r.val : ℤ)).natMod n = r.val := by
  have hr : (0 : ℤ) ≤ r.val ∧ (r.val : ℤ) < n := by have := r.isLt; omega
  rw [Int.natMod, Int.mul_add_emod_self_right, Int.emod_eq_of_lt hr.1 hr.2, Int.toNat_natCast]

private lemma exists_gt_natMod_eq (n : ℕ) [NeZero n] (B : ℤ) (r : Fin n) :
    ∃ k : ℤ, B < k ∧ k.natMod n = r.val := by
  refine ⟨(max B 0 + 1) * (n : ℤ) + (r.val : ℤ), ?_, natMod_mul_add _ r⟩
  have hn : (1 : ℤ) ≤ n := by have := NeZero.pos n; omega
  have hmul : 1 * (max B 0 + 1) ≤ (n : ℤ) * (max B 0 + 1) :=
    Int.mul_le_mul_of_nonneg_right hn (by omega)
  have hmul' : max B 0 + 1 ≤ (max B 0 + 1) * (n : ℤ) := by
    rw [Int.mul_comm]; simpa using hmul
  omega

private lemma exists_lt_natMod_eq (n : ℕ) [NeZero n] (B : ℤ) (r : Fin n) :
    ∃ k : ℤ, k < B ∧ k.natMod n = r.val := by
  refine ⟨(min B 0 - 2) * (n : ℤ) + (r.val : ℤ), ?_, natMod_mul_add _ r⟩
  have hn : (1 : ℤ) ≤ n := by have := NeZero.pos n; omega
  have hr : (r.val : ℤ) < n := by have := r.isLt; omega
  have h1 : (1 - min B 0) * 1 ≤ (1 - min B 0) * (n : ℤ) :=
    Int.mul_le_mul_of_nonneg_left hn (by omega)
  have h2 : (1 - min B 0) * (n : ℤ) = -((min B 0 - 1) * (n : ℤ)) := by
    rw [← Int.neg_mul]; congr 1; omega
  have hstep : (min B 0 - 2) * (n : ℤ) + (n : ℤ) = (min B 0 - 1) * (n : ℤ) := by
    rw [show (min B 0 - 1) * (n : ℤ) = ((min B 0 - 2) + 1) * (n : ℤ) by congr 1; omega,
      Int.add_mul, Int.one_mul]
  omega

private lemma symmDiff_insert_self {X : Finset ℤ} {k : ℤ} (hk : k ∉ X) :
    symmDiff X (insert k X) = {k} := by
  ext t
  by_cases htk : t = k
  · simp [htk, hk, Finset.mem_symmDiff]
  · simp [htk, Finset.mem_symmDiff]

private lemma symmDiff_insert_left {X Y : Finset ℤ} {k : ℤ} (hkX : k ∉ X) (hkY : k ∉ Y) :
    symmDiff (insert k X) Y = insert k (symmDiff X Y) := by
  ext t
  by_cases htk : t = k
  · simp [htk, hkX, hkY, Finset.mem_symmDiff]
  · simp [htk, Finset.mem_symmDiff]

private lemma symmDiff_insert_right {X Y : Finset ℤ} {k : ℤ} (hkX : k ∉ X) (hkY : k ∉ Y) :
    symmDiff X (insert k Y) = insert k (symmDiff X Y) := by
  ext t
  by_cases htk : t = k
  · simp [htk, hkX, hkY, Finset.mem_symmDiff]
  · simp [htk, Finset.mem_symmDiff]

private lemma fin_natMod_congr {n : ℕ} [NeZero n] {a b : ℤ} (h : a = b) :
    (⟨a.natMod n, Int.natMod_lt (NeZero.ne n)⟩ : Fin n) =
      ⟨b.natMod n, Int.natMod_lt (NeZero.ne n)⟩ := by
  subst h; rfl

/-- For every `n ≥ 1`, `symmDiffMinColor n` is a strong `{1, 2}`-coloring on `Finset ℤ`. -/
theorem isStrongColoring_symmDiffMinColor (n : ℕ) [NeZero n] :
    IsStrongColoring ({1, 2} : Set ℕ) (symmDiffMinColor n) := by
  rw [isStrongColoring_iff, isSurjectiveColoring_iff]
  refine ⟨⟨⟨∅⟩, fun a ↦ ⟨∅, {(a.val : ℤ)}, Finset.empty_ne_singleton _, ?_⟩⟩, ?_, ?_⟩
  · have hsd : symmDiff (∅ : Finset ℤ) {(a.val : ℤ)} = {(a.val : ℤ)} := by
      ext t; simp [Finset.mem_symmDiff]
    rw [symmDiffMinColor_get]
    apply Fin.ext
    have hlt : (a.val : ℤ) < n := by have := a.isLt; omega
    simp [hsd, Int.natMod, Int.emod_eq_of_lt (Int.natCast_nonneg a.val) hlt]
  · intro X Y Z hXZ hZY hXY
    rw [ncard_triple_le_two_iff]
    simp only [symmDiffMinColor_get]
    rcases symmDiff_min_eq_pair hXZ hZY hXY with h | h | h
    · exact Or.inl (fin_natMod_congr h)
    · exact Or.inr (Or.inl (fin_natMod_congr h))
    · exact Or.inr (Or.inr (fin_natMod_congr h))
  · intro a b d hS X Y hXY hd
    rw [ncard_triple_le_two_iff] at hS
    have hsdNE : (symmDiff X Y).Nonempty := Finset.symmDiff_nonempty.mpr hXY
    have huNE : (X ∪ Y).Nonempty := hsdNE.mono Finset.symmDiff_subset_union
    set m := (symmDiff X Y).min' hsdNE
    have hm_union : m ∈ X ∪ Y := Finset.symmDiff_subset_union (Finset.min'_mem _ hsdNE)
    have hm_color : (⟨m.natMod n, Int.natMod_lt (NeZero.ne n)⟩ : Fin n) = d := by
      rw [← hd, symmDiffMinColor_get]
    rcases hS with rfl | rfl | rfl
    · obtain ⟨k, hk_lt, hk_mod⟩ := exists_lt_natMod_eq n ((X ∪ Y).min' huNE) a
      have hk_not_union : k ∉ X ∪ Y := fun hk ↦
        not_le_of_gt hk_lt (Finset.min'_le _ _ hk)
      have hkX : k ∉ X := fun hk ↦ hk_not_union (Finset.mem_union_left _ hk)
      have hkY : k ∉ Y := fun hk ↦ hk_not_union (Finset.mem_union_right _ hk)
      have hk_lt_m : k < m := lt_of_lt_of_le hk_lt (Finset.min'_le _ _ hm_union)
      let Z := insert k X
      have hXZ : X ≠ Z := fun h ↦ hkX (h ▸ Finset.mem_insert_self k X)
      have hZY : Z ≠ Y := fun h ↦ hkY (h ▸ Finset.mem_insert_self k X)
      have hsd1 : symmDiff X Z = {k} := symmDiff_insert_self hkX
      have hsd2 : symmDiff Z Y = insert k (symmDiff X Y) := symmDiff_insert_left hkX hkY
      refine ⟨Z, hXZ, hZY, ?_, ?_⟩
      · rw [symmDiffMinColor_get]
        apply Fin.ext
        simp [hsd1, hk_mod]
      · rw [symmDiffMinColor_get]
        have hmin : (symmDiff Z Y).min' (Finset.symmDiff_nonempty.mpr hZY) = k := by
          simp only [hsd2, Finset.min'_insert k (symmDiff X Y) hsdNE]
          exact min_eq_left hk_lt_m.le
        apply Fin.ext
        simp [hmin, hk_mod]
    · obtain ⟨k, hk_gt, hk_mod⟩ := exists_gt_natMod_eq n ((X ∪ Y).max' huNE) b
      have hk_not_union : k ∉ X ∪ Y := fun hk ↦
        not_le_of_gt hk_gt (Finset.le_max' _ _ hk)
      have hkX : k ∉ X := fun hk ↦ hk_not_union (Finset.mem_union_left _ hk)
      have hkY : k ∉ Y := fun hk ↦ hk_not_union (Finset.mem_union_right _ hk)
      have hm_lt_k : m < k := lt_of_le_of_lt (Finset.le_max' _ _ hm_union) hk_gt
      let Z := insert k Y
      have hXZ : X ≠ Z := fun h ↦ hkX (h.symm ▸ Finset.mem_insert_self k Y)
      have hZY : Z ≠ Y := fun h ↦ hkY (h ▸ Finset.mem_insert_self k Y)
      have hsd1 : symmDiff X Z = insert k (symmDiff X Y) := symmDiff_insert_right hkX hkY
      have hsd2 : symmDiff Z Y = {k} := by
        rw [symmDiff_comm]; exact symmDiff_insert_self hkY
      refine ⟨Z, hXZ, hZY, ?_, ?_⟩
      · rw [symmDiffMinColor_get]
        have hmin : (symmDiff X Z).min' (Finset.symmDiff_nonempty.mpr hXZ) = m := by
          simp only [hsd1, Finset.min'_insert k (symmDiff X Y) hsdNE]
          exact min_eq_right hm_lt_k.le
        simpa [hmin] using hm_color
      · rw [symmDiffMinColor_get]
        apply Fin.ext
        simp [hsd2, hk_mod]
    · obtain ⟨k, hk_gt, hk_mod⟩ := exists_gt_natMod_eq n ((X ∪ Y).max' huNE) a
      have hk_not_union : k ∉ X ∪ Y := fun hk ↦
        not_le_of_gt hk_gt (Finset.le_max' _ _ hk)
      have hkX : k ∉ X := fun hk ↦ hk_not_union (Finset.mem_union_left _ hk)
      have hkY : k ∉ Y := fun hk ↦ hk_not_union (Finset.mem_union_right _ hk)
      have hm_lt_k : m < k := lt_of_le_of_lt (Finset.le_max' _ _ hm_union) hk_gt
      let Z := insert k X
      have hXZ : X ≠ Z := fun h ↦ hkX (h ▸ Finset.mem_insert_self k X)
      have hZY : Z ≠ Y := fun h ↦ hkY (h ▸ Finset.mem_insert_self k X)
      have hsd1 : symmDiff X Z = {k} := symmDiff_insert_self hkX
      have hsd2 : symmDiff Z Y = insert k (symmDiff X Y) := symmDiff_insert_left hkX hkY
      refine ⟨Z, hXZ, hZY, ?_, ?_⟩
      · rw [symmDiffMinColor_get]
        apply Fin.ext
        simp [hsd1, hk_mod]
      · rw [symmDiffMinColor_get]
        have hmin : (symmDiff Z Y).min' (Finset.symmDiff_nonempty.mpr hZY) = m := by
          simp only [hsd2, Finset.min'_insert k (symmDiff X Y) hsdNE]
          exact min_eq_right hm_lt_k.le
        simpa [hmin] using hm_color

/-- For every `n : ℕ`, `ChromaticAlg (Fin n) {1, 2}` is strongly representable. -/
theorem isStronglyRepresentable_one_two (n : ℕ) :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin n) {1, 2}) := by
  rcases n with _ | m
  · exact isStronglyRepresentable_zero {1, 2}
  · rw [isStronglyRepresentable_iff_coloring]
    exact ⟨Finset ℤ, symmDiffMinColor (m + 1), isStrongColoring_symmDiffMinColor (m + 1)⟩

/-- For every `n : ℕ`, `ChromaticAlg (Fin n) {1, 2}` is qualitatively representable. -/
theorem isQualitativelyRepresentable_one_two (n : ℕ) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin n) {1, 2}) :=
  isQualitativelyRepresentable_of_isStronglyRepresentable (isStronglyRepresentable_one_two n)

/-- For every `n : ℕ`, `ChromaticAlg (Fin n) {1, 2}` is feebly representable. -/
theorem isFeeblyRepresentable_one_two (n : ℕ) :
    RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg (Fin n) {1, 2}) :=
  isFeeblyRepresentable_of_isQualitativelyRepresentable (isQualitativelyRepresentable_one_two n)

private lemma natCard_isAtom_chromaticAlg (C : Type u) (S : Set ℕ) :
    Nat.card {a : ChromaticAlg C S // IsAtom a} = Nat.card (ChromaticAtom C) := by
  let f : ChromaticAtom C → {a : ChromaticAlg C S // IsAtom a} := fun c ↦
    ⟨RelationAlgebra.ComplexAlgebra.singleton (chromaticAtomStructure C S) c,
      RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mpr ⟨c, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun a ↦ ?_⟩
    · have hc₁ : c₁ ∈ (f c₁).1 := RelationAlgebra.ComplexAlgebra.mem_singleton.mpr rfl
      rw [congrArg Subtype.val h] at hc₁
      exact RelationAlgebra.ComplexAlgebra.mem_singleton.mp hc₁
    · obtain ⟨c, hc⟩ := RelationAlgebra.ComplexAlgebra.isAtom_iff_eq_singleton.mp a.2
      exact ⟨c, Subtype.ext hc.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

/-- Every `ChromaticAlg (Fin n) {1, 2}` admits a finite qualitative representation of base size
at most `3 * (n + 1) ^ 3`. -/
theorem exists_finite_qualRep_one_two (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (φ : ChromaticAlg (Fin n) {1, 2} → SetRel V V),
      RelationAlgebra.IsQualRep φ ∧ Fintype.card V ≤ 3 * (n + 1) ^ 3 := by
  have _ : Finite (ChromaticAlg (Fin n) {1, 2}) :=
    Finite.of_injective (fun X : ChromaticAlg (Fin n) {1, 2} ↦ X.carrier)
      (fun _ _ h ↦ RelationAlgebra.ComplexAlgebra.ext h)
  obtain ⟨V, instF, φ, hφ, hcard⟩ :=
    RelationAlgebra.exists_finite_qualRep_card_le
      ((RelationAlgebra.isQualitativelyRepresentable_iff).mp
        (isQualitativelyRepresentable_one_two n))
  rw [natCard_isAtom_chromaticAlg, natCard_chromaticAtom_fin] at hcard
  exact ⟨V, instF, φ, hφ, hcard⟩

end OneTwo

section OneTwoThree

private def triEdgeColor {n : ℕ} [NeZero n] (t : Fin n × Fin n × Fin n)
    (i j : Fin 3) : Fin n :=
  match i.1, j.1 with
  | 0, 1 => t.1
  | 1, 0 => t.1
  | 1, 2 => t.2.1
  | 2, 1 => t.2.1
  | 0, 2 => t.2.2
  | 2, 0 => t.2.2
  | _, _ => 0

private lemma triEdgeColor_symm {n : ℕ} [NeZero n] (t : Fin n × Fin n × Fin n) (i j : Fin 3) :
    triEdgeColor t j i = triEdgeColor t i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Edge `n`-coloring (`n ≥ 1`) on the disjoint union of all possible triangles
`(Fin n × Fin n × Fin n) × Fin 3`, realizing `(0, 1) ↦ a`, `(1, 2) ↦ b`, `(0, 2) ↦ d` on
triangle `(a, b, d)` and coloring all cross-triangle edges with `0`. -/
def disjointTrianglesColoring (n : ℕ) [NeZero n] :
    SimpleGraph.TopEdgeLabeling ((Fin n × Fin n × Fin n) × Fin 3) (Fin n) :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v _ ↦ if u.1 = v.1 then triEdgeColor u.1 u.2 v.2 else 0)
    (fun u v _ ↦ by
      by_cases h : u.1 = v.1
      · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h.symm)),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h)), h, triEdgeColor_symm]
      · rw [ite_eq_right_iff.mpr (fun hn ↦ False.elim (h hn.symm)),
          ite_eq_right_iff.mpr (fun hn ↦ False.elim (h hn))])

/-- Edge `(0, 1)` inside triangle `t` has color `t.1`. -/
@[simp] lemma disjointTrianglesColoring_get_zero_one (n : ℕ) [NeZero n]
    (t : Fin n × Fin n × Fin n) (h : (t, (0 : Fin 3)) ≠ (t, (1 : Fin 3))) :
    (disjointTrianglesColoring n).get (t, 0) (t, 1) h = t.1 := by
  unfold disjointTrianglesColoring
  rw [SimpleGraph.EdgeLabeling.get_mk]
  simp [triEdgeColor]

/-- Edge `(1, 2)` inside triangle `t` has color `t.2.1`. -/
@[simp] lemma disjointTrianglesColoring_get_one_two (n : ℕ) [NeZero n]
    (t : Fin n × Fin n × Fin n) (h : (t, (1 : Fin 3)) ≠ (t, (2 : Fin 3))) :
    (disjointTrianglesColoring n).get (t, 1) (t, 2) h = t.2.1 := by
  unfold disjointTrianglesColoring
  rw [SimpleGraph.EdgeLabeling.get_mk]
  simp [triEdgeColor]

/-- Edge `(0, 2)` inside triangle `t` has color `t.2.2`. -/
@[simp] lemma disjointTrianglesColoring_get_zero_two (n : ℕ) [NeZero n]
    (t : Fin n × Fin n × Fin n) (h : (t, (0 : Fin 3)) ≠ (t, (2 : Fin 3))) :
    (disjointTrianglesColoring n).get (t, 0) (t, 2) h = t.2.2 := by
  unfold disjointTrianglesColoring
  rw [SimpleGraph.EdgeLabeling.get_mk]
  simp [triEdgeColor]

/-- Edge `(2, 1)` inside triangle `t` has color `t.2.1`. -/
@[simp] lemma disjointTrianglesColoring_get_two_one (n : ℕ) [NeZero n]
    (t : Fin n × Fin n × Fin n) (h : (t, (2 : Fin 3)) ≠ (t, (1 : Fin 3))) :
    (disjointTrianglesColoring n).get (t, 2) (t, 1) h = t.2.1 := by
  rw [SimpleGraph.EdgeLabeling.get_comm]
  exact disjointTrianglesColoring_get_one_two n t h.symm

/-- Cross-triangle edges in `disjointTrianglesColoring` receive color `0`. -/
@[simp] lemma disjointTrianglesColoring_get_of_ne (n : ℕ) [NeZero n]
    {u v : (Fin n × Fin n × Fin n) × Fin 3} (hne : u.1 ≠ v.1) (huv : u ≠ v) :
    (disjointTrianglesColoring n).get u v huv = 0 := by
  unfold disjointTrianglesColoring
  rw [SimpleGraph.EdgeLabeling.get_mk]
  simp [hne]

/-- For every `n ≥ 1`, `disjointTrianglesColoring n` is a qualitative `{1, 2, 3}`-coloring. -/
theorem isQualColoring_disjointTrianglesColoring (n : ℕ) [NeZero n] :
    IsQualColoring ({1, 2, 3} : Set ℕ) (disjointTrianglesColoring n) := by
  rw [isQualColoring_iff, isSurjectiveColoring_iff]
  refine ⟨⟨⟨((0, 0, 0), 0)⟩, fun a ↦ ⟨((a, 0, 0), 0), ((a, 0, 0), 1), by simp, ?_⟩⟩,
    fun a b d ↦ ⟨fun _ ↦ ?_, fun _ ↦ ncard_triple_mem_123 a b d⟩⟩
  · exact disjointTrianglesColoring_get_zero_one n (a, 0, 0) (by simp)
  · refine ⟨((a, b, d), 0), ((a, b, d), 2), ((a, b, d), 1), by simp, by simp, by simp,
      ?_, ?_, ?_⟩
    · exact disjointTrianglesColoring_get_zero_one n (a, b, d) (by simp)
    · exact disjointTrianglesColoring_get_two_one n (a, b, d) (by simp)
    · exact disjointTrianglesColoring_get_zero_two n (a, b, d) (by simp)

/-- For every `n : ℕ`, `ChromaticAlg (Fin n) {1, 2, 3}` is qualitatively representable. -/
theorem isQualitativelyRepresentable_one_two_three (n : ℕ) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin n) {1, 2, 3}) := by
  rw [isQualitativelyRepresentable_iff_coloring]
  rcases n with _ | m
  · exact ⟨Unit, emptyColoring Unit (Fin 0),
      (isStrongColoring_emptyColoring Unit (Fin 0) {1, 2, 3}).isQualColoring⟩
  · exact ⟨(Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) × Fin 3,
      disjointTrianglesColoring (m + 1), isQualColoring_disjointTrianglesColoring (m + 1)⟩

/-- For every `n : ℕ`, `ChromaticAlg (Fin n) {1, 2, 3}` is feebly representable. -/
theorem isFeeblyRepresentable_one_two_three (n : ℕ) :
    RelationAlgebra.IsFeeblyRepresentable (ChromaticAlg (Fin n) {1, 2, 3}) :=
  isFeeblyRepresentable_of_isQualitativelyRepresentable
    (isQualitativelyRepresentable_one_two_three n)

/-- Explicit finite qualitative representation witness for `ChromaticAlg (Fin n) {1, 2, 3}` with
base cardinality `max 1 (3 * n ^ 3)` (`1` when `n = 0`, `3 * n ^ 3` when `n ≥ 1`). -/
theorem exists_finite_qualRep_one_two_three (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (φ : ChromaticAlg (Fin n) {1, 2, 3} → SetRel V V),
      RelationAlgebra.IsQualRep φ ∧ Fintype.card V ≤ max 1 (3 * n ^ 3) := by
  rcases n with _ | m
  · refine ⟨Unit, inferInstance, coloringRep (emptyColoring Unit (Fin 0)), ?_, by simp⟩
    exact (coloringRep_isQualRep_iff (S := {1, 2, 3}) _).mpr
      (isStrongColoring_emptyColoring Unit (Fin 0) {1, 2, 3}).isQualColoring
  · refine ⟨(Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) × Fin 3, inferInstance,
      coloringRep (disjointTrianglesColoring (m + 1)), ?_, ?_⟩
    · exact (coloringRep_isQualRep_iff (S := {1, 2, 3}) _).mpr
        (isQualColoring_disjointTrianglesColoring (m + 1))
    · simp [Fintype.card_prod, pow_succ, mul_comm, mul_assoc]

/-- Constant `1`-coloring on `Fin 3` (`K_3`) is a strong `{1, 2, 3}`-coloring for `n = 1`. -/
theorem isStrongColoring_one_two_three_finThree :
    IsStrongColoring ({1, 2, 3} : Set ℕ) (constantColoring (Fin 3) (0 : Fin 1)) := by
  rw [isStrongColoring_iff]
  refine ⟨(isSurjectiveColoring_iff _).mpr ⟨⟨0⟩, fun a ↦ ⟨0, 1, by decide, ?_⟩⟩, ?_, ?_⟩
  · simp [Fin.eq_zero a]
  · intro x y z hxz hzy hxy; simp
  · intro a b d _ x y hxy _
    have := x.isLt; have := y.isLt; have : x.val ≠ y.val := fun h ↦ hxy (Fin.ext h)
    let z : Fin 3 := ⟨if x.val ≠ 0 ∧ y.val ≠ 0 then 0 else
      if x.val ≠ 1 ∧ y.val ≠ 1 then 1 else 2, by split_ifs <;> decide⟩
    refine ⟨z, fun h ↦ ?_, fun h ↦ ?_, by simp [Fin.eq_zero a], by simp [Fin.eq_zero b]⟩ <;>
      · have hv := congrArg Fin.val h; dsimp [z] at hv; split_ifs at hv <;> omega

private abbrev OrderedEdge (m : ℕ) : Type := {p : Fin m × Fin m // p.1 < p.2}

private def mkEdge {m : ℕ} (x y : Fin m) (h : x ≠ y) : OrderedEdge m :=
  if hlt : x < y then ⟨(x, y), hlt⟩
  else ⟨(y, x), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

private lemma mkEdge_symm {m : ℕ} (x y : Fin m) (h : x ≠ y) :
    mkEdge y x h.symm = mkEdge x y h := by
  dsimp [mkEdge]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · simp [hlt, not_lt_of_gt hlt]
  · exact False.elim (h rfl)
  · simp [hgt, not_lt_of_gt hgt]

private lemma mkEdge_eq_iff {m : ℕ} {x₁ y₁ x₂ y₂ : Fin m} (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) :
    mkEdge x₁ y₁ h₁ = mkEdge x₂ y₂ h₂ ↔ (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
  dsimp [mkEdge]
  split_ifs with hlt₁ hlt₂ hlt₂ <;>
    simp only [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff] at * <;> omega

private abbrev ThirdVertex {m : ℕ} (x y : Fin m) : Type := {z : Fin m // z ≠ x ∧ z ≠ y}

private def edgePair {m : ℕ} {x y : Fin m} (_ : x ≠ y) :
    ThirdVertex x y × Bool → OrderedEdge m
  | (z, false) => mkEdge x z.1 z.2.1.symm
  | (z, true) => mkEdge z.1 y z.2.2

private lemma edgePair_injective {m : ℕ} {x y : Fin m} (hxy : x ≠ y) :
    Function.Injective (edgePair hxy) := by
  rintro ⟨z₁, b₁⟩ ⟨z₂, b₂⟩ heq
  cases b₁ <;> cases b₂ <;> dsimp [edgePair] at heq <;> rw [mkEdge_eq_iff] at heq
  · rcases heq with ⟨_, hz⟩ | ⟨hxz₂, _⟩
    · exact Prod.ext (Subtype.ext hz) rfl
    · exact False.elim (z₂.2.1 hxz₂.symm)
  · rcases heq with ⟨_, hzy⟩ | ⟨hxy', _⟩
    · exact False.elim (z₁.2.2 hzy)
    · exact False.elim (hxy hxy')
  · rcases heq with ⟨hzx, _⟩ | ⟨_, hxy'⟩
    · exact False.elim (z₁.2.1 hzx)
    · exact False.elim (hxy hxy'.symm)
  · rcases heq with ⟨hz, _⟩ | ⟨hzy, _⟩
    · exact Prod.ext (Subtype.ext hz) rfl
    · exact False.elim (z₁.2.2 hzy)

private lemma counting_ineq_one_two_three {n : ℕ} (hn : 2 ≤ n) :
    let N := n * n
    let m := 12 * N ^ 4 + 10
    m * m * N * (N - 1) ^ (m - 2) < N ^ (m - 2) := by
  intro N m
  have hN4 : 4 ≤ N := by dsimp [N]; nlinarith
  set t := m - 2
  have hm_eq : t = 12 * N ^ 4 + 8 := by dsimp [t, m]; omega
  have ht3 : 3 ≤ t := by omega
  have hsum : (N - 1 + 1) ^ t =
      ∑ k ∈ Finset.range (t + 1), (N - 1) ^ k * 1 ^ (t - k) * t.choose k :=
    add_pow (N - 1) 1 t
  have hterm : (N - 1) ^ (t - 3) * t.choose (t - 3) ≤ N ^ t := by
    rw [show N = N - 1 + 1 by omega, hsum]
    simpa [one_pow, mul_one] using
      Finset.single_le_sum (f := fun k ↦ (N - 1) ^ k * 1 ^ (t - k) * t.choose k)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : t - 3 < t + 1))
  rw [Nat.choose_symm ht3] at hterm
  have hdesc : 6 * t.choose 3 = (t - 2) * ((t - 1) * t) := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose t 3
    have hfact : Nat.factorial 3 = 6 := by decide
    have hdf : t.descFactorial 3 = (t - 2) * ((t - 1) * t) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [hd, hfact] at hdf
    exact hdf
  have hm_le : m ≤ 13 * N ^ 4 := by
    have hpow4 : 10 ≤ N ^ 4 := by
      calc 10 ≤ 4 * 4 * (4 * 4) := by decide
        _ ≤ N * N * (N * N) :=
            Nat.mul_le_mul (Nat.mul_le_mul hN4 hN4) (Nat.mul_le_mul hN4 hN4)
        _ = N ^ 4 := by ring
    dsimp [m]; omega
  have hlt_mul : 6 * (m * m * N * (N - 1) ^ 3) < (t - 2) * ((t - 1) * t) := by
    have h1 : m * m * N * (N - 1) ^ 3 ≤ (13 * N ^ 4) * (13 * N ^ 4) * N ^ 4 := by
      have hNm : N - 1 ≤ N := Nat.sub_le N 1
      have hN3 : N * (N - 1) ^ 3 ≤ N ^ 4 := by
        calc N * (N - 1) ^ 3 ≤ N * N ^ 3 := Nat.mul_le_mul_left N (Nat.pow_le_pow_left hNm 3)
          _ = N ^ 4 := by ring
      calc m * m * N * (N - 1) ^ 3 = m * m * (N * (N - 1) ^ 3) := by ring
        _ ≤ (13 * N ^ 4) * (13 * N ^ 4) * N ^ 4 :=
            Nat.mul_le_mul (Nat.mul_le_mul hm_le hm_le) hN3
    have h2 : 12 * N ^ 4 ≤ t - 2 := by omega
    have h3 : (12 * N ^ 4) * ((12 * N ^ 4) * (12 * N ^ 4)) ≤ (t - 2) * ((t - 1) * t) :=
      Nat.mul_le_mul h2 (Nat.mul_le_mul (by omega) (by omega))
    have h1' : 6 * (m * m * N * (N - 1) ^ 3) ≤ 1014 * N ^ 12 := by
      calc 6 * (m * m * N * (N - 1) ^ 3)
          ≤ 6 * ((13 * N ^ 4) * (13 * N ^ 4) * N ^ 4) := Nat.mul_le_mul_left 6 h1
        _ = 1014 * N ^ 12 := by ring
    have h3' : 1728 * N ^ 12 ≤ (t - 2) * ((t - 1) * t) := by
      calc 1728 * N ^ 12 = (12 * N ^ 4) * ((12 * N ^ 4) * (12 * N ^ 4)) := by ring
        _ ≤ (t - 2) * ((t - 1) * t) := h3
    have hN12 : 1 ≤ N ^ 12 := Nat.one_le_pow 12 N (by omega)
    omega
  have hlt_choose : m * m * N * (N - 1) ^ 3 < t.choose 3 := by omega
  have hpow_pos : 0 < (N - 1) ^ (t - 3) := pow_pos (by omega) _
  calc m * m * N * (N - 1) ^ t
      = m * m * N * ((N - 1) ^ 3 * (N - 1) ^ (t - 3)) := by
          rw [← pow_add, show 3 + (t - 3) = t by omega]
    _ = (m * m * N * (N - 1) ^ 3) * (N - 1) ^ (t - 3) := by ring
    _ < t.choose 3 * (N - 1) ^ (t - 3) := Nat.mul_lt_mul_of_pos_right hlt_choose hpow_pos
    _ = (N - 1) ^ (t - 3) * t.choose 3 := mul_comm _ _
    _ ≤ N ^ t := hterm

private lemma exists_strongColoring_of_counting_ineq (n m : ℕ) (hn : 2 ≤ n) (hm2 : 2 ≤ m)
    (hineq : m * m * (n * n) * (n * n - 1) ^ (m - 2) < (n * n) ^ (m - 2)) :
    ∃ (V : Type) (_ : Fintype V) (c : SimpleGraph.TopEdgeLabeling V (Fin n)),
      IsStrongColoring ({1, 2, 3} : Set ℕ) c := by
  classical
  let N := n * n
  let badPair (x y : Fin m) (hxy : x ≠ y) (a b : Fin n) :
      Finset (OrderedEdge m → Fin n) :=
    Finset.univ.filter fun f ↦
      ∀ z : ThirdVertex x y, ¬ (f (edgePair hxy (z, false)) = a ∧ f (edgePair hxy (z, true)) = b)
  let K := Fintype.card (OrderedEdge m) - 2 * (m - 2)
  have hbadPair_le : ∀ (x y : Fin m) (hxy : x ≠ y) (a b : Fin n),
      (badPair x y hxy a b).card ≤ (N - 1) ^ (m - 2) * n ^ K ∧
        2 * (m - 2) ≤ Fintype.card (OrderedEdge m) := by
    intro x y hxy a b
    let R := {e : OrderedEdge m // e ∉ Set.range (edgePair hxy)}
    have hcardZ : Fintype.card (ThirdVertex x y) = m - 2 := by
      rw [Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun z : Fin m ↦ z ≠ x ∧ z ≠ y) =
          Finset.univ \ ({x, y} : Finset (Fin m)) := by
        ext z; simp
      rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hxy]
    have heEdge : OrderedEdge m ≃ (ThirdVertex x y × Bool) ⊕ R :=
      (Equiv.Set.sumCompl (Set.range (edgePair hxy))).symm.trans
        ((Equiv.ofInjective (edgePair hxy) (edgePair_injective hxy)).symm.sumCongr
          (Equiv.refl _))
    have hcardEdge : Fintype.card (OrderedEdge m) = 2 * (m - 2) + Fintype.card R := by
      rw [Fintype.card_congr heEdge, Fintype.card_sum, Fintype.card_prod, hcardZ,
        Fintype.card_bool, mul_comm]
    have hK : Fintype.card R = K := by dsimp [K]; omega
    let Φ : {f : OrderedEdge m → Fin n // f ∈ badPair x y hxy a b} →
        (ThirdVertex x y → {p : Fin n × Fin n // p ≠ (a, b)}) × (R → Fin n) :=
      fun f ↦
        (fun z ↦ ⟨(f.1 (edgePair hxy (z, false)), f.1 (edgePair hxy (z, true))),
          fun heq ↦ (Finset.mem_filter.mp f.2).2 z
            ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩⟩,
         fun e ↦ f.1 e.1)
    have hΦ_inj : Function.Injective Φ := by
      intro f₁ f₂ hEq
      apply Subtype.ext
      funext e
      by_cases he : e ∈ Set.range (edgePair hxy)
      · obtain ⟨⟨z, s⟩, rfl⟩ := he
        have hpair := congrArg (fun q ↦ (q.1 z).1) hEq
        cases s
        · exact congrArg Prod.fst hpair
        · exact congrArg Prod.snd hpair
      · exact congrArg (fun q ↦ q.2 ⟨e, he⟩) hEq
    have hcardCod :
        Fintype.card ((ThirdVertex x y → {p : Fin n × Fin n // p ≠ (a, b)}) × (R → Fin n)) =
          (N - 1) ^ (m - 2) * n ^ K := by
      have hcardP : Fintype.card {p : Fin n × Fin n // p ≠ (a, b)} = N - 1 := by
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun p : Fin n × Fin n ↦ p ≠ (a, b)) =
            Finset.univ.erase (a, b) := by
          ext p; simp [Finset.mem_erase]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin]
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hcardZ, hcardP, hK,
        Fintype.card_fin]
    have hle := Fintype.card_le_of_injective Φ hΦ_inj
    rw [Fintype.card_coe, hcardCod] at hle
    exact ⟨hle, by omega⟩
  have h2m : 2 * (m - 2) ≤ Fintype.card (OrderedEdge m) :=
    (hbadPair_le ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) ⟨0, by omega⟩ ⟨0, by omega⟩).2
  let badSet : Finset (OrderedEdge m → Fin n) :=
    Finset.univ.filter fun f ↦
      ∃ (x y : Fin m) (hxy : x ≠ y) (a b : Fin n),
        ∀ z : ThirdVertex x y, ¬ (f (edgePair hxy (z, false)) = a ∧ f (edgePair hxy (z, true)) = b)
  let cover : Finset (OrderedEdge m → Fin n) :=
    (Finset.univ : Finset ((Fin m × Fin m) × (Fin n × Fin n))).biUnion fun p ↦
      if h : p.1.1 ≠ p.1.2 then badPair p.1.1 p.1.2 h p.2.1 p.2.2 else ∅
  have hsub : badSet ⊆ cover := by
    intro f hf
    obtain ⟨x, y, hxy, a, b, hbad⟩ := (Finset.mem_filter.mp hf).2
    refine Finset.mem_biUnion.mpr ⟨((x, y), (a, b)), Finset.mem_univ _, ?_⟩
    dsimp only
    split_ifs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩
  have hbad_le : badSet.card ≤ m * m * N * ((N - 1) ^ (m - 2) * n ^ K) := by
    calc badSet.card
        ≤ cover.card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ (Finset.univ : Finset ((Fin m × Fin m) × (Fin n × Fin n))),
            (if h : p.1.1 ≠ p.1.2 then badPair p.1.1 p.1.2 h p.2.1 p.2.2 else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ (Finset.univ : Finset ((Fin m × Fin m) × (Fin n × Fin n))),
            (N - 1) ^ (m - 2) * n ^ K := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          split_ifs with hp
          · exact (hbadPair_le p.1.1 p.1.2 hp p.2.1 p.2.2).1
          · simp
      _ = (Finset.univ : Finset ((Fin m × Fin m) × (Fin n × Fin n))).card *
            ((N - 1) ^ (m - 2) * n ^ K) := by simp
      _ = m * m * N * ((N - 1) ^ (m - 2) * n ^ K) := by
          simp [Fintype.card_prod, Fintype.card_fin, N, mul_assoc]
  have htot : Fintype.card (OrderedEdge m → Fin n) = N ^ (m - 2) * n ^ K := by
    rw [Fintype.card_fun, Fintype.card_fin,
      show Fintype.card (OrderedEdge m) = 2 * (m - 2) + K by dsimp [K]; omega,
      pow_add, pow_mul, show n ^ 2 = N by dsimp [N]; ring]
  have hnK_pos : 0 < n ^ K := pow_pos (by omega) K
  have hlt : badSet.card < Fintype.card (OrderedEdge m → Fin n) := by
    calc badSet.card
        ≤ (m * m * N * (N - 1) ^ (m - 2)) * n ^ K := by
            simpa [mul_assoc] using hbad_le
      _ < N ^ (m - 2) * n ^ K := Nat.mul_lt_mul_of_pos_right hineq hnK_pos
      _ = Fintype.card (OrderedEdge m → Fin n) := htot.symm
  have hnonempty : (Finset.univ \ badSet).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  obtain ⟨f, hf⟩ := hnonempty
  have hf_not_bad : f ∉ badSet := (Finset.mem_sdiff.mp hf).2
  have hwit : ∀ (x y : Fin m) (hxy : x ≠ y) (a b : Fin n),
      ∃ z : ThirdVertex x y, f (edgePair hxy (z, false)) = a ∧ f (edgePair hxy (z, true)) = b := by
    intro x y hxy a b
    by_contra hno
    push Not at hno
    exact hf_not_bad (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨x, y, hxy, a, b, fun z ⟨h1, h2⟩ ↦ hno z h1 h2⟩⟩)
  let c : SimpleGraph.TopEdgeLabeling (Fin m) (Fin n) :=
    SimpleGraph.EdgeLabeling.mk (fun x y h ↦ f (mkEdge x y h))
      (fun x y h ↦ by rw [mkEdge_symm])
  have hc_get : ∀ {x y : Fin m} (h : x ≠ y), c.get x y h = f (mkEdge x y h) :=
    fun {x y} h ↦ SimpleGraph.EdgeLabeling.get_mk _ _ x y h
  refine ⟨Fin m, inferInstance, c, ?_⟩
  rw [isStrongColoring_iff, isSurjectiveColoring_iff]
  refine ⟨⟨⟨⟨0, by omega⟩⟩, fun a ↦ ?_⟩, fun x y z hxz hzy hxy ↦ ncard_triple_mem_123 _ _ _, ?_⟩
  · have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp
    obtain ⟨z, hz1, _⟩ := hwit ⟨0, by omega⟩ ⟨1, by omega⟩ h01 a ⟨0, by omega⟩
    exact ⟨⟨0, by omega⟩, z.1, z.2.1.symm, (hc_get z.2.1.symm).trans hz1⟩
  · intro a b d _ x y hxy _
    obtain ⟨z, hz1, hz2⟩ := hwit x y hxy a b
    exact ⟨z.1, z.2.1.symm, z.2.2, (hc_get z.2.1.symm).trans hz1, (hc_get z.2.2).trans hz2⟩

private lemma exists_strongColoring_one_two_three_ge_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (c : SimpleGraph.TopEdgeLabeling V (Fin n)),
      IsStrongColoring ({1, 2, 3} : Set ℕ) c :=
  exists_strongColoring_of_counting_ineq n (12 * (n * n) ^ 4 + 10) hn (by omega)
    (counting_ineq_one_two_three hn)

/-- For every `n ≥ 1`, there exists a finite complete-graph strong `{1, 2, 3}`-coloring with
`n` proper colors (`K_3` for `n = 1` and a counting witness on `Fin (12 * n^8 + 10)` for
`n ≥ 2`). -/
theorem exists_strongColoring_one_two_three (n : ℕ) [NeZero n] :
    ∃ (V : Type) (_ : Fintype V) (c : SimpleGraph.TopEdgeLabeling V (Fin n)),
      IsStrongColoring ({1, 2, 3} : Set ℕ) c := by
  rcases eq_or_ne n 1 with rfl | hn1
  · exact ⟨Fin 3, inferInstance, constantColoring (Fin 3) (0 : Fin 1),
      isStrongColoring_one_two_three_finThree⟩
  · have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
    exact exists_strongColoring_one_two_three_ge_two hn2

/-- For every `n : ℕ`, `ChromaticAlg (Fin n) {1, 2, 3}` admits a finite strong representation
under standard Lean axioms (`[JMT95]`). -/
theorem exists_finite_strongRep_one_two_three (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (φ : ChromaticAlg (Fin n) {1, 2, 3} → SetRel V V)
      (E : SetRel V V), RelationAlgebra.IsStrongRepOn φ E := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨Unit, inferInstance, coloringRep (S := {1, 2, 3}) (emptyColoring Unit (Fin 0)),
      Set.univ, ((coloringRep_isStrongSquareRep_iff (S := {1, 2, 3})
        (emptyColoring Unit (Fin 0))).mpr
          (isStrongColoring_emptyColoring Unit (Fin 0) {1, 2, 3})).toIsStrongRepOn⟩
  · have _ : NeZero n := ⟨hn0⟩
    obtain ⟨V, instF, c, hc⟩ := exists_strongColoring_one_two_three n
    exact ⟨V, instF, coloringRep (S := {1, 2, 3}) c, Set.univ,
      ((coloringRep_isStrongSquareRep_iff (S := {1, 2, 3}) c).mpr hc).toIsStrongRepOn⟩

/-- For every `n : ℕ`, `ChromaticAlg (Fin n) {1, 2, 3}` is strongly representable. -/
theorem isStronglyRepresentable_one_two_three (n : ℕ) :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin n) {1, 2, 3}) := by
  obtain ⟨V, _, φ, E, hφ⟩ := exists_finite_strongRep_one_two_three n
  exact RelationAlgebra.IsStronglyRepresentable.of_isStrongRepOn hφ

end OneTwoThree

end

end Papers.arxiv_2201_03098
