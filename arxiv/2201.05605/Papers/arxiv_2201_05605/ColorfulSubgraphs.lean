module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Daneshpajouh, "On the number of
   star-shaped classes in optimal colorings of Kneser graphs", arXiv:2201.05605 (v2),
   https://arxiv.org/abs/2201.05605. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05605.RemarkColoring
public import Papers.arxiv_2201_05605.STPartition

import Papers.arxiv_2201_05605.CompleteGraphST

/-!
# Negative Answer to Question 1 (`k = 2`) and Colorful Complete Bipartite/Tripartite Subgraphs

This module derives the main Kneser-coloring consequences from the optimal `ST`-partition
structure of complete graphs and the remark coloring:

1. **Question 1 negative answer for `k = 2`**: every optimal coloring of `kneserGraph V 2` has at
   most one non-star-shaped color class (and exactly one when `3 ≤ Nat.card V`); in particular, no
   `(n - 2)`-coloring of `kneserGraph (Fin n) 2` has more than one non-star-shaped color class.
2. **Colorful complete bipartite subgraphs**: for `3 ≤ Nat.card V` and `l + m = Nat.card V - 2`,
   every optimal coloring of `kneserGraph V 2` admits a colorful copy of
   `completeBipartiteGraph (Fin l) (Fin m)`.
3. **Colorful complete tripartite subgraphs**: for `k + l + m = Nat.card V - 3`, every optimal
   coloring of `kneserGraph V 2` admits a colorful copy of `K_{k, l, m}`.
4. **Combined sharpness remark**: for `1 ≤ k, l, m` with `k + l + m = n - 2`, there exists an
   optimal `(n - 2)`-coloring of `kneserGraph (Fin n) 2` admitting no colorful copy of
   `K_{k, l, m}`.
5. **Joint intended-domain non-vacuity witnesses**: simultaneous concrete witnesses on `Fin 3`,
   the Petersen graph `kneserGraph (Fin 5) 2`, and `kneserGraph (Fin 6) 2`.

## Main declarations

- `Papers.arxiv_2201_05605.nonStarShapedColorClasses_encard_le_one_of_isOptimal`
- `Papers.arxiv_2201_05605.nonStarShapedColorClasses_encard_eq_one_of_isOptimal`
- `Papers.arxiv_2201_05605.nonStarShapedColorClasses_encard_le_one_of_isOptimal_fin`
- `Papers.arxiv_2201_05605.nonStarShapedColorClasses_encard_eq_one_of_isOptimal_fin`
- `Papers.arxiv_2201_05605.nonStarShapedColorClasses_encard_eq_one_of_fin_sub_two`
- `Papers.arxiv_2201_05605.not_one_lt_nonStarShapedColorClasses_of_fin_sub_two`
- `Papers.arxiv_2201_05605.exists_colorful_copy_completeBipartiteGraph_kneserGraph`
- `Papers.arxiv_2201_05605.exists_colorful_copy_completeBipartiteGraph_kneserGraph_fin`
- `Papers.arxiv_2201_05605.exists_colorful_copy_completeTripartite_kneserGraph`
- `Papers.arxiv_2201_05605.exists_colorful_copy_completeTripartite_kneserGraph_fin`
- `Papers.arxiv_2201_05605.exists_isOptimal_coloring_not_isColorful_completeTripartite`
- `Papers.arxiv_2201_05605.exists_joint_nonvacuity_witness_fin_three`
- `Papers.arxiv_2201_05605.exists_joint_nonvacuity_witness_fin_five`
- `Papers.arxiv_2201_05605.exists_joint_nonvacuity_witness_fin_six`

## Source correspondence

- `main.tex`:
  - Abstract & Introduction, Question 1 (`k = 2`, lines 86–92, 113–117):
    `Papers.arxiv_2201_05605.nonStarShapedColorClasses_encard_le_one_of_isOptimal` through
    `Papers.arxiv_2201_05605.not_one_lt_nonStarShapedColorClasses_of_fin_sub_two`.
  - Section 2, Corollary 1 (lines 231–241) and Introduction (lines 117–118):
    `Papers.arxiv_2201_05605.exists_colorful_copy_completeBipartiteGraph_kneserGraph` and
    `Papers.arxiv_2201_05605.exists_colorful_copy_completeBipartiteGraph_kneserGraph_fin`.
  - Section 2, Corollary 2 (lines 243–254) and Introduction (line 118):
    `Papers.arxiv_2201_05605.exists_colorful_copy_completeTripartite_kneserGraph` and
    `Papers.arxiv_2201_05605.exists_colorful_copy_completeTripartite_kneserGraph_fin`.
  - Section 2, Remark (lines 256–268):
    `Papers.arxiv_2201_05605.exists_isOptimal_coloring_not_isColorful_completeTripartite`.
-/

@[expose] public section

namespace Papers.arxiv_2201_05605

open SimpleGraph

/-! ### 1. Negative Answer to Question 1 (`k = 2`) -/

section QuestionOne

/-- Every optimal coloring of `kneserGraph V 2` on a finite vertex type `V` has at most one
non-star-shaped color class. -/
theorem nonStarShapedColorClasses_encard_le_one_of_isOptimal {V α : Type*} [Finite V]
    {C : (kneserGraph V 2).Coloring α} (hopt : Coloring.IsOptimal C) :
    (nonStarShapedColorClasses C).encard ≤ 1 := by
  classical
  rw [← STPartition.ofKneserColoring_triangles_encard C]
  exact STPartition.triangles_encard_le_one_of_isOptimal_top
    ((STPartition.ofKneserColoring_isOptimal_iff C).mpr hopt)

/-- Every optimal coloring of `kneserGraph V 2` on a finite vertex type `V` with `3 ≤ Nat.card V`
has exactly one non-star-shaped color class. -/
theorem nonStarShapedColorClasses_encard_eq_one_of_isOptimal {V α : Type*} [Finite V]
    (hn : 3 ≤ Nat.card V) {C : (kneserGraph V 2).Coloring α} (hopt : Coloring.IsOptimal C) :
    (nonStarShapedColorClasses C).encard = 1 := by
  classical
  rw [← STPartition.ofKneserColoring_triangles_encard C]
  exact STPartition.triangles_encard_eq_one_of_isOptimal_top hn
    ((STPartition.ofKneserColoring_isOptimal_iff C).mpr hopt)

/-- Every optimal coloring of `kneserGraph (Fin n) 2` has at most one non-star-shaped color
class. -/
theorem nonStarShapedColorClasses_encard_le_one_of_isOptimal_fin {n : ℕ} {α : Type*}
    {C : (kneserGraph (Fin n) 2).Coloring α} (hopt : Coloring.IsOptimal C) :
    (nonStarShapedColorClasses C).encard ≤ 1 :=
  nonStarShapedColorClasses_encard_le_one_of_isOptimal hopt

/-- Every optimal coloring of `kneserGraph (Fin n) 2` (`3 ≤ n`) has exactly one non-star-shaped
color class. -/
theorem nonStarShapedColorClasses_encard_eq_one_of_isOptimal_fin {n : ℕ} (hn : 3 ≤ n)
    {α : Type*} {C : (kneserGraph (Fin n) 2).Coloring α} (hopt : Coloring.IsOptimal C) :
    (nonStarShapedColorClasses C).encard = 1 :=
  nonStarShapedColorClasses_encard_eq_one_of_isOptimal (by simpa [Nat.card_fin] using hn) hopt

/-- Every `(n - 2)`-coloring of `kneserGraph (Fin n) 2` (`3 ≤ n`) has exactly one non-star-shaped
color class. -/
theorem nonStarShapedColorClasses_encard_eq_one_of_fin_sub_two {n : ℕ} (hn : 3 ≤ n)
    (C : (kneserGraph (Fin n) 2).Coloring (Fin (n - 2))) :
    (nonStarShapedColorClasses C).encard = 1 :=
  nonStarShapedColorClasses_encard_eq_one_of_isOptimal_fin hn
    (Coloring.isOptimal_of_card_eq C
      (by rw [Fintype.card_fin, chromaticNumber_kneserGraph_fin_two hn]))

/-- No `(n - 2)`-coloring of `kneserGraph (Fin n) 2` has more than one non-star-shaped color
class. -/
theorem not_one_lt_nonStarShapedColorClasses_of_fin_sub_two {n : ℕ}
    (C : (kneserGraph (Fin n) 2).Coloring (Fin (n - 2))) :
    ¬ ((1 : ℕ∞) < (nonStarShapedColorClasses C).encard) := by
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn3) with hn2 | rfl
    · have hemp : nonStarShapedColorClasses C = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun K hK ↦ by
          obtain ⟨s, _⟩ := Setoid.nonempty_of_mem_partition C.colorClasses_isPartition
            ((mem_nonStarShapedColorClasses_iff C K).mp hK).1
          have hle : s.1.card ≤ n := (Finset.card_le_univ s.1).trans_eq (Fintype.card_fin n)
          have hs2 : s.1.card = 2 := s.2
          omega
      rw [hemp, Set.encard_empty]
      simp
    · exact Fin.elim0 (C ⟨{0, 1}, by decide⟩)
  · rw [nonStarShapedColorClasses_encard_eq_one_of_fin_sub_two hn3 C]
    exact lt_irrefl 1

end QuestionOne

/-! ### 2. Structural Helpers for Colorful Subgraphs -/

section Helpers

private lemma color_ne_of_mem_triangle_not_mem {V α : Type*} [Finite V] [DecidableEq V]
    (hn4 : 4 ≤ Nat.card V) {C : (kneserGraph V 2).Coloring α} (hopt : Coloring.IsOptimal C)
    {verts : Finset V} {hclique : (⊤ : SimpleGraph V).IsNClique 3 verts}
    (hT : STPart.triangle verts hclique ∈ (STPartition.ofKneserColoring C).parts)
    {a w₁ b w₂ : V} (ha : a ∈ verts) (hw₁ : w₁ ∉ verts) (hb : b ∈ verts) (hw₂ : w₂ ∉ verts)
    (hne : w₁ ≠ w₂)
    (h₁ : ({a, w₁} : Finset V).card = 2) (h₂ : ({b, w₂} : Finset V).card = 2) :
    C ⟨{a, w₁}, h₁⟩ ≠ C ⟨{b, w₂}, h₂⟩ := by
  intro heq
  let P := STPartition.ofKneserColoring C
  have hPopt : P.IsOptimal := (STPartition.ofKneserColoring_isOptimal_iff C).mpr hopt
  have hpart := (STPartition.ofKneserColoring_color_eq_iff C
    (Finset.mem_insert_self a {w₁}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁))
    (ne_of_mem_of_not_mem ha hw₁)
    (Finset.mem_insert_self b {w₂}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))
    (ne_of_mem_of_not_mem hb hw₂)).mp heq
  have hs₁ : (P.partOfEdge s(a, w₁)
      ((⊤ : SimpleGraph V).mem_edgeSet.mpr (ne_of_mem_of_not_mem ha hw₁))).IsStarAt w₁ :=
    P.partOfEdge_isStarAt_of_mem_triangle_of_not_mem hn4 hPopt hT ha hw₁
  have hs₂ : (P.partOfEdge s(b, w₂)
      ((⊤ : SimpleGraph V).mem_edgeSet.mpr (ne_of_mem_of_not_mem hb hw₂))).IsStarAt w₂ :=
    P.partOfEdge_isStarAt_of_mem_triangle_of_not_mem hn4 hPopt hT hb hw₂
  rw [hpart] at hs₁
  exact hne (STPart.eq_of_isStarAt_of_isStarAt hs₁ hs₂)

private lemma color_ne_of_mem_triangle_not_mem_of_triangle {V α : Type*} [Finite V] [DecidableEq V]
    (hn4 : 4 ≤ Nat.card V) {C : (kneserGraph V 2).Coloring α} (hopt : Coloring.IsOptimal C)
    {verts : Finset V} {hclique : (⊤ : SimpleGraph V).IsNClique 3 verts}
    (hT : STPart.triangle verts hclique ∈ (STPartition.ofKneserColoring C).parts)
    {a w b c : V} (ha : a ∈ verts) (hw : w ∉ verts) (hb : b ∈ verts) (hc : c ∈ verts)
    (hbc : b ≠ c)
    (h₁ : ({a, w} : Finset V).card = 2) (h₂ : ({b, c} : Finset V).card = 2) :
    C ⟨{a, w}, h₁⟩ ≠ C ⟨{b, c}, h₂⟩ := by
  intro heq
  let P := STPartition.ofKneserColoring C
  have hPopt : P.IsOptimal := (STPartition.ofKneserColoring_isOptimal_iff C).mpr hopt
  have hpart := (STPartition.ofKneserColoring_color_eq_iff C
    (Finset.mem_insert_self a {w}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    (ne_of_mem_of_not_mem ha hw)
    (Finset.mem_insert_self b {c}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    hbc).mp heq
  have hs : (P.partOfEdge s(a, w)
      ((⊤ : SimpleGraph V).mem_edgeSet.mpr (ne_of_mem_of_not_mem ha hw))).IsStarAt w :=
    P.partOfEdge_isStarAt_of_mem_triangle_of_not_mem hn4 hPopt hT ha hw
  have htri : P.partOfEdge s(b, c) ((⊤ : SimpleGraph V).mem_edgeSet.mpr hbc) =
      STPart.triangle verts hclique :=
    P.partOfEdge_eq_of_mem ((⊤ : SimpleGraph V).mem_edgeSet.mpr hbc) hT
      ((STPart.mem_edgeSet_triangle_iff verts hclique s(b, c)).mpr ⟨b, hb, c, hc, hbc, rfl⟩)
  rw [hpart, htri, STPart.isStarAt_triangle] at hs
  exact hs

private lemma exists_unique_triangle_verts_and_outside {V α : Type*} [Finite V] [DecidableEq V]
    (hn4 : 4 ≤ Nat.card V) {C : (kneserGraph V 2).Coloring α} (hopt : Coloring.IsOptimal C) :
    ∃ (verts : Finset V) (hclique : (⊤ : SimpleGraph V).IsNClique 3 verts)
      (v₁ v₂ v₃ : V) (w : Fin (Nat.card V - 3) → V),
      STPart.triangle verts hclique ∈ (STPartition.ofKneserColoring C).parts ∧
      v₁ ∈ verts ∧ v₂ ∈ verts ∧ v₃ ∈ verts ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      (∀ i, w i ∉ verts) ∧ Function.Injective w := by
  have : Fintype V := Fintype.ofFinite V
  let P := STPartition.ofKneserColoring C
  have hPopt : P.IsOptimal := (STPartition.ofKneserColoring_isOptimal_iff C).mpr hopt
  obtain ⟨verts, hclique, huniq⟩ := P.exists_unique_triangle_of_isOptimal_top (by omega) hPopt
  have hT : STPart.triangle verts hclique ∈ P.parts :=
    ((P.mem_triangles_iff _).mp (huniq ▸ Set.mem_singleton _)).1
  obtain ⟨v₁, v₂, v₃, hv12, hv13, hv23, hverts⟩ := Finset.card_eq_three.mp hclique.card_eq
  let W : Finset V := Finset.univ \ verts
  have hWcard : Fintype.card W = Nat.card V - 3 := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hclique.card_eq]
  let eW : W ≃ Fin (Nat.card V - 3) := Fintype.equivFinOfCardEq hWcard
  refine ⟨verts, hclique, v₁, v₂, v₃, fun i ↦ (eW.symm i).1, hT,
    hverts ▸ by simp, hverts ▸ by simp, hverts ▸ by simp, hv12, hv13, hv23,
    fun i ↦ (Finset.mem_sdiff.mp (eW.symm i).2).2,
    fun i j h ↦ eW.symm.injective (Subtype.ext h)⟩

end Helpers

/-! ### 3. Corollary 1: Colorful Complete Bipartite Subgraphs `K_{l, m}` -/

section CorollaryOne

private lemma exists_colorful_copy_completeBipartite_of_m_eq_zero {V α : Type*}
    [Finite V] {l : ℕ} (hn4 : 4 ≤ Nat.card V)
    (hl : l = Nat.card V - 2) {C : (kneserGraph V 2).Coloring α}
    (hopt : Coloring.IsOptimal C) :
    ∃ f : Copy (completeBipartiteGraph (Fin l) (Fin 0)) (kneserGraph V 2),
      Copy.IsColorful f C := by
  classical
  obtain ⟨verts, hclique, v₁, v₂, v₃, w, hT, hv₁, hv₂, hv₃, _, _, hv23, hw_not, hw_inj⟩ :=
    exists_unique_triangle_verts_and_outside hn4 hopt
  have hcard_pw : ∀ i, ({v₁, w i} : Finset V).card = 2 := fun i ↦
    Finset.card_pair (ne_of_mem_of_not_mem hv₁ (hw_not i))
  let fFun : Fin l ⊕ Fin 0 → {s : Finset V // s.card = 2}
    | .inl i =>
      if hi : i.1 < Nat.card V - 3 then ⟨{v₁, w ⟨i.1, hi⟩}, hcard_pw ⟨i.1, hi⟩⟩
      else ⟨{v₂, v₃}, Finset.card_pair hv23⟩
    | .inr j => Fin.elim0 j
  have hinj_col : Function.Injective (C ∘ fFun) := by
    intro x y hxy
    rcases x with i | j <;> rcases y with i' | j'
    · by_contra hii'
      have hii'_val : i.1 ≠ i'.1 := fun h ↦ hii' (congrArg Sum.inl (Fin.ext h))
      dsimp only [Function.comp_def, fFun] at hxy
      by_cases hi : i.1 < Nat.card V - 3 <;> by_cases hi' : i'.1 < Nat.card V - 3
      · simp only [hi, hi', ↓reduceDIte] at hxy
        exact absurd hxy (color_ne_of_mem_triangle_not_mem hn4 hopt hT hv₁ (hw_not _) hv₁
          (hw_not _) (hw_inj.ne (Fin.ne_of_val_ne hii'_val)) _ _)
      · simp only [hi, hi', ↓reduceDIte] at hxy
        exact absurd hxy (color_ne_of_mem_triangle_not_mem_of_triangle hn4 hopt hT hv₁
          (hw_not _) hv₂ hv₃ hv23 _ _)
      · simp only [hi, hi', ↓reduceDIte] at hxy
        exact absurd hxy.symm (color_ne_of_mem_triangle_not_mem_of_triangle hn4 hopt hT hv₁
          (hw_not _) hv₂ hv₃ hv23 _ _)
      · have hi_lt := i.isLt
        have hi'_lt := i'.isLt
        omega
    · exact Fin.elim0 j'
    · exact Fin.elim0 j
    · exact Fin.elim0 j
  refine ⟨⟨⟨fFun, fun {x y} hadj ↦ ?_⟩, fun x y h ↦ hinj_col (congrArg C h)⟩,
    (Copy.isColorful_iff _ C).mpr hinj_col⟩
  rcases x with _ | j <;> rcases y with _ | j'
  · simp at hadj
  · exact Fin.elim0 j'
  · exact Fin.elim0 j
  · exact Fin.elim0 j

private lemma exists_colorful_copy_completeBipartite_of_m_pos {V α : Type*}
    [Finite V] {l m : ℕ} (hn4 : 4 ≤ Nat.card V) (hm : 0 < m)
    (hsum : l + m = Nat.card V - 2) {C : (kneserGraph V 2).Coloring α}
    (hopt : Coloring.IsOptimal C) :
    ∃ f : Copy (completeBipartiteGraph (Fin l) (Fin m)) (kneserGraph V 2),
      Copy.IsColorful f C := by
  classical
  obtain ⟨verts, hclique, v₁, v₂, v₃, w, hT, hv₁, hv₂, hv₃, hv12, hv13, hv23, hw_not, hw_inj⟩ :=
    exists_unique_triangle_verts_and_outside hn4 hopt
  have hcard_pw : ∀ v ∈ verts, ∀ i, ({v, w i} : Finset V).card = 2 := fun v hv i ↦
    Finset.card_pair (ne_of_mem_of_not_mem hv (hw_not i))
  let fFun : Fin l ⊕ Fin m → {s : Finset V // s.card = 2}
    | .inl i => ⟨{v₁, w ⟨i.1, by omega⟩}, hcard_pw v₁ hv₁ ⟨i.1, by omega⟩⟩
    | .inr j =>
      if hj : j.1 < m - 1 then
        ⟨{v₂, w ⟨l + j.1, by omega⟩}, hcard_pw v₂ hv₂ ⟨l + j.1, by omega⟩⟩
      else ⟨{v₂, v₃}, Finset.card_pair hv23⟩
  have hinj_col : Function.Injective (C ∘ fFun) := by
    intro x y hxy
    by_contra hne
    dsimp only [Function.comp_def] at hxy
    rcases x with i | j <;> rcases y with i' | j'
    · have hii' : i.1 ≠ i'.1 := fun h ↦ hne (congrArg Sum.inl (Fin.ext h))
      exact absurd hxy (color_ne_of_mem_triangle_not_mem hn4 hopt hT hv₁ (hw_not _) hv₁
        (hw_not _) (hw_inj.ne (Fin.ne_of_val_ne hii')) _ _)
    · dsimp only [fFun] at hxy
      by_cases hj' : j'.1 < m - 1
      · simp only [hj', ↓reduceDIte] at hxy
        exact absurd hxy (color_ne_of_mem_triangle_not_mem hn4 hopt hT hv₁ (hw_not _) hv₂
          (hw_not _) (hw_inj.ne (Fin.ne_of_val_ne (by dsimp; omega))) _ _)
      · simp only [hj', ↓reduceDIte] at hxy
        exact absurd hxy (color_ne_of_mem_triangle_not_mem_of_triangle hn4 hopt hT hv₁
          (hw_not _) hv₂ hv₃ hv23 _ _)
    · dsimp only [fFun] at hxy
      by_cases hj : j.1 < m - 1
      · simp only [hj, ↓reduceDIte] at hxy
        exact absurd hxy.symm (color_ne_of_mem_triangle_not_mem hn4 hopt hT hv₁ (hw_not _) hv₂
          (hw_not _) (hw_inj.ne (Fin.ne_of_val_ne (by dsimp; omega))) _ _)
      · simp only [hj, ↓reduceDIte] at hxy
        exact absurd hxy.symm (color_ne_of_mem_triangle_not_mem_of_triangle hn4 hopt hT hv₁
          (hw_not _) hv₂ hv₃ hv23 _ _)
    · have hjj' : j.1 ≠ j'.1 := fun h ↦ hne (congrArg Sum.inr (Fin.ext h))
      dsimp only [fFun] at hxy
      by_cases hj : j.1 < m - 1 <;> by_cases hj' : j'.1 < m - 1
      · simp only [hj, hj', ↓reduceDIte] at hxy
        exact absurd hxy (color_ne_of_mem_triangle_not_mem hn4 hopt hT hv₂ (hw_not _) hv₂
          (hw_not _) (hw_inj.ne (Fin.ne_of_val_ne (by dsimp; omega))) _ _)
      · simp only [hj, hj', ↓reduceDIte] at hxy
        exact absurd hxy (color_ne_of_mem_triangle_not_mem_of_triangle hn4 hopt hT hv₂
          (hw_not _) hv₂ hv₃ hv23 _ _)
      · simp only [hj, hj', ↓reduceDIte] at hxy
        exact absurd hxy.symm (color_ne_of_mem_triangle_not_mem_of_triangle hn4 hopt hT hv₂
          (hw_not _) hv₂ hv₃ hv23 _ _)
      · have hj_lt := j.isLt
        have hj'_lt := j'.isLt
        omega
  have hadj_inl_inr : ∀ (i : Fin l) (j : Fin m),
      (kneserGraph V 2).Adj (fFun (.inl i)) (fFun (.inr j)) := fun i j ↦ by
    rw [kneserGraph_adj_iff_disjoint (by decide)]
    dsimp only [fFun]
    by_cases hj : j.1 < m - 1
    · simp only [hj, ↓reduceDIte]
      refine Finset.disjoint_left.mpr fun z hzi hzj ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzi hzj
      rcases hzi with rfl | rfl <;> rcases hzj with h | h
      · exact hv12 h
      · exact hw_not _ (h ▸ hv₁)
      · exact hw_not _ (h.symm ▸ hv₂)
      · exact absurd (hw_inj h) (Fin.ne_of_val_ne (by dsimp; omega))
    · simp only [hj, ↓reduceDIte]
      refine Finset.disjoint_left.mpr fun z hzi hzj ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzi hzj
      rcases hzi with rfl | rfl <;> rcases hzj with h | h
      · exact hv12 h
      · exact hv13 h
      · exact hw_not _ (h.symm ▸ hv₂)
      · exact hw_not _ (h.symm ▸ hv₃)
  refine ⟨⟨⟨fFun, fun {x y} hadj ↦ ?_⟩, fun x y h ↦ hinj_col (congrArg C h)⟩,
    (Copy.isColorful_iff _ C).mpr hinj_col⟩
  rcases x with i | j <;> rcases y with i' | j'
  · simp at hadj
  · exact hadj_inl_inr i j'
  · exact (hadj_inl_inr i' j).symm
  · simp at hadj

/-- For `3 ≤ Nat.card V` and `l + m = Nat.card V - 2`, every optimal coloring of `kneserGraph V 2`
admits a colorful copy of `completeBipartiteGraph (Fin l) (Fin m)`. -/
theorem exists_colorful_copy_completeBipartiteGraph_kneserGraph {V : Type*} [Finite V] {l m : ℕ}
    (hn : 3 ≤ Nat.card V) (hsum : l + m = Nat.card V - 2) {α : Type*}
    {C : (kneserGraph V 2).Coloring α} (hopt : Coloring.IsOptimal C) :
    ∃ f : Copy (completeBipartiteGraph (Fin l) (Fin m)) (kneserGraph V 2),
      Copy.IsColorful f C := by
  by_cases hn4 : 4 ≤ Nat.card V
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact exists_colorful_copy_completeBipartite_of_m_eq_zero hn4 hsum hopt
    · exact exists_colorful_copy_completeBipartite_of_m_pos hn4 hm hsum hopt
  · classical
    have : Fintype V := Fintype.ofFinite V
    have hcard3 : Nat.card V = 3 := by omega
    have hlm : l + m = 1 := by omega
    have hsub : Subsingleton (Fin l ⊕ Fin m) := ⟨fun x y ↦ by
      rcases x with i | j <;> rcases y with i' | j'
      · have := i.isLt; have := i'.isLt; exact congrArg Sum.inl (Fin.ext (by omega))
      · have := i.isLt; have := j'.isLt; omega
      · have := j.isLt; have := i'.isLt; omega
      · have := j.isLt; have := j'.isLt; exact congrArg Sum.inr (Fin.ext (by omega))⟩
    let e : V ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hcard3])
    let s₀ : {s : Finset V // s.card = 2} :=
      ⟨{e.symm 0, e.symm 1}, Finset.card_pair (e.symm.injective.ne (by decide))⟩
    refine ⟨⟨⟨fun _ ↦ s₀, fun {x y} hadj ↦ absurd (hsub.elim x y) hadj.ne⟩,
      fun x y _ ↦ hsub.elim x y⟩,
      (Copy.isColorful_iff _ C).mpr (fun x y _ ↦ hsub.elim x y)⟩

/-- For `3 ≤ n` and `l + m = n - 2`, every optimal coloring of `kneserGraph (Fin n) 2` admits a
colorful copy of `completeBipartiteGraph (Fin l) (Fin m)`. -/
theorem exists_colorful_copy_completeBipartiteGraph_kneserGraph_fin {n l m : ℕ} (hn : 3 ≤ n)
    (hsum : l + m = n - 2) {α : Type*} {C : (kneserGraph (Fin n) 2).Coloring α}
    (hopt : Coloring.IsOptimal C) :
    ∃ f : Copy (completeBipartiteGraph (Fin l) (Fin m)) (kneserGraph (Fin n) 2),
      Copy.IsColorful f C :=
  exists_colorful_copy_completeBipartiteGraph_kneserGraph
    (by simpa [Nat.card_fin] using hn) (by simpa [Nat.card_fin] using hsum) hopt

end CorollaryOne

/-! ### 4. Corollary 2: Colorful Complete Tripartite Subgraphs `K_{k, l, m}` -/

section CorollaryTwo

/-- For `k + l + m = Nat.card V - 3`, every optimal coloring of `kneserGraph V 2` admits a
colorful copy of the complete tripartite graph `K_{k, l, m}`. -/
theorem exists_colorful_copy_completeTripartite_kneserGraph {V : Type*} [Finite V] {k l m : ℕ}
    (hsum : k + l + m = Nat.card V - 3) {α : Type*} {C : (kneserGraph V 2).Coloring α}
    (hopt : Coloring.IsOptimal C) :
    ∃ f : Copy (completeMultipartiteGraph
      (fun i : Fin 3 ↦ match i with | 0 => Fin k | 1 => Fin l | 2 => Fin m))
      (kneserGraph V 2), Copy.IsColorful f C := by
  classical
  let Vpart : Fin 3 → Type := fun i ↦ match i with | 0 => Fin k | 1 => Fin l | 2 => Fin m
  by_cases hn4 : 4 ≤ Nat.card V
  · obtain ⟨verts, hclique, v₁, v₂, v₃, w, hT, hv₁, hv₂, hv₃, hv12, hv13, hv23, hw_not, hw_inj⟩ :=
      exists_unique_triangle_verts_and_outside hn4 hopt
    let vertOf : (Σ i : Fin 3, Vpart i) → V
      | ⟨⟨0, _⟩, _⟩ => v₁
      | ⟨⟨1, _⟩, _⟩ => v₂
      | ⟨⟨2, _⟩, _⟩ => v₃
    let idxOf : (Σ i : Fin 3, Vpart i) → Fin (Nat.card V - 3)
      | ⟨⟨0, _⟩, x⟩ => ⟨x.1, by omega⟩
      | ⟨⟨1, _⟩, x⟩ => ⟨k + x.1, by omega⟩
      | ⟨⟨2, _⟩, x⟩ => ⟨k + l + x.1, by omega⟩
    have hvert_mem : ∀ u, vertOf u ∈ verts := fun ⟨i, _⟩ ↦ by
      fin_cases i <;> assumption
    have hvert_ne : ∀ {u₁ u₂}, u₁.1 ≠ u₂.1 → vertOf u₁ ≠ vertOf u₂ := by
      rintro ⟨i₁, _⟩ ⟨i₂, _⟩ h
      fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl h | assumption | exact Ne.symm ‹_›
    have hidx_inj : Function.Injective idxOf := fun ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h ↦ by
      have hval := congrArg Fin.val h
      fin_cases i₁ <;> fin_cases i₂
      · exact congrArg (Sigma.mk 0) (Fin.ext hval)
      · exact absurd hval (by dsimp only [idxOf]; omega)
      · exact absurd hval (by dsimp only [idxOf]; omega)
      · exact absurd hval (by dsimp only [idxOf]; omega)
      · exact congrArg (Sigma.mk 1) (Fin.ext (by dsimp only [idxOf] at hval; omega))
      · exact absurd hval (by dsimp only [idxOf]; omega)
      · exact absurd hval (by dsimp only [idxOf]; omega)
      · exact absurd hval (by dsimp only [idxOf]; omega)
      · exact congrArg (Sigma.mk 2) (Fin.ext (by dsimp only [idxOf] at hval; omega))
    let fFun : (Σ i : Fin 3, Vpart i) → {s : Finset V // s.card = 2} := fun u ↦
      ⟨{vertOf u, w (idxOf u)}, Finset.card_pair (ne_of_mem_of_not_mem (hvert_mem u) (hw_not _))⟩
    have hinj_col : Function.Injective (C ∘ fFun) := fun u₁ u₂ hxy ↦ by
      by_contra hne
      exact absurd hxy (color_ne_of_mem_triangle_not_mem hn4 hopt hT (hvert_mem u₁) (hw_not _)
        (hvert_mem u₂) (hw_not _) (hw_inj.ne (hidx_inj.ne hne)) _ _)
    refine ⟨⟨⟨fFun, fun {u₁ u₂} hadj ↦ ?_⟩, fun u₁ u₂ h ↦ hinj_col (congrArg C h)⟩,
      (Copy.isColorful_iff _ C).mpr hinj_col⟩
    rw [kneserGraph_adj_iff_disjoint (by decide)]
    have hfst : u₁.1 ≠ u₂.1 := hadj
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    simp only [fFun, Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
    · exact hvert_ne hfst h
    · exact hw_not _ (h ▸ hvert_mem u₁)
    · exact hw_not _ (h.symm ▸ hvert_mem u₂)
    · exact hfst (by rw [hidx_inj (hw_inj h)])
  · have hzero : k + l + m = 0 := by omega
    have hemp : IsEmpty (Σ i : Fin 3, Vpart i) := ⟨fun ⟨i, x⟩ ↦ by
      fin_cases i <;> exact absurd x.isLt (by omega)⟩
    exact ⟨⟨⟨isEmptyElim, fun {x} ↦ isEmptyElim x⟩, fun x ↦ isEmptyElim x⟩,
      (Copy.isColorful_iff _ C).mpr (fun x ↦ isEmptyElim x)⟩

/-- For `k + l + m = n - 3`, every optimal coloring of `kneserGraph (Fin n) 2` admits a colorful
copy of the complete tripartite graph `K_{k, l, m}`. -/
theorem exists_colorful_copy_completeTripartite_kneserGraph_fin {n k l m : ℕ}
    (hsum : k + l + m = n - 3) {α : Type*} {C : (kneserGraph (Fin n) 2).Coloring α}
    (hopt : Coloring.IsOptimal C) :
    ∃ f : Copy (completeMultipartiteGraph
      (fun i : Fin 3 ↦ match i with | 0 => Fin k | 1 => Fin l | 2 => Fin m))
      (kneserGraph (Fin n) 2), Copy.IsColorful f C :=
  exists_colorful_copy_completeTripartite_kneserGraph (by simpa [Nat.card_fin] using hsum) hopt

end CorollaryTwo

/-! ### 5. Combined Sharpness Remark -/

section CombinedRemark

/-- For `1 ≤ k, l, m` with `k + l + m = n - 2`, there exists an optimal `(n - 2)`-coloring of
`kneserGraph (Fin n) 2` admitting no colorful copy of `K_{k, l, m}`. -/
theorem exists_isOptimal_coloring_not_isColorful_completeTripartite {n k l m : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) (hsum : k + l + m = n - 2) :
    ∃ C : (kneserGraph (Fin n) 2).Coloring (Fin (n - 2)),
      Coloring.IsOptimal C ∧
        ¬ ∃ f : Copy (completeMultipartiteGraph
            (fun i : Fin 3 ↦ match i with | 0 => Fin k | 1 => Fin l | 2 => Fin m))
            (kneserGraph (Fin n) 2),
          Copy.IsColorful f C := by
  have hn : 3 ≤ n := by omega
  refine ⟨remarkColoring n hn,
    (Coloring.isOptimal_iff _).mpr (remarkColoring_colorClasses_encard hn), ?_⟩
  rintro ⟨f, hf⟩
  exact not_injective_remarkColoring_completeTripartite hn hk hl hm hsum f
    ((Copy.isColorful_iff f (remarkColoring n hn)).mp hf)

end CombinedRemark

/-! ### 6. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness on `kneserGraph (Fin 3) 2`: `remarkColoring 3` is optimal with
`1` non-star-shaped color class and admits a colorful copy of `K_{1, 0}`. -/
theorem exists_joint_nonvacuity_witness_fin_three :
    ∃ C : (kneserGraph (Fin 3) 2).Coloring (Fin 1),
      C = remarkColoring 3 (by decide) ∧
        Coloring.IsOptimal C ∧
        (nonStarShapedColorClasses C).encard = 1 ∧
        ∃ f : Copy (completeBipartiteGraph (Fin 1) (Fin 0)) (kneserGraph (Fin 3) 2),
          Copy.IsColorful f C := by
  let C : (kneserGraph (Fin 3) 2).Coloring (Fin 1) := remarkColoring 3 (by decide)
  have hopt : Coloring.IsOptimal C :=
    (Coloring.isOptimal_iff C).mpr (remarkColoring_colorClasses_encard (by decide))
  exact ⟨C, rfl, hopt,
    nonStarShapedColorClasses_encard_eq_one_of_fin_sub_two (by decide) C,
    exists_colorful_copy_completeBipartiteGraph_kneserGraph_fin (by decide) (by decide) hopt⟩

/-- Joint non-vacuity witness on the Petersen graph `kneserGraph (Fin 5) 2`: `remarkColoring 5`
is optimal with `1` non-star-shaped color class, admits a colorful copy of `K_{2, 1}`, and admits
no colorful copy of `K_{1, 1, 1}`. -/
theorem exists_joint_nonvacuity_witness_fin_five :
    ∃ C : (kneserGraph (Fin 5) 2).Coloring (Fin 3),
      C = remarkColoring 5 (by decide) ∧
        Coloring.IsOptimal C ∧
        (nonStarShapedColorClasses C).encard = 1 ∧
        (∃ f : Copy (completeBipartiteGraph (Fin 2) (Fin 1)) (kneserGraph (Fin 5) 2),
          Copy.IsColorful f C) ∧
        ¬ ∃ f : Copy (completeMultipartiteGraph
            (fun i : Fin 3 ↦ match i with | 0 => Fin 1 | 1 => Fin 1 | 2 => Fin 1))
            (kneserGraph (Fin 5) 2),
          Copy.IsColorful f C := by
  let C : (kneserGraph (Fin 5) 2).Coloring (Fin 3) := remarkColoring 5 (by decide)
  have hopt : Coloring.IsOptimal C :=
    (Coloring.isOptimal_iff C).mpr (remarkColoring_colorClasses_encard (by decide))
  refine ⟨C, rfl, hopt,
    nonStarShapedColorClasses_encard_eq_one_of_fin_sub_two (by decide) C,
    exists_colorful_copy_completeBipartiteGraph_kneserGraph_fin (by decide) (by decide) hopt,
    fun ⟨f, hf⟩ ↦ not_injective_remarkColoring_completeTripartite (by decide) (by decide)
      (by decide) (by decide) (by decide) f ((Copy.isColorful_iff f C).mp hf)⟩

/-- Joint non-vacuity witness on `kneserGraph (Fin 6) 2`: `remarkColoring 6` is optimal with
`1` non-star-shaped color class, admits colorful copies of `K_{2, 2}` and `K_{1, 1, 1}`, and
admits no colorful copy of `K_{2, 1, 1}`. -/
theorem exists_joint_nonvacuity_witness_fin_six :
    ∃ C : (kneserGraph (Fin 6) 2).Coloring (Fin 4),
      C = remarkColoring 6 (by decide) ∧
        Coloring.IsOptimal C ∧
        (nonStarShapedColorClasses C).encard = 1 ∧
        (∃ f : Copy (completeBipartiteGraph (Fin 2) (Fin 2)) (kneserGraph (Fin 6) 2),
          Copy.IsColorful f C) ∧
        (∃ f : Copy (completeMultipartiteGraph
            (fun i : Fin 3 ↦ match i with | 0 => Fin 1 | 1 => Fin 1 | 2 => Fin 1))
            (kneserGraph (Fin 6) 2),
          Copy.IsColorful f C) ∧
        ¬ ∃ f : Copy (completeMultipartiteGraph
            (fun i : Fin 3 ↦ match i with | 0 => Fin 2 | 1 => Fin 1 | 2 => Fin 1))
            (kneserGraph (Fin 6) 2),
          Copy.IsColorful f C := by
  let C : (kneserGraph (Fin 6) 2).Coloring (Fin 4) := remarkColoring 6 (by decide)
  have hopt : Coloring.IsOptimal C :=
    (Coloring.isOptimal_iff C).mpr (remarkColoring_colorClasses_encard (by decide))
  refine ⟨C, rfl, hopt,
    nonStarShapedColorClasses_encard_eq_one_of_fin_sub_two (by decide) C,
    exists_colorful_copy_completeBipartiteGraph_kneserGraph_fin (by decide) (by decide) hopt,
    exists_colorful_copy_completeTripartite_kneserGraph_fin (by decide) hopt,
    fun ⟨f, hf⟩ ↦ not_injective_remarkColoring_completeTripartite (by decide) (by decide)
      (by decide) (by decide) (by decide) f ((Copy.isColorful_iff f C).mp hf)⟩

end NonVacuityWitnesses

end Papers.arxiv_2201_05605
