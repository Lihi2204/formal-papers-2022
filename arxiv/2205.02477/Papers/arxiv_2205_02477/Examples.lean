module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Yao, Mingjun Zhang, Sihua Yang,
   Guoxing Wang, "New Techniques Based On Odd-Edge Total Colorings In Topological Cryptosystem",
   arXiv:2205.02477, https://arxiv.org/abs/2205.02477. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02477.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Fintype.Perm

import Mathlib.Tactic.FinCases

/-!
# Concrete Examples, Complementary Matchings, and Small-Graph Witnesses

Concrete numerical examples, complementary caterpillar and complex-graph characterizations
(Problems 1–2), and explicit set-ordered odd-edge $W$-magic total labeling and coloring witnesses
on stars, `pathGraph 3`, and `cycleGraph 4` for `arXiv:2205.02477`.

## Main declarations

* **Section 1.2 Topcode-matrices & strings**: `topcodeB1`, `topcodeB10`, `topcodeB1_ne_topcodeB10`,
  `topcodeB1_isEvaluated`, `topcodeB10_isEvaluated`, `topcodeB1_topcodeB10_team`, `s1Str`, `s2Str`,
  `s1'Str`, `s2'Str`, `card_perm_fin30`, `compound_string_byte_count`.
* **Section 1.5 Caterpillars & complex graphs**: `catA1Deg`, `catB1Deg`,
  `catA1Deg_catB1Deg_uniformLeafComplement`, `catA1Deg_catB1Deg_leafComplement`,
  `catA1Deg_catB1Deg_universalCaterpillar`, `complexCatA2`, `complexCatB2`,
  `complexCatA2_signedLeafDegree`, `complexCatB2_signedLeafDegree`,
  `complexCatB2_signedLeafDegree_rev`.
* **Problem 1 & Problem 2 characterizations**: `uniformLeafComplement_iff_degree_inl`,
  `LeafComplement.sum_degree_inl_add`, `leafComplement_iff_multiset_map_int`,
  `leafComplement_iff_card_filter`, `leafComplement_iff_caterpillar_degree`,
  `UniformComplementComplexMatching.card_eq`,
  `UniformComplementComplexMatching.sum_signedDegree_add`,
  `uniformComplementComplexMatching_iff_multiset_map`,
  `uniformComplementComplexMatching_iff_card_filter`, `complexCycle4`, `complexStar4`,
  `complexCycle4_star4_matching`.
* **Star, path, and cycle $W$-magic witnesses**: `starX`, `starY`, `starDiffLabeling`,
  `starMagicLabeling`, `starDiffColoring`, `exists_starGraph_setOrderedOddEdgeWMagicTotalLabeling`,
  `path3X`, `path3Y`, `path3DiffLabeling`, `path3MagicLabeling`, `path3DiffColoring`,
  `exists_pathGraph3_setOrderedOddEdgeWMagicTotalLabeling`, `cycle4X`, `cycle4Y`,
  `cycle4GracefulDiffLabeling`, `cycle4EdgeDiffLabeling`, `cycle4EdgeMagicLabeling`,
  `cycle4FelicitousDiffLabeling`, `cycle4DiffColoring`,
  `exists_cycleGraph4_setOrderedOddEdgeWMagicTotalLabeling`.

## Source correspondence

Corresponds to Section 1.2 (`exa:first-example-11`, Eqs. (1)–(4), `exa:8888888888`),
Section 1.5 (`fig:maomao-degree-sequence`, `fig:12-maomao-degree-sequence`, `problem:99999`,
`problem:complement-complex-graphic-matching`), and star/small-graph $W$-magic examples
(`L507–591`, Section 2.2) of `arXiv:2205.02477`
(`arXiv-odd-edge-4-magic-new.tex`, ending at `\end{document}`).

## Formalization Notes

* In Section 1.2 `Pro-1` (`L237`), the vertex-label set of $B_{10}$ omits `7`, though `7` occurs
  in column `1` (`yVec 0 = 7`) and column `2` (`xVec 1 = 7`) of $T_{code}(B_{10})$ and also in
  $B_1$ (while $s_1, s_2$ have 43 digits and $s'_1, s'_2$ have 44 digits).
* In Section 1.5 (`L352`), the matching between $A_2$ and $B_2$ prints `y_5 ↔ x_1` where
  `y_6 ↔ x_1` is meant, and $B_2$'s leaf-degree sequence `(-2, 8, 5, 8, 5, -1)` reverses the
  spine indexing of $B_1$'s `(1, 5, 8, 5, 8, 2)`.
-/

@[expose] public section

namespace Papers.arxiv_2205_02477

open SimpleGraph

/-! ### 1. Topcode-Matrices and Number-Based Strings -/

section TopcodeExamples

/-- The `3 × 10` Topcode-matrix `T_{code}(B_1)`. -/
def topcodeB1 : TopcodeMatrix 10 where
  xVec := ![6, 6, 6, 11, 2, 4, 15, 0, 2, 0]
  eVec := ![1, 3, 5, 7, 9, 11, 13, 15, 17, 19]
  yVec := ![7, 9, 11, 4, 11, 15, 2, 15, 19, 19]

/-- The `3 × 10` Topcode-matrix `T_{code}(B_{10})`. -/
def topcodeB10 : TopcodeMatrix 10 where
  xVec := ![8, 7, 13, 12, 8, 3, 16, 1, 1, 1]
  eVec := ![1, 3, 5, 7, 9, 11, 13, 15, 17, 19]
  yVec := ![7, 10, 8, 5, 17, 14, 3, 16, 18, 20]

theorem topcodeB1_ne_topcodeB10 : topcodeB1 ≠ topcodeB10 := by
  intro h
  have hx : topcodeB1.xVec 0 = topcodeB10.xVec 0 := congrArg (fun T ↦ T.xVec 0) h
  simp [topcodeB1, topcodeB10] at hx

private lemma oddInterval_ten_mem {n : ℕ} (hn : n ∈ oddInterval 10) :
    n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨
      n = 11 ∨ n = 13 ∨ n = 15 ∨ n = 17 ∨ n = 19 := by
  rw [mem_oddInterval_iff] at hn
  obtain ⟨⟨k, rfl⟩, hlt⟩ := hn
  omega

theorem range_topcodeB1_eVec : Set.range topcodeB1.eVec = oddInterval 10 := by
  ext n
  constructor
  · rintro ⟨i, rfl⟩
    rw [mem_oddInterval_iff]
    fin_cases i <;> decide
  · intro hn
    rcases oddInterval_ten_mem hn with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩

theorem range_topcodeB10_eVec : Set.range topcodeB10.eVec = oddInterval 10 := by
  have he : topcodeB10.eVec = topcodeB1.eVec := rfl
  rw [he, range_topcodeB1_eVec]

theorem topcodeB1_isEvaluated :
    topcodeB1.IsEvaluated (fun x y ↦ Int.natAbs ((x : ℤ) - y)) := by
  rw [TopcodeMatrix.isEvaluated_def]
  intro i
  fin_cases i <;> decide

theorem topcodeB10_isEvaluated :
    topcodeB10.IsEvaluated (fun x y ↦ Int.natAbs ((x : ℤ) - y)) := by
  rw [TopcodeMatrix.isEvaluated_def]
  intro i
  fin_cases i <;> decide

theorem topcodeB1_topcodeB10_team :
    IsMTupleTopcodeTeam ![topcodeB1, topcodeB10]
      ![.gracefulDifference, .gracefulDifference] ![0, 0] 20 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i
    · exact range_topcodeB1_eVec
    · exact range_topcodeB10_eVec
  · intro i j
    fin_cases i
    · change WMagicEq .gracefulDifference 0 (topcodeB1.xVec j) (topcodeB1.yVec j)
        (topcodeB1.eVec j)
      rw [wMagicEq_gracefulDifference]; fin_cases j <;> decide
    · change WMagicEq .gracefulDifference 0 (topcodeB10.xVec j) (topcodeB10.yVec j)
        (topcodeB10.eVec j)
      rw [wMagicEq_gracefulDifference]; fin_cases j <;> decide

theorem topcodeB1_vertexLabels_union_topcodeB10 :
    (Set.range topcodeB1.xVec ∪ Set.range topcodeB1.yVec) ∪
      (Set.range topcodeB10.xVec ∪ Set.range topcodeB10.yVec) = Set.Icc 0 20 := by
  ext n
  simp only [Set.mem_union, Set.mem_range, Set.mem_Icc, zero_le, true_and]
  constructor
  · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (⟨i, rfl⟩ | ⟨i, rfl⟩)) <;>
      fin_cases i <;> decide
  · intro hle
    interval_cases n
    · exact Or.inl (Or.inl ⟨7, rfl⟩)
    · exact Or.inr (Or.inl ⟨7, rfl⟩)
    · exact Or.inl (Or.inl ⟨4, rfl⟩)
    · exact Or.inr (Or.inl ⟨5, rfl⟩)
    · exact Or.inl (Or.inl ⟨5, rfl⟩)
    · exact Or.inr (Or.inr ⟨3, rfl⟩)
    · exact Or.inl (Or.inl ⟨0, rfl⟩)
    · exact Or.inl (Or.inr ⟨0, rfl⟩)
    · exact Or.inr (Or.inl ⟨0, rfl⟩)
    · exact Or.inl (Or.inr ⟨1, rfl⟩)
    · exact Or.inr (Or.inr ⟨1, rfl⟩)
    · exact Or.inl (Or.inl ⟨3, rfl⟩)
    · exact Or.inr (Or.inl ⟨3, rfl⟩)
    · exact Or.inr (Or.inl ⟨2, rfl⟩)
    · exact Or.inr (Or.inr ⟨5, rfl⟩)
    · exact Or.inl (Or.inl ⟨6, rfl⟩)
    · exact Or.inr (Or.inl ⟨6, rfl⟩)
    · exact Or.inr (Or.inr ⟨4, rfl⟩)
    · exact Or.inr (Or.inr ⟨8, rfl⟩)
    · exact Or.inl (Or.inr ⟨8, rfl⟩)
    · exact Or.inr (Or.inr ⟨9, rfl⟩)

/-- Public-key topological number-based string `s_1` from `topcodeB1`. -/
def s1Str : String := "7191136654117611915211241315191515017191020"

/-- Public-key topological number-based string `s_2` from `topcodeB1`. -/
def s2Str : String := "0219191701515191513421121591167114566311917"

/-- Private-key topological number-based string `s'_1` from `topcodeB10`. -/
def s1'Str : String := "71108287551771312914311831316181516117201911"

/-- Private-key topological number-based string `s'_2` from `topcodeB10`. -/
def s2'Str : String := "11911172018151631316311812914177137558381107"

theorem s1Str_length : s1Str.length = 43 := by decide
theorem s2Str_length : s2Str.length = 43 := by decide
theorem s1'Str_length : s1'Str.length = 44 := by decide
theorem s2'Str_length : s2'Str.length = 44 := by decide

theorem s1Str_utf8ByteSize : s1Str.utf8ByteSize = 43 := by decide
theorem s2Str_utf8ByteSize : s2Str.utf8ByteSize = 43 := by decide

theorem strings_pairwise_ne :
    s1Str ≠ s2Str ∧ s1Str ≠ s1'Str ∧ s1Str ≠ s2'Str ∧
      s2Str ≠ s1'Str ∧ s2Str ≠ s2'Str ∧ s1'Str ≠ s2'Str := by
  decide

theorem card_perm_fin30 : Fintype.card (Equiv.Perm (Fin 30)) = Nat.factorial 30 := by
  rw [Fintype.card_perm, Fintype.card_fin]

theorem compound_string_byte_count :
    s1Str.length * Fintype.card (Equiv.Perm (Fin 30)) = 43 * Nat.factorial 30 := by
  rw [s1Str_length, card_perm_fin30]

end TopcodeExamples

/-! ### 2. Complementary Caterpillars, Complex Graphs, and Problems 1–2 -/

section CaterpillarsAndComplexMatching

/-- Leaf-degree sequence along the `6`-vertex spine of caterpillar `A_1`. -/
def catA1Deg : Fin 6 → ℕ := ![7, 3, 0, 3, 0, 6]

/-- Leaf-degree sequence along the `6`-vertex spine of caterpillar `B_1`. -/
def catB1Deg : Fin 6 → ℕ := ![1, 5, 8, 5, 8, 2]

theorem catA1Deg_catB1Deg_uniformLeafComplement :
    UniformLeafComplement catA1Deg catB1Deg 8 := by
  rw [uniformLeafComplement_def]
  intro i
  fin_cases i <;> decide

theorem catA1Deg_catB1Deg_leafComplement :
    LeafComplement catA1Deg catB1Deg 8 :=
  catA1Deg_catB1Deg_uniformLeafComplement.leafComplement

theorem catA1Deg_catB1Deg_universalCaterpillar :
    UniversalCaterpillar catA1Deg catB1Deg (fun _ ↦ 8) := by
  rw [universalCaterpillar_def]
  exact catA1Deg_catB1Deg_uniformLeafComplement

/-- Complex caterpillar `A_2` on `caterpillarGraph catA1Deg` with imaginary spine vertices
`1, 3`. -/
def complexCatA2 : ComplexGraph (Fin 6 ⊕ (Σ i : Fin 6, Fin (catA1Deg i))) where
  graph := caterpillarGraph catA1Deg
  realSet := ({Sum.inl 1, Sum.inl 3} : Set _)ᶜ
  imagSet := {Sum.inl 1, Sum.inl 3}
  disjoint := disjoint_compl_left
  union_univ := Set.compl_union_self _
  real_nonempty := ⟨Sum.inl 0, by simp⟩
  imag_nonempty := ⟨Sum.inl 1, by simp⟩
  imag_degree_pos := fun v hv ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨Sum.inl 0, by simp [pathGraph_adj]⟩
    · exact ⟨Sum.inl 2, by simp [pathGraph_adj]⟩

/-- Complex caterpillar `B_2` on `caterpillarGraph catB1Deg` with imaginary spine vertices
`0, 5`. -/
def complexCatB2 : ComplexGraph (Fin 6 ⊕ (Σ i : Fin 6, Fin (catB1Deg i))) where
  graph := caterpillarGraph catB1Deg
  realSet := ({Sum.inl 0, Sum.inl 5} : Set _)ᶜ
  imagSet := {Sum.inl 0, Sum.inl 5}
  disjoint := disjoint_compl_left
  union_univ := Set.compl_union_self _
  real_nonempty := ⟨Sum.inl 1, by simp⟩
  imag_nonempty := ⟨Sum.inl 0, by simp⟩
  imag_degree_pos := fun v hv ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨Sum.inl 1, by simp [pathGraph_adj]⟩
    · exact ⟨Sum.inl 4, by simp [pathGraph_adj]⟩

theorem complexCatA2_signedLeafDegree :
    ComplexGraph.signedLeafDegree catA1Deg complexCatA2 = ![7, -3, 0, -3, 0, 6] := by
  classical
  ext i
  rw [ComplexGraph.signedLeafDegree_eq_of_caterpillar catA1Deg complexCatA2 (by decide)
    (fun h ↦ by cases h) (fun _ ↦ ⟨by decide, by decide⟩) rfl i]
  fin_cases i <;> dsimp only <;> split_ifs with h
  all_goals first
    | rfl
    | (simp only [complexCatA2, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sum.inl.injEq] at h
       exact absurd h (by decide))

theorem complexCatB2_signedLeafDegree :
    ComplexGraph.signedLeafDegree catB1Deg complexCatB2 = ![-1, 5, 8, 5, 8, -2] := by
  classical
  ext i
  rw [ComplexGraph.signedLeafDegree_eq_of_caterpillar catB1Deg complexCatB2 (by decide)
    (fun h ↦ by cases h) (fun _ ↦ ⟨by decide, by decide⟩) rfl i]
  fin_cases i <;> dsimp only <;> split_ifs with h
  all_goals first
    | rfl
    | (simp only [complexCatB2, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sum.inl.injEq] at h
       exact absurd h (by decide))

theorem complexCatB2_signedLeafDegree_rev :
    (fun i : Fin 6 ↦ ComplexGraph.signedLeafDegree catB1Deg complexCatB2 (Fin.rev i)) =
      ![-2, 8, 5, 8, 5, -1] := by
  ext i
  rw [complexCatB2_signedLeafDegree]
  fin_cases i <;> rfl

theorem catA1Deg_catB1Deg_rev_leafComplement :
    LeafComplement catA1Deg (catB1Deg ∘ Fin.rev) 8 := by
  let σ : Equiv.Perm (Fin 6) :=
    { toFun := ![5, 2, 1, 4, 3, 0]
      invFun := ![5, 2, 1, 4, 3, 0]
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  refine ⟨σ, fun i ↦ ?_⟩
  fin_cases i <;> decide

private lemma exists_equiv_of_multiset_map_eq {V W α : Type*} [Fintype V] [Fintype W]
    {f : V → α} {g : W → α}
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : V ≃ W, ∀ v : V, f v = g (e v) := by
  classical
  have hcard : ∀ y : α,
      Fintype.card {v : V // f v = y} = Fintype.card {w : W // g w = y} := by
    intro y
    have hcnt := congrArg (Multiset.count y) h
    simp only [Multiset.count_map] at hcnt
    have hL : Fintype.card {v : V // f v = y} =
        (Finset.univ.val.filter fun v : V ↦ y = f v).card := by
      rw [Fintype.card_subtype, Finset.card_def]
      congr 1
      exact Multiset.filter_congr (fun v _ ↦ eq_comm)
    have hR : Fintype.card {w : W // g w = y} =
        (Finset.univ.val.filter fun w : W ↦ y = g w).card := by
      rw [Fintype.card_subtype, Finset.card_def]
      congr 1
      exact Multiset.filter_congr (fun w _ ↦ eq_comm)
    rw [hL, hR, hcnt]
  let eFiber : (Σ y : α, {v : V // f v = y}) ≃ (Σ y : α, {w : W // g w = y}) :=
    Equiv.sigmaCongrRight fun y ↦ Fintype.equivOfCardEq (hcard y)
  let e : V ≃ W :=
    (Equiv.sigmaFiberEquiv f).symm.trans (eFiber.trans (Equiv.sigmaFiberEquiv g))
  refine ⟨e, fun v ↦ ?_⟩
  have hw : (eFiber ⟨f v, ⟨v, rfl⟩⟩).2.1 = e v := rfl
  rw [← hw]
  exact (eFiber ⟨f v, ⟨v, rfl⟩⟩).2.2.symm

private lemma multiset_map_comp_equiv {V W α : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (g : W → α) :
    Multiset.map (fun v : V ↦ g (e v)) Finset.univ.val = Multiset.map g Finset.univ.val := by
  have hmap : Multiset.map e Finset.univ.val = (Finset.univ : Finset W).val :=
    congrArg Finset.val (Finset.map_univ_equiv e)
  change Multiset.map (g ∘ e) Finset.univ.val = Multiset.map g Finset.univ.val
  rw [← Multiset.map_map g e Finset.univ.val, hmap]

/-- Uniform `M`-leaf complementarity in terms of spine vertex degrees of `caterpillarGraph a` and
`caterpillarGraph b`. -/
theorem uniformLeafComplement_iff_degree_inl {r : ℕ} (a b : Fin r → ℕ) (M : ℕ) :
    UniformLeafComplement a b M ↔
      ∀ i : Fin r,
        (caterpillarGraph a).degree (.inl i) + (caterpillarGraph b).degree (.inl i) =
          2 * (pathGraph r).degree i + M := by
  rw [uniformLeafComplement_def]
  refine forall_congr' fun i ↦ ?_
  rw [degree_caterpillarGraph_inl a i, degree_caterpillarGraph_inl b i]
  omega

/-- Spine degree-sum identity for any pair of `r`-spine parameterized caterpillars (`1 ≤ r`). -/
theorem caterpillarGraph_sum_degree_inl_add {r : ℕ} (a b : Fin r → ℕ) (hr : 1 ≤ r) :
    (∑ i : Fin r, (caterpillarGraph a).degree (.inl i)) +
      (∑ i : Fin r, (caterpillarGraph b).degree (.inl i)) =
      4 * (r - 1) + (∑ i : Fin r, a i + ∑ i : Fin r, b i) := by
  have ha := sum_degree_inl_caterpillarGraph a hr
  have hb := sum_degree_inl_caterpillarGraph b hr
  have hea := card_edgeFinset_caterpillarGraph a hr
  have heb := card_edgeFinset_caterpillarGraph b hr
  omega

/-- Total leaf-count identity for `M`-leaf complementary caterpillars. -/
theorem LeafComplement.sum_add_eq {r : ℕ} {a b : Fin r → ℕ} {M : ℕ}
    (h : LeafComplement a b M) :
    ∑ i : Fin r, a i + ∑ i : Fin r, b i = r * M := by
  obtain ⟨σ, hσ⟩ := h
  calc
    ∑ i : Fin r, a i + ∑ i : Fin r, b i
        = ∑ i : Fin r, a i + ∑ i : Fin r, b (σ i) := by
          rw [Equiv.sum_comp σ b]
    _ = ∑ i : Fin r, (a i + b (σ i)) := by rw [Finset.sum_add_distrib]
    _ = ∑ _i : Fin r, M := Finset.sum_congr rfl fun i _ ↦ hσ i
    _ = r * M := by simp [smul_eq_mul]

/-- Total edge-count identity for `M`-leaf complementary caterpillars (`1 ≤ r`). -/
theorem LeafComplement.card_edgeFinset_add {r : ℕ} {a b : Fin r → ℕ} {M : ℕ}
    (h : LeafComplement a b M) (hr : 1 ≤ r) :
    (caterpillarGraph a).edgeFinset.card + (caterpillarGraph b).edgeFinset.card =
      2 * (r - 1) + r * M := by
  have hea := card_edgeFinset_caterpillarGraph a hr
  have heb := card_edgeFinset_caterpillarGraph b hr
  have hsum := h.sum_add_eq
  omega

/-- Spine degree-sum identity for `M`-leaf complementary caterpillars (`1 ≤ r`). -/
theorem LeafComplement.sum_degree_inl_add {r : ℕ} {a b : Fin r → ℕ} {M : ℕ}
    (h : LeafComplement a b M) (hr : 1 ≤ r) :
    (∑ i : Fin r, (caterpillarGraph a).degree (.inl i)) +
      (∑ i : Fin r, (caterpillarGraph b).degree (.inl i)) =
      r * M + 4 * (r - 1) := by
  rw [caterpillarGraph_sum_degree_inl_add a b hr, h.sum_add_eq]
  omega

/-- Exact multiset characterization of `M`-leaf complementary caterpillars. -/
theorem leafComplement_iff_multiset_map_int {r : ℕ} (a b : Fin r → ℕ) (M : ℕ) :
    LeafComplement a b M ↔
      Multiset.map (fun i : Fin r ↦ (a i : ℤ)) Finset.univ.val =
        Multiset.map (fun j : Fin r ↦ (M : ℤ) - b j) Finset.univ.val := by
  rw [leafComplement_def]
  constructor
  · rintro ⟨σ, hσ⟩
    have hfun : (fun i : Fin r ↦ (a i : ℤ)) =
        fun i : Fin r ↦ (M : ℤ) - b (σ i) := funext fun i ↦ by
      have hi := hσ i
      omega
    rw [hfun]
    exact multiset_map_comp_equiv σ (fun j : Fin r ↦ (M : ℤ) - b j)
  · intro h
    obtain ⟨σ, hσ⟩ := exists_equiv_of_multiset_map_eq h
    refine ⟨σ, fun i ↦ ?_⟩
    have hi := hσ i
    omega

/-- Exact fiber-cardinality characterization of `M`-leaf complementary caterpillars. -/
theorem leafComplement_iff_card_filter {r : ℕ} (a b : Fin r → ℕ) (M : ℕ) :
    LeafComplement a b M ↔
      ∀ k : ℕ,
        (Finset.univ.filter fun i : Fin r ↦ a i = k).card =
          (Finset.univ.filter fun j : Fin r ↦ b j + k = M).card := by
  rw [leafComplement_iff_multiset_map_int]
  constructor
  · intro h k
    have hcnt := congrArg (Multiset.count (k : ℤ)) h
    simp only [Multiset.count_map] at hcnt
    have hL : (Finset.univ.filter fun i : Fin r ↦ a i = k).card =
        (Finset.univ.val.filter fun i : Fin r ↦ (k : ℤ) = (a i : ℤ)).card := by
      rw [Finset.card_def, Finset.filter_val]
      exact congrArg Multiset.card (Multiset.filter_congr fun i _ ↦ by omega)
    have hR : (Finset.univ.filter fun j : Fin r ↦ b j + k = M).card =
        (Finset.univ.val.filter fun j : Fin r ↦ (k : ℤ) = (M : ℤ) - b j).card := by
      rw [Finset.card_def, Finset.filter_val]
      exact congrArg Multiset.card (Multiset.filter_congr fun j _ ↦ by omega)
    rw [hL, hR, hcnt]
  · intro h
    have hb_le : ∀ j : Fin r, b j ≤ M := by
      let S : Finset ℕ := Finset.univ.image a
      have hdisj : (S : Set ℕ).PairwiseDisjoint
          (fun k ↦ Finset.univ.filter fun j : Fin r ↦ b j + k = M) := by
        intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact hne (by omega)
      have hsumL : ∑ k ∈ S, (Finset.univ.filter fun i : Fin r ↦ a i = k).card = r := by
        have hpart : Finset.biUnion S (fun k ↦ Finset.univ.filter fun i : Fin r ↦ a i = k) =
            Finset.univ := by
          ext i
          simp [S]
        have hdisjL : (S : Set ℕ).PairwiseDisjoint
            (fun k ↦ Finset.univ.filter fun i : Fin r ↦ a i = k) := by
          intro k₁ _ k₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          exact hne (hi₁.symm.trans hi₂)
        rw [← Finset.card_biUnion hdisjL, hpart, Finset.card_univ, Fintype.card_fin]
      have hbi : (Finset.biUnion S
          (fun k ↦ Finset.univ.filter fun j : Fin r ↦ b j + k = M)).card = r := by
        rw [Finset.card_biUnion hdisj]
        calc
          ∑ k ∈ S, (Finset.univ.filter fun j : Fin r ↦ b j + k = M).card
              = ∑ k ∈ S, (Finset.univ.filter fun i : Fin r ↦ a i = k).card :=
                Finset.sum_congr rfl fun k _ ↦ (h k).symm
          _ = r := hsumL
      have huniv : Finset.biUnion S
          (fun k ↦ Finset.univ.filter fun j : Fin r ↦ b j + k = M) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [hbi, Fintype.card_fin]
      intro j
      have hj : j ∈ Finset.biUnion S
          (fun k ↦ Finset.univ.filter fun j : Fin r ↦ b j + k = M) := by
        rw [huniv]; exact Finset.mem_univ j
      rcases Finset.mem_biUnion.mp hj with ⟨k, _, hjk⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjk
      omega
    ext z
    simp only [Multiset.count_map]
    by_cases hz : 0 ≤ z
    · lift z to ℕ using hz
      have hk := h z
      have hL : (Finset.univ.val.filter fun i : Fin r ↦ (z : ℤ) = (a i : ℤ)).card =
          (Finset.univ.filter fun i : Fin r ↦ a i = z).card := by
        rw [Finset.card_def, Finset.filter_val]
        exact congrArg Multiset.card (Multiset.filter_congr fun i _ ↦ by omega)
      have hR : (Finset.univ.val.filter fun j : Fin r ↦ (z : ℤ) = (M : ℤ) - b j).card =
          (Finset.univ.filter fun j : Fin r ↦ b j + z = M).card := by
        rw [Finset.card_def, Finset.filter_val]
        exact congrArg Multiset.card (Multiset.filter_congr fun j _ ↦ by omega)
      rw [hL, hR, hk]
    · have hL : (Finset.univ.val.filter fun i : Fin r ↦ z = (a i : ℤ)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro i _
        omega
      have hR : (Finset.univ.val.filter fun j : Fin r ↦ z = (M : ℤ) - b j).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro j _
        have hbj := hb_le j
        omega
      rw [hL, hR]

/-- Exact characterization of `LeafComplement` directly in terms of spine vertex degrees of
`caterpillarGraph a` and `caterpillarGraph b`. -/
theorem leafComplement_iff_caterpillar_degree {r : ℕ} (a b : Fin r → ℕ) (M : ℕ) :
    LeafComplement a b M ↔
      ∃ σ : Equiv.Perm (Fin r), ∀ i : Fin r,
        ((caterpillarGraph a).degree (.inl i) - (pathGraph r).degree i) +
          ((caterpillarGraph b).degree (.inl (σ i)) - (pathGraph r).degree (σ i)) = M := by
  rw [leafComplement_def]
  constructor <;> rintro ⟨σ, hσ⟩ <;> refine ⟨σ, fun i ↦ ?_⟩
  · have hi := hσ i
    rw [degree_caterpillarGraph_inl a i, degree_caterpillarGraph_inl b (σ i)]
    omega
  · have hi := hσ i
    rw [degree_caterpillarGraph_inl a i, degree_caterpillarGraph_inl b (σ i)] at hi
    omega

/-- Matched `ComplexGraph`s in a uniform `M`-complement matching have equal vertex counts. -/
theorem UniformComplementComplexMatching.card_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : ComplexGraph V} {J : ComplexGraph W} {M : ℤ}
    (h : UniformComplementComplexMatching G J M) :
    Fintype.card V = Fintype.card W := by
  obtain ⟨e, _⟩ := h
  exact Fintype.card_congr e

/-- Necessary signed-degree sum identity for `UniformComplementComplexMatching`. -/
theorem UniformComplementComplexMatching.sum_signedDegree_add {V W : Type*}
    [Fintype V] [Fintype W] {G : ComplexGraph V} {J : ComplexGraph W} {M : ℤ}
    (h : UniformComplementComplexMatching G J M) :
    ∑ v : V, G.signedDegree v + ∑ w : W, J.signedDegree w = (Fintype.card V : ℤ) * M := by
  obtain ⟨e, he⟩ := h
  calc
    ∑ v : V, G.signedDegree v + ∑ w : W, J.signedDegree w
        = ∑ v : V, G.signedDegree v + ∑ v : V, J.signedDegree (e v) := by
          rw [Equiv.sum_comp e J.signedDegree]
    _ = ∑ v : V, (G.signedDegree v + J.signedDegree (e v)) := by
          rw [Finset.sum_add_distrib]
    _ = ∑ _v : V, M := Finset.sum_congr rfl fun v _ ↦ he v
    _ = (Fintype.card V : ℤ) * M := by simp

/-- Exact multiset bijection characterization of `UniformComplementComplexMatching`. -/
theorem uniformComplementComplexMatching_iff_multiset_map {V W : Type*}
    [Fintype V] [Fintype W] (G : ComplexGraph V) (J : ComplexGraph W) (M : ℤ) :
    UniformComplementComplexMatching G J M ↔
      Multiset.map G.signedDegree Finset.univ.val =
        Multiset.map (fun w : W ↦ M - J.signedDegree w) Finset.univ.val := by
  rw [uniformComplementComplexMatching_def]
  constructor
  · rintro ⟨e, he⟩
    have hfun : G.signedDegree = fun v : V ↦ M - J.signedDegree (e v) := funext fun v ↦ by
      have hv := he v
      omega
    rw [hfun]
    exact multiset_map_comp_equiv e (fun w : W ↦ M - J.signedDegree w)
  · intro h
    obtain ⟨e, he⟩ := exists_equiv_of_multiset_map_eq h
    refine ⟨e, fun v ↦ ?_⟩
    have hv := he v
    omega

/-- Exact fiber-cardinality characterization of `UniformComplementComplexMatching`. -/
theorem uniformComplementComplexMatching_iff_card_filter {V W : Type*}
    [Fintype V] [Fintype W] (G : ComplexGraph V) (J : ComplexGraph W) (M : ℤ) :
    UniformComplementComplexMatching G J M ↔
      ∀ k : ℤ,
        (Finset.univ.filter fun v : V ↦ G.signedDegree v = k).card =
          (Finset.univ.filter fun w : W ↦ k + J.signedDegree w = M).card := by
  rw [uniformComplementComplexMatching_iff_multiset_map]
  constructor
  · intro h k
    have hcnt := congrArg (Multiset.count k) h
    simp only [Multiset.count_map] at hcnt
    have hL : (Finset.univ.filter fun v : V ↦ G.signedDegree v = k).card =
        (Finset.univ.val.filter fun v : V ↦ k = G.signedDegree v).card := by
      rw [Finset.card_def, Finset.filter_val]
      exact congrArg Multiset.card (Multiset.filter_congr fun v _ ↦ eq_comm)
    have hR : (Finset.univ.filter fun w : W ↦ k + J.signedDegree w = M).card =
        (Finset.univ.val.filter fun w : W ↦ k = M - J.signedDegree w).card := by
      rw [Finset.card_def, Finset.filter_val]
      exact congrArg Multiset.card (Multiset.filter_congr fun w _ ↦ by omega)
    rw [hL, hR, hcnt]
  · intro h
    ext k
    simp only [Multiset.count_map]
    have hk := h k
    have hL : (Finset.univ.val.filter fun v : V ↦ k = G.signedDegree v).card =
        (Finset.univ.filter fun v : V ↦ G.signedDegree v = k).card := by
      rw [Finset.card_def, Finset.filter_val]
      exact congrArg Multiset.card (Multiset.filter_congr fun v _ ↦ eq_comm)
    have hR : (Finset.univ.val.filter fun w : W ↦ k = M - J.signedDegree w).card =
        (Finset.univ.filter fun w : W ↦ k + J.signedDegree w = M).card := by
      rw [Finset.card_def, Finset.filter_val]
      exact congrArg Multiset.card (Multiset.filter_congr fun w _ ↦ by omega)
    rw [hL, hR, hk]

/-- Nontrivial complex graph on `cycleGraph 4` with real vertices `{0, 1, 2}` and imaginary
vertex `{3}`. -/
def complexCycle4 : ComplexGraph (Fin 4) where
  graph := cycleGraph 4
  realSet := {0, 1, 2}
  imagSet := {3}
  disjoint := Set.disjoint_left.mpr fun x hx hy ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    omega
  union_univ := by
    ext x
    fin_cases x <;> simp
  real_nonempty := ⟨0, by simp⟩
  imag_nonempty := ⟨3, rfl⟩
  imag_degree_pos := fun v hv ↦ by
    rw [Set.mem_singleton_iff] at hv
    subst hv
    exact ⟨0, by decide⟩

@[simp]
lemma complexCycle4_graph : complexCycle4.graph = cycleGraph 4 := rfl

@[simp]
lemma complexCycle4_realSet : complexCycle4.realSet = ({0, 1, 2} : Set (Fin 4)) := rfl

@[simp]
lemma complexCycle4_imagSet : complexCycle4.imagSet = ({3} : Set (Fin 4)) := rfl

/-- Nontrivial complex graph on `starGraph (0 : Fin 4)` with real center `{0}` and imaginary
leaves `{1, 2, 3}`. -/
def complexStar4 : ComplexGraph (Fin 4) where
  graph := starGraph (0 : Fin 4)
  realSet := {0}
  imagSet := {1, 2, 3}
  disjoint := Set.disjoint_left.mpr fun x hx hy ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    omega
  union_univ := by
    ext x
    fin_cases x <;> simp
  real_nonempty := ⟨0, rfl⟩
  imag_nonempty := ⟨1, by simp⟩
  imag_degree_pos := fun v hv ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> exact ⟨0, by decide⟩

theorem complexCycle4_signedDegree : complexCycle4.signedDegree = ![2, 2, 2, -2] := by
  ext v
  have hdeg : ∀ u : Fin 4, (cycleGraph 4).degree u = 2 := fun u ↦
    cycleGraph_degree_three_le (n := 1) (v := u)
  fin_cases v <;> first
    | (change complexCycle4.signedDegree _ = 2
       rw [complexCycle4.signedDegree_of_mem_real (by simp [complexCycle4])]
       change (((cycleGraph 4).neighborSet _).ncard : ℤ) = 2
       rw [ncard_neighborSet, hdeg]; rfl)
    | (change complexCycle4.signedDegree 3 = -2
       rw [complexCycle4.signedDegree_of_mem_imag (by simp [complexCycle4])]
       change -(((cycleGraph 4).neighborSet 3).ncard : ℤ) = -2
       rw [ncard_neighborSet, hdeg 3]; rfl)

theorem complexStar4_signedDegree : complexStar4.signedDegree = ![3, -1, -1, -1] := by
  ext v
  fin_cases v
  · change complexStar4.signedDegree 0 = 3
    rw [complexStar4.signedDegree_of_mem_real (v := 0) (by simp [complexStar4])]
    change (((starGraph (0 : Fin 4)).neighborSet 0).ncard : ℤ) = 3
    rw [ncard_neighborSet, degree_starGraph_center]; decide
  all_goals
    rw [complexStar4.signedDegree_of_mem_imag (by simp [complexStar4])]
    change -(((starGraph (0 : Fin 4)).neighborSet _).ncard : ℤ) = -1
    rw [ncard_neighborSet, degree_starGraph_of_ne_center (by decide)]; rfl

theorem complexCycle4_not_iso_star4 : ¬ Nonempty (cycleGraph 4 ≃g starGraph (0 : Fin 4)) := by
  rintro ⟨e⟩
  have hdeg := e.symm.degree_eq 0
  have h0 : (starGraph (0 : Fin 4)).degree 0 = 3 := by simp [degree_starGraph_center]
  have hc : (cycleGraph 4).degree (e.symm 0) = 2 := cycleGraph_degree_three_le (n := 1)
  omega

theorem complexCycle4_star4_matching :
    UniformComplementComplexMatching complexCycle4 complexStar4 1 := by
  refine ⟨Equiv.addRight (1 : Fin 4), fun v ↦ ?_⟩
  rw [complexCycle4_signedDegree, complexStar4_signedDegree]
  fin_cases v <;> rfl

end CaterpillarsAndComplexMatching

/-! ### 3. Star, Path, and Cycle $W$-Magic Total Labeling and Coloring Witnesses -/

section SmallGraphWitnesses

/-- Center singleton part `{0}` of the canonical bipartition of `starGraph (0 : Fin (n + 1))`. -/
def starX (n : ℕ) : Set (Fin (n + 1)) := {0}

/-- Leaf complement part `{0}ᶜ` of the canonical bipartition of `starGraph (0 : Fin (n + 1))`. -/
def starY (n : ℕ) : Set (Fin (n + 1)) := {0}ᶜ

lemma isBipartitePartition_starGraph (n : ℕ) :
    IsBipartitePartition (starGraph (0 : Fin (n + 1))) (starX n) (starY n) where
  bipartite := IsBipartiteWith.starGraph (0 : Fin (n + 1))
  union_univ := Set.union_compl_self {0}

lemma ncard_edgeSet_starGraph (n : ℕ) :
    (starGraph (0 : Fin (n + 1))).edgeSet.ncard = n := by
  rw [edgeSet_ncard_eq_card_edgeFinset]
  have h := (isTree_starGraph (0 : Fin (n + 1))).card_edgeFinset
  rw [Fintype.card_fin] at h
  omega

private lemma starGraph_adj_sum_bounds {n : ℕ} {u v : Fin (n + 1)}
    (h : (starGraph (0 : Fin (n + 1))).Adj u v) :
    1 ≤ u.val + v.val ∧ u.val + v.val ≤ n := by
  rw [starGraph_adj] at h
  rcases h with ⟨hne, rfl | rfl⟩
  · have hpos : 0 < v.val := Nat.pos_of_ne_zero fun hv ↦ hne (Fin.ext hv.symm)
    have hlt := v.isLt
    simp only [Fin.val_zero]
    omega
  · have hpos : 0 < u.val := Nat.pos_of_ne_zero fun hu ↦ hne (Fin.ext hu)
    have hlt := u.isLt
    simp only [Fin.val_zero]
    omega

/-- Explicit set-ordered odd-edge graceful-difference and felicitous-difference total labeling on
`starGraph (0 : Fin (n + 1))` (`k = 0`). -/
def starDiffLabeling (n : ℕ) : TotalColoring (starGraph (0 : Fin (n + 1))) :=
  TotalColoring.mk'
    (fun v ↦ if v = 0 then 0 else 2 * v.val - 1)
    (fun u v _ ↦ 2 * (u.val + v.val) - 1)
    (fun u v _ ↦ by rw [Nat.add_comm u.val v.val])

/-- Explicit set-ordered odd-edge edge-magic and edge-difference total labeling on
`starGraph (0 : Fin (n + 1))` (`k = 2 * n`). -/
def starMagicLabeling (n : ℕ) : TotalColoring (starGraph (0 : Fin (n + 1))) :=
  TotalColoring.mk'
    (fun v ↦ if v = 0 then 0 else 2 * v.val - 1)
    (fun u v _ ↦ 2 * n + 1 - 2 * (u.val + v.val))
    (fun u v _ ↦ by rw [Nat.add_comm u.val v.val])

private lemma star_vertex_lt_and_setOrdered_and_inj (n : ℕ) (hn : 1 ≤ n) :
    (∀ v : Fin (n + 1), (if v = 0 then 0 else 2 * v.val - 1) < 2 * n) ∧
      IsSetOrdered (starX n) (starY n) (fun v : Fin (n + 1) ↦ if v = 0 then 0 else 2 * v.val - 1) ∧
      Function.Injective (fun v : Fin (n + 1) ↦ if v = 0 then 0 else 2 * v.val - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    by_cases hv : v = 0
    · simp only [hv, ↓reduceIte]; omega
    · simp only [hv, ↓reduceIte]
      have hlt := v.isLt
      omega
  · intro x hx y hy
    simp only [starX, starY, Set.mem_singleton_iff, Set.mem_compl_iff] at hx hy
    subst hx
    simp only [↓reduceIte, hy]
    have hypos : 0 < y.val := Nat.pos_of_ne_zero fun h0 ↦ hy (Fin.ext h0)
    omega
  · intro a b hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · exact ha.trans hb.symm
    · simp only [ha, ↓reduceIte, hb] at hab
      have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun h0 ↦ hb (Fin.ext h0)
      omega
    · simp only [ha, ↓reduceIte, hb] at hab
      have hapos : 0 < a.val := Nat.pos_of_ne_zero fun h0 ↦ ha (Fin.ext h0)
      omega
    · simp only [ha, ↓reduceIte, hb] at hab
      have hapos : 0 < a.val := Nat.pos_of_ne_zero fun h0 ↦ ha (Fin.ext h0)
      have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun h0 ↦ hb (Fin.ext h0)
      exact Fin.ext (by omega)

private lemma starDiffLabeling_range_edge (n : ℕ) :
    Set.range (starDiffLabeling n).edge = oddInterval n := by
  ext m
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.inductionOn with | _ u v =>
    have hadj : (starGraph (0 : Fin (n + 1))).Adj u v := by simpa using he
    change (starDiffLabeling n).edgeVal u v hadj ∈ oddInterval n
    rw [starDiffLabeling, TotalColoring.mk'_edgeVal, mem_oddInterval_iff]
    obtain ⟨hlo, hhi⟩ := starGraph_adj_sum_bounds hadj
    exact ⟨⟨u.val + v.val - 1, by omega⟩, by omega⟩
  · intro hm
    rw [mem_oddInterval_iff] at hm
    obtain ⟨⟨k, rfl⟩, hlt⟩ := hm
    have hadj : (starGraph (0 : Fin (n + 1))).Adj 0 ⟨k + 1, by omega⟩ :=
      starGraph_center_adj (by intro h; simp [Fin.ext_iff] at h)
    refine ⟨⟨s(0, ⟨k + 1, by omega⟩), hadj⟩, ?_⟩
    change (starDiffLabeling n).edgeVal 0 ⟨k + 1, by omega⟩ hadj = 2 * k + 1
    rw [starDiffLabeling, TotalColoring.mk'_edgeVal]
    dsimp only [Fin.val_zero, zero_add]
    omega

private lemma starMagicLabeling_range_edge (n : ℕ) :
    Set.range (starMagicLabeling n).edge = oddInterval n := by
  ext m
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.inductionOn with | _ u v =>
    have hadj : (starGraph (0 : Fin (n + 1))).Adj u v := by simpa using he
    change (starMagicLabeling n).edgeVal u v hadj ∈ oddInterval n
    rw [starMagicLabeling, TotalColoring.mk'_edgeVal, mem_oddInterval_iff]
    obtain ⟨hlo, hhi⟩ := starGraph_adj_sum_bounds hadj
    exact ⟨⟨n - (u.val + v.val), by omega⟩, by omega⟩
  · intro hm
    rw [mem_oddInterval_iff] at hm
    obtain ⟨⟨k, rfl⟩, hlt⟩ := hm
    have hadj : (starGraph (0 : Fin (n + 1))).Adj 0 ⟨n - k, by omega⟩ :=
      starGraph_center_adj (by intro h; simp [Fin.ext_iff] at h; omega)
    refine ⟨⟨s(0, ⟨n - k, by omega⟩), hadj⟩, ?_⟩
    change (starMagicLabeling n).edgeVal 0 ⟨n - k, by omega⟩ hadj = 2 * k + 1
    rw [starMagicLabeling, TotalColoring.mk'_edgeVal]
    dsimp only [Fin.val_zero, zero_add]
    omega

theorem starDiffLabeling_gracefulDifference (n : ℕ) (hn : 1 ≤ n) :
    IsSetOrderedOddEdgeWMagicTotalLabeling .gracefulDifference
      (starGraph (0 : Fin (n + 1))) (starX n) (starY n) (starDiffLabeling n) 0 := by
  obtain ⟨hlt, hord, hinj⟩ := star_vertex_lt_and_setOrdered_and_inj n hn
  refine ⟨⟨isBipartitePartition_starGraph n, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [ncard_edgeSet_starGraph]
    exact hlt
  · rw [ncard_edgeSet_starGraph]
    exact starDiffLabeling_range_edge n
  · intro u v huv
    rw [wMagicEq_gracefulDifference]
    change Int.natAbs ((Int.natAbs (((if u = 0 then 0 else 2 * u.val - 1 : ℕ) : ℤ) -
      (if v = 0 then 0 else 2 * v.val - 1 : ℕ)) : ℤ) - (2 * (u.val + v.val) - 1 : ℕ)) = 0
    rw [starGraph_adj] at huv
    rcases huv with ⟨hne, rfl | rfl⟩
    · have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0.symm)
      simp only [↓reduceIte, hne.symm, Fin.val_zero]
      omega
    · have hupos : 0 < u.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
      simp only [↓reduceIte, hne, Fin.val_zero]
      omega
  · exact hord
  · exact hinj

theorem starDiffLabeling_felicitousDifference (n : ℕ) (hn : 1 ≤ n) :
    IsSetOrderedOddEdgeWMagicTotalLabeling .felicitousDifference
      (starGraph (0 : Fin (n + 1))) (starX n) (starY n) (starDiffLabeling n) 0 := by
  obtain ⟨hlt, hord, hinj⟩ := star_vertex_lt_and_setOrdered_and_inj n hn
  refine ⟨⟨isBipartitePartition_starGraph n, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [ncard_edgeSet_starGraph]
    exact hlt
  · rw [ncard_edgeSet_starGraph]
    exact starDiffLabeling_range_edge n
  · intro u v huv
    rw [wMagicEq_felicitousDifference]
    change Int.natAbs ((((if u = 0 then 0 else 2 * u.val - 1 : ℕ) +
      (if v = 0 then 0 else 2 * v.val - 1 : ℕ) : ℕ) : ℤ) -
      (2 * (u.val + v.val) - 1 : ℕ)) = 0
    rw [starGraph_adj] at huv
    rcases huv with ⟨hne, rfl | rfl⟩
    · have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0.symm)
      simp only [↓reduceIte, hne.symm, Fin.val_zero]
      omega
    · have hupos : 0 < u.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
      simp only [↓reduceIte, hne, Fin.val_zero]
      omega
  · exact hord
  · exact hinj

theorem starMagicLabeling_edgeDifference (n : ℕ) (hn : 1 ≤ n) :
    IsSetOrderedOddEdgeWMagicTotalLabeling .edgeDifference
      (starGraph (0 : Fin (n + 1))) (starX n) (starY n) (starMagicLabeling n) (2 * n) := by
  obtain ⟨hlt, hord, hinj⟩ := star_vertex_lt_and_setOrdered_and_inj n hn
  refine ⟨⟨isBipartitePartition_starGraph n, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [ncard_edgeSet_starGraph]
    exact hlt
  · rw [ncard_edgeSet_starGraph]
    exact starMagicLabeling_range_edge n
  · intro u v huv
    rw [wMagicEq_edgeDifference]
    change 0 < 2 * n ∧
      (2 * n + 1 - 2 * (u.val + v.val)) +
        Int.natAbs (((if u = 0 then 0 else 2 * u.val - 1 : ℕ) : ℤ) -
          (if v = 0 then 0 else 2 * v.val - 1 : ℕ)) = 2 * n
    refine ⟨by omega, ?_⟩
    rw [starGraph_adj] at huv
    rcases huv with ⟨hne, rfl | rfl⟩
    · have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0.symm)
      have hvlt := v.isLt
      simp only [↓reduceIte, hne.symm, Fin.val_zero]
      omega
    · have hupos : 0 < u.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
      have hult := u.isLt
      simp only [↓reduceIte, hne, Fin.val_zero]
      omega
  · exact hord
  · exact hinj

theorem starMagicLabeling_edgeMagic (n : ℕ) (hn : 1 ≤ n) :
    IsSetOrderedOddEdgeWMagicTotalLabeling .edgeMagic
      (starGraph (0 : Fin (n + 1))) (starX n) (starY n) (starMagicLabeling n) (2 * n) := by
  obtain ⟨hlt, hord, hinj⟩ := star_vertex_lt_and_setOrdered_and_inj n hn
  refine ⟨⟨isBipartitePartition_starGraph n, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [ncard_edgeSet_starGraph]
    exact hlt
  · rw [ncard_edgeSet_starGraph]
    exact starMagicLabeling_range_edge n
  · intro u v huv
    rw [wMagicEq_edgeMagic]
    change 0 < 2 * n ∧
      (if u = 0 then 0 else 2 * u.val - 1) +
        (2 * n + 1 - 2 * (u.val + v.val)) +
        (if v = 0 then 0 else 2 * v.val - 1) = 2 * n
    refine ⟨by omega, ?_⟩
    rw [starGraph_adj] at huv
    rcases huv with ⟨hne, rfl | rfl⟩
    · have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0.symm)
      have hvlt := v.isLt
      simp only [↓reduceIte, hne.symm, Fin.val_zero]
      omega
    · have hupos : 0 < u.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
      have hult := u.isLt
      simp only [↓reduceIte, hne, Fin.val_zero]
      omega
  · exact hord
  · exact hinj

/-- Every star `starGraph (0 : Fin (n + 1))` (`n ≥ 1`) admits an explicit set-ordered odd-edge
$W$-magic total labeling for every `kind : WMagicKind`. -/
theorem exists_starGraph_setOrderedOddEdgeWMagicTotalLabeling
    (kind : WMagicKind) (n : ℕ) (hn : 1 ≤ n) :
    ∃ f k, IsSetOrderedOddEdgeWMagicTotalLabeling kind
      (starGraph (0 : Fin (n + 1))) (starX n) (starY n) f k := by
  cases kind
  · exact ⟨starMagicLabeling n, 2 * n, starMagicLabeling_edgeMagic n hn⟩
  · exact ⟨starMagicLabeling n, 2 * n, starMagicLabeling_edgeDifference n hn⟩
  · exact ⟨starDiffLabeling n, 0, starDiffLabeling_felicitousDifference n hn⟩
  · exact ⟨starDiffLabeling n, 0, starDiffLabeling_gracefulDifference n hn⟩

/-- Non-injective set-ordered odd-edge graceful-difference and felicitous-difference total
coloring on `starGraph (0 : Fin (n + 1))` (`n ≥ 2`, `k = 1`). -/
def starDiffColoring (n : ℕ) : TotalColoring (starGraph (0 : Fin (n + 1))) :=
  TotalColoring.mk'
    (fun v ↦ if v = 0 then 0 else if v.val = 1 then 2 else 2 * v.val - 2)
    (fun u v _ ↦ 2 * (u.val + v.val) - 1)
    (fun _ _ _ ↦ by rw [Nat.add_comm])

private lemma starDiffColoring_spec_aux (n : ℕ) (hn : 2 ≤ n) :
    (∀ v : Fin (n + 1), (starDiffColoring n).vertex v < 2 * n) ∧
      Set.range (starDiffColoring n).edge = oddInterval n ∧
      IsSetOrdered (starX n) (starY n) (starDiffColoring n).vertex ∧
      ¬ Function.Injective (starDiffColoring n).vertex := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    change (if v = 0 then 0 else if v.val = 1 then 2 else 2 * v.val - 2) < 2 * n
    have hvlt := v.isLt
    split_ifs <;> omega
  · have hEq : (starDiffColoring n).edge = (starDiffLabeling n).edge := rfl
    rw [hEq, starDiffLabeling_range_edge n]
  · intro x hx y hy
    simp only [starX, starY, Set.mem_singleton_iff, Set.mem_compl_iff] at hx hy
    subst hx
    change 0 < if y = 0 then 0 else if y.val = 1 then 2 else 2 * y.val - 2
    have hypos : 0 < y.val := Nat.pos_of_ne_zero fun h0 ↦ hy (Fin.ext h0)
    simp only [hy, ↓reduceIte]
    split_ifs <;> omega
  · intro hinj
    have h12 : (starDiffColoring n).vertex ⟨1, by omega⟩ =
        (starDiffColoring n).vertex ⟨2, by omega⟩ := rfl
    have heq := hinj h12
    simp [Fin.ext_iff] at heq

theorem starDiffColoring_gracefulDifference (n : ℕ) (hn : 2 ≤ n) :
    IsSetOrderedOddEdgeWMagicTotalColoring .gracefulDifference
      (starGraph (0 : Fin (n + 1))) (starX n) (starY n) (starDiffColoring n) 1 := by
  obtain ⟨hlt, hrange, hord, hninj⟩ := starDiffColoring_spec_aux n hn
  refine ⟨⟨isBipartitePartition_starGraph n, ⟨?_, ?_, ?_⟩, hord⟩, hninj⟩
  · rw [ncard_edgeSet_starGraph]; exact hlt
  · rw [ncard_edgeSet_starGraph]; exact hrange
  · intro u v huv
    rw [wMagicEq_gracefulDifference]
    change Int.natAbs ((Int.natAbs
      (((if u = 0 then 0 else if u.val = 1 then 2 else 2 * u.val - 2 : ℕ) : ℤ) -
        (if v = 0 then 0 else if v.val = 1 then 2 else 2 * v.val - 2 : ℕ)) : ℤ) -
      (2 * (u.val + v.val) - 1 : ℕ)) = 1
    rw [starGraph_adj] at huv
    rcases huv with ⟨hne, rfl | rfl⟩
    · have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0.symm)
      simp only [↓reduceIte, hne.symm, Fin.val_zero]
      split_ifs <;> omega
    · have hupos : 0 < u.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
      simp only [↓reduceIte, hne, Fin.val_zero]
      split_ifs <;> omega

theorem starDiffColoring_felicitousDifference (n : ℕ) (hn : 2 ≤ n) :
    IsSetOrderedOddEdgeWMagicTotalColoring .felicitousDifference
      (starGraph (0 : Fin (n + 1))) (starX n) (starY n) (starDiffColoring n) 1 := by
  obtain ⟨hlt, hrange, hord, hninj⟩ := starDiffColoring_spec_aux n hn
  refine ⟨⟨isBipartitePartition_starGraph n, ⟨?_, ?_, ?_⟩, hord⟩, hninj⟩
  · rw [ncard_edgeSet_starGraph]; exact hlt
  · rw [ncard_edgeSet_starGraph]; exact hrange
  · intro u v huv
    rw [wMagicEq_felicitousDifference]
    change Int.natAbs
      ((((if u = 0 then 0 else if u.val = 1 then 2 else 2 * u.val - 2 : ℕ) +
        (if v = 0 then 0 else if v.val = 1 then 2 else 2 * v.val - 2 : ℕ) : ℕ) : ℤ) -
      (2 * (u.val + v.val) - 1 : ℕ)) = 1
    rw [starGraph_adj] at huv
    rcases huv with ⟨hne, rfl | rfl⟩
    · have hvpos : 0 < v.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0.symm)
      simp only [↓reduceIte, hne.symm, Fin.val_zero]
      split_ifs <;> omega
    · have hupos : 0 < u.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
      simp only [↓reduceIte, hne, Fin.val_zero]
      split_ifs <;> omega

/-- Canonical bipartition `({1}, {0, 2})` of `pathGraph 3`. -/
def path3X : Set (Fin 3) := {1}

/-- Second part `{0, 2}` of the canonical bipartition of `pathGraph 3`. -/
def path3Y : Set (Fin 3) := {0, 2}

lemma isBipartitePartition_path3 :
    IsBipartitePartition (pathGraph 3) path3X path3Y where
  bipartite :=
    { disjoint := Set.disjoint_left.mpr fun x hx hy ↦ by
        simp only [path3X, path3Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        omega
      mem_of_adj := fun u v huv ↦ by
        rw [pathGraph_adj] at huv
        fin_cases u <;> fin_cases v <;> simp_all [path3X, path3Y] }
  union_univ := by
    ext v
    fin_cases v <;> simp [path3X, path3Y]

lemma ncard_edgeSet_path3 : (pathGraph 3).edgeSet.ncard = 2 := by
  rw [edgeSet_ncard_eq_card_edgeFinset]
  have h := (isTree_pathGraph.mpr (by decide : (3 : ℕ) ≠ 0)).card_edgeFinset
  simpa using h

/-- Set-ordered odd-edge graceful-difference and felicitous-difference total labeling on
`pathGraph 3` (`k = 0`). -/
def path3DiffLabeling : TotalColoring (pathGraph 3) :=
  TotalColoring.mk'
    ![1, 0, 3]
    (fun u v _ ↦
      Int.natAbs (((![1, 0, 3] : Fin 3 → ℕ) u : ℤ) - ((![1, 0, 3] : Fin 3 → ℕ) v : ℤ)))
    (fun _ _ _ ↦ by rw [← Int.natAbs_neg, neg_sub])

/-- Set-ordered odd-edge edge-magic and edge-difference total labeling on `pathGraph 3`
(`k = 4`). -/
def path3MagicLabeling : TotalColoring (pathGraph 3) :=
  TotalColoring.mk'
    ![1, 0, 3]
    (fun u v _ ↦
      4 - Int.natAbs (((![1, 0, 3] : Fin 3 → ℕ) u : ℤ) - ((![1, 0, 3] : Fin 3 → ℕ) v : ℤ)))
    (fun _ _ _ ↦ by rw [← Int.natAbs_neg, neg_sub])

private lemma path3_vertex_props :
    (∀ v : Fin 3, (![1, 0, 3] : Fin 3 → ℕ) v < 2 * 2) ∧
      IsSetOrdered path3X path3Y (![1, 0, 3] : Fin 3 → ℕ) ∧
      Function.Injective (![1, 0, 3] : Fin 3 → ℕ) := by
  refine ⟨fun v ↦ by fin_cases v <;> decide, ?_, ?_⟩
  · intro x hx y hy
    simp only [path3X, path3Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl
    rcases hy with rfl | rfl <;> decide
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢

private lemma path3_range_edge_of_hits (f : TotalColoring (pathGraph 3))
    (hsub : ∀ u v (hadj : (pathGraph 3).Adj u v), f.edgeVal u v hadj ∈ oddInterval 2)
    (h1 : ∃ u v, ∃ h : (pathGraph 3).Adj u v, f.edgeVal u v h = 1)
    (h3 : ∃ u v, ∃ h : (pathGraph 3).Adj u v, f.edgeVal u v h = 3) :
    Set.range f.edge = oddInterval 2 := by
  ext m
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.inductionOn with | _ u v =>
    exact hsub u v he
  · intro hm
    rw [mem_oddInterval_iff] at hm
    obtain ⟨⟨k, rfl⟩, hlt⟩ := hm
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · obtain ⟨u, v, h, huv⟩ := h1; exact ⟨⟨s(u, v), h⟩, huv⟩
    · obtain ⟨u, v, h, huv⟩ := h3; exact ⟨⟨s(u, v), h⟩, huv⟩

private lemma path3DiffLabeling_range_edge :
    Set.range path3DiffLabeling.edge = oddInterval 2 := by
  refine path3_range_edge_of_hits path3DiffLabeling (fun u v hadj ↦ ?_) ?_ ?_
  · rw [path3DiffLabeling, TotalColoring.mk'_edgeVal, mem_oddInterval_iff]
    fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
  · exact ⟨0, 1, by decide, by rw [path3DiffLabeling, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨1, 2, by decide, by rw [path3DiffLabeling, TotalColoring.mk'_edgeVal]; decide⟩

private lemma path3MagicLabeling_range_edge :
    Set.range path3MagicLabeling.edge = oddInterval 2 := by
  refine path3_range_edge_of_hits path3MagicLabeling (fun u v hadj ↦ ?_) ?_ ?_
  · rw [path3MagicLabeling, TotalColoring.mk'_edgeVal, mem_oddInterval_iff]
    fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
  · exact ⟨1, 2, by decide, by rw [path3MagicLabeling, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨0, 1, by decide, by rw [path3MagicLabeling, TotalColoring.mk'_edgeVal]; decide⟩

theorem path3DiffLabeling_gracefulDifference :
    IsSetOrderedOddEdgeWMagicTotalLabeling .gracefulDifference
      (pathGraph 3) path3X path3Y path3DiffLabeling 0 := by
  obtain ⟨hlt, hord, hinj⟩ := path3_vertex_props
  refine ⟨⟨isBipartitePartition_path3, ⟨?_, ?_, ?_⟩, hord⟩, hinj⟩
  · rw [ncard_edgeSet_path3]; exact hlt
  · rw [ncard_edgeSet_path3]; exact path3DiffLabeling_range_edge
  · intro u v huv
    rw [wMagicEq_gracefulDifference]
    rw [path3DiffLabeling, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide

theorem path3DiffLabeling_felicitousDifference :
    IsSetOrderedOddEdgeWMagicTotalLabeling .felicitousDifference
      (pathGraph 3) path3X path3Y path3DiffLabeling 0 := by
  obtain ⟨hlt, hord, hinj⟩ := path3_vertex_props
  refine ⟨⟨isBipartitePartition_path3, ⟨?_, ?_, ?_⟩, hord⟩, hinj⟩
  · rw [ncard_edgeSet_path3]; exact hlt
  · rw [ncard_edgeSet_path3]; exact path3DiffLabeling_range_edge
  · intro u v huv
    rw [wMagicEq_felicitousDifference]
    change Int.natAbs (((path3DiffLabeling.vertex u + path3DiffLabeling.vertex v : ℕ) : ℤ) -
      path3DiffLabeling.edgeVal u v huv) = 0
    rw [path3DiffLabeling, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide

theorem path3MagicLabeling_edgeDifference :
    IsSetOrderedOddEdgeWMagicTotalLabeling .edgeDifference
      (pathGraph 3) path3X path3Y path3MagicLabeling 4 := by
  obtain ⟨hlt, hord, hinj⟩ := path3_vertex_props
  refine ⟨⟨isBipartitePartition_path3, ⟨?_, ?_, ?_⟩, hord⟩, hinj⟩
  · rw [ncard_edgeSet_path3]; exact hlt
  · rw [ncard_edgeSet_path3]; exact path3MagicLabeling_range_edge
  · intro u v huv
    rw [wMagicEq_edgeDifference]
    rw [path3MagicLabeling, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide

theorem path3MagicLabeling_edgeMagic :
    IsSetOrderedOddEdgeWMagicTotalLabeling .edgeMagic
      (pathGraph 3) path3X path3Y path3MagicLabeling 4 := by
  obtain ⟨hlt, hord, hinj⟩ := path3_vertex_props
  refine ⟨⟨isBipartitePartition_path3, ⟨?_, ?_, ?_⟩, hord⟩, hinj⟩
  · rw [ncard_edgeSet_path3]; exact hlt
  · rw [ncard_edgeSet_path3]; exact path3MagicLabeling_range_edge
  · intro u v huv
    rw [wMagicEq_edgeMagic]
    rw [path3MagicLabeling, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide

/-- `pathGraph 3` admits an explicit set-ordered odd-edge $W$-magic total labeling for every
`kind : WMagicKind`. -/
theorem exists_pathGraph3_setOrderedOddEdgeWMagicTotalLabeling (kind : WMagicKind) :
    ∃ f k, IsSetOrderedOddEdgeWMagicTotalLabeling kind (pathGraph 3) path3X path3Y f k := by
  cases kind
  · exact ⟨path3MagicLabeling, 4, path3MagicLabeling_edgeMagic⟩
  · exact ⟨path3MagicLabeling, 4, path3MagicLabeling_edgeDifference⟩
  · exact ⟨path3DiffLabeling, 0, path3DiffLabeling_felicitousDifference⟩
  · exact ⟨path3DiffLabeling, 0, path3DiffLabeling_gracefulDifference⟩

/-- Non-injective set-ordered odd-edge total coloring on `pathGraph 3` (`k = 1`). -/
def path3DiffColoring : TotalColoring (pathGraph 3) :=
  TotalColoring.mk'
    ![2, 0, 2]
    (fun u v _ ↦ if min u.val v.val = 0 ∧ max u.val v.val = 1 then 1 else 3)
    (fun _ _ _ ↦ by simp [Nat.min_comm, Nat.max_comm])

private lemma path3DiffColoring_range_edge :
    Set.range path3DiffColoring.edge = oddInterval 2 := by
  refine path3_range_edge_of_hits path3DiffColoring (fun u v hadj ↦ ?_) ?_ ?_
  · rw [path3DiffColoring, TotalColoring.mk'_edgeVal, mem_oddInterval_iff]
    fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
  · exact ⟨0, 1, by decide, by rw [path3DiffColoring, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨1, 2, by decide, by rw [path3DiffColoring, TotalColoring.mk'_edgeVal]; decide⟩

theorem path3DiffColoring_gracefulDifference :
    IsSetOrderedOddEdgeWMagicTotalColoring .gracefulDifference
      (pathGraph 3) path3X path3Y path3DiffColoring 1 := by
  refine ⟨⟨isBipartitePartition_path3, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [ncard_edgeSet_path3]; intro v; fin_cases v <;> decide
  · rw [ncard_edgeSet_path3]; exact path3DiffColoring_range_edge
  · intro u v huv
    rw [wMagicEq_gracefulDifference]
    rw [path3DiffColoring, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  · intro x hx y hy
    simp only [path3X, path3Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl
    rcases hy with rfl | rfl <;> decide
  · intro hinj
    have h02 : (0 : Fin 3) = 2 := hinj rfl
    simp at h02

theorem path3DiffColoring_felicitousDifference :
    IsSetOrderedOddEdgeWMagicTotalColoring .felicitousDifference
      (pathGraph 3) path3X path3Y path3DiffColoring 1 := by
  refine ⟨⟨isBipartitePartition_path3, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [ncard_edgeSet_path3]; intro v; fin_cases v <;> decide
  · rw [ncard_edgeSet_path3]; exact path3DiffColoring_range_edge
  · intro u v huv
    rw [wMagicEq_felicitousDifference]
    change Int.natAbs (((path3DiffColoring.vertex u + path3DiffColoring.vertex v : ℕ) : ℤ) -
      path3DiffColoring.edgeVal u v huv) = 1
    rw [path3DiffColoring, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  · intro x hx y hy
    simp only [path3X, path3Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl
    rcases hy with rfl | rfl <;> decide
  · intro hinj
    have h02 : (0 : Fin 3) = 2 := hinj rfl
    simp at h02

/-- Canonical bipartition `({0, 2}, {1, 3})` of `cycleGraph 4` (`K_{2,2}`). -/
def cycle4X : Set (Fin 4) := {0, 2}

/-- Second part `{1, 3}` of the canonical bipartition of `cycleGraph 4` (`K_{2,2}`). -/
def cycle4Y : Set (Fin 4) := {1, 3}

lemma isBipartitePartition_cycle4 :
    IsBipartitePartition (cycleGraph 4) cycle4X cycle4Y where
  bipartite :=
    { disjoint := Set.disjoint_left.mpr fun x hx hy ↦ by
        simp only [cycle4X, cycle4Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        omega
      mem_of_adj := fun u v huv ↦ by
        fin_cases u <;> fin_cases v <;>
          first | exact absurd huv (by decide) | simp [cycle4X, cycle4Y] }
  union_univ := by
    ext v
    fin_cases v <;> simp [cycle4X, cycle4Y]

lemma ncard_edgeSet_cycle4 : (cycleGraph 4).edgeSet.ncard = 4 := by
  rw [edgeSet_ncard_eq_card_edgeFinset]
  decide

/-- Set-ordered odd-edge graceful-difference total labeling on `cycleGraph 4` (`k = 0`). -/
def cycle4GracefulDiffLabeling : TotalColoring (cycleGraph 4) :=
  TotalColoring.mk'
    ![0, 3, 2, 7]
    (fun u v _ ↦
      Int.natAbs (((![0, 3, 2, 7] : Fin 4 → ℕ) u : ℤ) - ((![0, 3, 2, 7] : Fin 4 → ℕ) v : ℤ)))
    (fun _ _ _ ↦ by rw [← Int.natAbs_neg, neg_sub])

/-- Set-ordered odd-edge edge-difference total labeling on `cycleGraph 4` (`k = 8`). -/
def cycle4EdgeDiffLabeling : TotalColoring (cycleGraph 4) :=
  TotalColoring.mk'
    ![0, 3, 2, 7]
    (fun u v _ ↦
      8 - Int.natAbs (((![0, 3, 2, 7] : Fin 4 → ℕ) u : ℤ) - ((![0, 3, 2, 7] : Fin 4 → ℕ) v : ℤ)))
    (fun _ _ _ ↦ by rw [← Int.natAbs_neg, neg_sub])

/-- Set-ordered odd-edge edge-magic total labeling on `cycleGraph 4` (`k = 10`). -/
def cycle4EdgeMagicLabeling : TotalColoring (cycleGraph 4) :=
  TotalColoring.mk'
    ![0, 3, 2, 7]
    (fun u v _ ↦ 10 - ((![0, 3, 2, 7] : Fin 4 → ℕ) u + ![0, 3, 2, 7] v))
    (fun _ _ _ ↦ by rw [Nat.add_comm])

/-- Set-ordered odd-edge felicitous-difference total labeling on `cycleGraph 4` (`k = 2`). -/
def cycle4FelicitousDiffLabeling : TotalColoring (cycleGraph 4) :=
  TotalColoring.mk'
    ![0, 3, 2, 7]
    (fun u v _ ↦ ((![0, 3, 2, 7] : Fin 4 → ℕ) u + ![0, 3, 2, 7] v) - 2)
    (fun _ _ _ ↦ by rw [Nat.add_comm])

private lemma cycle4_vertex_props :
    (∀ v : Fin 4, (![0, 3, 2, 7] : Fin 4 → ℕ) v < 2 * 4) ∧
      IsSetOrdered cycle4X cycle4Y (![0, 3, 2, 7] : Fin 4 → ℕ) ∧
      Function.Injective (![0, 3, 2, 7] : Fin 4 → ℕ) := by
  refine ⟨fun v ↦ by fin_cases v <;> decide, ?_, ?_⟩
  · intro x hx y hy
    simp only [cycle4X, cycle4Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢

private lemma oddInterval_four_mem {m : ℕ} (hm : m ∈ oddInterval 4) :
    m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 := by
  rw [mem_oddInterval_iff] at hm
  obtain ⟨⟨k, rfl⟩, hlt⟩ := hm
  omega

private lemma cycle4_range_edge_of_hits (f : TotalColoring (cycleGraph 4))
    (hsub : ∀ u v (hadj : (cycleGraph 4).Adj u v), f.edgeVal u v hadj ∈ oddInterval 4)
    (h1 : ∃ u v, ∃ h : (cycleGraph 4).Adj u v, f.edgeVal u v h = 1)
    (h3 : ∃ u v, ∃ h : (cycleGraph 4).Adj u v, f.edgeVal u v h = 3)
    (h5 : ∃ u v, ∃ h : (cycleGraph 4).Adj u v, f.edgeVal u v h = 5)
    (h7 : ∃ u v, ∃ h : (cycleGraph 4).Adj u v, f.edgeVal u v h = 7) :
    Set.range f.edge = oddInterval 4 := by
  ext m
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.inductionOn with | _ u v =>
    exact hsub u v he
  · intro hm
    rcases oddInterval_four_mem hm with rfl | rfl | rfl | rfl
    · obtain ⟨u, v, h, huv⟩ := h1; exact ⟨⟨s(u, v), h⟩, huv⟩
    · obtain ⟨u, v, h, huv⟩ := h3; exact ⟨⟨s(u, v), h⟩, huv⟩
    · obtain ⟨u, v, h, huv⟩ := h5; exact ⟨⟨s(u, v), h⟩, huv⟩
    · obtain ⟨u, v, h, huv⟩ := h7; exact ⟨⟨s(u, v), h⟩, huv⟩

private lemma cycle4GracefulDiffLabeling_range_edge :
    Set.range cycle4GracefulDiffLabeling.edge = oddInterval 4 := by
  refine cycle4_range_edge_of_hits cycle4GracefulDiffLabeling (fun u v hadj ↦ ?_) ?_ ?_ ?_ ?_
  · rw [cycle4GracefulDiffLabeling, TotalColoring.mk'_edgeVal, mem_oddInterval_iff]
    fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
  · exact ⟨1, 2, by decide, by rw [cycle4GracefulDiffLabeling, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨0, 1, by decide, by rw [cycle4GracefulDiffLabeling, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨2, 3, by decide, by rw [cycle4GracefulDiffLabeling, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨3, 0, by decide, by rw [cycle4GracefulDiffLabeling, TotalColoring.mk'_edgeVal]; decide⟩

private lemma cycle4EdgeDiffLabeling_range_edge :
    Set.range cycle4EdgeDiffLabeling.edge = oddInterval 4 := by
  refine cycle4_range_edge_of_hits cycle4EdgeDiffLabeling (fun u v hadj ↦ ?_) ?_ ?_ ?_ ?_
  · rw [cycle4EdgeDiffLabeling, TotalColoring.mk'_edgeVal, mem_oddInterval_iff]
    fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
  · exact ⟨3, 0, by decide, by rw [cycle4EdgeDiffLabeling, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨2, 3, by decide, by rw [cycle4EdgeDiffLabeling, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨0, 1, by decide, by rw [cycle4EdgeDiffLabeling, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨1, 2, by decide, by rw [cycle4EdgeDiffLabeling, TotalColoring.mk'_edgeVal]; decide⟩

private lemma cycle4EdgeMagicLabeling_range_edge :
    Set.range cycle4EdgeMagicLabeling.edge = oddInterval 4 := by
  refine cycle4_range_edge_of_hits cycle4EdgeMagicLabeling (fun u v hadj ↦ ?_) ?_ ?_ ?_ ?_
  · rw [cycle4EdgeMagicLabeling, TotalColoring.mk'_edgeVal, mem_oddInterval_iff]
    fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
  · exact ⟨2, 3, by decide, by rw [cycle4EdgeMagicLabeling, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨3, 0, by decide, by rw [cycle4EdgeMagicLabeling, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨1, 2, by decide, by rw [cycle4EdgeMagicLabeling, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨0, 1, by decide, by rw [cycle4EdgeMagicLabeling, TotalColoring.mk'_edgeVal]; decide⟩

private lemma cycle4FelicitousDiffLabeling_range_edge :
    Set.range cycle4FelicitousDiffLabeling.edge = oddInterval 4 := by
  refine cycle4_range_edge_of_hits cycle4FelicitousDiffLabeling (fun u v hadj ↦ ?_) ?_ ?_ ?_ ?_
  · rw [cycle4FelicitousDiffLabeling, TotalColoring.mk'_edgeVal, mem_oddInterval_iff]
    fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
  · exact ⟨0, 1, by decide, by rw [cycle4FelicitousDiffLabeling, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨1, 2, by decide, by rw [cycle4FelicitousDiffLabeling, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨3, 0, by decide, by rw [cycle4FelicitousDiffLabeling, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨2, 3, by decide, by rw [cycle4FelicitousDiffLabeling, TotalColoring.mk'_edgeVal]; decide⟩

theorem cycle4GracefulDiffLabeling_spec :
    IsSetOrderedOddEdgeWMagicTotalLabeling .gracefulDifference
      (cycleGraph 4) cycle4X cycle4Y cycle4GracefulDiffLabeling 0 := by
  obtain ⟨hlt, hord, hinj⟩ := cycle4_vertex_props
  refine ⟨⟨isBipartitePartition_cycle4, ⟨?_, ?_, ?_⟩, hord⟩, hinj⟩
  · rw [ncard_edgeSet_cycle4]; exact hlt
  · rw [ncard_edgeSet_cycle4]; exact cycle4GracefulDiffLabeling_range_edge
  · intro u v huv
    rw [wMagicEq_gracefulDifference]
    rw [cycle4GracefulDiffLabeling, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide

theorem cycle4EdgeDiffLabeling_spec :
    IsSetOrderedOddEdgeWMagicTotalLabeling .edgeDifference
      (cycleGraph 4) cycle4X cycle4Y cycle4EdgeDiffLabeling 8 := by
  obtain ⟨hlt, hord, hinj⟩ := cycle4_vertex_props
  refine ⟨⟨isBipartitePartition_cycle4, ⟨?_, ?_, ?_⟩, hord⟩, hinj⟩
  · rw [ncard_edgeSet_cycle4]; exact hlt
  · rw [ncard_edgeSet_cycle4]; exact cycle4EdgeDiffLabeling_range_edge
  · intro u v huv
    rw [wMagicEq_edgeDifference]
    rw [cycle4EdgeDiffLabeling, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide

theorem cycle4EdgeMagicLabeling_spec :
    IsSetOrderedOddEdgeWMagicTotalLabeling .edgeMagic
      (cycleGraph 4) cycle4X cycle4Y cycle4EdgeMagicLabeling 10 := by
  obtain ⟨hlt, hord, hinj⟩ := cycle4_vertex_props
  refine ⟨⟨isBipartitePartition_cycle4, ⟨?_, ?_, ?_⟩, hord⟩, hinj⟩
  · rw [ncard_edgeSet_cycle4]; exact hlt
  · rw [ncard_edgeSet_cycle4]; exact cycle4EdgeMagicLabeling_range_edge
  · intro u v huv
    rw [wMagicEq_edgeMagic]
    rw [cycle4EdgeMagicLabeling, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide

theorem cycle4FelicitousDiffLabeling_spec :
    IsSetOrderedOddEdgeWMagicTotalLabeling .felicitousDifference
      (cycleGraph 4) cycle4X cycle4Y cycle4FelicitousDiffLabeling 2 := by
  obtain ⟨hlt, hord, hinj⟩ := cycle4_vertex_props
  refine ⟨⟨isBipartitePartition_cycle4, ⟨?_, ?_, ?_⟩, hord⟩, hinj⟩
  · rw [ncard_edgeSet_cycle4]; exact hlt
  · rw [ncard_edgeSet_cycle4]; exact cycle4FelicitousDiffLabeling_range_edge
  · intro u v huv
    rw [wMagicEq_felicitousDifference]
    change Int.natAbs (((cycle4FelicitousDiffLabeling.vertex u +
      cycle4FelicitousDiffLabeling.vertex v : ℕ) : ℤ) -
      cycle4FelicitousDiffLabeling.edgeVal u v huv) = 2
    rw [cycle4FelicitousDiffLabeling, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide

/-- `cycleGraph 4` (`K_{2,2}`) admits an explicit set-ordered odd-edge $W$-magic total labeling
for every `kind : WMagicKind`. -/
theorem exists_cycleGraph4_setOrderedOddEdgeWMagicTotalLabeling (kind : WMagicKind) :
    ∃ f k, IsSetOrderedOddEdgeWMagicTotalLabeling kind (cycleGraph 4) cycle4X cycle4Y f k := by
  cases kind
  · exact ⟨cycle4EdgeMagicLabeling, 10, cycle4EdgeMagicLabeling_spec⟩
  · exact ⟨cycle4EdgeDiffLabeling, 8, cycle4EdgeDiffLabeling_spec⟩
  · exact ⟨cycle4FelicitousDiffLabeling, 2, cycle4FelicitousDiffLabeling_spec⟩
  · exact ⟨cycle4GracefulDiffLabeling, 0, cycle4GracefulDiffLabeling_spec⟩

/-- Non-injective set-ordered odd-edge total coloring on `cycleGraph 4` (`k = 2`). -/
def cycle4DiffColoring : TotalColoring (cycleGraph 4) :=
  TotalColoring.mk'
    ![0, 3, 0, 5]
    (fun u v _ ↦
      let a := min u.val v.val
      let b := max u.val v.val
      if a = 0 ∧ b = 1 then 1
      else if a = 1 ∧ b = 2 then 5
      else if a = 2 ∧ b = 3 then 3
      else 7)
    (fun _ _ _ ↦ by simp [Nat.min_comm, Nat.max_comm])

private lemma cycle4DiffColoring_range_edge :
    Set.range cycle4DiffColoring.edge = oddInterval 4 := by
  refine cycle4_range_edge_of_hits cycle4DiffColoring (fun u v hadj ↦ ?_) ?_ ?_ ?_ ?_
  · rw [cycle4DiffColoring, TotalColoring.mk'_edgeVal, mem_oddInterval_iff]
    fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
  · exact ⟨0, 1, by decide, by rw [cycle4DiffColoring, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨2, 3, by decide, by rw [cycle4DiffColoring, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨1, 2, by decide, by rw [cycle4DiffColoring, TotalColoring.mk'_edgeVal]; decide⟩
  · exact ⟨3, 0, by decide, by rw [cycle4DiffColoring, TotalColoring.mk'_edgeVal]; decide⟩

theorem cycle4DiffColoring_gracefulDifference :
    IsSetOrderedOddEdgeWMagicTotalColoring .gracefulDifference
      (cycleGraph 4) cycle4X cycle4Y cycle4DiffColoring 2 := by
  refine ⟨⟨isBipartitePartition_cycle4, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [ncard_edgeSet_cycle4]; intro v; fin_cases v <;> decide
  · rw [ncard_edgeSet_cycle4]; exact cycle4DiffColoring_range_edge
  · intro u v huv
    rw [wMagicEq_gracefulDifference]
    rw [cycle4DiffColoring, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  · intro x hx y hy
    simp only [cycle4X, cycle4Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  · intro hinj
    have h02 : (0 : Fin 4) = 2 := hinj rfl
    simp at h02

theorem cycle4DiffColoring_felicitousDifference :
    IsSetOrderedOddEdgeWMagicTotalColoring .felicitousDifference
      (cycleGraph 4) cycle4X cycle4Y cycle4DiffColoring 2 := by
  refine ⟨⟨isBipartitePartition_cycle4, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [ncard_edgeSet_cycle4]; intro v; fin_cases v <;> decide
  · rw [ncard_edgeSet_cycle4]; exact cycle4DiffColoring_range_edge
  · intro u v huv
    rw [wMagicEq_felicitousDifference]
    change Int.natAbs (((cycle4DiffColoring.vertex u + cycle4DiffColoring.vertex v : ℕ) : ℤ) -
      cycle4DiffColoring.edgeVal u v huv) = 2
    rw [cycle4DiffColoring, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  · intro x hx y hy
    simp only [cycle4X, cycle4Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  · intro hinj
    have h02 : (0 : Fin 4) = 2 := hinj rfl
    simp at h02

end SmallGraphWitnesses

end Papers.arxiv_2205_02477
