module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, Saket Saurabh, Shuvam Kant Tripathi, "Maximum Minimal Feedback Vertex Set: A
   Parameterized Perspective", arXiv:2208.01953, https://arxiv.org/abs/2208.01953. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import Papers.arxiv_2208_01953.Defs
public import Papers.arxiv_2208_01953.GraphPolyTime
public import Papers.arxiv_2208_01953.Section2_Reductions

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Nat.Bitwise
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Section 5 Reductions, Counterexamples, and Bitmask Subset Helpers

Formalizes the Section 5 reduction rules and counterexamples (`main.tex:893-1035`) of
`arXiv:2208.01953`, together with reusable bitmask subset extraction helpers shared by the
vertex-cover FPT algorithm (Section 3) and the vertex-cover FPT-AS (Section 5):

* **Refutation and sharp repair of Reduction EMMFVS 4** (`main.tex:907-909`):
  `refutation_reduction_emmfvs_4`, `reduction_emmfvs_4_repaired`.
* **Safety of Reduction EMMFVS 5** (`main.tex:911-913`): `reduction_emmfvs_5_safe`.
* **Refutation of the §5 unfiltered greedy loop** (`main.tex:1018-1035`):
  `section5GreedyGraph`, `refutation_section5_greedy_unfiltered`.
* **Bitmask subset helpers**: `maskSubset`, `maskSubsetCompl`, `highDegIndep`, and their
  polynomial-time certificates and semantic lemmas.

## Main definitions

* `Papers.arxiv_2208_01953.section5GreedyGraph`: 5-vertex `K_{3,2}` counterexample for §5.
* `Papers.arxiv_2208_01953.maskSubset`, `Papers.arxiv_2208_01953.maskSubsetCompl`,
  `Papers.arxiv_2208_01953.highDegIndep`: executable bitmask subset and high-degree independent
  set extractors.

## Main results

* `Papers.arxiv_2208_01953.refutation_reduction_emmfvs_4`,
  `Papers.arxiv_2208_01953.reduction_emmfvs_4_repaired`,
  `Papers.arxiv_2208_01953.reduction_emmfvs_5_safe`,
  `Papers.arxiv_2208_01953.refutation_section5_greedy_unfiltered`.
-/

public section

namespace Papers.arxiv_2208_01953

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 5 reductions: refutation/repair of Reduction 4, safety of Reduction 5 -/

section Section5Reductions

/-- **Refutation of Reduction EMMFVS 4 (`main.tex:907-909`)**: on `K₃` (`⊤` on `Fin 3`)
with vertex cover `C = {0, 1}`, partition `C_in = {0}`, `C_out = {1}`, and independent vertex
`u = 2 ∉ C` having only `1 ≤ 1` neighbor (`1`) in `C_out`:
1. `K₃[C_out]` is acyclic;
2. `S = {0}` is a minimal FVS of `K₃` with `S ∩ C = C_in`;
3. Deleting `u = 2` produces `K₃ - {2}`, which has NO minimal FVS `S'` with
   `S' ∩ (C \ {2}) = C_in`. -/
theorem refutation_reduction_emmfvs_4 :
    let G : SimpleGraph (Fin 3) := ⊤
    let C : Set (Fin 3) := {0, 1}
    let C_in : Set (Fin 3) := {0}
    let C_out : Set (Fin 3) := {1}
    let u : Fin 3 := 2
    G.IsVertexCover C ∧
    Disjoint C_in C_out ∧
    C_in ∪ C_out = C ∧
    (G.induce C_out).IsAcyclic ∧
    u ∉ C ∧
    (∀ x ∈ C_out, ∀ y ∈ C_out, G.Adj u x → G.Adj u y → x = y) ∧
    (IsMinimalFeedbackVertexSet G {0} ∧ ({0} : Set (Fin 3)) ∩ C = C_in) ∧
    ¬ ∃ S' : Set {v : Fin 3 // v ≠ u},
        IsMinimalFeedbackVertexSet (G.induce {v : Fin 3 | v ≠ u}) S' ∧
        {v : {x : Fin 3 // x ≠ u} | v.1 ∈ C_in} ⊆ S' := by
  intro G C C_in C_out u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [G, C]
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    simp [C_in, C_out] at hx1 hx2
    omega
  · ext x; fin_cases x <;> simp [C, C_in, C_out]
  · apply SimpleGraph.IsAcyclic.of_card_le_two
    have hcard : Fintype.card {x : Fin 3 // x ∈ C_out} = 1 := by decide
    rw [ENat.card_eq_coe_fintype_card, hcard]
    norm_num
  · simp [C, u]
  · intro x hx y hy _ _
    simp only [C_out, Set.mem_singleton_iff] at hx hy
    exact hx.trans hy.symm
  · rw [isMinimalFeedbackVertexSet_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.isFeedbackVertexSet_iff]
      apply SimpleGraph.IsAcyclic.of_card_le_two
      have hcard : Fintype.card {x : Fin 3 // x ∈ ({0} : Set (Fin 3))ᶜ} = 2 := by decide
      rw [ENat.card_eq_coe_fintype_card, hcard]
      norm_num
    · intro v hv hFVS
      have hv0 : v = 0 := Set.mem_singleton_iff.mp hv
      subst hv0
      have hsub : (({0} : Set (Fin 3)) \ {0})ᶜ = Set.univ := by simp
      rw [SimpleGraph.isFeedbackVertexSet_iff, hsub] at hFVS
      exact not_isAcyclic_of_triangle
        (u := (⟨0, Set.mem_univ _⟩ : {x : Fin 3 // x ∈ Set.univ}))
        (v := ⟨1, Set.mem_univ _⟩) (w := ⟨2, Set.mem_univ _⟩)
        (by decide) (by decide) (by decide) hFVS
  · ext x; fin_cases x <;> simp [C, C_in]
  · rintro ⟨S', hS', hsub⟩
    have h0S' : (⟨0, by decide⟩ : {v : Fin 3 // v ≠ u}) ∈ S' := hsub (by simp [C_in])
    refine (isMinimalFeedbackVertexSet_iff.mp hS').2 ⟨0, by decide⟩ h0S' ?_
    rw [SimpleGraph.isFeedbackVertexSet_iff]
    apply SimpleGraph.IsAcyclic.of_card_le_two
    classical
    rw [ENat.card_eq_coe_fintype_card]
    have hle : Fintype.card {x : {v : Fin 3 // v ≠ u} // x ∈ (S' \ {⟨0, by decide⟩})ᶜ} ≤
        Fintype.card {v : Fin 3 // v ≠ u} := Fintype.card_subtype_le _
    have hcard2 : Fintype.card {v : Fin 3 // v ≠ u} = 2 := by decide
    have h2 :
        Fintype.card {x : {v : Fin 3 // v ≠ u} // x ∈ (S' \ {⟨0, by decide⟩})ᶜ} ≤ 2 := by
      omega
    exact_mod_cast h2

/-- **Sharp repair of Reduction EMMFVS 4**: if `C = C_in ∪ C_out` is a vertex cover of `G`,
`S` is a minimal feedback vertex set with `S ∩ C = C_in`, and `u ∉ C` has at most one neighbor
in `C_out`, then `u ∉ S` (so `u` is excluded from `S` rather than deleted from `G`). -/
theorem reduction_emmfvs_4_repaired {V : Type*} {G : SimpleGraph V}
    {C C_in C_out S : Set V}
    (hC : G.IsVertexCover C) (hunion : C_in ∪ C_out = C)
    (hS : IsMinimalFeedbackVertexSet G S) (hSC : S ∩ C = C_in)
    {u : V} (huC : u ∉ C)
    (hdeg : ∀ x ∈ C_out, ∀ y ∈ C_out, G.Adj u x → G.Adj u y → x = y) :
    u ∉ S := by
  intro huS
  refine (isMinimalFeedbackVertexSet_iff.mp hS).2 u huS ?_
  rw [SimpleGraph.isFeedbackVertexSet_iff]
  have hcompl : (S \ {u})ᶜ = insert u Sᶜ := by
    ext w; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_insert_iff]; tauto
  rw [hcompl]
  have hSc : (G.induce Sᶜ).IsAcyclic :=
    SimpleGraph.isFeedbackVertexSet_iff.mp (isMinimalFeedbackVertexSet_iff.mp hS).1
  refine isAcyclic_induce_insert_of_deg_le_one hSc (fun h => h huS) fun x hx y hy hux huy => ?_
  have hxC : x ∈ C := (hC hux).resolve_left huC
  have hyC : y ∈ C := (hC huy).resolve_left huC
  have hx_out : x ∈ C_out := by
    have : x ∈ C_in ∪ C_out := hunion.symm ▸ hxC
    exact this.resolve_left fun hx_in => hx ((hSC ▸ hx_in).1)
  have hy_out : y ∈ C_out := by
    have : y ∈ C_in ∪ C_out := hunion.symm ▸ hyC
    exact this.resolve_left fun hy_in => hy ((hSC ▸ hy_in).1)
  exact hdeg x hx_out y hy_out hux huy

/-- **Safety of Reduction EMMFVS 5 (`main.tex:911-913`)**: if `G[C_out ∪ {u}]` contains a cycle,
then every feedback vertex set `S` extending `(C_in, C_out)` must contain `u`, and minimal
feedback vertex sets extending `(C_in, C_out)` coincide with those extending
`(insert u C_in, C_out)`. -/
theorem reduction_emmfvs_5_safe {V : Type*} {G : SimpleGraph V}
    {C_in C_out : Set V} {u : V}
    (hcyc : ¬ (G.induce (insert u C_out)).IsAcyclic) :
    ∀ S : Set V,
      (IsMinimalFeedbackVertexSet G S ∧ C_in ⊆ S ∧ Disjoint S C_out) ↔
      (IsMinimalFeedbackVertexSet G S ∧ insert u C_in ⊆ S ∧ Disjoint S C_out) := by
  intro S
  constructor
  · rintro ⟨hS, hCin, hdisj⟩
    refine ⟨hS, Set.insert_subset_iff.mpr ⟨?_, hCin⟩, hdisj⟩
    by_contra huS
    have hsub : insert u C_out ⊆ Sᶜ := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx_out
      · exact huS
      · exact Set.disjoint_right.mp hdisj hx_out
    have hSc : (G.induce Sᶜ).IsAcyclic :=
      SimpleGraph.isFeedbackVertexSet_iff.mp (isMinimalFeedbackVertexSet_iff.mp hS).1
    exact hcyc (hSc.embedding (G.induceHomOfLE hsub))
  · rintro ⟨hS, hCin, hdisj⟩
    exact ⟨hS, (Set.subset_insert u C_in).trans hCin, hdisj⟩

/-- The 5-vertex complete bipartite graph `K_{3,2}` on `Fin 5` (`{0, 1, 2}` vs `{3, 4}`),
counterexample to the §5 unfiltered greedy loop (`main.tex:1018-1035`). -/
@[expose]
def section5GreedyGraph : SimpleGraph (Fin 5) where
  Adj u v := (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun v h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- **Refutation of the §5 unfiltered greedy loop (`main.tex:1018-1035`)**: on
`section5GreedyGraph` (`K_{3,2}`) with vertex cover `C = {0, 1, 2}`, `C_in = {0}`,
`C_out = {1, 2}`, and `I = {3, 4}`:
1. `C` is a vertex cover, `G[C_out]` is acyclic, every `u ∈ I` has two neighbors in distinct
   components of `G[C_out]` (so neither Reduction 4 nor Reduction 5 applies);
2. Testing `u = 3` (adding `S_3 = {4}` to `S` and moving `3` to `C_out`) leaves `G[{0, 1, 2, 3}]`
   acyclic, so `0 ∈ C_in` has no private cycle and the `else` branch adds `3` to `S`;
3. Next, testing `u = 4` (moving `4` to `C_out`) leaves `G[{0, 1, 2, 4}]` acyclic, so `0 ∈ C_in`
   still has no private cycle and the `else` branch adds `4` to `S`;
4. The resulting set `{0, 3, 4}` is NOT a minimal feedback vertex set (`{3, 4}` is already a
   proper feedback vertex set). -/
theorem refutation_section5_greedy_unfiltered :
    let G := section5GreedyGraph
    let C : Set (Fin 5) := {0, 1, 2}
    let C_out : Set (Fin 5) := {1, 2}
    G.IsVertexCover C ∧
    (G.induce C_out).IsAcyclic ∧
    (∀ u : Fin 5, u ∉ C → (G.induce (insert u C_out)).IsAcyclic) ∧
    (G.induce ({0, 1, 2, 3} : Set (Fin 5))).IsAcyclic ∧
    (G.induce ({0, 1, 2, 4} : Set (Fin 5))).IsAcyclic ∧
    G.IsFeedbackVertexSet ({3, 4} : Set (Fin 5)) ∧
    ¬ IsMinimalFeedbackVertexSet G ({0, 3, 4} : Set (Fin 5)) := by
  intro G C C_out
  have hstar : ∀ (u : Fin 5) (A : Set (Fin 5)), 3 ≤ u.val →
      (∀ x ∈ A, x = u ∨ x.val < 3) → (G.induce A).IsAcyclic := by
    intro u A hu hA
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun x => if x.1 = u then 0 else 1) ?_
    intro a b c hab hac hba hca
    have ha := hA a.1 a.2
    have hb := hA b.1 b.2
    have hc := hA c.1 c.2
    have hab' : (a.1.val < 3 ∧ 3 ≤ b.1.val) ∨ (3 ≤ a.1.val ∧ b.1.val < 3) := hab
    have hac' : (a.1.val < 3 ∧ 3 ≤ c.1.val) ∨ (3 ≤ a.1.val ∧ c.1.val < 3) := hac
    by_cases hau : a.1 = u
    · simp only [hau, ↓reduceIte] at hba hca
      have hbu : b.1 = u := by
        by_contra h
        simp only [h, ↓reduceIte] at hba
        omega
      have hcu : c.1 = u := by
        by_contra h
        simp only [h, ↓reduceIte] at hca
        omega
      exact Subtype.ext (hbu.trans hcu.symm)
    · have ha3 : a.1.val < 3 := ha.resolve_left hau
      have hb3 : 3 ≤ b.1.val := by rcases hab' with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      have hc3 : 3 ≤ c.1.val := by rcases hac' with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      have hbu : b.1 = u := hb.resolve_right (by omega)
      have hcu : c.1 = u := hc.resolve_right (by omega)
      exact Subtype.ext (hbu.trans hcu.symm)
  have h34_fvs : G.IsFeedbackVertexSet ({3, 4} : Set (Fin 5)) := by
    rw [SimpleGraph.isFeedbackVertexSet_iff]
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun _ => (0 : ℕ)) ?_
    intro a b _ hab _ _ _
    have ha : a.1 ≠ 3 ∧ a.1 ≠ 4 := by
      have := a.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        not_or] at this; exact this
    have hb : b.1 ≠ 3 ∧ b.1 ≠ 4 := by
      have := b.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        not_or] at this; exact this
    have hab' : (a.1.val < 3 ∧ 3 ≤ b.1.val) ∨ (3 ≤ a.1.val ∧ b.1.val < 3) := hab
    have ha3 : a.1.val < 3 := by omega
    have hb3 : b.1.val < 3 := by omega
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, h34_fvs, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [G, section5GreedyGraph, C]
  · apply SimpleGraph.IsAcyclic.of_card_le_two
    have hcard : Fintype.card {x : Fin 5 // x ∈ C_out} = 2 := by decide
    rw [ENat.card_eq_coe_fintype_card, hcard]
    norm_num
  · intro u hu
    have hu3 : 3 ≤ u.val := by fin_cases u <;> simp_all [C]
    refine hstar u (insert u C_out) hu3 fun x hx => ?_
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact Or.inl rfl
    · right; rcases hx' with rfl | rfl <;> decide
  · refine hstar 3 {0, 1, 2, 3} (by decide) fun x hx => ?_
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · refine hstar 4 {0, 1, 2, 4} (by decide) fun x hx => ?_
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro hmin
    have h0 : (0 : Fin 5) ∈ ({0, 3, 4} : Set (Fin 5)) := by simp
    refine (isMinimalFeedbackVertexSet_iff.mp hmin).2 0 h0 ?_
    have hEq : ({0, 3, 4} : Set (Fin 5)) \ {0} = {3, 4} := by
      ext x; fin_cases x <;> simp
    rwa [hEq]

end Section5Reductions

/-! ### Bitmask subset extraction helpers -/

section BitmaskHelpers

/-- Select elements of `l` whose index `j` has bit `offset + j` set in `mask`. -/
def maskSubset (l : List ℕ) (mask offset : ℕ) : List ℕ :=
  (l.zipIdx.filter fun p => mask.testBit (offset + p.2)).map Prod.fst

/-- Select elements of `l` whose index `j` has bit `offset + j` clear in `mask`. -/
def maskSubsetCompl (l : List ℕ) (mask offset : ℕ) : List ℕ :=
  (l.zipIdx.filter fun p => !mask.testBit (offset + p.2)).map Prod.fst

/-- Vertices in `V \ C` having at least two neighbors in `C_out`. -/
def highDegIndep (G : Graph) (C C_out : List ℕ) : List ℕ :=
  (G.distinctVertices.filter fun v => !decide (v ∈ C)).filter fun u =>
    decide (2 ≤ (C_out.filter fun c => G.adjBool u c).length)

private lemma map_fst_zipIdx_eq (l : List ℕ) (n : ℕ) :
    (l.zipIdx n).map Prod.fst = l := by
  induction l generalizing n with
  | nil => rfl
  | cons x xs ih => simp [List.zipIdx_cons, ih]

theorem maskSubset_sublist (l : List ℕ) (mask offset : ℕ) :
    (maskSubset l mask offset).Sublist l := by
  have h1 : ((l.zipIdx.filter fun p => mask.testBit (offset + p.2)).map Prod.fst).Sublist
      (l.zipIdx.map Prod.fst) :=
    List.Sublist.map Prod.fst List.filter_sublist
  simpa [maskSubset, map_fst_zipIdx_eq] using h1

theorem maskSubsetCompl_sublist (l : List ℕ) (mask offset : ℕ) :
    (maskSubsetCompl l mask offset).Sublist l := by
  have h1 : ((l.zipIdx.filter fun p => !mask.testBit (offset + p.2)).map Prod.fst).Sublist
      (l.zipIdx.map Prod.fst) :=
    List.Sublist.map Prod.fst List.filter_sublist
  simpa [maskSubsetCompl, map_fst_zipIdx_eq] using h1

theorem maskSubset_eq_of_testBit_eq {l : List ℕ} {m₁ m₂ offset : ℕ}
    (h : ∀ j < l.length, m₁.testBit (offset + j) = m₂.testBit (offset + j)) :
    maskSubset l m₁ offset = maskSubset l m₂ offset := by
  unfold maskSubset
  congr 1
  refine List.filter_congr fun p hp => ?_
  have hj : p.2 < l.length := by
    have hget := List.mem_zipIdx_iff_getElem?.mp hp
    by_contra hlt
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hget
    exact nomatch hget
  exact h p.2 hj

theorem maskSubsetCompl_eq_of_testBit_eq {l : List ℕ} {m₁ m₂ offset : ℕ}
    (h : ∀ j < l.length, m₁.testBit (offset + j) = m₂.testBit (offset + j)) :
    maskSubsetCompl l m₁ offset = maskSubsetCompl l m₂ offset := by
  unfold maskSubsetCompl
  congr 1
  refine List.filter_congr fun p hp => ?_
  have hj : p.2 < l.length := by
    have hget := List.mem_zipIdx_iff_getElem?.mp hp
    by_contra hlt
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hget
    exact nomatch hget
  rw [h p.2 hj]

theorem mem_maskSubset_iff {l : List ℕ} (mask offset v : ℕ) :
    v ∈ maskSubset l mask offset ↔
      ∃ j, ∃ hj : j < l.length, l[j] = v ∧ mask.testBit (offset + j) = true := by
  simp only [maskSubset, List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, j, ⟨hzip, hbit⟩, rfl⟩
    have hget := List.mem_zipIdx_iff_getElem?.mp hzip
    have hj : j < l.length := by
      by_contra h
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
      exact nomatch hget
    rw [List.getElem?_eq_getElem hj] at hget
    exact ⟨j, hj, Option.some.inj hget, hbit⟩
  · rintro ⟨j, hj, rfl, hbit⟩
    exact ⟨l[j], j,
      ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj), hbit⟩, rfl⟩

theorem mem_maskSubsetCompl_iff {l : List ℕ} (mask offset v : ℕ) :
    v ∈ maskSubsetCompl l mask offset ↔
      ∃ j, ∃ hj : j < l.length, l[j] = v ∧ mask.testBit (offset + j) = false := by
  simp only [maskSubsetCompl, List.mem_map, List.mem_filter, Bool.not_eq_true', Prod.exists]
  constructor
  · rintro ⟨a, j, ⟨hzip, hbit⟩, rfl⟩
    have hget := List.mem_zipIdx_iff_getElem?.mp hzip
    have hj : j < l.length := by
      by_contra h
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
      exact nomatch hget
    rw [List.getElem?_eq_getElem hj] at hget
    exact ⟨j, hj, Option.some.inj hget, hbit⟩
  · rintro ⟨j, hj, rfl, hbit⟩
    exact ⟨l[j], j,
      ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj), hbit⟩, rfl⟩

theorem maskSubset_disjoint_compl {l : List ℕ} (hnd : l.Nodup) (mask offset : ℕ) :
    ∀ v, v ∈ maskSubset l mask offset → v ∉ maskSubsetCompl l mask offset := by
  intro v hv1 hv2
  obtain ⟨j1, hj1, h1, hb1⟩ := (mem_maskSubset_iff mask offset v).mp hv1
  obtain ⟨j2, hj2, h2, hb2⟩ := (mem_maskSubsetCompl_iff mask offset v).mp hv2
  have hjeq : j1 = j2 := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans h2.symm)
  subst hjeq
  rw [hb1] at hb2
  exact nomatch hb2

theorem mem_maskSubset_or_compl {l : List ℕ} (mask offset v : ℕ)
    (hv : v ∈ l) :
    v ∈ maskSubset l mask offset ∨ v ∈ maskSubsetCompl l mask offset := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  cases hb : mask.testBit (offset + j)
  · exact Or.inr ((mem_maskSubsetCompl_iff mask offset _).mpr ⟨j, hj, rfl, hb⟩)
  · exact Or.inl ((mem_maskSubset_iff mask offset _).mpr ⟨j, hj, rfl, hb⟩)

theorem exists_nat_testBit_eq (n : ℕ) (f : ℕ → Bool) :
    ∃ m < 2 ^ n, ∀ i < n, m.testBit i = f i := by
  induction n with
  | zero => exact ⟨0, by norm_num, fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨m, hm, hbits⟩ := ih
    refine ⟨m + if f n then 2 ^ n else 0, ?_, ?_⟩
    · rw [pow_succ']; split_ifs <;> omega
    · intro i hi
      by_cases hin : i = n
      · subst hin
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        split_ifs with hfn
        · have : (m + 2 ^ i) / 2 ^ i = 1 := by
            rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hm]
          simp [this, hfn]
        · simp only [add_zero, Nat.div_eq_of_lt hm]
          cases h : f i
          · rfl
          · exact (hfn h).elim
      · have hlt : i < n := by omega
        split_ifs with hfn
        · have h2n : 2 ^ n = 2 ^ i * (2 * 2 ^ (n - (i + 1))) := by
            have h1 : 2 ^ n = 2 ^ (i + 1) * 2 ^ (n - (i + 1)) := by
              rw [← pow_add, Nat.add_sub_of_le (Nat.succ_le_of_lt hlt)]
            rw [h1, pow_succ]; ring
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h2n,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
          have hmod : 1 &&& (m / 2 ^ i + 2 * 2 ^ (n - (i + 1))) = 1 &&& (m / 2 ^ i) := by
            rw [Nat.and_comm 1, Nat.and_comm 1]
            simp only [Nat.and_one_is_mod]; omega
          rw [hmod]
          simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hbits i hlt
        · simpa using hbits i hlt

theorem testBit_add_mul_two_pow_lt {a m1 m2 i : ℕ} (hi : i < a) :
    (m1 + 2 ^ a * m2).testBit i = m1.testBit i := by
  have h2a : 2 ^ a = 2 ^ i * (2 * 2 ^ (a - (i + 1))) := by
    have h1 : 2 ^ a = 2 ^ (i + 1) * 2 ^ (a - (i + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.succ_le_of_lt hi)]
    rw [h1, pow_succ]; ring
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hdiv : (m1 + 2 ^ a * m2) / 2 ^ i = m1 / 2 ^ i + 2 * (2 ^ (a - (i + 1)) * m2) := by
    have hmul : 2 ^ a * m2 = 2 ^ i * (2 * (2 ^ (a - (i + 1)) * m2)) := by rw [h2a]; ring
    rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
  rw [hdiv]
  have hmod : 1 &&& (m1 / 2 ^ i + 2 * (2 ^ (a - (i + 1)) * m2)) = 1 &&& (m1 / 2 ^ i) := by
    rw [Nat.and_comm 1, Nat.and_comm 1]
    simp only [Nat.and_one_is_mod]; omega
  rw [hmod]

theorem testBit_add_mul_two_pow_ge {a m1 m2 j : ℕ} (hm1 : m1 < 2 ^ a) :
    (m1 + 2 ^ a * m2).testBit (a + j) = m2.testBit j := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos a), Nat.div_eq_of_lt hm1, zero_add]

theorem highDegIndep_sublist (G : Graph) (C C_out : List ℕ) :
    (highDegIndep G C C_out).Sublist G.distinctVertices :=
  List.filter_sublist.trans List.filter_sublist

theorem highDegIndep_nodup (G : Graph) (C C_out : List ℕ) :
    (highDegIndep G C C_out).Nodup :=
  G.nodup_distinctVertices.sublist (highDegIndep_sublist G C C_out)

theorem mem_highDegIndep_iff {G : Graph} {C C_out : List ℕ} {u : ℕ} :
    u ∈ highDegIndep G C C_out ↔
      u ∈ G.vertices ∧ u ∉ C ∧ 2 ≤ (C_out.filter fun c => G.adjBool u c).length := by
  simp only [highDegIndep, List.mem_filter, Graph.mem_distinctVertices, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, and_assoc]

/-- Adding an independent set of degree-`≤ 1` vertices into an acyclic induced subgraph preserves
acyclicity. -/
theorem isAcyclic_induce_union_indep_deg_le_one {V : Type*}
    {G : SimpleGraph V} {A : Set V} {B : Finset V}
    (hA : (G.induce A).IsAcyclic)
    (hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hB_deg : ∀ u ∈ B, ∀ x ∈ A, ∀ y ∈ A, G.Adj u x → G.Adj u y → x = y) :
    (G.induce (A ∪ (B : Set V))).IsAcyclic := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.union_empty]
    exact hA
  | @insert b B' hb ih =>
    have hB' : (G.induce (A ∪ (B' : Set V))).IsAcyclic :=
      ih (fun u hu v hv => hB_indep u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv))
        (fun u hu => hB_deg u (Finset.mem_insert_of_mem hu))
    by_cases hbA : b ∈ A
    · have hEq : A ∪ ((insert b B' : Finset V) : Set V) = A ∪ (B' : Set V) := by
        ext x; simp only [Set.mem_union, Finset.mem_coe, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hbA
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      rwa [hEq]
    · have hEq : A ∪ ((insert b B' : Finset V) : Set V) = insert b (A ∪ (B' : Set V)) := by
        ext x; simp only [Set.mem_union, Finset.mem_coe, Finset.mem_insert, Set.mem_insert_iff]
        tauto
      rw [hEq]
      refine isAcyclic_induce_insert_of_deg_le_one hB'
        (fun h => h.elim hbA hb) fun x hx y hy hbx hby => ?_
      have hxA : x ∈ A := by
        rcases hx with h | h
        · exact h
        · exact (hB_indep b (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem h) hbx).elim
      have hyA : y ∈ A := by
        rcases hy with h | h
        · exact h
        · exact (hB_indep b (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem h) hby).elim
      exact hB_deg b (Finset.mem_insert_self _ _) x hxA y hyA hbx hby

@[fun_prop]
theorem computableInPolyTime_maskSubset :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => maskSubset p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encNat) encUnary) (encList encNat) := by
  unfold maskSubset
  let encIn := encPair (encPair (encList encNat) encNat) encUnary
  have hl : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1)
      encIn (encList encNat) := (fst _ _).comp (fst _ _)
  have hmask : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2) encIn encNat :=
    (snd _ _).comp (fst _ _)
  have hoff : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2)
      encIn encUnary := snd _ _
  have hflt : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ =>
        p.1.1.zipIdx.filter fun q => p.1.2.testBit (p.2 + q.2))
      encIn (encList (encPair encNat encUnary)) := by
    refine filterWithInput ((zipIdx encNat).comp hl) ?_
    exact binary_testBit (hmask.comp (fst _ _))
      (unary_add.comp ((hoff.comp (fst _ _)).prod ((snd encNat encUnary).comp (snd _ _))))
  exact mapWithInput hflt ((fst encNat encUnary).comp (snd _ _))

@[fun_prop]
theorem computableInPolyTime_maskSubsetCompl :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => maskSubsetCompl p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encNat) encUnary) (encList encNat) := by
  unfold maskSubsetCompl
  let encIn := encPair (encPair (encList encNat) encNat) encUnary
  have hl : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1)
      encIn (encList encNat) := (fst _ _).comp (fst _ _)
  have hmask : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2) encIn encNat :=
    (snd _ _).comp (fst _ _)
  have hoff : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2)
      encIn encUnary := snd _ _
  have hflt : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ =>
        p.1.1.zipIdx.filter fun q => !p.1.2.testBit (p.2 + q.2))
      encIn (encList (encPair encNat encUnary)) := by
    refine filterWithInput ((zipIdx encNat).comp hl) ?_
    exact bool_not.comp (binary_testBit (hmask.comp (fst _ _))
      (unary_add.comp ((hoff.comp (fst _ _)).prod ((snd encNat encUnary).comp (snd _ _)))))
  exact mapWithInput hflt ((fst encNat encUnary).comp (snd _ _))

@[fun_prop]
theorem computableInPolyTime_highDegIndep :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => highDegIndep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  unfold highDegIndep
  let encIn := encPair (encPair encGraph (encList encNat)) (encList encNat)
  have hG : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => p.1.1)
      encIn encGraph := (fst _ _).comp (fst _ _)
  have hC : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => p.1.2)
      encIn (encList encNat) := (snd _ _).comp (fst _ _)
  have hCout : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => p.2)
      encIn (encList encNat) := snd _ _
  have hI : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × List ℕ =>
        p.1.1.distinctVertices.filter fun v => !decide (v ∈ p.1.2))
      encIn (encList encNat) := by
    refine filterWithInput (Graph.computableInPolyTime_distinctVertices.comp hG) ?_
    exact bool_not.comp (decide_mem (hC.comp (fst _ _)) (snd _ _))
  refine filterWithInput hI ?_
  have hnbrs : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × List ℕ) × ℕ =>
        q.1.2.filter fun c => q.1.1.1.adjBool q.2 c)
      (encPair encIn encNat) (encList encNat) := by
    refine filterWithInput (hCout.comp (fst _ _)) ?_
    exact Graph.computableInPolyTime_adjBool_comp
      (hG.comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _)) (snd _ _)
  exact unary_le.comp ((const 2).prod ((length_list encNat).comp hnbrs))

end BitmaskHelpers

end Papers.arxiv_2208_01953
