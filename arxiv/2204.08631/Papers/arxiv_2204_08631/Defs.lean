module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenwei Huang, Yiao Ju, T. Karthick,
   "Coloring ($P_5$, kite)-free graphs", arXiv:2204.08631 (v1), https://arxiv.org/abs/2204.08631v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.P5Kite
public import PaperLib.Combinatorics.HereditaryGraph.TwoK2Coloring
public import PaperLib.Combinatorics.SimpleGraph.OddGirth

import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
import PaperLib.Combinatorics.StructuralDecomposition.Split
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Core Definitions and Observations (`(O1)`–`(O4)`)

Core predicates, embedding constructors, coloring transfer helpers, and Observations `(O1)`,
`(O3)`, and `(O4)` for `arXiv:2204.08631v1` (*Coloring ($P_5$, kite)-free graphs*,
Huang–Ju–Karthick), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2204_08631.IsReducedP5KiteFree`, `Papers.arxiv_2204_08631.IsP5KiteFree`
- `Papers.arxiv_2204_08631.IsReducedP5KiteFree.induce`, `IsP5KiteFree.induce`,
  `Papers.arxiv_2204_08631.isReducedP5KiteFree_imp_isP5KiteFree`
- `Papers.arxiv_2204_08631.cycleGraphFiveEmbedding`,
  `Papers.arxiv_2204_08631.complCycleGraphEmbedding`
- `Papers.arxiv_2204_08631.cliqueFree_pred_induce_neighborSet` (Observation `(O1)`)
- `Papers.arxiv_2204_08631.triangle_dominating` (Observation `(O3)`)
- `Papers.arxiv_2204_08631.c5_dominating` (Observation `(O4)`)
- `Papers.arxiv_2204_08631.colorable_induce_of_fin_partition`,
  `Papers.arxiv_2204_08631.colorable_add_induce_compl`,
  `Papers.arxiv_2204_08631.colorable_add_induce_sdiff`

## Source correspondence

- `main.tex`, Section 1 (pp. 1–4): forbidden induced subgraphs,
  `(O1)`, `(O3)`, `(O4)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08631

open SimpleGraph

section CorePredicates

variable {V : Type*}

/-- A graph `G` is `(2K_2, K_3 + K_1, C_5 + K_1)`-free. -/
def IsReducedP5KiteFree (G : SimpleGraph V) : Prop :=
  G.IsInducedSubgraphFree twoK2Graph ∧
  G.IsInducedSubgraphFree k3PlusP1Graph ∧
  G.IsInducedSubgraphFree c5PlusK1Graph

lemma isReducedP5KiteFree_def (G : SimpleGraph V) :
    IsReducedP5KiteFree G ↔
      G.IsInducedSubgraphFree twoK2Graph ∧
      G.IsInducedSubgraphFree k3PlusP1Graph ∧
      G.IsInducedSubgraphFree c5PlusK1Graph := Iff.rfl

@[simp, grind =]
theorem isReducedP5KiteFree_iff (G : SimpleGraph V) :
    IsReducedP5KiteFree G ↔
      G.IsInducedSubgraphFree twoK2Graph ∧
      G.IsInducedSubgraphFree k3PlusP1Graph ∧
      G.IsInducedSubgraphFree c5PlusK1Graph := Iff.rfl

/-- A graph `G` is `(P_5, kite)`-free. -/
def IsP5KiteFree (G : SimpleGraph V) : Prop :=
  G.IsInducedSubgraphFree (pathGraph 5) ∧ G.IsInducedSubgraphFree kiteGraphP4

lemma isP5KiteFree_def (G : SimpleGraph V) :
    IsP5KiteFree G ↔
      G.IsInducedSubgraphFree (pathGraph 5) ∧
      G.IsInducedSubgraphFree kiteGraphP4 := Iff.rfl

@[simp, grind =]
theorem isP5KiteFree_iff (G : SimpleGraph V) :
    IsP5KiteFree G ↔
      G.IsInducedSubgraphFree (pathGraph 5) ∧
      G.IsInducedSubgraphFree kiteGraphP4 := Iff.rfl

/-- Every `(2K_2, K_3 + K_1, C_5 + K_1)`-free graph is `(P_5, kite)`-free. -/
theorem isReducedP5KiteFree_imp_isP5KiteFree {G : SimpleGraph V}
    (h : IsReducedP5KiteFree G) : IsP5KiteFree G := by
  rw [isP5KiteFree_iff]
  rw [isReducedP5KiteFree_iff] at h
  exact isInducedSubgraphFree_twoK2_and_k3PlusP1_imp_p5Kite h.1 h.2.1

theorem isReducedP5KiteFree_iff_reducedP5KiteGraphClass {V : Type} (G : SimpleGraph V) :
    IsReducedP5KiteFree G ↔ reducedP5KiteGraphClass G := by
  rw [isReducedP5KiteFree_iff, reducedP5KiteGraphClass_apply]

theorem isP5KiteFree_iff_p5KiteGraphClass {V : Type} (G : SimpleGraph V) :
    IsP5KiteFree G ↔ p5KiteGraphClass G := by
  rw [isP5KiteFree_iff, p5KiteGraphClass_apply]

theorem IsReducedP5KiteFree.twoK2 {G : SimpleGraph V} (h : IsReducedP5KiteFree G) :
    G.IsInducedSubgraphFree twoK2Graph := by
  rw [isReducedP5KiteFree_iff] at h; exact h.1

theorem IsReducedP5KiteFree.k3PlusP1 {G : SimpleGraph V} (h : IsReducedP5KiteFree G) :
    G.IsInducedSubgraphFree k3PlusP1Graph := by
  rw [isReducedP5KiteFree_iff] at h; exact h.2.1

theorem IsReducedP5KiteFree.c5PlusK1 {G : SimpleGraph V} (h : IsReducedP5KiteFree G) :
    G.IsInducedSubgraphFree c5PlusK1Graph := by
  rw [isReducedP5KiteFree_iff] at h; exact h.2.2

theorem IsReducedP5KiteFree.induce {G : SimpleGraph V} (h : IsReducedP5KiteFree G) (S : Set V) :
    IsReducedP5KiteFree (G.induce S) := by
  rw [isReducedP5KiteFree_iff] at h ⊢
  exact ⟨h.1.induce S, h.2.1.induce S, h.2.2.induce S⟩

theorem IsReducedP5KiteFree.of_embedding {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsReducedP5KiteFree H) (f : G ↪g H) : IsReducedP5KiteFree G := by
  rw [isReducedP5KiteFree_iff] at h ⊢
  exact ⟨h.1.of_embedding f, h.2.1.of_embedding f, h.2.2.of_embedding f⟩

theorem IsP5KiteFree.induce {G : SimpleGraph V} (h : IsP5KiteFree G) (S : Set V) :
    IsP5KiteFree (G.induce S) := by
  rw [isP5KiteFree_iff] at h ⊢
  exact ⟨h.1.induce S, h.2.induce S⟩

theorem IsReducedP5KiteFree.not_twoK2 {G : SimpleGraph V} (h : IsReducedP5KiteFree G)
    {v₀ v₁ v₂ v₃ : V} (h01 : G.Adj v₀ v₁) (h23 : G.Adj v₂ v₃)
    (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃)
    (h12 : ¬ G.Adj v₁ v₂) (h13 : ¬ G.Adj v₁ v₃) : False :=
  ((isInducedSubgraphFree_iff _ _).mp h.twoK2).false
    (twoK2GraphEmbedding h01 h23 h02 h03 h12 h13)

theorem IsReducedP5KiteFree.not_k3PlusP1 {G : SimpleGraph V} (h : IsReducedP5KiteFree G)
    {v₀ v₁ v₂ v₃ : V} (h01 : G.Adj v₀ v₁) (h02 : G.Adj v₀ v₂) (h12 : G.Adj v₁ v₂)
    (h03 : ¬ G.Adj v₀ v₃) (h13 : ¬ G.Adj v₁ v₃) (h23 : ¬ G.Adj v₂ v₃) : False :=
  ((isInducedSubgraphFree_iff _ _).mp h.k3PlusP1).false
    (k3PlusP1GraphEmbedding h01 h02 h12 h03 h13 h23)

theorem IsReducedP5KiteFree.not_c5PlusK1 {G : SimpleGraph V} (h : IsReducedP5KiteFree G)
    (f : cycleGraph 5 ↪g G) {v : V} (hv : ∀ i : Fin 5, ¬ G.Adj (f i) v) : False :=
  ((isInducedSubgraphFree_iff _ _).mp h.c5PlusK1).false
    (c5PlusK1GraphEmbedding f hv)

/-- Construct an induced `5`-cycle embedding `cycleGraph 5 ↪g G` from five vertices whose
adjacencies form a chordless cycle `v₀ - v₁ - v₂ - v₃ - v₄ - v₀`. -/
@[expose] def cycleGraphFiveEmbedding {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn13 : ¬ G.Adj v₁ v₃)
    (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) : cycleGraph 5 ↪g G where
  toFun
    | 0 => v₀
    | 1 => v₁
    | 2 => v₂
    | 3 => v₃
    | 4 => v₄
  inj' := fun i j heq ↦ by
    have h02 : v₀ ≠ v₂ := fun h ↦ hn03 (h ▸ h23)
    have h03 : v₀ ≠ v₃ := fun h ↦ hn02 (h ▸ h23.symm)
    have h13 : v₁ ≠ v₃ := fun h ↦ hn14 (h ▸ h34)
    have h14 : v₁ ≠ v₄ := fun h ↦ hn13 (h ▸ h34.symm)
    have h24 : v₂ ≠ v₄ := fun h ↦ hn02 (h ▸ h40.symm)
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd heq (by
          dsimp only
          first
          | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
          | exact h23.ne | exact h23.ne.symm | exact h34.ne | exact h34.ne.symm
          | exact h40.ne | exact h40.ne.symm | exact h02 | exact h02.symm
          | exact h03 | exact h03.symm | exact h13 | exact h13.symm
          | exact h14 | exact h14.symm | exact h24 | exact h24.symm)
  map_rel_iff' := fun {i j} ↦ by
    have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm
    have h43 := h34.symm; have h04 := h40.symm
    have hn20 : ¬ G.Adj v₂ v₀ := fun h ↦ hn02 h.symm
    have hn30 : ¬ G.Adj v₃ v₀ := fun h ↦ hn03 h.symm
    have hn31 : ¬ G.Adj v₃ v₁ := fun h ↦ hn13 h.symm
    have hn41 : ¬ G.Adj v₄ v₁ := fun h ↦ hn14 h.symm
    have hn42 : ¬ G.Adj v₄ v₂ := fun h ↦ hn24 h.symm
    by_cases hij : i = j
    · subst hij; exact iff_of_false (G.loopless.irrefl _) ((cycleGraph 5).loopless.irrefl _)
    · fin_cases i <;> fin_cases j
      all_goals
        first
        | exact absurd rfl hij
        | exact iff_of_true h01 (by decide)
        | exact iff_of_true h10 (by decide)
        | exact iff_of_true h12 (by decide)
        | exact iff_of_true h21 (by decide)
        | exact iff_of_true h23 (by decide)
        | exact iff_of_true h32 (by decide)
        | exact iff_of_true h34 (by decide)
        | exact iff_of_true h43 (by decide)
        | exact iff_of_true h40 (by decide)
        | exact iff_of_true h04 (by decide)
        | exact iff_of_false hn02 (by decide)
        | exact iff_of_false hn20 (by decide)
        | exact iff_of_false hn03 (by decide)
        | exact iff_of_false hn30 (by decide)
        | exact iff_of_false hn13 (by decide)
        | exact iff_of_false hn31 (by decide)
        | exact iff_of_false hn14 (by decide)
        | exact iff_of_false hn41 (by decide)
        | exact iff_of_false hn24 (by decide)
        | exact iff_of_false hn42 (by decide)

@[simp]
theorem cycleGraphFiveEmbedding_apply_zero {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn13 : ¬ G.Adj v₁ v₃)
    (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    cycleGraphFiveEmbedding h01 h12 h23 h34 h40 hn02 hn03 hn13 hn14 hn24 0 = v₀ := rfl

@[simp]
theorem cycleGraphFiveEmbedding_apply_one {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn13 : ¬ G.Adj v₁ v₃)
    (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    cycleGraphFiveEmbedding h01 h12 h23 h34 h40 hn02 hn03 hn13 hn14 hn24 1 = v₁ := rfl

@[simp]
theorem cycleGraphFiveEmbedding_apply_two {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn13 : ¬ G.Adj v₁ v₃)
    (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    cycleGraphFiveEmbedding h01 h12 h23 h34 h40 hn02 hn03 hn13 hn14 hn24 2 = v₂ := rfl

@[simp]
theorem cycleGraphFiveEmbedding_apply_three {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn13 : ¬ G.Adj v₁ v₃)
    (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    cycleGraphFiveEmbedding h01 h12 h23 h34 h40 hn02 hn03 hn13 hn14 hn24 3 = v₃ := rfl

@[simp]
theorem cycleGraphFiveEmbedding_apply_four {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn13 : ¬ G.Adj v₁ v₃)
    (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    cycleGraphFiveEmbedding h01 h12 h23 h34 h40 hn02 hn03 hn13 hn14 hn24 4 = v₄ := rfl

theorem not_c5_of_free {G : SimpleGraph V} (hC5 : G.IsInducedSubgraphFree (cycleGraph 5))
    {v₀ v₁ v₂ v₃ v₄ : V} (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn13 : ¬ G.Adj v₁ v₃)
    (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) : False :=
  ((isInducedSubgraphFree_iff _ _).mp hC5).false
    (cycleGraphFiveEmbedding h01 h12 h23 h34 h40 hn02 hn03 hn13 hn14 hn24)

theorem CliqueFree.not_three {G : SimpleGraph V} (h : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  refine h {a, b, c} ⟨?_, by
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]), Finset.card_pair hbc.ne]⟩
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact hab
  · exact hac
  · exact hab.symm
  · exact absurd rfl hxy
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact absurd rfl hxy

theorem CliqueFree.not_four {G : SimpleGraph V} (h : G.CliqueFree 4) {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) : False := by
  classical
  refine h {a, b, c, d} ⟨?_, by
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne, had.ne]),
      Finset.card_insert_of_notMem (by simp [hbc.ne, hbd.ne]),
      Finset.card_pair hcd.ne]⟩
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact hab
  · exact hac
  · exact had
  · exact hab.symm
  · exact absurd rfl hxy
  · exact hbc
  · exact hbd
  · exact hac.symm
  · exact hbc.symm
  · exact absurd rfl hxy
  · exact hcd
  · exact had.symm
  · exact hbd.symm
  · exact hcd.symm
  · exact absurd rfl hxy

theorem CliqueFree.not_five {G : SimpleGraph V} (h : G.CliqueFree 5) {a b c d e : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d) (hae : G.Adj a e)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hbe : G.Adj b e)
    (hcd : G.Adj c d) (hce : G.Adj c e) (hde : G.Adj d e) : False := by
  classical
  refine h {a, b, c, d, e} ⟨?_, by
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne, had.ne, hae.ne]),
      Finset.card_insert_of_notMem (by simp [hbc.ne, hbd.ne, hbe.ne]),
      Finset.card_insert_of_notMem (by simp [hcd.ne, hce.ne]),
      Finset.card_pair hde.ne]⟩
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact hab
  · exact hac
  · exact had
  · exact hae
  · exact hab.symm
  · exact absurd rfl hxy
  · exact hbc
  · exact hbd
  · exact hbe
  · exact hac.symm
  · exact hbc.symm
  · exact absurd rfl hxy
  · exact hcd
  · exact hce
  · exact had.symm
  · exact hbd.symm
  · exact hcd.symm
  · exact absurd rfl hxy
  · exact hde
  · exact hae.symm
  · exact hbe.symm
  · exact hce.symm
  · exact hde.symm
  · exact absurd rfl hxy

theorem CliqueFree.not_six {G : SimpleGraph V} (h : G.CliqueFree 6) {a b c d e f : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d) (hae : G.Adj a e) (haf : G.Adj a f)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hbe : G.Adj b e) (hbf : G.Adj b f)
    (hcd : G.Adj c d) (hce : G.Adj c e) (hcf : G.Adj c f)
    (hde : G.Adj d e) (hdf : G.Adj d f) (hef : G.Adj e f) : False := by
  classical
  refine h {a, b, c, d, e, f} ⟨?_, by
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne, had.ne, hae.ne, haf.ne]),
      Finset.card_insert_of_notMem (by simp [hbc.ne, hbd.ne, hbe.ne, hbf.ne]),
      Finset.card_insert_of_notMem (by simp [hcd.ne, hce.ne, hcf.ne]),
      Finset.card_insert_of_notMem (by simp [hde.ne, hdf.ne]),
      Finset.card_pair hef.ne]⟩
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact hab
  · exact hac
  · exact had
  · exact hae
  · exact haf
  · exact hab.symm
  · exact absurd rfl hxy
  · exact hbc
  · exact hbd
  · exact hbe
  · exact hbf
  · exact hac.symm
  · exact hbc.symm
  · exact absurd rfl hxy
  · exact hcd
  · exact hce
  · exact hcf
  · exact had.symm
  · exact hbd.symm
  · exact hcd.symm
  · exact absurd rfl hxy
  · exact hde
  · exact hdf
  · exact hae.symm
  · exact hbe.symm
  · exact hce.symm
  · exact hde.symm
  · exact absurd rfl hxy
  · exact hef
  · exact haf.symm
  · exact hbf.symm
  · exact hcf.symm
  · exact hdf.symm
  · exact hef.symm
  · exact absurd rfl hxy

/-- Build an induced antihole `(cycleGraph n)ᶜ ↪g G` (for `n ≥ 5`) from a family `v : Fin n → V`
where non-consecutive vertices are adjacent and consecutive vertices `v i`, `v (i + 1)` are
non-adjacent. -/
@[expose] def complCycleGraphEmbedding {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph V} (v : Fin n → V)
    (hadj : ∀ i j : Fin n, [NeZero n] →
      i ≠ j → j ≠ i + 1 → i ≠ j + 1 → G.Adj (v i) (v j))
    (hnadj : ∀ i : Fin n, [NeZero n] → ¬ G.Adj (v i) (v (i + 1))) :
    (cycleGraph n)ᶜ ↪g G where
  toFun := v
  inj' := fun i j heq ↦ by
    by_contra hij
    have : NeZero n := ⟨by omega⟩
    have hv_val : ∀ k : ℕ, k < n → (OfNat.ofNat k : Fin n).val = k := fun k hk ↦ by
      change Fin.val ⟨k % n, Nat.mod_lt _ (by omega)⟩ = k
      exact Nat.mod_eq_of_lt hk
    have hv1 : (1 : Fin n).val = 1 := hv_val 1 (by omega)
    have hv2 : (2 : Fin n).val = 2 := hv_val 2 (by omega)
    have hv3 : (3 : Fin n).val = 3 := hv_val 3 (by omega)
    have h20 : (2 : Fin n) ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; rw [hv2, Fin.val_zero] at hv; omega
    have h21 : (2 : Fin n) ≠ 1 := fun h ↦ by
      have hv := congrArg Fin.val h; rw [hv2, hv1] at hv; omega
    have h30 : (3 : Fin n) ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; rw [hv3, Fin.val_zero] at hv; omega
    have h40 : (4 : Fin n) ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; rw [hv_val 4 (by omega), Fin.val_zero] at hv; omega
    have h2_eq : (1 + 1 : Fin n) = 2 := by
      apply Fin.ext
      rw [Fin.val_add, hv1, hv2, Nat.mod_eq_of_lt (by omega)]
    have h3_eq : (2 + 1 : Fin n) = 3 := by
      apply Fin.ext
      rw [Fin.val_add, hv2, hv1, hv3, Nat.mod_eq_of_lt (by omega)]
    have h4_eq : (3 + 1 : Fin n) = 4 := by
      apply Fin.ext
      rw [Fin.val_add, hv3, hv1, hv_val 4 (by omega), Nat.mod_eq_of_lt (by omega)]
    have h_sep : ∃ k : Fin n, (G.Adj (v i) (v k) ∧ ¬ G.Adj (v j) (v k)) ∨
        (¬ G.Adj (v i) (v k) ∧ G.Adj (v j) (v k)) := by
      by_cases hji : j = i + 1
      · refine ⟨i + 2, .inl ⟨hadj i (i + 2) ?_ ?_ ?_, ?_⟩⟩
        · intro h; apply h20; simpa using congrArg (· - i) h.symm
        · intro h; apply h21; simpa using congrArg (· - i) h
        · intro h; apply h30
          have h' : i + 2 + 1 = i + 3 := by rw [add_assoc, h3_eq]
          rw [h'] at h
          simpa using congrArg (· - i) h.symm
        · have hstep : i + 2 = j + 1 := by rw [hji, add_assoc, h2_eq]
          rw [hstep]
          exact hnadj j
      · by_cases hij1 : i = j + 1
        · refine ⟨j + 2, .inr ⟨?_, hadj j (j + 2) ?_ ?_ ?_⟩⟩
          · have hstep : j + 2 = i + 1 := by rw [hij1, add_assoc, h2_eq]
            rw [hstep]
            exact hnadj i
          · intro h; apply h20; simpa using congrArg (· - j) h.symm
          · intro h; apply h21; simpa using congrArg (· - j) h
          · intro h; apply h30
            have h' : j + 2 + 1 = j + 3 := by rw [add_assoc, h3_eq]
            rw [h'] at h
            simpa using congrArg (· - j) h.symm
        · by_cases hj2 : j = i + 2
          · refine ⟨i - 1, .inr ⟨fun h ↦ ?_, hadj j (i - 1) ?_ ?_ ?_⟩⟩
            · have hstep : (i - 1) + 1 = i := sub_add_cancel i 1
              exact hnadj (i - 1) (by rw [hstep]; exact h.symm)
            · intro h
              rw [hj2] at h
              have h' := congrArg (· + 1) h
              rw [sub_add_cancel, add_assoc, h3_eq] at h'
              exact h30 (by simpa using congrArg (· - i) h')
            · intro h
              rw [hj2] at h
              have h' := congrArg (· + 1) h
              rw [sub_add_cancel, add_assoc, h2_eq] at h'
              rw [← h4_eq] at h40
              exact h40 (by
                rw [← h2_eq] at h'
                have h'' : i - i = i + (1 + 1 + 1 + 1) - i := by
                  simpa [add_assoc] using congrArg (· - i) h'
                simpa [add_assoc, h2_eq, h3_eq] using h''.symm)
            · intro h
              rw [hj2] at h
              have h' := congrArg (· + 1) h
              rw [sub_add_cancel, add_assoc, h3_eq] at h'
              exact h20 (by
                have h'' := congrArg (· - 1) (congrArg (· - i) h')
                simpa [add_assoc, ← h3_eq] using h'')
          · refine ⟨i + 1, .inr ⟨hnadj i, hadj j (i + 1) ?_ ?_ ?_⟩⟩
            · exact hji
            · intro h
              exact hij (add_right_cancel h)
            · intro h
              apply hj2
              rw [h, add_assoc, h2_eq]
    rcases h_sep with ⟨k, ⟨ha, hna⟩ | ⟨hna, ha⟩⟩
    · rw [heq] at ha; exact hna ha
    · rw [heq] at hna; exact hna ha
  map_rel_iff' := fun {i j} ↦ by
    have : NeZero n := ⟨by omega⟩
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hji : j = i + 1
      · subst hji
        refine iff_of_false (hnadj i) fun hc ↦ ?_
        exact hc.2 (TauCeti.cycleGraph_adj_add_one (by omega) i)
      · by_cases hij1 : i = j + 1
        · subst hij1
          refine iff_of_false (fun h ↦ hnadj j h.symm) fun hc ↦ ?_
          exact hc.2 (TauCeti.cycleGraph_adj_add_one (by omega) j).symm
        · refine iff_of_true (hadj i j hij hji hij1) ⟨hij, fun hadjc ↦ ?_⟩
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadjc with h | h
          · exact hji h
          · exact hij1 h

@[simp]
theorem complCycleGraphEmbedding_apply {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph V}
    (v : Fin n → V)
    (hadj : ∀ i j : Fin n, [NeZero n] →
      i ≠ j → j ≠ i + 1 → i ≠ j + 1 → G.Adj (v i) (v j))
    (hnadj : ∀ i : Fin n, [NeZero n] → ¬ G.Adj (v i) (v (i + 1))) (i : Fin n) :
    complCycleGraphEmbedding hn v hadj hnadj i = v i := rfl

end CorePredicates

section Observations

variable {V : Type*}

/-- Observation `(O1)`: in a `K_t`-free graph (`t ≥ 1`), for any vertex `v`,
the neighborhood subgraph `G[N(v)]` is `K_{t-1}`-free. -/
theorem cliqueFree_pred_induce_neighborSet {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t)
    (hKt : G.CliqueFree t) (v : V) :
    (G.induce (G.neighborSet v)).CliqueFree (t - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simpa using CliqueFree.induce_neighborSet hKt v

/-- Observation `(O3)`: in a `(K_3 + K_1)`-free graph, every triangle `{a, b, c}`
dominates the rest of the graph, i.e., every vertex has at least one neighbor in `{a, b, c}`. -/
theorem triangle_dominating {G : SimpleGraph V} (h : G.IsInducedSubgraphFree k3PlusP1Graph)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) (u : V) :
    G.Adj u a ∨ G.Adj u b ∨ G.Adj u c := by
  by_contra! hna
  exact ((isInducedSubgraphFree_iff _ _).mp h).false
    (k3PlusP1GraphEmbedding hab hac hbc
      (fun h' ↦ hna.1 h'.symm) (fun h' ↦ hna.2.1 h'.symm) (fun h' ↦ hna.2.2 h'.symm))

/-- Observation `(O4)`: in a `(C_5 + K_1)`-free graph, every induced `5`-cycle
dominates the rest of the graph. -/
theorem c5_dominating {G : SimpleGraph V} (h : G.IsInducedSubgraphFree c5PlusK1Graph)
    (f : cycleGraph 5 ↪g G) (u : V) : ∃ i : Fin 5, G.Adj u (f i) := by
  by_contra! hna
  exact ((isInducedSubgraphFree_iff _ _).mp h).false
    (c5PlusK1GraphEmbedding f fun i ↦ fun h' ↦ hna i h'.symm)

end Observations

section ColoringHelpers

variable {V : Type*}

/-- Colorability of `G.induce s` from a coloring of `G`. -/
theorem colorable_induce_of_colorable {G : SimpleGraph V} {c : ℕ}
    (h : G.Colorable c) (s : Set V) : (G.induce s).Colorable c :=
  h.induce s

/-- Colorability transfer under an isomorphism `G ≃g H`. -/
theorem colorable_of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {c : ℕ} (hH : H.Colorable c) : G.Colorable c := by
  rcases hH with ⟨col⟩
  exact ⟨col.comp e.toHom⟩

/-- An independent set in `G` induces a `1`-colorable subgraph. -/
theorem colorable_one_induce_of_isIndepSet {G : SimpleGraph V} {s : Set V}
    (hs : G.IsIndepSet s) : (G.induce s).Colorable 1 := by
  refine ⟨Coloring.mk (fun _ ↦ 0) ?_⟩
  intro x y hxy _
  exact hs x.2 y.2 (Subtype.coe_ne_coe.mpr hxy.ne) hxy

/-- A `Colorable c` witness on `G.induce s` built directly from an explicit `c`-coloring function
showing adjacent vertices in `s` receive distinct colors. -/
theorem colorable_induce_of_coloring {G : SimpleGraph V} {s : Set V} {c : ℕ}
    (f : V → Fin c) (hf : ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → f u ≠ f v) :
    (G.induce s).Colorable c :=
  ⟨Coloring.mk (fun u ↦ f u.1) fun {u v} huv ↦ hf u.1 u.2 v.1 v.2 huv⟩

/-- If `s` can be covered by `c` stable sets `S 0, ..., S (c - 1)`, then `G.induce s` is
`c`-colorable. -/
theorem colorable_induce_of_fin_partition {G : SimpleGraph V} {s : Set V} {c : ℕ}
    (S : Fin c → Set V) (hcov : ∀ u ∈ s, ∃ i : Fin c, u ∈ S i)
    (hind : ∀ i : Fin c, G.IsIndepSet (S i)) :
    (G.induce s).Colorable c := by
  classical
  refine ⟨Coloring.mk (fun u ↦ (hcov u.1 u.2).choose) ?_⟩
  intro u v huv heq
  have hu : u.1 ∈ S (hcov u.1 u.2).choose := (hcov u.1 u.2).choose_spec
  have hv : v.1 ∈ S (hcov v.1 v.2).choose := (hcov v.1 v.2).choose_spec
  rw [← heq] at hv
  exact hind _ hu hv (Subtype.coe_ne_coe.mpr huv.ne) huv

/-- If `G.induce s` is `c₁`-colorable and `G.induce (V \ s)` is `c₂`-colorable, then `G` is
`(c₁ + c₂)`-colorable. -/
theorem colorable_add_induce_compl {G : SimpleGraph V} (s : Set V) {c₁ c₂ : ℕ}
    (h₁ : (G.induce s).Colorable c₁) (h₂ : (G.induce sᶜ).Colorable c₂) :
    G.Colorable (c₁ + c₂) :=
  colorable_of_union_induce (fun v ↦ em (v ∈ s)) h₁ h₂

/-- If `G.induce (t ∩ s)` is `c₁`-colorable and `G.induce (t \ s)` is `c₂`-colorable, then
`G.induce t` is `(c₁ + c₂)`-colorable. -/
theorem colorable_add_induce_sdiff {G : SimpleGraph V} (t s : Set V) {c₁ c₂ : ℕ}
    (h₁ : (G.induce (t ∩ s)).Colorable c₁) (h₂ : (G.induce (t \ s)).Colorable c₂) :
    (G.induce t).Colorable (c₁ + c₂) :=
  colorable_induce_of_subset_union
    (fun v hv ↦ by by_cases hvs : v ∈ s <;> [exact .inl ⟨hv, hvs⟩; exact .inr ⟨hv, hvs⟩])
    h₁ h₂

end ColoringHelpers

end Papers.arxiv_2204_08631
