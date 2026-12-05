module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Gutiérrez, Hugo Parlier, Paul Turner,
   "Quadratis Puzzles", arXiv:2208.01367, https://arxiv.org/abs/2208.01367. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01367.ExampleBoards
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases

/-!
# Quadratis Puzzles: Small Configuration Graphs and Edge Counts

Formalization of the small-board configuration graphs and double-counting edge count from
`QuadratisPuzzlesFinalVersion.tex` (`arXiv:2208.01367`).

## Main declarations

- `Papers.arxiv_2208_01367.twoByTwoChromaIso`,
  `Papers.arxiv_2208_01367.twoByTwoChromaIsoCompleteBipartite`,
  `Papers.arxiv_2208_01367.card_vertices_twoByTwoChroma`,
  `Papers.arxiv_2208_01367.card_edges_twoByTwoChroma`,
  `Papers.arxiv_2208_01367.twoByTwoChroma_connected`: explicit graph isomorphism between the
  `2 × 2` `(2, 2)` chroma-squares configuration graph (Figure 5) and `completeBipartiteGraph (Fin 2)
  (Fin 4)`, together with its 6 vertices, 8 edges, and connectivity.
- `Papers.arxiv_2208_01367.card_threeByThreeChromaConfig`,
  `Papers.arxiv_2208_01367.card_edges_threeByThreeChroma`: exact vertex count (`1680`) and
  double-counted edge count (`9720`) of the `3 × 3` `(3, 3, 3)` chroma-squares configuration graph.

## Source correspondence

`QuadratisPuzzlesFinalVersion.tex` (`arXiv:2208.01367`):
- Section *The configuration spaces of puzzles* (L148–L155, Figure 5 `GraphSimple.pdf`):
  `twoByTwoChromaIso`, `twoByTwoChromaIsoCompleteBipartite`, `card_vertices_twoByTwoChroma`,
  `card_edges_twoByTwoChroma`, `twoByTwoChroma_connected`.
- Section *The first examples: chroma-squares* (L220): `card_threeByThreeChromaConfig`,
  `card_edges_threeByThreeChroma`.

## Formalization notes

None in this module (see `Papers/arxiv_2208_01367/README.md` under `## Formalization Notes` for
the Figure 8(b) configuration count).
-/

public section

namespace Papers.arxiv_2208_01367

open scoped Nat

/-- Scoped decidable adjacency for `configGraph O counts`. -/
noncomputable scoped instance instDecidableRelConfigGraphAdj
    {Sq Col : Type*} [Fintype Sq] [DecidableEq Sq] [Fintype Col] [DecidableEq Col]
    (O : Dynamics.Origami Sq) (counts : Col → ℕ) :
    DecidableRel (configGraph O counts).Adj :=
  fun _ _ ↦ Classical.propDecidable _

section TwoByTwoChroma

private def twoByTwoToSum (f : Config (gridSquares 2) (Fin 2) (chromaScheme 2)) :
    Fin 2 ⊕ Fin 4 :=
  if f.color (gridEquiv 2 (0, 0)) = f.color (gridEquiv 2 (1, 1)) then
    Sum.inl (f.color (gridEquiv 2 (0, 0)))
  else if f.color (gridEquiv 2 (0, 1)) = f.color (gridEquiv 2 (1, 1)) then
    Sum.inr (if f.color (gridEquiv 2 (0, 1)) = 0 then 0 else 1)
  else
    Sum.inr (if f.color (gridEquiv 2 (0, 0)) = 0 then 2 else 3)

private def twoByTwoColorAt : Fin 2 ⊕ Fin 4 → Fin 2 × Fin 2 → Fin 2
  | Sum.inl 0, (i, j) => if i = j then 0 else 1
  | Sum.inl 1, (i, j) => if i = j then 1 else 0
  | Sum.inr 0, (_, j) => if j = 1 then 0 else 1
  | Sum.inr 1, (_, j) => if j = 0 then 0 else 1
  | Sum.inr 2, (i, _) => if i = 0 then 0 else 1
  | Sum.inr 3, (i, _) => if i = 1 then 0 else 1

private def twoByTwoOfSum (x : Fin 2 ⊕ Fin 4) :
    Config (gridSquares 2) (Fin 2) (chromaScheme 2) where
  color s := twoByTwoColorAt x ((gridEquiv 2).symm s)
  card_fiber c := by
    have hcard : (Finset.univ.filter fun s : gridSquares 2 ↦
        twoByTwoColorAt x ((gridEquiv 2).symm s) = c).card =
        (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ twoByTwoColorAt x p = c).card := by
      refine Finset.card_bij (fun s _ ↦ (gridEquiv 2).symm s) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact hs
      · intro s₁ _ s₂ _ h; exact (gridEquiv 2).symm.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨gridEquiv 2 p, by simpa using hp, (gridEquiv 2).symm_apply_apply p⟩
    rw [hcard, chromaScheme_apply]
    rcases x with a | b <;> fin_cases c
    · fin_cases a <;> decide
    · fin_cases a <;> decide
    · fin_cases b <;> decide
    · fin_cases b <;> decide

private lemma twoByTwoOfSum_color (x : Fin 2 ⊕ Fin 4) (i j : Fin 2) :
    (twoByTwoOfSum x).color (gridEquiv 2 (i, j)) = twoByTwoColorAt x (i, j) := by
  dsimp only [twoByTwoOfSum]
  rw [(gridEquiv 2).symm_apply_apply]

private lemma twoByTwo_card_zero (f : Config (gridSquares 2) (Fin 2) (chromaScheme 2)) :
    (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ f.color (gridEquiv 2 p) = 0).card = 2 := by
  calc
    (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ f.color (gridEquiv 2 p) = 0).card =
        (Finset.univ.filter fun s : gridSquares 2 ↦ f.color s = 0).card := by
      refine Finset.card_bij (fun p _ ↦ gridEquiv 2 p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ heq; exact (gridEquiv 2).injective heq
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨(gridEquiv 2).symm s, by simpa using hs, (gridEquiv 2).apply_symm_apply s⟩
    _ = 2 := by simpa using f.card_fiber 0

private def twoByTwoEquiv :
    Config (gridSquares 2) (Fin 2) (chromaScheme 2) ≃ Fin 2 ⊕ Fin 4 where
  toFun := twoByTwoToSum
  invFun := twoByTwoOfSum
  left_inv f := by
    have hsum := twoByTwo_card_zero f
    rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two] at hsum
    ext s
    obtain ⟨⟨i, j⟩, rfl⟩ := (gridEquiv 2).surjective s
    dsimp only [twoByTwoOfSum, twoByTwoToSum]
    rw [(gridEquiv 2).symm_apply_apply]
    generalize hc00 : f.color (gridEquiv 2 (0, 0)) = c00 at hsum ⊢
    generalize hc01 : f.color (gridEquiv 2 (0, 1)) = c01 at hsum ⊢
    generalize hc10 : f.color (gridEquiv 2 (1, 0)) = c10 at hsum ⊢
    generalize hc11 : f.color (gridEquiv 2 (1, 1)) = c11 at hsum ⊢
    fin_cases c00 <;> fin_cases c01 <;> fin_cases c10 <;> fin_cases c11 <;>
      (first
        | exact absurd hsum (by decide)
        | (fin_cases i <;> fin_cases j <;> simp [twoByTwoColorAt, hc00, hc01, hc10, hc11]))
  right_inv x := by
    dsimp only [twoByTwoToSum]
    simp only [twoByTwoOfSum_color]
    rcases x with a | b
    · fin_cases a <;> decide
    · fin_cases b <;> decide

private lemma horizMovePerm_grid2_sq (s : gridSquares 2) :
    horizMovePerm (gridTorusOrigami 2) s ^ 2 = 1 := by
  ext1 x
  obtain ⟨⟨i, j⟩, rfl⟩ := (gridEquiv 2).surjective s
  obtain ⟨⟨i', j'⟩, rfl⟩ := (gridEquiv 2).surjective x
  rw [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  rw [horizMovePerm_gridTorusOrigami, horizMovePerm_gridTorusOrigami]
  by_cases h : j = j'
  · simp only [h, ↓reduceIte]
    fin_cases i' <;> rfl
  · simp [h]

private lemma vertMovePerm_grid2_sq (s : gridSquares 2) :
    vertMovePerm (gridTorusOrigami 2) s ^ 2 = 1 := by
  ext1 x
  obtain ⟨⟨i, j⟩, rfl⟩ := (gridEquiv 2).surjective s
  obtain ⟨⟨i', j'⟩, rfl⟩ := (gridEquiv 2).surjective x
  rw [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  rw [vertMovePerm_gridTorusOrigami, vertMovePerm_gridTorusOrigami]
  by_cases h : i = i'
  · simp only [h, ↓reduceIte]
    fin_cases j' <;> rfl
  · simp [h]

private lemma horizMovePerm_grid2_inv (s : gridSquares 2) :
    (horizMovePerm (gridTorusOrigami 2) s)⁻¹ = horizMovePerm (gridTorusOrigami 2) s :=
  inv_eq_iff_mul_eq_one.mpr (by simpa [sq] using horizMovePerm_grid2_sq s)

private lemma vertMovePerm_grid2_inv (s : gridSquares 2) :
    (vertMovePerm (gridTorusOrigami 2) s)⁻¹ = vertMovePerm (gridTorusOrigami 2) s :=
  inv_eq_iff_mul_eq_one.mpr (by simpa [sq] using vertMovePerm_grid2_sq s)

private lemma horizMovePerm_grid2_eq_row (i j : Fin 2) :
    horizMovePerm (gridTorusOrigami 2) (gridEquiv 2 (i, j)) =
      horizMovePerm (gridTorusOrigami 2) (gridEquiv 2 (0, j)) := by
  ext1 x
  obtain ⟨⟨i', j'⟩, rfl⟩ := (gridEquiv 2).surjective x
  rw [horizMovePerm_gridTorusOrigami, horizMovePerm_gridTorusOrigami]

private lemma vertMovePerm_grid2_eq_col (i j : Fin 2) :
    vertMovePerm (gridTorusOrigami 2) (gridEquiv 2 (i, j)) =
      vertMovePerm (gridTorusOrigami 2) (gridEquiv 2 (i, 0)) := by
  ext1 x
  obtain ⟨⟨i', j'⟩, rfl⟩ := (gridEquiv 2).surjective x
  rw [vertMovePerm_gridTorusOrigami, vertMovePerm_gridTorusOrigami]

private lemma configGraph_grid2_adj_iff
    (f₁ f₂ : Config (gridSquares 2) (Fin 2) (chromaScheme 2)) :
    (configGraph (gridTorusOrigami 2) (chromaScheme 2)).Adj f₁ f₂ ↔
      f₁ ≠ f₂ ∧
        ((∃ j : Fin 2, f₂ =
          applyMove (horizMovePerm (gridTorusOrigami 2) (gridEquiv 2 (0, j))) f₁) ∨
        (∃ i : Fin 2, f₂ =
          applyMove (vertMovePerm (gridTorusOrigami 2) (gridEquiv 2 (i, 0))) f₁)) := by
  rw [configGraph_adj_iff]
  constructor
  · rintro ⟨hne, s, h1 | h2 | h3 | h4⟩
    · refine ⟨hne, Or.inl ⟨((gridEquiv 2).symm s).2, ?_⟩⟩
      rw [h1, ← horizMovePerm_grid2_eq_row ((gridEquiv 2).symm s).1, Equiv.apply_symm_apply]
    · refine ⟨hne, Or.inl ⟨((gridEquiv 2).symm s).2, ?_⟩⟩
      rw [h2, horizMovePerm_grid2_inv,
        ← horizMovePerm_grid2_eq_row ((gridEquiv 2).symm s).1, Equiv.apply_symm_apply]
    · refine ⟨hne, Or.inr ⟨((gridEquiv 2).symm s).1, ?_⟩⟩
      rw [h3, ← vertMovePerm_grid2_eq_col _ ((gridEquiv 2).symm s).2, Equiv.apply_symm_apply]
    · refine ⟨hne, Or.inr ⟨((gridEquiv 2).symm s).1, ?_⟩⟩
      rw [h4, vertMovePerm_grid2_inv,
        ← vertMovePerm_grid2_eq_col _ ((gridEquiv 2).symm s).2, Equiv.apply_symm_apply]
  · rintro ⟨hne, ⟨j, rfl⟩ | ⟨i, rfl⟩⟩
    · exact ⟨hne, gridEquiv 2 (0, j), Or.inl rfl⟩
    · exact ⟨hne, gridEquiv 2 (i, 0), Or.inr (Or.inr (Or.inl rfl))⟩

private lemma twoByTwoOfSum_horizMove (j : Fin 2) (x : Fin 2 ⊕ Fin 4) :
    applyMove (horizMovePerm (gridTorusOrigami 2) (gridEquiv 2 (0, j))) (twoByTwoOfSum x) =
      twoByTwoOfSum (match x, j with
        | Sum.inl 0, 0 => Sum.inr 3
        | Sum.inl 0, 1 => Sum.inr 2
        | Sum.inl 1, 0 => Sum.inr 2
        | Sum.inl 1, 1 => Sum.inr 3
        | Sum.inr 2, 0 => Sum.inl 1
        | Sum.inr 2, 1 => Sum.inl 0
        | Sum.inr 3, 0 => Sum.inl 0
        | Sum.inr 3, 1 => Sum.inl 1
        | y, _ => y) := by
  ext s
  obtain ⟨⟨i', j'⟩, rfl⟩ := (gridEquiv 2).surjective s
  rw [applyMove_color, horizMovePerm_grid2_inv, horizMovePerm_gridTorusOrigami]
  simp only [twoByTwoOfSum_color]
  rcases x with a | b
  · fin_cases a <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> rfl
  · fin_cases b <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> rfl

private lemma twoByTwoOfSum_vertMove (i : Fin 2) (x : Fin 2 ⊕ Fin 4) :
    applyMove (vertMovePerm (gridTorusOrigami 2) (gridEquiv 2 (i, 0))) (twoByTwoOfSum x) =
      twoByTwoOfSum (match x, i with
        | Sum.inl 0, 0 => Sum.inr 0
        | Sum.inl 0, 1 => Sum.inr 1
        | Sum.inl 1, 0 => Sum.inr 1
        | Sum.inl 1, 1 => Sum.inr 0
        | Sum.inr 0, 0 => Sum.inl 0
        | Sum.inr 0, 1 => Sum.inl 1
        | Sum.inr 1, 0 => Sum.inl 1
        | Sum.inr 1, 1 => Sum.inl 0
        | y, _ => y) := by
  ext s
  obtain ⟨⟨i', j'⟩, rfl⟩ := (gridEquiv 2).surjective s
  rw [applyMove_color, vertMovePerm_grid2_inv, vertMovePerm_gridTorusOrigami]
  simp only [twoByTwoOfSum_color]
  rcases x with a | b
  · fin_cases a <;> fin_cases i <;> fin_cases i' <;> fin_cases j' <;> rfl
  · fin_cases b <;> fin_cases i <;> fin_cases i' <;> fin_cases j' <;> rfl

private lemma twoByTwoOfSum_adj_iff (u v : Fin 2 ⊕ Fin 4) :
    (configGraph (gridTorusOrigami 2) (chromaScheme 2)).Adj
        (twoByTwoOfSum u) (twoByTwoOfSum v) ↔
      (completeBipartiteGraph (Fin 2) (Fin 4)).Adj u v := by
  have hinj : Function.Injective twoByTwoOfSum := twoByTwoEquiv.symm.injective
  constructor
  · intro hadj
    rw [configGraph_grid2_adj_iff] at hadj
    rcases hadj with ⟨hne, ⟨j, hv⟩ | ⟨i, hv⟩⟩
    · rw [twoByTwoOfSum_horizMove] at hv
      have hne' : u ≠ v := fun h ↦ hne (congrArg twoByTwoOfSum h)
      have heq := hinj hv
      rcases u with a | b
      · fin_cases a <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.isValue] at heq <;> subst heq <;> simp
      · fin_cases b <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue] at heq <;>
          (first | exact absurd heq.symm hne' | (subst heq; simp))
    · rw [twoByTwoOfSum_vertMove] at hv
      have hne' : u ≠ v := fun h ↦ hne (congrArg twoByTwoOfSum h)
      have heq := hinj hv
      rcases u with a | b
      · fin_cases a <;> fin_cases i <;>
          simp only [Fin.zero_eta, Fin.isValue] at heq <;> subst heq <;> simp
      · fin_cases b <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue] at heq <;>
          (first | exact absurd heq.symm hne' | (subst heq; simp))
  · intro hadj
    suffices hdir : ∀ (a : Fin 2) (b : Fin 4),
        (configGraph (gridTorusOrigami 2) (chromaScheme 2)).Adj
          (twoByTwoOfSum (Sum.inl a)) (twoByTwoOfSum (Sum.inr b)) by
      rcases u with a | b <;> rcases v with a' | b'
      · simp at hadj
      · exact hdir a b'
      · exact (hdir a' b).symm
      · simp at hadj
    intro a b
    rw [configGraph_grid2_adj_iff]
    refine ⟨fun h ↦ absurd (hinj h) (by simp), ?_⟩
    fin_cases a <;> fin_cases b <;> dsimp only
    · exact Or.inr ⟨0, (twoByTwoOfSum_vertMove 0 (Sum.inl 0)).symm⟩
    · exact Or.inr ⟨1, (twoByTwoOfSum_vertMove 1 (Sum.inl 0)).symm⟩
    · exact Or.inl ⟨1, (twoByTwoOfSum_horizMove 1 (Sum.inl 0)).symm⟩
    · exact Or.inl ⟨0, (twoByTwoOfSum_horizMove 0 (Sum.inl 0)).symm⟩
    · exact Or.inr ⟨1, (twoByTwoOfSum_vertMove 1 (Sum.inl 1)).symm⟩
    · exact Or.inr ⟨0, (twoByTwoOfSum_vertMove 0 (Sum.inl 1)).symm⟩
    · exact Or.inl ⟨0, (twoByTwoOfSum_horizMove 0 (Sum.inl 1)).symm⟩
    · exact Or.inl ⟨1, (twoByTwoOfSum_horizMove 1 (Sum.inl 1)).symm⟩

/-- Explicit graph isomorphism from the `2 × 2` `(2, 2)` chroma-squares configuration graph
(Figure 5) to the complete bipartite graph $K_{2,4}$. -/
noncomputable def twoByTwoChromaIso :
    configGraph (gridTorusOrigami 2) (chromaScheme 2) ≃g
      completeBipartiteGraph (Fin 2) (Fin 4) where
  toEquiv := twoByTwoEquiv
  map_rel_iff' := by
    intro f₁ f₂
    have hf := twoByTwoOfSum_adj_iff (twoByTwoEquiv f₁) (twoByTwoEquiv f₂)
    change (configGraph (gridTorusOrigami 2) (chromaScheme 2)).Adj
        (twoByTwoEquiv.symm (twoByTwoEquiv f₁)) (twoByTwoEquiv.symm (twoByTwoEquiv f₂)) ↔
      (completeBipartiteGraph (Fin 2) (Fin 4)).Adj (twoByTwoEquiv f₁) (twoByTwoEquiv f₂) at hf
    simpa only [Equiv.symm_apply_apply] using hf.symm

/-- The `2 × 2` `(2, 2)` chroma-squares configuration graph is isomorphic to $K_{2,4}$
(Figure 5). -/
theorem twoByTwoChromaIsoCompleteBipartite :
    Nonempty (configGraph (gridTorusOrigami 2) (chromaScheme 2) ≃g
      completeBipartiteGraph (Fin 2) (Fin 4)) :=
  ⟨twoByTwoChromaIso⟩

/-- The `2 × 2` `(2, 2)` chroma-squares configuration space has 6 vertices. -/
theorem card_vertices_twoByTwoChroma :
    Fintype.card (Config (gridSquares 2) (Fin 2) (chromaScheme 2)) = 6 := by
  rw [Fintype.card_congr twoByTwoEquiv]
  decide

/-- The `2 × 2` `(2, 2)` chroma-squares configuration graph has 8 edges. -/
theorem card_edges_twoByTwoChroma :
    (configGraph (gridTorusOrigami 2) (chromaScheme 2)).edgeFinset.card = 8 := by
  let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 4)).Adj := fun v w ↦
    inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))
  rw [SimpleGraph.Iso.card_edgeFinset_eq twoByTwoChromaIso]
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges
    (completeBipartiteGraph (Fin 2) (Fin 4))
  have hdeg_l : ∀ a : Fin 2,
      (completeBipartiteGraph (Fin 2) (Fin 4)).degree (Sum.inl a) = 4 := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    have hset : (Finset.univ.filter fun w : Fin 2 ⊕ Fin 4 ↦
        (completeBipartiteGraph (Fin 2) (Fin 4)).Adj (Sum.inl a) w) =
        Finset.univ.image Sum.inr := by
      ext w; rcases w with a' | b' <;> simp
    rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
      Fintype.card_fin]
  have hdeg_r : ∀ b : Fin 4,
      (completeBipartiteGraph (Fin 2) (Fin 4)).degree (Sum.inr b) = 2 := by
    intro b
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    have hset : (Finset.univ.filter fun w : Fin 2 ⊕ Fin 4 ↦
        (completeBipartiteGraph (Fin 2) (Fin 4)).Adj (Sum.inr b) w) =
        Finset.univ.image Sum.inl := by
      ext w; rcases w with a' | b' <;> simp
    rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin]
  rw [Fintype.sum_sum_type] at hsum
  simp only [hdeg_l, hdeg_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

/-- The `2 × 2` `(2, 2)` chroma-squares configuration graph is connected. -/
theorem twoByTwoChroma_connected :
    (configGraph (gridTorusOrigami 2) (chromaScheme 2)).Connected := by
  rw [twoByTwoChromaIso.connected_iff]
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨Sum.inl 0⟩ }
  rcases u with a | b <;> rcases v with a' | b'
  · exact (SimpleGraph.Adj.reachable (by simp : (completeBipartiteGraph (Fin 2) (Fin 4)).Adj
      (Sum.inl a) (Sum.inr 0))).trans
      (SimpleGraph.Adj.reachable (by simp : (completeBipartiteGraph (Fin 2) (Fin 4)).Adj
        (Sum.inr 0) (Sum.inl a')))
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact (SimpleGraph.Adj.reachable (by simp : (completeBipartiteGraph (Fin 2) (Fin 4)).Adj
      (Sum.inr b) (Sum.inl 0))).trans
      (SimpleGraph.Adj.reachable (by simp : (completeBipartiteGraph (Fin 2) (Fin 4)).Adj
        (Sum.inl 0) (Sum.inr b')))

end TwoByTwoChroma

section ThreeByThreeChroma

/-- The `3 × 3` `(3, 3, 3)` chroma-squares configuration space has 1680 vertices. -/
theorem card_threeByThreeChromaConfig :
    Fintype.card (Config (gridSquares 3) (Fin 3) (chromaScheme 3)) = 1680 := by
  have hsum : ∑ c : Fin 3, chromaScheme 3 c = Fintype.card (gridSquares 3) := by
    rw [Fin.sum_univ_three, Fintype.card_coe, card_gridSquares]
    simp
  have hmul := card_config_mul_prod_factorial (gridSquares 3) (Fin 3) (chromaScheme 3) hsum
  rw [Fintype.card_coe, card_gridSquares] at hmul
  have hprod : ∏ c : Fin 3, (chromaScheme 3 c)! = 216 := by
    rw [Fin.prod_univ_three]
    simp [Nat.factorial]
  have h9 : (3 * 3)! = 1680 * 216 := by decide
  rw [hprod, h9] at hmul
  exact Nat.mul_right_cancel (by positivity) hmul

private noncomputable def movePerm3 : (Fin 3 ⊕ Fin 3) × Bool → Equiv.Perm (gridSquares 3)
  | (Sum.inl j, true) => horizMovePerm (gridTorusOrigami 3) (gridEquiv 3 (0, j))
  | (Sum.inl j, false) => (horizMovePerm (gridTorusOrigami 3) (gridEquiv 3 (0, j)))⁻¹
  | (Sum.inr i, true) => vertMovePerm (gridTorusOrigami 3) (gridEquiv 3 (i, 0))
  | (Sum.inr i, false) => (vertMovePerm (gridTorusOrigami 3) (gridEquiv 3 (i, 0)))⁻¹

private lemma movePerm3_inl_inv_apply (j : Fin 3) (b : Bool) (i' j' : Fin 3) :
    (movePerm3 (Sum.inl j, b))⁻¹ (gridEquiv 3 (i', j')) =
      gridEquiv 3 (if j = j' then (if b then i' - 1 else i' + 1) else i', j') := by
  rcases b
  · dsimp only [movePerm3]
    rw [inv_inv, horizMovePerm_gridTorusOrigami]
    simp
  · dsimp only [movePerm3]
    rw [Equiv.Perm.inv_eq_iff_eq, horizMovePerm_gridTorusOrigami]
    by_cases h : j = j' <;> simp [h]

private lemma movePerm3_inr_inv_apply (i : Fin 3) (b : Bool) (i' j' : Fin 3) :
    (movePerm3 (Sum.inr i, b))⁻¹ (gridEquiv 3 (i', j')) =
      gridEquiv 3 (i', if i = i' then (if b then j' - 1 else j' + 1) else j') := by
  rcases b
  · dsimp only [movePerm3]
    rw [inv_inv, vertMovePerm_gridTorusOrigami]
    simp
  · dsimp only [movePerm3]
    rw [Equiv.Perm.inv_eq_iff_eq, vertMovePerm_gridTorusOrigami]
    by_cases h : i = i' <;> simp [h]

private lemma horizMovePerm_grid3_eq_row (i j : Fin 3) :
    horizMovePerm (gridTorusOrigami 3) (gridEquiv 3 (i, j)) =
      horizMovePerm (gridTorusOrigami 3) (gridEquiv 3 (0, j)) := by
  ext1 x
  obtain ⟨⟨i', j'⟩, rfl⟩ := (gridEquiv 3).surjective x
  rw [horizMovePerm_gridTorusOrigami, horizMovePerm_gridTorusOrigami]

private lemma vertMovePerm_grid3_eq_col (i j : Fin 3) :
    vertMovePerm (gridTorusOrigami 3) (gridEquiv 3 (i, j)) =
      vertMovePerm (gridTorusOrigami 3) (gridEquiv 3 (i, 0)) := by
  ext1 x
  obtain ⟨⟨i', j'⟩, rfl⟩ := (gridEquiv 3).surjective x
  rw [vertMovePerm_gridTorusOrigami, vertMovePerm_gridTorusOrigami]

private abbrev rowMono3 (f : Config (gridSquares 3) (Fin 3) (chromaScheme 3)) (j : Fin 3) :
    Prop :=
  ∀ i₁ i₂ : Fin 3, f.color (gridEquiv 3 (i₁, j)) = f.color (gridEquiv 3 (i₂, j))

private abbrev colMono3 (f : Config (gridSquares 3) (Fin 3) (chromaScheme 3)) (i : Fin 3) :
    Prop :=
  ∀ j₁ j₂ : Fin 3, f.color (gridEquiv 3 (i, j₁)) = f.color (gridEquiv 3 (i, j₂))

private lemma fin3_const_of_eq0 {α : Type*} {c : Fin 3 → α}
    (h1 : c 1 = c 0) (h2 : c 2 = c 0) : ∀ a b : Fin 3, c a = c b := by
  have hall : ∀ x : Fin 3, c x = c 0 := fun ⟨x, hx⟩ ↦
    match x, hx with
    | 0, _ => rfl
    | 1, _ => h1
    | 2, _ => h2
  exact fun a b ↦ (hall a).trans (hall b).symm

private lemma fin3_const_of_shift {α : Type*} (c : Fin 3 → α) (b : Bool)
    (h : ∀ i : Fin 3, c (if b then i - 1 else i + 1) = c i) :
    ∀ a b' : Fin 3, c a = c b' := by
  rcases b
  · have h01 : c 1 = c 0 := h 0
    have h12 : c 2 = c 1 := h 1
    exact fin3_const_of_eq0 h01 (h12.trans h01)
  · have h20 : c 2 = c 0 := h 0
    have h12 : c 1 = c 2 := h 2
    exact fin3_const_of_eq0 (h12.trans h20) h20

private lemma fin3_const_of_opp {α : Type*} (c : Fin 3 → α)
    (h : ∀ i : Fin 3, c (i - 1) = c (i + 1)) : ∀ a b' : Fin 3, c a = c b' := by
  have h21 : c 2 = c 1 := h 0
  have h02 : c 0 = c 2 := h 1
  exact fin3_const_of_eq0 (h21.symm.trans h02.symm) h02.symm

private lemma fin3_const_of_ne_shift {α : Type*} (c : Fin 3 → α) (i₀ : Fin 3) (b : Bool)
    (h : ∀ i : Fin 3, i ≠ i₀ → c (if b then i - 1 else i + 1) = c i) :
    ∀ a b' : Fin 3, c a = c b' := by
  have hi3 := i₀.2
  rcases (by omega : i₀.1 = 0 ∨ i₀.1 = 1 ∨ i₀.1 = 2) with hi | hi | hi
  · obtain rfl : i₀ = 0 := Fin.ext hi
    rcases b
    · have h21 : c 2 = c 1 := h 1 (by decide)
      have h02 : c 0 = c 2 := h 2 (by decide)
      exact fin3_const_of_eq0 (h21.symm.trans h02.symm) h02.symm
    · have h01 : c 0 = c 1 := h 1 (by decide)
      have h12 : c 1 = c 2 := h 2 (by decide)
      exact fin3_const_of_eq0 h01.symm (h12.symm.trans h01.symm)
  · obtain rfl : i₀ = 1 := Fin.ext hi
    rcases b
    · have h10 : c 1 = c 0 := h 0 (by decide)
      have h02 : c 0 = c 2 := h 2 (by decide)
      exact fin3_const_of_eq0 h10 h02.symm
    · have h20 : c 2 = c 0 := h 0 (by decide)
      have h12 : c 1 = c 2 := h 2 (by decide)
      exact fin3_const_of_eq0 (h12.trans h20) h20
  · obtain rfl : i₀ = 2 := Fin.ext hi
    rcases b
    · have h10 : c 1 = c 0 := h 0 (by decide)
      have h21 : c 2 = c 1 := h 1 (by decide)
      exact fin3_const_of_eq0 h10 (h21.trans h10)
    · have h20 : c 2 = c 0 := h 0 (by decide)
      have h01 : c 0 = c 1 := h 1 (by decide)
      exact fin3_const_of_eq0 h01.symm h20

private lemma applyMove_movePerm3_inl_eq_iff
    (f : Config (gridSquares 3) (Fin 3) (chromaScheme 3)) (j : Fin 3) (b : Bool) :
    applyMove (movePerm3 (Sum.inl j, b)) f = f ↔ rowMono3 f j := by
  constructor
  · intro heq
    refine fin3_const_of_shift (fun i ↦ f.color (gridEquiv 3 (i, j))) b fun i ↦ ?_
    have hi := congrArg (fun g : Config (gridSquares 3) (Fin 3) (chromaScheme 3) ↦
      g.color (gridEquiv 3 (i, j))) heq
    rw [applyMove_color, movePerm3_inl_inv_apply] at hi
    simpa using hi
  · intro hmono
    refine Config.ext (funext fun s ↦ ?_)
    obtain ⟨⟨i', j'⟩, rfl⟩ := (gridEquiv 3).surjective s
    rw [applyMove_color, movePerm3_inl_inv_apply]
    by_cases hj : j = j'
    · subst hj
      simp only [↓reduceIte]
      exact hmono _ i'
    · simp [hj]

private lemma applyMove_movePerm3_inr_eq_iff
    (f : Config (gridSquares 3) (Fin 3) (chromaScheme 3)) (i : Fin 3) (b : Bool) :
    applyMove (movePerm3 (Sum.inr i, b)) f = f ↔ colMono3 f i := by
  constructor
  · intro heq
    refine fin3_const_of_shift (fun j ↦ f.color (gridEquiv 3 (i, j))) b fun j ↦ ?_
    have hj := congrArg (fun g : Config (gridSquares 3) (Fin 3) (chromaScheme 3) ↦
      g.color (gridEquiv 3 (i, j))) heq
    rw [applyMove_color, movePerm3_inr_inv_apply] at hj
    simpa using hj
  · intro hmono
    refine Config.ext (funext fun s ↦ ?_)
    obtain ⟨⟨i', j'⟩, rfl⟩ := (gridEquiv 3).surjective s
    rw [applyMove_color, movePerm3_inr_inv_apply]
    by_cases hi : i = i'
    · subst hi
      simp only [↓reduceIte]
      exact hmono _ j'
    · simp [hi]

private lemma movePerm3_inl_inr_ne
    (f : Config (gridSquares 3) (Fin 3) (chromaScheme 3))
    (j : Fin 3) (b₁ : Bool) (i₂ : Fin 3) (b₂ : Bool)
    (hne₁ : applyMove (movePerm3 (Sum.inl j, b₁)) f ≠ f)
    (heq : applyMove (movePerm3 (Sum.inl j, b₁)) f = applyMove (movePerm3 (Sum.inr i₂, b₂)) f) :
    False := by
  apply hne₁
  rw [applyMove_movePerm3_inl_eq_iff]
  refine fin3_const_of_ne_shift (fun i ↦ f.color (gridEquiv 3 (i, j))) i₂ b₁ fun i hii₂ ↦ ?_
  have hi := congrArg (fun g ↦ g.color (gridEquiv 3 (i, j))) heq
  rw [applyMove_color, applyMove_color, movePerm3_inl_inv_apply,
    movePerm3_inr_inv_apply] at hi
  simpa [Ne.symm hii₂] using hi

private lemma movePerm3_no_collision
    (f : Config (gridSquares 3) (Fin 3) (chromaScheme 3))
    {m₁ m₂ : (Fin 3 ⊕ Fin 3) × Bool}
    (hne₁ : applyMove (movePerm3 m₁) f ≠ f)
    (hne₂ : applyMove (movePerm3 m₂) f ≠ f)
    (heq : applyMove (movePerm3 m₁) f = applyMove (movePerm3 m₂) f) :
    m₁ = m₂ := by
  rcases m₁ with ⟨l₁, b₁⟩
  rcases m₂ with ⟨l₂, b₂⟩
  have hcol_at : ∀ i' j' : Fin 3,
      (applyMove (movePerm3 (l₁, b₁)) f).color (gridEquiv 3 (i', j')) =
        (applyMove (movePerm3 (l₂, b₂)) f).color (gridEquiv 3 (i', j')) :=
    fun i' j' ↦ congrArg (fun g ↦ g.color (gridEquiv 3 (i', j'))) heq
  rcases l₁ with j₁ | i₁ <;> rcases l₂ with j₂ | i₂
  · by_cases hj : j₁ = j₂
    · subst hj
      by_cases hb : b₁ = b₂
      · subst hb; rfl
      · exfalso
        apply hne₁
        rw [applyMove_movePerm3_inl_eq_iff]
        refine fin3_const_of_opp (fun i ↦ f.color (gridEquiv 3 (i, j₁))) fun i ↦ ?_
        have hi := hcol_at i j₁
        rw [applyMove_color, applyMove_color, movePerm3_inl_inv_apply,
          movePerm3_inl_inv_apply] at hi
        rcases b₁ <;> rcases b₂ <;> simp_all
    · exfalso
      apply hne₁
      rw [applyMove_movePerm3_inl_eq_iff]
      refine fin3_const_of_shift (fun i ↦ f.color (gridEquiv 3 (i, j₁))) b₁ fun i ↦ ?_
      have hi := hcol_at i j₁
      rw [applyMove_color, applyMove_color, movePerm3_inl_inv_apply,
        movePerm3_inl_inv_apply] at hi
      simpa [hj, Ne.symm hj] using hi
  · exact absurd heq (fun h ↦ movePerm3_inl_inr_ne f j₁ b₁ i₂ b₂ hne₁ h)
  · exact absurd heq.symm (fun h ↦ movePerm3_inl_inr_ne f j₂ b₂ i₁ b₁ hne₂ h)
  · by_cases hi : i₁ = i₂
    · subst hi
      by_cases hb : b₁ = b₂
      · subst hb; rfl
      · exfalso
        apply hne₁
        rw [applyMove_movePerm3_inr_eq_iff]
        refine fin3_const_of_opp (fun j ↦ f.color (gridEquiv 3 (i₁, j))) fun j ↦ ?_
        have hj := hcol_at i₁ j
        rw [applyMove_color, applyMove_color, movePerm3_inr_inv_apply,
          movePerm3_inr_inv_apply] at hj
        rcases b₁ <;> rcases b₂ <;> simp_all
    · exfalso
      apply hne₁
      rw [applyMove_movePerm3_inr_eq_iff]
      refine fin3_const_of_shift (fun j ↦ f.color (gridEquiv 3 (i₁, j))) b₁ fun j ↦ ?_
      have hj := hcol_at i₁ j
      rw [applyMove_color, applyMove_color, movePerm3_inr_inv_apply,
        movePerm3_inr_inv_apply] at hj
      simpa [hi, Ne.symm hi] using hj


private lemma configGraph_grid3_degree_add
    (f : Config (gridSquares 3) (Fin 3) (chromaScheme 3)) :
    (configGraph (gridTorusOrigami 3) (chromaScheme 3)).degree f +
        2 * (Finset.univ.filter fun j : Fin 3 ↦ rowMono3 f j).card +
        2 * (Finset.univ.filter fun i : Fin 3 ↦ colMono3 f i).card = 12 := by
  let S : Finset ((Fin 3 ⊕ Fin 3) × Bool) :=
    Finset.univ.filter fun m ↦ applyMove (movePerm3 m) f ≠ f
  have hdeg : (configGraph (gridTorusOrigami 3) (chromaScheme 3)).degree f = S.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun m _ ↦ applyMove (movePerm3 m) f) ?_ ?_ ?_).symm
    · intro m hm
      rw [Finset.mem_filter] at hm
      rw [SimpleGraph.mem_neighborFinset, configGraph_adj_iff]
      refine ⟨hm.2.symm, ?_⟩
      rcases m with ⟨l, b⟩
      rcases l with j | i
      · exact ⟨gridEquiv 3 (0, j), by rcases b with rfl | rfl <;> simp [movePerm3]⟩
      · exact ⟨gridEquiv 3 (i, 0), by rcases b with rfl | rfl <;> simp [movePerm3]⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_filter] at hm₁ hm₂
      exact movePerm3_no_collision f hm₁.2 hm₂.2 heq
    · intro g hg
      rw [SimpleGraph.mem_neighborFinset, configGraph_adj_iff] at hg
      rcases hg with ⟨hne, s, h1 | h2 | h3 | h4⟩
      · let ij := (gridEquiv 3).symm s
        have hm : applyMove (movePerm3 (Sum.inl ij.2, true)) f = g := by
          dsimp only [movePerm3]
          rw [← horizMovePerm_grid3_eq_row ij.1 ij.2, Equiv.apply_symm_apply]
          exact h1.symm
        exact ⟨(Sum.inl ij.2, true), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hm]; exact hne.symm⟩, hm⟩
      · let ij := (gridEquiv 3).symm s
        have hm : applyMove (movePerm3 (Sum.inl ij.2, false)) f = g := by
          dsimp only [movePerm3]
          rw [← horizMovePerm_grid3_eq_row ij.1 ij.2, Equiv.apply_symm_apply]
          exact h2.symm
        exact ⟨(Sum.inl ij.2, false), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hm]; exact hne.symm⟩, hm⟩
      · let ij := (gridEquiv 3).symm s
        have hm : applyMove (movePerm3 (Sum.inr ij.1, true)) f = g := by
          dsimp only [movePerm3]
          rw [← vertMovePerm_grid3_eq_col ij.1 ij.2, Equiv.apply_symm_apply]
          exact h3.symm
        exact ⟨(Sum.inr ij.1, true), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hm]; exact hne.symm⟩, hm⟩
      · let ij := (gridEquiv 3).symm s
        have hm : applyMove (movePerm3 (Sum.inr ij.1, false)) f = g := by
          dsimp only [movePerm3]
          rw [← vertMovePerm_grid3_eq_col ij.1 ij.2, Equiv.apply_symm_apply]
          exact h4.symm
        exact ⟨(Sum.inr ij.1, false), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hm]; exact hne.symm⟩, hm⟩
  let e : { m : (Fin 3 ⊕ Fin 3) × Bool // m ∈ S } ≃
      ({ j : Fin 3 // ¬ rowMono3 f j } × Bool ⊕ { i : Fin 3 // ¬ colMono3 f i } × Bool) :=
    { toFun := fun ⟨m, hm⟩ ↦
        match m, hm with
        | (Sum.inl j, b), hm =>
          Sum.inl (⟨j, fun hr ↦ (Finset.mem_filter.mp hm).2
            ((applyMove_movePerm3_inl_eq_iff f j b).mpr hr)⟩, b)
        | (Sum.inr i, b), hm =>
          Sum.inr (⟨i, fun hc ↦ (Finset.mem_filter.mp hm).2
            ((applyMove_movePerm3_inr_eq_iff f i b).mpr hc)⟩, b)
      invFun := fun
        | Sum.inl (⟨j, hj⟩, b) =>
          ⟨(Sum.inl j, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun heq ↦ hj ((applyMove_movePerm3_inl_eq_iff f j b).mp heq)⟩⟩
        | Sum.inr (⟨i, hi⟩, b) =>
          ⟨(Sum.inr i, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun heq ↦ hi ((applyMove_movePerm3_inr_eq_iff f i b).mp heq)⟩⟩
      left_inv := fun ⟨⟨l, b⟩, hm⟩ ↦ by rcases l with j | i <;> rfl
      right_inv := fun
        | Sum.inl (⟨j, hj⟩, b) => rfl
        | Sum.inr (⟨i, hi⟩, b) => rfl }
  have hS : S.card =
      (Finset.univ.filter fun j : Fin 3 ↦ ¬ rowMono3 f j).card * 2 +
        (Finset.univ.filter fun i : Fin 3 ↦ ¬ colMono3 f i).card * 2 := by
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype, Fintype.card_subtype]
  have hr : (Finset.univ.filter fun j : Fin 3 ↦ rowMono3 f j).card +
      (Finset.univ.filter fun j : Fin 3 ↦ ¬ rowMono3 f j).card = 3 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hc : (Finset.univ.filter fun i : Fin 3 ↦ colMono3 f i).card +
      (Finset.univ.filter fun i : Fin 3 ↦ ¬ colMono3 f i).card = 3 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  rw [hdeg, hS]
  omega

private lemma card_constOn3 (L : Finset (Fin 3 × Fin 3)) (hL : L.card = 3) :
    (Finset.univ.filter fun f : Config (gridSquares 3) (Fin 3) (chromaScheme 3) ↦
      ∀ p ∈ L, ∀ q ∈ L, f.color (gridEquiv 3 p) = f.color (gridEquiv 3 q)).card = 60 := by
  have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀⟩ := hLne
  let ConstF := { f : Config (gridSquares 3) (Fin 3) (chromaScheme 3) //
    ∀ p ∈ L, ∀ q ∈ L, f.color (gridEquiv 3 p) = f.color (gridEquiv 3 q) }
  let CompL := { p : Fin 3 × Fin 3 // p ∉ L }
  have hcard_comp : Fintype.card CompL = 6 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hL]
  let Data := Σ c : Fin 3, { A : Finset CompL // A.card = 3 }
  have hgrid_fib : ∀ (f : Config (gridSquares 3) (Fin 3) (chromaScheme 3)) (d : Fin 3),
      (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ f.color (gridEquiv 3 p) = d).card = 3 := by
    intro f d
    have hd := f.card_fiber d
    rw [chromaScheme_apply] at hd
    calc
      (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ f.color (gridEquiv 3 p) = d).card =
          (Finset.univ.filter fun s : gridSquares 3 ↦ f.color s = d).card := by
        refine Finset.card_bij (fun p _ ↦ gridEquiv 3 p) ?_ ?_ ?_
        · intro p hp; simpa using hp
        · intro p₁ _ p₂ _ heq; exact (gridEquiv 3).injective heq
        · intro s hs
          exact ⟨(gridEquiv 3).symm s, by simpa using hs, (gridEquiv 3).apply_symm_apply s⟩
      _ = 3 := hd
  let e : ConstF ≃ Data :=
    { toFun := fun ⟨f, hf⟩ ↦
        let c := f.color (gridEquiv 3 p₀)
        let A : Finset CompL :=
          Finset.univ.filter fun q : CompL ↦ f.color (gridEquiv 3 q.1) = c + 1
        have hA : A.card = 3 := by
          rw [← hgrid_fib f (c + 1)]
          refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
          · intro q hq
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            exact hq
          · intro q₁ _ q₂ _ heq; exact Subtype.ext heq
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have hpnot : p ∉ L := by
              intro hpL
              have hpc : f.color (gridEquiv 3 p) = c := hf p hpL p₀ hp₀
              rw [hp] at hpc
              have hv := congrArg Fin.val hpc
              have h1v : (1 : Fin 3).1 = 1 := rfl
              rw [Fin.val_add, h1v] at hv
              have hc3 := c.2
              omega
            exact ⟨⟨p, hpnot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
        ⟨c, ⟨A, hA⟩⟩
      invFun := fun ⟨c, ⟨A, hA⟩⟩ ↦
        let colFun : Fin 3 × Fin 3 → Fin 3 := fun p ↦
          if hp : p ∈ L then c else if ⟨p, hp⟩ ∈ A then c + 1 else c + 2
        have hcol_card : ∀ d : Fin 3,
            (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ colFun p = d).card = 3 := by
          intro d
          have hc1 : c ≠ c + 1 := by fin_cases c <;> decide
          have hc2 : c ≠ c + 2 := by fin_cases c <;> decide
          have hc12 : c + 1 ≠ c + 2 := by fin_cases c <;> decide
          have hdisj : d = c ∨ d = c + 1 ∨ d = c + 2 := by
            fin_cases c <;> fin_cases d <;> decide
          rcases hdisj with rfl | rfl | rfl
          · refine Eq.trans ?_ hL
            congr 1
            ext p
            simp only [colFun, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hp _
            · exact ⟨fun _ ↦ hp, fun _ ↦ rfl⟩
            · exact ⟨fun h ↦ absurd h.symm hc1, fun h ↦ absurd h hp⟩
            · exact ⟨fun h ↦ absurd h.symm hc2, fun h ↦ absurd h hp⟩
          · refine Eq.trans ?_ hA
            refine Finset.card_bij (fun p hp ↦
                ⟨p, by
                  have hfp := (Finset.mem_filter.mp hp).2
                  intro hpL
                  simp only [colFun, hpL, ↓reduceDIte] at hfp
                  exact hc1 hfp⟩) ?_ ?_ ?_
            · intro p hp
              have hfp := (Finset.mem_filter.mp hp).2
              by_cases hpL : p ∈ L
              · simp [colFun, hpL, hc1] at hfp
              · simp only [colFun, hpL, ↓reduceDIte] at hfp
                split_ifs at hfp with hmem
                · exact hmem
                · exact absurd hfp.symm hc12
            · intro p₁ _ p₂ _ heq; exact congrArg Subtype.val heq
            · intro ⟨q, hq⟩ hqA
              refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              simp [colFun, hq, hqA]
          · have hcompl : Aᶜ.card = 3 := by
              have hsum := Finset.card_add_card_compl A
              rw [hA, hcard_comp] at hsum
              omega
            refine Eq.trans ?_ hcompl
            refine Finset.card_bij (fun p hp ↦
                ⟨p, by
                  have hfp := (Finset.mem_filter.mp hp).2
                  intro hpL
                  simp only [colFun, hpL, ↓reduceDIte] at hfp
                  exact hc2 hfp⟩) ?_ ?_ ?_
            · intro p hp
              have hfp := (Finset.mem_filter.mp hp).2
              by_cases hpL : p ∈ L
              · simp [colFun, hpL, hc2] at hfp
              · simp only [colFun, hpL, ↓reduceDIte] at hfp
                split_ifs at hfp with hmem
                · exact absurd hfp hc12
                · exact Finset.mem_compl.mpr hmem
            · intro p₁ _ p₂ _ heq; exact congrArg Subtype.val heq
            · intro ⟨q, hq⟩ hqA
              refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              simp [colFun, hq, Finset.mem_compl.mp hqA]
        let f : Config (gridSquares 3) (Fin 3) (chromaScheme 3) :=
          { color := fun s ↦ colFun ((gridEquiv 3).symm s)
            card_fiber := fun d ↦ by
              rw [chromaScheme_apply]
              refine Eq.trans ?_ (hcol_card d)
              refine Finset.card_bij (fun s _ ↦ (gridEquiv 3).symm s) ?_ ?_ ?_
              · intro s hs; simpa using hs
              · intro s₁ _ s₂ _ heq; exact (gridEquiv 3).symm.injective heq
              · intro p hp
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
                exact ⟨gridEquiv 3 p, by simpa using hp, (gridEquiv 3).symm_apply_apply p⟩ }
        ⟨f, fun p hp q hq ↦ by
          dsimp only [f]
          rw [(gridEquiv 3).symm_apply_apply, (gridEquiv 3).symm_apply_apply]
          simp [colFun, hp, hq]⟩
      left_inv := fun ⟨f, hf⟩ ↦ by
        let c := f.color (gridEquiv 3 p₀)
        have hL_eq : L = Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
            f.color (gridEquiv 3 p) = c := by
          refine Finset.eq_of_subset_of_card_le (fun p hp ↦ ?_) ?_
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf p hp p₀ hp₀⟩
          · exact (hgrid_fib f c).le.trans hL.symm.le
        refine Subtype.ext (Config.ext (funext fun s ↦ ?_))
        obtain ⟨p, rfl⟩ := (gridEquiv 3).surjective s
        dsimp only
        rw [(gridEquiv 3).symm_apply_apply]
        by_cases hp : p ∈ L
        · simp only [hp, ↓reduceDIte]
          exact (hf p hp p₀ hp₀).symm
        · simp only [hp, ↓reduceDIte]
          have hne_c : f.color (gridEquiv 3 p) ≠ c := by
            intro hc
            exact hp (hL_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          split_ifs with hmem
          · exact ((Finset.mem_filter.mp hmem).2).symm
          · have hne_c1 : f.color (gridEquiv 3 p) ≠ c + 1 :=
              fun hc1 ↦ hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩)
            apply Fin.ext
            have h1v : (1 : Fin 3).1 = 1 := rfl
            have h2v : (2 : Fin 3).1 = 2 := rfl
            have hv0 := Fin.val_ne_of_ne hne_c
            have hv1 := Fin.val_ne_of_ne hne_c1
            rw [Fin.val_add, h1v] at hv1
            rw [Fin.val_add, h2v]
            have hc3 := c.2
            have hp3 := (f.color (gridEquiv 3 p)).2
            omega
      right_inv := fun ⟨c, ⟨A, hA⟩⟩ ↦ by
        have hc_eq : (if hp : p₀ ∈ L then c else if ⟨p₀, hp⟩ ∈ A then c + 1 else c + 2) = c := by
          simp [hp₀]
        refine Sigma.ext ?_ ?_
        · simpa [Equiv.symm_apply_apply] using hc_eq
        · apply heq_of_eq
          ext ⟨q, hq⟩
          dsimp only
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(gridEquiv 3).symm_apply_apply, (gridEquiv 3).symm_apply_apply]
          have hc12 : c + 2 ≠ c + 1 := by fin_cases c <;> decide
          simp only [hq, ↓reduceDIte, hc_eq]
          split_ifs with hmem <;> simp [hmem, hc12] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sigma]
  have hsub : Fintype.card { A : Finset CompL // A.card = 3 } = Nat.choose 6 3 := by
    rw [Fintype.card_subtype]
    have hpow : Finset.univ.filter (fun A : Finset CompL ↦ A.card = 3) =
        Finset.univ.powersetCard 3 := by
      ext A
      simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, hcard_comp]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsub]
  decide

private lemma card_rowMono3 (j : Fin 3) :
    (Finset.univ.filter fun f : Config (gridSquares 3) (Fin 3) (chromaScheme 3) ↦
      rowMono3 f j).card = 60 := by
  let L : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun p ↦ p.2 = j
  have hL : L.card = 3 := by fin_cases j <;> decide
  have heq : (Finset.univ.filter fun f : Config (gridSquares 3) (Fin 3) (chromaScheme 3) ↦
      rowMono3 f j) =
      Finset.univ.filter fun f : Config (gridSquares 3) (Fin 3) (chromaScheme 3) ↦
        ∀ p ∈ L, ∀ q ∈ L, f.color (gridEquiv 3 p) = f.color (gridEquiv 3 q) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, L]
    constructor
    · rintro h ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq
      dsimp only at hp hq
      subst hp; subst hq
      exact h p1 q1
    · intro h i₁ i₂
      exact h (i₁, j) rfl (i₂, j) rfl
  rw [heq]
  exact card_constOn3 L hL

private lemma card_colMono3 (i : Fin 3) :
    (Finset.univ.filter fun f : Config (gridSquares 3) (Fin 3) (chromaScheme 3) ↦
      colMono3 f i).card = 60 := by
  let L : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun p ↦ p.1 = i
  have hL : L.card = 3 := by fin_cases i <;> decide
  have heq : (Finset.univ.filter fun f : Config (gridSquares 3) (Fin 3) (chromaScheme 3) ↦
      colMono3 f i) =
      Finset.univ.filter fun f : Config (gridSquares 3) (Fin 3) (chromaScheme 3) ↦
        ∀ p ∈ L, ∀ q ∈ L, f.color (gridEquiv 3 p) = f.color (gridEquiv 3 q) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, L]
    constructor
    · rintro h ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq
      dsimp only at hp hq
      subst hp; subst hq
      exact h p2 q2
    · intro h j₁ j₂
      exact h (i, j₁) rfl (i, j₂) rfl
  rw [heq]
  exact card_constOn3 L hL

/-- The `3 × 3` `(3, 3, 3)` chroma-squares configuration graph has exactly `9720` edges. -/
theorem card_edges_threeByThreeChroma :
    (configGraph (gridTorusOrigami 3) (chromaScheme 3)).edgeFinset.card = 9720 := by
  have hsum : ∑ f : Config (gridSquares 3) (Fin 3) (chromaScheme 3),
      ((configGraph (gridTorusOrigami 3) (chromaScheme 3)).degree f +
        2 * (Finset.univ.filter fun j : Fin 3 ↦ rowMono3 f j).card +
        2 * (Finset.univ.filter fun i : Fin 3 ↦ colMono3 f i).card) =
      ∑ _f : Config (gridSquares 3) (Fin 3) (chromaScheme 3), 12 :=
    Finset.sum_congr rfl fun f _ ↦ configGraph_grid3_degree_add f
  rw [Finset.sum_const, Finset.card_univ, card_threeByThreeChromaConfig, smul_eq_mul] at hsum
  let G := configGraph (gridTorusOrigami 3) (chromaScheme 3)
  have hdeg_sum := SimpleGraph.sum_degrees_eq_twice_card_edges G
  change _ = 2 * G.edgeSet.toFinset.card at hdeg_sum
  rw [Set.toFinset_card, Fintype.card_eq_nat_card] at hdeg_sum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hdeg_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hrow_sum : (∑ f : Config (gridSquares 3) (Fin 3) (chromaScheme 3),
      (Finset.univ.filter fun j : Fin 3 ↦ rowMono3 f j).card) = 180 := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, card_rowMono3]; decide
  have hcol_sum : (∑ f : Config (gridSquares 3) (Fin 3) (chromaScheme 3),
      (Finset.univ.filter fun i : Fin 3 ↦ colMono3 f i).card) = 180 := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, card_colMono3]; decide
  rw [hrow_sum, hcol_sum] at hsum
  change G.edgeSet.toFinset.card = 9720
  rw [Set.toFinset_card, Fintype.card_eq_nat_card]
  omega

end ThreeByThreeChroma

end Papers.arxiv_2208_01367
