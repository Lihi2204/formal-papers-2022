module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Jin, István Tomon, "Ramsey numbers
   of semi-algebraic and semi-linear hypergraphs", arXiv:2208.01010,
   https://arxiv.org/abs/2208.01010, DOI: https://doi.org/10.1016/j.jctb.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.SemiAlgebraicRamsey
public import PaperLib.Combinatorics.PlanarIncidence.GridIncidence
public import Papers.arxiv_2208_01010.StepUpGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Combinatorics.Hypergraph.HigherStepUp
import Papers.arxiv_2208_01010.AlgebraicStepUp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymmetric Lower Bounds for Semi-Algebraic Hypergraph Ramsey Numbers

This module formalizes Section 2.3 ("Proof of Theorem 1") and Section 1.1 ("Asymmetric Ramsey
numbers") of Jin and Tomon, *Ramsey numbers of semi-algebraic and semi-linear hypergraphs*
(`arXiv:2208.01010`), under standard Lean axioms:

1. **Suk–Tomon incidence graph** (`sukTomonVertices`, `sukTomonGraph`): given a finite point set
   `P` and a finite family `L` of `1`-dimensional affine lines in `EuclideanSpace ℝ (Fin 2)` with
   vertex order bijections `ordP : ↥P ≃ Fin P.card` and `ordL : ↥L ≃ Fin L.card`,
   `sukTomonGraph P L ordP ordL` is triangle-free (`cliqueNum ≤ 2`, with equality whenever an
   edge exists), satisfies `indepNum ≤ P.card + L.card`, and is semi-algebraic of complexity
   `(7, 2, 4)` under every vertex ordering.
2. **Lemma 8 (`lemma_graph_constr`)**: instantiating `sukTomonGraph` with the extremal planar
   grid configurations of `AffineSubspace.exists_szemerediTrotter_extremal_eq` produces for every
   `m ≥ 1` a semi-algebraic graph of complexity `(7, 2, 4)` on `N` vertices with
   `(1 / 8) * m ^ (4 / 3) ≤ N ≤ m ^ 2`, `cliqueNum ≤ 2` (`= 2` when `2 * m < N`, in particular
   for all `m ≥ 4097`), and `indepNum ≤ 2 * m`.
3. **Theorem 1 (`thm_construction_sharp`, `thm_construction`)**: stepping up Lemma 8 via
   `stepUpGraph` yields a `3`-uniform semi-algebraic hypergraph of complexity `(8, 10, 9)` proving
   both the sharp `n ^ (c * (log n)^(1/3) / (log log n)^(4/3))` lower bound and the headline
   `n ^ ((log n)^(1/3 - ε))` lower bound on `semiAlgRamsey 3 8 10 9 4 n`.
4. **Corollary 2 (`iterStepUpHigh`, `cor_higher_uniformity`)**: iterating `stepUpHigh` `r - 3`
   times lifts the `3`-uniform witness to `Real.towerTwo (r - 1) ((log n)^(4/3 - ε)) <
   semiAlgRamsey r d D m s n` for every uniformity `r ≥ 3`.
5. **Concrete non-vacuity witness** (`exists_nontrivial_sukTomonGraph_witness`): explicit
   `3`-vertex incidence graph with `cliqueNum = 2` and `indepNum = 2`.

## Main declarations

- `Papers.arxiv_2208_01010.sukTomonVertices`, `sukTomonVertices_def`,
  `mem_sukTomonVertices_iff`, `card_sukTomonVertices`
- `Papers.arxiv_2208_01010.sukTomonGraph`, `sukTomonGraph_def`, `sukTomonGraph_adj`
- `Papers.arxiv_2208_01010.cliqueNum_sukTomonGraph_le`,
  `Papers.arxiv_2208_01010.cliqueNum_sukTomonGraph_eq_two`,
  `Papers.arxiv_2208_01010.indepNum_sukTomonGraph_le`
- `Papers.arxiv_2208_01010.isSemiAlgOrder_comap_sukTomonGraph`,
  `Papers.arxiv_2208_01010.isSemiAlg_sukTomonGraph`
- `Papers.arxiv_2208_01010.lemma_graph_constr`,
  `Papers.arxiv_2208_01010.lemma_graph_constr_large`
- `Papers.arxiv_2208_01010.exists_threeUniform_witness_sharp`,
  `Papers.arxiv_2208_01010.thm_construction_sharp`,
  `Papers.arxiv_2208_01010.exists_threeUniform_witness`,
  `Papers.arxiv_2208_01010.thm_construction`
- `Papers.arxiv_2208_01010.iterStepUpHigh`,
  `Papers.arxiv_2208_01010.cor_higher_uniformity`
- `Papers.arxiv_2208_01010.exists_nontrivial_sukTomonGraph_witness`

## Source correspondence

- `main.tex` (lines 115–126 and 273–287):
  - Suk–Tomon graph and Lemma 8 (`\label{subsec:base-G}`,
    lines 274–280): `sukTomonVertices`, `sukTomonGraph`, `cliqueNum_sukTomonGraph_le`,
    `indepNum_sukTomonGraph_le`, `isSemiAlg_sukTomonGraph`, `lemma_graph_constr`.
  - Theorem 1 (`\label{thm:construction}`, lines 115–117, proof lines 284–287):
    `thm_construction_sharp`, `thm_construction`.
  - Corollary 2 (lines 121–126): `iterStepUpHigh`, `cor_higher_uniformity`.

## Formalization Notes

None (Lemma 8 states `ω(G) = 2` for sufficiently large extremal point–line configurations; for
every `m ≥ 1`, `lemma_graph_constr` proves `cliqueNum ≤ 2` and `2 * m < N → cliqueNum = 2`,
while `lemma_graph_constr_large` proves `cliqueNum = 2` unconditionally for all `m ≥ 4097`).
-/

public section

open Finset MvPolynomial SignType TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2208_01010

section SukTomonGraph

/-- The vertex set `{(p, ℓ) ∈ P × L | p ∈ ℓ}` of the Suk–Tomon incidence graph as a finset of
`↥P × ↥L`. -/
noncomputable def sukTomonVertices
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) :
    Finset (↥P × ↥L) :=
  @Finset.filter (↥P × ↥L) (fun pl ↦ pl.1.1 ∈ pl.2.1) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `sukTomonVertices`. -/
lemma sukTomonVertices_def
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) :
    sukTomonVertices P L =
      @Finset.filter (↥P × ↥L) (fun pl ↦ pl.1.1 ∈ pl.2.1) (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization for `sukTomonVertices P L`. -/
@[simp, grind =]
lemma mem_sukTomonVertices_iff
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))} {pl : ↥P × ↥L} :
    pl ∈ sukTomonVertices P L ↔ pl.1.1 ∈ pl.2.1 := by
  classical
  rw [sukTomonVertices_def]
  simp

/-- The number of vertices of `sukTomonVertices P L` equals `pointLineIncidences P L`. -/
@[simp, grind =]
theorem card_sukTomonVertices
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) :
    #(sukTomonVertices P L) = AffineSubspace.pointLineIncidences P L := by
  classical
  rw [AffineSubspace.pointLineIncidences_def]
  refine Finset.card_bij (fun pl _ ↦ (pl.1.1, pl.2.1))
    (fun pl hpl ↦ ?_) (fun pl₁ _ pl₂ _ h ↦ ?_) (fun x hx ↦ ?_)
  · simp only [mem_filter, mem_product]
    exact ⟨⟨pl.1.2, pl.2.2⟩, (mem_sukTomonVertices_iff).mp hpl⟩
  · exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · simp only [mem_filter, mem_product] at hx
    exact ⟨(⟨x.1, hx.1.1⟩, ⟨x.2, hx.1.2⟩), (mem_sukTomonVertices_iff).mpr hx.2, rfl⟩

/-- The **Suk–Tomon incidence graph** on `sukTomonVertices P L`: given point and line orderings
`ordP : ↥P ≃ Fin P.card` and `ordL : ↥L ≃ Fin L.card`, two incidences `(p, ℓ)` and `(p', ℓ')`
are adjacent iff `(p ≺ p' ∧ ℓ ≺ ℓ' ∧ p ∈ ℓ') ∨ (p' ≺ p ∧ ℓ' ≺ ℓ ∧ p' ∈ ℓ)`. -/
def sukTomonGraph
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ordP : ↥P ≃ Fin P.card) (ordL : ↥L ≃ Fin L.card) :
    SimpleGraph ↥(sukTomonVertices P L) where
  Adj u v :=
    (ordP u.1.1 < ordP v.1.1 ∧ ordL u.1.2 < ordL v.1.2 ∧ u.1.1.1 ∈ v.1.2.1) ∨
      (ordP v.1.1 < ordP u.1.1 ∧ ordL v.1.2 < ordL u.1.2 ∧ v.1.1.1 ∈ u.1.2.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt⟩

/-- Definitional unfolding of `sukTomonGraph`. -/
lemma sukTomonGraph_def
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ordP : ↥P ≃ Fin P.card) (ordL : ↥L ≃ Fin L.card) :
    sukTomonGraph P L ordP ordL =
      { Adj := fun u v ↦
          (ordP u.1.1 < ordP v.1.1 ∧ ordL u.1.2 < ordL v.1.2 ∧ u.1.1.1 ∈ v.1.2.1) ∨
            (ordP v.1.1 < ordP u.1.1 ∧ ordL v.1.2 < ordL u.1.2 ∧ v.1.1.1 ∈ u.1.2.1)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt⟩ } := by
  rfl

/-- Adjacency characterization for `sukTomonGraph`. -/
@[simp, grind =]
lemma sukTomonGraph_adj
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ordP : ↥P ≃ Fin P.card} {ordL : ↥L ≃ Fin L.card}
    {u v : ↥(sukTomonVertices P L)} :
    (sukTomonGraph P L ordP ordL).Adj u v ↔
      (ordP u.1.1 < ordP v.1.1 ∧ ordL u.1.2 < ordL v.1.2 ∧ u.1.1.1 ∈ v.1.2.1) ∨
        (ordP v.1.1 < ordP u.1.1 ∧ ordL v.1.2 < ordL u.1.2 ∧ v.1.1.1 ∈ u.1.2.1) := by
  rfl

private lemma no_ordered_triangle
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ordP : ↥P ≃ Fin P.card} {ordL : ↥L ≃ Fin L.card}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    {u₁ u₂ u₃ : ↥(sukTomonVertices P L)}
    (h12 : (sukTomonGraph P L ordP ordL).Adj u₁ u₂)
    (h23 : (sukTomonGraph P L ordP ordL).Adj u₂ u₃)
    (h13 : (sukTomonGraph P L ordP ordL).Adj u₁ u₃)
    (hp12 : ordP u₁.1.1 < ordP u₂.1.1) (hp23 : ordP u₂.1.1 < ordP u₃.1.1) : False := by
  have h12' : ordL u₁.1.2 < ordL u₂.1.2 ∧ u₁.1.1.1 ∈ u₂.1.2.1 := by
    rcases (sukTomonGraph_adj).mp h12 with ⟨_, h⟩ | ⟨hlt, _⟩
    · exact h
    · exact absurd (lt_trans hp12 hlt) (lt_irrefl _)
  have h23' : ordL u₂.1.2 < ordL u₃.1.2 ∧ u₂.1.1.1 ∈ u₃.1.2.1 := by
    rcases (sukTomonGraph_adj).mp h23 with ⟨_, h⟩ | ⟨hlt, _⟩
    · exact h
    · exact absurd (lt_trans hp23 hlt) (lt_irrefl _)
  have h13' : ordL u₁.1.2 < ordL u₃.1.2 ∧ u₁.1.1.1 ∈ u₃.1.2.1 := by
    rcases (sukTomonGraph_adj).mp h13 with ⟨_, h⟩ | ⟨hlt, _⟩
    · exact h
    · exact absurd (lt_trans (hp12.trans hp23) hlt) (lt_irrefl _)
  have hp2_mem2 : u₂.1.1.1 ∈ u₂.1.2.1 := (mem_sukTomonVertices_iff).mp u₂.2
  have hp12_ne : u₁.1.1.1 ≠ u₂.1.1.1 := fun h ↦ hp12.ne (congrArg ordP (Subtype.ext h))
  have heq : u₂.1.2.1 = u₃.1.2.1 :=
    AffineSubspace.eq_of_mem_of_finrank_direction_eq_one
      (hL _ u₂.1.2.2) (hL _ u₃.1.2.2) hp12_ne h12'.2 hp2_mem2 h13'.2 h23'.2
  exact h23'.1.ne (congrArg ordL (Subtype.ext heq))

private lemma adj_p_ne
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ordP : ↥P ≃ Fin P.card} {ordL : ↥L ≃ Fin L.card}
    {u v : ↥(sukTomonVertices P L)} (h : (sukTomonGraph P L ordP ordL).Adj u v) :
    ordP u.1.1 ≠ ordP v.1.1 := by
  rcases (sukTomonGraph_adj).mp h with ⟨hlt, _⟩ | ⟨hlt, _⟩
  · exact hlt.ne
  · exact hlt.ne'

/-- When every line in `L` is `1`-dimensional, `sukTomonGraph P L ordP ordL` is triangle-free
(`cliqueNum ≤ 2`). -/
theorem cliqueNum_sukTomonGraph_le
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ordP : ↥P ≃ Fin P.card} {ordL : ↥L ≃ Fin L.card}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) :
    (sukTomonGraph P L ordP ordL).cliqueNum ≤ 2 := by
  classical
  obtain ⟨C, hC⟩ := (sukTomonGraph P L ordP ordL).exists_isNClique_cliqueNum
  rw [← hC.card_eq]
  by_contra! hgt
  obtain ⟨S, hSC, hScard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ #C)
  obtain ⟨u₁, u₂, u₃, h12ne, h13ne, h23ne, rfl⟩ := Finset.card_eq_three.mp hScard
  have hu₁ : u₁ ∈ C := hSC (by simp)
  have hu₂ : u₂ ∈ C := hSC (by simp)
  have hu₃ : u₃ ∈ C := hSC (by simp)
  have h12 : (sukTomonGraph P L ordP ordL).Adj u₁ u₂ := hC.isClique hu₁ hu₂ h12ne
  have h13 : (sukTomonGraph P L ordP ordL).Adj u₁ u₃ := hC.isClique hu₁ hu₃ h13ne
  have h23 : (sukTomonGraph P L ordP ordL).Adj u₂ u₃ := hC.isClique hu₂ hu₃ h23ne
  rcases lt_or_gt_of_ne (adj_p_ne h12) with hp12 | hp21 <;>
    rcases lt_or_gt_of_ne (adj_p_ne h23) with hp23 | hp32 <;>
    rcases lt_or_gt_of_ne (adj_p_ne h13) with hp13 | hp31
  · exact no_ordered_triangle hL h12 h23 h13 hp12 hp23
  · exact absurd (hp12.trans hp23) (lt_asymm hp31)
  · exact no_ordered_triangle hL h13 h23.symm h12 hp13 hp32
  · exact no_ordered_triangle hL h13.symm h12 h23.symm hp31 hp12
  · exact no_ordered_triangle hL h12.symm h13 h23 hp21 hp13
  · exact no_ordered_triangle hL h23 h13.symm h12.symm hp23 hp31
  · exact absurd (hp32.trans hp21) (lt_asymm hp13)
  · exact no_ordered_triangle hL h23.symm h12.symm h13.symm hp32 hp21

/-- Whenever `sukTomonGraph P L ordP ordL` contains at least one edge (and all lines in `L` are
`1`-dimensional), its clique number equals `2`. -/
theorem cliqueNum_sukTomonGraph_eq_two
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ordP : ↥P ≃ Fin P.card} {ordL : ↥L ≃ Fin L.card}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    {u v : ↥(sukTomonVertices P L)} (hadj : (sukTomonGraph P L ordP ordL).Adj u v) :
    (sukTomonGraph P L ordP ordL).cliqueNum = 2 := by
  classical
  refine le_antisymm (cliqueNum_sukTomonGraph_le hL) ?_
  have hne : u ≠ v := (sukTomonGraph P L ordP ordL).ne_of_adj hadj
  have hcl : (sukTomonGraph P L ordP ordL).IsClique
      (({u, v} : Finset ↥(sukTomonVertices P L)) : Set ↥(sukTomonVertices P L)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl hxy
  have hcard : #({u, v} : Finset ↥(sukTomonVertices P L)) = 2 := Finset.card_pair hne
  exact (Nat.le_of_eq hcard.symm).trans hcl.card_le_cliqueNum

/-- Upper bound on the independence number of `sukTomonGraph P L ordP ordL`:
`(sukTomonGraph P L ordP ordL).indepNum ≤ P.card + L.card`. -/
theorem indepNum_sukTomonGraph_le
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ordP : ↥P ≃ Fin P.card) (ordL : ↥L ≃ Fin L.card) :
    (sukTomonGraph P L ordP ordL).indepNum ≤ P.card + L.card := by
  classical
  obtain ⟨I, hI⟩ := (sukTomonGraph P L ordP ordL).exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  let I₁ : Finset ↥(sukTomonVertices P L) :=
    I.filter fun u ↦ ∀ v ∈ I, v.1.1 = u.1.1 → ordL u.1.2 ≤ ordL v.1.2
  let I₂ : Finset ↥(sukTomonVertices P L) :=
    I.filter fun u ↦ ∀ v ∈ I, v.1.2 = u.1.2 → ordP v.1.1 ≤ ordP u.1.1
  have hsub : I ⊆ I₁ ∪ I₂ := by
    intro u hu
    by_contra hnot
    simp only [Finset.mem_union, I₁, I₂, Finset.mem_filter, not_or, not_and,
      not_forall, not_le] at hnot
    obtain ⟨v₁, hv₁I, hv₁p, hv₁l⟩ := hnot.1 hu
    obtain ⟨v₂, hv₂I, hv₂l, hv₂p⟩ := hnot.2 hu
    have hp_lt : ordP v₁.1.1 < ordP v₂.1.1 := by rw [hv₁p]; exact hv₂p
    have hl_lt : ordL v₁.1.2 < ordL v₂.1.2 := by rw [hv₂l]; exact hv₁l
    have hmem : v₁.1.1.1 ∈ v₂.1.2.1 := by
      rw [hv₁p, hv₂l]
      exact (mem_sukTomonVertices_iff).mp u.2
    have hadj : (sukTomonGraph P L ordP ordL).Adj v₁ v₂ :=
      (sukTomonGraph_adj).mpr (Or.inl ⟨hp_lt, hl_lt, hmem⟩)
    exact hI.isIndepSet hv₁I hv₂I ((sukTomonGraph P L ordP ordL).ne_of_adj hadj) hadj
  have hI₁_inj : Set.InjOn (fun u : ↥(sukTomonVertices P L) ↦ u.1.1) I₁ := by
    intro u hu v hv heq
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    have hl1 : ordL u.1.2 ≤ ordL v.1.2 := hu'.2 v hv'.1 heq.symm
    have hl2 : ordL v.1.2 ≤ ordL u.1.2 := hv'.2 u hu'.1 heq
    exact Subtype.ext (Prod.ext heq (ordL.injective (le_antisymm hl1 hl2)))
  have hI₂_inj : Set.InjOn (fun u : ↥(sukTomonVertices P L) ↦ u.1.2) I₂ := by
    intro u hu v hv heq
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    have hp1 : ordP v.1.1 ≤ ordP u.1.1 := hu'.2 v hv'.1 heq.symm
    have hp2 : ordP u.1.1 ≤ ordP v.1.1 := hv'.2 u hu'.1 heq
    exact Subtype.ext (Prod.ext (ordP.injective (le_antisymm hp2 hp1)) heq)
  have hc1 : #I₁ ≤ P.card := by
    calc #I₁ = #(I₁.image fun u : ↥(sukTomonVertices P L) ↦ u.1.1) :=
          (Finset.card_image_of_injOn hI₁_inj).symm
      _ ≤ Fintype.card ↥P := Finset.card_le_univ _
      _ = P.card := Fintype.card_coe P
  have hc2 : #I₂ ≤ L.card := by
    calc #I₂ = #(I₂.image fun u : ↥(sukTomonVertices P L) ↦ u.1.2) :=
          (Finset.card_image_of_injOn hI₂_inj).symm
      _ ≤ Fintype.card ↥L := Finset.card_le_univ _
      _ = L.card := Fintype.card_coe L
  calc #I ≤ #(I₁ ∪ I₂) := Finset.card_le_card hsub
    _ ≤ #I₁ + #I₂ := Finset.card_union_le _ _
    _ ≤ P.card + L.card := Nat.add_le_add hc1 hc2

end SukTomonGraph

section SemiAlgAndLemma8

private lemma exists_line_equation
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) :
    ∃ a b c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ ℓ ↔ a * x 0 + b * x 1 = c := by
  have hne_empty : (ℓ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hbot : ℓ = ⊥ := SetLike.coe_injective hemp
    have hdir : ℓ.direction = ⊥ := by rw [hbot]; simp
    rw [hdir, finrank_bot] at hℓ
    omega
  obtain ⟨p₀, hp₀⟩ := hne_empty
  obtain ⟨v, hv0, hvspan⟩ := (finrank_eq_one_iff' (K := ℝ) (V := ℓ.direction)).mp hℓ
  let u : EuclideanSpace ℝ (Fin 2) := v.1
  have hu_mem : u ∈ ℓ.direction := v.2
  have hu0 : u ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  let a : ℝ := -(u 1)
  let b : ℝ := u 0
  let c : ℝ := a * p₀ 0 + b * p₀ 1
  refine ⟨a, b, c, fun x ↦ ⟨fun hx ↦ ?_, fun heq ↦ ?_⟩⟩
  · obtain ⟨t, ht⟩ := hvspan ⟨x -ᵥ p₀, AffineSubspace.vsub_mem_direction hx hp₀⟩
    have h0 : x 0 - p₀ 0 = t * u 0 := by
      have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) (congrArg Subtype.val ht)
      simpa [u, vsub_eq_sub] using hcoord.symm
    have h1 : x 1 - p₀ 1 = t * u 1 := by
      have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) (congrArg Subtype.val ht)
      simpa [u, vsub_eq_sub] using hcoord.symm
    have hzero : a * (x 0 - p₀ 0) + b * (x 1 - p₀ 1) = 0 := by
      rw [h0, h1]; dsimp only [a, b]; ring
    dsimp only [c]; linarith
  · have hzero : -(u 1) * (x 0 - p₀ 0) + u 0 * (x 1 - p₀ 1) = 0 := by
      dsimp only [a, b, c] at heq; linarith
    have hcoord : ∃ t : ℝ, x -ᵥ p₀ = t • u := by
      by_cases hu00 : u 0 ≠ 0
      · refine ⟨(x 0 - p₀ 0) / u 0, ?_⟩
        ext i; fin_cases i
        · simp [vsub_eq_sub, div_mul_cancel₀ _ hu00]
        · simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          have hm : u 0 * (x 1 - p₀ 1) = u 1 * (x 0 - p₀ 0) := by linarith
          calc x 1 - p₀ 1 = (u 0 * (x 1 - p₀ 1)) / u 0 := by
                rw [mul_div_cancel_left₀ _ hu00]
            _ = (u 1 * (x 0 - p₀ 0)) / u 0 := by rw [hm]
            _ = (x 0 - p₀ 0) / u 0 * u 1 := by ring
      · have hu10 : u 1 ≠ 0 := fun h10 ↦ hu0 (by
          ext i; fin_cases i <;> [exact not_not.mp hu00; exact h10])
        refine ⟨(x 1 - p₀ 1) / u 1, ?_⟩
        ext i; fin_cases i
        · simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          have hm : u 1 * (x 0 - p₀ 0) = u 0 * (x 1 - p₀ 1) := by linarith
          calc x 0 - p₀ 0 = (u 1 * (x 0 - p₀ 0)) / u 1 := by
                rw [mul_div_cancel_left₀ _ hu10]
            _ = (u 0 * (x 1 - p₀ 1)) / u 1 := by rw [hm]
            _ = (x 1 - p₀ 1) / u 1 * u 0 := by ring
        · simp [vsub_eq_sub, div_mul_cancel₀ _ hu10]
    obtain ⟨t, ht⟩ := hcoord
    have hdir : x -ᵥ p₀ ∈ ℓ.direction := ht ▸ ℓ.direction.smul_mem t hu_mem
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdir hp₀

private lemma totalDegree_X_sub_X_le' {σ : Type*} (u v : σ) :
    (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
  (totalDegree_sub_le _ _).trans (by simp [MvPolynomial.totalDegree_X])

private lemma totalDegree_lineIncPoly_le {σ : Type*} (a b c d e : σ) :
    (MvPolynomial.X a * MvPolynomial.X b + MvPolynomial.X c * MvPolynomial.X d -
      MvPolynomial.X e : MvPolynomial σ ℝ).totalDegree ≤ 2 := by
  refine (totalDegree_sub_le _ _).trans
    (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_))
      (by simp [MvPolynomial.totalDegree_X]))
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])

/-- For any finite point set `P`, any finite family `L` of `1`-dimensional affine lines, any
orderings `ordP : ↥P ≃ Fin P.card` and `ordL : ↥L ≃ Fin L.card`, and any bijection
`σ : Fin N ≃ ↥(sukTomonVertices P L)`, the pulled-back Suk–Tomon graph on `Fin N` is
semi-algebraic of complexity `(7, 2, 4)`. -/
theorem isSemiAlgOrder_comap_sukTomonGraph
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ordP : ↥P ≃ Fin P.card} {ordL : ↥L ≃ Fin L.card}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    {N : ℕ} (σ : Fin N ≃ ↥(sukTomonVertices P L))
    [DecidableRel ((sukTomonGraph P L ordP ordL).comap σ).Adj] :
    ((sukTomonGraph P L ordP ordL).comap σ).toUniformHypergraph.IsSemiAlgOrder 7 2 4 := by
  classical
  have hline : ∀ ℓ : ↥L, ∃ abc : ℝ × ℝ × ℝ,
      ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ ℓ.1 ↔ abc.1 * x 0 + abc.2.1 * x 1 = abc.2.2 :=
    fun ℓ ↦ by
      obtain ⟨a, b, c, h⟩ := exists_line_equation (hL _ ℓ.2)
      exact ⟨(a, b, c), h⟩
  choose lineCoeffs hlineCoeffs using hline
  let Q : Fin N → Fin 7 → ℝ := fun i c ↦
    let v := σ i
    match c with
    | 0 => v.1.1.1 0
    | 1 => v.1.1.1 1
    | 2 => (lineCoeffs v.1.2).1
    | 3 => (lineCoeffs v.1.2).2.1
    | 4 => (lineCoeffs v.1.2).2.2
    | 5 => ((ordP v.1.1).1 : ℝ)
    | 6 => ((ordL v.1.2).1 : ℝ)
  let f : Fin 4 → MvPolynomial (Fin 2 × Fin 7) ℝ := fun j ↦
    match j with
    | 0 => MvPolynomial.X (0, 5) - MvPolynomial.X (1, 5)
    | 1 => MvPolynomial.X (0, 6) - MvPolynomial.X (1, 6)
    | 2 => MvPolynomial.X (1, 2) * MvPolynomial.X (0, 0) +
        MvPolynomial.X (1, 3) * MvPolynomial.X (0, 1) - MvPolynomial.X (1, 4)
    | 3 => MvPolynomial.X (0, 2) * MvPolynomial.X (1, 0) +
        MvPolynomial.X (0, 3) * MvPolynomial.X (1, 1) - MvPolynomial.X (0, 4)
  let Φ : (Fin 4 → SignType) → Bool := fun s ↦
    decide ((s 0 = -1 ∧ s 1 = -1 ∧ s 2 = 0) ∨ (s 0 = 1 ∧ s 1 = 1 ∧ s 3 = 0))
  refine ⟨Q, f, Φ, fun j ↦ ?_, ?_⟩
  · fin_cases j
    · exact (totalDegree_X_sub_X_le' _ _).trans (by decide)
    · exact (totalDegree_X_sub_X_le' _ _).trans (by decide)
    · exact totalDegree_lineIncPoly_le _ _ _ _ _
    · exact totalDegree_lineIncPoly_le _ _ _ _ _
  · ext e
    by_cases he : #e = 2
    · rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff,
        mem_semiAlgHypergraph_edges_of_card he]
      let emb := e.orderEmbOfFin he
      have h01 : emb 0 < emb 1 := emb.strictMono (by decide : (0 : Fin 2) < 1)
      have he_eq : e = {emb 0, emb 1} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.orderEmbOfFin_mem e he _
        · rw [he, Finset.card_pair h01.ne]
      have hcl_iff : ((sukTomonGraph P L ordP ordL).comap σ).IsClique (e : Set (Fin N)) ↔
          (sukTomonGraph P L ordP ordL).Adj (σ (emb 0)) (σ (emb 1)) := by
        rw [he_eq]
        constructor
        · intro hcl
          exact hcl (by simp) (by simp) h01.ne
        · intro hadj x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact hadj
          · exact hadj.symm
          · exact absurd rfl hxy
      simp only [hcl_iff, he, and_true]
      let u := σ (emb 0)
      let v := σ (emb 1)
      have hs0n : semiAlgSignVec Q f emb 0 = -1 ↔ ordP u.1.1 < ordP v.1.1 := by
        rw [semiAlgSignVec_apply]
        dsimp only [f]
        rw [semiAlgEval_sub, semiAlgEval_X, semiAlgEval_X]
        dsimp only [Q, u, v]
        rw [sign_eq_neg_one_iff, sub_lt_zero, Nat.cast_lt]
        exact Fin.lt_def.symm
      have hs0p : semiAlgSignVec Q f emb 0 = 1 ↔ ordP v.1.1 < ordP u.1.1 := by
        rw [semiAlgSignVec_apply]
        dsimp only [f]
        rw [semiAlgEval_sub, semiAlgEval_X, semiAlgEval_X]
        dsimp only [Q, u, v]
        rw [sign_eq_one_iff, sub_pos, Nat.cast_lt]
        exact Fin.lt_def.symm
      have hs1n : semiAlgSignVec Q f emb 1 = -1 ↔ ordL u.1.2 < ordL v.1.2 := by
        rw [semiAlgSignVec_apply]
        dsimp only [f]
        rw [semiAlgEval_sub, semiAlgEval_X, semiAlgEval_X]
        dsimp only [Q, u, v]
        rw [sign_eq_neg_one_iff, sub_lt_zero, Nat.cast_lt]
        exact Fin.lt_def.symm
      have hs1p : semiAlgSignVec Q f emb 1 = 1 ↔ ordL v.1.2 < ordL u.1.2 := by
        rw [semiAlgSignVec_apply]
        dsimp only [f]
        rw [semiAlgEval_sub, semiAlgEval_X, semiAlgEval_X]
        dsimp only [Q, u, v]
        rw [sign_eq_one_iff, sub_pos, Nat.cast_lt]
        exact Fin.lt_def.symm
      have hs2z : semiAlgSignVec Q f emb 2 = 0 ↔ u.1.1.1 ∈ v.1.2.1 := by
        rw [semiAlgSignVec_apply]
        dsimp only [f]
        simp only [semiAlgEval_def, map_sub, map_add, map_mul, MvPolynomial.eval_X]
        dsimp only [Q, u, v]
        rw [sign_eq_zero_iff, sub_eq_zero, ← hlineCoeffs v.1.2]
      have hs3z : semiAlgSignVec Q f emb 3 = 0 ↔ v.1.1.1 ∈ u.1.2.1 := by
        rw [semiAlgSignVec_apply]
        dsimp only [f]
        simp only [semiAlgEval_def, map_sub, map_add, map_mul, MvPolynomial.eval_X]
        dsimp only [Q, u, v]
        rw [sign_eq_zero_iff, sub_eq_zero, ← hlineCoeffs u.1.2]
      change (sukTomonGraph P L ordP ordL).Adj u v ↔
        decide ((semiAlgSignVec Q f emb 0 = -1 ∧ semiAlgSignVec Q f emb 1 = -1 ∧
          semiAlgSignVec Q f emb 2 = 0) ∨ (semiAlgSignVec Q f emb 0 = 1 ∧
          semiAlgSignVec Q f emb 1 = 1 ∧ semiAlgSignVec Q f emb 3 = 0)) = true
      rw [decide_eq_true_eq, sukTomonGraph_adj, hs0n, hs0p, hs1n, hs1p, hs2z, hs3z]
    · exact ⟨fun h ↦ absurd (SimpleGraph.mem_toUniformHypergraph_edges.mp h).card_eq he,
        fun h ↦ absurd (mem_semiAlgHypergraph_edges_iff.mp h).1 he⟩

/-- Every Suk–Tomon incidence graph `sukTomonGraph P L ordP ordL` on `1`-dimensional affine lines
is semi-algebraic of complexity `(7, 2, 4)`. -/
theorem isSemiAlg_sukTomonGraph
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ordP : ↥P ≃ Fin P.card} {ordL : ↥L ≃ Fin L.card}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    [DecidableEq ↥(sukTomonVertices P L)]
    [DecidableRel (sukTomonGraph P L ordP ordL).Adj] :
    (sukTomonGraph P L ordP ordL).toUniformHypergraph.IsSemiAlg 7 2 4 := by
  classical
  let σ : ↥(sukTomonVertices P L) ≃ Fin (Fintype.card ↥(sukTomonVertices P L)) :=
    Fintype.equivFin _
  have hord := isSemiAlgOrder_comap_sukTomonGraph (ordP := ordP) (ordL := ordL) hL σ.symm
  have heq : (sukTomonGraph P L ordP ordL).toUniformHypergraph.mapEquiv σ =
      ((sukTomonGraph P L ordP ordL).comap σ.symm).toUniformHypergraph := by
    ext e
    rw [mem_mapEquiv_edges_iff, SimpleGraph.mem_toUniformHypergraph_edges,
      SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff,
      SimpleGraph.isNClique_iff, Finset.card_map]
    refine and_congr_left fun _ ↦ ?_
    constructor
    · intro hcl x hx y hy hxy
      exact hcl (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, hx, rfl⟩))
        (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨y, hy, rfl⟩)) (σ.symm.injective.ne hxy)
    · intro hcl x hx y hy hxy
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
      exact hcl ha hb (fun hab ↦ hxy (congrArg σ.symm hab))
  exact ⟨σ, by rw [heq]; exact hord⟩

private lemma exists_edge_of_indepNum_lt_card {N : ℕ} (G : SimpleGraph (Fin N))
    (hlt : G.indepNum < N) : ∃ u v : Fin N, G.Adj u v := by
  classical
  by_contra hno
  push Not at hno
  have hind : G.IsIndepSet ((Finset.univ : Finset (Fin N)) : Set (Fin N)) :=
    fun u _ v _ _ ↦ hno u v
  have hle : N ≤ G.indepNum := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hind.card_le_indepNum
  omega

/-- **Lemma 8 (`lemma:graph_constr`)**: for every `m ≥ 1`, there exist `N : ℕ` and a graph
`G : SimpleGraph (Fin N)` of semi-algebraic complexity `(7, 2, 4)` satisfying `cliqueNum ≤ 2`
(`= 2` whenever `2 * m < N`), `indepNum ≤ 2 * m`, and `(1 / 8) * m ^ (4 / 3) ≤ N ≤ m ^ 2`. -/
theorem lemma_graph_constr {m : ℕ} (hm : 1 ≤ m) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
      G.toUniformHypergraph.IsSemiAlgOrder 7 2 4 ∧
      G.toUniformHypergraph.cliqueNum ≤ 2 ∧
      (2 * m < N → G.toUniformHypergraph.cliqueNum = 2) ∧
      G.toUniformHypergraph.indepNum ≤ 2 * m ∧
      (1 / 8 : ℝ) * (m : ℝ) ^ ((4 : ℝ) / 3) ≤ (N : ℝ) ∧
      N ≤ m ^ 2 := by
  classical
  obtain ⟨P, L, hL_dim, hP_card, hL_card, hinc⟩ :=
    AffineSubspace.exists_szemerediTrotter_extremal_eq hm
  let ordP : ↥P ≃ Fin P.card := Fintype.equivFinOfCardEq (Fintype.card_coe P)
  let ordL : ↥L ≃ Fin L.card := Fintype.equivFinOfCardEq (Fintype.card_coe L)
  let N := Fintype.card ↥(sukTomonVertices P L)
  let σ : Fin N ≃ ↥(sukTomonVertices P L) := (Fintype.equivFin _).symm
  let G : SimpleGraph (Fin N) := (sukTomonGraph P L ordP ordL).comap σ
  have hN_eq : N = AffineSubspace.pointLineIncidences P L := by
    dsimp only [N]
    rw [Fintype.card_coe, card_sukTomonVertices]
  have hN_ge : (1 / 8 : ℝ) * (m : ℝ) ^ ((4 : ℝ) / 3) ≤ (N : ℝ) := by
    rw [hN_eq]; exact hinc
  have hN_le : N ≤ m ^ 2 := by
    rw [hN_eq]
    calc AffineSubspace.pointLineIncidences P L ≤ P.card * L.card :=
          AffineSubspace.pointLineIncidences_le_card_mul_card P L
      _ = m ^ 2 := by rw [hP_card, hL_card, sq]
  have heq_map : (sukTomonGraph P L ordP ordL).toUniformHypergraph.mapEquiv σ.symm =
      G.toUniformHypergraph := by
    ext e
    rw [mem_mapEquiv_edges_iff, SimpleGraph.mem_toUniformHypergraph_edges,
      SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff,
      SimpleGraph.isNClique_iff, Finset.card_map]
    refine and_congr_left fun _ ↦ ?_
    constructor
    · intro hcl x hx y hy hxy
      exact hcl (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, hx, rfl⟩))
        (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨y, hy, rfl⟩)) (σ.injective.ne hxy)
    · intro hcl x hx y hy hxy
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
      exact hcl ha hb (fun hab ↦ hxy (congrArg σ hab))
  have hcl_eq : G.toUniformHypergraph.cliqueNum = (sukTomonGraph P L ordP ordL).cliqueNum := by
    rw [← heq_map, cliqueNum_mapEquiv, SimpleGraph.cliqueNum_toUniformHypergraph]
  have hind_eq : G.toUniformHypergraph.indepNum = (sukTomonGraph P L ordP ordL).indepNum := by
    rw [← heq_map, indepNum_mapEquiv, SimpleGraph.indepNum_toUniformHypergraph]
  have hcl_le : G.toUniformHypergraph.cliqueNum ≤ 2 := by
    rw [hcl_eq]; exact cliqueNum_sukTomonGraph_le hL_dim
  have hind_le : G.toUniformHypergraph.indepNum ≤ 2 * m := by
    rw [hind_eq]
    calc (sukTomonGraph P L ordP ordL).indepNum ≤ P.card + L.card :=
          indepNum_sukTomonGraph_le P L ordP ordL
      _ = 2 * m := by rw [hP_card, hL_card]; omega
  refine ⟨N, G, inferInstance, isSemiAlgOrder_comap_sukTomonGraph hL_dim σ, hcl_le, ?_,
    hind_le, hN_ge, hN_le⟩
  intro h2m
  have hind_lt : G.indepNum < N := by
    rw [← SimpleGraph.indepNum_toUniformHypergraph]
    omega
  obtain ⟨i, j, hij⟩ := exists_edge_of_indepNum_lt_card G hind_lt
  rw [hcl_eq]
  exact cliqueNum_sukTomonGraph_eq_two hL_dim (show (sukTomonGraph P L ordP ordL).Adj (σ i) (σ j)
    from hij)

/-- For `m ≥ 4097`, the condition `2 * m < N` holds automatically in Lemma 8, giving exact
`cliqueNum = 2`. -/
theorem lemma_graph_constr_large {m : ℕ} (hm : 4097 ≤ m) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
      G.toUniformHypergraph.IsSemiAlgOrder 7 2 4 ∧
      G.toUniformHypergraph.cliqueNum = 2 ∧
      G.toUniformHypergraph.indepNum ≤ 2 * m ∧
      (1 / 8 : ℝ) * (m : ℝ) ^ ((4 : ℝ) / 3) ≤ (N : ℝ) ∧
      N ≤ m ^ 2 := by
  obtain ⟨N, G, inst, hsa, _, hcl_eq, hind_le, hN_ge, hN_le⟩ :=
    lemma_graph_constr (by omega : 1 ≤ m)
  have h2m_lt_r : (2 * m : ℝ) < (1 / 8 : ℝ) * (m : ℝ) ^ ((4 : ℝ) / 3) := by
    have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
    have hpow : (16 * (m : ℝ)) ^ 3 < (m : ℝ) ^ 4 := by
      have hm_r : (4096 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 4096 < m)
      have hm_16 : (16 : ℝ) ^ 3 < (m : ℝ) := by linarith
      have h1 : (16 : ℝ) ^ 3 * (m : ℝ) ^ 3 < (m : ℝ) * (m : ℝ) ^ 3 :=
        mul_lt_mul_of_pos_right hm_16 (pow_pos hm0 3)
      linarith [show (16 * (m : ℝ)) ^ 3 = 16 ^ 3 * (m : ℝ) ^ 3 by ring,
        show (m : ℝ) ^ 4 = (m : ℝ) * (m : ℝ) ^ 3 by ring]
    have hrpow : (16 * (m : ℝ)) < (m : ℝ) ^ ((4 : ℝ) / 3) := by
      by_contra! hle
      have hc : ((m : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) ≤ (16 * (m : ℝ)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Real.rpow_nonneg hm0.le _) hle 3
      have h34 : ((m : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = (m : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num
      linarith
    linarith
  have h2m : 2 * m < N := by
    have hlt : ((2 * m : ℕ) : ℝ) < (N : ℝ) := by push_cast; exact h2m_lt_r.trans_le hN_ge
    exact_mod_cast hlt
  exact ⟨N, G, inst, hsa, hcl_eq h2m, hind_le, hN_ge, hN_le⟩

end SemiAlgAndLemma8

section Theorem1

private lemma log_rpow_four_thirds_lt {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → (Real.log L) ^ ((4 : ℝ) / 3) < c * L ^ ε := by
  let M : ℝ := (2 / ε) ^ ((4 : ℝ) / 3) / c + 1
  have hM_pos : 0 < (2 / ε) ^ ((4 : ℝ) / 3) / c := by positivity
  have hM1 : 1 < M := by dsimp only [M]; linarith
  refine ⟨max 2 (M ^ (3 / ε) + 1), le_max_left _ _, fun L hL ↦ ?_⟩
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hLM : M ^ (3 / ε) + 1 ≤ L := (le_max_right _ _).trans hL
  have hL_pos : 0 < L := by linarith
  have hlog_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlog_le : Real.log L ≤ (2 / ε) * L ^ (ε / 2) := by
    have hpow_pos : 0 < L ^ (ε / 2) := Real.rpow_pos_of_pos hL_pos _
    have h1 := Real.log_le_sub_one_of_pos hpow_pos
    rw [Real.log_rpow hL_pos] at h1
    have h2 : (ε / 2) * Real.log L ≤ L ^ (ε / 2) := by linarith
    calc Real.log L = (2 / ε) * ((ε / 2) * Real.log L) := by field_simp
      _ ≤ (2 / ε) * L ^ (ε / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hpow43 : (Real.log L) ^ ((4 : ℝ) / 3) ≤
      (2 / ε) ^ ((4 : ℝ) / 3) * L ^ ((2 / 3 : ℝ) * ε) := by
    calc (Real.log L) ^ ((4 : ℝ) / 3)
        ≤ ((2 / ε) * L ^ (ε / 2)) ^ ((4 : ℝ) / 3) :=
          Real.rpow_le_rpow hlog_pos.le hlog_le (by norm_num)
      _ = (2 / ε) ^ ((4 : ℝ) / 3) * (L ^ (ε / 2)) ^ ((4 : ℝ) / 3) :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hL_pos.le _)
      _ = (2 / ε) ^ ((4 : ℝ) / 3) * L ^ ((2 / 3 : ℝ) * ε) := by
          rw [← Real.rpow_mul hL_pos.le]; congr 2; ring
  have hM_lt : M < L ^ (ε / 3) := by
    have h1 : M ^ (3 / ε) < L := by linarith
    have h2 : (M ^ (3 / ε)) ^ (ε / 3) < L ^ (ε / 3) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) h1 (by positivity)
    rwa [← Real.rpow_mul (by positivity), show (3 / ε) * (ε / 3) = 1 by field_simp,
      Real.rpow_one] at h2
  have hcM : (2 / ε) ^ ((4 : ℝ) / 3) < c * M := by
    have : c * M = (2 / ε) ^ ((4 : ℝ) / 3) + c := by dsimp only [M]; field_simp
    linarith
  have hsplit : L ^ ε = L ^ (ε / 3) * L ^ ((2 / 3 : ℝ) * ε) := by
    rw [← Real.rpow_add hL_pos]; congr 1; ring
  calc (Real.log L) ^ ((4 : ℝ) / 3)
      ≤ (2 / ε) ^ ((4 : ℝ) / 3) * L ^ ((2 / 3 : ℝ) * ε) := hpow43
    _ < (c * M) * L ^ ((2 / 3 : ℝ) * ε) :=
        mul_lt_mul_of_pos_right hcM (Real.rpow_pos_of_pos hL_pos _)
    _ < (c * L ^ (ε / 3)) * L ^ ((2 / 3 : ℝ) * ε) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hM_lt hc) (Real.rpow_pos_of_pos hL_pos _)
    _ = c * L ^ ε := by rw [hsplit]; ring

/-- Explicit `3`-uniform semi-algebraic witness construction for Theorem 1 (`main.tex:284-287`):
for all sufficiently large `n`, there exists a `3`-uniform `IsSemiAlgOrder 8 10 9` hypergraph
`H` on `Fin N` with `H.cliqueNum ≤ 3`, `H.indepNum < n`, and both
`n ^ (c * (log n)^(1/3) / (log log n)^(4/3)) < N` and
`2 ^ (c * (log n)^(4/3) / (log log n)^(4/3)) < N`. -/
theorem exists_threeUniform_witness_sharp :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (N : ℕ) (H : UniformHypergraph 3 (Fin N)),
        H.IsSemiAlgOrder 8 10 9 ∧ H.cliqueNum ≤ 3 ∧ H.indepNum < n ∧
          (n : ℝ) ^ (c * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) /
            (Real.log (Real.log (n : ℝ))) ^ ((4 : ℝ) / 3)) < (N : ℝ) ∧
          (2 : ℝ) ^ (c * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) /
            (Real.log (Real.log (n : ℝ))) ^ ((4 : ℝ) / 3)) < (N : ℝ) := by
  refine ⟨1 / 256, by norm_num, Nat.ceil (Real.exp (Real.exp 100)) + 2, fun n hn ↦ ?_⟩
  have hn_gt : Real.exp (Real.exp 100) < (n : ℝ) := by
    have hc : Real.exp (Real.exp 100) ≤ (Nat.ceil (Real.exp (Real.exp 100)) : ℝ) :=
      Nat.le_ceil _
    have hn_cast : (Nat.ceil (Real.exp (Real.exp 100)) : ℝ) + 1 < (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (Real.exp (Real.exp 100)) + 1 < n)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos _) hn_gt
  have hL_gt : Real.exp 100 < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hn_pos).mpr hn_gt
  have hL_pos : 0 < Real.log (n : ℝ) := lt_trans (Real.exp_pos _) hL_gt
  have hLL_gt : 100 < Real.log (Real.log (n : ℝ)) :=
    (Real.lt_log_iff_exp_lt hL_pos).mpr hL_gt
  set L : ℝ := Real.log (n : ℝ)
  set LL : ℝ := Real.log L
  have hLL_pos : 0 < LL := by linarith
  have hL_cube : LL ^ 3 / 27 < L := by
    have hy : LL / 3 < Real.exp (LL / 3) := by linarith [Real.add_one_le_exp (LL / 3)]
    have hpow : (LL / 3) ^ 3 < (Real.exp (LL / 3)) ^ 3 :=
      pow_lt_pow_left₀ hy (by positivity) (by decide)
    have hexp3 : (Real.exp (LL / 3)) ^ 3 = L := by
      rw [← Real.exp_nat_mul]
      calc Real.exp ((3 : ℕ) * (LL / 3)) = Real.exp LL := by congr 1; norm_num; ring
        _ = L := Real.exp_log hL_pos
    calc LL ^ 3 / 27 = (LL / 3) ^ 3 := by ring
      _ < (Real.exp (LL / 3)) ^ 3 := hpow
      _ = L := hexp3
  have hL_ge_LL : 300 * LL < L := by
    have h1 : 300 * LL ≤ LL ^ 3 / 27 := by nlinarith [sq_nonneg LL]
    linarith
  let u : ℝ := L / (5 * LL)
  have hu_ge : 60 ≤ u := by
    dsimp only [u]
    rw [le_div_iff₀ (by positivity)]
    linarith
  let m : ℕ := Nat.floor u
  have hm_ge60 : 60 ≤ m := Nat.le_floor hu_ge
  have hm_ge1 : 1 ≤ m := by omega
  have hm_le : (m : ℝ) ≤ L / (5 * LL) := Nat.floor_le (by positivity)
  have hm_gt_div8 : L / (8 * LL) ≤ (m : ℝ) := by
    have hlt : u - 1 < (m : ℝ) := Nat.sub_one_lt_floor u
    have h1 : L / (8 * LL) ≤ u - 1 := by
      have hdiv : L / (5 * LL) - L / (8 * LL) = (3 * L) / (40 * LL) := by field_simp; ring
      have hge1 : 1 ≤ (3 * L) / (40 * LL) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      dsimp only [u]; linarith
    linarith
  obtain ⟨N₀, G, inst, hG_sa, hG_cl, _, hG_ind, hN₀_ge, hN₀_le⟩ := lemma_graph_constr hm_ge1
  have hN₀_pos_r : (0 : ℝ) < (N₀ : ℝ) :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)) hN₀_ge
  have hN₀_pos : 1 ≤ N₀ := by
    have : (0 : ℕ) < N₀ := by exact_mod_cast hN₀_pos_r
    omega
  let eLex : Fin (2 ^ N₀) ≃o Lex (Fin N₀ → Fin 2) :=
    Fintype.orderIsoFinOfCardEq (Lex (Fin N₀ → Fin 2)) (by simp [Fintype.card_fin])
  let H₀ := stepUpGraph G
  let H : UniformHypergraph 3 (Fin (2 ^ N₀)) := H₀.mapEquiv eLex.symm.toEquiv
  have hH_sa : H.IsSemiAlgOrder 8 10 9 := by
    have hord := IsSemiAlgOrder.stepUpGraph hG_sa
    refine IsSemiAlgOrder.of_strictMono eLex.strictMono (fun e _ ↦ ?_) hord
    dsimp only [H]
    rw [mem_mapEquiv_edges_iff]
    rfl
  have hH_cl : H.cliqueNum ≤ 3 := by
    dsimp only [H, H₀]
    rw [cliqueNum_mapEquiv, cliqueNum_stepUpGraph, ← SimpleGraph.cliqueNum_toUniformHypergraph]
    omega
  have hH_ind_nat : H.indepNum ≤ N₀ ^ (2 * m) + 1 := by
    dsimp only [H, H₀]
    rw [indepNum_mapEquiv]
    refine (indepNum_stepUpGraph_le G).trans (Nat.add_le_add_right ?_ 1)
    rw [Fintype.card_fin, ← SimpleGraph.indepNum_toUniformHypergraph]
    exact Nat.pow_le_pow_right hN₀_pos hG_ind
  have hH_ind_lt : H.indepNum < n := by
    have hcast1 : ((N₀ ^ (2 * m) + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (4 * m) + 1 := by
      have hnat : N₀ ^ (2 * m) ≤ (m ^ 2) ^ (2 * m) := Nat.pow_le_pow_left hN₀_le _
      have hpow : (m ^ 2) ^ (2 * m) = m ^ (4 * m) := by rw [← pow_mul]; congr 1; ring
      exact_mod_cast (Nat.add_le_add_right (hnat.trans_eq hpow) 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
    have hlog_m : Real.log (m : ℝ) ≤ LL := by
      have hm_le_L : (m : ℝ) ≤ L := by
        refine hm_le.trans (div_le_self hL_pos.le ?_)
        linarith
      calc Real.log (m : ℝ) ≤ Real.log L := Real.log_le_log hm_pos hm_le_L
        _ = LL := rfl
    have hpow_exp : (m : ℝ) ^ (4 * m) ≤ Real.exp ((4 / 5 : ℝ) * L) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hm_pos]
      refine Real.exp_le_exp.mpr ?_
      have h4m_nonneg : (0 : ℝ) ≤ ((4 * m : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4m_le : ((4 * m : ℕ) : ℝ) ≤ 4 * (L / (5 * LL)) := by
        push_cast; linarith
      calc Real.log (m : ℝ) * ((4 * m : ℕ) : ℝ)
          ≤ LL * (4 * (L / (5 * LL))) := by
            by_cases hlogm0 : 0 ≤ Real.log (m : ℝ)
            · exact mul_le_mul hlog_m h4m_le h4m_nonneg (by positivity)
            · have hle0 : Real.log (m : ℝ) * ((4 * m : ℕ) : ℝ) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hlogm0) h4m_nonneg
              exact hle0.trans (by positivity)
        _ = (4 / 5 : ℝ) * L := by field_simp
    have hexp_lt : Real.exp ((4 / 5 : ℝ) * L) + 1 < (n : ℝ) := by
      have hexp1 : 1 ≤ Real.exp ((4 / 5 : ℝ) * L) := Real.one_le_exp (by positivity)
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hL5 : (4 / 5 : ℝ) * L + 1 < L := by linarith
      calc Real.exp ((4 / 5 : ℝ) * L) + 1 ≤ 2 * Real.exp ((4 / 5 : ℝ) * L) := by linarith
        _ ≤ Real.exp 1 * Real.exp ((4 / 5 : ℝ) * L) :=
            mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
        _ = Real.exp ((4 / 5 : ℝ) * L + 1) := by rw [← Real.exp_add, add_comm]
        _ < Real.exp L := Real.exp_lt_exp.mpr hL5
        _ = (n : ℝ) := Real.exp_log hn_pos
    have hlt_r : (H.indepNum : ℝ) < (n : ℝ) :=
      lt_of_le_of_lt ((Nat.cast_le.mpr hH_ind_nat).trans (hcast1.trans (by linarith))) hexp_lt
    exact_mod_cast hlt_r
  have hN₀_lower : (1 / 128 : ℝ) * (L ^ ((4 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3)) ≤ (N₀ : ℝ) := by
    have h8_43 : ((1 / 8 : ℝ)) ^ ((4 : ℝ) / 3) = (1 / 16 : ℝ) := by
      rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num,
        ← Real.rpow_natCast (1 / 2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hdiv8_le : (1 / 8 : ℝ) * (L / LL) ≤ (m : ℝ) := by
      calc (1 / 8 : ℝ) * (L / LL) = L / (8 * LL) := by ring
        _ ≤ (m : ℝ) := hm_gt_div8
    have hm43 : ((1 / 8 : ℝ) * (L / LL)) ^ ((4 : ℝ) / 3) ≤ (m : ℝ) ^ ((4 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hdiv8_le (by norm_num)
    calc (1 / 128 : ℝ) * (L ^ ((4 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3))
        = (1 / 8 : ℝ) * ((1 / 16 : ℝ) * (L / LL) ^ ((4 : ℝ) / 3)) := by
          rw [Real.div_rpow hL_pos.le hLL_pos.le]; ring
      _ = (1 / 8 : ℝ) * ((1 / 8 : ℝ) * (L / LL)) ^ ((4 : ℝ) / 3) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), h8_43]
      _ ≤ (1 / 8 : ℝ) * (m : ℝ) ^ ((4 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left hm43 (by norm_num)
      _ ≤ (N₀ : ℝ) := hN₀_ge
  have h2N₀ : ((2 ^ N₀ : ℕ) : ℝ) = (2 : ℝ) ^ (N₀ : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hN_pow2 : (2 : ℝ) ^ ((1 / 256 : ℝ) * L ^ ((4 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3)) <
      ((2 ^ N₀ : ℕ) : ℝ) := by
    rw [h2N₀]
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    have hX_pos : 0 < L ^ ((4 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3) :=
      div_pos (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hLL_pos _)
    calc (1 / 256 : ℝ) * L ^ ((4 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3)
        = (1 / 256 : ℝ) * (L ^ ((4 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3)) := by ring
      _ < (1 / 128 : ℝ) * (L ^ ((4 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3)) :=
          mul_lt_mul_of_pos_right (by norm_num) hX_pos
      _ ≤ (N₀ : ℝ) := hN₀_lower
  have hn_pow : (n : ℝ) ^ ((1 / 256 : ℝ) * L ^ ((1 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3)) <
      ((2 ^ N₀ : ℕ) : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hL43 : L * L ^ ((1 : ℝ) / 3) = L ^ ((4 : ℝ) / 3) := by
      calc L * L ^ ((1 : ℝ) / 3) = L ^ (1 : ℝ) * L ^ ((1 : ℝ) / 3) := by rw [Real.rpow_one]
        _ = L ^ ((1 : ℝ) + (1 : ℝ) / 3) := (Real.rpow_add hL_pos 1 (1 / 3)).symm
        _ = L ^ ((4 : ℝ) / 3) := by congr 1; norm_num
    have hX_pos : 0 < L ^ ((4 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3) :=
      div_pos (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hLL_pos _)
    have hexp_lt : L * ((1 / 256 : ℝ) * L ^ ((1 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3)) <
        Real.log 2 * ((1 / 128 : ℝ) * (L ^ ((4 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3))) := by
      calc L * ((1 / 256 : ℝ) * L ^ ((1 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3))
          = (1 / 2 : ℝ) * ((1 / 128 : ℝ) * ((L * L ^ ((1 : ℝ) / 3)) / LL ^ ((4 : ℝ) / 3))) := by
            ring
        _ = (1 / 2 : ℝ) * ((1 / 128 : ℝ) * (L ^ ((4 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3))) := by
            rw [hL43]
        _ < Real.log 2 * ((1 / 128 : ℝ) * (L ^ ((4 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3))) :=
            mul_lt_mul_of_pos_right hlog2 (mul_pos (by norm_num) hX_pos)
    have h2_eq :
        (2 : ℝ) ^ ((1 / 128 : ℝ) * (L ^ ((4 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3))) =
          Real.exp (Real.log 2 * ((1 / 128 : ℝ) * (L ^ ((4 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3)))) :=
      Real.rpow_def_of_pos (by norm_num) _
    calc (n : ℝ) ^ ((1 / 256 : ℝ) * L ^ ((1 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3))
        = Real.exp (L * ((1 / 256 : ℝ) * L ^ ((1 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3))) :=
          Real.rpow_def_of_pos hn_pos _
      _ < Real.exp (Real.log 2 * ((1 / 128 : ℝ) * (L ^ ((4 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3)))) :=
          Real.exp_lt_exp.mpr hexp_lt
      _ = (2 : ℝ) ^ ((1 / 128 : ℝ) * (L ^ ((4 : ℝ) / 3) / LL ^ ((4 : ℝ) / 3))) := h2_eq.symm
      _ ≤ (2 : ℝ) ^ (N₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hN₀_lower
      _ = ((2 ^ N₀ : ℕ) : ℝ) := h2N₀.symm
  exact ⟨2 ^ N₀, H, hH_sa, hH_cl, hH_ind_lt, hn_pow, hN_pow2⟩

/-- **Theorem 1 (`thm:construction`, explicit sharp form)**:
there exist fixed complexity `(d, D, m)` and `c > 0` such that
`n ^ (c * (log n)^(1/3) / (log log n)^(4/3)) < semiAlgRamsey 3 d D m 4 n` for all sufficiently
large `n`. -/
theorem thm_construction_sharp :
    ∃ d D m : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (n : ℝ) ^ (c * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) /
        (Real.log (Real.log (n : ℝ))) ^ ((4 : ℝ) / 3)) <
        (semiAlgRamsey 3 d D m 4 n : ℝ) := by
  obtain ⟨c, hc, n₀, hw⟩ := exists_threeUniform_witness_sharp
  refine ⟨8, 10, 9, c, hc, n₀, fun n hn ↦ ?_⟩
  obtain ⟨N, H, hH_sa, hH_cl, hH_ind, hN_pow, _⟩ := hw n hn
  have hram : N < semiAlgRamsey 3 8 10 9 4 n :=
    lt_semiAlgRamsey_iff.mpr ⟨H, hH_sa.isSemiAlg, by omega, hH_ind⟩
  exact hN_pow.trans (by exact_mod_cast hram)

/-- `3`-uniform witness form for Corollary 2: for every `ε > 0` and sufficiently large `n`,
there exists a `3`-uniform `IsSemiAlgOrder 8 10 9` hypergraph on `Fin N` with `cliqueNum ≤ 3`,
`indepNum < n`, and `2 ^ ((log n) ^ (4 / 3 - ε)) < N`. -/
theorem exists_threeUniform_witness (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (N : ℕ) (H : UniformHypergraph 3 (Fin N)),
        H.IsSemiAlgOrder 8 10 9 ∧ H.cliqueNum ≤ 3 ∧ H.indepNum < n ∧
          (2 : ℝ) ^ ((Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε)) < (N : ℝ) := by
  obtain ⟨c, hc, n₀_sharp, hw⟩ := exists_threeUniform_witness_sharp
  obtain ⟨L₀, hL₀2, hlog_bound⟩ := log_rpow_four_thirds_lt hc hε
  refine ⟨max n₀_sharp (Nat.ceil (Real.exp L₀) + 1), fun n hn ↦ ?_⟩
  obtain ⟨N, H, hH_sa, hH_cl, hH_ind, _, hN_pow2⟩ :=
    hw n (le_trans (le_max_left _ _) hn)
  have hexp_lt : Real.exp L₀ < (n : ℝ) := by
    have h1 : Real.exp L₀ ≤ (Nat.ceil (Real.exp L₀) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp L₀) : ℝ) < (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (Real.exp L₀) < n)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos _) hexp_lt
  have hL_ge : L₀ ≤ Real.log (n : ℝ) := ((Real.lt_log_iff_exp_lt hn_pos).mpr hexp_lt).le
  have hL_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) hL_ge
  have hLL_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
  have hLL_rpow : (Real.log (Real.log (n : ℝ))) ^ ((4 : ℝ) / 3) < c * (Real.log (n : ℝ)) ^ ε :=
    hlog_bound (Real.log (n : ℝ)) hL_ge
  have hLL_rpow_pos : 0 < (Real.log (Real.log (n : ℝ))) ^ ((4 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hLL_pos _
  have hexp_cmp : (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε) <
      c * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) /
        (Real.log (Real.log (n : ℝ))) ^ ((4 : ℝ) / 3) := by
    have hsplit : (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε) * (Real.log (n : ℝ)) ^ ε =
        (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_add hL_pos]; ring_nf
    rw [lt_div_iff₀ hLL_rpow_pos]
    calc (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε) *
          (Real.log (Real.log (n : ℝ))) ^ ((4 : ℝ) / 3)
        < (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε) * (c * (Real.log (n : ℝ)) ^ ε) :=
          mul_lt_mul_of_pos_left hLL_rpow (Real.rpow_pos_of_pos hL_pos _)
      _ = c * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) := by
          rw [mul_left_comm, hsplit]
  have hpow_cmp : (2 : ℝ) ^ ((Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε)) <
      (2 : ℝ) ^ (c * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3) /
        (Real.log (Real.log (n : ℝ))) ^ ((4 : ℝ) / 3)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_cmp
  exact ⟨N, H, hH_sa, hH_cl, hH_ind, hpow_cmp.trans hN_pow2⟩

/-- **Theorem 1 (`thm:construction`, `1/3 - o(1)` form)**:
there exists a fixed complexity `(d, D, m)` such that for every `ε > 0` and all sufficiently
large `n`, `n ^ ((log n) ^ (1 / 3 - ε)) < semiAlgRamsey 3 d D m 4 n`. -/
theorem thm_construction :
    ∃ d D m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (n : ℝ) ^ ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3 - ε)) <
        (semiAlgRamsey 3 d D m 4 n : ℝ) := by
  obtain ⟨c, hc, n₀_sharp, hw⟩ := exists_threeUniform_witness_sharp
  refine ⟨8, 10, 9, fun ε hε ↦ ?_⟩
  obtain ⟨L₀, hL₀2, hlog_bound⟩ := log_rpow_four_thirds_lt hc hε
  refine ⟨max n₀_sharp (Nat.ceil (Real.exp L₀) + 2), fun n hn ↦ ?_⟩
  obtain ⟨N, H, hH_sa, hH_cl, hH_ind, hN_pow, _⟩ := hw n (le_trans (le_max_left _ _) hn)
  have hexp_lt : Real.exp L₀ < (n : ℝ) := by
    have h1 : Real.exp L₀ ≤ (Nat.ceil (Real.exp L₀) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp L₀) : ℝ) + 1 < (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (Real.exp L₀) + 1 < n)
    linarith
  have hn1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (Real.one_le_exp (by positivity)) hexp_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
  have hL_ge : L₀ ≤ Real.log (n : ℝ) := ((Real.lt_log_iff_exp_lt hn_pos).mpr hexp_lt).le
  have hL_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) hL_ge
  have hLL_rpow := hlog_bound (Real.log (n : ℝ)) hL_ge
  have hLL_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
  have hLL_rpow_pos : 0 < (Real.log (Real.log (n : ℝ))) ^ ((4 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hLL_pos _
  have hexp_cmp : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3 - ε) <
      c * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) /
        (Real.log (Real.log (n : ℝ))) ^ ((4 : ℝ) / 3) := by
    have hsplit : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3 - ε) * (Real.log (n : ℝ)) ^ ε =
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hL_pos]; ring_nf
    rw [lt_div_iff₀ hLL_rpow_pos]
    calc (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3 - ε) *
          (Real.log (Real.log (n : ℝ))) ^ ((4 : ℝ) / 3)
        < (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3 - ε) * (c * (Real.log (n : ℝ)) ^ ε) :=
          mul_lt_mul_of_pos_left hLL_rpow (Real.rpow_pos_of_pos hL_pos _)
      _ = c * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) := by
          rw [mul_left_comm, hsplit]
  have hram : N < semiAlgRamsey 3 8 10 9 4 n :=
    lt_semiAlgRamsey_iff.mpr ⟨H, hH_sa.isSemiAlg, by omega, hH_ind⟩
  have hpow_lt : (n : ℝ) ^ ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3 - ε)) <
      (n : ℝ) ^ (c * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) /
        (Real.log (Real.log (n : ℝ))) ^ ((4 : ℝ) / 3)) :=
    Real.rpow_lt_rpow_of_exponent_lt hn1 hexp_cmp
  exact (hpow_lt.trans hN_pow).trans (by exact_mod_cast hram)

end Theorem1

section Corollary2

private lemma towerTwo_add_two (k : ℕ) (x : ℝ) :
    Real.towerTwo (k + 2) x = Real.towerTwo (k + 1) ((2 : ℝ) ^ x) := by
  induction k with
  | zero => simp [Real.towerTwo_two, Real.towerTwo_one]
  | succ k ih =>
    rw [show (k + 1) + 2 = (k + 2) + 1 by omega, Real.towerTwo_succ_of_pos (by omega), ih,
      ← Real.towerTwo_succ_of_pos (by omega)]

/-- Iterating `UniformHypergraph.stepUpHigh` `k` times from an `r`-uniform (`r ≥ 3`)
semi-algebraic hypergraph `H` of complexity `(d, D, m)` produces a `(r + k)`-uniform
semi-algebraic hypergraph `H'` of fixed complexity `(d', D', m')` (depending only on
`(r, d, D, m, k)`) on `N'` vertices with `towerTwo (k + 1) N ≤ N'`,
`cliqueNum ≤ 2 ^ k * H.cliqueNum + C`, and `indepNum ≤ 2 ^ k * H.indepNum + C`. -/
theorem iterStepUpHigh (r d D m k : ℕ) (hr : 3 ≤ r) :
    ∃ d' D' m' C : ℕ, ∀ (N : ℕ) (H : UniformHypergraph r (Fin N)),
      1 ≤ N → H.IsSemiAlgOrder d D m →
      ∃ (N' : ℕ) (H' : UniformHypergraph (r + k) (Fin N')),
        Real.towerTwo (k + 1) (N : ℝ) ≤ (N' : ℝ) ∧
        H'.IsSemiAlgOrder d' D' m' ∧
        H'.cliqueNum ≤ 2 ^ k * H.cliqueNum + C ∧
        H'.indepNum ≤ 2 ^ k * H.indepNum + C := by
  induction k with
  | zero =>
    refine ⟨d, D, m, 0, fun N H _ hH ↦ ?_⟩
    exact ⟨N, H, by simp [Real.towerTwo_one], hH, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨d₁, D₁, m₁, C₁, hIH⟩ := ih
    refine ⟨d₁ + 1, max (2 * (r + k) * D₁) 1, 4 * m₁ + (r + k - 1),
      2 * C₁ + (r + k - 3), fun N H hN hH ↦ ?_⟩
    obtain ⟨N₁, H₁, hN₁_tw, hH₁_sa, hH₁_cl, hH₁_ind⟩ := hIH N H hN hH
    have hN₁_pos : 1 ≤ N₁ := by
      have h1_tw : (1 : ℝ) ≤ Real.towerTwo (k + 1) (N : ℝ) :=
        (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ)).trans (Real.le_towerTwo (k + 1) (N : ℝ))
      exact_mod_cast h1_tw.trans hN₁_tw
    have : Nonempty (Fin N₁) := Fin.pos_iff_nonempty.mp hN₁_pos
    let e : Lex (Fin N₁ → Fin 2) ≃o Fin (2 ^ N₁) :=
      (Fintype.orderIsoFinOfCardEq (Lex (Fin N₁ → Fin 2)) (by simp [Fintype.card_fin])).symm
    let H' : UniformHypergraph (r + (k + 1)) (Fin (2 ^ N₁)) :=
      H₁.stepUpHigh.mapEquiv e.toEquiv
    have hH'_sa : H'.IsSemiAlgOrder (d₁ + 1) (max (2 * (r + k) * D₁) 1)
        (4 * m₁ + (r + k - 1)) := by
      have hstep := IsSemiAlgOrder.stepUpHigh (by omega : 3 ≤ r + k) hH₁_sa
      refine IsSemiAlgOrder.of_strictMono e.symm.strictMono (fun f _ ↦ ?_) hstep
      dsimp only [H']
      rw [mem_mapEquiv_edges_iff]
      rfl
    have hH'_cl : H'.cliqueNum ≤ 2 ^ (k + 1) * H.cliqueNum + (2 * C₁ + (r + k - 3)) := by
      dsimp only [H']
      rw [cliqueNum_mapEquiv]
      have hstep := cliqueNum_stepUpHigh_le (by omega : 3 ≤ r + k) H₁
      calc H₁.stepUpHigh.cliqueNum ≤ 2 * H₁.cliqueNum + (r + k - 3) := hstep
        _ ≤ 2 * (2 ^ k * H.cliqueNum + C₁) + (r + k - 3) := by omega
        _ = 2 ^ (k + 1) * H.cliqueNum + (2 * C₁ + (r + k - 3)) := by rw [pow_succ']; ring
    have hH'_ind : H'.indepNum ≤ 2 ^ (k + 1) * H.indepNum + (2 * C₁ + (r + k - 3)) := by
      dsimp only [H']
      rw [indepNum_mapEquiv]
      have hstep := indepNum_stepUpHigh_le (by omega : 3 ≤ r + k) H₁
      calc H₁.stepUpHigh.indepNum ≤ 2 * H₁.indepNum + (r + k - 3) := hstep
        _ ≤ 2 * (2 ^ k * H.indepNum + C₁) + (r + k - 3) := by omega
        _ = 2 ^ (k + 1) * H.indepNum + (2 * C₁ + (r + k - 3)) := by rw [pow_succ']; ring
    have hN'_tw : Real.towerTwo (k + 1 + 1) (N : ℝ) ≤ ((2 ^ N₁ : ℕ) : ℝ) := by
      rw [Real.towerTwo_succ_of_pos (by omega : 0 < k + 1), Nat.cast_pow, Nat.cast_ofNat,
        ← Real.rpow_natCast (2 : ℝ) N₁]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hN₁_tw
    exact ⟨2 ^ N₁, H', hN'_tw, hH'_sa, hH'_cl, hH'_ind⟩

/-- **Corollary 2 (`main.tex:121-126`)**: for every uniformity `r ≥ 3`, there exist `s` and a
fixed complexity `(d, D, m)` such that for every `ε > 0` and all sufficiently large `n`,
`towerTwo (r - 1) ((log n) ^ (4 / 3 - ε)) < semiAlgRamsey r d D m s n`. -/
theorem cor_higher_uniformity (r : ℕ) (hr : 3 ≤ r) :
    ∃ s d D m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      Real.towerTwo (r - 1) ((Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε)) <
        (semiAlgRamsey r d D m s n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨d, D, m, C, hIter⟩ := iterStepUpHigh 3 8 10 9 k le_rfl
  refine ⟨2 ^ k * 3 + C + 1, d, D, m, fun ε hε ↦ ?_⟩
  let ε' : ℝ := min (ε / 2) (1 / 3)
  have hε' : 0 < ε' := lt_min (by positivity) (by norm_num)
  obtain ⟨n₀_3, hw⟩ := exists_threeUniform_witness ε' hε'
  let B : ℝ := max (2 * (k + 1 : ℝ) * Real.log 2) (max 1 (4 ^ (2 / ε)))
  refine ⟨max (C + 1 + n₀_3 * 2 ^ k) (max (2 * (C + 1)) (Nat.ceil (Real.exp B) + 2)),
    fun n hn ↦ ?_⟩
  have hCn1 : C + 1 + n₀_3 * 2 ^ k ≤ n := le_trans (le_max_left _ _) hn
  have h2C : 2 * (C + 1) ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hexp_lt : Real.exp B < (n : ℝ) := by
    have h1 : Real.exp B ≤ (Nat.ceil (Real.exp B) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp B) : ℝ) + 1 < (n : ℝ) := by
      exact_mod_cast (by
        have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn; omega)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos _) hexp_lt
  have hB_le_L : B ≤ Real.log (n : ℝ) := ((Real.lt_log_iff_exp_lt hn_pos).mpr hexp_lt).le
  have hL_ge_1 : 1 ≤ Real.log (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB_le_L
  have hL_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hL_ge_1
  let n' : ℕ := (n - C - 1) / 2 ^ k + 1
  have hn'_ge : n₀_3 ≤ n' := by
    have hdiv : n₀_3 ≤ (n - C - 1) / 2 ^ k :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    dsimp only [n']; omega
  obtain ⟨N, H, hH_sa, hH_cl, hH_ind, hN_pow⟩ := hw n' hn'_ge
  have hN_pos : 1 ≤ N := by
    have h0 : (0 : ℝ) < (N : ℝ) := lt_trans (Real.rpow_pos_of_pos (by norm_num) _) hN_pow
    exact_mod_cast (show (0 : ℕ) < N by exact_mod_cast h0)
  obtain ⟨N', H', hN'_tw, hH'_sa, hH'_cl, hH'_ind⟩ := hIter N H hN_pos hH_sa
  have hH'_cl_lt : H'.cliqueNum < 2 ^ k * 3 + C + 1 := by
    have hcl3 : 2 ^ k * H.cliqueNum ≤ 2 ^ k * 3 := Nat.mul_le_mul_left (2 ^ k) hH_cl
    omega
  have hH'_ind_lt : H'.indepNum < n := by
    have hm_le : 2 ^ k * ((n - C - 1) / 2 ^ k) ≤ n - C - 1 := Nat.mul_div_le _ _
    have h1 : H.indepNum ≤ (n - C - 1) / 2 ^ k := by dsimp only [n'] at hH_ind; omega
    have h2 : 2 ^ k * H.indepNum ≤ 2 ^ k * ((n - C - 1) / 2 ^ k) :=
      Nat.mul_le_mul_left (2 ^ k) h1
    omega
  have hram : N' < semiAlgRamsey (3 + k) d D m (2 ^ k * 3 + C + 1) n :=
    lt_semiAlgRamsey_iff.mpr ⟨H', hH'_sa.isSemiAlg, hH'_cl_lt, hH'_ind_lt⟩
  have hn'_r : (n : ℝ) / (2 : ℝ) ^ (k + 1) < (n' : ℝ) := by
    have hlt_nat : n - C - 1 < 2 ^ k * ((n - C - 1) / 2 ^ k + 1) :=
      Nat.lt_mul_div_succ (n - C - 1) (by positivity)
    have hlt_real : ((n - C - 1 : ℕ) : ℝ) < (2 : ℝ) ^ k * (n' : ℝ) := by
      exact_mod_cast hlt_nat
    have hhalf : (n : ℝ) / 2 ≤ ((n - C - 1 : ℕ) : ℝ) := by
      have hC1_r : ((2 * (C + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2C
      have hsub : ((n - C - 1 : ℕ) : ℝ) = (n : ℝ) - (C : ℝ) - 1 := by
        have : C + 1 ≤ n := by omega
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub]; push_cast at hC1_r; linarith
    calc (n : ℝ) / (2 : ℝ) ^ (k + 1) = ((n : ℝ) / 2) / (2 : ℝ) ^ k := by rw [pow_succ']; ring
      _ ≤ ((n - C - 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := div_le_div_of_nonneg_right hhalf (by positivity)
      _ < (n' : ℝ) := (div_lt_iff₀' (by positivity)).mpr hlt_real
  have hlog_n' : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (n' : ℝ) := by
    have hlog_div : Real.log (n : ℝ) - (k + 1 : ℝ) * Real.log 2 ≤ Real.log (n' : ℝ) := by
      have hdiv_pos : 0 < (n : ℝ) / (2 : ℝ) ^ (k + 1) := div_pos hn_pos (by positivity)
      calc Real.log (n : ℝ) - (k + 1 : ℝ) * Real.log 2
          = Real.log ((n : ℝ) / (2 : ℝ) ^ (k + 1)) := by
            rw [Real.log_div hn_pos.ne' (by positivity), Real.log_pow]
            push_cast; ring
        _ ≤ Real.log (n' : ℝ) := (Real.log_lt_log hdiv_pos hn'_r).le
    have hBk : 2 * (k + 1 : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) :=
      le_trans (le_max_left _ _) hB_le_L
    linarith
  have hL_pow : (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε) ≤
      (Real.log (n' : ℝ)) ^ ((4 : ℝ) / 3 - ε') := by
    have hexp_ge1 : 1 ≤ (4 : ℝ) / 3 - ε' := by
      dsimp only [ε']; linarith [min_le_right (ε / 2) (1 / 3)]
    have hexp_pos : 0 < (4 : ℝ) / 3 - ε' := by linarith
    have h1 : ((1 / 2 : ℝ) * Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε') ≤
        (Real.log (n' : ℝ)) ^ ((4 : ℝ) / 3 - ε') :=
      Real.rpow_le_rpow (by positivity) hlog_n' hexp_pos.le
    have hhalf_ge : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ ((4 : ℝ) / 3 - ε') := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by dsimp only [ε']; linarith [hε'])
    have hL_ge4 : 4 ≤ (Real.log (n : ℝ)) ^ (ε / 2) := by
      have h4_le : 4 ^ (2 / ε) ≤ Real.log (n : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB_le_L
      have h2 := Real.rpow_le_rpow (by positivity) h4_le (by positivity : 0 ≤ ε / 2)
      rwa [← Real.rpow_mul (by norm_num), show (2 / ε) * (ε / 2) = 1 by field_simp,
        Real.rpow_one] at h2
    have hexp_step : (4 : ℝ) / 3 - ε + ε / 2 ≤ (4 : ℝ) / 3 - ε' := by
      dsimp only [ε']; linarith [min_le_left (ε / 2) (1 / 3)]
    have hL_split : (Real.log (n : ℝ)) ^ (ε / 2) * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε) ≤
        (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε') := by
      rw [mul_comm, ← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL_ge_1 hexp_step
    calc (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε)
        ≤ (1 / 4 : ℝ) * (4 * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε)) := by ring_nf; rfl
      _ ≤ (1 / 2 : ℝ) ^ ((4 : ℝ) / 3 - ε') *
            ((Real.log (n : ℝ)) ^ (ε / 2) * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε)) :=
          mul_le_mul hhalf_ge (mul_le_mul_of_nonneg_right hL_ge4 (Real.rpow_nonneg hL_pos.le _))
            (by positivity) (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ ((4 : ℝ) / 3 - ε') * (Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε') :=
          mul_le_mul_of_nonneg_left hL_split (Real.rpow_nonneg (by norm_num) _)
      _ = ((1 / 2 : ℝ) * Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε') := by
          rw [Real.mul_rpow (by norm_num) hL_pos.le]
      _ ≤ (Real.log (n' : ℝ)) ^ ((4 : ℝ) / 3 - ε') := h1
  rw [show 3 + k - 1 = k + 2 by omega]
  calc Real.towerTwo (k + 2) ((Real.log (n : ℝ)) ^ ((4 : ℝ) / 3 - ε))
      ≤ Real.towerTwo (k + 2) ((Real.log (n' : ℝ)) ^ ((4 : ℝ) / 3 - ε')) :=
        Real.towerTwo_mono (k + 2) hL_pow
    _ = Real.towerTwo (k + 1) ((2 : ℝ) ^ ((Real.log (n' : ℝ)) ^ ((4 : ℝ) / 3 - ε'))) :=
        towerTwo_add_two k _
    _ < Real.towerTwo (k + 1) (N : ℝ) := Real.towerTwo_strictMono (k + 1) hN_pow
    _ ≤ (N' : ℝ) := hN'_tw
    _ < (semiAlgRamsey (3 + k) d D m (2 ^ k * 3 + C + 1) n : ℝ) := by exact_mod_cast hram

end Corollary2

section ConcreteWitness

private lemma witnessPoints_ne :
    AffineSubspace.gridPoint 0 0 ≠ AffineSubspace.gridPoint 1 0 := by
  intro h; rw [AffineSubspace.gridPoint_eq_iff] at h; omega

private lemma witnessLines_ne :
    AffineSubspace.gridLine 1 0 ≠ AffineSubspace.gridLine 0 0 := by
  intro h; rw [AffineSubspace.gridLine_eq_iff] at h; omega

/-- Concrete non-vacuity witness for `sukTomonGraph`: a `2`-point, `2`-line configuration with `3`
incidences whose Suk–Tomon graph has `1` edge, `cliqueNum = 2`, `indepNum = 2`, and is
semi-algebraic of complexity `(7, 2, 4)`. -/
theorem exists_nontrivial_sukTomonGraph_witness :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
      (ordP : ↥P ≃ Fin P.card) (ordL : ↥L ≃ Fin L.card)
      (_ : DecidableEq ↥(sukTomonVertices P L))
      (_ : DecidableRel (sukTomonGraph P L ordP ordL).Adj),
      P.card = 2 ∧ L.card = 2 ∧ #(sukTomonVertices P L) = 3 ∧
      (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) ∧
      (sukTomonGraph P L ordP ordL).cliqueNum = 2 ∧
      (sukTomonGraph P L ordP ordL).indepNum = 2 ∧
      (sukTomonGraph P L ordP ordL).toUniformHypergraph.IsSemiAlg 7 2 4 := by
  classical
  let P : Finset (EuclideanSpace ℝ (Fin 2)) :=
    {AffineSubspace.gridPoint 0 0, AffineSubspace.gridPoint 1 0}
  let L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
    {AffineSubspace.gridLine 1 0, AffineSubspace.gridLine 0 0}
  let p0 : ↥P := ⟨AffineSubspace.gridPoint 0 0, by simp [P]⟩
  let p1 : ↥P := ⟨AffineSubspace.gridPoint 1 0, by simp [P]⟩
  let l0 : ↥L := ⟨AffineSubspace.gridLine 1 0, by simp [L]⟩
  let l1 : ↥L := ⟨AffineSubspace.gridLine 0 0, by simp [L]⟩
  have hP_card : P.card = 2 := Finset.card_pair witnessPoints_ne
  have hL_card : L.card = 2 := Finset.card_pair witnessLines_ne
  have hp10_ne : p1 ≠ p0 := fun h ↦ witnessPoints_ne (congrArg Subtype.val h.symm)
  have hl01_ne : l0 ≠ l1 := fun h ↦ witnessLines_ne (congrArg Subtype.val h)
  have hl10_ne : l1 ≠ l0 := hl01_ne.symm
  let idxP : ↥P → Fin P.card := fun p ↦
    if p = p0 then ⟨0, by rw [hP_card]; decide⟩ else ⟨1, by rw [hP_card]; decide⟩
  let idxL : ↥L → Fin L.card := fun ℓ ↦
    if ℓ = l0 then ⟨0, by rw [hL_card]; decide⟩ else ⟨1, by rw [hL_card]; decide⟩
  have hP_inj : Function.Injective idxP := by
    intro a b hab
    by_cases ha : a = p0 <;> by_cases hb : b = p0
    · exact ha.trans hb.symm
    · have hv := congrArg Fin.val hab; simp [idxP, ha, hb] at hv
    · have hv := congrArg Fin.val hab; simp [idxP, ha, hb] at hv
    · have ha1 : a.1 = AffineSubspace.gridPoint 1 0 := by
        have hmem := a.2; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left fun h ↦ ha (Subtype.ext h)
      have hb1 : b.1 = AffineSubspace.gridPoint 1 0 := by
        have hmem := b.2; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left fun h ↦ hb (Subtype.ext h)
      exact Subtype.ext (ha1.trans hb1.symm)
  have hL_inj : Function.Injective idxL := by
    intro a b hab
    by_cases ha : a = l0 <;> by_cases hb : b = l0
    · exact ha.trans hb.symm
    · have hv := congrArg Fin.val hab; simp [idxL, ha, hb] at hv
    · have hv := congrArg Fin.val hab; simp [idxL, ha, hb] at hv
    · have ha1 : a.1 = AffineSubspace.gridLine 0 0 := by
        have hmem := a.2; simp only [L, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left fun h ↦ ha (Subtype.ext h)
      have hb1 : b.1 = AffineSubspace.gridLine 0 0 := by
        have hmem := b.2; simp only [L, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left fun h ↦ hb (Subtype.ext h)
      exact Subtype.ext (ha1.trans hb1.symm)
  let ordP : ↥P ≃ Fin P.card :=
    Equiv.ofBijective idxP ((Fintype.bijective_iff_injective_and_card idxP).mpr
      ⟨hP_inj, by rw [Fintype.card_coe, Fintype.card_fin]⟩)
  let ordL : ↥L ≃ Fin L.card :=
    Equiv.ofBijective idxL ((Fintype.bijective_iff_injective_and_card idxL).mpr
      ⟨hL_inj, by rw [Fintype.card_coe, Fintype.card_fin]⟩)
  have hp00 : p0.1 ∈ l0.1 := by simp [p0, l0]
  have hp01 : p0.1 ∈ l1.1 := by simp [p0, l1]
  have hp10 : p1.1 ∉ l0.1 := by simp [p1, l0]
  have hp11 : p1.1 ∈ l1.1 := by simp [p1, l1]
  let u00 : ↥(sukTomonVertices P L) := ⟨(p0, l0), (mem_sukTomonVertices_iff).mpr hp00⟩
  let u01 : ↥(sukTomonVertices P L) := ⟨(p0, l1), (mem_sukTomonVertices_iff).mpr hp01⟩
  let u11 : ↥(sukTomonVertices P L) := ⟨(p1, l1), (mem_sukTomonVertices_iff).mpr hp11⟩
  have hV_eq : sukTomonVertices P L = {(p0, l0), (p0, l1), (p1, l1)} := by
    ext ⟨p, ℓ⟩
    rw [mem_sukTomonVertices_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    have hp_cases : p = p0 ∨ p = p1 := by
      have hm := p.2; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    have hl_cases : ℓ = l0 ∨ ℓ = l1 := by
      have hm := ℓ.2; simp only [L, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    rcases hp_cases with rfl | rfl <;> rcases hl_cases with rfl | rfl
    · simp [hp00]
    · simp [hp01]
    · simp [hp10, hp10_ne, hl01_ne]
    · simp [hp11]
  have hV_card : #(sukTomonVertices P L) = 3 := by
    rw [hV_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.mk.injEq]
      rintro ⟨hp, _⟩
      exact witnessPoints_ne (congrArg Subtype.val hp)
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (⟨_, hl⟩ | ⟨hp, _⟩)
      · exact witnessLines_ne (congrArg Subtype.val hl)
      · exact witnessPoints_ne (congrArg Subtype.val hp)
  have hL_dim : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1 := fun ℓ hℓ ↦ by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl <;> exact AffineSubspace.finrank_direction_gridLine _ _
  have hp_lt : ordP p0 < ordP p1 := by
    change idxP p0 < idxP p1
    simp [idxP, hp10_ne, Fin.lt_def]
  have hl_lt : ordL l0 < ordL l1 := by
    change idxL l0 < idxL l1
    simp [idxL, hl10_ne, Fin.lt_def]
  have hadj : (sukTomonGraph P L ordP ordL).Adj u00 u11 :=
    (sukTomonGraph_adj).mpr (Or.inl ⟨hp_lt, hl_lt, hp01⟩)
  have hcl : (sukTomonGraph P L ordP ordL).cliqueNum = 2 :=
    cliqueNum_sukTomonGraph_eq_two hL_dim hadj
  have hind : (sukTomonGraph P L ordP ordL).indepNum = 2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨I, hI⟩ := (sukTomonGraph P L ordP ordL).exists_isNIndepSet_indepNum
      rw [← hI.card_eq]
      by_contra! hgt
      have hI_univ : I = Finset.univ := Finset.eq_univ_of_card I (by
        have hle := Finset.card_le_univ I
        have hcard : Fintype.card ↥(sukTomonVertices P L) = 3 := by
          rw [Fintype.card_coe, hV_card]
        omega)
      have hne01 : u00 ≠ u11 := (sukTomonGraph P L ordP ordL).ne_of_adj hadj
      exact hI.isIndepSet (by simp [hI_univ]) (by simp [hI_univ]) hne01 hadj
    · have hne : u00 ≠ u01 := fun h ↦
        witnessLines_ne (congrArg (fun x ↦ x.1.2.1) h)
      have hnot_adj : ¬ (sukTomonGraph P L ordP ordL).Adj u00 u01 := by
        rw [sukTomonGraph_adj]
        rintro (⟨hlt, _⟩ | ⟨hlt, _⟩) <;> exact lt_irrefl (ordP p0) hlt
      have hind2 : (sukTomonGraph P L ordP ordL).IsIndepSet
          (({u00, u01} : Finset ↥(sukTomonVertices P L)) :
            Set ↥(sukTomonVertices P L)) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact hnot_adj
        · exact fun h ↦ hnot_adj h.symm
        · exact absurd rfl hxy
      simpa [Finset.card_pair hne] using hind2.card_le_indepNum
  exact ⟨P, L, ordP, ordL, inferInstance, inferInstance,
    hP_card, hL_card, hV_card, hL_dim, hcl, hind, isSemiAlg_sukTomonGraph hL_dim⟩

end ConcreteWitness

end Papers.arxiv_2208_01010
