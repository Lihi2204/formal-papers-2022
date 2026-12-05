/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellison, Bertrand Jouve, Lewi Stone,
   "Switching checkerboards in (0,1)-matrices", arXiv:2212.07706,
   https://arxiv.org/abs/2212.07706, DOI: https://doi.org/10.1016/j.laa.2023.10.008. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TwoSwitch
public import PaperLib.Combinatorics.SpectralGraph.Hofmeister
public import Papers.arxiv_2212_07706.Defs

/-!
# Degree-Realization Switching Digraphs, Zagreb Indices, and Assortativity

Formalization of the degree-realization switching digraph $G(\mathcal{D})$ and the Zagreb and
assortativity analysis from Section 3.1 (lines 602–646) of Ellison, Jouve, and Stone, *Switching
Checkerboards* (`arXiv:2212.07706`):

1. **Degree-realization class $\mathcal{M}(\mathcal{D})$ and digraph $G(\mathcal{D})$**:
   `degSeqGraphSet`, `symmZeroDiagBinaryMatrixSet`, `degSeqGraphEquivMatrix`,
   `adjMatrix_twoSwitch_sub_eq_symmSwitchingMatrix`, `PosGraphSwitchStep`,
   `orientedDegSeqDigraph`, and `IsPosSwitchSeq`.
2. **Zagreb indices $Z_1, Z_2$ and degree assortativity $r$**: `zagrebIndexZ1` (coinciding with
   `SimpleGraph.quadMeanDegree`, hence $\le \lambda$ with equality for regular graphs),
   `zagrebIndexZ2`, and `degreeAssortativity` with guarded affine-proportionality to $M_2$ on a
   fixed degree distribution.
3. **Connectedness and acyclicity of $G(\mathcal{D})$**: `isAcyclic_orientedDegSeqDigraph` (via
   strict increase of `weightedIndexSum (G.adjMatrix ℕ)`),
   `toSimpleGraphInclusive_orientedDegSeqDigraph_adj`, and `connected_orientedDegSeqDigraph`.
4. **$M_2$ and $Z_2$ monotonicity and local extrema**: exact switching variation of $M_2$,
   monotonicity along arcs of $G(\mathcal{D})$ for antitone $\mathcal{D}$ together with the
   constant-arc criterion (`D i = D j ∨ D k = D l`), forward source/sink extremality, an
   explicit counterexample disproving the naive converse, and sharp repaired converses (both strict
   local extrema and the exact no-equal-degree-switch biconditional).

## Main declarations

* `Papers.arxiv_2212_07706.degSeqGraphSet`,
  `Papers.arxiv_2212_07706.symmZeroDiagBinaryMatrixSet`,
  `Papers.arxiv_2212_07706.degSeqGraphEquivMatrix`,
  `Papers.arxiv_2212_07706.adjMatrix_twoSwitch_sub_eq_symmSwitchingMatrix`,
  `Papers.arxiv_2212_07706.PosGraphSwitchStep`,
  `Papers.arxiv_2212_07706.orientedDegSeqDigraph`,
  `Papers.arxiv_2212_07706.IsPosSwitchSeq`
* `Papers.arxiv_2212_07706.zagrebIndexZ1`,
  `Papers.arxiv_2212_07706.zagrebIndexZ1_eq_quadMeanDegree`,
  `Papers.arxiv_2212_07706.zagrebIndexZ1_le_adjSpectralRadius`,
  `Papers.arxiv_2212_07706.IsRegular.adjSpectralRadius_eq_zagrebIndexZ1`,
  `Papers.arxiv_2212_07706.zagrebIndexZ2`,
  `Papers.arxiv_2212_07706.zagrebIndexZ2_lt_iff_of_degSeq_adj`,
  `Papers.arxiv_2212_07706.degreeAssortativity`,
  `Papers.arxiv_2212_07706.degreeAssortativity_sub_eq_of_mem_degSeqGraphSet`
* `Papers.arxiv_2212_07706.weightedIndexSum_twoSwitch`,
  `Papers.arxiv_2212_07706.isAcyclic_orientedDegSeqDigraph`,
  `Papers.arxiv_2212_07706.toSimpleGraphInclusive_orientedDegSeqDigraph_adj`,
  `Papers.arxiv_2212_07706.connected_orientedDegSeqDigraph`,
  `Papers.arxiv_2212_07706.connected_and_isAcyclic_orientedDegSeqDigraph`
* `Papers.arxiv_2212_07706.secondZagrebIndex_twoSwitch_sub`,
  `Papers.arxiv_2212_07706.secondZagrebIndex_sub_of_posGraphSwitchStep`,
  `Papers.arxiv_2212_07706.secondZagrebIndex_le_of_orientedDegSeqDigraph_adj`,
  `Papers.arxiv_2212_07706.zagrebIndexZ2_le_of_orientedDegSeqDigraph_adj`,
  `Papers.arxiv_2212_07706.secondZagrebIndex_twoSwitch_eq_iff`,
  `Papers.arxiv_2212_07706.zagrebIndexZ2_twoSwitch_eq_iff`
* `Papers.arxiv_2212_07706.secondZagrebIndex_le_of_isSource_orientedDegSeqDigraph`,
  `Papers.arxiv_2212_07706.secondZagrebIndex_le_of_isSink_orientedDegSeqDigraph`,
  `Papers.arxiv_2212_07706.cor4_converse_false`,
  `Papers.arxiv_2212_07706.isSource_of_strict_local_min_secondZagrebIndex`,
  `Papers.arxiv_2212_07706.isSink_of_strict_local_max_secondZagrebIndex`,
  `Papers.arxiv_2212_07706.isSource_orientedDegSeqDigraph_iff_local_min_secondZagrebIndex`,
  `Papers.arxiv_2212_07706.isSink_orientedDegSeqDigraph_iff_local_max_secondZagrebIndex`

## Source correspondence

Corresponds to `Chb_Arxiv.tex`, Section 3.1 (lines 602–646):

* Lines 606–616: `zagrebIndexZ1`, `zagrebIndexZ2`, `degreeAssortativity`, `degSeqGraphSet`,
  `symmZeroDiagBinaryMatrixSet`, `degSeqGraphEquivMatrix`,
  `adjMatrix_twoSwitch_sub_eq_symmSwitchingMatrix`, `PosGraphSwitchStep`, `orientedDegSeqDigraph`.
* Proposition 4 (lines 617–623): `isAcyclic_orientedDegSeqDigraph`,
  `connected_orientedDegSeqDigraph`, `connected_and_isAcyclic_orientedDegSeqDigraph`.
* `\label{M2 switch}` (Lemma 3, lines 625–631): `secondZagrebIndex_twoSwitch_sub`,
  `secondZagrebIndex_sub_of_posGraphSwitchStep`.
* Proposition 5 and equality criterion (lines 634–642):
  `secondZagrebIndex_le_of_orientedDegSeqDigraph_adj`,
  `zagrebIndexZ2_le_of_orientedDegSeqDigraph_adj`, `secondZagrebIndex_twoSwitch_eq_iff`,
  `zagrebIndexZ2_twoSwitch_eq_iff`.
* Corollary 4 (lines 644–646): forward extremality
  `secondZagrebIndex_le_of_isSource_orientedDegSeqDigraph`,
  `zagrebIndexZ2_le_of_isSource_orientedDegSeqDigraph`,
  `secondZagrebIndex_le_of_isSink_orientedDegSeqDigraph`,
  `zagrebIndexZ2_le_of_isSink_orientedDegSeqDigraph`, converse disproof `cor4_converse_false`, and
  sharp repaired converses.

## Formalization Notes

* **Corollary 4 converse (lines 644–646)**: The source asserts that the sources and sinks of
  $G(\mathcal{D})$ are, respectively, the local minima and maxima of $M_2$ and $Z_2$. While every
  source is a local minimum and every sink is a local maximum (when $\mathcal{D}$ is antitone), the
  converse is false because positive switches with $d_i = d_j$ or $d_k = d_l$ leave $M_2$ and $Z_2$
  constant (line 642). `cor4_converse_false` disproves the converse on `Fin 4` with
  $\mathcal{D} = (1, 1, 1, 1)$, where the matching $\{0\text{-}2, 1\text{-}3\}$ is both a global
  minimum and global maximum of $M_2$ and $Z_2$ while having both an incoming arc from
  $\{0\text{-}3, 1\text{-}2\}$ and an outgoing arc to $\{0\text{-}1, 2\text{-}3\}$. Sharp repaired
  converses hold under strict local extremality or by excluding equal-degree positive switches.
-/

@[expose] public section

namespace Papers.arxiv_2212_07706

open Finset Relation SimpleGraph
open scoped Matrix

/-! ### 1. Degree-Realization Class `ℳ(D)`, Matrix Equivalence, and Switching Digraph `G(D)` -/

section SymmZeroDiagBinaryMatrixSet

/-- The set of `n × n` symmetric `{0, 1}`-valued matrices with zero diagonal and prescribed row and
column sums `D : Fin n → ℕ`. -/
def symmZeroDiagBinaryMatrixSet {n : ℕ} (D : Fin n → ℕ) : Set (Matrix (Fin n) (Fin n) ℕ) :=
  {A | A ∈ binaryMatrixSet D D ∧ A.IsSymm ∧ A.diag = 0}

lemma symmZeroDiagBinaryMatrixSet_def {n : ℕ} (D : Fin n → ℕ) :
    symmZeroDiagBinaryMatrixSet D = {A | A ∈ binaryMatrixSet D D ∧ A.IsSymm ∧ A.diag = 0} := rfl

@[simp, grind =]
theorem mem_symmZeroDiagBinaryMatrixSet_iff {n : ℕ} {D : Fin n → ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} :
    A ∈ symmZeroDiagBinaryMatrixSet D ↔ A ∈ binaryMatrixSet D D ∧ A.IsSymm ∧ A.diag = 0 :=
  Iff.rfl

end SymmZeroDiagBinaryMatrixSet

section CongruenceHelpers

private lemma adjMatrix_congr {V R : Type*} [Zero R] [One R] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.adjMatrix R V G d₁ _ _ = @SimpleGraph.adjMatrix R V G d₂ _ _ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

private lemma secondZagrebIndex_congr {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.secondZagrebIndex V _ G d₁ = @SimpleGraph.secondZagrebIndex V _ G d₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

private lemma secondZagrebIndex_eq_of_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) :
    G.secondZagrebIndex = H.secondZagrebIndex := by
  subst h
  exact secondZagrebIndex_congr G _ _

private lemma zagrebIndexZ2_helper_sq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    0 ≤ G.secondZagrebIndex / (G.edgeFinset.card : ℝ) :=
  div_nonneg G.secondZagrebIndex_nonneg (Nat.cast_nonneg _)

end CongruenceHelpers

section DegSeqGraphSet

variable {n : ℕ}

/-- The set of simple graphs on `Fin n` realizing a prescribed vertex degree sequence `D`. -/
def degSeqGraphSet (D : Fin n → ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | ∀ v, (G.neighborSet v).ncard = D v}

lemma degSeqGraphSet_def (D : Fin n → ℕ) :
    degSeqGraphSet D = {G | ∀ v, (G.neighborSet v).ncard = D v} := rfl

@[simp, grind =]
theorem mem_degSeqGraphSet_iff {D : Fin n → ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ degSeqGraphSet D ↔ ∀ v, (G.neighborSet v).ncard = D v := Iff.rfl

/-- Characterization of `degSeqGraphSet D` using `SimpleGraph.degree` when adjacency is
decidable. -/
theorem mem_degSeqGraphSet_iff_degree {D : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] :
    G ∈ degSeqGraphSet D ↔ ∀ v, G.degree v = D v := by
  simp only [mem_degSeqGraphSet_iff, G.ncard_neighborSet]

theorem degree_eq_of_mem_degSeqGraphSet {D : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G ∈ degSeqGraphSet D) (v : Fin n) : G.degree v = D v :=
  (mem_degSeqGraphSet_iff_degree.mp hG) v

/-- `degSeqGraphSet D` is finite for every `D : Fin n → ℕ`. -/
instance finite_degSeqGraphSet (D : Fin n → ℕ) : Finite (degSeqGraphSet D) := by
  classical
  refine Finite.of_injective
    (fun (G : degSeqGraphSet D) (i j : Fin n) ↦ decide (G.1.Adj i j)) fun G H h ↦ ?_
  ext i j
  have hij := congrFun (congrFun h i) j
  simpa using hij

/-- `degSeqGraphSet D` is a finite set in `SimpleGraph (Fin n)`. -/
theorem setFinite_degSeqGraphSet (D : Fin n → ℕ) : (degSeqGraphSet D).Finite :=
  Set.toFinite (degSeqGraphSet D)

/-- `degSeqGraphSet D` is nonempty if and only if `D` is graphical. -/
theorem nonempty_degSeqGraphSet_iff_isGraphical (D : Fin n → ℕ) :
    (degSeqGraphSet D).Nonempty ↔ IsGraphical D := Iff.rfl

/-- Every graph in `degSeqGraphSet D` has the same number of edges (`2 * #G.edgeFinset = ∑ v, D v`).
-/
theorem twice_card_edgeFinset_eq_of_mem_degSeqGraphSet {D : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G ∈ degSeqGraphSet D) :
    2 * G.edgeFinset.card = ∑ v : Fin n, D v := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  exact Finset.sum_congr rfl fun v _ ↦ degree_eq_of_mem_degSeqGraphSet hG v

/-- Any two graphs in `degSeqGraphSet D` have the same edge count. -/
theorem card_edgeFinset_eq_of_mem_degSeqGraphSet {D : Fin n → ℕ} {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hG : G ∈ degSeqGraphSet D)
    (hH : H ∈ degSeqGraphSet D) :
    G.edgeFinset.card = H.edgeFinset.card := by
  have h1 := twice_card_edgeFinset_eq_of_mem_degSeqGraphSet hG
  have h2 := twice_card_edgeFinset_eq_of_mem_degSeqGraphSet hH
  omega

/-- Pullback along a vertex permutation transports `degSeqGraphSet D` to `degSeqGraphSet (D ∘ σ)`.
-/
theorem comap_mem_degSeqGraphSet_iff {D : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    (σ : Equiv.Perm (Fin n)) :
    G.comap σ ∈ degSeqGraphSet (D ∘ σ) ↔ G ∈ degSeqGraphSet D := by
  classical
  simp only [mem_degSeqGraphSet_iff_degree, Function.comp_apply]
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · have hdeg : (G.comap σ).degree (σ.symm v) = G.degree v := by
      have h1 := ((Iso.comap σ G).degree_eq (σ.symm v)).symm
      change (G.comap σ).degree (σ.symm v) = G.degree (σ (σ.symm v)) at h1
      rwa [Equiv.apply_symm_apply] at h1
    exact hdeg.symm.trans (by simpa using h (σ.symm v))
  · have hdeg : (G.comap σ).degree v = G.degree (σ v) := ((Iso.comap σ G).degree_eq v).symm
    exact hdeg.trans (h (σ v))

/-- The `ℕ`-adjacency matrix of any `G ∈ degSeqGraphSet D` lies in
`symmZeroDiagBinaryMatrixSet D`. -/
theorem adjMatrix_mem_symmZeroDiagBinaryMatrixSet {D : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G ∈ degSeqGraphSet D) :
    G.adjMatrix ℕ ∈ symmZeroDiagBinaryMatrixSet D := by
  have hrow : (G.adjMatrix ℕ).rowSum = D := by
    ext i
    rw [Matrix.rowSum_apply]
    have hmul : (G.adjMatrix ℕ *ᵥ Function.const (Fin n) 1) i = G.degree i * 1 :=
      SimpleGraph.adjMatrix_mulVec_const_apply
    simpa [Matrix.mulVec, dotProduct, degree_eq_of_mem_degSeqGraphSet hG i] using hmul
  have hcol : (G.adjMatrix ℕ).colSum = D := by
    rw [← Matrix.rowSum_transpose, G.transpose_adjMatrix, hrow]
  exact ⟨⟨fun i j ↦ (G.isAdjMatrix_adjMatrix ℕ).zero_or_one i j, hrow, hcol⟩,
    G.isSymm_adjMatrix (α := ℕ), G.diag_adjMatrix ℕ⟩

/-- The simple graph induced by any `A ∈ symmZeroDiagBinaryMatrixSet D` belongs to
`degSeqGraphSet D`. -/
theorem isAdjMatrix_toGraph_mem_degSeqGraphSet {D : Fin n → ℕ}
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : A ∈ symmZeroDiagBinaryMatrixSet D) :
    let hAdj : A.IsAdjMatrix :=
      { zero_or_one := hA.1.1
        symm := hA.2.1
        apply_diag := fun i ↦ congrFun hA.2.2 i }
    hAdj.toGraph ∈ degSeqGraphSet D := by
  classical
  intro hAdj
  rw [mem_degSeqGraphSet_iff_degree]
  intro v
  have hmat : hAdj.toGraph.adjMatrix ℕ = A := hAdj.adjMatrix_toGraph_eq
  have hmul : (hAdj.toGraph.adjMatrix ℕ *ᵥ Function.const (Fin n) 1) v =
      hAdj.toGraph.degree v * 1 :=
    SimpleGraph.adjMatrix_mulVec_const_apply
  rw [hmat] at hmul
  have hrow : A.rowSum v = D v := congrFun hA.1.2.1 v
  rw [Matrix.rowSum_apply] at hrow
  rw [Matrix.mulVec, dotProduct] at hmul
  simp only [Function.const_apply, mul_one] at hmul
  exact hmul.symm.trans hrow

/-- Canonical bijection between simple graphs on `Fin n` with degree sequence `D` and symmetric
zero-diagonal binary matrices with line sums `D`, given by `G ↦ G.adjMatrix ℕ`. -/
noncomputable def degSeqGraphEquivMatrix (D : Fin n → ℕ) :
    degSeqGraphSet D ≃ symmZeroDiagBinaryMatrixSet D := by
  classical
  refine
    { toFun := fun G ↦ ⟨G.1.adjMatrix ℕ, adjMatrix_mem_symmZeroDiagBinaryMatrixSet G.2⟩
      invFun := fun A ↦
        let hAdj : A.1.IsAdjMatrix :=
          { zero_or_one := A.2.1.1
            symm := A.2.2.1
            apply_diag := fun i ↦ congrFun A.2.2.2 i }
        ⟨hAdj.toGraph, isAdjMatrix_toGraph_mem_degSeqGraphSet A.2⟩
      left_inv := fun G ↦ Subtype.ext <| by
        ext i j
        change G.1.adjMatrix ℕ i j = 1 ↔ G.1.Adj i j
        rw [adjMatrix_apply]
        split_ifs with h <;> simp [h]
      right_inv := fun A ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        dsimp only
        rw [adjMatrix_apply]
        split_ifs with h
        · exact Eq.symm h
        · rcases A.2.1.1 i j with h0 | h1
          · exact h0.symm
          · exact absurd h1 h }

/-- Evaluating `degSeqGraphEquivMatrix D` on `G` recovers `G.1.adjMatrix ℕ` for any decidable
adjacency instance. -/
theorem degSeqGraphEquivMatrix_apply (D : Fin n → ℕ) (G : degSeqGraphSet D)
    [DecidableRel G.1.Adj] :
    (degSeqGraphEquivMatrix D G : Matrix (Fin n) (Fin n) ℕ) = G.1.adjMatrix ℕ := by
  classical
  dsimp [degSeqGraphEquivMatrix]
  exact adjMatrix_congr (R := ℕ) G.1 _ _

/-- Adjacency in `(degSeqGraphEquivMatrix D).symm A` holds at `(i, j)` iff `A i j = 1`. -/
@[simp]
theorem degSeqGraphEquivMatrix_symm_apply_adj (D : Fin n → ℕ)
    (A : symmZeroDiagBinaryMatrixSet D) (i j : Fin n) :
    ((degSeqGraphEquivMatrix D).symm A).1.Adj i j ↔ A.1 i j = 1 :=
  Iff.rfl

/-- Performing an admissible two-switch on `(i, j, k, l)` changes `G.adjMatrix R` precisely by
adding the symmetric switching matrix `Matrix.symmSwitchingMatrix i j k l`. -/
theorem adjMatrix_twoSwitch_sub_eq_symmSwitchingMatrix (R : Type*) [Ring R]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {i j k l : Fin n}
    (h : G.CanTwoSwitch i j k l) [DecidableRel (G.twoSwitch i j k l).Adj] :
    (G.twoSwitch i j k l).adjMatrix R - G.adjMatrix R = Matrix.symmSwitchingMatrix i j k l := by
  ext a b
  rw [G.adjMatrix_twoSwitch_sub_apply h a b, Matrix.symmSwitchingMatrix_def, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.switchingMatrix_apply_eq_mul,
    Matrix.switchingMatrix_apply_eq_mul]
  rcases h with ⟨hij, hik, hil, hjk, hjl, hkl, _⟩
  by_cases ha : a = i ∨ a = j ∨ a = k ∨ a = l
  · by_cases hb : b = i ∨ b = j ∨ b = k ∨ b = l
    · rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm,
          hkl, hkl.symm]
    · simp only [not_or] at hb
      simp [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
        Ne.symm hb.1, Ne.symm hb.2.1, Ne.symm hb.2.2.1, Ne.symm hb.2.2.2]
  · simp only [not_or] at ha
    simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2,
      Ne.symm ha.1, Ne.symm ha.2.1, Ne.symm ha.2.2.1, Ne.symm ha.2.2.2]

/-- A single positive graph checkerboard switch step: `G'` is obtained from `G` by an admissible
two-switch at `(i, j, k, l)` with `i < j` and `k < l`. -/
def PosGraphSwitchStep (G G' : SimpleGraph (Fin n)) : Prop :=
  ∃ i j k l, i < j ∧ k < l ∧ G.CanTwoSwitch i j k l ∧ G' = G.twoSwitch i j k l

lemma posGraphSwitchStep_def (G G' : SimpleGraph (Fin n)) :
    PosGraphSwitchStep G G' ↔
      ∃ i j k l, i < j ∧ k < l ∧ G.CanTwoSwitch i j k l ∧ G' = G.twoSwitch i j k l := Iff.rfl

@[simp, grind =]
theorem posGraphSwitchStep_iff {G G' : SimpleGraph (Fin n)} :
    PosGraphSwitchStep G G' ↔
      ∃ i j k l, i < j ∧ k < l ∧ G.CanTwoSwitch i j k l ∧ G' = G.twoSwitch i j k l := Iff.rfl

lemma PosGraphSwitchStep.adjTwoSwitch {G G' : SimpleGraph (Fin n)} (h : PosGraphSwitchStep G G') :
    AdjTwoSwitch G G' := by
  rcases h with ⟨i, j, k, l, _, _, hcan, rfl⟩
  exact ⟨i, j, k, l, hcan, rfl⟩

lemma PosGraphSwitchStep.mem_degSeqGraphSet {D : Fin n → ℕ} {G G' : SimpleGraph (Fin n)}
    (hG : G ∈ degSeqGraphSet D) (h : PosGraphSwitchStep G G') : G' ∈ degSeqGraphSet D := by
  rcases h with ⟨i, j, k, l, _, _, hcan, rfl⟩
  intro v
  rw [G.ncard_neighborSet_twoSwitch hcan v]
  exact hG v

lemma AdjTwoSwitch.mem_degSeqGraphSet {D : Fin n → ℕ} {G G' : SimpleGraph (Fin n)}
    (hG : G ∈ degSeqGraphSet D) (h : AdjTwoSwitch G G') : G' ∈ degSeqGraphSet D := by
  rcases h with ⟨i, j, k, l, hcan, rfl⟩
  intro v
  rw [G.ncard_neighborSet_twoSwitch hcan v]
  exact hG v

private lemma reflTransGen_adjTwoSwitch_mem_degSeqGraphSet {D : Fin n → ℕ}
    {G G' : SimpleGraph (Fin n)} (hG : G ∈ degSeqGraphSet D)
    (h : ReflTransGen AdjTwoSwitch G G') : G' ∈ degSeqGraphSet D := by
  induction h with
  | refl => exact hG
  | tail _ hstep ih => exact AdjTwoSwitch.mem_degSeqGraphSet ih hstep

private lemma reflTransGen_posGraphSwitchStep_mem_degSeqGraphSet {D : Fin n → ℕ}
    {G G' : SimpleGraph (Fin n)} (hG : G ∈ degSeqGraphSet D)
    (h : ReflTransGen PosGraphSwitchStep G G') : G' ∈ degSeqGraphSet D := by
  induction h with
  | refl => exact hG
  | tail _ hstep ih => exact hstep.mem_degSeqGraphSet ih

/-- Undirected two-switch adjacency `AdjTwoSwitch G H` splits into either a positive switch from
`G` to `H` or a positive switch from `H` to `G`. -/
theorem adjTwoSwitch_iff_posGraphSwitchStep {G H : SimpleGraph (Fin n)} :
    AdjTwoSwitch G H ↔ PosGraphSwitchStep G H ∨ PosGraphSwitchStep H G := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j, k, l, hcan, rfl⟩
    have hij := hcan.1
    have hkl := hcan.2.2.2.2.2.1
    rcases lt_or_gt_of_ne hij with hij_lt | hji_lt <;>
      rcases lt_or_gt_of_ne hkl with hkl_lt | hlk_lt
    · exact Or.inl ⟨i, j, k, l, hij_lt, hkl_lt, hcan, rfl⟩
    · exact Or.inr
        ⟨i, j, l, k, hij_lt, hlk_lt, hcan.twoSwitch_inv, (G.twoSwitch_twoSwitch hcan).symm⟩
    · refine Or.inr ⟨j, i, k, l, hji_lt, hkl_lt,
        (G.twoSwitch_swap i j k l ▸ hcan.swap.twoSwitch_inv), ?_⟩
      rw [← G.twoSwitch_swap i j k l, G.twoSwitch_twoSwitch hcan.swap]
    · exact Or.inl ⟨j, i, l, k, hji_lt, hlk_lt, hcan.swap, (G.twoSwitch_swap i j k l).symm⟩
  · rintro (h | h)
    · exact h.adjTwoSwitch
    · exact adjTwoSwitch_symm h.adjTwoSwitch

/-- The oriented switching digraph `G(D)` on `degSeqGraphSet D`, with a directed arc `G → G'`
whenever `G'` is obtained from `G` by a positive graph switch. -/
def orientedDegSeqDigraph (D : Fin n → ℕ) : Digraph (degSeqGraphSet D) where
  Adj G G' := PosGraphSwitchStep G.1 G'.1

lemma orientedDegSeqDigraph_def (D : Fin n → ℕ) :
    orientedDegSeqDigraph D = ⟨fun G G' ↦ PosGraphSwitchStep G.1 G'.1⟩ := rfl

@[simp, grind =]
theorem orientedDegSeqDigraph_adj {D : Fin n → ℕ} (G G' : degSeqGraphSet D) :
    (orientedDegSeqDigraph D).Adj G G' ↔ PosGraphSwitchStep G.1 G'.1 := Iff.rfl

/-- Directed reachability in `orientedDegSeqDigraph D` coincides with
`ReflTransGen PosGraphSwitchStep` on the underlying graphs. -/
theorem reflTransGen_orientedDegSeqDigraph_adj_iff {D : Fin n → ℕ} {G G' : degSeqGraphSet D} :
    ReflTransGen (orientedDegSeqDigraph D).Adj G G' ↔ ReflTransGen PosGraphSwitchStep G.1 G'.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail hadj
  · have hlift : ∀ {X Y : SimpleGraph (Fin n)}, ReflTransGen PosGraphSwitchStep X Y →
        ∀ (hX : X ∈ degSeqGraphSet D) (hY : Y ∈ degSeqGraphSet D),
          ReflTransGen (orientedDegSeqDigraph D).Adj ⟨X, hX⟩ ⟨Y, hY⟩ := by
      intro X Y hXY
      induction hXY with
      | refl => intro hX _; exact .refl
      | @tail U V hUV hstep ih =>
        exact fun hX _ ↦
          (ih hX (reflTransGen_posGraphSwitchStep_mem_degSeqGraphSet hX hUV)).tail hstep
    exact hlift h G.2 G'.2

/-- Positive-length reachability in `orientedDegSeqDigraph D` coincides with
`TransGen PosGraphSwitchStep` on the underlying graphs. -/
theorem transGen_orientedDegSeqDigraph_adj_iff {D : Fin n → ℕ} {G G' : degSeqGraphSet D} :
    TransGen (orientedDegSeqDigraph D).Adj G G' ↔ TransGen PosGraphSwitchStep G.1 G'.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | single hadj => exact .single hadj
    | tail _ hadj ih => exact ih.tail hadj
  · obtain ⟨H, hGH, hHG'⟩ := TransGen.tail'_iff.mp h
    have hH : H ∈ degSeqGraphSet D := reflTransGen_posGraphSwitchStep_mem_degSeqGraphSet G.2 hGH
    exact TransGen.tail'
      ((reflTransGen_orientedDegSeqDigraph_adj_iff (G := G) (G' := ⟨H, hH⟩)).mpr hGH) hHG'

/-- A graph `G ∈ degSeqGraphSet D` is a source of `orientedDegSeqDigraph D` if and only if no
ordered quadruple `(i, j, k, l)` with `i < j` and `k < l` forms a positive checkerboard
(`G.1.CanTwoSwitch i j l k`). -/
@[simp, grind =]
theorem isSource_orientedDegSeqDigraph_iff {D : Fin n → ℕ} {G : degSeqGraphSet D} :
    (orientedDegSeqDigraph D).IsSource G ↔
      ¬ ∃ i j k l, i < j ∧ k < l ∧ G.1.CanTwoSwitch i j l k := by
  rw [Digraph.isSource_iff]
  constructor
  · rintro hsrc ⟨i, j, k, l, hij, hkl, hcan⟩
    let H : SimpleGraph (Fin n) := G.1.twoSwitch i j l k
    have hH : H ∈ degSeqGraphSet D := fun v ↦ by
      rw [G.1.ncard_neighborSet_twoSwitch hcan v]; exact G.2 v
    exact hsrc ⟨H, hH⟩
      ⟨i, j, k, l, hij, hkl, hcan.twoSwitch_inv, (G.1.twoSwitch_twoSwitch hcan).symm⟩
  · rintro hno H ⟨i, j, k, l, hij, hkl, hcan, hEq⟩
    exact hno ⟨i, j, k, l, hij, hkl, hEq ▸ hcan.twoSwitch_inv⟩

/-- A graph `G ∈ degSeqGraphSet D` is a sink of `orientedDegSeqDigraph D` if and only if no
ordered quadruple `(i, j, k, l)` with `i < j` and `k < l` admits an outgoing positive switch
(`G.1.CanTwoSwitch i j k l`). -/
@[simp, grind =]
theorem isSink_orientedDegSeqDigraph_iff {D : Fin n → ℕ} {G : degSeqGraphSet D} :
    (orientedDegSeqDigraph D).IsSink G ↔
      ¬ ∃ i j k l, i < j ∧ k < l ∧ G.1.CanTwoSwitch i j k l := by
  rw [Digraph.isSink_iff]
  refine ⟨fun hsnk ⟨i, j, k, l, hij, hkl, hcan⟩ ↦ ?_,
    fun hno _ ⟨i, j, k, l, hij, hkl, hcan, _⟩ ↦ hno ⟨i, j, k, l, hij, hkl, hcan⟩⟩
  have hstep : PosGraphSwitchStep G.1 (G.1.twoSwitch i j k l) := ⟨i, j, k, l, hij, hkl, hcan, rfl⟩
  exact hsnk ⟨G.1.twoSwitch i j k l, hstep.mem_degSeqGraphSet G.2⟩ hstep

end DegSeqGraphSet

/-! ### 2. Zagreb Indices `Z₁`, `Z₂` and Degree Assortativity `r` -/

section ZagrebAndAssortativity

variable {V : Type*} [Fintype V]

/-- The quadratic-mean vertex-degree index `Z₁(G) = √(M₁(G) / |V|)` of a finite simple graph. -/
noncomputable def zagrebIndexZ1 (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  Real.sqrt (G.firstZagrebIndex / Fintype.card V)

theorem zagrebIndexZ1_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    zagrebIndexZ1 G = Real.sqrt (G.firstZagrebIndex / Fintype.card V) := rfl

theorem zagrebIndexZ1_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ zagrebIndexZ1 G :=
  Real.sqrt_nonneg _

@[simp]
theorem zagrebIndexZ1_isEmpty [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    zagrebIndexZ1 G = 0 := by simp [zagrebIndexZ1_def]

@[simp]
theorem zagrebIndexZ1_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    zagrebIndexZ1 (⊥ : SimpleGraph V) = 0 := by
  rw [zagrebIndexZ1_def]
  have h0 : (⊥ : SimpleGraph V).firstZagrebIndex = 0 := by
    convert firstZagrebIndex_bot (V := V)
  rw [h0, zero_div, Real.sqrt_zero]

/-- `zagrebIndexZ1` coincides identically with `SimpleGraph.quadMeanDegree`, the quadratic average
of the vertex degrees over `V`. -/
theorem zagrebIndexZ1_eq_quadMeanDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    zagrebIndexZ1 G = G.quadMeanDegree := by
  rw [zagrebIndexZ1_def, quadMeanDegree_def, G.firstZagrebIndex_eq_sum_degree_sq]

/-- Graph isomorphisms preserve `zagrebIndexZ1`. -/
theorem Iso.zagrebIndexZ1_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    zagrebIndexZ1 G = zagrebIndexZ1 H := by
  rw [zagrebIndexZ1_eq_quadMeanDegree, zagrebIndexZ1_eq_quadMeanDegree, e.quadMeanDegree_eq]

/-- Hofmeister's spectral lower bound in terms of `Z₁`: `Z₁(G) ≤ ρ(G)`. -/
theorem zagrebIndexZ1_le_adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] :
    zagrebIndexZ1 G ≤ G.adjSpectralRadius :=
  zagrebIndexZ1_eq_quadMeanDegree G ▸ G.quadMeanDegree_le_adjSpectralRadius

/-- Regular graphs achieve equality `ρ(G) = Z₁(G)`. -/
theorem IsRegular.adjSpectralRadius_eq_zagrebIndexZ1 {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsRegular) : G.adjSpectralRadius = zagrebIndexZ1 G :=
  h.adjSpectralRadius_eq_quadMeanDegree.trans (zagrebIndexZ1_eq_quadMeanDegree G).symm

/-- For connected graphs, equality `ρ(G) = Z₁(G)` holds iff `G` is regular or semi-regular
bipartite. -/
theorem Connected.adjSpectralRadius_eq_zagrebIndexZ1_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.adjSpectralRadius = zagrebIndexZ1 G ↔ G.IsRegular ∨ G.IsSemiRegularBipartite :=
  zagrebIndexZ1_eq_quadMeanDegree G ▸ hG.adjSpectralRadius_eq_quadMeanDegree_iff

/-- The second-Zagreb spectral approximation `Z₂(G) = √(M₂(G) / |E(G)|)` of a finite simple graph.
-/
noncomputable def zagrebIndexZ2 (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  Real.sqrt (G.secondZagrebIndex / G.edgeFinset.card)

theorem zagrebIndexZ2_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    zagrebIndexZ2 G = Real.sqrt (G.secondZagrebIndex / G.edgeFinset.card) := rfl

private lemma zagrebIndexZ2_congr (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) :
    @zagrebIndexZ2 V _ G d₁ = @zagrebIndexZ2 V _ G d₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

private lemma zagrebIndexZ2_eq_of_eq {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : G = H) : zagrebIndexZ2 G = zagrebIndexZ2 H := by
  subst h
  exact zagrebIndexZ2_congr G _ _

theorem zagrebIndexZ2_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ zagrebIndexZ2 G :=
  Real.sqrt_nonneg _

@[simp]
theorem zagrebIndexZ2_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    zagrebIndexZ2 (⊥ : SimpleGraph V) = 0 := by simp [zagrebIndexZ2_def]

theorem sq_zagrebIndexZ2 (G : SimpleGraph V) [DecidableRel G.Adj] :
    zagrebIndexZ2 G ^ 2 = G.secondZagrebIndex / G.edgeFinset.card :=
  Real.sq_sqrt (zagrebIndexZ2_helper_sq G)

private lemma zagrebIndexZ2_le_iff_secondZagrebIndex_le {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hm : 0 < G.edgeFinset.card)
    (hcard : G.edgeFinset.card = H.edgeFinset.card) :
    zagrebIndexZ2 G ≤ zagrebIndexZ2 H ↔ G.secondZagrebIndex ≤ H.secondZagrebIndex := by
  have hm_pos : (0 : ℝ) < G.edgeFinset.card := Nat.cast_pos.mpr hm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq := pow_le_pow_left₀ (zagrebIndexZ2_nonneg G) h 2
    rw [sq_zagrebIndexZ2, sq_zagrebIndexZ2, ← hcard] at hsq
    exact (div_le_div_iff_of_pos_right hm_pos).mp hsq
  · rw [zagrebIndexZ2_def, zagrebIndexZ2_def, ← hcard]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h hm_pos.le)

private lemma zagrebIndexZ2_lt_iff_secondZagrebIndex_lt {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hm : 0 < G.edgeFinset.card)
    (hcard : G.edgeFinset.card = H.edgeFinset.card) :
    zagrebIndexZ2 G < zagrebIndexZ2 H ↔ G.secondZagrebIndex < H.secondZagrebIndex := by
  have hm_pos : (0 : ℝ) < G.edgeFinset.card := Nat.cast_pos.mpr hm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq := pow_lt_pow_left₀ h (zagrebIndexZ2_nonneg G) (by norm_num : 2 ≠ 0)
    rw [sq_zagrebIndexZ2, sq_zagrebIndexZ2, ← hcard] at hsq
    exact (div_lt_div_iff_of_pos_right hm_pos).mp hsq
  · rw [zagrebIndexZ2_def, zagrebIndexZ2_def, ← hcard]
    exact Real.sqrt_lt_sqrt (zagrebIndexZ2_helper_sq G) (div_lt_div_of_pos_right h hm_pos)

/-- `Z₂(G)` is the quadratic average of `√(d_u d_v)` over the edges of `G`. -/
theorem zagrebIndexZ2_eq_sqrt_sum_edgeFinset_deg_prod (G : SimpleGraph V) [DecidableRel G.Adj] :
    zagrebIndexZ2 G =
      Real.sqrt ((∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ (Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ))) ^ 2,
            fun _ _ ↦ by dsimp; rw [mul_comm]⟩ e) / G.edgeFinset.card) := by
  rw [zagrebIndexZ2_def, secondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
  congr 2
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.lift_mk]
    exact (Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).symm

/-- Graph isomorphisms preserve `zagrebIndexZ2`. -/
theorem Iso.zagrebIndexZ2_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    zagrebIndexZ2 G = zagrebIndexZ2 H := by
  rw [zagrebIndexZ2_def, zagrebIndexZ2_def, e.secondZagrebIndex_eq, e.card_edgeFinset_eq]

/-- The **degree assortativity coefficient** `r(G)` of a finite simple graph, equal to the Pearson
correlation coefficient of endpoint degrees across edges:
`(M₂(G) - (1 / 2 * M₁(G)) ^ 2 / |E(G)|) / (1 / 2 * F(G) - (1 / 2 * M₁(G)) ^ 2 / |E(G)|)`. -/
noncomputable def degreeAssortativity (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (G.secondZagrebIndex - (1 / 2 * G.firstZagrebIndex) ^ 2 / G.edgeFinset.card) /
    (1 / 2 * G.forgottenIndex - (1 / 2 * G.firstZagrebIndex) ^ 2 / G.edgeFinset.card)

theorem degreeAssortativity_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeAssortativity G =
      (G.secondZagrebIndex - (1 / 2 * G.firstZagrebIndex) ^ 2 / G.edgeFinset.card) /
        (1 / 2 * G.forgottenIndex - (1 / 2 * G.firstZagrebIndex) ^ 2 / G.edgeFinset.card) := rfl

/-- Explicit vertex-degree moment expansion of `degreeAssortativity`:
`r = (M₂ - (∑ i, 1/2 * d_i^2)^2 / m) / (∑ i, 1/2 * d_i^3 - (∑ i, 1/2 * d_i^2)^2 / m)`. -/
theorem degreeAssortativity_eq_sum_degrees (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeAssortativity G =
      (G.secondZagrebIndex -
          (∑ v : V, (1 / 2 : ℝ) * (G.degree v : ℝ) ^ 2) ^ 2 / G.edgeFinset.card) /
        ((∑ v : V, (1 / 2 : ℝ) * (G.degree v : ℝ) ^ 3) -
          (∑ v : V, (1 / 2 : ℝ) * (G.degree v : ℝ) ^ 2) ^ 2 / G.edgeFinset.card) := by
  rw [degreeAssortativity_def, G.firstZagrebIndex_eq_sum_degree_sq,
    G.forgottenIndex_eq_sum_degree_cube, Finset.mul_sum, Finset.mul_sum]

/-- The assortativity denominator `1 / 2 * F(G) - (1 / 2 * M₁(G)) ^ 2 / |E(G)|` is always
nonnegative. -/
theorem zero_le_half_forgottenIndex_sub_sq_div (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ 1 / 2 * G.forgottenIndex - (1 / 2 * G.firstZagrebIndex) ^ 2 / G.edgeFinset.card := by
  rcases Nat.eq_zero_or_pos G.edgeFinset.card with hm | hm
  · have hdeg0 : ∀ v : V, G.degree v = 0 := fun v ↦ by
      have hsum : ∑ u : V, G.degree u = 0 := by rw [G.sum_degrees_eq_twice_card_edges, hm, mul_zero]
      exact Finset.sum_eq_zero_iff.mp hsum v (Finset.mem_univ v)
    simp [G.firstZagrebIndex_eq_sum_degree_sq, G.forgottenIndex_eq_sum_degree_cube, hm, hdeg0]
  · have hm_pos : (0 : ℝ) < G.edgeFinset.card := Nat.cast_pos.mpr hm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun u ↦ Real.sqrt (G.degree u : ℝ)) (fun u ↦ Real.sqrt (G.degree u : ℝ) * (G.degree u : ℝ))
    have hsq1 : (∑ u : V, Real.sqrt (G.degree u : ℝ) *
        (Real.sqrt (G.degree u : ℝ) * (G.degree u : ℝ))) = G.firstZagrebIndex := by
      rw [G.firstZagrebIndex_eq_sum_degree_sq]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), sq]
    have hsq2 : (∑ u : V, Real.sqrt (G.degree u : ℝ) ^ 2) = 2 * (G.edgeFinset.card : ℝ) := by
      have hcast : (∑ u : V, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      rw [← hcast]
      exact Finset.sum_congr rfl fun u _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    have hsq3 : (∑ u : V, (Real.sqrt (G.degree u : ℝ) * (G.degree u : ℝ)) ^ 2) =
        G.forgottenIndex := by
      rw [G.forgottenIndex_eq_sum_degree_cube]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    rw [hsq1, hsq2, hsq3] at hcs
    rw [sub_nonneg, div_le_iff₀ hm_pos]
    linarith

/-- The degree assortativity coefficient satisfies `r(G) ≤ 1`. -/
theorem degreeAssortativity_le_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeAssortativity G ≤ 1 := by
  have hden := zero_le_half_forgottenIndex_sub_sq_div G
  have hM2_le : G.secondZagrebIndex ≤ 1 / 2 * G.forgottenIndex := by
    rw [G.secondZagrebIndex_def, G.forgottenIndex_def, ← G.edgeDegreeSum_mul_left (1 / 2)]
    refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v _ ↦ ?_
    nlinarith [sq_nonneg ((G.degree u : ℝ) - (G.degree v : ℝ))]
  rw [degreeAssortativity_def]
  rcases hden.lt_or_eq with hpos | h0
  · exact (div_le_one hpos).mpr (by linarith)
  · rw [← h0, div_zero]
    exact zero_le_one

private lemma first_forgotten_card_eq_of_mem_degSeqGraphSet {n : ℕ} {D : Fin n → ℕ}
    {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G ∈ degSeqGraphSet D) (hH : H ∈ degSeqGraphSet D) :
    G.firstZagrebIndex = H.firstZagrebIndex ∧
      G.forgottenIndex = H.forgottenIndex ∧
      G.edgeFinset.card = H.edgeFinset.card := by
  have hdeg : ∀ v : Fin n, G.degree v = H.degree v := fun v ↦
    (degree_eq_of_mem_degSeqGraphSet hG v).trans (degree_eq_of_mem_degSeqGraphSet hH v).symm
  refine ⟨?_, ?_, card_edgeFinset_eq_of_mem_degSeqGraphSet hG hH⟩
  · simp [SimpleGraph.firstZagrebIndex_eq_sum_degree_sq, hdeg]
  · simp [SimpleGraph.forgottenIndex_eq_sum_degree_cube, hdeg]

/-- On any fixed graph with nonzero edge count and positive degree-moment variance denominator,
`degreeAssortativity` is an affine-linear function of `secondZagrebIndex` with positive slope. -/
theorem degreeAssortativity_eq_affine (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : (0 : ℝ) < G.edgeFinset.card)
    (hden : 0 < 1 / 2 * G.forgottenIndex - (1 / 2 * G.firstZagrebIndex) ^ 2 / G.edgeFinset.card) :
    let den := 1 / 2 * G.forgottenIndex - (1 / 2 * G.firstZagrebIndex) ^ 2 / G.edgeFinset.card
    let c := (1 / 2 * G.firstZagrebIndex) ^ 2 / G.edgeFinset.card
    0 < den⁻¹ ∧ degreeAssortativity G = den⁻¹ * G.secondZagrebIndex - c / den := by
  have hm_ne : (G.edgeFinset.card : ℝ) ≠ 0 := hm.ne'
  refine ⟨inv_pos.mpr hden, ?_⟩
  rw [degreeAssortativity_def]
  field_simp [hden.ne', hm_ne]

/-- Over a fixed degree sequence `D` with nonzero edge count and positive denominator, the
difference in `degreeAssortativity` between two graphs `G, H ∈ degSeqGraphSet D` is positively
proportional to `H.secondZagrebIndex - G.secondZagrebIndex`. -/
theorem degreeAssortativity_sub_eq_of_mem_degSeqGraphSet {n : ℕ} {D : Fin n → ℕ}
    {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G ∈ degSeqGraphSet D) (hH : H ∈ degSeqGraphSet D)
    (hm : (0 : ℝ) < G.edgeFinset.card)
    (hden : 0 < 1 / 2 * G.forgottenIndex - (1 / 2 * G.firstZagrebIndex) ^ 2 / G.edgeFinset.card) :
    degreeAssortativity H - degreeAssortativity G =
      (1 / 2 * G.forgottenIndex - (1 / 2 * G.firstZagrebIndex) ^ 2 / G.edgeFinset.card)⁻¹ *
        (H.secondZagrebIndex - G.secondZagrebIndex) := by
  obtain ⟨hM1, hF, hcard⟩ := first_forgotten_card_eq_of_mem_degSeqGraphSet hG hH
  rw [degreeAssortativity_def, degreeAssortativity_def, ← hM1, ← hF, ← hcard]
  have hden_ne :
      1 / 2 * G.forgottenIndex - (1 / 2 * G.firstZagrebIndex) ^ 2 / G.edgeFinset.card ≠ 0 :=
    hden.ne'
  have hm_ne : (G.edgeFinset.card : ℝ) ≠ 0 := hm.ne'
  field_simp [hden_ne, hm_ne]
  ring

/-- Over a fixed degree sequence `D` with nonzero edge count and positive denominator,
`degreeAssortativity` preserves and reflects the ordering of `secondZagrebIndex`. -/
theorem degreeAssortativity_le_iff_secondZagrebIndex_le {n : ℕ} {D : Fin n → ℕ}
    {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G ∈ degSeqGraphSet D) (hH : H ∈ degSeqGraphSet D)
    (hm : (0 : ℝ) < G.edgeFinset.card)
    (hden : 0 < 1 / 2 * G.forgottenIndex - (1 / 2 * G.firstZagrebIndex) ^ 2 / G.edgeFinset.card) :
    degreeAssortativity G ≤ degreeAssortativity H ↔
      G.secondZagrebIndex ≤ H.secondZagrebIndex := by
  have hdiff := degreeAssortativity_sub_eq_of_mem_degSeqGraphSet hG hH hm hden
  have hinv_pos :
      0 < (1 / 2 * G.forgottenIndex - (1 / 2 * G.firstZagrebIndex) ^ 2 / G.edgeFinset.card)⁻¹ :=
    inv_pos.mpr hden
  rw [← sub_nonneg, hdiff, mul_nonneg_iff_of_pos_left hinv_pos, sub_nonneg]

end ZagrebAndAssortativity

/-! ### 3. Connectedness and Acyclicity of `G(D)` -/

section ConnectedAndAcyclic

variable {n : ℕ}

private lemma intCast_weightedIndexSum_adjMatrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((weightedIndexSum (G.adjMatrix ℕ) : ℕ) : ℤ) =
      (fun r : Fin n ↦ (r.1 : ℤ) + 1) ⬝ᵥ
        (G.adjMatrix ℤ *ᵥ fun r : Fin n ↦ (r.1 : ℤ) + 1) := by
  rw [weightedIndexSum_def]
  push_cast
  simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs <;> simp

/-- Exact variation formula for `weightedIndexSum (G.adjMatrix ℕ)` under a positive graph switch
`(i, j, k, l)` (`i < j`, `k < l`): it strictly increases by `2 * (j - i) * (l - k)`. -/
theorem weightedIndexSum_twoSwitch (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {i j k l : Fin n} (hij : i < j) (hkl : k < l) (hcan : G.CanTwoSwitch i j k l)
    [DecidableRel (G.twoSwitch i j k l).Adj] :
    weightedIndexSum ((G.twoSwitch i j k l).adjMatrix ℕ) =
      weightedIndexSum (G.adjMatrix ℕ) + 2 * (j.1 - i.1) * (l.1 - k.1) := by
  refine Int.ofNat_inj.mp ?_
  let u : Fin n → ℤ := fun r ↦ (r.1 : ℤ) + 1
  have hdot := G.dotProduct_adjMatrix_twoSwitch_mulVec_sub (R := ℤ) hcan u
  rw [← intCast_weightedIndexSum_adjMatrix G,
    ← intCast_weightedIndexSum_adjMatrix (G.twoSwitch i j k l)] at hdot
  have hdiff : (u i - u j) * (u k - u l) =
      ((j.1 - i.1 : ℕ) : ℤ) * ((l.1 - k.1 : ℕ) : ℤ) := by
    simp only [u, Nat.cast_sub (le_of_lt hij), Nat.cast_sub (le_of_lt hkl)]
    ring
  push_cast
  linarith [hdot, hdiff]

/-- Every positive graph switch strictly increases `weightedIndexSum (G.adjMatrix ℕ)`. -/
theorem PosGraphSwitchStep.weightedIndexSum_lt {G G' : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (h : PosGraphSwitchStep G G') :
    weightedIndexSum (G.adjMatrix ℕ) < weightedIndexSum (G'.adjMatrix ℕ) := by
  rcases h with ⟨i, j, k, l, hij, hkl, hcan, rfl⟩
  rw [weightedIndexSum_twoSwitch G hij hkl hcan]
  exact Nat.lt_add_of_pos_right
    (Nat.mul_pos (Nat.mul_pos zero_lt_two (Nat.sub_pos_of_lt hij)) (Nat.sub_pos_of_lt hkl))

/-- `PosGraphSwitchStep` has no positive-length directed cycles. -/
theorem PosGraphSwitchStep.irrefl_transGen (G : SimpleGraph (Fin n)) :
    ¬ TransGen (PosGraphSwitchStep (n := n)) G G := by
  classical
  intro hcycle
  have hlt : ∀ {X Y : SimpleGraph (Fin n)}, TransGen PosGraphSwitchStep X Y →
      weightedIndexSum (X.adjMatrix ℕ) < weightedIndexSum (Y.adjMatrix ℕ) := by
    intro X Y hXY
    induction hXY with
    | single hstep => exact hstep.weightedIndexSum_lt
    | tail _ hstep ih => exact ih.trans hstep.weightedIndexSum_lt
  exact lt_irrefl _ (hlt hcycle)

/-- The oriented switching digraph `orientedDegSeqDigraph D` is always acyclic. -/
theorem isAcyclic_orientedDegSeqDigraph (D : Fin n → ℕ) :
    (orientedDegSeqDigraph D).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  exact fun G hcycle ↦ PosGraphSwitchStep.irrefl_transGen G.1
    (transGen_orientedDegSeqDigraph_adj_iff.mp hcycle)

/-- Adjacency in the underlying undirected graph `(orientedDegSeqDigraph D).toSimpleGraphInclusive`
coincides with two-switch adjacency `AdjTwoSwitch`. -/
@[grind =]
theorem toSimpleGraphInclusive_orientedDegSeqDigraph_adj (D : Fin n → ℕ)
    (G H : degSeqGraphSet D) :
    (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H ↔ AdjTwoSwitch G.1 H.1 := by
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, orientedDegSeqDigraph_adj,
    orientedDegSeqDigraph_adj, ← adjTwoSwitch_iff_posGraphSwitchStep]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  exact AdjTwoSwitch.irrefl h

/-- The underlying undirected graph of `orientedDegSeqDigraph D` is always preconnected (by Berge's
two-switch connectedness theorem). -/
theorem preconnected_orientedDegSeqDigraph (D : Fin n → ℕ) :
    (orientedDegSeqDigraph D).toSimpleGraphInclusive.Preconnected := by
  intro G H
  have hlift : ∀ {X Y : SimpleGraph (Fin n)}, ReflTransGen AdjTwoSwitch X Y →
      ∀ (hX : X ∈ degSeqGraphSet D) (hY : Y ∈ degSeqGraphSet D),
        (orientedDegSeqDigraph D).toSimpleGraphInclusive.Reachable ⟨X, hX⟩ ⟨Y, hY⟩ := by
    intro X Y hXY
    induction hXY with
    | refl => intro hX _; exact .refl _
    | @tail U V hUV hstep ih =>
      intro hX hV
      have hU : U ∈ degSeqGraphSet D := reflTransGen_adjTwoSwitch_mem_degSeqGraphSet hX hUV
      exact (ih hX hU).trans (SimpleGraph.Adj.reachable
        ((toSimpleGraphInclusive_orientedDegSeqDigraph_adj D ⟨U, hU⟩ ⟨V, hV⟩).mpr hstep))
  have hdeg : ∀ v, (G.1.neighborSet v).ncard = (H.1.neighborSet v).ncard :=
    fun v ↦ (G.2 v).trans (H.2 v).symm
  exact hlift (reflTransGen_adjTwoSwitch_of_ncard_neighborSet_eq hdeg) G.2 H.2

/-- When `degSeqGraphSet D` is nonempty, the underlying undirected interchange graph of
`orientedDegSeqDigraph D` is connected. -/
theorem connected_orientedDegSeqDigraph {D : Fin n → ℕ} (hD : (degSeqGraphSet D).Nonempty) :
    (orientedDegSeqDigraph D).toSimpleGraphInclusive.Connected :=
  { preconnected := preconnected_orientedDegSeqDigraph D, nonempty := hD.to_subtype }

/-- When `degSeqGraphSet D` is nonempty, `orientedDegSeqDigraph D` is both connected (as an
undirected interchange graph) and acyclic as a directed graph. -/
theorem connected_and_isAcyclic_orientedDegSeqDigraph {D : Fin n → ℕ}
    (hD : (degSeqGraphSet D).Nonempty) :
    (orientedDegSeqDigraph D).toSimpleGraphInclusive.Connected ∧
      (orientedDegSeqDigraph D).IsAcyclic :=
  ⟨connected_orientedDegSeqDigraph hD, isAcyclic_orientedDegSeqDigraph D⟩

/-- Every nonempty `degSeqGraphSet D` admits at least one source in `orientedDegSeqDigraph D`. -/
theorem exists_isSource_orientedDegSeqDigraph {D : Fin n → ℕ}
    (hD : (degSeqGraphSet D).Nonempty) :
    ∃ G : degSeqGraphSet D, (orientedDegSeqDigraph D).IsSource G := by
  have : Nonempty (degSeqGraphSet D) := hD.to_subtype
  exact (isAcyclic_orientedDegSeqDigraph D).exists_isSource

/-- Every nonempty `degSeqGraphSet D` admits at least one sink in `orientedDegSeqDigraph D`. -/
theorem exists_isSink_orientedDegSeqDigraph {D : Fin n → ℕ}
    (hD : (degSeqGraphSet D).Nonempty) :
    ∃ G : degSeqGraphSet D, (orientedDegSeqDigraph D).IsSink G := by
  have : Nonempty (degSeqGraphSet D) := hD.to_subtype
  exact (isAcyclic_orientedDegSeqDigraph D).exists_isSink

private lemma exists_isSink_reflTransGen_of_isAcyclic_degSeq {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) (v : V) : ∃ s : V, D.IsSink s ∧ ReflTransGen D.Adj v s := by
  have : IsTrans V (flip (TransGen D.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (TransGen D.Adj)) := ⟨hD⟩
  obtain ⟨s, hvs, hmin⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl (flip (TransGen D.Adj))).has_min
      {w | ReflTransGen D.Adj v w} ⟨v, .refl⟩
  exact ⟨s, fun w hsw ↦ hmin w (hvs.tail hsw) (.single hsw), hvs⟩

/-- Every graph `G` in `orientedDegSeqDigraph D` can reach a sink via positive switches. -/
theorem exists_isSink_reflTransGen_orientedDegSeqDigraph {D : Fin n → ℕ} (G : degSeqGraphSet D) :
    ∃ S : degSeqGraphSet D,
      (orientedDegSeqDigraph D).IsSink S ∧ ReflTransGen (orientedDegSeqDigraph D).Adj G S :=
  exists_isSink_reflTransGen_of_isAcyclic_degSeq (isAcyclic_orientedDegSeqDigraph D) G

/-- Every graph `G` in `orientedDegSeqDigraph D` is reachable from a source via positive switches.
-/
theorem exists_isSource_reflTransGen_orientedDegSeqDigraph {D : Fin n → ℕ} (G : degSeqGraphSet D) :
    ∃ S : degSeqGraphSet D,
      (orientedDegSeqDigraph D).IsSource S ∧ ReflTransGen (orientedDegSeqDigraph D).Adj S G := by
  obtain ⟨S, hS, hGS⟩ :=
    exists_isSink_reflTransGen_of_isAcyclic_degSeq (isAcyclic_orientedDegSeqDigraph D).reverse G
  exact ⟨S, Digraph.isSink_reverse_iff.mp hS, Digraph.reflTransGen_reverse_iff.mp hGS⟩

end ConnectedAndAcyclic

/-! ### 4. Second Zagreb Index Variation, Monotonicity, and Source/Sink Extremality -/

section SecondZagrebAndCorollary4

/-- **Two-switch variation of the second Zagreb index**:
`M₂(G.twoSwitch i j k l) - M₂(G) = (d_i - d_j)(d_k - d_l)`. -/
theorem secondZagrebIndex_twoSwitch_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {i j k l : V} (h : G.CanTwoSwitch i j k l)
    [DecidableRel (G.twoSwitch i j k l).Adj] :
    (G.twoSwitch i j k l).secondZagrebIndex - G.secondZagrebIndex =
      ((G.degree i : ℝ) - (G.degree j : ℝ)) * ((G.degree k : ℝ) - (G.degree l : ℝ)) := by
  rw [SimpleGraph.secondZagrebIndex_def, SimpleGraph.secondZagrebIndex_def,
    SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeDegreeSum_def,
    SimpleGraph.edgeWeightSum_def, SimpleGraph.edgeWeightSum_def]
  exact G.sum_edgeFinset_mul_degree_twoSwitch_sub h

/-- Exact `M₂` variation along a positive graph switch `(i, j, k, l)` inside `degSeqGraphSet D`.
-/
theorem secondZagrebIndex_sub_of_posGraphSwitchStep {n : ℕ} {D : Fin n → ℕ}
    {G G' : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hG : G ∈ degSeqGraphSet D) {i j k l : Fin n} (hcan : G.CanTwoSwitch i j k l)
    (hEq : G' = G.twoSwitch i j k l) :
    G'.secondZagrebIndex - G.secondZagrebIndex =
      ((D i : ℝ) - (D j : ℝ)) * ((D k : ℝ) - (D l : ℝ)) := by
  classical
  have hsub := secondZagrebIndex_twoSwitch_sub G hcan
  rw [degree_eq_of_mem_degSeqGraphSet hG i, degree_eq_of_mem_degSeqGraphSet hG j,
    degree_eq_of_mem_degSeqGraphSet hG k, degree_eq_of_mem_degSeqGraphSet hG l] at hsub
  subst hEq
  rw [secondZagrebIndex_congr (G.twoSwitch i j k l) _ _, hsub]

private lemma secondZagrebIndex_le_of_posGraphSwitchStep {n : ℕ} {D : Fin n → ℕ}
    (hD : Antitone D) {G G' : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hG : G ∈ degSeqGraphSet D) (hstep : PosGraphSwitchStep G G') :
    G.secondZagrebIndex ≤ G'.secondZagrebIndex := by
  rcases hstep with ⟨i, j, k, l, hij, hkl, hcan, hEq⟩
  have hsub := secondZagrebIndex_sub_of_posGraphSwitchStep hG hcan hEq
  have hij_le : (D j : ℝ) ≤ D i := Nat.cast_le.mpr (hD (le_of_lt hij))
  have hkl_le : (D l : ℝ) ≤ D k := Nat.cast_le.mpr (hD (le_of_lt hkl))
  have hprod : 0 ≤ ((D i : ℝ) - (D j : ℝ)) * ((D k : ℝ) - (D l : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr hij_le) (sub_nonneg.mpr hkl_le)
  linarith

private lemma two_le_card_edgeFinset_of_canTwoSwitch {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {i j k l : V} (h : G.CanTwoSwitch i j k l) :
    2 ≤ G.edgeFinset.card := by
  classical
  rcases h with ⟨hij, hik, _, _, _, _, hil_adj, hjk_adj, _, _⟩
  have hne : s(i, l) ≠ s(j, k) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hij h1
    · exact hik h1
  have hsub : ({s(i, l), s(j, k)} : Finset (Sym2 V)) ⊆ G.edgeFinset := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact G.mem_edgeFinset.mpr hil_adj
    · exact G.mem_edgeFinset.mpr hjk_adj
  calc
    2 = ({s(i, l), s(j, k)} : Finset (Sym2 V)).card := (Finset.card_pair hne).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card hsub

/-- **Monotonicity of `M₂` along positive switches**: when `D` is nonincreasing (`Antitone D`),
`M₂` is nondecreasing along every arc of `orientedDegSeqDigraph D`. -/
theorem secondZagrebIndex_le_of_orientedDegSeqDigraph_adj {n : ℕ} {D : Fin n → ℕ}
    (hD : Antitone D) {G G' : degSeqGraphSet D} [DecidableRel G.1.Adj] [DecidableRel G'.1.Adj]
    (h : (orientedDegSeqDigraph D).Adj G G') :
    G.1.secondZagrebIndex ≤ G'.1.secondZagrebIndex :=
  secondZagrebIndex_le_of_posGraphSwitchStep hD G.2 h

/-- **Monotonicity of `Z₂` along positive switches**: when `D` is nonincreasing (`Antitone D`),
`Z₂` is nondecreasing along every arc of `orientedDegSeqDigraph D`. -/
theorem zagrebIndexZ2_le_of_orientedDegSeqDigraph_adj {n : ℕ} {D : Fin n → ℕ}
    (hD : Antitone D) {G G' : degSeqGraphSet D} [DecidableRel G.1.Adj] [DecidableRel G'.1.Adj]
    (h : (orientedDegSeqDigraph D).Adj G G') :
    zagrebIndexZ2 G.1 ≤ zagrebIndexZ2 G'.1 := by
  have hM2 := secondZagrebIndex_le_of_orientedDegSeqDigraph_adj hD h
  have hcard : G'.1.edgeFinset.card = G.1.edgeFinset.card :=
    card_edgeFinset_eq_of_mem_degSeqGraphSet G'.2 G.2
  rw [zagrebIndexZ2_def, zagrebIndexZ2_def, hcard]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hM2 (Nat.cast_nonneg _))

/-- Equality criterion for `M₂` under a two-switch: `M₂(G.twoSwitch i j k l) = M₂(G)` if and
only if `D i = D j` or `D k = D l`. -/
theorem secondZagrebIndex_twoSwitch_eq_iff {n : ℕ} {D : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G ∈ degSeqGraphSet D) {i j k l : Fin n}
    (hcan : G.CanTwoSwitch i j k l) [DecidableRel (G.twoSwitch i j k l).Adj] :
    (G.twoSwitch i j k l).secondZagrebIndex = G.secondZagrebIndex ↔ D i = D j ∨ D k = D l := by
  have hsub := secondZagrebIndex_sub_of_posGraphSwitchStep hG hcan rfl
  rw [← sub_eq_zero, hsub, mul_eq_zero, sub_eq_zero, sub_eq_zero, Nat.cast_inj, Nat.cast_inj]

/-- Equality criterion for `Z₂` under a two-switch: `Z₂(G.twoSwitch i j k l) = Z₂(G)` if and
only if `D i = D j` or `D k = D l`. -/
theorem zagrebIndexZ2_twoSwitch_eq_iff {n : ℕ} {D : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G ∈ degSeqGraphSet D) {i j k l : Fin n}
    (hcan : G.CanTwoSwitch i j k l) [DecidableRel (G.twoSwitch i j k l).Adj] :
    zagrebIndexZ2 (G.twoSwitch i j k l) = zagrebIndexZ2 G ↔ D i = D j ∨ D k = D l := by
  have hm_pos : (0 : ℝ) < G.edgeFinset.card :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (two_le_card_edgeFinset_of_canTwoSwitch hcan))
  have hcard : (G.twoSwitch i j k l).edgeFinset.card = G.edgeFinset.card :=
    G.card_edgeFinset_twoSwitch hcan
  rw [← secondZagrebIndex_twoSwitch_eq_iff hG hcan, zagrebIndexZ2_def, zagrebIndexZ2_def, hcard]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq : ((G.twoSwitch i j k l).secondZagrebIndex / G.edgeFinset.card) =
      G.secondZagrebIndex / G.edgeFinset.card := by
    have h1 := Real.sqrt_inj (zagrebIndexZ2_helper_sq (G.twoSwitch i j k l))
      (zagrebIndexZ2_helper_sq G)
    rw [hcard] at h1
    exact h1.mp h
  exact (div_left_inj₀ hm_pos.ne').mp hsq

/-- Along any arc `(orientedDegSeqDigraph D).Adj G G'`, `M₂` is constant iff every positive-switch
witness `(i, j, k, l)` satisfies `D i = D j ∨ D k = D l`. -/
theorem secondZagrebIndex_eq_iff_of_orientedDegSeqDigraph_adj {n : ℕ} {D : Fin n → ℕ}
    (G G' : degSeqGraphSet D) [DecidableRel G.1.Adj] [DecidableRel G'.1.Adj]
    (h : (orientedDegSeqDigraph D).Adj G G') :
    G'.1.secondZagrebIndex = G.1.secondZagrebIndex ↔
      ∀ {i j k l}, i < j → k < l → G.1.CanTwoSwitch i j k l → G'.1 = G.1.twoSwitch i j k l →
        D i = D j ∨ D k = D l := by
  classical
  refine ⟨fun heq i j k l _ _ hcan hG' ↦ ?_, fun hall ↦ ?_⟩
  · have hM2 : (G.1.twoSwitch i j k l).secondZagrebIndex = G.1.secondZagrebIndex :=
      (secondZagrebIndex_eq_of_eq hG').symm.trans heq
    exact (secondZagrebIndex_twoSwitch_eq_iff G.2 hcan).mp hM2
  · rcases h with ⟨i, j, k, l, hij, hkl, hcan, hG'⟩
    have hM2 := (secondZagrebIndex_twoSwitch_eq_iff G.2 hcan).mpr (hall hij hkl hcan hG')
    exact (secondZagrebIndex_eq_of_eq hG').trans hM2

/-- Along any arc `(orientedDegSeqDigraph D).Adj G G'`, `Z₂` is constant iff every positive-switch
witness `(i, j, k, l)` satisfies `D i = D j ∨ D k = D l`. -/
theorem zagrebIndexZ2_eq_iff_of_orientedDegSeqDigraph_adj {n : ℕ} {D : Fin n → ℕ}
    (G G' : degSeqGraphSet D) [DecidableRel G.1.Adj] [DecidableRel G'.1.Adj]
    (h : (orientedDegSeqDigraph D).Adj G G') :
    zagrebIndexZ2 G'.1 = zagrebIndexZ2 G.1 ↔
      ∀ {i j k l}, i < j → k < l → G.1.CanTwoSwitch i j k l → G'.1 = G.1.twoSwitch i j k l →
        D i = D j ∨ D k = D l := by
  classical
  refine ⟨fun heq i j k l _ _ hcan hG' ↦ ?_, fun hall ↦ ?_⟩
  · have hZ2 : zagrebIndexZ2 (G.1.twoSwitch i j k l) = zagrebIndexZ2 G.1 :=
      (zagrebIndexZ2_eq_of_eq hG').symm.trans heq
    exact (zagrebIndexZ2_twoSwitch_eq_iff G.2 hcan).mp hZ2
  · rcases h with ⟨i, j, k, l, hij, hkl, hcan, hG'⟩
    have hZ2 := (zagrebIndexZ2_twoSwitch_eq_iff G.2 hcan).mpr (hall hij hkl hcan hG')
    exact (zagrebIndexZ2_eq_of_eq hG').trans hZ2

/-- **Forward source extremality for `M₂`**: when `D` is antitone, every source of
`orientedDegSeqDigraph D` is a local minimum of `M₂` in the undirected interchange graph. -/
theorem secondZagrebIndex_le_of_isSource_orientedDegSeqDigraph {n : ℕ} {D : Fin n → ℕ}
    (hD : Antitone D) {G : degSeqGraphSet D} (hsrc : (orientedDegSeqDigraph D).IsSource G)
    {H : degSeqGraphSet D} [DecidableRel G.1.Adj] [DecidableRel H.1.Adj]
    (hadj : (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H) :
    G.1.secondZagrebIndex ≤ H.1.secondZagrebIndex := by
  rw [toSimpleGraphInclusive_orientedDegSeqDigraph_adj, adjTwoSwitch_iff_posGraphSwitchStep] at hadj
  rcases hadj with hGH | hHG
  · exact secondZagrebIndex_le_of_orientedDegSeqDigraph_adj hD hGH
  · exact (hsrc H hHG).elim

/-- **Forward source extremality for `Z₂`**: when `D` is antitone, every source of
`orientedDegSeqDigraph D` is a local minimum of `Z₂` in the undirected interchange graph. -/
theorem zagrebIndexZ2_le_of_isSource_orientedDegSeqDigraph {n : ℕ} {D : Fin n → ℕ}
    (hD : Antitone D) {G : degSeqGraphSet D} (hsrc : (orientedDegSeqDigraph D).IsSource G)
    {H : degSeqGraphSet D} [DecidableRel G.1.Adj] [DecidableRel H.1.Adj]
    (hadj : (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H) :
    zagrebIndexZ2 G.1 ≤ zagrebIndexZ2 H.1 := by
  rw [toSimpleGraphInclusive_orientedDegSeqDigraph_adj, adjTwoSwitch_iff_posGraphSwitchStep] at hadj
  rcases hadj with hGH | hHG
  · exact zagrebIndexZ2_le_of_orientedDegSeqDigraph_adj hD hGH
  · exact (hsrc H hHG).elim

/-- **Forward sink extremality for `M₂`**: when `D` is antitone, every sink of
`orientedDegSeqDigraph D` is a local maximum of `M₂` in the undirected interchange graph. -/
theorem secondZagrebIndex_le_of_isSink_orientedDegSeqDigraph {n : ℕ} {D : Fin n → ℕ}
    (hD : Antitone D) {G : degSeqGraphSet D} (hsnk : (orientedDegSeqDigraph D).IsSink G)
    {H : degSeqGraphSet D} [DecidableRel G.1.Adj] [DecidableRel H.1.Adj]
    (hadj : (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H) :
    H.1.secondZagrebIndex ≤ G.1.secondZagrebIndex := by
  rw [toSimpleGraphInclusive_orientedDegSeqDigraph_adj, adjTwoSwitch_iff_posGraphSwitchStep] at hadj
  rcases hadj with hGH | hHG
  · exact (hsnk H hGH).elim
  · exact secondZagrebIndex_le_of_orientedDegSeqDigraph_adj hD hHG

/-- **Forward sink extremality for `Z₂`**: when `D` is antitone, every sink of
`orientedDegSeqDigraph D` is a local maximum of `Z₂` in the undirected interchange graph. -/
theorem zagrebIndexZ2_le_of_isSink_orientedDegSeqDigraph {n : ℕ} {D : Fin n → ℕ}
    (hD : Antitone D) {G : degSeqGraphSet D} (hsnk : (orientedDegSeqDigraph D).IsSink G)
    {H : degSeqGraphSet D} [DecidableRel G.1.Adj] [DecidableRel H.1.Adj]
    (hadj : (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H) :
    zagrebIndexZ2 H.1 ≤ zagrebIndexZ2 G.1 := by
  rw [toSimpleGraphInclusive_orientedDegSeqDigraph_adj, adjTwoSwitch_iff_posGraphSwitchStep] at hadj
  rcases hadj with hGH | hHG
  · exact (hsnk H hGH).elim
  · exact zagrebIndexZ2_le_of_orientedDegSeqDigraph_adj hD hHG

/-- **Counterexample to the naive local-extremum converse**: on `Fin 4` with the antitone degree
sequence `D = ![1, 1, 1, 1]`, the matching `G₁ = {0-2, 1-3}` is both a local minimum and a local
maximum of `M₂` and `Z₂` across all of `degSeqGraphSet D`, yet is neither a source (`G₀ → G₁`) nor
a sink (`G₁ → G₂`) of `orientedDegSeqDigraph D`. -/
theorem cor4_converse_false :
    ∃ (D : Fin 4 → ℕ) (G : degSeqGraphSet D), Antitone D ∧
      (∀ (H : degSeqGraphSet D) (dG : DecidableRel G.1.Adj) (dH : DecidableRel H.1.Adj),
        (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H →
          @secondZagrebIndex _ _ G.1 dG ≤ @secondZagrebIndex _ _ H.1 dH ∧
            @secondZagrebIndex _ _ H.1 dH ≤ @secondZagrebIndex _ _ G.1 dG ∧
            @zagrebIndexZ2 _ _ G.1 dG ≤ @zagrebIndexZ2 _ _ H.1 dH ∧
            @zagrebIndexZ2 _ _ H.1 dH ≤ @zagrebIndexZ2 _ _ G.1 dG) ∧
      ¬ (orientedDegSeqDigraph D).IsSource G ∧ ¬ (orientedDegSeqDigraph D).IsSink G := by
  classical
  let D : Fin 4 → ℕ := ![1, 1, 1, 1]
  let G₀ : SimpleGraph (Fin 4) := fromEdgeSet {s((0 : Fin 4), 3), s(1, 2)}
  let G₁ : SimpleGraph (Fin 4) := fromEdgeSet {s((0 : Fin 4), 2), s(1, 3)}
  let G₂ : SimpleGraph (Fin 4) := fromEdgeSet {s((0 : Fin 4), 1), s(2, 3)}
  have hD : Antitone D := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [D]
  have hG₀ : G₀ ∈ degSeqGraphSet D := by
    rw [mem_degSeqGraphSet_iff_degree]; intro v; fin_cases v <;> decide
  have hG₁ : G₁ ∈ degSeqGraphSet D := by
    rw [mem_degSeqGraphSet_iff_degree]; intro v; fin_cases v <;> decide
  have hG₂ : G₂ ∈ degSeqGraphSet D := by
    rw [mem_degSeqGraphSet_iff_degree]; intro v; fin_cases v <;> decide
  have h01_can : G₀.CanTwoSwitch 0 1 2 3 := by decide
  have h01_eq : G₁ = G₀.twoSwitch 0 1 2 3 := by
    ext u v
    rw [twoSwitch_adj]
    fin_cases u <;> fin_cases v <;> decide
  have h12_can : G₁.CanTwoSwitch 0 3 1 2 := by decide
  have h12_eq : G₂ = G₁.twoSwitch 0 3 1 2 := by
    ext u v
    rw [twoSwitch_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hM2_const : ∀ (H : SimpleGraph (Fin 4)) [DecidableRel H.Adj], H ∈ degSeqGraphSet D →
      H.secondZagrebIndex = 2 := by
    intro H _ hH
    have hdeg1 : ∀ v : Fin 4, H.degree v = 1 := fun v ↦
      (degree_eq_of_mem_degSeqGraphSet hH v).trans (by fin_cases v <;> rfl)
    have hcard : H.edgeFinset.card = 2 := by
      have h2 := twice_card_edgeFinset_eq_of_mem_degSeqGraphSet hH
      have hsum : ∑ v : Fin 4, D v = 4 := by decide
      omega
    rw [secondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
    have hsum_eq : ∑ e ∈ H.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (H.degree u : ℝ) * (H.degree v : ℝ), fun _ _ ↦ mul_comm _ _⟩ e =
        ∑ _e ∈ H.edgeFinset, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v => simp only [Sym2.lift_mk, hdeg1 u, hdeg1 v, Nat.cast_one, mul_one]
    rw [hsum_eq, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    norm_num
  have hZ2_const : ∀ (H : SimpleGraph (Fin 4)) [DecidableRel H.Adj], H ∈ degSeqGraphSet D →
      zagrebIndexZ2 H = 1 := by
    intro H _ hH
    have hcard : H.edgeFinset.card = 2 := by
      have h2 := twice_card_edgeFinset_eq_of_mem_degSeqGraphSet hH
      have hsum : ∑ v : Fin 4, D v = 4 := by decide
      omega
    rw [zagrebIndexZ2_def, hM2_const H hH, hcard]
    norm_num
  refine ⟨D, ⟨G₁, hG₁⟩, hD, ?_, ?_, ?_⟩
  · intro H dG dH _
    rw [hM2_const G₁ hG₁, hM2_const H.1 H.2, hZ2_const G₁ hG₁, hZ2_const H.1 H.2]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · intro hsrc
    exact hsrc ⟨G₀, hG₀⟩ ⟨0, 1, 2, 3, by decide, by decide, h01_can, h01_eq⟩
  · intro hsnk
    exact hsnk ⟨G₂, hG₂⟩ ⟨0, 3, 1, 2, by decide, by decide, h12_can, h12_eq⟩

private lemma zagrebIndexZ2_le_iff_of_degSeq_adj {n : ℕ} {D : Fin n → ℕ}
    {G H : degSeqGraphSet D} [DecidableRel G.1.Adj] [DecidableRel H.1.Adj]
    (hadj : (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H) :
    zagrebIndexZ2 G.1 ≤ zagrebIndexZ2 H.1 ↔ G.1.secondZagrebIndex ≤ H.1.secondZagrebIndex := by
  rw [toSimpleGraphInclusive_orientedDegSeqDigraph_adj] at hadj
  rcases hadj with ⟨i, j, k, l, hcan, _⟩
  exact zagrebIndexZ2_le_iff_secondZagrebIndex_le
    (lt_of_lt_of_le (by omega) (two_le_card_edgeFinset_of_canTwoSwitch hcan))
    (card_edgeFinset_eq_of_mem_degSeqGraphSet G.2 H.2)

/-- Strict comparison of `Z₂` coincides with strict comparison of `M₂` along any edge of
`(orientedDegSeqDigraph D).toSimpleGraphInclusive`. -/
theorem zagrebIndexZ2_lt_iff_of_degSeq_adj {n : ℕ} {D : Fin n → ℕ}
    (G H : degSeqGraphSet D) [DecidableRel G.1.Adj] [DecidableRel H.1.Adj]
    (hadj : (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H) :
    zagrebIndexZ2 G.1 < zagrebIndexZ2 H.1 ↔ G.1.secondZagrebIndex < H.1.secondZagrebIndex := by
  rw [toSimpleGraphInclusive_orientedDegSeqDigraph_adj] at hadj
  rcases hadj with ⟨i, j, k, l, hcan, _⟩
  exact zagrebIndexZ2_lt_iff_secondZagrebIndex_lt
    (lt_of_lt_of_le (by omega) (two_le_card_edgeFinset_of_canTwoSwitch hcan))
    (card_edgeFinset_eq_of_mem_degSeqGraphSet G.2 H.2)

/-- **Strict local minimum of `M₂` implies source**: when `D` is antitone, every strict local
minimum of `M₂` in `(orientedDegSeqDigraph D).toSimpleGraphInclusive` is a source of
`orientedDegSeqDigraph D`. -/
theorem isSource_of_strict_local_min_secondZagrebIndex {n : ℕ} {D : Fin n → ℕ} (hD : Antitone D)
    {G : degSeqGraphSet D}
    (hmin : ∀ (H : degSeqGraphSet D) (dG : DecidableRel G.1.Adj) (dH : DecidableRel H.1.Adj),
      (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H →
        @secondZagrebIndex _ _ G.1 dG < @secondZagrebIndex _ _ H.1 dH) :
    (orientedDegSeqDigraph D).IsSource G := by
  classical
  intro H hHG
  have hadj : (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H :=
    (toSimpleGraphInclusive_orientedDegSeqDigraph_adj D G H).mpr
      (adjTwoSwitch_symm (PosGraphSwitchStep.adjTwoSwitch hHG))
  have hlt := hmin H (Classical.decRel G.1.Adj) (Classical.decRel H.1.Adj) hadj
  have hle := secondZagrebIndex_le_of_orientedDegSeqDigraph_adj hD hHG
  linarith

/-- **Strict local minimum of `Z₂` implies source**. -/
theorem isSource_of_strict_local_min_zagrebIndexZ2 {n : ℕ} {D : Fin n → ℕ} (hD : Antitone D)
    {G : degSeqGraphSet D}
    (hmin : ∀ (H : degSeqGraphSet D) (dG : DecidableRel G.1.Adj) (dH : DecidableRel H.1.Adj),
      (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H →
        @zagrebIndexZ2 _ _ G.1 dG < @zagrebIndexZ2 _ _ H.1 dH) :
    (orientedDegSeqDigraph D).IsSource G :=
  isSource_of_strict_local_min_secondZagrebIndex hD fun H dG dH hadj ↦
    (@zagrebIndexZ2_lt_iff_of_degSeq_adj n D G H dG dH hadj).mp (hmin H dG dH hadj)

/-- **Strict local maximum of `M₂` implies sink**: when `D` is antitone, every strict local
maximum of `M₂` in `(orientedDegSeqDigraph D).toSimpleGraphInclusive` is a sink of
`orientedDegSeqDigraph D`. -/
theorem isSink_of_strict_local_max_secondZagrebIndex {n : ℕ} {D : Fin n → ℕ} (hD : Antitone D)
    {G : degSeqGraphSet D}
    (hmax : ∀ (H : degSeqGraphSet D) (dG : DecidableRel G.1.Adj) (dH : DecidableRel H.1.Adj),
      (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H →
        @secondZagrebIndex _ _ H.1 dH < @secondZagrebIndex _ _ G.1 dG) :
    (orientedDegSeqDigraph D).IsSink G := by
  classical
  intro H hGH
  have hadj : (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H :=
    (toSimpleGraphInclusive_orientedDegSeqDigraph_adj D G H).mpr
      (PosGraphSwitchStep.adjTwoSwitch hGH)
  have hlt := hmax H (Classical.decRel G.1.Adj) (Classical.decRel H.1.Adj) hadj
  have hle := secondZagrebIndex_le_of_orientedDegSeqDigraph_adj hD hGH
  linarith

/-- **Strict local maximum of `Z₂` implies sink**. -/
theorem isSink_of_strict_local_max_zagrebIndexZ2 {n : ℕ} {D : Fin n → ℕ} (hD : Antitone D)
    {G : degSeqGraphSet D}
    (hmax : ∀ (H : degSeqGraphSet D) (dG : DecidableRel G.1.Adj) (dH : DecidableRel H.1.Adj),
      (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H →
        @zagrebIndexZ2 _ _ H.1 dH < @zagrebIndexZ2 _ _ G.1 dG) :
    (orientedDegSeqDigraph D).IsSink G :=
  isSink_of_strict_local_max_secondZagrebIndex hD fun H dG dH hadj ↦
    (@zagrebIndexZ2_lt_iff_of_degSeq_adj n D H G dH dG hadj.symm).mp (hmax H dG dH hadj)

/-- **Exact biconditional characterization of sources (`M₂` form)**: when `D` is antitone,
a graph `G` is a source of `orientedDegSeqDigraph D` if and only if `G` is a local minimum of `M₂`
and admits no incoming equal-degree positive switch. -/
theorem isSource_orientedDegSeqDigraph_iff_local_min_secondZagrebIndex {n : ℕ} {D : Fin n → ℕ}
    (hD : Antitone D) (G : degSeqGraphSet D) :
    (orientedDegSeqDigraph D).IsSource G ↔
      (∀ (H : degSeqGraphSet D) (dG : DecidableRel G.1.Adj) (dH : DecidableRel H.1.Adj),
        (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H →
          @secondZagrebIndex _ _ G.1 dG ≤ @secondZagrebIndex _ _ H.1 dH) ∧
      ¬ ∃ i j k l, i < j ∧ k < l ∧ G.1.CanTwoSwitch i j l k ∧ (D i = D j ∨ D k = D l) := by
  classical
  refine ⟨fun hsrc ↦ ⟨fun H dG dH hadj ↦
    secondZagrebIndex_le_of_isSource_orientedDegSeqDigraph hD hsrc hadj,
    fun ⟨i, j, k, l, hij, hkl, hcan, _⟩ ↦
      (isSource_orientedDegSeqDigraph_iff.mp hsrc) ⟨i, j, k, l, hij, hkl, hcan⟩⟩,
    fun ⟨hmin, hno_flat⟩ H hHG ↦ ?_⟩
  rcases hHG with ⟨i, j, k, l, hij, hkl, hcan, hEq⟩
  have hinv : G.1.CanTwoSwitch i j l k := hEq ▸ hcan.twoSwitch_inv
  have hne : D i ≠ D j ∧ D k ≠ D l := by
    by_contra hbad
    rw [not_and_or, not_not, not_not] at hbad
    exact hno_flat ⟨i, j, k, l, hij, hkl, hinv, hbad⟩
  have hij_lt : (D j : ℝ) < D i :=
    Nat.cast_lt.mpr (lt_of_le_of_ne (hD (le_of_lt hij)) hne.1.symm)
  have hkl_lt : (D l : ℝ) < D k :=
    Nat.cast_lt.mpr (lt_of_le_of_ne (hD (le_of_lt hkl)) hne.2.symm)
  have hsub := secondZagrebIndex_sub_of_posGraphSwitchStep H.2 hcan hEq
  have hpos : 0 < G.1.secondZagrebIndex - H.1.secondZagrebIndex :=
    hsub ▸ mul_pos (sub_pos.mpr hij_lt) (sub_pos.mpr hkl_lt)
  have hadj : (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H :=
    (toSimpleGraphInclusive_orientedDegSeqDigraph_adj D G H).mpr
      (adjTwoSwitch_symm ⟨i, j, k, l, hcan, hEq⟩)
  have hle := hmin H (Classical.decRel G.1.Adj) (Classical.decRel H.1.Adj) hadj
  linarith

/-- **Exact biconditional characterization of sinks (`M₂` form)**: when `D` is antitone,
a graph `G` is a sink of `orientedDegSeqDigraph D` if and only if `G` is a local maximum of `M₂`
and admits no outgoing equal-degree positive switch. -/
theorem isSink_orientedDegSeqDigraph_iff_local_max_secondZagrebIndex {n : ℕ} {D : Fin n → ℕ}
    (hD : Antitone D) (G : degSeqGraphSet D) :
    (orientedDegSeqDigraph D).IsSink G ↔
      (∀ (H : degSeqGraphSet D) (dG : DecidableRel G.1.Adj) (dH : DecidableRel H.1.Adj),
        (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H →
          @secondZagrebIndex _ _ H.1 dH ≤ @secondZagrebIndex _ _ G.1 dG) ∧
      ¬ ∃ i j k l, i < j ∧ k < l ∧ G.1.CanTwoSwitch i j k l ∧ (D i = D j ∨ D k = D l) := by
  classical
  refine ⟨fun hsnk ↦ ⟨fun H dG dH hadj ↦
    secondZagrebIndex_le_of_isSink_orientedDegSeqDigraph hD hsnk hadj,
    fun ⟨i, j, k, l, hij, hkl, hcan, _⟩ ↦
      (isSink_orientedDegSeqDigraph_iff.mp hsnk) ⟨i, j, k, l, hij, hkl, hcan⟩⟩,
    fun ⟨hmax, hno_flat⟩ H hGH ↦ ?_⟩
  rcases hGH with ⟨i, j, k, l, hij, hkl, hcan, hEq⟩
  have hne : D i ≠ D j ∧ D k ≠ D l := by
    by_contra hbad
    rw [not_and_or, not_not, not_not] at hbad
    exact hno_flat ⟨i, j, k, l, hij, hkl, hcan, hbad⟩
  have hij_lt : (D j : ℝ) < D i :=
    Nat.cast_lt.mpr (lt_of_le_of_ne (hD (le_of_lt hij)) hne.1.symm)
  have hkl_lt : (D l : ℝ) < D k :=
    Nat.cast_lt.mpr (lt_of_le_of_ne (hD (le_of_lt hkl)) hne.2.symm)
  have hsub := secondZagrebIndex_sub_of_posGraphSwitchStep G.2 hcan hEq
  have hpos : 0 < H.1.secondZagrebIndex - G.1.secondZagrebIndex :=
    hsub ▸ mul_pos (sub_pos.mpr hij_lt) (sub_pos.mpr hkl_lt)
  have hadj : (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H :=
    (toSimpleGraphInclusive_orientedDegSeqDigraph_adj D G H).mpr ⟨i, j, k, l, hcan, hEq⟩
  have hle := hmax H (Classical.decRel G.1.Adj) (Classical.decRel H.1.Adj) hadj
  linarith

/-- **Exact biconditional characterization of sources (`Z₂` form)**. -/
theorem isSource_orientedDegSeqDigraph_iff_local_min_zagrebIndexZ2 {n : ℕ} {D : Fin n → ℕ}
    (hD : Antitone D) (G : degSeqGraphSet D) :
    (orientedDegSeqDigraph D).IsSource G ↔
      (∀ (H : degSeqGraphSet D) (dG : DecidableRel G.1.Adj) (dH : DecidableRel H.1.Adj),
        (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H →
          @zagrebIndexZ2 _ _ G.1 dG ≤ @zagrebIndexZ2 _ _ H.1 dH) ∧
      ¬ ∃ i j k l, i < j ∧ k < l ∧ G.1.CanTwoSwitch i j l k ∧ (D i = D j ∨ D k = D l) := by
  rw [isSource_orientedDegSeqDigraph_iff_local_min_secondZagrebIndex hD G]
  exact and_congr_left' <| forall_congr' fun H ↦ forall_congr' fun dG ↦
    forall_congr' fun dH ↦ imp_congr_right fun hadj ↦
      (@zagrebIndexZ2_le_iff_of_degSeq_adj n D G H dG dH hadj).symm

/-- **Exact biconditional characterization of sinks (`Z₂` form)**. -/
theorem isSink_orientedDegSeqDigraph_iff_local_max_zagrebIndexZ2 {n : ℕ} {D : Fin n → ℕ}
    (hD : Antitone D) (G : degSeqGraphSet D) :
    (orientedDegSeqDigraph D).IsSink G ↔
      (∀ (H : degSeqGraphSet D) (dG : DecidableRel G.1.Adj) (dH : DecidableRel H.1.Adj),
        (orientedDegSeqDigraph D).toSimpleGraphInclusive.Adj G H →
          @zagrebIndexZ2 _ _ H.1 dH ≤ @zagrebIndexZ2 _ _ G.1 dG) ∧
      ¬ ∃ i j k l, i < j ∧ k < l ∧ G.1.CanTwoSwitch i j k l ∧ (D i = D j ∨ D k = D l) := by
  rw [isSink_orientedDegSeqDigraph_iff_local_max_secondZagrebIndex hD G]
  exact and_congr_left' <| forall_congr' fun H ↦ forall_congr' fun dG ↦
    forall_congr' fun dH ↦ imp_congr_right fun hadj ↦
      (@zagrebIndexZ2_le_iff_of_degSeq_adj n D H G dH dG hadj.symm).symm

end SecondZagrebAndCorollary4

/-! ### 5. Positive Two-Switch Sequences -/

section PositiveSwitchSequences

variable {n : ℕ}

/-- A finite sequence `sw` of positive graph two-switch coordinates transforming `G` into `G'`. -/
inductive IsPosSwitchSeq :
    SimpleGraph (Fin n) → List (Fin n × Fin n × Fin n × Fin n) → SimpleGraph (Fin n) → Prop
  | nil (G : SimpleGraph (Fin n)) : IsPosSwitchSeq G [] G
  | cons {G H : SimpleGraph (Fin n)} {i j k l : Fin n}
      {sw : List (Fin n × Fin n × Fin n × Fin n)}
      (hij : i < j) (hkl : k < l) (hcan : G.CanTwoSwitch i j k l)
      (hrest : IsPosSwitchSeq (G.twoSwitch i j k l) sw H) :
      IsPosSwitchSeq G ((i, j, k, l) :: sw) H

theorem IsPosSwitchSeq.forall_lt {G H : SimpleGraph (Fin n)}
    {sw : List (Fin n × Fin n × Fin n × Fin n)} (h : IsPosSwitchSeq G sw H) :
    ∀ p ∈ sw, p.1 < p.2.1 ∧ p.2.2.1 < p.2.2.2 := by
  induction h with
  | nil => intro p hp; simp at hp
  | cons hij hkl _ _ ih =>
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hij, hkl⟩
    · exact ih p hp

theorem IsPosSwitchSeq.append {G₁ G₂ G₃ : SimpleGraph (Fin n)}
    {sw₁ sw₂ : List (Fin n × Fin n × Fin n × Fin n)}
    (h₁ : IsPosSwitchSeq G₁ sw₁ G₂) (h₂ : IsPosSwitchSeq G₂ sw₂ G₃) :
    IsPosSwitchSeq G₁ (sw₁ ++ sw₂) G₃ := by
  induction h₁ with
  | nil => exact h₂
  | cons hij hkl hcan _ ih => exact IsPosSwitchSeq.cons hij hkl hcan (ih h₂)

theorem IsPosSwitchSeq.mem_degSeqGraphSet {D : Fin n → ℕ} {G H : SimpleGraph (Fin n)}
    {sw : List (Fin n × Fin n × Fin n × Fin n)} (hG : G ∈ degSeqGraphSet D)
    (h : IsPosSwitchSeq G sw H) : H ∈ degSeqGraphSet D := by
  induction h with
  | nil => exact hG
  | cons hij hkl hcan _ ih =>
    exact ih (PosGraphSwitchStep.mem_degSeqGraphSet hG
      (posGraphSwitchStep_iff.mpr ⟨_, _, _, _, hij, hkl, hcan, rfl⟩))

private lemma isPosSwitchSeq_reflTransGen_aux {A B : SimpleGraph (Fin n)}
    {sw : List (Fin n × Fin n × Fin n × Fin n)} (h : IsPosSwitchSeq A sw B) :
    ReflTransGen PosGraphSwitchStep A B := by
  induction h with
  | nil => exact .refl
  | cons hij hkl hcan _ ih =>
    exact ReflTransGen.head (posGraphSwitchStep_iff.mpr ⟨_, _, _, _, hij, hkl, hcan, rfl⟩) ih

theorem IsPosSwitchSeq.reflTransGen {D : Fin n → ℕ} {G H : degSeqGraphSet D}
    {sw : List (Fin n × Fin n × Fin n × Fin n)} (h : IsPosSwitchSeq G.1 sw H.1) :
    ReflTransGen (orientedDegSeqDigraph D).Adj G H :=
  reflTransGen_orientedDegSeqDigraph_adj_iff.mpr (isPosSwitchSeq_reflTransGen_aux h)

private lemma exists_isPosSwitchSeq_of_reflTransGen_aux {A B : SimpleGraph (Fin n)}
    (h : ReflTransGen PosGraphSwitchStep A B) : ∃ sw, IsPosSwitchSeq A sw B := by
  induction h with
  | refl => exact ⟨[], IsPosSwitchSeq.nil A⟩
  | @tail U V _ hUV ih =>
    obtain ⟨sw, hsw⟩ := ih
    rw [posGraphSwitchStep_iff] at hUV
    rcases hUV with ⟨i, j, k, l, hij, hkl, hcan, rfl⟩
    exact ⟨sw ++ [(i, j, k, l)],
      hsw.append (IsPosSwitchSeq.cons hij hkl hcan (IsPosSwitchSeq.nil _))⟩

theorem exists_isPosSwitchSeq_of_reflTransGen {D : Fin n → ℕ} {G H : degSeqGraphSet D}
    (h : ReflTransGen (orientedDegSeqDigraph D).Adj G H) :
    ∃ sw, IsPosSwitchSeq G.1 sw H.1 :=
  exists_isPosSwitchSeq_of_reflTransGen_aux (reflTransGen_orientedDegSeqDigraph_adj_iff.mp h)

end PositiveSwitchSequences

end Papers.arxiv_2212_07706
