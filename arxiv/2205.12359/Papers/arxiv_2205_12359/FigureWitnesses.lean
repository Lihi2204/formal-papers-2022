module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alomari, Mohammad Abudayah, Manal
   Ghanem, "The $\gamma$-Signless Laplacian Adjacency Matrix of Mixed Graphs", arXiv:2205.12359,
   https://arxiv.org/abs/2205.12359. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omar Alomari, Mohammad Abudayah, and Manal
Ghanem, "The $\gamma$-Signless Laplacian Adjacency Matrix of Mixed Graphs", arXiv:2205.12359 (v1),
https://arxiv.org/abs/2205.12359. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md.
-/

public import Papers.arxiv_2205_12359.EigenvalueBounds

/-!
# Exact Drawn Witnesses for Figure 1 and Example 1 (Figure 2)

This module formalizes the concrete mixed graphs depicted in the compiled figures of
`arXiv:2205.12359v1`:

1. **Figure 1 (`X.png` and `ALX.png`, lines 159–176)**: the $5$-vertex mixed graph
   `figure1GraphX` (vertices `1..5` shifted to `0..4 : Fin 5`, with digon `1--3` and arcs
   `2→1, 3→2, 4→2, 4→5, 5→3`) and the $6$-vertex mixed graph `figure1GraphALX` (vertices
   `1-2, 1-3, 2-3, 2-4, 3-5, 4-5` indexed by `0..5 : Fin 6`, with digons `(2-3)--(2-4)`,
   `(2-4)--(4-5)` and arcs `(1-3)→(1-2)`, `(2-3)→(1-2)`, `(2-4)→(1-2)`, `(2-3)→(1-3)`,
   `(1-3)→(3-5)`, `(3-5)→(2-3)`, `(4-5)→(3-5)`), together with the canonical edge bijection
   `figure1EdgeEquiv`, the mixed-graph isomorphism
   `figure1ALXIso : (algebraicLineGraph figure1GraphX).Iso figure1GraphALX`, and the reindexed Gram
   identity $B_\gamma(X)^* B_\gamma(X) = 2 I + H_\gamma(AL_X)$.
2. **Example 1 (`bnd1.png` and `bnd2.png`, lines 366–398)**: the $7$-vertex mixed
   graphs `example1GraphX` (from `bnd1.png`, $l = 1$, $k = 7$, $m = 8$) and `example1GraphY` (from
   `bnd2.png`, $l = 7$, $k = 1$, $m = 8$), their arc-deleted subgraphs `example1GraphXSubArc`
   ($X' = X - \vec{76}$) and `example1GraphYSubArc` ($Y' = Y - \vec{76}$), the exact similarity
   matrix $S = \mathrm{diag}(1, \gamma, 1, 1, \gamma^2, \gamma, \gamma)$ switching both
   $X' \mapsto Y'$ and $X \mapsto Y$, $Q_\gamma$-cospectrality of $X$ and $Y$, and the sharpened
   lower bound $\lambda_1(X) = \lambda_1(Y) \ge \frac{29}{7} > 4.142$ improving $\frac{11}{7} >
   1.57$.

## Main declarations

- **Figure 1 (`X.png`, `ALX.png`)**: `figure1GraphX`, `digonCount_figure1GraphX`,
  `arcCount_figure1GraphX`, `edgeCount_figure1GraphX`, `figure1GraphALX`,
  `digonCount_figure1GraphALX`, `arcCount_figure1GraphALX`, `edgeCount_figure1GraphALX`,
  `figure1Edge`, `figure1EdgeEquiv`, `figure1ALXIso`, `figure1_conjTranspose_gammaIncMatrix_mul`.
- **Example 1 (`bnd1.png`, `bnd2.png`)**: `example1Switch`, `example1DigonPair`,
  `example1DigonGraph`, `example1GraphY`, `example1ArcXPair`, `example1GraphX`,
  `example1GraphYSubArc`, `example1GraphXSubArc`, `example1GraphXSubArc_digon_iff`,
  `example1GraphXSubArc_arc_iff`, `example1GraphYSubArc_digon_iff`, `example1GraphYSubArc_arc_iff`,
  `digonCount_example1GraphX`, `arcCount_example1GraphX`, `edgeCount_example1GraphX`,
  `digonCount_example1GraphY`, `arcCount_example1GraphY`, `edgeCount_example1GraphY`,
  `digonCount_example1GraphXSubArc`, `arcCount_example1GraphXSubArc`,
  `digonCount_example1GraphYSubArc`, `arcCount_example1GraphYSubArc`,
  `gammaSwitchVec_example1Switch`, `conjTranspose_diagonal_gammaSwitchVec_neg`,
  `example1GraphX_gammaSwitch`, `example1GraphY_gammaSwitch`, `example1GraphXSubArc_gammaSwitch`,
  `gammaSignlessLapMatrix_example1GraphYSubArc`, `gammaSignlessLapMatrix_example1GraphY`,
  `charpoly_gammaSignlessLapMatrix_example1GraphXSubArc_eq`,
  `charpoly_gammaSignlessLapMatrix_example1GraphX_eq`, `signlessLapEigenvalues₀_example1GraphX_eq`,
  `maxSignlessLapEigenvalue_example1GraphX_eq`, `example1GraphX_ne_example1GraphY`,
  `digonArcBound_example1GraphX`, `eleven_div_seven_le_maxSignlessLapEigenvalue_example1GraphX`,
  `one_point_five_seven_lt_maxSignlessLapEigenvalue_example1GraphX`,
  `digonArcBound_example1GraphY`,
  `twenty_nine_div_seven_le_maxSignlessLapEigenvalue_example1GraphX`,
  `four_point_one_four_two_lt_maxSignlessLapEigenvalue_example1GraphX`.

## Source correspondence

`signless10.tex` (`arXiv:2205.12359v1`):
- Figure 1 (`\label{fig1}`, `X.png` and `ALX.png`, Section 2, lines 150–176):
  `figure1GraphX`, `figure1GraphALX`, `figure1EdgeEquiv`, `figure1ALXIso`,
  `figure1_conjTranspose_gammaIncMatrix_mul`.
- Example 1 (`\label{fig2}`, `bnd1.png` and `bnd2.png`, Section 3, lines 366–398):
  `example1GraphX`, `example1GraphY`, `example1GraphXSubArc`, `example1GraphYSubArc`,
  `gammaSignlessLapMatrix_example1GraphYSubArc`, `gammaSignlessLapMatrix_example1GraphY`,
  `charpoly_gammaSignlessLapMatrix_example1GraphX_eq`,
  `four_point_one_four_two_lt_maxSignlessLapEigenvalue_example1GraphX`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_12359

open MixedGraph
open scoped Matrix

/-! ### 1. Figure 1: Drawn Mixed Graphs $X$ (`X.png`) and $AL_X$ (`ALX.png`) -/

section Figure1

/-- The $5$-vertex mixed graph $X$ drawn in Figure 1 (`X.png`), with vertices `1..5` indexed by
`0..4 : Fin 5`, unoriented digon `1--3` (`0--2`), and oriented arcs `2→1`, `3→2`, `4→2`, `4→5`,
and `5→3`. -/
@[expose]
def figure1GraphX : MixedGraph (Fin 5) where
  digon :=
    { Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  arc u v :=
    (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 1) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 2)
  arc_asymm := by decide
  disjoint_digon_arc := by decide

/-- Decidability of digon adjacency on `figure1GraphX`. -/
instance instDecidableRelFigure1GraphXDigonAdj : DecidableRel figure1GraphX.digon.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)))

/-- Decidability of the arc relation on `figure1GraphX`. -/
instance instDecidableRelFigure1GraphXArc : DecidableRel figure1GraphX.arc :=
  fun u v ↦ inferInstanceAs <| Decidable <|
    (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 1) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 2)

/-- `figure1GraphX` has `1` unoriented digon (`1--3`). -/
@[simp] theorem digonCount_figure1GraphX : figure1GraphX.digonCount = 1 := by decide

/-- `figure1GraphX` has `5` oriented arcs (`2→1`, `3→2`, `4→2`, `4→5`, `5→3`). -/
@[simp] theorem arcCount_figure1GraphX : figure1GraphX.arcCount = 5 := by decide

/-- `figure1GraphX` has `6` underlying edges. -/
@[simp] theorem edgeCount_figure1GraphX : figure1GraphX.edgeCount = 6 := by decide

/-- The $6$-vertex algebraic line mixed graph $AL_X$ drawn in Figure 1 (`ALX.png`), with vertices
`0 = "1-2"`, `1 = "1-3"`, `2 = "2-3"`, `3 = "2-4"`, `4 = "3-5"`, and `5 = "4-5"`. -/
@[expose]
def figure1GraphALX : MixedGraph (Fin 6) where
  digon :=
    { Adj u v := (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3)
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  arc u v :=
    (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 5 ∧ v = 4)
  arc_asymm := by decide
  disjoint_digon_arc := by decide

/-- Decidability of digon adjacency on `figure1GraphALX`. -/
instance instDecidableRelFigure1GraphALXDigonAdj : DecidableRel figure1GraphALX.digon.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable <|
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3)

/-- Decidability of the arc relation on `figure1GraphALX`. -/
instance instDecidableRelFigure1GraphALXArc : DecidableRel figure1GraphALX.arc :=
  fun u v ↦ inferInstanceAs <| Decidable <|
    (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 5 ∧ v = 4)

/-- `figure1GraphALX` has `2` unoriented digons (`(2-3)--(2-4)` and `(2-4)--(4-5)`). -/
@[simp] theorem digonCount_figure1GraphALX : figure1GraphALX.digonCount = 2 := by decide

/-- `figure1GraphALX` has `7` oriented arcs. -/
@[simp] theorem arcCount_figure1GraphALX : figure1GraphALX.arcCount = 7 := by decide

/-- `figure1GraphALX` has `9` underlying edges. -/
@[simp] theorem edgeCount_figure1GraphALX : figure1GraphALX.edgeCount = 9 := by decide

/-- Ordered labeling `0..5` of the six underlying edges (`1-2`, `1-3`, `2-3`, `2-4`, `3-5`, `4-5`)
of `figure1GraphX`. -/
@[expose]
def figure1Edge (i : Fin 6) : Sym2 (Fin 5) :=
  match i with
  | 0 => s(0, 1)
  | 1 => s(0, 2)
  | 2 => s(1, 2)
  | 3 => s(1, 3)
  | 4 => s(2, 4)
  | 5 => s(3, 4)

/-- Every labeled pair `figure1Edge i` belongs to `figure1GraphX.underlyingGraph.edgeSet`. -/
theorem figure1Edge_mem (i : Fin 6) :
    figure1Edge i ∈ figure1GraphX.underlyingGraph.edgeSet := by
  fin_cases i <;> decide

private lemma figure1Edge_mem_cases {e : Sym2 (Fin 5)}
    (he : e ∈ figure1GraphX.underlyingGraph.edgeSet) :
    e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(1, 2) ∨ e = s(1, 3) ∨ e = s(2, 4) ∨ e = s(3, 4) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    revert u v; decide

private lemma figure1Edge_leftInv_aux {e : Sym2 (Fin 5)}
    (h : e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(1, 2) ∨ e = s(1, 3) ∨ e = s(2, 4) ∨ e = s(3, 4)) :
    figure1Edge (if e = s(0, 1) then 0 else if e = s(0, 2) then 1
      else if e = s(1, 2) then 2 else if e = s(1, 3) then 3
      else if e = s(2, 4) then 4 else 5) = e := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Canonical bijection between the `6` underlying edges of `figure1GraphX` (`1-2`, `1-3`, `2-3`,
`2-4`, `3-5`, `4-5`) and `Fin 6`. -/
@[expose]
def figure1EdgeEquiv : figure1GraphX.underlyingGraph.edgeSet ≃ Fin 6 where
  toFun e :=
    if e.1 = s(0, 1) then 0
    else if e.1 = s(0, 2) then 1
    else if e.1 = s(1, 2) then 2
    else if e.1 = s(1, 3) then 3
    else if e.1 = s(2, 4) then 4
    else 5
  invFun i := ⟨figure1Edge i, figure1Edge_mem i⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    exact Subtype.ext (figure1Edge_leftInv_aux (figure1Edge_mem_cases he))
  right_inv i := by fin_cases i <;> decide

private lemma figure1EdgeEquiv_symm_apply (i : Fin 6) :
    figure1EdgeEquiv.symm i = ⟨figure1Edge i, figure1Edge_mem i⟩ := rfl

private lemma figure1ALX_digon_on_idx (i j : Fin 6) :
    figure1GraphALX.digon.Adj i j ↔
      (algebraicLineGraph figure1GraphX).digon.Adj
        (figure1EdgeEquiv.symm i) (figure1EdgeEquiv.symm j) := by
  rw [algebraicLineGraph_digon_adj, figure1EdgeEquiv_symm_apply, figure1EdgeEquiv_symm_apply]
  simp only [Set.Nonempty, Set.mem_inter_iff, SetLike.mem_coe]
  fin_cases i <;> fin_cases j <;> decide

private lemma figure1ALX_arc_on_idx (i j : Fin 6) :
    figure1GraphALX.arc i j ↔
      (algebraicLineGraph figure1GraphX).arc
        (figure1EdgeEquiv.symm i) (figure1EdgeEquiv.symm j) := by
  rw [algebraicLineGraph_arc, figure1EdgeEquiv_symm_apply, figure1EdgeEquiv_symm_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Exact mixed-graph isomorphism `(algebraicLineGraph figure1GraphX).Iso figure1GraphALX`
matching `ALX.png` with `algebraicLineGraph` applied to `X.png`. -/
@[expose]
def figure1ALXIso : (algebraicLineGraph figure1GraphX).Iso figure1GraphALX where
  toEquiv := figure1EdgeEquiv
  map_digon_iff' {e₁ e₂} := by
    have h1 := figure1ALX_digon_on_idx (figure1EdgeEquiv e₁) (figure1EdgeEquiv e₂)
    simpa [Equiv.symm_apply_apply] using h1
  map_arc_iff' {e₁ e₂} := by
    have h1 := figure1ALX_arc_on_idx (figure1EdgeEquiv e₁) (figure1EdgeEquiv e₂)
    simpa [Equiv.symm_apply_apply] using h1

/-- Reindexing $B_\gamma(X)^* B_\gamma(X)$ for `figure1GraphX` (`X.png`) by `figure1EdgeEquiv`
gives $2 I_6 + H_\gamma(\mathrm{AL}_X)$ directly on `figure1GraphALX` (`ALX.png`). -/
theorem figure1_conjTranspose_gammaIncMatrix_mul :
    ((gammaIncMatrix figure1GraphX)ᴴ * gammaIncMatrix figure1GraphX).reindex
        figure1EdgeEquiv figure1EdgeEquiv =
      (2 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) +
        figure1GraphALX.hermitianAdjMatrix thirdRootGamma := by
  have hH := figure1ALXIso.reindex_hermitianAdjMatrix thirdRootGamma
  ext i j
  have hHij := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ ↦ M i j) hH
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hHij
  change ((algebraicLineGraph figure1GraphX).hermitianAdjMatrix thirdRootGamma)
      (figure1EdgeEquiv.symm i) (figure1EdgeEquiv.symm j) =
    figure1GraphALX.hermitianAdjMatrix thirdRootGamma i j at hHij
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, conjTranspose_gammaIncMatrix_mul,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    figure1EdgeEquiv.symm.injective.eq_iff]
  rw [hHij]

end Figure1

/-! ### 2. Example 1: Drawn $7$-Vertex Graphs $X$ (`bnd1.png`) and $Y$ (`bnd2.png`) -/

section Example1

private lemma gammaSignlessLapMatrix_congr {V : Type*} [Fintype V] [DecidableEq V]
    {X Y : MixedGraph V} [dX₁ : DecidableRel X.digon.Adj] [dX₂ : DecidableRel X.arc]
    [dY₁ : DecidableRel Y.digon.Adj] [dY₂ : DecidableRel Y.arc] (h : X = Y) :
    gammaSignlessLapMatrix X = gammaSignlessLapMatrix Y := by
  subst h
  have h₁ : dX₁ = dY₁ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  have h₂ : dX₂ = dY₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst h₁ h₂
  rfl

private lemma signlessLapEigenvalues₀_congr {V : Type*} [Fintype V] [DecidableEq V]
    {X Y : MixedGraph V} [dX₁ : DecidableRel X.digon.Adj] [dX₂ : DecidableRel X.arc]
    [dY₁ : DecidableRel Y.digon.Adj] [dY₂ : DecidableRel Y.arc] (h : X = Y) :
    signlessLapEigenvalues₀ X = signlessLapEigenvalues₀ Y := by
  subst h
  have h₁ : dX₁ = dY₁ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  have h₂ : dX₂ = dY₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst h₁ h₂
  rfl

private lemma maxSignlessLapEigenvalue_congr {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {X Y : MixedGraph V} [dX₁ : DecidableRel X.digon.Adj] [dX₂ : DecidableRel X.arc]
    [dY₁ : DecidableRel Y.digon.Adj] [dY₂ : DecidableRel Y.arc] (h : X = Y) :
    maxSignlessLapEigenvalue X = maxSignlessLapEigenvalue Y := by
  subst h
  have h₁ : dX₁ = dY₁ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  have h₂ : dX₂ = dY₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst h₁ h₂
  rfl

/-- Switching phase vector $\sigma = (0, 1, 0, 0, 2, 1, 1)$ corresponding to the similarity matrix
$S = \mathrm{diag}(1, \gamma, 1, 1, \gamma^2, \gamma, \gamma)$ of Example 1. -/
@[expose]
def example1Switch : Fin 7 → Fin 3 := ![0, 1, 0, 0, 2, 1, 1]

/-- The `7` unoriented digon adjacency pairs of `bnd2.png` (and $Y' = Y - \vec{76}$). -/
@[expose]
def example1DigonPair (u v : Fin 7) : Prop :=
  (u = 0 ∧ v = 6) ∨ (u = 6 ∧ v = 0) ∨
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
  (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
  (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
  (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)

/-- Decidability of `example1DigonPair`. -/
instance instDecidableRelExample1DigonPair : DecidableRel example1DigonPair :=
  fun u v ↦ inferInstanceAs <| Decidable <|
    (u = 0 ∧ v = 6) ∨ (u = 6 ∧ v = 0) ∨
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)

/-- The `7`-edge underlying digon graph of `example1GraphY` (`bnd2.png`) and $Y'$. -/
@[expose]
def example1DigonGraph : SimpleGraph (Fin 7) where
  Adj := example1DigonPair
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `example1DigonGraph`. -/
instance instDecidableRelExample1DigonGraphAdj : DecidableRel example1DigonGraph.Adj :=
  instDecidableRelExample1DigonPair

/-- The $7$-vertex mixed graph $Y$ drawn in `bnd2.png` (Example 1), having `7` digons (`1↔7`,
`1↔2`, `2↔3`, `3↔4`, `3↔6`, `5↔6`, `4↔5`) and `1` oriented arc `7→6` (`6→5`). -/
@[expose]
def example1GraphY : MixedGraph (Fin 7) where
  digon := example1DigonGraph
  arc u v := u = 6 ∧ v = 5
  arc_asymm := by decide
  disjoint_digon_arc := by decide

/-- Decidability of digon adjacency on `example1GraphY`. -/
instance instDecidableRelExample1GraphYDigonAdj : DecidableRel example1GraphY.digon.Adj :=
  instDecidableRelExample1DigonGraphAdj

/-- Decidability of the arc relation on `example1GraphY`. -/
instance instDecidableRelExample1GraphYArc : DecidableRel example1GraphY.arc :=
  fun u v ↦ inferInstanceAs (Decidable (u = 6 ∧ v = 5))

/-- The `7` oriented arcs drawn in `bnd1.png`: `1→7` (`0→6`), `1→2` (`0→1`), `3→2` (`2→1`),
`3→6` (`2→5`), `7→6` (`6→5`), `6→5` (`5→4`), and `5→4` (`4→3`). -/
@[expose]
def example1ArcXPair (u v : Fin 7) : Prop :=
  (u = 0 ∧ v = 6) ∨ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨
  (u = 2 ∧ v = 5) ∨ (u = 6 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨ (u = 4 ∧ v = 3)

/-- Decidability of `example1ArcXPair`. -/
instance instDecidableRelExample1ArcXPair : DecidableRel example1ArcXPair :=
  fun u v ↦ inferInstanceAs <| Decidable <|
    (u = 0 ∧ v = 6) ∨ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 5) ∨ (u = 6 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨ (u = 4 ∧ v = 3)

/-- The $7$-vertex mixed graph $X$ drawn in `bnd1.png` (Example 1), having `1` unoriented digon
`3↔4` (`2--3`) and `7` oriented arcs `example1ArcXPair`. -/
@[expose]
def example1GraphX : MixedGraph (Fin 7) where
  digon :=
    { Adj u v := (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  arc := example1ArcXPair
  arc_asymm := by decide
  disjoint_digon_arc := by decide

/-- Decidability of digon adjacency on `example1GraphX`. -/
instance instDecidableRelExample1GraphXDigonAdj : DecidableRel example1GraphX.digon.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- Decidability of the arc relation on `example1GraphX`. -/
instance instDecidableRelExample1GraphXArc : DecidableRel example1GraphX.arc :=
  instDecidableRelExample1ArcXPair

/-- The arc-deleted subgraph $Y' = Y - \vec{76}$ of `example1GraphY`, equal to
`ofSimpleGraph example1DigonGraph`. -/
@[expose]
def example1GraphYSubArc : MixedGraph (Fin 7) :=
  ofSimpleGraph example1DigonGraph

/-- Decidability of digon adjacency on `example1GraphYSubArc`. -/
instance instDecidableRelExample1GraphYSubArcDigonAdj :
    DecidableRel example1GraphYSubArc.digon.Adj :=
  instDecidableRelExample1DigonGraphAdj

/-- Decidability of the arc relation on `example1GraphYSubArc`. -/
instance instDecidableRelExample1GraphYSubArcArc : DecidableRel example1GraphYSubArc.arc :=
  fun _ _ ↦ isFalse id

/-- The arc-deleted subgraph $X' = X - \vec{76}$ of `example1GraphX`, retaining the digon
`3↔4` (`2--3`) and the `6` remaining arcs. -/
@[expose]
def example1GraphXSubArc : MixedGraph (Fin 7) where
  digon := example1GraphX.digon
  arc u v :=
    (u = 0 ∧ v = 6) ∨ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  arc_asymm := by decide
  disjoint_digon_arc := by decide

/-- Decidability of digon adjacency on `example1GraphXSubArc`. -/
instance instDecidableRelExample1GraphXSubArcDigonAdj :
    DecidableRel example1GraphXSubArc.digon.Adj :=
  instDecidableRelExample1GraphXDigonAdj

/-- Decidability of the arc relation on `example1GraphXSubArc`. -/
instance instDecidableRelExample1GraphXSubArcArc : DecidableRel example1GraphXSubArc.arc :=
  fun u v ↦ inferInstanceAs <| Decidable <|
    (u = 0 ∧ v = 6) ∨ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨ (u = 4 ∧ v = 3)

/-- Deleting arc `7→6` (`6→5`) preserves all digons of `example1GraphX`. -/
theorem example1GraphXSubArc_digon_iff (u v : Fin 7) :
    example1GraphXSubArc.digon.Adj u v ↔ example1GraphX.digon.Adj u v := .rfl

/-- Deleting arc `7→6` (`6→5`) removes precisely `(6, 5)` from the arcs of `example1GraphX`. -/
theorem example1GraphXSubArc_arc_iff (u v : Fin 7) :
    example1GraphXSubArc.arc u v ↔ example1GraphX.arc u v ∧ ¬ (u = 6 ∧ v = 5) := by
  revert u v; decide

/-- Deleting arc `7→6` (`6→5`) preserves all digons of `example1GraphY`. -/
theorem example1GraphYSubArc_digon_iff (u v : Fin 7) :
    example1GraphYSubArc.digon.Adj u v ↔ example1GraphY.digon.Adj u v := .rfl

/-- Deleting arc `7→6` (`6→5`) removes precisely `(6, 5)` from the arcs of `example1GraphY`. -/
theorem example1GraphYSubArc_arc_iff (u v : Fin 7) :
    example1GraphYSubArc.arc u v ↔ example1GraphY.arc u v ∧ ¬ (u = 6 ∧ v = 5) := by
  revert u v; decide

/-- `example1GraphX` (`bnd1.png`) has `1` unoriented digon ($l_X = 1$). -/
@[simp] theorem digonCount_example1GraphX : example1GraphX.digonCount = 1 := by decide

/-- `example1GraphX` (`bnd1.png`) has `7` oriented arcs ($k_X = 7$). -/
@[simp] theorem arcCount_example1GraphX : example1GraphX.arcCount = 7 := by decide

/-- `example1GraphX` (`bnd1.png`) has `8` underlying edges ($m_X = 8$). -/
@[simp] theorem edgeCount_example1GraphX : example1GraphX.edgeCount = 8 := by decide

/-- `example1GraphY` (`bnd2.png`) has `7` unoriented digons ($l_Y = 7$). -/
@[simp] theorem digonCount_example1GraphY : example1GraphY.digonCount = 7 := by decide

/-- `example1GraphY` (`bnd2.png`) has `1` oriented arc ($k_Y = 1$). -/
@[simp] theorem arcCount_example1GraphY : example1GraphY.arcCount = 1 := by decide

/-- `example1GraphY` (`bnd2.png`) has `8` underlying edges ($m_Y = 8$). -/
@[simp] theorem edgeCount_example1GraphY : example1GraphY.edgeCount = 8 := by decide

/-- `example1GraphXSubArc` ($X' = X - \vec{76}$) has `1` unoriented digon. -/
@[simp] theorem digonCount_example1GraphXSubArc : example1GraphXSubArc.digonCount = 1 := by decide

/-- `example1GraphXSubArc` ($X' = X - \vec{76}$) has `6` oriented arcs. -/
@[simp] theorem arcCount_example1GraphXSubArc : example1GraphXSubArc.arcCount = 6 := by decide

/-- `example1GraphYSubArc` ($Y' = Y - \vec{76}$) has `7` unoriented digons. -/
@[simp] theorem digonCount_example1GraphYSubArc : example1GraphYSubArc.digonCount = 7 := by decide

/-- `example1GraphYSubArc` ($Y' = Y - \vec{76}$) has `0` oriented arcs. -/
@[simp] theorem arcCount_example1GraphYSubArc : example1GraphYSubArc.arcCount = 0 := by decide

/-- Explicit diagonal entries of `gammaSwitchVec example1Switch`, matching
$S = \mathrm{diag}(1, \gamma, 1, 1, \gamma^2, \gamma, \gamma)$ of Example 1. -/
theorem gammaSwitchVec_example1Switch :
    gammaSwitchVec example1Switch =
      ![1, thirdRootGamma, 1, 1, thirdRootGamma ^ 2, thirdRootGamma, thirdRootGamma] := by
  ext i
  fin_cases i <;> simp [gammaSwitchVec_def, example1Switch]

/-- Taking the conjugate transpose of `Matrix.diagonal (gammaSwitchVec (-σ))` yields
`Matrix.diagonal (gammaSwitchVec σ)`. -/
theorem conjTranspose_diagonal_gammaSwitchVec_neg {V : Type*} [DecidableEq V] (σ : V → Fin 3) :
    (Matrix.diagonal (gammaSwitchVec (-σ)))ᴴ = Matrix.diagonal (gammaSwitchVec σ) := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, gammaSwitchVec_def,
      Pi.neg_apply]
    have h1 : thirdRootGamma ^ (-σ u).val * star (thirdRootGamma ^ (-σ u).val) = 1 := by
      rw [star_pow, ← mul_pow, thirdRootGamma_mul_star, one_pow]
    have h2 : thirdRootGamma ^ (-σ u).val * thirdRootGamma ^ (σ u).val = 1 := by
      have hadd : (-σ u).val + (σ u).val = 0 ∨ (-σ u).val + (σ u).val = 3 := by
        generalize σ u = a; revert a; decide
      rw [← pow_add]
      rcases hadd with h | h <;> simp [h, thirdRootGamma_pow_three]
    exact mul_left_cancel₀ (pow_ne_zero _ thirdRootGamma_ne_zero) (h1.trans h2.symm)
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, huv, Ne.symm huv]

/-- Switching `example1GraphX` (`bnd1.png`) by `-example1Switch` yields `example1GraphY`
(`bnd2.png`). -/
theorem example1GraphX_gammaSwitch :
    gammaSwitch example1GraphX (-example1Switch) = example1GraphY := by
  ext u v
  · simp only [gammaSwitch_digon_adj, Pi.neg_apply]
    revert u v; decide
  · simp only [gammaSwitch_arc, Pi.neg_apply]
    revert u v; decide

/-- Switching `example1GraphY` (`bnd2.png`) by `example1Switch` recovers `example1GraphX`
(`bnd1.png`). -/
theorem example1GraphY_gammaSwitch :
    gammaSwitch example1GraphY example1Switch = example1GraphX := by
  rw [← example1GraphX_gammaSwitch, gammaSwitch_gammaSwitch, neg_add_cancel, gammaSwitch_zero]

/-- Switching $X' = X - \vec{76}$ by `-example1Switch` yields $Y' = Y - \vec{76}$. -/
theorem example1GraphXSubArc_gammaSwitch :
    gammaSwitch example1GraphXSubArc (-example1Switch) = example1GraphYSubArc := by
  ext u v
  · simp only [gammaSwitch_digon_adj, Pi.neg_apply]
    revert u v; decide
  · simp only [gammaSwitch_arc, Pi.neg_apply]
    revert u v; decide

/-- Explicit diagonal similarity $Q_\gamma(Y') = S Q_\gamma(X') S^*$ for the arc-deleted graphs
$X' = X - \vec{76}$ and $Y' = Y - \vec{76}$ with
$S = \mathrm{diag}(1, \gamma, 1, 1, \gamma^2, \gamma, \gamma)$. -/
theorem gammaSignlessLapMatrix_example1GraphYSubArc :
    gammaSignlessLapMatrix example1GraphYSubArc =
      Matrix.diagonal (gammaSwitchVec example1Switch) *
        gammaSignlessLapMatrix example1GraphXSubArc *
        (Matrix.diagonal (gammaSwitchVec example1Switch))ᴴ := by
  have h := gammaSignlessLapMatrix_gammaSwitch example1GraphXSubArc (-example1Switch)
  rw [gammaSignlessLapMatrix_congr example1GraphXSubArc_gammaSwitch,
    conjTranspose_diagonal_gammaSwitchVec_neg,
    ← Matrix.conjTranspose_conjTranspose (Matrix.diagonal (gammaSwitchVec (-example1Switch))),
    conjTranspose_diagonal_gammaSwitchVec_neg] at h
  exact h

/-- Explicit diagonal similarity $Q_\gamma(Y) = S Q_\gamma(X) S^*$ on the full graphs $X$
(`bnd1.png`) and $Y$ (`bnd2.png`) with
$S = \mathrm{diag}(1, \gamma, 1, 1, \gamma^2, \gamma, \gamma)$. -/
theorem gammaSignlessLapMatrix_example1GraphY :
    gammaSignlessLapMatrix example1GraphY =
      Matrix.diagonal (gammaSwitchVec example1Switch) *
        gammaSignlessLapMatrix example1GraphX *
        (Matrix.diagonal (gammaSwitchVec example1Switch))ᴴ := by
  have h := gammaSignlessLapMatrix_gammaSwitch example1GraphX (-example1Switch)
  rw [gammaSignlessLapMatrix_congr example1GraphX_gammaSwitch,
    conjTranspose_diagonal_gammaSwitchVec_neg,
    ← Matrix.conjTranspose_conjTranspose (Matrix.diagonal (gammaSwitchVec (-example1Switch))),
    conjTranspose_diagonal_gammaSwitchVec_neg] at h
  exact h

/-- $Q_\gamma(X')$ and $Q_\gamma(Y')$ have equal characteristic polynomials. -/
theorem charpoly_gammaSignlessLapMatrix_example1GraphXSubArc_eq :
    (gammaSignlessLapMatrix example1GraphXSubArc).charpoly =
      (gammaSignlessLapMatrix example1GraphYSubArc).charpoly := by
  rw [← gammaSignlessLapMatrix_congr example1GraphXSubArc_gammaSwitch,
    charpoly_gammaSignlessLapMatrix_gammaSwitch example1GraphXSubArc (-example1Switch)]

/-- `example1GraphX` (`bnd1.png`) and `example1GraphY` (`bnd2.png`) have equal
$Q_\gamma$-characteristic polynomials. -/
theorem charpoly_gammaSignlessLapMatrix_example1GraphX_eq :
    (gammaSignlessLapMatrix example1GraphX).charpoly =
      (gammaSignlessLapMatrix example1GraphY).charpoly := by
  rw [← gammaSignlessLapMatrix_congr example1GraphX_gammaSwitch,
    charpoly_gammaSignlessLapMatrix_gammaSwitch example1GraphX (-example1Switch)]

/-- `example1GraphX` and `example1GraphY` have identical sorted $Q$-eigenvalues. -/
theorem signlessLapEigenvalues₀_example1GraphX_eq :
    signlessLapEigenvalues₀ example1GraphX = signlessLapEigenvalues₀ example1GraphY := by
  rw [← signlessLapEigenvalues₀_congr example1GraphX_gammaSwitch,
    signlessLapEigenvalues₀_gammaSwitch example1GraphX (-example1Switch)]

/-- `example1GraphX` and `example1GraphY` have the same largest $Q$-eigenvalue $\lambda_1$. -/
theorem maxSignlessLapEigenvalue_example1GraphX_eq :
    maxSignlessLapEigenvalue example1GraphX = maxSignlessLapEigenvalue example1GraphY := by
  rw [← maxSignlessLapEigenvalue_congr example1GraphX_gammaSwitch,
    maxSignlessLapEigenvalue_gammaSwitch example1GraphX (-example1Switch)]

/-- `example1GraphX` (`bnd1.png`) and `example1GraphY` (`bnd2.png`) are distinct mixed graphs. -/
theorem example1GraphX_ne_example1GraphY : example1GraphX ≠ example1GraphY := by
  intro h
  have hd : example1GraphX.digon.Adj 0 6 := by rw [h]; decide
  exact absurd hd (by decide)

/-- On `example1GraphX` ($l = 1$, $k = 7$, $n = 7$), Theorem 8 gives $(4 l + k) / 7 = 11 / 7 >
1.57$. -/
theorem digonArcBound_example1GraphX :
    (4 * (example1GraphX.digonCount : ℝ) + (example1GraphX.arcCount : ℝ)) /
        (Fintype.card (Fin 7) : ℝ) = 11 / 7 ∧ (1.57 : ℝ) < 11 / 7 := by
  norm_num

/-- Direct application of Theorem 8 to `example1GraphX` (`bnd1.png`):
$\lambda_1(X) \ge \frac{11}{7}$. -/
theorem eleven_div_seven_le_maxSignlessLapEigenvalue_example1GraphX :
    (11 : ℝ) / 7 ≤ maxSignlessLapEigenvalue example1GraphX := by
  have h := four_mul_digonCount_add_arcCount_div_card_le example1GraphX
  rwa [digonArcBound_example1GraphX.1] at h

/-- Strict numerical lower bound $\lambda_1(X) > 1.57$ from applying Theorem 8 directly to
`example1GraphX` (`bnd1.png`). -/
theorem one_point_five_seven_lt_maxSignlessLapEigenvalue_example1GraphX :
    (1.57 : ℝ) < maxSignlessLapEigenvalue example1GraphX :=
  lt_of_lt_of_le digonArcBound_example1GraphX.2
    eleven_div_seven_le_maxSignlessLapEigenvalue_example1GraphX

/-- On `example1GraphY` ($l = 7$, $k = 1$, $n = 7$), Theorem 8 gives $(4 l + k) / 7 = 29 / 7 >
4.142$. -/
theorem digonArcBound_example1GraphY :
    (4 * (example1GraphY.digonCount : ℝ) + (example1GraphY.arcCount : ℝ)) /
        (Fintype.card (Fin 7) : ℝ) = 29 / 7 ∧ (4.142 : ℝ) < 29 / 7 := by
  norm_num

/-- Sharp rational lower bound $\lambda_1(X) \ge \frac{29}{7}$ for `example1GraphX` (`bnd1.png`)
via $\gamma$-switching to `example1GraphY` (`bnd2.png`). -/
theorem twenty_nine_div_seven_le_maxSignlessLapEigenvalue_example1GraphX :
    (29 : ℝ) / 7 ≤ maxSignlessLapEigenvalue example1GraphX := by
  rw [maxSignlessLapEigenvalue_example1GraphX_eq]
  have h := four_mul_digonCount_add_arcCount_div_card_le example1GraphY
  rwa [digonArcBound_example1GraphY.1] at h

/-- Strict numerical lower bound $\lambda_1(X) > 4.142$ for `example1GraphX` (`bnd1.png`). -/
theorem four_point_one_four_two_lt_maxSignlessLapEigenvalue_example1GraphX :
    (4.142 : ℝ) < maxSignlessLapEigenvalue example1GraphX :=
  lt_of_lt_of_le digonArcBound_example1GraphY.2
    twenty_nine_div_seven_le_maxSignlessLapEigenvalue_example1GraphX

end Example1

end Papers.arxiv_2205_12359
