module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Hudson LaFayette, "The
   $t$-Tone Chromatic Number of Classes of Sparse Graphs", arXiv:2212.00610v2,
   https://arxiv.org/abs/2212.00610. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TToneColoring
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
import Mathlib.Tactic

/-!
# Counterexamples for Edgeless Boundary Discrepancies in `arXiv:2212.00610v2`

Genuine-carrier counterexamples on the single-vertex edgeless graph `K₁ = (⊥ : SimpleGraph (Fin 1))`
(which is finite, nonempty, connected, topologically planar, and outerplanar, with maximum degree
`Δ(K₁) = 0` and $2$-tone chromatic number `τ₂(K₁) = 2`) witnessing five omitted `Δ(G) ≥ 1` /
`E(G) ≠ ∅` boundary hypotheses in Cranston and LaFayette's `arXiv:2212.00610v2`. All results are
proved under standard Lean axioms.

## Main declarations

* Properties of `K₁ = (⊥ : SimpleGraph (Fin 1))`:
  `Papers.arxiv_2212_00610.connected_bot_fin1`,
  `Papers.arxiv_2212_00610.isTopologicallyPlanar_bot_fin1`,
  `Papers.arxiv_2212_00610.isOuterplanar_bot_fin1`,
  `Papers.arxiv_2212_00610.maxDegree_bot_fin1`, and
  `Papers.arxiv_2212_00610.tToneChromaticNumber_bot_fin1_two`.
* `Papers.arxiv_2212_00610.counterexample_lemma2_3_star_edgeless`:
  disproves the unqualified $2$-tone star lower bound `⌈√(2 Δ + 1/4) + 5/2⌉₊ ≤ τ₂(G)` at `K₁`
  (where LHS `= 3` and RHS `= 2`).
* `Papers.arxiv_2212_00610.counterexample_lemma2_5_delta_edgeless`:
  disproves the unqualified upper bound `τ₂(G) ≤ ⌈(2 + √2) Δ⌉₊` at `K₁`
  (where LHS `= 2` and RHS `= 0`).
* `Papers.arxiv_2212_00610.counterexample_lemma2_8_outerplanar_lightEdge_edgeless`:
  disproves the unqualified light-edge existence claim for outerplanar graphs at `K₁`
  (which has no edges).
* `Papers.arxiv_2212_00610.counterexample_thm3_2_planar_chained_ineq_edgeless`:
  disproves the unqualified chained floor inequality
  `⌊√(4 Δ + 201/4) + 311/10⌋₊ ≤ ⌊√(4 Δ) + 73/2⌋₊` at `K₁` (where LHS `= 38` and RHS `= 36`).
* `Papers.arxiv_2212_00610.counterexample_thm3_3_outerplanar_chained_ineq_edgeless`:
  disproves the unqualified chained floor inequality
  `⌊√(2 Δ + 17/4) + 11/2⌋₊ ≤ ⌊√(2 Δ) + 33/5⌋₊` at `K₁` (where LHS `= 7` and RHS `= 6`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00610v2`):
- Section 2, Lemma 2.3 (`\label{prop:star}`, lines 196–202):
  `counterexample_lemma2_3_star_edgeless`.
- Section 2, Lemma 2.5 (`\label{lem: 2-tone constant Delta bound}`, lines 222–225):
  `counterexample_lemma2_5_delta_edgeless`.
- Section 2, Lemma 2.8 (`\label{lem: outerplanar graphs have a very low degree vertex ...}`,
  lines 249–253): `counterexample_lemma2_8_outerplanar_lightEdge_edgeless`.
- Section 3, Theorem 3.2 (`\label{thm:planar}`, lines 454–462):
  `counterexample_thm3_2_planar_chained_ineq_edgeless`.
- Section 3, Theorem 3.3 (`\label{thm:outerplanar}`, lines 521–527):
  `counterexample_thm3_3_outerplanar_chained_ineq_edgeless`.
-/

public section

namespace Papers.arxiv_2212_00610

open SimpleGraph

section WitnessGraph

/-- The single-vertex edgeless graph `K₁ = (⊥ : SimpleGraph (Fin 1))` is connected. -/
theorem connected_bot_fin1 : (⊥ : SimpleGraph (Fin 1)).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  rw [Subsingleton.elim u v]

/-- The single-vertex edgeless graph `K₁ = (⊥ : SimpleGraph (Fin 1))` is topologically planar. -/
theorem isTopologicallyPlanar_bot_fin1 :
    (⊥ : SimpleGraph (Fin 1)).IsTopologicallyPlanar :=
  SimpleGraph.isTopologicallyPlanar_of_subsingleton (⊥ : SimpleGraph (Fin 1))

/-- The single-vertex edgeless graph `K₁ = (⊥ : SimpleGraph (Fin 1))` is outerplanar. -/
theorem isOuterplanar_bot_fin1 : (⊥ : SimpleGraph (Fin 1)).IsOuterplanar :=
  SimpleGraph.isOuterplanar_bot

/-- The single-vertex edgeless graph `K₁ = (⊥ : SimpleGraph (Fin 1))` has maximum degree `0`. -/
theorem maxDegree_bot_fin1 : (⊥ : SimpleGraph (Fin 1)).maxDegree = 0 :=
  SimpleGraph.maxDegree_eq_zero_iff.mpr rfl

/-- The single-vertex edgeless graph `K₁ = (⊥ : SimpleGraph (Fin 1))` has $2$-tone chromatic
number `2`. -/
theorem tToneChromaticNumber_bot_fin1_two :
    (⊥ : SimpleGraph (Fin 1)).tToneChromaticNumber 2 = 2 :=
  SimpleGraph.tToneChromaticNumber_bot (V := Fin 1) 2

end WitnessGraph

section ArithmeticHelpers

private lemma ceil_star_zero :
    ⌈Real.sqrt (2 * (0 : ℝ) + 1 / 4) + 5 / 2⌉₊ = 3 := by
  have hsq : (2 : ℝ) * 0 + 1 / 4 = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]
  have hsum : (1 / 2 : ℝ) + 5 / 2 = (3 : ℕ) := by norm_num
  rw [hsum, Nat.ceil_natCast]

private lemma ceil_delta_zero :
    ⌈(2 + Real.sqrt 2) * (0 : ℝ)⌉₊ = 0 := by
  simp

private lemma floor_planar_lhs_zero :
    ⌊Real.sqrt (4 * (0 : ℝ) + 201 / 4) + 311 / 10⌋₊ = 38 := by
  have hlow : (7 : ℝ) ≤ Real.sqrt (4 * (0 : ℝ) + 201 / 4) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hhigh : Real.sqrt (4 * (0 : ℝ) + 201 / 4) < 79 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.floor_lt' (by omega)).mpr (by push_cast; linarith))
  · exact Nat.le_floor (by push_cast; linarith)

private lemma floor_planar_rhs_zero :
    ⌊Real.sqrt (4 * (0 : ℝ)) + 73 / 2⌋₊ = 36 := by
  have hsqrt : Real.sqrt (4 * (0 : ℝ)) = 0 := by simp
  rw [hsqrt, zero_add]
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.floor_lt' (by omega)).mpr (by norm_num))
  · exact Nat.le_floor (by norm_num)

private lemma floor_outerplanar_lhs_zero :
    ⌊Real.sqrt (2 * (0 : ℝ) + 17 / 4) + 11 / 2⌋₊ = 7 := by
  have hlow : (2 : ℝ) ≤ Real.sqrt (2 * (0 : ℝ) + 17 / 4) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hhigh : Real.sqrt (2 * (0 : ℝ) + 17 / 4) < 5 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.floor_lt' (by omega)).mpr (by push_cast; linarith))
  · exact Nat.le_floor (by push_cast; linarith)

private lemma floor_outerplanar_rhs_zero :
    ⌊Real.sqrt (2 * (0 : ℝ)) + 33 / 5⌋₊ = 6 := by
  have hsqrt : Real.sqrt (2 * (0 : ℝ)) = 0 := by simp
  rw [hsqrt, zero_add]
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp (Nat.floor_lt' (by omega) |>.mpr (by norm_num))
  · exact Nat.le_floor (by norm_num)

end ArithmeticHelpers

section Counterexamples

/-- Counterexample showing that the $2$-tone star lower bound
`⌈√(2 Δ(G) + 1/4) + 5/2⌉₊ ≤ τ₂(G)` fails without a positive-degree hypothesis (`Δ(G) ≥ 1`),
witnessed by the connected planar and outerplanar single-vertex graph `K₁` where `Δ = 0`,
LHS `= 3`, and `τ₂(K₁) = 2`. -/
theorem counterexample_lemma2_3_star_edgeless :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsTopologicallyPlanar ∧ G.IsOuterplanar ∧
      ¬ (⌈Real.sqrt (2 * (G.maxDegree : ℝ) + 1 / 4) + 5 / 2⌉₊ ≤ G.tToneChromaticNumber 2) := by
  refine ⟨Fin 1, inferInstance, inferInstance, ⊥, inferInstance,
    connected_bot_fin1, isTopologicallyPlanar_bot_fin1, isOuterplanar_bot_fin1, ?_⟩
  rw [maxDegree_bot_fin1, Nat.cast_zero, ceil_star_zero, tToneChromaticNumber_bot_fin1_two]
  omega

/-- Counterexample showing that the linear maximum-degree upper bound
`τ₂(G) ≤ ⌈(2 + √2) Δ(G)⌉₊` fails without a positive-degree hypothesis (`Δ(G) ≥ 1`), witnessed by
the connected planar and outerplanar single-vertex graph `K₁` where `Δ = 0`, `τ₂(K₁) = 2`, and
RHS `= 0`. -/
theorem counterexample_lemma2_5_delta_edgeless :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsTopologicallyPlanar ∧ G.IsOuterplanar ∧
      ¬ (G.tToneChromaticNumber 2 ≤ ⌈(2 + Real.sqrt 2) * (G.maxDegree : ℝ)⌉₊) := by
  refine ⟨Fin 1, inferInstance, inferInstance, ⊥, inferInstance,
    connected_bot_fin1, isTopologicallyPlanar_bot_fin1, isOuterplanar_bot_fin1, ?_⟩
  rw [maxDegree_bot_fin1, Nat.cast_zero, ceil_delta_zero, tToneChromaticNumber_bot_fin1_two]
  omega

/-- Counterexample showing that a nonempty finite connected outerplanar graph need not contain an
edge with a degree-`1` endpoint or a degree-`2` endpoint adjacent to a vertex of degree at most `4`
without an explicit nonempty-edge-set hypothesis (`E(G) ≠ ∅`), witnessed by `K₁`. -/
theorem counterexample_lemma2_8_outerplanar_lightEdge_edgeless :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsOuterplanar ∧
      ¬ ∃ x y : V, G.Adj x y ∧ (G.degree x = 1 ∨ (G.degree x = 2 ∧ G.degree y ≤ 4)) := by
  refine ⟨Fin 1, inferInstance, inferInstance, ⊥, inferInstance,
    connected_bot_fin1, isOuterplanar_bot_fin1, ?_⟩
  rintro ⟨x, y, hadj, -⟩
  exact hadj

/-- Counterexample showing that the chained planar floor inequality
`⌊√(4 Δ(G) + 201/4) + 311/10⌋₊ ≤ ⌊√(4 Δ(G)) + 73/2⌋₊` fails at `Δ(G) = 0` without a
positive-degree hypothesis (`Δ(G) ≥ 1`), witnessed by the connected planar graph `K₁` where
LHS `= 38` and RHS `= 36`. -/
theorem counterexample_thm3_2_planar_chained_ineq_edgeless :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsTopologicallyPlanar ∧
      ¬ (⌊Real.sqrt (4 * (G.maxDegree : ℝ) + 201 / 4) + 311 / 10⌋₊ ≤
        ⌊Real.sqrt (4 * (G.maxDegree : ℝ)) + 73 / 2⌋₊) := by
  refine ⟨Fin 1, inferInstance, inferInstance, ⊥, inferInstance,
    connected_bot_fin1, isTopologicallyPlanar_bot_fin1, ?_⟩
  rw [maxDegree_bot_fin1, Nat.cast_zero, floor_planar_lhs_zero, floor_planar_rhs_zero]
  omega

/-- Counterexample showing that the chained outerplanar floor inequality
`⌊√(2 Δ(G) + 17/4) + 11/2⌋₊ ≤ ⌊√(2 Δ(G)) + 33/5⌋₊` fails at `Δ(G) = 0` without a
positive-degree hypothesis (`Δ(G) ≥ 1`), witnessed by the connected outerplanar graph `K₁` where
LHS `= 7` and RHS `= 6`. -/
theorem counterexample_thm3_3_outerplanar_chained_ineq_edgeless :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsOuterplanar ∧
      ¬ (⌊Real.sqrt (2 * (G.maxDegree : ℝ) + 17 / 4) + 11 / 2⌋₊ ≤
        ⌊Real.sqrt (2 * (G.maxDegree : ℝ)) + 33 / 5⌋₊) := by
  refine ⟨Fin 1, inferInstance, inferInstance, ⊥, inferInstance,
    connected_bot_fin1, isOuterplanar_bot_fin1, ?_⟩
  rw [maxDegree_bot_fin1, Nat.cast_zero, floor_outerplanar_lhs_zero, floor_outerplanar_rhs_zero]
  omega

end Counterexamples

end Papers.arxiv_2212_00610
