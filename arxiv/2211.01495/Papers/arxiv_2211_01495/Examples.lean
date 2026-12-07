/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Albright, Kimberly P. Hadaway, Ari
   Holcombe Pomerance, Joel Jeffries, Kate J. Lorenzen, Abigail K. Nix, "On the Edge Derivative
   of the Normalized Laplacian with Applications to Kemeny's Constant", arXiv:2211.01495v2,
   https://arxiv.org/abs/2211.01495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.KemenyPerturbation
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.SimpleGraph.Lollipop
public import Papers.arxiv_2211_01495.EdgeDerivative

import Papers.arxiv_2211_01495.RationalCore

/-!
# Paw Graph Parameterization and Kemeny Bridge Derivative

Formalization of the parameterized four-vertex paw graph `SimpleGraph.pawGraph` ($L_{3, 1}$) from
*On the Edge Derivative of the Normalized Laplacian with Applications to Kemeny's Constant*
(`arXiv:2211.01495v2`), under standard Lean axioms:

- Connectivity of `SimpleGraph.pawGraph` and isomorphism with `SimpleGraph.lollipopGraph 3 1`.
- All ten upper-triangular entries of the parameterized normalized Laplacian `ℒ(t)` along the bridge
  `{2, 3}` for `-1 < t`.
- Exact Kemeny bridge derivative `SimpleGraph.pawGraph.kemenyEdgeDeriv {s(2, 3)} = 5 / 32 > 0`
  and transport to the far edge of `SimpleGraph.lollipopGraph 3 1`.

## Main declarations

- `Papers.arxiv_2211_01495.pawGraph_connected`,
  `Papers.arxiv_2211_01495.pawGraphIsoLollipop`,
  `Papers.arxiv_2211_01495.pawGraphIsoLollipop_apply`,
  `Papers.arxiv_2211_01495.paramNormLapMatrix_pawGraph_entries`,
  `Papers.arxiv_2211_01495.kemenyEdgeDeriv_pawGraph_bridge`,
  `Papers.arxiv_2211_01495.kemenyEdgeDeriv_pawGraph_bridge_pos`,
  `Papers.arxiv_2211_01495.kemenyEdgeDeriv_lollipopGraph_three_one_farEdge`.

## Source correspondence

- `main.tex`:
  - Figure `\ref{fig:pawandL}` (lines 260–289) and Section 3 bridge derivative benchmark.
-/

public section

noncomputable section

open Finset Matrix

namespace Papers.arxiv_2211_01495

/-! ### Paw Graph (`L_{3, 1}`), Parameterized Normalized Laplacian, and Kemeny Derivative -/

section PawGraph

/-- The canonical paw graph `SimpleGraph.pawGraph` on `Fin 4` is connected. -/
theorem pawGraph_connected : SimpleGraph.pawGraph.Connected := by
  have hreach2 : ∀ u : Fin 4, SimpleGraph.pawGraph.Reachable 2 u := fun u ↦ by
    fin_cases u
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by decide)
  exact ⟨fun u v ↦ (hreach2 u).symm.trans (hreach2 v)⟩

private def pawGraphIsoLollipopFin :
    SimpleGraph.pawGraph ≃g SimpleGraph.lollipopGraphFin 3 1 where
  toEquiv := Equiv.refl (Fin 4)
  map_rel_iff' := by
    intro u v
    rw [SimpleGraph.lollipopGraphFin_adj_val]
    fin_cases u <;> fin_cases v <;> decide

/-- Canonical graph isomorphism between `SimpleGraph.pawGraph` and the lollipop graph
`SimpleGraph.lollipopGraph 3 1` ($L_{3, 1}$). -/
def pawGraphIsoLollipop : SimpleGraph.pawGraph ≃g SimpleGraph.lollipopGraph 3 1 :=
  pawGraphIsoLollipopFin.trans (SimpleGraph.lollipopGraphIsoFin 3 1).symm

@[simp]
theorem pawGraphIsoLollipop_apply (u : Fin 4) :
    pawGraphIsoLollipop u = finSumFinEquiv.symm u := by
  dsimp [pawGraphIsoLollipop, pawGraphIsoLollipopFin]
  exact SimpleGraph.lollipopGraphIsoFin_symm_apply 3 1 u

/-- All ten upper-triangular entries of the parameterized normalized Laplacian
`paramNormLapMatrix SimpleGraph.pawGraph {s(2, 3)} t` for `-1 < t`. -/
theorem paramNormLapMatrix_pawGraph_entries (t : ℝ) (ht : -1 < t) :
    paramNormLapMatrix SimpleGraph.pawGraph {s(2, 3)} t 0 0 = 1 ∧
    paramNormLapMatrix SimpleGraph.pawGraph {s(2, 3)} t 0 1 = -1 / 2 ∧
    paramNormLapMatrix SimpleGraph.pawGraph {s(2, 3)} t 0 2 = -1 / Real.sqrt (2 * (3 + t)) ∧
    paramNormLapMatrix SimpleGraph.pawGraph {s(2, 3)} t 0 3 = 0 ∧
    paramNormLapMatrix SimpleGraph.pawGraph {s(2, 3)} t 1 1 = 1 ∧
    paramNormLapMatrix SimpleGraph.pawGraph {s(2, 3)} t 1 2 = -1 / Real.sqrt (2 * (3 + t)) ∧
    paramNormLapMatrix SimpleGraph.pawGraph {s(2, 3)} t 1 3 = 0 ∧
    paramNormLapMatrix SimpleGraph.pawGraph {s(2, 3)} t 2 2 = 1 ∧
    paramNormLapMatrix SimpleGraph.pawGraph {s(2, 3)} t 2 3 =
      (-1 - t) / Real.sqrt ((1 + t) * (3 + t)) ∧
    paramNormLapMatrix SimpleGraph.pawGraph {s(2, 3)} t 3 3 = 1 := by
  have hd0 : SimpleGraph.pawGraph.degree 0 = 2 := by decide
  have hd1 : SimpleGraph.pawGraph.degree 1 = 2 := by decide
  have hd2 : SimpleGraph.pawGraph.degree 2 = 3 := by decide
  have hd3 : SimpleGraph.pawGraph.degree 3 = 1 := by decide
  have hc0 : SimpleGraph.pairDeg ({s(2, 3)} : Finset (Sym2 (Fin 4))) 0 = 0 := by
    rw [SimpleGraph.pairDeg_singleton_of_ne (by decide)]; decide
  have hc1 : SimpleGraph.pairDeg ({s(2, 3)} : Finset (Sym2 (Fin 4))) 1 = 0 := by
    rw [SimpleGraph.pairDeg_singleton_of_ne (by decide)]; decide
  have hc2 : SimpleGraph.pairDeg ({s(2, 3)} : Finset (Sym2 (Fin 4))) 2 = 1 := by
    rw [SimpleGraph.pairDeg_singleton_of_ne (by decide)]; decide
  have hc3 : SimpleGraph.pairDeg ({s(2, 3)} : Finset (Sym2 (Fin 4))) 3 = 1 := by
    rw [SimpleGraph.pairDeg_singleton_of_ne (by decide)]; decide
  have hp0 : paramDeg SimpleGraph.pawGraph {s(2, 3)} t 0 = 2 := by simp [hd0, hc0]
  have hp1 : paramDeg SimpleGraph.pawGraph {s(2, 3)} t 1 = 2 := by simp [hd1, hc1]
  have hp2 : paramDeg SimpleGraph.pawGraph {s(2, 3)} t 2 = 3 + t := by simp [hd2, hc2]
  have hp3 : paramDeg SimpleGraph.pawGraph {s(2, 3)} t 3 = 1 + t := by simp [hd3, hc3]
  have ha01 : SimpleGraph.pawGraph.Adj 0 1 := by decide
  have ha02 : SimpleGraph.pawGraph.Adj 0 2 := by decide
  have ha12 : SimpleGraph.pawGraph.Adj 1 2 := by decide
  have ha23 : SimpleGraph.pawGraph.Adj 2 3 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [paramNormLapMatrix_apply, hp0, hp1, hp2, hp3, paramAdjMatrix_apply,
      SimpleGraph.adjMatrix_apply, SimpleGraph.pairAdjMatrix_apply]
  · norm_num
  · have hmem : ¬ ((0 : Fin 4) ≠ 1 ∧ s(0, 1) ∈ ({s(2, 3)} : Finset (Sym2 (Fin 4)))) := by decide
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, ha01, hmem, mul_zero, add_zero, zero_sub]
    have h4 : Real.sqrt (2 : ℝ) * Real.sqrt (2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    nlinarith [h4]
  · simp only [Fin.isValue, show (0 : Fin 4) ≠ 2 by decide, ↓reduceIte, ha02,
      show s(0, 2) ∉ ({s(2, 3)} : Finset (Sym2 (Fin 4))) by decide, and_false, mul_zero, add_zero,
      zero_sub, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  · simp
  · norm_num
  · simp only [Fin.isValue, show (1 : Fin 4) ≠ 2 by decide, ↓reduceIte, ha12,
      show s(1, 2) ∉ ({s(2, 3)} : Finset (Sym2 (Fin 4))) by decide, and_false, mul_zero, add_zero,
      zero_sub, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  · simp
  · have h3t : (3 : ℝ) + t ≠ 0 := by linarith
    simp [h3t]
  · have h1t : 0 < 1 + t := by linarith
    have h3t : 0 < 3 + t := by linarith
    simp only [ha23, ↓reduceIte, show (2 : Fin 4) ≠ 3 by decide, ne_eq, not_false_eq_true,
      Finset.mem_singleton, true_and, zero_sub]
    rw [Real.sqrt_mul h1t.le, mul_comm (Real.sqrt (1 + t)) (Real.sqrt (3 + t))]
    have hsq : Real.sqrt (1 + t) * Real.sqrt (1 + t) = 1 + t := Real.mul_self_sqrt h1t.le
    have hne1 : Real.sqrt (1 + t) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
    have hne3 : Real.sqrt (3 + t) ≠ 0 := (Real.sqrt_pos.mpr h3t).ne'
    field_simp [hne1, hne3]
    nlinarith [hsq]
  · have h1t : (1 : ℝ) + t ≠ 0 := by linarith
    simp [h1t]

private def pawPseudoIntCore : Matrix (Fin 4) (Fin 4) ℤ :=
  !![(59 : ℤ), -5, -21, -45;
     -5, 59, -21, -45;
     -21, -21, 27, 3;
     -45, -45, 3, 171]

/-- On `SimpleGraph.pawGraph`, the directional derivative of Kemeny's constant along the bridge
edge `{2, 3}` equals `5 / 32`. -/
theorem kemenyEdgeDeriv_pawGraph_bridge :
    SimpleGraph.pawGraph.kemenyEdgeDeriv {s(2, 3)} = 5 / 32 := by
  have hd : SimpleGraph.pawGraph.degree 0 = 2 ∧ SimpleGraph.pawGraph.degree 1 = 2 ∧
      SimpleGraph.pawGraph.degree 2 = 3 ∧ SimpleGraph.pawGraph.degree 3 = 1 := by decide
  have hn2 : SimpleGraph.pawGraph.neighborFinset 2 = {0, 1, 3} := by decide
  have hn3 : SimpleGraph.pawGraph.neighborFinset 3 = {2} := by decide
  have h : SimpleGraph.pawGraph.kemenyEdgeDeriv {s(2, 3)} = ((5 / 32 : ℚ) : ℝ) := by
    refine kemenyEdgeDeriv_singleton_eq_of_intCore_connected SimpleGraph.pawGraph
      pawGraph_connected pawPseudoIntCore 192 (by decide) ?_ ?_ ?_ (by decide : (2 : Fin 4) ≠ 3)
      (5 / 32) ?_
    · ext i j; fin_cases i <;> fin_cases j <;> decide
    · intro u; fin_cases u <;> decide
    · intro u v; fin_cases u <;> fin_cases v <;> decide
    · simp only [Fin.sum_univ_four, hd, hn2, hn3]
      norm_num [pawPseudoIntCore, Finset.sum_insert, Finset.sum_singleton]
  simpa using h

/-- On `SimpleGraph.pawGraph`, increasing the weight of the bridge `{2, 3}` has a strictly
positive Kemeny edge derivative (`0 < SimpleGraph.pawGraph.kemenyEdgeDeriv {s(2, 3)}`). -/
theorem kemenyEdgeDeriv_pawGraph_bridge_pos :
    0 < SimpleGraph.pawGraph.kemenyEdgeDeriv {s(2, 3)} := by
  rw [kemenyEdgeDeriv_pawGraph_bridge]
  norm_num

/-- Transporting `kemenyEdgeDeriv_pawGraph_bridge` along `pawGraphIsoLollipop` gives `5 / 32` for
the far-edge Kemeny derivative of `SimpleGraph.lollipopGraph 3 1` ($L_{3, 1}$). -/
theorem kemenyEdgeDeriv_lollipopGraph_three_one_farEdge :
    (SimpleGraph.lollipopGraph 3 1).kemenyEdgeDeriv
      {SimpleGraph.lollipopFarEdge (by omega : 1 ≤ 3) (by omega : 1 ≤ 1)
        (by omega : 2 ≤ 3 + 1)} = 5 / 32 := by
  rw [← SimpleGraph.kemenyEdgeDeriv_lollipopGraphFin_farEdge (by omega) (by omega) (by omega),
    SimpleGraph.lollipopFarEdgeFin_def]
  change (SimpleGraph.lollipopGraphFin 3 1).kemenyEdgeDeriv
      {s(pawGraphIsoLollipopFin 2, pawGraphIsoLollipopFin 3)} = 5 / 32
  rw [pawGraphIsoLollipopFin.kemenyEdgeDeriv_singleton, kemenyEdgeDeriv_pawGraph_bridge]

end PawGraph

end Papers.arxiv_2211_01495
