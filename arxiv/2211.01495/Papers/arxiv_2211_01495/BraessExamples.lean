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

public import PaperLib.Combinatorics.DistanceSpectrum.Barbell
public import PaperLib.Combinatorics.ElectricalNetwork.KemenyPerturbation
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Papers.arxiv_2211_01495.RankOneUpdate
import Papers.arxiv_2211_01495.RationalCore

/-!
# Braess Paradox Examples for Kemeny's Constant (`fig:barbell` and `fig:almost_barbell`)

Formalizes the two concrete Braess-paradox examples from `arXiv:2211.01495v2`:

1. `fig:barbell`: On `SimpleGraph.barbellGraph 6 4 6` (`16` vertices, `35` edges), deleting the
   clique edge `{.inl 1, .inl 2}` strictly decreases Kemeny's constant from `4201 / 42` to
   `4961 / 51`, matching the positive edge derivative `6001 / 2205 > 0` (`3181 / 1156 > 0` at the
   resulting non-edge).
2. `fig:almost_barbell`: On the `13`-vertex almost-barbell graph `almostBarbellGraph`
   (`K_5 \ {0, 1}` bridged by `4-5-6-7-8` to `K_5`), `kemenyConstant = 6373 / 115` and the
   non-edge `{0, 1}` has positive Kemeny derivative `18049 / 7935 > 0`; adding `{0, 1}` yields
   `almostBarbellPlusEdge` isomorphic to `SimpleGraph.barbellGraph 5 3 5` and increases
   `kemenyConstant` to `3463 / 60`.

## Main declarations

- `Papers.arxiv_2211_01495.kemenyConstant_barbell646`
- `Papers.arxiv_2211_01495.kemenyEdgeDeriv_barbell646`
- `Papers.arxiv_2211_01495.kemenyConstant_barbell646_deleteEdge`
- `Papers.arxiv_2211_01495.kemenyEdgeDeriv_barbell646_deleteEdge`
- `Papers.arxiv_2211_01495.braess_paradox_barbell646`
- `Papers.arxiv_2211_01495.almostBarbellGraph`
- `Papers.arxiv_2211_01495.almostBarbellPlusEdge`
- `Papers.arxiv_2211_01495.almostBarbellPlusEdgeIsoBarbell`
- `Papers.arxiv_2211_01495.kemenyConstant_almostBarbellGraph`
- `Papers.arxiv_2211_01495.kemenyEdgeDeriv_almostBarbellGraph`
- `Papers.arxiv_2211_01495.kemenyConstant_almostBarbellPlusEdge`
- `Papers.arxiv_2211_01495.kemenyConstant_barbell535`
- `Papers.arxiv_2211_01495.braess_paradox_almostBarbellGraph`
-/

public section

open Finset Matrix

namespace Papers.arxiv_2211_01495

private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.Connected := by
  have : Nonempty W := ⟨e hG.nonempty.some⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  obtain ⟨w⟩ := hG.preconnected (e.symm x) (e.symm y)
  exact ⟨(w.map e.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩

/-! ### 1. Barbell Graph `B(6, 4, 6)` and Clique-Edge Deletion (`fig:barbell`) -/

section Barbell646

private def b646Adj (u v : Fin 16) : Bool :=
  u != v &&
    ((u.1 ≤ 5 && v.1 ≤ 5) ||
     (10 ≤ u.1 && 10 ≤ v.1) ||
     (u.1 == 0 && v.1 == 6) || (u.1 == 6 && v.1 == 0) ||
     (u.1 == 6 && v.1 == 7) || (u.1 == 7 && v.1 == 6) ||
     (u.1 == 7 && v.1 == 8) || (u.1 == 8 && v.1 == 7) ||
     (u.1 == 8 && v.1 == 9) || (u.1 == 9 && v.1 == 8) ||
     (u.1 == 9 && v.1 == 10) || (u.1 == 10 && v.1 == 9))

private def barbell646Fin : SimpleGraph (Fin 16) where
  Adj u v := b646Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelBarbell646FinAdj : DecidableRel barbell646Fin.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (b646Adj u v = true))

private def barbell646FinToSum (u : Fin 16) : Fin 6 ⊕ Fin 4 ⊕ Fin 6 :=
  if h5 : u.1 ≤ 5 then .inl ⟨u.1, by omega⟩
  else if h9 : u.1 ≤ 9 then .inr (.inl ⟨u.1 - 6, by omega⟩)
  else .inr (.inr ⟨u.1 - 10, by omega⟩)

private def sumToBarbell646Fin : Fin 6 ⊕ Fin 4 ⊕ Fin 6 → Fin 16
  | .inl a => ⟨a.1, by omega⟩
  | .inr (.inl i) => ⟨i.1 + 6, by omega⟩
  | .inr (.inr b) => ⟨b.1 + 10, by omega⟩

private def barbell646FinIso : barbell646Fin ≃g SimpleGraph.barbellGraph 6 4 6 where
  toFun := barbell646FinToSum
  invFun := sumToBarbell646Fin
  left_inv u := by fin_cases u <;> rfl
  right_inv v := by
    rcases v with a | (i | b)
    · fin_cases a <;> rfl
    · fin_cases i <;> rfl
    · fin_cases b <;> rfl
  map_rel_iff' {u v} := by fin_cases u <;> decide +revert

private lemma connected_barbell646Fin : barbell646Fin.Connected :=
  connected_of_iso barbell646FinIso.symm (SimpleGraph.connected_barbellGraph (by omega) (by omega))

private def b646Deg (u : Fin 16) : ℤ :=
  if u.1 = 0 ∨ u.1 = 10 then 6 else if 6 ≤ u.1 ∧ u.1 ≤ 9 then 2 else 5

private lemma b646_deg_eq (u : Fin 16) : (barbell646Fin.degree u : ℤ) = b646Deg u := by
  fin_cases u <;> decide

private lemma b646_sumDeg_eq : (∑ w : Fin 16, (barbell646Fin.degree w : ℤ)) = 70 := by
  simp only [b646_deg_eq]; decide

private def b646NbList (u : Fin 16) : List (Fin 16) :=
  if u.1 = 0 then [1, 2, 3, 4, 5, 6]
  else if u.1 ≤ 5 then ([0, 1, 2, 3, 4, 5] : List (Fin 16)).erase u
  else if u.1 = 6 then [0, 7] else if u.1 = 7 then [6, 8]
  else if u.1 = 8 then [7, 9] else if u.1 = 9 then [8, 10]
  else if u.1 = 10 then [9, 11, 12, 13, 14, 15]
  else ([10, 11, 12, 13, 14, 15] : List (Fin 16)).erase u

private lemma b646_nb_eq (u : Fin 16) :
    barbell646Fin.neighborFinset u = (b646NbList u).toFinset := by fin_cases u <;> decide

private def b646Block (u : Fin 16) : Fin 8 :=
  if u.1 = 0 then 1 else if u.1 ≤ 5 then 0
  else if h9 : u.1 ≤ 9 then ⟨u.1 - 4, by omega⟩ else if u.1 = 10 then 6 else 7

private def E8 : Fin 8 → Fin 8 → ℤ :=
  ![![4409, 3639, 2001, 447, -1023, -2409, -3711, -3921],
    ![3639, 3849, 2211, 657, -813, -2199, -3501, -3711],
    ![2001, 2211, 3513, 1959, 489, -897, -2199, -2409],
    ![447, 657, 1959, 3345, 1875, 489, -813, -1023],
    ![-1023, -813, 489, 1875, 3345, 1959, 657, 447],
    ![-2409, -2199, -897, 489, 1959, 3513, 2211, 2001],
    ![-3711, -3501, -2199, -813, 657, 2211, 3849, 3639],
    ![-3921, -3711, -2409, -1023, 447, 2001, 3639, 4409]]

private def M646 : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun u v ↦
  if u ≠ v ∧ ((b646Block u = 0 ∧ b646Block v = 0) ∨ (b646Block u = 7 ∧ b646Block v = 7))
  then 3919 else E8 (b646Block u) (b646Block v)

private lemma M646_symm : M646.IsSymm := by
  ext u v; simp only [M646, Matrix.transpose_apply, Matrix.of_apply]; revert u v; decide

private lemma M646_deg :
    ∀ u : Fin 16, ∑ w : Fin 16, M646 u w * (barbell646Fin.degree w : ℤ) = 0 := by
  intro u; simp only [b646_deg_eq]; fin_cases u <;> decide

private lemma M646_LM : ∀ u v : Fin 16,
    ((barbell646Fin.degree u : ℤ) * M646 u v -
      ∑ w ∈ barbell646Fin.neighborFinset u, M646 w v) *
        (∑ w : Fin 16, (barbell646Fin.degree w : ℤ)) =
      (2940 : ℤ) *
        ((if u = v then ∑ w : Fin 16, (barbell646Fin.degree w : ℤ) else 0) -
          (barbell646Fin.degree u : ℤ)) := by
  intro u v; rw [b646_sumDeg_eq]; simp only [b646_deg_eq, b646_nb_eq]
  fin_cases u <;> decide +revert

private def b646DelAdj (u v : Fin 16) : Bool :=
  b646Adj u v && !((u.1 == 1 && v.1 == 2) || (u.1 == 2 && v.1 == 1))

private def barbell646DelFin : SimpleGraph (Fin 16) where
  Adj u v := b646DelAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelBarbell646DelFinAdj : DecidableRel barbell646DelFin.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (b646DelAdj u v = true))

private def barbell646DelFinIso :
    barbell646DelFin ≃g (SimpleGraph.barbellGraph 6 4 6).deleteEdges {s(.inl 1, .inl 2)} where
  toEquiv := barbell646FinIso.toEquiv
  map_rel_iff' {u v} := by
    rw [SimpleGraph.deleteEdges_adj]
    change ((SimpleGraph.barbellGraph 6 4 6).Adj (barbell646FinIso u) (barbell646FinIso v) ∧
      s(barbell646FinIso u, barbell646FinIso v) ∉ ({s(.inl 1, .inl 2)} : Set _)) ↔
      barbell646DelFin.Adj u v
    rw [barbell646FinIso.map_rel_iff]
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    have h1 : barbell646FinIso 1 = .inl 1 := rfl
    have h2 : barbell646FinIso 2 = .inl 2 := rfl
    rw [← h1, ← h2]
    simp only [barbell646FinIso.injective.eq_iff]
    change (b646Adj u v = true ∧ ¬ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))) ↔
      b646DelAdj u v = true
    fin_cases u <;> decide +revert

private lemma connected_barbell646DelFin : barbell646DelFin.Connected := by
  have hreach : ∀ u : Fin 16, barbell646DelFin.Reachable 0 u := by
    intro u
    have h07 : barbell646DelFin.Reachable 0 7 :=
      (SimpleGraph.Adj.reachable (by decide) : barbell646DelFin.Reachable 0 6).trans
        (SimpleGraph.Adj.reachable (by decide))
    have h08 : barbell646DelFin.Reachable 0 8 := h07.trans (SimpleGraph.Adj.reachable (by decide))
    have h09 : barbell646DelFin.Reachable 0 9 := h08.trans (SimpleGraph.Adj.reachable (by decide))
    have h010 : barbell646DelFin.Reachable 0 10 :=
      h09.trans (SimpleGraph.Adj.reachable (by decide))
    fin_cases u <;> first
      | exact SimpleGraph.Reachable.refl _ | exact SimpleGraph.Adj.reachable (by decide)
      | exact h07 | exact h08 | exact h09 | exact h010
      | exact h010.trans (SimpleGraph.Adj.reachable (by decide))
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)

private def b646DelDeg (u : Fin 16) : ℤ :=
  if u.1 = 0 ∨ u.1 = 10 then 6 else if u.1 = 1 ∨ u.1 = 2 then 4
  else if 6 ≤ u.1 ∧ u.1 ≤ 9 then 2 else 5

private lemma b646Del_deg_eq (u : Fin 16) : (barbell646DelFin.degree u : ℤ) = b646DelDeg u := by
  fin_cases u <;> decide

private lemma b646Del_sumDeg_eq : (∑ w : Fin 16, (barbell646DelFin.degree w : ℤ)) = 68 := by
  simp only [b646Del_deg_eq]; decide

private def b646DelNbList (u : Fin 16) : List (Fin 16) :=
  if u.1 = 1 ∨ u.1 = 2 then [0, 3, 4, 5] else b646NbList u

private lemma b646Del_nb_eq (u : Fin 16) :
    barbell646DelFin.neighborFinset u = (b646DelNbList u).toFinset := by fin_cases u <;> decide

private def b646DelBlock (u : Fin 16) : Fin 9 :=
  if u.1 = 0 then 0 else if u.1 ≤ 2 then 1 else if u.1 ≤ 5 then 2
  else if h10 : u.1 ≤ 10 then ⟨u.1 - 3, by omega⟩ else 8

private def E9 : Fin 9 → Fin 9 → ℤ :=
  ![![9594, 9135, 9118, 5616, 1842, -1728, -5094, -8256, -8766],
    ![9135, 11277, 9815, 5157, 1383, -2187, -5553, -8715, -9225],
    ![9118, 9815, 10954, 5140, 1366, -2204, -5570, -8732, -9242],
    ![5616, 5157, 5140, 8574, 4800, 1230, -2136, -5298, -5808],
    ![1842, 1383, 1366, 4800, 7962, 4392, 1026, -2136, -2646],
    ![-1728, -2187, -2204, 1230, 4392, 7758, 4392, 1230, 720],
    ![-5094, -5553, -5570, -2136, 1026, 4392, 7962, 4800, 4290],
    ![-8256, -8715, -8732, -5298, -2136, 1230, 4800, 8574, 8064],
    ![-8766, -9225, -9242, -5808, -2646, 720, 4290, 8064, 9866]]

private def M646Del : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun u v ↦
  if u ≠ v ∧ b646DelBlock u = b646DelBlock v then
    if b646DelBlock u = 1 then 9543
    else if b646DelBlock u = 2 then 9798
    else if b646DelBlock u = 8 then 8710
    else E9 (b646DelBlock u) (b646DelBlock v)
  else E9 (b646DelBlock u) (b646DelBlock v)

private lemma M646Del_symm : M646Del.IsSymm := by
  ext u v; simp only [M646Del, Matrix.transpose_apply, Matrix.of_apply]; revert u v; decide

private lemma M646Del_deg :
    ∀ u : Fin 16, ∑ w : Fin 16, M646Del u w * (barbell646DelFin.degree w : ℤ) = 0 := by
  intro u; simp only [b646Del_deg_eq]; fin_cases u <;> decide

private lemma M646Del_LM : ∀ u v : Fin 16,
    ((barbell646DelFin.degree u : ℤ) * M646Del u v -
      ∑ w ∈ barbell646DelFin.neighborFinset u, M646Del w v) *
        (∑ w : Fin 16, (barbell646DelFin.degree w : ℤ)) =
      (6936 : ℤ) *
        ((if u = v then ∑ w : Fin 16, (barbell646DelFin.degree w : ℤ) else 0) -
          (barbell646DelFin.degree u : ℤ)) := by
  intro u v
  rw [b646Del_sumDeg_eq]
  simp only [b646Del_deg_eq, b646Del_nb_eq]
  fin_cases u <;> decide +revert

/-- `SimpleGraph.barbellGraph 6 4 6` is connected. -/
theorem connected_barbell646 : (SimpleGraph.barbellGraph 6 4 6).Connected :=
  SimpleGraph.connected_barbellGraph (by omega) (by omega)

/-- The clique pair `{.inl 1, .inl 2}` is an edge of `SimpleGraph.barbellGraph 6 4 6`. -/
theorem barbell646_adj_cliqueEdge :
    (SimpleGraph.barbellGraph 6 4 6).Adj (.inl 1) (.inl 2) := by
  simp

/-- Deleting the clique edge `{.inl 1, .inl 2}` from `SimpleGraph.barbellGraph 6 4 6` preserves
connectivity. -/
theorem connected_barbell646_deleteEdge :
    ((SimpleGraph.barbellGraph 6 4 6).deleteEdges {s(.inl 1, .inl 2)}).Connected :=
  connected_of_iso barbell646DelFinIso connected_barbell646DelFin

/-- `{.inl 1, .inl 2}` is a non-edge after deleting it from `SimpleGraph.barbellGraph 6 4 6`. -/
theorem not_adj_barbell646_deleteEdge :
    ¬ ((SimpleGraph.barbellGraph 6 4 6).deleteEdges {s(.inl 1, .inl 2)}).Adj (.inl 1) (.inl 2) := by
  simp

/-- Kemeny's constant of `SimpleGraph.barbellGraph 6 4 6` is `4201 / 42`. -/
theorem kemenyConstant_barbell646 :
    (SimpleGraph.barbellGraph 6 4 6).kemenyConstant = 4201 / 42 := by
  have hk_fin : barbell646Fin.kemenyConstant = ((4201 / 42 : ℚ) : ℝ) := by
    refine kemenyConstant_eq_of_intCore barbell646Fin connected_barbell646Fin M646 2940
      (by omega) M646_symm M646_deg M646_LM (4201 / 42) ?_
    have hnum : (4201 / 42 : ℚ).num = 4201 := by norm_num
    have hden : (4201 / 42 : ℚ).den = 42 := by norm_num
    rw [hnum, hden]
    simp only [b646_deg_eq]; decide
  have hiso := SimpleGraph.Iso.kemenyConstant_eq barbell646FinIso connected_barbell646Fin
  rw [hiso, hk_fin]
  norm_num

/-- The Kemeny edge derivative at clique edge `{.inl 1, .inl 2}` of
`SimpleGraph.barbellGraph 6 4 6` is `6001 / 2205`. -/
theorem kemenyEdgeDeriv_barbell646 :
    (SimpleGraph.barbellGraph 6 4 6).kemenyEdgeDeriv {s(.inl 1, .inl 2)} = 6001 / 2205 := by
  have hd_fin : barbell646Fin.kemenyEdgeDeriv {s(1, 2)} = ((6001 / 2205 : ℚ) : ℝ) := by
    refine kemenyEdgeDeriv_singleton_eq_of_intCore_connected barbell646Fin
      connected_barbell646Fin M646 2940 (by omega) M646_symm M646_deg M646_LM
      (by decide) (6001 / 2205) ?_
    have hnum : (6001 / 2205 : ℚ).num = 6001 := by norm_num
    have hden : (6001 / 2205 : ℚ).den = 2205 := by norm_num
    rw [hnum, hden]
    simp only [b646_deg_eq, b646_nb_eq]; decide
  have hiso := SimpleGraph.Iso.kemenyEdgeDeriv_singleton barbell646FinIso 1 2
  have h1 : barbell646FinIso 1 = .inl 1 := rfl
  have h2 : barbell646FinIso 2 = .inl 2 := rfl
  rw [h1, h2] at hiso
  rw [hiso, hd_fin]
  norm_num

/-- Deleting clique edge `{.inl 1, .inl 2}` from `SimpleGraph.barbellGraph 6 4 6` gives Kemeny's
constant `4961 / 51`. -/
theorem kemenyConstant_barbell646_deleteEdge :
    ((SimpleGraph.barbellGraph 6 4 6).deleteEdges {s(.inl 1, .inl 2)}).kemenyConstant =
      4961 / 51 := by
  have hk_fin : barbell646DelFin.kemenyConstant = ((4961 / 51 : ℚ) : ℝ) := by
    refine kemenyConstant_eq_of_intCore barbell646DelFin connected_barbell646DelFin M646Del 6936
      (by omega) M646Del_symm M646Del_deg M646Del_LM (4961 / 51) ?_
    have hnum : (4961 / 51 : ℚ).num = 4961 := by norm_num
    have hden : (4961 / 51 : ℚ).den = 51 := by norm_num
    rw [hnum, hden]
    simp only [b646Del_deg_eq]; decide
  have hiso := SimpleGraph.Iso.kemenyConstant_eq barbell646DelFinIso connected_barbell646DelFin
  rw [hiso, hk_fin]
  norm_num

/-- On `(SimpleGraph.barbellGraph 6 4 6).deleteEdges {s(.inl 1, .inl 2)}`, the Kemeny edge
derivative at the deleted non-edge `{.inl 1, .inl 2}` is `3181 / 1156`. -/
theorem kemenyEdgeDeriv_barbell646_deleteEdge :
    ((SimpleGraph.barbellGraph 6 4 6).deleteEdges {s(.inl 1, .inl 2)}).kemenyEdgeDeriv
        {s(.inl 1, .inl 2)} = 3181 / 1156 := by
  classical
  have hd_fin : barbell646DelFin.kemenyEdgeDeriv {s(1, 2)} = ((3181 / 1156 : ℚ) : ℝ) := by
    refine kemenyEdgeDeriv_singleton_eq_of_intCore_connected barbell646DelFin
      connected_barbell646DelFin M646Del 6936 (by omega) M646Del_symm M646Del_deg M646Del_LM
      (by decide) (3181 / 1156) ?_
    have hnum : (3181 / 1156 : ℚ).num = 3181 := by norm_num
    have hden : (3181 / 1156 : ℚ).den = 1156 := by norm_num
    rw [hnum, hden]
    simp only [b646Del_deg_eq, b646Del_nb_eq]; decide
  have hiso := SimpleGraph.Iso.kemenyEdgeDeriv_singleton barbell646DelFinIso 1 2
  have h1 : barbell646DelFinIso 1 = .inl 1 := rfl
  have h2 : barbell646DelFinIso 2 = .inl 2 := rfl
  rw [h1, h2] at hiso
  rw [SimpleGraph.kemenyEdgeDeriv_congr_decidable _ _ _, hiso, hd_fin]
  norm_num

/-- **Braess paradox on `fig:barbell`**: removing clique edge `{.inl 1, .inl 2}` from
`SimpleGraph.barbellGraph 6 4 6` strictly decreases Kemeny's constant (`4961 / 51 < 4201 / 42`),
consistent with the positive Kemeny edge derivative `6001 / 2205 > 0` (and `3181 / 1156 > 0` on
the edge-deleted graph). -/
theorem braess_paradox_barbell646 :
    ((SimpleGraph.barbellGraph 6 4 6).deleteEdges {s(.inl 1, .inl 2)}).kemenyConstant <
        (SimpleGraph.barbellGraph 6 4 6).kemenyConstant ∧
      0 < (SimpleGraph.barbellGraph 6 4 6).kemenyEdgeDeriv {s(.inl 1, .inl 2)} ∧
      0 < ((SimpleGraph.barbellGraph 6 4 6).deleteEdges {s(.inl 1, .inl 2)}).kemenyEdgeDeriv
        {s(.inl 1, .inl 2)} := by
  rw [kemenyConstant_barbell646_deleteEdge, kemenyConstant_barbell646,
    kemenyEdgeDeriv_barbell646, kemenyEdgeDeriv_barbell646_deleteEdge]
  norm_num

end Barbell646

/-! ### 2. Almost-Barbell Graph and Adding `{0, 1}` (`fig:almost_barbell`) -/

section AlmostBarbell

/-- The `13`-vertex almost-barbell graph (`fig:almost_barbell` in `arXiv:2211.01495v2`), formed by
joining `K_5 \ {0, 1}` (`0..4`) via bridge path `4-5-6-7-8` to `K_5` (`8..12`). -/
def almostBarbellGraph : SimpleGraph (Fin 13) where
  Adj u v :=
    u ≠ v ∧
      (((u.1 ≤ 4 ∧ v.1 ≤ 4) ∧ ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
       (8 ≤ u.1 ∧ 8 ≤ v.1) ∨
       ((4 ≤ u.1 ∧ u.1 ≤ 8) ∧ (4 ≤ v.1 ∧ v.1 ≤ 8) ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)))
  symm := ⟨by decide⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `almostBarbellGraph`. -/
theorem almostBarbellGraph_def :
    almostBarbellGraph =
      { Adj := fun u v ↦
          u ≠ v ∧
            (((u.1 ≤ 4 ∧ v.1 ≤ 4) ∧ ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
             (8 ≤ u.1 ∧ 8 ≤ v.1) ∨
             ((4 ≤ u.1 ∧ u.1 ≤ 8) ∧ (4 ≤ v.1 ∧ v.1 ≤ 8) ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)))
        symm := ⟨by decide⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `almostBarbellGraph`. -/
@[simp] theorem almostBarbellGraph_adj (u v : Fin 13) :
    almostBarbellGraph.Adj u v ↔
      u ≠ v ∧
        (((u.1 ≤ 4 ∧ v.1 ≤ 4) ∧ ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
         (8 ≤ u.1 ∧ 8 ≤ v.1) ∨
         ((4 ≤ u.1 ∧ u.1 ≤ 8) ∧ (4 ≤ v.1 ∧ v.1 ≤ 8) ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))) := by
  rfl

/-- Decidable adjacency for `almostBarbellGraph`. -/
instance instDecidableRelAlmostBarbellGraphAdj : DecidableRel almostBarbellGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (almostBarbellGraph_adj u v).symm

/-- The graph obtained from `almostBarbellGraph` by adding the missing clique edge `{0, 1}`. -/
def almostBarbellPlusEdge : SimpleGraph (Fin 13) where
  Adj u v := almostBarbellGraph.Adj u v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional unfolding of `almostBarbellPlusEdge`. -/
theorem almostBarbellPlusEdge_def :
    almostBarbellPlusEdge =
      { Adj := fun u v ↦ almostBarbellGraph.Adj u v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
        symm := ⟨by decide⟩
        loopless := ⟨by decide⟩ } := by rfl

/-- Adjacency characterization for `almostBarbellPlusEdge`. -/
@[simp] theorem almostBarbellPlusEdge_adj (u v : Fin 13) :
    almostBarbellPlusEdge.Adj u v ↔
      almostBarbellGraph.Adj u v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by rfl

/-- Decidable adjacency for `almostBarbellPlusEdge`. -/
instance instDecidableRelAlmostBarbellPlusEdgeAdj : DecidableRel almostBarbellPlusEdge.Adj :=
  fun u v ↦ decidable_of_iff _ (almostBarbellPlusEdge_adj u v).symm

private def almostPlusToSum (u : Fin 13) : Fin 5 ⊕ Fin 3 ⊕ Fin 5 :=
  if h3 : u.1 ≤ 3 then .inl ⟨u.1 + 1, by omega⟩
  else if u.1 = 4 then .inl 0
  else if h7 : u.1 ≤ 7 then .inr (.inl ⟨u.1 - 5, by omega⟩)
  else .inr (.inr ⟨u.1 - 8, by omega⟩)

private def sumToAlmostPlus : Fin 5 ⊕ Fin 3 ⊕ Fin 5 → Fin 13
  | .inl a => if a.1 = 0 then 4 else ⟨a.1 - 1, by omega⟩
  | .inr (.inl i) => ⟨i.1 + 5, by omega⟩
  | .inr (.inr b) => ⟨b.1 + 8, by omega⟩

/-- Adding `{0, 1}` to `almostBarbellGraph` produces `SimpleGraph.barbellGraph 5 3 5`. -/
def almostBarbellPlusEdgeIsoBarbell :
    almostBarbellPlusEdge ≃g SimpleGraph.barbellGraph 5 3 5 where
  toFun := almostPlusToSum
  invFun := sumToAlmostPlus
  left_inv u := by fin_cases u <;> rfl
  right_inv v := by
    rcases v with a | (i | b)
    · fin_cases a <;> rfl
    · fin_cases i <;> rfl
    · fin_cases b <;> rfl
  map_rel_iff' {u v} := by fin_cases u <;> decide +revert

private def abDeg (u : Fin 13) : ℤ :=
  if u.1 ≤ 1 then 3 else if u.1 = 4 ∨ u.1 = 8 then 5
  else if 5 ≤ u.1 ∧ u.1 ≤ 7 then 2 else 4

private lemma ab_deg_eq (u : Fin 13) : (almostBarbellGraph.degree u : ℤ) = abDeg u := by
  fin_cases u <;> decide

private lemma ab_sumDeg_eq : (∑ w : Fin 13, (almostBarbellGraph.degree w : ℤ)) = 46 := by
  simp only [ab_deg_eq]; decide

private def abPlusDeg (u : Fin 13) : ℤ :=
  if u.1 = 4 ∨ u.1 = 8 then 5 else if 5 ≤ u.1 ∧ u.1 ≤ 7 then 2 else 4

private lemma abPlus_deg_eq (u : Fin 13) : (almostBarbellPlusEdge.degree u : ℤ) = abPlusDeg u := by
  fin_cases u <;> decide

private def abNbList (u : Fin 13) : List (Fin 13) :=
  if u.1 ≤ 1 then [2, 3, 4]
  else if u.1 ≤ 3 then ([0, 1, 2, 3, 4] : List (Fin 13)).erase u
  else if u.1 = 4 then [0, 1, 2, 3, 5]
  else if u.1 = 5 then [4, 6] else if u.1 = 6 then [5, 7] else if u.1 = 7 then [6, 8]
  else if u.1 = 8 then [7, 9, 10, 11, 12]
  else ([8, 9, 10, 11, 12] : List (Fin 13)).erase u

private lemma ab_nb_eq (u : Fin 13) :
    almostBarbellGraph.neighborFinset u = (abNbList u).toFinset := by fin_cases u <;> decide

private def abBlock (u : Fin 13) : Fin 8 :=
  if u.1 ≤ 1 then 0 else if u.1 ≤ 3 then 1
  else if h8 : u.1 ≤ 8 then ⟨u.1 - 2, by omega⟩ else 7

private def Eab : Fin 8 → Fin 8 → ℤ :=
  ![![23339, 19038, 17106, 7791, -834, -8769, -16014, -17394],
    ![19038, 22143, 17037, 7722, -903, -8838, -16083, -17463],
    ![17106, 17037, 18279, 8964, 339, -7596, -14841, -16221],
    ![7791, 7722, 8964, 15519, 6894, -1041, -8286, -9666],
    ![-834, -903, 339, 6894, 14139, 6204, -1041, -2421],
    ![-8769, -8838, -7596, -1041, 6204, 14139, 6894, 5514],
    ![-16014, -16083, -14841, -8286, -1041, 6894, 15519, 14139],
    ![-17394, -17463, -16221, -9666, -2421, 5514, 14139, 19107]]

private def Mab : Matrix (Fin 13) (Fin 13) ℤ := Matrix.of fun u v ↦
  if u ≠ v ∧ abBlock u = abBlock v then
    if abBlock u = 0 then 18049
    else if abBlock u = 1 then 18969
    else if abBlock u = 7 then 15933
    else Eab (abBlock u) (abBlock v)
  else Eab (abBlock u) (abBlock v)

private lemma Mab_symm : Mab.IsSymm := by
  ext u v; simp only [Mab, Matrix.transpose_apply, Matrix.of_apply]; revert u v; decide

private lemma Mab_deg :
    ∀ u : Fin 13, ∑ w : Fin 13, Mab u w * (almostBarbellGraph.degree w : ℤ) = 0 := by
  intro u; simp only [ab_deg_eq]; fin_cases u <;> decide

private lemma Mab_LM : ∀ u v : Fin 13,
    ((almostBarbellGraph.degree u : ℤ) * Mab u v -
      ∑ w ∈ almostBarbellGraph.neighborFinset u, Mab w v) *
        (∑ w : Fin 13, (almostBarbellGraph.degree w : ℤ)) =
      (15870 : ℤ) *
        ((if u = v then ∑ w : Fin 13, (almostBarbellGraph.degree w : ℤ) else 0) -
          (almostBarbellGraph.degree u : ℤ)) := by
  intro u v; rw [ab_sumDeg_eq]; simp only [ab_deg_eq, ab_nb_eq]; fin_cases u <;> decide +revert

/-- `{0, 1}` is a non-edge of `almostBarbellGraph`. -/
theorem almostBarbellGraph_not_adj_zero_one : ¬ almostBarbellGraph.Adj 0 1 := by decide

/-- `almostBarbellGraph` is connected. -/
theorem connected_almostBarbellGraph : almostBarbellGraph.Connected := by
  have hreach : ∀ u : Fin 13, almostBarbellGraph.Reachable 4 u := by
    intro u
    have h46 : almostBarbellGraph.Reachable 4 6 :=
      (SimpleGraph.Adj.reachable (by decide) : almostBarbellGraph.Reachable 4 5).trans
        (SimpleGraph.Adj.reachable (by decide))
    have h47 : almostBarbellGraph.Reachable 4 7 := h46.trans (SimpleGraph.Adj.reachable (by decide))
    have h48 : almostBarbellGraph.Reachable 4 8 := h47.trans (SimpleGraph.Adj.reachable (by decide))
    fin_cases u <;> first
      | exact SimpleGraph.Reachable.refl _ | exact SimpleGraph.Adj.reachable (by decide)
      | exact h46 | exact h47 | exact h48
      | exact h48.trans (SimpleGraph.Adj.reachable (by decide))
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)

/-- Kemeny's constant of `almostBarbellGraph` is `6373 / 115`. -/
theorem kemenyConstant_almostBarbellGraph :
    almostBarbellGraph.kemenyConstant = 6373 / 115 := by
  have hk : almostBarbellGraph.kemenyConstant = ((6373 / 115 : ℚ) : ℝ) := by
    refine kemenyConstant_eq_of_intCore almostBarbellGraph connected_almostBarbellGraph Mab 15870
      (by omega) Mab_symm Mab_deg Mab_LM (6373 / 115) ?_
    have hnum : (6373 / 115 : ℚ).num = 6373 := by norm_num
    have hden : (6373 / 115 : ℚ).den = 115 := by norm_num
    rw [hnum, hden]
    simp only [ab_deg_eq]; decide
  rw [hk]; norm_num

/-- The Kemeny edge derivative of `almostBarbellGraph` at the missing clique edge `{0, 1}` is
`18049 / 7935`. -/
theorem kemenyEdgeDeriv_almostBarbellGraph :
    almostBarbellGraph.kemenyEdgeDeriv {s(0, 1)} = 18049 / 7935 := by
  have hd : almostBarbellGraph.kemenyEdgeDeriv {s(0, 1)} = ((18049 / 7935 : ℚ) : ℝ) := by
    refine kemenyEdgeDeriv_singleton_eq_of_intCore_connected almostBarbellGraph
      connected_almostBarbellGraph Mab 15870 (by omega) Mab_symm Mab_deg Mab_LM
      (by decide) (18049 / 7935) ?_
    have hnum : (18049 / 7935 : ℚ).num = 18049 := by norm_num
    have hden : (18049 / 7935 : ℚ).den = 7935 := by norm_num
    rw [hnum, hden]
    simp only [ab_deg_eq, ab_nb_eq]; decide
  rw [hd]; norm_num

/-- Adding `{0, 1}` to `almostBarbellGraph` preserves connectivity. -/
theorem connected_almostBarbellPlusEdge : almostBarbellPlusEdge.Connected :=
  connected_of_iso almostBarbellPlusEdgeIsoBarbell.symm
    (SimpleGraph.connected_barbellGraph (by omega) (by omega))

/-- By the rank-one edge-addition update formula, adding `{0, 1}` to `almostBarbellGraph` yields
`almostBarbellPlusEdge.kemenyConstant = 3463 / 60`. -/
theorem kemenyConstant_almostBarbellPlusEdge :
    almostBarbellPlusEdge.kemenyConstant = 3463 / 60 := by
  have hk : almostBarbellPlusEdge.kemenyConstant = ((3463 / 60 : ℚ) : ℝ) := by
    refine kemenyConstant_addEdge_of_intCore almostBarbellGraph almostBarbellPlusEdge
      connected_almostBarbellGraph Mab 15870 (by omega) Mab_symm Mab_deg Mab_LM
      (x := 0) (y := 1) (by decide) almostBarbellGraph_not_adj_zero_one
      almostBarbellPlusEdge_adj (3463 / 60) (by decide) ?_
    have hnum : (3463 / 60 : ℚ).num = 3463 := by norm_num
    have hden : (3463 / 60 : ℚ).den = 60 := by norm_num
    rw [ab_sumDeg_eq, hnum, hden]
    simp only [abPlus_deg_eq]; decide
  rw [hk]; norm_num

/-- Kemeny's constant of `SimpleGraph.barbellGraph 5 3 5` is `3463 / 60`. -/
theorem kemenyConstant_barbell535 :
    (SimpleGraph.barbellGraph 5 3 5).kemenyConstant = 3463 / 60 := by
  have hiso := SimpleGraph.Iso.kemenyConstant_eq almostBarbellPlusEdgeIsoBarbell
    connected_almostBarbellPlusEdge
  rw [hiso, kemenyConstant_almostBarbellPlusEdge]

/-- **Braess paradox on `fig:almost_barbell`**: adding the missing clique edge `{0, 1}` to
`almostBarbellGraph` strictly increases Kemeny's constant (`6373 / 115 < 3463 / 60`), matching the
positive Kemeny edge derivative `18049 / 7935 > 0`. -/
theorem braess_paradox_almostBarbellGraph :
    almostBarbellGraph.kemenyConstant < almostBarbellPlusEdge.kemenyConstant ∧
      almostBarbellGraph.kemenyConstant < (SimpleGraph.barbellGraph 5 3 5).kemenyConstant ∧
      0 < almostBarbellGraph.kemenyEdgeDeriv {s(0, 1)} := by
  rw [kemenyConstant_almostBarbellGraph, kemenyConstant_almostBarbellPlusEdge,
    kemenyConstant_barbell535, kemenyEdgeDeriv_almostBarbellGraph]
  norm_num

end AlmostBarbell

end Papers.arxiv_2211_01495
