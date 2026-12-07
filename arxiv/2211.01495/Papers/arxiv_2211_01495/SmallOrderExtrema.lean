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
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star

import Papers.arxiv_2211_01495.RationalCore
import Papers.arxiv_2211_01495.TraceSumsAndBounds

/-!
# Four-Vertex Path Benchmarks, `Fin 4` Classification, and `n = 4` Kemeny Extrema

Formalization of the four-vertex path examples, complete `4`-vertex connected-graph
classification, unconditional `n = 4` Kemeny edge-derivative extrema (`-32 / 9` and `4 / 9`), and
refutation of `L_{3, n - 3}` maximality at `n = 4` from *On the Edge Derivative of the Normalized
Laplacian with Applications to Kemeny's Constant* (`arXiv:2211.01495v2`), under standard Lean
axioms: `PathGraphFour` (`pathGraph 4` / `L_{2, 2}`), `FinFourClassification` (`6` connected
`Fin 4` prototypes, integer-core derivatives, `maxKemenyEdgeDeriv 4`, `minKemenyEdgeDeriv 4`),
and `LollipopThreeOneRefutation` (`L_{3, 1}` at `5 / 32 < 4 / 9`).
-/

public section

noncomputable section

open Finset Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2211_01495

/-! ### 1. Four-Vertex Bipartite Path (`pathGraph 4` / `L_{2, 2}`): Non-Edges and Kemeny Values -/

section PathGraphFour

/-- The four-vertex path graph `SimpleGraph.pathGraph 4` is connected. -/
theorem pathGraph_four_connected : (SimpleGraph.pathGraph 4).Connected := by
  have h01 : (SimpleGraph.pathGraph 4).Adj 0 1 := by decide
  have h12 : (SimpleGraph.pathGraph 4).Adj 1 2 := by decide
  have h23 : (SimpleGraph.pathGraph 4).Adj 2 3 := by decide
  have hreach0 : ∀ u : Fin 4, (SimpleGraph.pathGraph 4).Reachable 0 u := fun u ↦ by
    fin_cases u; exacts [.refl _, h01.reachable, h01.reachable.trans h12.reachable,
      (h01.reachable.trans h12.reachable).trans h23.reachable]
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

/-- Explicit bipartition of `SimpleGraph.pathGraph 4` into parts `{0, 2}` and `{1, 3}`, with
three edges `{0, 1}`, `{1, 2}`, and `{2, 3}`. -/
theorem pathGraph_four_isBipartiteWith :
    (SimpleGraph.pathGraph 4).IsBipartiteWith ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4)) ∧
    (SimpleGraph.pathGraph 4).edgeFinset.card = 3 := by
  refine ⟨⟨Set.disjoint_left.mpr fun u hu hv ↦ by fin_cases u <;> simp_all, ?_⟩, by decide⟩
  intro u v hadj; fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj]

/-- On `SimpleGraph.pathGraph 4`, the normalized Laplacian edge derivative at `λ = 2` along the
same-part non-edge `{0, 2}` equals `-2 / 3`. -/
theorem normLapEdgeDeriv_pathGraph_four_same_part_two :
    (SimpleGraph.pathGraph 4).normLapEdgeDeriv {s(0, 2)} 2 = -2 / 3 := by
  obtain ⟨hbip, hcard⟩ := pathGraph_four_isBipartiteWith
  rw [normLapEdgeDeriv_two_isBipartiteWith_same_part pathGraph_four_connected hbip
    (by decide : (0 : Fin 4) ≠ 2) (by simp) (by simp), hcard]; norm_num

/-- On `SimpleGraph.pathGraph 4`, the normalized Laplacian edge derivative at `λ = 2` along the
different-part non-edge `{0, 3}` equals `0`. -/
theorem normLapEdgeDeriv_pathGraph_four_diff_part_two :
    (SimpleGraph.pathGraph 4).normLapEdgeDeriv {s(0, 3)} 2 = 0 :=
  normLapEdgeDeriv_two_isBipartiteWith_diff_part pathGraph_four_connected
    pathGraph_four_isBipartiteWith.1 (by simp) (by simp)

private def pathFourEigenvalue : Fin 4 → ℝ := ![2, 3 / 2, 1 / 2, 0]
private def pathFourEigenvector : Fin 4 → EuclideanSpace ℝ (Fin 4)
  | 0 => WithLp.toLp 2 ![1, -Real.sqrt 2, Real.sqrt 2, -1]
  | 1 => WithLp.toLp 2 ![Real.sqrt 2, -1, -1, Real.sqrt 2]
  | 2 => WithLp.toLp 2 ![Real.sqrt 2, 1, -1, -Real.sqrt 2]
  | 3 => WithLp.toLp 2 ![1, Real.sqrt 2, Real.sqrt 2, 1]
private lemma pathGraph_four_degrees :
    (SimpleGraph.pathGraph 4).degree 0 = 1 ∧ (SimpleGraph.pathGraph 4).degree 1 = 2 ∧
    (SimpleGraph.pathGraph 4).degree 2 = 2 ∧ (SimpleGraph.pathGraph 4).degree 3 = 1 := by decide
private lemma pathGraph_four_normLapMatrix_eq :
    (SimpleGraph.pathGraph 4).normLapMatrix =
      !![(1 : ℝ), -(Real.sqrt 2)⁻¹, 0, 0; -(Real.sqrt 2)⁻¹, 1, -1 / 2, 0;
         0, -1 / 2, 1, -(Real.sqrt 2)⁻¹; 0, 0, -(Real.sqrt 2)⁻¹, 1] := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := pathGraph_four_degrees
  have hs22 : Real.sqrt ((2 : ℝ) * 2) = 2 := by
    rw [show (2 : ℝ) * 2 = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  ext u v; fin_cases u <;> fin_cases v <;>
    simp [Fin.reduceFinMk, hd0, hd1, hd2, hd3, hs22, SimpleGraph.pathGraph_adj] <;> ring

private lemma pathGraph_four_spectrum_bundle :
    (∀ i : Fin 4, pathFourEigenvector i ≠ 0) ∧
    (∀ i : Fin 4,
      (SimpleGraph.pathGraph 4).normLapMatrix.toEuclideanLin (pathFourEigenvector i) =
        pathFourEigenvalue i • pathFourEigenvector i) ∧
    (∀ i : Fin 4, Module.finrank ℝ (Module.End.eigenspace
      (SimpleGraph.pathGraph 4).normLapMatrix.toEuclideanLin (pathFourEigenvalue i)) = 1) ∧
    (∀ i : Fin 4, (SimpleGraph.pathGraph 4).isHermitian_normLapMatrix.eigenvalues₀
      (finCongr (Fintype.card_fin 4).symm i) = pathFourEigenvalue i) ∧
    (∀ x : ℝ, Module.End.eigenspace (SimpleGraph.pathGraph 4).normLapMatrix.toEuclideanLin x ≠ ⊥ ↔
      x ∈ Set.range pathFourEigenvalue) := by
  have hs2 : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne2 : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hanti : StrictAnti pathFourEigenvalue := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [pathFourEigenvalue] <;> norm_num
  have hv_ne : ∀ i : Fin 4, pathFourEigenvector i ≠ 0 := fun i h0 ↦ by
    have hc : (pathFourEigenvector i).ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp h0) 0
    fin_cases i <;> simp [pathFourEigenvector] at hc
  have hv_eig : ∀ i : Fin 4,
      (SimpleGraph.pathGraph 4).normLapMatrix.toEuclideanLin (pathFourEigenvector i) =
        pathFourEigenvalue i • pathFourEigenvector i := fun i ↦ by
    apply WithLp.ofLp_injective 2; ext u
    change ((SimpleGraph.pathGraph 4).normLapMatrix *ᵥ (pathFourEigenvector i).ofLp) u =
      pathFourEigenvalue i * (pathFourEigenvector i) u
    rw [pathGraph_four_normLapMatrix_eq]
    fin_cases i <;> fin_cases u <;>
      simp [pathFourEigenvector, pathFourEigenvalue, Fin.reduceFinMk] <;>
      field_simp [hne2] <;> nlinarith [hs2]
  obtain ⟨_, hfin, hev₀, hspec⟩ := simple_spectrum_of_eigenvectors (SimpleGraph.pathGraph 4)
    pathFourEigenvalue hanti pathFourEigenvector hv_ne hv_eig
  exact ⟨hv_ne, hv_eig, hfin, hev₀, hspec⟩

/-- All four normalized Laplacian eigenvalues `{0, 1 / 2, 3 / 2, 2}` of `SimpleGraph.pathGraph 4`
are simple (`finrank = 1`). -/
theorem pathGraph_four_finrank_eigenspaces :
    Module.finrank ℝ
      (Module.End.eigenspace (SimpleGraph.pathGraph 4).normLapMatrix.toEuclideanLin 0) = 1 ∧
    Module.finrank ℝ
      (Module.End.eigenspace (SimpleGraph.pathGraph 4).normLapMatrix.toEuclideanLin (1 / 2)) = 1 ∧
    Module.finrank ℝ
      (Module.End.eigenspace (SimpleGraph.pathGraph 4).normLapMatrix.toEuclideanLin (3 / 2)) = 1 ∧
    Module.finrank ℝ
      (Module.End.eigenspace (SimpleGraph.pathGraph 4).normLapMatrix.toEuclideanLin 2) = 1 :=
  have h := pathGraph_four_spectrum_bundle.2.2.1; ⟨h 3, h 2, h 1, h 0⟩

/-- Complete normalized Laplacian spectrum of `SimpleGraph.pathGraph 4`: `μ` has nontrivial
eigenspace if and only if `μ ∈ {0, 1 / 2, 3 / 2, 2}`. -/
theorem pathGraph_four_spectrum_iff (μ : ℝ) :
    Module.End.eigenspace (SimpleGraph.pathGraph 4).normLapMatrix.toEuclideanLin μ ≠ ⊥ ↔
      μ ∈ ({0, 1 / 2, 3 / 2, 2} : Set ℝ) := by
  rw [pathGraph_four_spectrum_bundle.2.2.2.2]
  refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [pathFourEigenvalue], ?_⟩
  rintro (rfl | rfl | rfl | rfl); exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]

private lemma pathGraph_four_normLapEdgeDeriv_at (i : Fin 4) {x y : Fin 4} (hxy : x ≠ y) :
    (SimpleGraph.pathGraph 4).normLapEdgeDeriv {s(x, y)} (pathFourEigenvalue i) =
      (1 / 6 : ℝ) * (SimpleGraph.pathGraph 4).normLapEdgeDerivTerm
        (pathFourEigenvector i) (pathFourEigenvalue i) s(x, y) := by
  let v : EuclideanSpace ℝ (Fin 4) := (Real.sqrt 6)⁻¹ • pathFourEigenvector i
  have hs2_sq : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6_sq : Real.sqrt (6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hv_eig : (SimpleGraph.pathGraph 4).normLapMatrix.toEuclideanLin v =
      pathFourEigenvalue i • v := by
    dsimp only [v]; rw [LinearMap.map_smul, pathGraph_four_spectrum_bundle.2.1 i, smul_comm]
  have hv_norm : ‖v‖ = 1 := by
    have hw_sq : ‖pathFourEigenvector i‖ ^ 2 = 6 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      fin_cases i <;> simp [pathFourEigenvector, sq_abs, hs2_sq] <;> norm_num
    rw [norm_smul, show ‖pathFourEigenvector i‖ = Real.sqrt 6 from
      by rw [← Real.sqrt_sq (norm_nonneg _), hw_sq],
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)),
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']
  have hEC : ∀ e ∈ ({s(x, y)} : Finset (Sym2 (Fin 4))), ¬ e.IsDiag := fun e he ↦ by
    rw [Finset.mem_singleton] at he; subst he; simpa [Sym2.mk_isDiag_iff] using hxy
  rw [(SimpleGraph.pathGraph 4).normLapEdgeDeriv_eq_simple {s(x, y)} hEC hv_eig hv_norm
    (pathGraph_four_spectrum_bundle.2.2.1 i), Finset.sum_singleton,
    (SimpleGraph.pathGraph 4).normLapEdgeDerivTerm_mk,
    (SimpleGraph.pathGraph 4).normLapEdgeDerivTerm_mk]
  simp only [v, PiLp.smul_apply, smul_eq_mul]
  have hinv_sq : ((Real.sqrt (6 : ℝ))⁻¹) ^ 2 = 1 / 6 := by rw [inv_pow, hs6_sq, one_div]
  ring_nf; rw [hinv_sq]; ring

private lemma pathGraph_four_kemenyEdgeDeriv_eq_sum {x y : Fin 4} :
    (SimpleGraph.pathGraph 4).kemenyEdgeDeriv {s(x, y)} =
      ∑ i : Fin 4, -(1 / pathFourEigenvalue i ^ 2) *
        (SimpleGraph.pathGraph 4).normLapEdgeDeriv {s(x, y)} (pathFourEigenvalue i) := by
  rw [(SimpleGraph.pathGraph 4).kemenyEdgeDeriv_eq_sum_univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (SimpleGraph.pathGraph 4).isHermitian_normLapMatrix.eigenvalues₀ i =
    pathFourEigenvalue i := pathGraph_four_spectrum_bundle.2.2.2.1 i
  rw [hev]

/-- On `SimpleGraph.pathGraph 4` ($L_{2, 2}$), the Kemeny edge derivative along the far edge
`{2, 3}` equals `4 / 9`. -/
theorem kemenyEdgeDeriv_pathGraph_four_farEdge :
    (SimpleGraph.pathGraph 4).kemenyEdgeDeriv {s(2, 3)} = 4 / 9 := by
  obtain ⟨_, _, hd2, hd3⟩ := pathGraph_four_degrees
  have hs2_sq : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_mul : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne2 : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [pathGraph_four_kemenyEdgeDeriv_eq_sum, Fin.sum_univ_four]
  have h0 := normLapEdgeDeriv_two_of_adj (SimpleGraph.pathGraph 4)
    (by decide : (SimpleGraph.pathGraph 4).Adj 2 3)
  have h3 := normLapEdgeDeriv_zero_of_connected pathGraph_four_connected 2 3
  have h12 : ∀ i : Fin 4, i = 1 ∨ i = 2 →
      (SimpleGraph.pathGraph 4).normLapEdgeDeriv {s(2, 3)} (pathFourEigenvalue i) =
        if i = 1 then 1 / 8 else -1 / 8 := fun i hi ↦ by
    rw [pathGraph_four_normLapEdgeDeriv_at i (by decide),
      (SimpleGraph.pathGraph 4).normLapEdgeDerivTerm_mk]
    rcases hi with rfl | rfl <;> simp [pathFourEigenvalue, pathFourEigenvector, hd2, hd3] <;>
      field_simp [hne2] <;> nlinarith [hs2_sq, hs2_mul]
  rw [show (SimpleGraph.pathGraph 4).normLapEdgeDeriv {s(2, 3)} (pathFourEigenvalue 0) = 0 from h0,
    h12 1 (Or.inl rfl), h12 2 (Or.inr rfl),
    show (SimpleGraph.pathGraph 4).normLapEdgeDeriv {s(2, 3)} (pathFourEigenvalue 3) = 0 from h3]
  simp [pathFourEigenvalue]; norm_num

private def lollipopFinTwoTwoIsoPathFour :
    SimpleGraph.lollipopGraphFin 2 2 ≃g SimpleGraph.pathGraph 4 where
  toEquiv := Equiv.refl (Fin 4)
  map_rel_iff' := by
    intro u v; rw [SimpleGraph.lollipopGraphFin_adj_val]; fin_cases u <;> fin_cases v <;> decide

/-- Transporting `kemenyEdgeDeriv_pathGraph_four_farEdge` to `SimpleGraph.lollipopGraph 2 2`
($L_{2, 2}$) gives `4 / 9` along its far edge. -/
theorem kemenyEdgeDeriv_lollipopGraph_two_two_farEdge :
    (SimpleGraph.lollipopGraph 2 2).kemenyEdgeDeriv
      {SimpleGraph.lollipopFarEdge (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
        (by omega : 2 ≤ 2 + 2)} = 4 / 9 := by
  rw [← SimpleGraph.kemenyEdgeDeriv_lollipopGraphFin_farEdge (by omega) (by omega) (by omega),
    SimpleGraph.lollipopFarEdgeFin_def, ← lollipopFinTwoTwoIsoPathFour.kemenyEdgeDeriv_singleton]
  exact kemenyEdgeDeriv_pathGraph_four_farEdge

/-- On `SimpleGraph.pathGraph 4`, the Kemeny edge derivative along the path-to-cycle non-edge
`{0, 3}` equals `-32 / 9`. -/
theorem kemenyEdgeDeriv_pathGraph_four_endPair :
    (SimpleGraph.pathGraph 4).kemenyEdgeDeriv {s(0, 3)} = -32 / 9 := by
  obtain ⟨hd0, _, _, hd3⟩ := pathGraph_four_degrees
  have hs2_sq : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_mul : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [pathGraph_four_kemenyEdgeDeriv_eq_sum, Fin.sum_univ_four]
  have h0 := normLapEdgeDeriv_pathGraph_four_diff_part_two
  have h3 := normLapEdgeDeriv_zero_of_connected pathGraph_four_connected 0 3
  have h12 : ∀ i : Fin 4, i = 1 ∨ i = 2 →
      (SimpleGraph.pathGraph 4).normLapEdgeDeriv {s(0, 3)} (pathFourEigenvalue i) =
        if i = 1 then -1 else 1 := fun i hi ↦ by
    rw [pathGraph_four_normLapEdgeDeriv_at i (by decide),
      (SimpleGraph.pathGraph 4).normLapEdgeDerivTerm_mk]
    rcases hi with rfl | rfl <;> simp [pathFourEigenvalue, pathFourEigenvector, hd0, hd3] <;>
      nlinarith [hs2_sq, hs2_mul]
  rw [show (SimpleGraph.pathGraph 4).normLapEdgeDeriv {s(0, 3)} (pathFourEigenvalue 0) = 0 from h0,
    h12 1 (Or.inl rfl), h12 2 (Or.inr rfl),
    show (SimpleGraph.pathGraph 4).normLapEdgeDeriv {s(0, 3)} (pathFourEigenvalue 3) = 0 from h3]
  simp [pathFourEigenvalue]; norm_num

/-- Equivalently, `(SimpleGraph.pathGraph 4).kemenyEdgeDeriv {SimpleGraph.pathEndPair 4 _}`
equals `-32 / 9`. -/
theorem kemenyEdgeDeriv_pathGraph_four_pathEndPair :
    (SimpleGraph.pathGraph 4).kemenyEdgeDeriv {SimpleGraph.pathEndPair 4 (by omega)} = -32 / 9 := by
  rw [SimpleGraph.pathEndPair_def]; exact kemenyEdgeDeriv_pathGraph_four_endPair

end PathGraphFour

/-! ### 2. Complete `Fin 4` Connected-Graph Classification and `n = 4` Kemeny Extrema -/

section FinFourClassification

/-- Canonical representatives of the `6` isomorphism classes of connected simple graphs on
`Fin 4`: `0 ↦ K_{1,3}`, `1 ↦ P_4`, `2 ↦ C_4`, `3 ↦ Paw`, `4 ↦ Diamond`, `5 ↦ K_4`. -/
def protoFour (c : Fin 6) : SimpleGraph (Fin 4) :=
  match c with
  | 0 => SimpleGraph.starGraph (0 : Fin 4) | 1 => SimpleGraph.pathGraph 4
  | 2 => SimpleGraph.cycleGraph 4 | 3 => SimpleGraph.pawGraph
  | 4 => SimpleGraph.diamondGraph | 5 => ⊤
@[simp] theorem protoFour_zero : protoFour 0 = SimpleGraph.starGraph (0 : Fin 4) := by rfl
@[simp] theorem protoFour_one : protoFour 1 = SimpleGraph.pathGraph 4 := by rfl
@[simp] theorem protoFour_two : protoFour 2 = SimpleGraph.cycleGraph 4 := by rfl
@[simp] theorem protoFour_three : protoFour 3 = SimpleGraph.pawGraph := by rfl
@[simp] theorem protoFour_four : protoFour 4 = SimpleGraph.diamondGraph := by rfl
@[simp] theorem protoFour_five : protoFour 5 = (⊤ : SimpleGraph (Fin 4)) := by rfl
instance instDecidableRelProtoFourAdj : ∀ c : Fin 6, DecidableRel (protoFour c).Adj
  | 0 => fun u v ↦ inferInstanceAs (Decidable ((SimpleGraph.starGraph (0 : Fin 4)).Adj u v))
  | 1 => fun u v ↦ inferInstanceAs (Decidable ((SimpleGraph.pathGraph 4).Adj u v))
  | 2 => fun u v ↦ inferInstanceAs (Decidable ((SimpleGraph.cycleGraph 4).Adj u v))
  | 3 => fun u v ↦ inferInstanceAs (Decidable (SimpleGraph.pawGraph.Adj u v))
  | 4 => fun u v ↦ inferInstanceAs (Decidable (SimpleGraph.diamondGraph.Adj u v))
  | 5 => fun u v ↦ inferInstanceAs (Decidable ((⊤ : SimpleGraph (Fin 4)).Adj u v))

private def protoAdjBool : Fin 6 → Fin 4 → Fin 4 → Bool
  | 0, u, v => (u == 0 && v != 0) || (v == 0 && u != 0)
  | 1, u, v => u != v && (u.1 + 1 == v.1 || v.1 + 1 == u.1)
  | 2, u, v => u != v && ((u.1 + 1) % 4 == v.1 || (v.1 + 1) % 4 == u.1)
  | 3, u, v => u != v && !((u == 0 && v == 3) || (u == 3 && v == 0) ||
      (u == 1 && v == 3) || (u == 3 && v == 1))
  | 4, u, v => u != v && !((u == 0 && v == 3) || (u == 3 && v == 0))
  | _, u, v => u != v
private lemma protoFour_adj_iff_protoAdjBool (c : Fin 6) (u v : Fin 4) :
    (protoFour c).Adj u v ↔ protoAdjBool c u v = true := by
  fin_cases c <;> fin_cases u <;> fin_cases v <;> decide

/-- Every canonical prototype `protoFour c` (`c : Fin 6`) is connected. -/
theorem protoFour_connected (c : Fin 6) : (protoFour c).Connected := by
  have hreach0 : ∀ v : Fin 4, (protoFour c).Reachable 0 v := fun v ↦ by
    fin_cases c <;> fin_cases v <;> first
      | exact .refl _ | exact (by decide : (protoFour _).Adj 0 _).reachable
      | exact (by decide : (protoFour _).Adj 0 1).reachable.trans
          (by decide : (protoFour _).Adj 1 _).reachable
      | exact ((by decide : (protoFour _).Adj 0 1).reachable.trans
          (by decide : (protoFour _).Adj 1 2).reachable).trans
          (by decide : (protoFour _).Adj 2 3).reachable
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

private def mask6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 64 :=
  ⟨b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat, by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide⟩
private def maskAdj4 (m : Fin 64) (u v : Fin 4) : Bool :=
  (u == 0 && v == 1 || u == 1 && v == 0) && m.1.testBit 0 ||
  (u == 0 && v == 2 || u == 2 && v == 0) && m.1.testBit 1 ||
  (u == 0 && v == 3 || u == 3 && v == 0) && m.1.testBit 2 ||
  (u == 1 && v == 2 || u == 2 && v == 1) && m.1.testBit 3 ||
  (u == 1 && v == 3 || u == 3 && v == 1) && m.1.testBit 4 ||
  (u == 2 && v == 3 || u == 3 && v == 2) && m.1.testBit 5
private lemma maskAdj4_mask6 : ∀ b0 b1 b2 b3 b4 b5 : Bool, ∀ u v : Fin 4,
    maskAdj4 (mask6 b0 b1 b2 b3 b4 b5) u v = match u, v with
      | 0, 1 => b0 | 1, 0 => b0 | 0, 2 => b1 | 2, 0 => b1 | 0, 3 => b2 | 3, 0 => b2
      | 1, 2 => b3 | 2, 1 => b3 | 1, 3 => b4 | 3, 1 => b4 | 2, 3 => b5 | 3, 2 => b5
      | _, _ => false := by decide
private def adjMask4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] : Fin 64 :=
  mask6 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
    (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3))
private lemma adj_iff_maskAdj4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (u v : Fin 4) :
    G.Adj u v ↔ maskAdj4 (adjMask4 G) u v = true := by
  rw [adjMask4, maskAdj4_mask6]; fin_cases u <;> fin_cases v <;> dsimp only <;> first
    | exact iff_of_false G.irrefl Bool.false_ne_true
    | exact iff_of_eq decide_eq_true_eq.symm
    | (rw [G.adj_comm]; exact iff_of_eq decide_eq_true_eq.symm)

private def allBool (p : Bool → Bool) : Bool := p false && p true
private def any4 (p : Fin 4 → Bool) : Bool := p 0 || p 1 || p 2 || p 3
private def inCut (b0 b1 b2 b3 : Bool) : Fin 4 → Bool
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
private lemma allBool_eq_true {p : Bool → Bool} : allBool p = true ↔ ∀ b, p b = true := by
  simp only [allBool, Bool.and_eq_true]; exact ⟨fun h b ↦ by cases b <;> tauto, fun h ↦ ⟨h _, h _⟩⟩
private lemma any4_eq_true {p : Fin 4 → Bool} : any4 p = true ↔ ∃ i, p i = true := by
  simp only [any4, Bool.or_eq_true]
  exact ⟨by rintro (((h | h) | h) | h) <;> exact ⟨_, h⟩, fun ⟨i, hi⟩ ↦ by fin_cases i <;> tauto⟩
private def hasNoCut4 (m : Fin 64) : Bool :=
  allBool fun b0 ↦ allBool fun b1 ↦ allBool fun b2 ↦ allBool fun b3 ↦
    let S := inCut b0 b1 b2 b3
    !(any4 S) || !(any4 fun v ↦ !(S v)) ||
      any4 fun u ↦ any4 fun v ↦ S u && !(S v) && maskAdj4 m u v
private lemma exists_cut_edge_of_walk {V : Type*} {G : SimpleGraph V} (S : V → Bool)
    {u v : V} (w : G.Walk u v) (hu : S u = true) (hv : S v = false) :
    ∃ a b : V, S a = true ∧ S b = false ∧ G.Adj a b := by
  induction w with
  | nil => simp [hu] at hv
  | @cons x y _ hxy _ ih => cases hy : S y <;> [exact ⟨x, y, hu, hy, hxy⟩; exact ih hy hv]
private lemma hasNoCut4_adjMask4_of_connected {G : SimpleGraph (Fin 4)} [DecidableRel G.Adj]
    (hconn : G.Connected) : hasNoCut4 (adjMask4 G) = true := by
  rw [hasNoCut4]; simp only [allBool_eq_true]; intro b0 b1 b2 b3
  simp only [Bool.or_eq_true, Bool.not_eq_true']
  cases h1 : any4 (inCut b0 b1 b2 b3)
  · exact Or.inl (Or.inl rfl)
  · cases h2 : any4 (fun v ↦ !inCut b0 b1 b2 b3 v)
    · exact Or.inl (Or.inr rfl)
    · right
      obtain ⟨u, hu⟩ := any4_eq_true.mp h1; obtain ⟨v, hv⟩ := any4_eq_true.mp h2
      obtain ⟨w⟩ := hconn.preconnected u v
      obtain ⟨a, b, ha, hb, hab⟩ :=
        exists_cut_edge_of_walk (inCut b0 b1 b2 b3) w hu (by simpa using hv)
      exact any4_eq_true.mpr
        ⟨a, any4_eq_true.mpr ⟨b, by simp [ha, hb, (adj_iff_maskAdj4 G a b).mp hab]⟩⟩

private def permTuple : Fin 18 → Fin 4 × Fin 4 × Fin 4 × Fin 4
  | 0 => (0,1,2,3) | 1 => (1,2,3,0) | 2 => (1,3,2,0) | 3 => (2,0,1,3) | 4 => (1,2,0,3)
  | 5 => (1,3,0,2) | 6 => (2,0,3,1) | 7 => (1,0,2,3) | 8 => (0,2,1,3) | 9 => (0,2,3,1)
  | 10 => (1,0,3,2) | 11 => (2,3,0,1) | 12 => (0,3,2,1) | 13 => (0,1,3,2) | 14 => (0,3,1,2)
  | 15 => (3,2,0,1) | 16 => (3,0,2,1) | _ => (3,0,1,2)
private def permFn (k : Fin 18) : Fin 4 → Fin 4
  | 0 => (permTuple k).1 | 1 => (permTuple k).2.1
  | 2 => (permTuple k).2.2.1 | 3 => (permTuple k).2.2.2
private lemma permFn_injective : ∀ k : Fin 18, Function.Injective (permFn k) := by decide
private def classTable (m : Fin 64) : Fin 6 × Fin 18 :=
  match m.1 with
  | 13 => (1,1) | 14 => (1,2) | 15 => (3,3) | 19 => (1,4) | 22 => (1,5) | 23 => (3,6)
  | 25 => (0,7) | 26 => (1,8) | 27 => (3,8) | 28 => (1,9) | 29 => (3,9) | 30 => (2,8)
  | 31 => (4,4) | 35 => (1,7) | 37 => (1,10) | 39 => (3,11) | 41 => (1,0) | 42 => (0,4)
  | 43 => (3,0) | 44 => (1,12) | 45 => (2,0) | 46 => (3,12) | 47 => (4,7) | 49 => (1,13)
  | 50 => (1,14) | 51 => (2,13) | 52 => (0,1) | 53 => (3,13) | 54 => (3,14) | 55 => (4,10)
  | 57 => (3,15) | 58 => (3,16) | 59 => (4,0) | 60 => (3,17) | 61 => (4,13) | 62 => (4,14)
  | 63 => (5,0) | _ => (0,0)
private lemma classTable_sound :
    ∀ m : Fin 64, hasNoCut4 m = true → ∀ u v : Fin 4,
      maskAdj4 m u v = protoAdjBool (classTable m).1 (permFn (classTable m).2 u)
        (permFn (classTable m).2 v) := by decide

/-- Every connected simple graph on `Fin 4` is isomorphic to one of the `6` canonical
representatives `protoFour c` (`c : Fin 6`). -/
theorem finFour_connected_iso_prototype (G : SimpleGraph (Fin 4)) (hconn : G.Connected) :
    ∃ c : Fin 6, Nonempty (G ≃g protoFour c) := by
  classical
  let m := adjMask4 G; let c := (classTable m).1; let k := (classTable m).2
  have hcut := hasNoCut4_adjMask4_of_connected hconn
  refine ⟨c, ⟨{
    toEquiv := Equiv.ofBijective (permFn k)
      (Finite.injective_iff_bijective.mp (permFn_injective k)),
    map_rel_iff' := by
      intro u v; change (protoFour c).Adj (permFn k u) (permFn k v) ↔ G.Adj u v
      rw [protoFour_adj_iff_protoAdjBool, adj_iff_maskAdj4, classTable_sound m hcut u v] }⟩⟩

private def protoCoreQ : Fin 6 → ℕ
  | 0 => 12 | 1 => 36 | 2 => 16 | 3 => 192 | 4 => 200 | _ => 16
private def protoCoreM (c : Fin 6) (i j : Fin 4) : ℤ :=
  match c with
  | 0 => ![![1,-1,-1,-1],![-1,9,-3,-3],![-1,-3,9,-3],![-1,-3,-3,9]] i j
  | 1 => ![![35,5,-13,-19],![5,11,-7,-13],![-13,-7,11,5],![-19,-13,5,35]] i j
  | 2 => ![![5,-1,-3,-1],![-1,5,-1,-3],![-3,-1,5,-1],![-1,-3,-1,5]] i j
  | 3 => ![![59,-5,-21,-45],![-5,59,-21,-45],![-21,-21,27,3],![-45,-45,3,171]] i j
  | 4 => ![![68,-12,-12,-32],![-12,33,-17,-12],![-12,-17,33,-12],![-32,-12,-12,68]] i j
  | _ => ![![3,-1,-1,-1],![-1,3,-1,-1],![-1,-1,3,-1],![-1,-1,-1,3]] i j
private def protoDerivDen : Fin 6 → ℕ
  | 0 => 2 | 1 => 18 | 2 => 8 | 3 => 288 | 4 => 800 | _ => 1
private def protoDerivNum (c : Fin 6) (x y : Fin 4) : ℤ :=
  match c with
  | 0 => if x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 then -1 else 0
  | 1 => ![![0,8,-37,-64],![8,0,-16,-37],![-37,-16,0,8],![-64,-37,8,0]] x y
  | 2 => if x ≠ y ∧ (x.1 + y.1) % 2 = 0 then -3 else 0
  | 3 => ![![0,49,-47,-227],![49,0,-47,-227],![-47,-47,0,45],![-227,-227,45,0]] x y
  | 4 => ![![0,9,9,-256],![9,0,-36,9],![9,-36,0,9],![-256,9,9,0]] x y
  | _ => 0

/-- Exact rational Kemeny edge derivatives `(protoFour c).kemenyEdgeDeriv {s(x, y)}` for
distinct vertices `x ≠ y` on each of the `6` four-vertex connected prototypes (`0` when `x = y`). -/
def protoDerivRat (c : Fin 6) (x y : Fin 4) : ℚ :=
  (protoDerivNum c x y : ℚ) / (protoDerivDen c : ℚ)

private def sum4 {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) : α := f 0 + f 1 + f 2 + f 3
private lemma sum_univ_four_eq {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    ∑ i : Fin 4, f i = sum4 f := by rw [Fin.sum_univ_four]; rfl
private def boolDeg (c : Fin 6) (u : Fin 4) : ℕ :=
  sum4 fun w ↦ if protoAdjBool c u w then 1 else 0
private lemma protoFour_degree_eq (c : Fin 6) (u : Fin 4) :
    (protoFour c).degree u = boolDeg c u := by
  rw [← (protoFour c).card_neighborFinset_eq_degree, show (protoFour c).neighborFinset u =
      Finset.univ.filter ((protoFour c).Adj u) by ext; simp, Finset.card_filter, sum_univ_four_eq]
  simp [boolDeg, sum4, protoFour_adj_iff_protoAdjBool]
private lemma protoFour_sum_neighborFinset {α : Type*} [AddCommMonoid α]
    (c : Fin 6) (u : Fin 4) (f : Fin 4 → α) :
    ∑ w ∈ (protoFour c).neighborFinset u, f w =
      sum4 fun w ↦ if protoAdjBool c u w then f w else 0 := by
  rw [show (protoFour c).neighborFinset u = Finset.univ.filter ((protoFour c).Adj u) by ext; simp,
    Finset.sum_filter, sum_univ_four_eq]
  simp [sum4, protoFour_adj_iff_protoAdjBool]

private lemma protoCore_q_pos : ∀ c : Fin 6, 0 < protoCoreQ c := by decide
private lemma protoCore_symm :
    ∀ c : Fin 6, ∀ i j : Fin 4, protoCoreM c j i = protoCoreM c i j := by decide
private lemma protoCore_deg_zero : ∀ c : Fin 6, ∀ u : Fin 4,
    sum4 (fun w ↦ protoCoreM c u w * (boolDeg c w : ℤ)) = 0 := by decide
private lemma protoCore_LM : ∀ c : Fin 6, ∀ u v : Fin 4,
    ((boolDeg c u : ℤ) * protoCoreM c u v -
        sum4 fun w ↦ if protoAdjBool c u w then protoCoreM c w v else 0) *
      (sum4 fun w ↦ (boolDeg c w : ℤ)) =
    (protoCoreQ c : ℤ) *
      ((if u = v then sum4 fun w ↦ (boolDeg c w : ℤ) else 0) - (boolDeg c u : ℤ)) := by decide
private lemma protoCore_val : ∀ c : Fin 6, ∀ x y : Fin 4, x ≠ y →
    (2 * (boolDeg c x : ℤ) * (boolDeg c y : ℤ) *
        (sum4 fun w ↦ protoCoreM c x w * (boolDeg c w : ℤ) * protoCoreM c w y) -
      (boolDeg c y : ℤ) * (sum4 fun u ↦ if protoAdjBool c x u then
        sum4 fun w ↦ protoCoreM c u w * (boolDeg c w : ℤ) * protoCoreM c w x else 0) -
      (boolDeg c x : ℤ) * (sum4 fun u ↦ if protoAdjBool c y u then
        sum4 fun w ↦ protoCoreM c u w * (boolDeg c w : ℤ) * protoCoreM c w y else 0)) *
        (protoDerivDen c : ℤ) =
    protoDerivNum c x y * (protoCoreQ c : ℤ) ^ 2 *
      (boolDeg c x : ℤ) * (boolDeg c y : ℤ) := by decide
private lemma protoDerivNum_bounds : ∀ c : Fin 6, ∀ x y : Fin 4,
    0 < protoDerivDen c ∧ -32 * (protoDerivDen c : ℤ) ≤ 9 * protoDerivNum c x y ∧
    9 * protoDerivNum c x y ≤ 4 * (protoDerivDen c : ℤ) := by decide

private lemma kemenyEdgeDeriv_congr_graph {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [instG : DecidableRel G.Adj] [instH : DecidableRel H.Adj]
    (h : G = H) (E_C : Finset (Sym2 V)) : G.kemenyEdgeDeriv E_C = H.kemenyEdgeDeriv E_C := by
  subst h; exact SimpleGraph.kemenyEdgeDeriv_congr_decidable G instG instH E_C

private lemma intCore_rat_div_bridge (lhs rhs n : ℤ) {d : ℕ} (hd : 0 < d)
    (hval : lhs * (d : ℤ) = n * rhs) :
    let k : ℚ := (n : ℚ) / (d : ℚ)
    lhs * (k.den : ℤ) = k.num * rhs := by
  intro k
  have hkd : (k.num : ℤ) * (d : ℤ) = n * (k.den : ℤ) := by
    have hk' : (k.num : ℚ) / (k.den : ℚ) = (n : ℚ) / (d : ℚ) := by rw [Rat.num_div_den]
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr k.den_nz)
      (Nat.cast_ne_zero.mpr hd.ne')).mp hk'
  have h0 : (lhs * (k.den : ℤ) - k.num * rhs) * (d : ℤ) = 0 := by
    linear_combination (k.den : ℤ) * hval - rhs * hkd
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (Int.natCast_ne_zero.mpr hd.ne'))

/-- Exact integer-core evaluation of `(protoFour c).kemenyEdgeDeriv {s(x, y)}` for every
prototype `c : Fin 6` and every distinct vertex pair `x ≠ y`. -/
theorem kemenyEdgeDeriv_protoFour (c : Fin 6) {x y : Fin 4} (hxy : x ≠ y) :
    (protoFour c).kemenyEdgeDeriv {s(x, y)} = (protoDerivRat c x y : ℝ) := by
  refine kemenyEdgeDeriv_singleton_eq_of_intCore_connected (protoFour c)
    (protoFour_connected c) (Matrix.of (protoCoreM c)) (protoCoreQ c) (protoCore_q_pos c)
    (by ext i j; exact protoCore_symm c i j) ?_ ?_ hxy (protoDerivRat c x y) ?_
  · intro u; rw [sum_univ_four_eq]; simp_rw [protoFour_degree_eq, Matrix.of_apply]
    exact protoCore_deg_zero c u
  · intro u v
    simp_rw [sum_univ_four_eq, protoFour_degree_eq, protoFour_sum_neighborFinset, Matrix.of_apply]
    exact protoCore_LM c u v
  · simp_rw [sum_univ_four_eq, protoFour_degree_eq, protoFour_sum_neighborFinset, Matrix.of_apply,
      mul_assoc]
    exact intCore_rat_div_bridge _ _ (protoDerivNum c x y) (protoDerivNum_bounds c x y).1
      (by simpa only [mul_assoc] using protoCore_val c x y hxy)

private lemma kemenyEdgeDeriv_protoFour_div (c : Fin 6) {x y : Fin 4} (hxy : x ≠ y) :
    (protoFour c).kemenyEdgeDeriv {s(x, y)} =
      (protoDerivNum c x y : ℝ) / (protoDerivDen c : ℝ) := by
  rw [kemenyEdgeDeriv_protoFour c hxy, protoDerivRat]; push_cast; rfl

/-- Exact Kemeny edge derivatives on `SimpleGraph.starGraph (0 : Fin 4)` (`K_{1, 3}`): `0` along
edges and `-1 / 2` along non-edges. -/
theorem kemenyEdgeDeriv_starFourGraph {x y : Fin 4} (hxy : x ≠ y) :
    (SimpleGraph.starGraph (0 : Fin 4)).kemenyEdgeDeriv {s(x, y)} =
      if (SimpleGraph.starGraph (0 : Fin 4)).Adj x y then 0 else -1 / 2 := by
  rw [kemenyEdgeDeriv_congr_graph protoFour_zero.symm, kemenyEdgeDeriv_protoFour_div 0 hxy]
  fin_cases x <;> fin_cases y <;> try exact absurd rfl hxy
  all_goals simp [protoDerivNum, protoDerivDen, SimpleGraph.starGraph_adj]

/-- Exact Kemeny edge derivatives on `SimpleGraph.cycleGraph 4` (`C_4`): `0` along edges and
`-3 / 8` along non-edges. -/
theorem kemenyEdgeDeriv_cycleFourGraph {x y : Fin 4} (hxy : x ≠ y) :
    (SimpleGraph.cycleGraph 4).kemenyEdgeDeriv {s(x, y)} =
      if (SimpleGraph.cycleGraph 4).Adj x y then 0 else -3 / 8 := by
  rw [kemenyEdgeDeriv_congr_graph protoFour_two.symm, kemenyEdgeDeriv_protoFour_div 2 hxy]
  fin_cases x <;> fin_cases y <;> try exact absurd rfl hxy
  all_goals
    dsimp only
    split_ifs with h
    · first | exact absurd h (by decide) | (simp only [protoDerivNum, protoDerivDen]; norm_num)
    · first | exact absurd (by decide) h | (simp only [protoDerivNum, protoDerivDen]; norm_num)

/-- Exact Kemeny edge derivatives on `SimpleGraph.diamondGraph` (`K_4` minus `{0, 3}`):
`9 / 800` on outer edges, `-9 / 200` on `{1, 2}`, and `-8 / 25` on `{0, 3}`. -/
theorem kemenyEdgeDeriv_diamondGraph :
    SimpleGraph.diamondGraph.kemenyEdgeDeriv {s(0, 1)} = 9 / 800 ∧
    SimpleGraph.diamondGraph.kemenyEdgeDeriv {s(1, 2)} = -9 / 200 ∧
    SimpleGraph.diamondGraph.kemenyEdgeDeriv {s(0, 3)} = -8 / 25 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [kemenyEdgeDeriv_congr_graph protoFour_four.symm,
    kemenyEdgeDeriv_protoFour_div 4 (by decide)] <;> norm_num [protoDerivNum, protoDerivDen]

/-- On `⊤ : SimpleGraph (Fin 4)` (`K_4`), every distinct pair has Kemeny edge derivative `0`. -/
theorem kemenyEdgeDeriv_top_fin_four {x y : Fin 4} (hxy : x ≠ y) :
    (⊤ : SimpleGraph (Fin 4)).kemenyEdgeDeriv {s(x, y)} = 0 := by
  rw [kemenyEdgeDeriv_congr_graph protoFour_five.symm, kemenyEdgeDeriv_protoFour_div 5 hxy]
  norm_num [protoDerivNum, protoDerivDen]

/-- Exact Kemeny edge derivatives on `SimpleGraph.pawGraph` (`L_{3, 1}`): `5 / 32` on the pendant
bridge `{2, 3}`, `49 / 288` on `{0, 1}`, `-47 / 288` on `{0, 2}`, and `-227 / 288` on
`{0, 3}`. -/
theorem kemenyEdgeDeriv_pawGraph_table :
    SimpleGraph.pawGraph.kemenyEdgeDeriv {s(2, 3)} = 5 / 32 ∧
    SimpleGraph.pawGraph.kemenyEdgeDeriv {s(0, 1)} = 49 / 288 ∧
    SimpleGraph.pawGraph.kemenyEdgeDeriv {s(0, 2)} = -47 / 288 ∧
    SimpleGraph.pawGraph.kemenyEdgeDeriv {s(0, 3)} = -227 / 288 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [kemenyEdgeDeriv_congr_graph protoFour_three.symm,
    kemenyEdgeDeriv_protoFour_div 3 (by decide)] <;> norm_num [protoDerivNum, protoDerivDen]

/-- Universal bounds `-32 / 9 ≤ G.kemenyEdgeDeriv {s(x, y)} ≤ 4 / 9` for every connected
simple graph `G : SimpleGraph (Fin 4)` and all vertices `x, y : Fin 4`. -/
theorem kemenyEdgeDeriv_fin_four_bounds (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (hconn : G.Connected) (x y : Fin 4) :
    -32 / 9 ≤ G.kemenyEdgeDeriv {s(x, y)} ∧ G.kemenyEdgeDeriv {s(x, y)} ≤ 4 / 9 := by
  by_cases hxy : x = y
  · subst hxy; rw [G.kemenyEdgeDeriv_singleton_diag]; norm_num
  · obtain ⟨c, ⟨iso⟩⟩ := finFour_connected_iso_prototype G hconn
    rw [← iso.kemenyEdgeDeriv_singleton x y,
      kemenyEdgeDeriv_protoFour_div c (fun h ↦ hxy (iso.injective h))]
    obtain ⟨hd_pos, hlo, hhi⟩ := protoDerivNum_bounds c (iso x) (iso y)
    have ⟨hd_r, hlo_r, hhi_r⟩ : (0 : ℝ) < (protoDerivDen c : ℝ) ∧
        (-32 : ℝ) * (protoDerivDen c : ℝ) ≤ 9 * (protoDerivNum c (iso x) (iso y) : ℝ) ∧
        9 * (protoDerivNum c (iso x) (iso y) : ℝ) ≤ 4 * (protoDerivDen c : ℝ) :=
      ⟨Nat.cast_pos.mpr hd_pos, by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    exact ⟨(le_div_iff₀ hd_r).mpr (by linarith), (div_le_iff₀ hd_r).mpr (by linarith)⟩

private lemma mem_kemenyEdgeDerivSet_four_bounds {v : ℝ}
    (hv : v ∈ SimpleGraph.kemenyEdgeDerivSet 4) : -32 / 9 ≤ v ∧ v ≤ 4 / 9 := by
  rw [SimpleGraph.mem_kemenyEdgeDerivSet] at hv
  obtain ⟨G, inst, x, y, hconn, _, rfl⟩ := hv
  let _ : DecidableRel G.Adj := inst
  exact kemenyEdgeDeriv_fin_four_bounds G hconn x y

/-- On `4` vertices, the maximum directional edge derivative of Kemeny's constant over all
connected simple graphs and distinct vertex pairs equals `4 / 9`. -/
theorem maxKemenyEdgeDeriv_four : SimpleGraph.maxKemenyEdgeDeriv 4 = 4 / 9 := by
  have hmem : (4 / 9 : ℝ) ∈ SimpleGraph.kemenyEdgeDerivSet 4 :=
    SimpleGraph.mem_kemenyEdgeDerivSet.mpr ⟨SimpleGraph.pathGraph 4, inferInstance, 2, 3,
      pathGraph_four_connected, by decide, kemenyEdgeDeriv_pathGraph_four_farEdge⟩
  rw [SimpleGraph.maxKemenyEdgeDeriv_def]; exact le_antisymm
    (csSup_le ⟨4 / 9, hmem⟩ fun _ hv ↦ (mem_kemenyEdgeDerivSet_four_bounds hv).2)
    (le_csSup (SimpleGraph.kemenyEdgeDerivSet_finite 4).bddAbove hmem)

/-- On `4` vertices, the minimum directional edge derivative of Kemeny's constant over all
connected simple graphs and distinct vertex pairs equals `-32 / 9`. -/
theorem minKemenyEdgeDeriv_four : SimpleGraph.minKemenyEdgeDeriv 4 = -32 / 9 := by
  have hmem : (-32 / 9 : ℝ) ∈ SimpleGraph.kemenyEdgeDerivSet 4 :=
    SimpleGraph.mem_kemenyEdgeDerivSet.mpr ⟨SimpleGraph.pathGraph 4, inferInstance, 0, 3,
      pathGraph_four_connected, by decide, kemenyEdgeDeriv_pathGraph_four_endPair⟩
  rw [SimpleGraph.minKemenyEdgeDeriv_def]; exact le_antisymm
    (csInf_le (SimpleGraph.kemenyEdgeDerivSet_finite 4).bddBelow hmem)
    (le_csInf ⟨-32 / 9, hmem⟩ fun _ hv ↦ (mem_kemenyEdgeDerivSet_four_bounds hv).1)

end FinFourClassification

/-! ### 3. Refutation of `L_{3, n - 3}` Maximality at `n = 4` -/

section LollipopThreeOneRefutation

/-- On `SimpleGraph.pawGraph`, the Kemeny edge derivative at the pendant bridge `{2, 3}` equals
`5 / 32`. -/
theorem pawGraph_kemenyEdgeDeriv_pendant :
    SimpleGraph.pawGraph.kemenyEdgeDeriv {s(2, 3)} = 5 / 32 := kemenyEdgeDeriv_pawGraph_table.1

/-- On `SimpleGraph.pawGraph`, the Kemeny edge derivative at the triangle edge `{0, 1}` opposite
the degree-`3` hub equals `49 / 288`. -/
theorem pawGraph_kemenyEdgeDeriv_opp :
    SimpleGraph.pawGraph.kemenyEdgeDeriv {s(0, 1)} = 49 / 288 := kemenyEdgeDeriv_pawGraph_table.2.1

private def lollipopFinThreeOneIsoPaw :
    SimpleGraph.lollipopGraphFin 3 1 ≃g SimpleGraph.pawGraph where
  toEquiv := Equiv.refl (Fin 4)
  map_rel_iff' := by
    intro u v; rw [SimpleGraph.lollipopGraphFin_adj_val]; fin_cases u <;> fin_cases v <;> decide

/-- On `SimpleGraph.lollipopGraph 3 1` ($L_{3, 1}$), the Kemeny edge derivative along its far
edge equals `5 / 32`. -/
theorem kemenyEdgeDeriv_lollipop_three_one_farEdge_eq :
    (SimpleGraph.lollipopGraph 3 1).kemenyEdgeDeriv
      {SimpleGraph.lollipopFarEdge (by omega : 1 ≤ 3) (by omega : 1 ≤ 1)
        (by omega : 2 ≤ 3 + 1)} = 5 / 32 := by
  rw [← SimpleGraph.kemenyEdgeDeriv_lollipopGraphFin_farEdge (by omega) (by omega) (by omega),
    SimpleGraph.lollipopFarEdgeFin_def, ← lollipopFinThreeOneIsoPaw.kemenyEdgeDeriv_singleton]
  exact pawGraph_kemenyEdgeDeriv_pendant

/-- Counterexample to the `n = 4` case of `L_{3, n - 3}` maximality (`main.tex:1056`):
`L_{3, 1}` at its far edge has strictly smaller Kemeny edge derivative (`5 / 32`) than
`L_{2, 2} ≃ P_4` at its far edge (`4 / 9`). -/
theorem kemenyEdgeDeriv_lollipopGraph_three_one_lt_two_two :
    (SimpleGraph.lollipopGraph 3 1).kemenyEdgeDeriv
      {SimpleGraph.lollipopFarEdge (by omega : 1 ≤ 3) (by omega : 1 ≤ 1)
        (by omega : 2 ≤ 3 + 1)} <
    (SimpleGraph.lollipopGraph 2 2).kemenyEdgeDeriv
      {SimpleGraph.lollipopFarEdge (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
        (by omega : 2 ≤ 2 + 2)} := by
  rw [kemenyEdgeDeriv_lollipop_three_one_farEdge_eq,
    kemenyEdgeDeriv_lollipopGraph_two_two_farEdge]; norm_num

/-- Equivalently, the far-edge Kemeny derivative of `L_{3, 1}` is strictly less than
`SimpleGraph.maxKemenyEdgeDeriv 4 = 4 / 9`. -/
theorem kemenyEdgeDeriv_lollipopGraph_three_one_lt_max_four :
    (SimpleGraph.lollipopGraph 3 1).kemenyEdgeDeriv
      {SimpleGraph.lollipopFarEdge (by omega : 1 ≤ 3) (by omega : 1 ≤ 1)
        (by omega : 2 ≤ 3 + 1)} <
    SimpleGraph.maxKemenyEdgeDeriv 4 := by
  rw [kemenyEdgeDeriv_lollipop_three_one_farEdge_eq, maxKemenyEdgeDeriv_four]; norm_num

/-- Even within `SimpleGraph.pawGraph` ($L_{3, 1}$) itself, the pendant far edge `{2, 3}`
(`5 / 32 = 45 / 288`) has strictly smaller Kemeny edge derivative than `{0, 1}` (`49 / 288`). -/
theorem kemenyEdgeDeriv_pawGraph_pendant_lt_opp :
    SimpleGraph.pawGraph.kemenyEdgeDeriv {s(2, 3)} <
      SimpleGraph.pawGraph.kemenyEdgeDeriv {s(0, 1)} := by
  rw [pawGraph_kemenyEdgeDeriv_pendant, pawGraph_kemenyEdgeDeriv_opp]; norm_num

end LollipopThreeOneRefutation

end Papers.arxiv_2211_01495
