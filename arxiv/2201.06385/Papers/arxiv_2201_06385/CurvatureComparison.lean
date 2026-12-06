/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Renaud Lambiotte,
   "Discrete curvature on graphs from the effective resistance", arXiv:2201.06385 (v3),
   https://arxiv.org/abs/2201.06385v3, DOI: https://doi.org/10.1088/2632-072x/ac730d. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.FormanRicci
public import Papers.arxiv_2201_06385.OllivierCurvature

/-!
# Forman–Ricci Comparison, Two-Sided Summary, and Witnesses (`arXiv:2201.06385v3`)

Formalization of Section 4.2.3 and Appendix D.3 of Devriendt & Lambiotte,
*Discrete curvature on graphs from the effective resistance* (`main_arXiv.tex`,
`arXiv:2201.06385v3`), combining `Papers.arxiv_2201_06385.OllivierCurvature` with
`Papers.arxiv_2201_06385.weightedFormanRicci` and `SimpleGraph.frcCurvature`.

## Main declarations

- **Forman–Ricci curvature & comparison (`§4.2.3`, App. D.3)**:
  `Papers.arxiv_2201_06385.weightedFormanRicci`,
  `Papers.arxiv_2201_06385.weightedFormanRicci_ones_eq_frcCurvature`,
  `Papers.arxiv_2201_06385.weightedFormanRicci_div_le_linkCurvature`,
  `Papers.arxiv_2201_06385.weightedFormanRicci_div_eq_linkCurvature_iff`,
  `Papers.arxiv_2201_06385.weightedFormanRicci_invDegree_div_le_normalized`,
  `Papers.arxiv_2201_06385.curvature_comparison_summary`.
- **Single-bridge disproof & intended-domain witnesses**:
  `Papers.arxiv_2201_06385.not_frcCurvature_div_eq_linkCurvature_iff_isBridge`,
  `Papers.arxiv_2201_06385.exists_P3_curvature_comparison_witness`,
  `Papers.arxiv_2201_06385.exists_fin4_bridge_curvature_comparison_witness`,
  `Papers.arxiv_2201_06385.exists_K4_curvature_comparison_witness`.

## Source correspondence

`main_arXiv.tex`:
- §4.2.3 (`Resistance curvature and Forman-Ricci curvature`, L405–425) & App. D.3 (`Forman-Ricci
  curvature`, L852–860): Equation (10) (`weightedFormanRicci`),
  Proposition 3 (repaired), Remark (`w_i = 1 / k_i`), and Summary two-sided inequality.

## Formalization Notes

1. In `main_arXiv.tex` Proposition 3 (L411–414) and Summary (L421),
   the paper states that `\kappa^{(FR)}_{ij} / \omega_{ij} = \kappa_{ij}` holds iff `(i, j)` is a
   cut link. In fact, as shown in Appendix D.3 (L857) referencing Property 3 (L243), equality holds
   iff **all** links incident to `i` and `j` are cut links. On `Fin 4` (triangle `{0,1,2}` plus
   bridge `{2,3}`, unit weights `c = 1`), `s(2, 3)` is a cut link yet
   `\kappa^{(FR)}_{23} / \omega_{23} = 0 < 2/3 = \kappa_{23}`
   (`Papers.arxiv_2201_06385.not_frcCurvature_div_eq_linkCurvature_iff_isBridge`).
-/

public section

namespace Papers.arxiv_2201_06385

open ElectricalNetwork Filter Set
open scoped BigOperators

/-! ### 1. Weighted Forman–Ricci Curvature (Equation (10)) -/

section WeightedFormanRicci

variable {V : Type*} [Fintype V]

/-- Weighted Forman–Ricci link curvature with vertex weights `wv` and edge weights `we`:
`κ^(FR)_{ij} = 2 w_i (1 - (1/2) ∑_{k ~ i} √(w_{ij} / w_{ik})) +
  2 w_j (1 - (1/2) ∑_{k ~ j} √(w_{ij} / w_{jk}))`. -/
noncomputable def weightedFormanRicci (G : SimpleGraph V) (wv : V → ℝ) (we : Sym2 V → ℝ)
    (i j : V) : ℝ := by
  classical
  exact 2 * wv i * (1 - (1 / 2 : ℝ) * ∑ k ∈ G.neighborFinset i,
      Real.sqrt (we s(i, j) / we s(i, k))) +
    2 * wv j * (1 - (1 / 2 : ℝ) * ∑ k ∈ G.neighborFinset j,
      Real.sqrt (we s(i, j) / we s(j, k)))

/-- Definitional equation for `weightedFormanRicci`. -/
theorem weightedFormanRicci_def (G : SimpleGraph V) (wv : V → ℝ) (we : Sym2 V → ℝ) (i j : V) :
    weightedFormanRicci G wv we i j = by
      classical
      exact 2 * wv i * (1 - (1 / 2 : ℝ) * ∑ k ∈ G.neighborFinset i,
          Real.sqrt (we s(i, j) / we s(i, k))) +
        2 * wv j * (1 - (1 / 2 : ℝ) * ∑ k ∈ G.neighborFinset j,
          Real.sqrt (we s(i, j) / we s(j, k))) := by
  unfold weightedFormanRicci; rfl

/-- Explicit evaluation of `weightedFormanRicci` given `[DecidableRel G.Adj]`. -/
theorem weightedFormanRicci_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (wv : V → ℝ) (we : Sym2 V → ℝ) (i j : V) :
    weightedFormanRicci G wv we i j =
      2 * wv i * (1 - (1 / 2 : ℝ) * ∑ k ∈ G.neighborFinset i,
          Real.sqrt (we s(i, j) / we s(i, k))) +
        2 * wv j * (1 - (1 / 2 : ℝ) * ∑ k ∈ G.neighborFinset j,
          Real.sqrt (we s(i, j) / we s(j, k))) := by
  rw [weightedFormanRicci_def]; congr!

/-- Symmetry of `weightedFormanRicci` in its endpoint vertices. -/
theorem weightedFormanRicci_comm (G : SimpleGraph V) (wv : V → ℝ) (we : Sym2 V → ℝ) (i j : V) :
    weightedFormanRicci G wv we i j = weightedFormanRicci G wv we j i := by
  classical
  have hsw : s(i, j) = s(j, i) := Sym2.eq_swap
  rw [weightedFormanRicci_apply, weightedFormanRicci_apply, hsw, add_comm]

/-- Evaluation of `weightedFormanRicci` with unit edge weights `we = 1`:
`κ^(FR)_{ij} = 2 w_i (1 - d_i / 2) + 2 w_j (1 - d_j / 2)`. -/
@[simp, grind =]
theorem weightedFormanRicci_ones_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (wv : V → ℝ) (i j : V) :
    weightedFormanRicci G wv 1 i j =
      2 * wv i * (1 - (G.degree i : ℝ) / 2) + 2 * wv j * (1 - (G.degree j : ℝ) / 2) := by
  rw [weightedFormanRicci_apply]
  simp only [Pi.one_apply, div_one, Real.sqrt_one, Finset.sum_const,
    G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
  ring

/-- Unit-weight Forman–Ricci curvature `weightedFormanRicci G 1 1 i j` coincides with
`G.frcCurvature s(i, j)`. -/
@[simp, grind =]
theorem weightedFormanRicci_ones_eq_frcCurvature (G : SimpleGraph V) (i j : V) :
    weightedFormanRicci G 1 1 i j = G.frcCurvature s(i, j) := by
  classical
  rw [weightedFormanRicci_ones_edge, SimpleGraph.frcCurvature_mk]
  simp only [Pi.one_apply]
  ring

end WeightedFormanRicci

/-! ### 2. Forman–Ricci Comparison and Two-Sided Summary (§4.2.3 & App. D.3) -/

section FormanComparison

variable {V : Type*} [Fintype V]

/-- For any active link `N.supportGraph.Adj i j`, the effective-resistance-scaled unit-weight
Forman–Ricci curvature is bounded above by the link resistance curvature:
`κ^(FR)_{ij}(1, 1) / ω_{ij} ≤ κ_{ij}`. -/
theorem weightedFormanRicci_div_le_linkCurvature {N : ResistorNetwork V} {i j : V}
    (hadj : N.supportGraph.Adj i j) :
    weightedFormanRicci N.supportGraph 1 1 i j / N.effectiveResistance i j ≤
      linkCurvature N i j := by
  classical
  rw [weightedFormanRicci_ones_edge, ← combDegree_eq_degree N i,
    ← combDegree_eq_degree N j]
  have h := linkCurvature_ge_of_adj hadj
  convert h using 2
  simp only [Pi.one_apply]; ring

/-- For any active link `N.supportGraph.Adj i j`, equality
`κ^(FR)_{ij}(1, 1) / ω_{ij} = κ_{ij}` holds if and only if **all** links incident to `i` and `j`
are cut links (bridges). -/
theorem weightedFormanRicci_div_eq_linkCurvature_iff {N : ResistorNetwork V} {i j : V}
    (hadj : N.supportGraph.Adj i j) :
    weightedFormanRicci N.supportGraph 1 1 i j / N.effectiveResistance i j =
        linkCurvature N i j ↔
      (∀ x : V, N.supportGraph.Adj i x → N.supportGraph.IsBridge s(i, x)) ∧
      (∀ y : V, N.supportGraph.Adj j y → N.supportGraph.IsBridge s(j, y)) := by
  classical
  have hωpos : 0 < N.effectiveResistance i j := effectiveResistance_pos_of_adj hadj
  rw [weightedFormanRicci_ones_edge, linkCurvature_eq_of_adj hadj,
    div_eq_div_iff hωpos.ne' hωpos.ne', mul_right_cancel_iff_of_pos hωpos]
  have hlhs : 2 * (1 : V → ℝ) i * (1 - (N.supportGraph.degree i : ℝ) / 2) +
      2 * (1 : V → ℝ) j * (1 - (N.supportGraph.degree j : ℝ) / 2) =
      4 - (N.supportGraph.degree i : ℝ) - (N.supportGraph.degree j : ℝ) := by
    simp only [Pi.one_apply]; ring
  have hrhs : 2 * (nodeCurvature N i + nodeCurvature N j) =
      4 - (∑ x ∈ N.supportGraph.neighborFinset i, relativeResistance N i x) -
        (∑ y ∈ N.supportGraph.neighborFinset j, relativeResistance N j y) := by
    rw [nodeCurvature_eq_sub_half_sum_neighborFinset N i,
      nodeCurvature_eq_sub_half_sum_neighborFinset N j]
    ring
  rw [hlhs, hrhs]
  have hsum_eq : (4 - (N.supportGraph.degree i : ℝ) - (N.supportGraph.degree j : ℝ) =
        4 - (∑ x ∈ N.supportGraph.neighborFinset i, relativeResistance N i x) -
          (∑ y ∈ N.supportGraph.neighborFinset j, relativeResistance N j y)) ↔
      (∑ x ∈ N.supportGraph.neighborFinset i, (1 - relativeResistance N i x)) +
        (∑ y ∈ N.supportGraph.neighborFinset j, (1 - relativeResistance N j y)) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      N.supportGraph.card_neighborFinset_eq_degree]
    constructor <;> intro h <;> linarith
  rw [hsum_eq]
  have hnn_i : ∀ x ∈ N.supportGraph.neighborFinset i, 0 ≤ 1 - relativeResistance N i x :=
    fun x _ ↦ sub_nonneg.mpr (relativeResistance_le_one N i x)
  have hnn_j : ∀ y ∈ N.supportGraph.neighborFinset j, 0 ≤ 1 - relativeResistance N j y :=
    fun y _ ↦ sub_nonneg.mpr (relativeResistance_le_one N j y)
  constructor
  · intro h0
    have hi0 : ∑ x ∈ N.supportGraph.neighborFinset i, (1 - relativeResistance N i x) = 0 :=
      le_antisymm (by linarith [Finset.sum_nonneg hnn_j]) (Finset.sum_nonneg hnn_i)
    have hj0 : ∑ y ∈ N.supportGraph.neighborFinset j, (1 - relativeResistance N j y) = 0 :=
      le_antisymm (by linarith [Finset.sum_nonneg hnn_i]) (Finset.sum_nonneg hnn_j)
    refine ⟨fun x hix ↦ (relativeResistance_eq_one_iff_isBridge hix).1 ?_,
      fun y hjy ↦ (relativeResistance_eq_one_iff_isBridge hjy).1 ?_⟩
    · linarith [(Finset.sum_eq_zero_iff_of_nonneg hnn_i).1 hi0 x
        ((N.supportGraph.mem_neighborFinset i x).2 hix)]
    · linarith [(Finset.sum_eq_zero_iff_of_nonneg hnn_j).1 hj0 y
        ((N.supportGraph.mem_neighborFinset j y).2 hjy)]
  · rintro ⟨hi, hj⟩
    have hi0 : ∑ x ∈ N.supportGraph.neighborFinset i, (1 - relativeResistance N i x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hix := (N.supportGraph.mem_neighborFinset i x).1 hx
        rw [(relativeResistance_eq_one_iff_isBridge hix).2 (hi x hix), sub_self]
    have hj0 : ∑ y ∈ N.supportGraph.neighborFinset j, (1 - relativeResistance N j y) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        have hjy := (N.supportGraph.mem_neighborFinset j y).1 hy
        rw [(relativeResistance_eq_one_iff_isBridge hjy).2 (hj y hjy), sub_self]
    linarith

/-- Forman–Ricci curvature with inverse weighted-degree node weights `w_v = k_v⁻¹` and unit link
weights is bounded above by the degree-normalized link resistance curvature. -/
theorem weightedFormanRicci_invDegree_div_le_normalized {N : ResistorNetwork V} {i j : V}
    (hadj : N.supportGraph.Adj i j) :
    weightedFormanRicci N.supportGraph (fun v ↦ (weightedDegree N v)⁻¹) 1 i j /
        N.effectiveResistance i j ≤
      normalizedLinkCurvature N i j := by
  classical
  have hωpos : 0 < N.effectiveResistance i j := effectiveResistance_pos_of_adj hadj
  have hki : 0 < weightedDegree N i := weightedDegree_pos_of_adj hadj
  have hkj : 0 < weightedDegree N j := weightedDegree_pos_of_adj hadj.symm
  rw [weightedFormanRicci_ones_edge, normalizedLinkCurvature_eq_of_adj hadj,
    ← combDegree_eq_degree N i, ← combDegree_eq_degree N j]
  refine div_le_div_of_nonneg_right ?_ hωpos.le
  have hi := mul_le_mul_of_nonneg_left (one_sub_half_combDegree_le_nodeCurvature N i)
    (mul_nonneg zero_le_two (inv_nonneg.mpr hki.le))
  have hj := mul_le_mul_of_nonneg_left (one_sub_half_combDegree_le_nodeCurvature N j)
    (mul_nonneg zero_le_two (inv_nonneg.mpr hkj.le))
  simp only [div_eq_mul_inv] at hi hj ⊢
  linarith

/-- Two-sided curvature sandwich across Forman–Ricci, link resistance, and resistance
Ollivier–Ricci curvature: for any active link `N.supportGraph.Adj i j` in a connected network,
`κ^(FR)_{ij}(1, 1) / ω_{ij} ≤ κ_{ij} ≤ κ^(OR)_{ij}`, with right-hand equality if `s(i, j)` is a
cut link, and full two-sided equality when all links incident to `i` and `j` are cut links. -/
theorem curvature_comparison_summary {N : ResistorNetwork V} (hconn : N.Connected) {i j : V}
    (hadj : N.supportGraph.Adj i j) :
    (weightedFormanRicci N.supportGraph 1 1 i j / N.effectiveResistance i j ≤
        linkCurvature N i j ∧
      linkCurvature N i j ≤ resistanceOllivierRicci N hconn i j) ∧
    (N.supportGraph.IsBridge s(i, j) →
      resistanceOllivierRicci N hconn i j = linkCurvature N i j) ∧
    ((∀ x : V, N.supportGraph.Adj i x → N.supportGraph.IsBridge s(i, x)) ∧
      (∀ y : V, N.supportGraph.Adj j y → N.supportGraph.IsBridge s(j, y)) →
        weightedFormanRicci N.supportGraph 1 1 i j / N.effectiveResistance i j =
          linkCurvature N i j ∧
        linkCurvature N i j = resistanceOllivierRicci N hconn i j) :=
  ⟨⟨weightedFormanRicci_div_le_linkCurvature hadj,
      linkCurvature_le_resistanceOllivierRicci hconn hadj⟩,
    fun hbr ↦ resistanceOllivierRicci_eq_linkCurvature_of_isBridge hconn hbr,
    fun hinc ↦ ⟨(weightedFormanRicci_div_eq_linkCurvature_iff hadj).2 hinc,
      (resistanceOllivierRicci_eq_linkCurvature_of_isBridge hconn (hinc.1 j hadj)).symm⟩⟩

end FormanComparison

/-! ### 3. Single-Bridge Disproof and Intended-Domain Witnesses -/

section Witnesses

private lemma effRes_fin {n : ℕ} (N : ResistorNetwork (Fin n)) (s t : Fin n) (φ : Fin n → ℝ)
    (h : ∀ x : Fin n, ∑ y : Fin n, N.conductance x y * (φ x - φ y) = unitDemand s t x) :
    N.effectiveResistance s t = φ s - φ t :=
  N.effectiveResistance_eq_of_isUnitPotential fun x ↦ by rw [N.netCurrent_apply]; exact h x

private lemma fin_degree_eq {n : ℕ} (N : ResistorNetwork (Fin n)) (v : Fin n) (s : Finset (Fin n))
    (hs : ∀ x : Fin n, x ∈ s ↔ 0 < N.conductance v x) :
    ∀ [DecidableRel N.supportGraph.Adj], N.supportGraph.degree v = s.card := by
  intro _
  rw [← N.supportGraph.card_neighborFinset_eq_degree]
  congr 1; ext x; rw [SimpleGraph.mem_neighborFinset, ResistorNetwork.supportGraph_adj, hs]

private lemma fin4_bridge_network_data :
    let w : Sym2 (Fin 4) → ℝ := fun e ↦
      if e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(1, 2) ∨ e = s(2, 3) then 1 else 0
    let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 4)) w
    N.Connected ∧ N.supportGraph.Adj 2 3 ∧ N.supportGraph.IsBridge s(2, 3) ∧
      N.effectiveResistance 2 3 = 1 ∧ linkCurvature N 2 3 = 2 / 3 ∧
      normalizedLinkCurvature N 2 3 = 8 / 9 ∧
      N.supportGraph.frcCurvature s(2, 3) = 0 ∧
      weightedDegree N 2 = 3 ∧ weightedDegree N 3 = 1 ∧
      (∀ [DecidableRel N.supportGraph.Adj], N.supportGraph.degree 2 = 3) ∧
      (∀ [DecidableRel N.supportGraph.Adj], N.supportGraph.degree 3 = 1) := by
  classical
  let w : Sym2 (Fin 4) → ℝ := fun e ↦
    if e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(1, 2) ∨ e = s(2, 3) then 1 else 0
  let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 4)) w
  have hadj02 : N.supportGraph.Adj 0 2 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hadj12 : N.supportGraph.Adj 1 2 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hadj23 : N.supportGraph.Adj 2 3 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hnadj03 : ¬ N.supportGraph.Adj 0 3 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hnadj13 : ¬ N.supportGraph.Adj 1 3 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hconn : N.Connected := by
    rw [ResistorNetwork.connected_iff]; refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hr : ∀ x : Fin 4, N.supportGraph.Reachable x 2 := fun x ↦ by
      fin_cases x <;> [exact hadj02.reachable; exact hadj12.reachable; exact .rfl;
        exact hadj23.symm.reachable]
    exact (hr u).trans (hr v).symm
  have hR02 : N.effectiveResistance 0 2 = 2 / 3 := by
    rw [effRes_fin N 0 2 (fun | 0 => 2 / 3 | 1 => 1 / 3 | 2 => 0 | 3 => 0) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N, w] <;> norm_num]; norm_num
  have hR12 : N.effectiveResistance 1 2 = 2 / 3 := by
    rw [effRes_fin N 1 2 (fun | 0 => 1 / 3 | 1 => 2 / 3 | 2 => 0 | 3 => 0) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N, w] <;> norm_num]; norm_num
  have hR23 : N.effectiveResistance 2 3 = 1 := by
    rw [effRes_fin N 2 3 (fun | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 0) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N, w]]; norm_num
  have hrel02 : relativeResistance N 0 2 = 2 / 3 := by
    rw [relativeResistance_def, hR02]; simp [N, w]
  have hrel12 : relativeResistance N 1 2 = 2 / 3 := by
    rw [relativeResistance_def, hR12]; simp [N, w]
  have hrel23 : relativeResistance N 2 3 = 1 := by
    rw [relativeResistance_def, hR23]; simp [N, w]
  have hp2 : nodeCurvature N 2 = -1 / 6 := by
    rw [nodeCurvature_def, Fin.sum_univ_four, relativeResistance_symm N 2 0,
      relativeResistance_symm N 2 1, hrel02, hrel12, relativeResistance_self, hrel23]; norm_num
  have hp3 : nodeCurvature N 3 = 1 / 2 := by
    rw [nodeCurvature_def, Fin.sum_univ_four, relativeResistance_symm N 3 0,
      relativeResistance_symm N 3 1, relativeResistance_symm N 3 2,
      relativeResistance_eq_zero_of_not_adj hnadj03,
      relativeResistance_eq_zero_of_not_adj hnadj13,
      hrel23, relativeResistance_self]; norm_num
  have hk2 : weightedDegree N 2 = 3 := by
    rw [weightedDegree_def, Fin.sum_univ_four]; simp [N, w]; norm_num
  have hk3 : weightedDegree N 3 = 1 := by
    rw [weightedDegree_def, Fin.sum_univ_four]; simp [N, w]
  have hd2 : ∀ [DecidableRel N.supportGraph.Adj], N.supportGraph.degree 2 = 3 :=
    fun {_} ↦ fin_degree_eq N 2 {0, 1, 3} fun x ↦ by fin_cases x <;> simp [N, w]
  have hd3 : ∀ [DecidableRel N.supportGraph.Adj], N.supportGraph.degree 3 = 1 :=
    fun {_} ↦ fin_degree_eq N 3 {2} fun x ↦ by fin_cases x <;> simp [N, w]
  refine ⟨hconn, hadj23, (relativeResistance_eq_one_iff_isBridge hadj23).1 hrel23,
    hR23, by rw [linkCurvature_eq_of_adj hadj23, hp2, hp3, hR23]; norm_num,
    by rw [normalizedLinkCurvature_eq_of_adj hadj23, hp2, hp3, hk2, hk3, hR23]
       norm_num,
    by rw [SimpleGraph.frcCurvature_mk, hd2, hd3]; norm_num, hk2, hk3, hd2, hd3⟩

/-- Single-bridge equality disproof: on the `Fin 4` paw graph (triangle `{0, 1, 2}` plus pendant
bridge `{2, 3}` with unit edge weights `c = 1`), `s(2, 3)` is a cut link yet
`frcCurvature s(2, 3) / ω_{23} = 0 < 2 / 3 = linkCurvature N 2 3`, so being a cut link alone is
not sufficient for equality between resistance-scaled Forman–Ricci curvature and link resistance
curvature. -/
theorem not_frcCurvature_div_eq_linkCurvature_iff_isBridge :
    ¬ (∀ (V : Type) [Fintype V] (N : ResistorNetwork V),
      N.Connected → (∀ i j : V, N.supportGraph.Adj i j → N.conductance i j = 1) →
        ∀ i j : V, N.supportGraph.Adj i j →
          (N.supportGraph.frcCurvature s(i, j) / N.effectiveResistance i j =
            linkCurvature N i j ↔ N.supportGraph.IsBridge s(i, j))) := by
  classical
  intro hclaim
  let w : Sym2 (Fin 4) → ℝ := fun e ↦
    if e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(1, 2) ∨ e = s(2, 3) then 1 else 0
  let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 4)) w
  obtain ⟨hconn, hadj23, hbr23, hR23, hκ23, _, hfrc, _⟩ := fin4_bridge_network_data
  have hunit : ∀ i j : Fin 4, N.supportGraph.Adj i j → N.conductance i j = 1 := fun i j hij ↦ by
    rw [ResistorNetwork.supportGraph_adj] at hij
    fin_cases i <;> fin_cases j <;> simp [N, w] at hij ⊢
  have heq := (hclaim (Fin 4) N hconn hunit 2 3 hadj23).2 hbr23
  rw [hfrc, hR23, hκ23] at heq
  norm_num at heq

/-- **Tree `P_3` curvature comparison witness**: on `P_3` (`0 - 1 - 2`, unit weights), all links
incident to `0` and `1` are bridges, so
`κ^(FR)_{01}(1, 1) / ω_{01} = κ_{01} = κ^(OR)_{01} = 1` and
`κ^(FR)_{01}(1/k, 1) / ω_{01} = κ^(norm)_{01} = κ^(LLY)_{01} = 1`. -/
theorem exists_P3_curvature_comparison_witness :
    let w : Sym2 (Fin 3) → ℝ := fun e ↦ if e = s(0, 1) ∨ e = s(1, 2) then 1 else 0
    let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 3)) w
    ∃ hconn : N.Connected,
      N.supportGraph.Adj 0 1 ∧
      weightedFormanRicci N.supportGraph 1 1 0 1 / N.effectiveResistance 0 1 = 1 ∧
      linkCurvature N 0 1 = 1 ∧
      resistanceOllivierRicci N hconn 0 1 = 1 ∧
      weightedFormanRicci N.supportGraph (fun v ↦ (weightedDegree N v)⁻¹) 1 0 1 /
        N.effectiveResistance 0 1 = 1 ∧
      normalizedLinkCurvature N 0 1 = 1 ∧
      resistanceLLYCurvature N hconn 0 1 = 1 := by
  classical
  let w : Sym2 (Fin 3) → ℝ := fun e ↦ if e = s(0, 1) ∨ e = s(1, 2) then 1 else 0
  let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 3)) w
  have hadj01 : N.supportGraph.Adj 0 1 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hadj12 : N.supportGraph.Adj 1 2 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hnadj02 : ¬ N.supportGraph.Adj 0 2 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hconn : N.Connected := by
    rw [ResistorNetwork.connected_iff]; refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hr : ∀ x : Fin 3, N.supportGraph.Reachable x 1 := fun x ↦ by
      fin_cases x <;> [exact hadj01.reachable; exact .rfl; exact hadj12.symm.reachable]
    exact (hr u).trans (hr v).symm
  have hR01 : N.effectiveResistance 0 1 = 1 := by
    rw [effRes_fin N 0 1 (fun | 0 => 1 | 1 => 0 | 2 => 0) fun x ↦ by
      rw [Fin.sum_univ_three, unitDemand_def]; fin_cases x <;> simp [N, w]]; norm_num
  have hR12 : N.effectiveResistance 1 2 = 1 := by
    rw [effRes_fin N 1 2 (fun | 0 => 1 | 1 => 1 | 2 => 0) fun x ↦ by
      rw [Fin.sum_univ_three, unitDemand_def]; fin_cases x <;> simp [N, w]]; norm_num
  have hrel01 : relativeResistance N 0 1 = 1 := by
    rw [relativeResistance_def, hR01]; simp [N, w]
  have hrel12 : relativeResistance N 1 2 = 1 := by
    rw [relativeResistance_def, hR12]; simp [N, w]
  have hbr01 : N.supportGraph.IsBridge s(0, 1) :=
    (relativeResistance_eq_one_iff_isBridge hadj01).1 hrel01
  have hbr12 : N.supportGraph.IsBridge s(1, 2) :=
    (relativeResistance_eq_one_iff_isBridge hadj12).1 hrel12
  have hp0 : nodeCurvature N 0 = 1 / 2 := by
    rw [nodeCurvature_def, Fin.sum_univ_three, relativeResistance_self,
      hrel01, relativeResistance_eq_zero_of_not_adj hnadj02]; norm_num
  have hp1 : nodeCurvature N 1 = 0 := by
    rw [nodeCurvature_def, Fin.sum_univ_three, relativeResistance_symm N 1 0,
      hrel01, relativeResistance_self, hrel12]; norm_num
  have hk0 : weightedDegree N 0 = 1 := by
    rw [weightedDegree_def, Fin.sum_univ_three]; simp [N, w]
  have hk1 : weightedDegree N 1 = 2 := by
    rw [weightedDegree_def, Fin.sum_univ_three]; simp [N, w]; norm_num
  have hκ01 : linkCurvature N 0 1 = 1 := by
    rw [linkCurvature_eq_of_adj hadj01, hp0, hp1, hR01]; norm_num
  have hκn01 : normalizedLinkCurvature N 0 1 = 1 := by
    rw [normalizedLinkCurvature_eq_of_adj hadj01, hp0, hp1, hk0, hk1, hR01]
    norm_num
  have hinc : (∀ x : Fin 3, N.supportGraph.Adj 0 x → N.supportGraph.IsBridge s(0, x)) ∧
      (∀ y : Fin 3, N.supportGraph.Adj 1 y → N.supportGraph.IsBridge s(1, y)) := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · fin_cases x
      · exact absurd hx (N.supportGraph.loopless.irrefl 0)
      · exact hbr01
      · exact absurd hx hnadj02
    · fin_cases y
      · rw [Sym2.eq_swap]; exact hbr01
      · exact absurd hy (N.supportGraph.loopless.irrefl 1)
      · exact hbr12
  obtain ⟨hfr_eq, hor_eq⟩ := (curvature_comparison_summary hconn hadj01).2.2 hinc
  have hd0 := fin_degree_eq N 0 {1} fun x ↦ by fin_cases x <;> simp [N, w]
  have hd1 := fin_degree_eq N 1 {0, 2} fun x ↦ by fin_cases x <;> simp [N, w]
  have hfr_norm : weightedFormanRicci N.supportGraph
      (fun v ↦ (weightedDegree N v)⁻¹) 1 0 1 / N.effectiveResistance 0 1 = 1 := by
    rw [weightedFormanRicci_ones_edge, hk0, hk1, hd0, hd1, hR01]; norm_num
  refine ⟨hconn, hadj01, hfr_eq.trans hκ01, hκ01, hor_eq.symm.trans hκ01, hfr_norm, hκn01,
    (resistanceLLYCurvature_eq_of_isBridge hconn hbr01).trans hκn01⟩

/-- **Sharp bridge-gap `Fin 4` witness**: on `Fin 4` (triangle `{0, 1, 2}` plus bridge `{2, 3}`
with unit weights), `s(2, 3)` is a bridge with
`κ^(FR)_{23} / ω_{23} = 0 < 2/3 = κ_{23} = κ^(OR)_{23}` and
`κ^(FR)_{23}(1/k, 1) / ω_{23} = 2/3 < 8/9 = κ^(norm)_{23} = κ^(LLY)_{23}`. -/
theorem exists_fin4_bridge_curvature_comparison_witness :
    let w : Sym2 (Fin 4) → ℝ := fun e ↦
      if e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(1, 2) ∨ e = s(2, 3) then 1 else 0
    let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 4)) w
    ∃ hconn : N.Connected,
      N.supportGraph.Adj 2 3 ∧ N.supportGraph.IsBridge s(2, 3) ∧
      weightedFormanRicci N.supportGraph 1 1 2 3 / N.effectiveResistance 2 3 = 0 ∧
      linkCurvature N 2 3 = 2 / 3 ∧
      resistanceOllivierRicci N hconn 2 3 = 2 / 3 ∧
      weightedFormanRicci N.supportGraph (fun v ↦ (weightedDegree N v)⁻¹) 1 2 3 /
        N.effectiveResistance 2 3 = 2 / 3 ∧
      normalizedLinkCurvature N 2 3 = 8 / 9 ∧
      resistanceLLYCurvature N hconn 2 3 = 8 / 9 := by
  classical
  let w : Sym2 (Fin 4) → ℝ := fun e ↦
    if e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(1, 2) ∨ e = s(2, 3) then 1 else 0
  let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 4)) w
  obtain ⟨hconn, hadj23, hbr23, hR23, hκ23, hκn23, hfrc, hk2, hk3, hd2, hd3⟩ :=
    fin4_bridge_network_data
  have hfr_unit : weightedFormanRicci N.supportGraph 1 1 2 3 /
      N.effectiveResistance 2 3 = 0 := by
    rw [weightedFormanRicci_ones_eq_frcCurvature, hfrc, hR23]; norm_num
  have hfr_norm : weightedFormanRicci N.supportGraph
      (fun v ↦ (weightedDegree N v)⁻¹) 1 2 3 / N.effectiveResistance 2 3 = 2 / 3 := by
    rw [weightedFormanRicci_ones_edge, hk2, hk3, hd2, hd3, hR23]; norm_num
  exact ⟨hconn, hadj23, hbr23, hfr_unit, hκ23,
    (resistanceOllivierRicci_eq_linkCurvature_of_isBridge hconn hbr23).trans hκ23,
    hfr_norm, hκn23,
    (resistanceLLYCurvature_eq_of_isBridge hconn hbr23).trans hκn23⟩

/-- **Complete graph `K_4` strict comparison witness**: on `K_4` with unit edge weights,
`κ^(FR)_{01}(1, 1) / ω_{01} = -4 < 0 < 2 = κ_{01} < 4 = κ^(OR)_{01}`, witnessing strict separation
across all three curvature notions. -/
theorem exists_K4_curvature_comparison_witness :
    let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ 1)
    ∃ hconn : N.Connected,
      N.supportGraph.Adj 0 1 ∧
      weightedFormanRicci N.supportGraph 1 1 0 1 / N.effectiveResistance 0 1 = -4 ∧
      linkCurvature N 0 1 = 2 ∧
      resistanceOllivierRicci N hconn 0 1 = 4 ∧
      weightedFormanRicci N.supportGraph 1 1 0 1 / N.effectiveResistance 0 1 < 0 ∧
      0 < linkCurvature N 0 1 ∧
      linkCurvature N 0 1 ≤ resistanceOllivierRicci N hconn 0 1 := by
  classical
  let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ 1)
  have hsup : N.supportGraph = ⊤ :=
    weightedResistorNetwork_supportGraph (⊤ : SimpleGraph (Fin 4)) (fun _ _ ↦ one_pos)
  have hconn : N.Connected :=
    (weightedResistorNetwork_connected_iff (⊤ : SimpleGraph (Fin 4)) (fun _ _ ↦ one_pos)).2
      (SimpleGraph.Connected.mk fun u v ↦ by
        by_cases huv : u = v
        · subst huv; exact .rfl
        · exact SimpleGraph.Adj.reachable huv)
  have hadj01 : N.supportGraph.Adj 0 1 := by rw [hsup]; decide
  have hRij : ∀ i j : Fin 4, i ≠ j → N.effectiveResistance i j = 1 / 2 := by
    intro i j hij
    let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
    let σ : Equiv.Perm (Fin 4) := Equiv.swap (σ₁ 1) j * σ₁
    have h0 : σ 0 = i := by
      change Equiv.swap (σ₁ 1) j (σ₁ 0) = i
      rw [Equiv.swap_apply_left 0 i,
        Equiv.swap_apply_of_ne_of_ne (by
          rw [← Equiv.swap_apply_left 0 i]; exact σ₁.injective.ne (by decide)) hij]
    have h1 : σ 1 = j := Equiv.swap_apply_left _ _
    have hR01 : N.effectiveResistance 0 1 = 1 / 2 := by
      rw [effRes_fin N 0 1 (fun | 0 => 1 / 2 | 1 => 0 | 2 => 1 / 4 | 3 => 1 / 4) fun x ↦ by
        rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N] <;> norm_num]; norm_num
    have hmap := N.effectiveResistance_map σ 0 1
    have hNmap : N.map σ = N := by
      ext a b
      rw [ResistorNetwork.map_conductance]
      by_cases hab : a = b
      · subst hab; simp [N]
      · simp [N, hab, σ.symm.injective.ne hab]
    rwa [hNmap, h0, h1, hR01] at hmap
  have hrel01 : ∀ j : Fin 4, j ≠ 0 → relativeResistance N 0 j = 1 / 2 := fun j hj ↦ by
    rw [relativeResistance_def, hRij 0 j hj.symm]; simp [N, hj.symm]
  have hrel1j : ∀ j : Fin 4, j ≠ 1 → relativeResistance N 1 j = 1 / 2 := fun j hj ↦ by
    rw [relativeResistance_def, hRij 1 j hj.symm]; simp [N, hj.symm]
  have hp0 : nodeCurvature N 0 = 1 / 4 := by
    rw [nodeCurvature_def, Fin.sum_univ_four, relativeResistance_self,
      hrel01 1 (by decide), hrel01 2 (by decide), hrel01 3 (by decide)]; norm_num
  have hp1 : nodeCurvature N 1 = 1 / 4 := by
    rw [nodeCurvature_def, Fin.sum_univ_four, hrel1j 0 (by decide),
      relativeResistance_self, hrel1j 2 (by decide), hrel1j 3 (by decide)]; norm_num
  have hκ01 : linkCurvature N 0 1 = 2 := by
    rw [linkCurvature_eq_of_adj hadj01, hp0, hp1, hRij 0 1 (by decide)]; norm_num
  have hd : ∀ v : Fin 4, N.supportGraph.degree v = 3 := fun v ↦ by
    have h := fin_degree_eq N v (Finset.univ.erase v) fun x ↦ by
      by_cases hvx : v = x <;> simp [N, hvx, ne_comm]
    rwa [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at h
  have hfr : weightedFormanRicci N.supportGraph 1 1 0 1 /
      N.effectiveResistance 0 1 = -4 := by
    rw [weightedFormanRicci_ones_edge, hd 0, hd 1, hRij 0 1 (by decide)]
    simp only [Pi.one_apply]; norm_num
  have hW_eq : ∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
      (TauCeti.wassersteinEDist 1
        (lazyWalkMeasure N hconn t 0) (lazyWalkMeasure N hconn t 1)).toReal = (1 - 4 * t) / 2 := by
    intro t ht0 ht14
    have hk0 : weightedDegree N 0 = 3 := by
      rw [weightedDegree_def, Fin.sum_univ_four]; simp [N]; norm_num
    have hk1 : weightedDegree N 1 = 3 := by
      rw [weightedDegree_def, Fin.sum_univ_four]; simp [N]; norm_num
    have htk0 : t * weightedDegree N 0 ≤ 1 := by rw [hk0]; linarith
    have htk1 : t * weightedDegree N 1 ≤ 1 := by rw [hk1]; linarith
    have hle : (TauCeti.wassersteinEDist 1
        (lazyWalkMeasure N hconn t 0) (lazyWalkMeasure N hconn t 1)).toReal ≤ (1 - 4 * t) / 2 := by
      let W : Fin 4 → Fin 4 → ℝ := fun x y ↦
        if x = 0 ∧ y = 1 then 1 - 4 * t else if x = y then t else 0
      have hW_coup : MeasureTheory.IsDiscreteCoupling
          (lazyWalkVec N t 0) (lazyWalkVec N t 1) W := by
        refine ⟨fun x y ↦ by dsimp only [W]; split_ifs <;> linarith, fun x ↦ ?_, fun y ↦ ?_⟩
        · (fin_cases x <;>
            (rw [Fin.sum_univ_four]
             simp only [W, lazyWalkVec_apply, hk0]; simp [N]))
          ring
        · (fin_cases y <;>
            (rw [Fin.sum_univ_four]
             simp only [W, lazyWalkVec_apply, hk1]; simp [N]))
          ring
      have hc := wassersteinEDist_lazyWalkMeasure_le_of_isDiscreteCoupling hconn hW_coup
      refine hc.trans_eq ?_
      rw [Fin.sum_univ_four]
      simp only [Fin.sum_univ_four, W, N.effectiveResistance_self, mul_zero]
      simp [hRij 0 1 (by decide)]; ring
    have hge : (1 - 4 * t) / 2 ≤ (TauCeti.wassersteinEDist 1
        (lazyWalkMeasure N hconn t 0) (lazyWalkMeasure N hconn t 1)).toReal := by
      let fV : Fin 4 → ℝ := fun | 0 => 1 / 2 | 1 => 0 | 2 => 1 / 4 | 3 => 1 / 4
      have hlip : ∀ x y : Fin 4, |fV x - fV y| ≤ N.effectiveResistance x y := fun x y ↦ by
        by_cases hxy : x = y
        · subst hxy; simp
        · rw [hRij x y hxy]
          fin_cases x <;> fin_cases y <;> simp [fV] at hxy ⊢ <;> norm_num
      have hkr := le_wassersteinEDist_lazyWalkMeasure_of_lipschitz
        hconn ht0.le htk0 ht0.le htk1 hlip
      simp only [Fin.sum_univ_four, lazyWalkVec_apply, hk0, hk1] at hkr
      simp [N, fV] at hkr
      linarith
    exact le_antisymm hle hge
  have hor01 : resistanceOllivierRicci N hconn 0 1 = 4 := by
    refine tendsto_nhds_unique
      (tendsto_resistanceOllivierRicci hconn (by decide : (0 : Fin 4) ≠ 1))
      (Tendsto.congr' ?_ tendsto_const_nhds)
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
    rw [hW_eq t ht.1 ht.2, hRij 0 1 (by decide)]
    field_simp [ht.1.ne']; ring
  exact ⟨hconn, hadj01, hfr, hκ01, hor01, by rw [hfr]; norm_num, by rw [hκ01]; norm_num,
    by rw [hκ01, hor01]; norm_num⟩

end Witnesses

attribute [nolint defsWithUnderscore] weightedFormanRicci

end Papers.arxiv_2201_06385

end
