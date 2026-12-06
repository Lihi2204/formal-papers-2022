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

public import PaperLib.Combinatorics.ElectricalNetwork.BlockResistance

/-!
# Effective Resistance, Relative Resistance, and Resistance Curvature (`arXiv:2201.06385v3`)

Formalization of Sections 2.2 and 3 (and Appendix A.1–A.2) of Devriendt & Lambiotte,
*Discrete curvature on graphs from the effective resistance* (`main_arXiv.tex`,
`arXiv:2201.06385v3`).

## Main declarations

- **Weighted graphs & preliminaries**: `Papers.arxiv_2201_06385.weightedResistorNetwork`,
  `Papers.arxiv_2201_06385.weightedResistorNetwork_supportGraph`,
  `Papers.arxiv_2201_06385.weightedResistorNetwork_connected_iff`,
  `Papers.arxiv_2201_06385.combDegree`, `Papers.arxiv_2201_06385.componentCount`,
  `Papers.arxiv_2201_06385.linkCount`, `Papers.arxiv_2201_06385.weightedDegree`,
  `Papers.arxiv_2201_06385.rank_laplacianMatrix_eq`,
  `Papers.arxiv_2201_06385.finrank_ker_laplacianMatrix_eq`,
  `Papers.arxiv_2201_06385.effectiveResistance_eq_unitDemand_dotProduct`.
- **Min/max principle, resistance metric & Rayleigh**:
  `Papers.arxiv_2201_06385.isUnitPotential_mem_Icc_of_reachable`,
  `Papers.arxiv_2201_06385.effectiveResistance_triangle_of_reachable`,
  `Papers.arxiv_2201_06385.metricSpaceOfConnected`,
  `Papers.arxiv_2201_06385.metricSpaceOfConnected_dist`,
  `Papers.arxiv_2201_06385.effectiveResistance_anti_of_le_of_connected`,
  `Papers.arxiv_2201_06385.deleteEdge`,
  `Papers.arxiv_2201_06385.effectiveResistance_le_deleteEdge`.
- **Relative resistance, cut edges & Foster**:
  `Papers.arxiv_2201_06385.effectiveResistance_pos_of_adj`,
  `Papers.arxiv_2201_06385.relativeResistance`,
  `Papers.arxiv_2201_06385.relativeResistanceSym2`,
  `Papers.arxiv_2201_06385.relativeResistance_pos_of_adj`,
  `Papers.arxiv_2201_06385.relativeResistance_le_one`,
  `Papers.arxiv_2201_06385.relativeResistance_eq_one_iff_isBridge`,
  `Papers.arxiv_2201_06385.foster_relativeResistance_sum`,
  `Papers.arxiv_2201_06385.sum_sym2_relativeResistance_eq`,
  `Papers.arxiv_2201_06385.sum_edgeFinset_relativeResistanceSym2_eq`.
- **Resistance curvature & scaling**: `Papers.arxiv_2201_06385.nodeCurvature`,
  `Papers.arxiv_2201_06385.one_sub_half_combDegree_le_nodeCurvature`,
  `Papers.arxiv_2201_06385.nodeCurvature_le_half_of_combDegree_pos`,
  `Papers.arxiv_2201_06385.sum_nodeCurvature_eq_componentCount`,
  `Papers.arxiv_2201_06385.linkCurvature`,
  `Papers.arxiv_2201_06385.linkCurvatureSym2`,
  `Papers.arxiv_2201_06385.normalizedLinkCurvature`,
  `Papers.arxiv_2201_06385.normalizedLinkCurvatureSym2`,
  `Papers.arxiv_2201_06385.relativeResistance_scale_of_pos`,
  `Papers.arxiv_2201_06385.nodeCurvature_scale_of_pos`,
  `Papers.arxiv_2201_06385.linkCurvature_scale_of_pos`,
  `Papers.arxiv_2201_06385.normalizedLinkCurvature_scale_of_pos`.
- **Witnesses**: `Papers.arxiv_2201_06385.exists_K3_curvature_witness`,
  `Papers.arxiv_2201_06385.exists_weighted_triangle_curvature_witness`,
  `Papers.arxiv_2201_06385.exists_connected_weighted_fin4_curvature_witness`,
  `Papers.arxiv_2201_06385.exists_disconnected_two_component_fin4_curvature_witness`.

## Source correspondence

`main_arXiv.tex` (§2.2 L161–208, §3 L214–250, App. A.1–A.2 L555–614):
weighted graphs `(G, w)` (`weightedResistorNetwork`), degrees and rank/nullity (`combDegree`,
`weightedDegree`, `componentCount`, `linkCount`, `rank_laplacianMatrix_eq`,
`finrank_ker_laplacianMatrix_eq`), Theorem 1 (`metricSpaceOfConnected`), Rayleigh monotonicity
(`effectiveResistance_anti_of_le_of_connected`, `deleteEdge`), relative resistance, bridge
characterization, and Foster's theorem (`relativeResistance*`, `foster_*`), node/link/normalized
curvatures (`nodeCurvature*`, `linkCurvature*`, `normalizedLinkCurvature*`), and scaling laws.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_06385

open ElectricalNetwork

/-! ### 1. Weighted Simple Graphs and Combinatorial Preliminaries -/

section WeightedGraphs

variable {V : Type*}

/-- Canonical resistor network induced by `(G, w)` (truncating non-edges and `w ≤ 0` to `0`). -/
noncomputable def weightedResistorNetwork (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    ResistorNetwork V where
  conductance x y := @ite ℝ (G.Adj x y) (Classical.propDecidable _) (max (w s(x, y)) 0) 0
  conductance_nonneg x y := by classical split_ifs <;> [exact le_max_right _ _; exact le_rfl]
  conductance_symm x y := by
    classical by_cases h : G.Adj x y
    · simp [h, h.symm, Sym2.eq_swap]
    · simp [h, show ¬ G.Adj y x from fun hyx ↦ h hyx.symm]
  conductance_self x := by classical simp

theorem weightedResistorNetwork_def (G : SimpleGraph V) (w : Sym2 V → ℝ) (x y : V) :
    (weightedResistorNetwork G w).conductance x y =
      @ite ℝ (G.Adj x y) (Classical.propDecidable _) (max (w s(x, y)) 0) 0 := by
  unfold weightedResistorNetwork; rfl

@[simp, grind =]
theorem weightedResistorNetwork_conductance_of_adj {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {x y : V} (hadj : G.Adj x y) (hw : 0 ≤ w s(x, y)) :
    (weightedResistorNetwork G w).conductance x y = w s(x, y) := by
  rw [weightedResistorNetwork_def]; simp only [hadj, ↓reduceIte, max_eq_left hw]

@[simp, grind =]
theorem weightedResistorNetwork_conductance_of_not_adj (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {x y : V} (hnadj : ¬ G.Adj x y) : (weightedResistorNetwork G w).conductance x y = 0 := by
  rw [weightedResistorNetwork_def]; simp only [hnadj, ↓reduceIte]

theorem weightedResistorNetwork_supportGraph (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) : (weightedResistorNetwork G w).supportGraph = G := by
  ext x y; rw [ResistorNetwork.supportGraph_adj]
  by_cases h : G.Adj x y
  · have hp := hw s(x, y) (G.mem_edgeSet.mpr h)
    rw [weightedResistorNetwork_conductance_of_adj h hp.le]; exact iff_of_true hp h
  · rw [weightedResistorNetwork_conductance_of_not_adj G w h]; exact iff_of_false (lt_irrefl 0) h

theorem weightedResistorNetwork_connected_iff (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    (weightedResistorNetwork G w).Connected ↔ G.Connected := by
  rw [ResistorNetwork.connected_iff, weightedResistorNetwork_supportGraph G hw]

theorem weightedResistorNetwork_one (G : SimpleGraph V) :
    weightedResistorNetwork G (fun _ ↦ 1) = G.resistorNetwork 1 := by
  ext x y; by_cases h : G.Adj x y
  · rw [weightedResistorNetwork_conductance_of_adj h zero_le_one,
      SimpleGraph.resistorNetwork_conductance_of_adj one_pos h, inv_one]
  · rw [weightedResistorNetwork_conductance_of_not_adj G _ h,
      SimpleGraph.resistorNetwork_conductance_of_not_adj 1 h]

theorem weightedResistorNetwork_laplacianMatrix_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (i j : V) : (weightedResistorNetwork G w).laplacianMatrix i j =
      if i = j then ∑ k ∈ G.neighborFinset i, w s(i, k)
      else if G.Adj i j then -w s(i, j) else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, ResistorNetwork.laplacianMatrix_apply_diag]
    rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset i))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hadj := (G.mem_neighborFinset i k).mp hk
      exact weightedResistorNetwork_conductance_of_adj hadj (hw _ (G.mem_edgeSet.mpr hadj))
    · intro k _ hk; rw [G.mem_neighborFinset] at hk
      exact weightedResistorNetwork_conductance_of_not_adj G w hk
  · rw [ResistorNetwork.laplacianMatrix_apply_ne _ hij]
    by_cases hadj : G.Adj i j
    · simp only [hij, hadj, ↓reduceIte]
      rw [weightedResistorNetwork_conductance_of_adj hadj (hw _ (G.mem_edgeSet.mpr hadj))]
    · simp only [hij, hadj, ↓reduceIte]
      rw [weightedResistorNetwork_conductance_of_not_adj G w hadj, neg_zero]

end WeightedGraphs

section GraphPreliminaries

variable {V : Type*}

/-- Combinatorial degree `d_i` of vertex `i` in `N.supportGraph`. -/
noncomputable def combDegree (N : ResistorNetwork V) (i : V) : ℕ :=
  {j | N.supportGraph.Adj i j}.ncard

theorem combDegree_def (N : ResistorNetwork V) (i : V) :
    combDegree N i = {j | N.supportGraph.Adj i j}.ncard := by unfold combDegree; rfl

theorem combDegree_eq_degree (N : ResistorNetwork V) (i : V)
    [Fintype (N.supportGraph.neighborSet i)] : combDegree N i = N.supportGraph.degree i := by
  rw [combDegree_def]; exact N.supportGraph.ncard_neighborSet i

theorem combDegree_eq_card_neighborFinset (N : ResistorNetwork V) (i : V)
    [Fintype (N.supportGraph.neighborSet i)] :
    combDegree N i = (N.supportGraph.neighborFinset i).card := by
  rw [combDegree_eq_degree, N.supportGraph.card_neighborFinset_eq_degree]

theorem exists_adj_of_combDegree_pos {N : ResistorNetwork V} {i : V} (hd : 0 < combDegree N i) :
    ∃ j : V, N.supportGraph.Adj i j := by
  rw [combDegree_def] at hd; exact Set.nonempty_of_ncard_ne_zero hd.ne'

/-- Number of connected components `β(N)` of `N.supportGraph`. -/
noncomputable def componentCount (N : ResistorNetwork V) : ℕ :=
  Nat.card N.supportGraph.ConnectedComponent

theorem componentCount_def (N : ResistorNetwork V) :
    componentCount N = Nat.card N.supportGraph.ConnectedComponent := by unfold componentCount; rfl

theorem componentCount_eq_fintype_card (N : ResistorNetwork V)
    [Fintype N.supportGraph.ConnectedComponent] :
    componentCount N = Fintype.card N.supportGraph.ConnectedComponent := by
  rw [componentCount_def, Nat.card_eq_fintype_card]

theorem componentCount_le_card [Fintype V] (N : ResistorNetwork V) :
    componentCount N ≤ Fintype.card V := by
  classical
  have : Finite N.supportGraph.ConnectedComponent := Finite.of_surjective _ Quot.exists_rep
  let : Fintype N.supportGraph.ConnectedComponent := Fintype.ofFinite _
  rw [componentCount_eq_fintype_card N]
  exact Fintype.card_le_of_surjective N.supportGraph.connectedComponentMk Quot.exists_rep

theorem componentCount_of_connected {N : ResistorNetwork V} (hconn : N.Connected) :
    componentCount N = 1 := by
  have : Nonempty V := hconn.nonempty
  have : Subsingleton N.supportGraph.ConnectedComponent := ⟨fun a b ↦ by
    induction a using Quot.ind with | _ u => induction b using Quot.ind with | _ v =>
    exact SimpleGraph.ConnectedComponent.eq.mpr (hconn.preconnected u v)⟩
  have : Nonempty N.supportGraph.ConnectedComponent :=
    ⟨N.supportGraph.connectedComponentMk (Classical.arbitrary V)⟩
  rw [componentCount_def, Nat.card_unique]

theorem componentCount_eq_one_iff_connected [Finite V] [Nonempty V] (N : ResistorNetwork V) :
    componentCount N = 1 ↔ N.Connected := by
  refine ⟨fun h1 ↦ ?_, componentCount_of_connected⟩
  classical
  have : Finite N.supportGraph.ConnectedComponent := Finite.of_surjective _ Quot.exists_rep
  let : Fintype N.supportGraph.ConnectedComponent := Fintype.ofFinite _
  rw [componentCount_eq_fintype_card N] at h1
  have hsub : Subsingleton N.supportGraph.ConnectedComponent :=
    Fintype.card_le_one_iff_subsingleton.mp h1.le
  exact SimpleGraph.Connected.mk fun u v ↦ SimpleGraph.ConnectedComponent.exact
    (hsub.elim (N.supportGraph.connectedComponentMk u) (N.supportGraph.connectedComponentMk v))

/-- Number of active undirected edges `m(N)` in `N.supportGraph`. -/
noncomputable def linkCount (N : ResistorNetwork V) : ℕ := N.supportGraph.edgeSet.ncard

theorem linkCount_def (N : ResistorNetwork V) : linkCount N = N.supportGraph.edgeSet.ncard := by
  unfold linkCount; rfl

theorem linkCount_eq_card_edgeFinset (N : ResistorNetwork V) [Fintype N.supportGraph.edgeSet] :
    linkCount N = N.supportGraph.edgeFinset.card := by
  rw [linkCount_def, ← Set.fintypeCard_eq_ncard, N.supportGraph.card_edgeSet]

/-- Weighted degree `k_i = ∑ j, c(i, j)` of vertex `i`. -/
def weightedDegree [Fintype V] (N : ResistorNetwork V) (i : V) : ℝ := ∑ j : V, N.conductance i j

theorem weightedDegree_def [Fintype V] (N : ResistorNetwork V) (i : V) :
    weightedDegree N i = ∑ j : V, N.conductance i j := by unfold weightedDegree; rfl

theorem weightedDegree_nonneg [Fintype V] (N : ResistorNetwork V) (i : V) :
    0 ≤ weightedDegree N i := by
  rw [weightedDegree_def]; exact Finset.sum_nonneg fun j _ ↦ N.conductance_nonneg i j

theorem weightedDegree_pos_of_adj [Fintype V] {N : ResistorNetwork V} {i j : V}
    (hadj : N.supportGraph.Adj i j) : 0 < weightedDegree N i := by
  rw [weightedDegree_def]
  exact lt_of_lt_of_le ((N.supportGraph_adj i j).mp hadj)
    (Finset.single_le_sum (fun x _ ↦ N.conductance_nonneg i x) (Finset.mem_univ j))

theorem weightedDegree_eq_sum_neighborFinset [Fintype V] (N : ResistorNetwork V) (i : V)
    [Fintype (N.supportGraph.neighborSet i)] :
    weightedDegree N i = ∑ j ∈ N.supportGraph.neighborFinset i, N.conductance i j := by
  classical
  rw [weightedDegree_def,
    ← Finset.sum_subset (Finset.subset_univ (N.supportGraph.neighborFinset i))]
  intro j _ hj; rw [SimpleGraph.mem_neighborFinset, N.supportGraph_adj] at hj
  exact le_antisymm (not_lt.mp hj) (N.conductance_nonneg i j)

/-- Exact rank of the weighted Laplacian matrix: `rank(L_N) = |V| - β(N)`. -/
theorem rank_laplacianMatrix_eq [Fintype V] [DecidableEq V] (N : ResistorNetwork V) :
    N.laplacianMatrix.rank = Fintype.card V - componentCount N := by
  classical
  have : Finite N.supportGraph.ConnectedComponent := Finite.of_surjective _ Quot.exists_rep
  let : Fintype N.supportGraph.ConnectedComponent := Fintype.ofFinite _
  rw [N.rank_laplacianMatrix_eq_card_sub_card_components, componentCount_eq_fintype_card N]

/-- Exact nullity of the weighted Laplacian matrix: `dim ker(L_N) = β(N)`. -/
theorem finrank_ker_laplacianMatrix_eq [Fintype V] [DecidableEq V] (N : ResistorNetwork V) :
    Module.finrank ℝ (LinearMap.ker N.laplacianMatrix.mulVecLin) = componentCount N := by
  have hrn := N.laplacianMatrix.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card ℝ] at hrn
  change N.laplacianMatrix.rank +
      Module.finrank ℝ (LinearMap.ker N.laplacianMatrix.mulVecLin) = Fintype.card V at hrn
  have hrank := rank_laplacianMatrix_eq N; have hle := componentCount_le_card N; omega

/-- Pseudoinverse formula `R_eff(N; s, t) = δ_{s, t}ᵀ L_N⁺ δ_{s, t}` on reachable pairs. -/
theorem effectiveResistance_eq_unitDemand_dotProduct [Fintype V] [DecidableEq V]
    {N : ResistorNetwork V} {s t : V} (hreach : N.supportGraph.Reachable s t) :
    N.effectiveResistance s t =
      unitDemand s t ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec (unitDemand s t) := by
  rw [← N.mpEffectiveResistance_eq_effectiveResistance hreach, N.mpEffectiveResistance_def]

end GraphPreliminaries

/-! ### 2. Discrete Min/Max Principle, Resistance Metric, and Rayleigh Monotonicity -/

section MetricAndRayleigh

variable {V : Type*}

/-- **Discrete maximum principle for unit potentials:** `φ x ≤ φ s` for `x` reachable from `s`. -/
theorem isUnitPotential_le_source_of_reachable [Fintype V] {N : ResistorNetwork V}
    {s t x : V} {φ : V → ℝ} (hφ : N.IsUnitPotential s t φ)
    (hsx : N.supportGraph.Reachable s x) : φ x ≤ φ s := by
  classical
  by_cases hst : s = t
  · subst hst; have hker : ∀ w, N.netCurrent φ w = 0 := fun w ↦ by rw [hφ w, unitDemand_self]
    exact le_of_eq ((N.netCurrent_eq_zero_iff_forall_reachable φ).mp hker s x hsx).symm
  · let C : Finset V := Finset.univ.filter (fun y ↦ N.supportGraph.Reachable s y)
    have hsC : s ∈ C := by simp [C]
    have hxC : x ∈ C := by simp [C, hsx]
    obtain ⟨u, huC, huMax⟩ := C.exists_max_image φ ⟨s, hsC⟩
    have hstep : ∀ w ∈ C, φ w = φ u → w ≠ s →
        ∀ y : V, N.supportGraph.Adj w y → y ∈ C ∧ φ y = φ u := by
      intro w hwC hwu hws y hwy
      have hw_reach : N.supportGraph.Reachable s w := (Finset.mem_filter.mp hwC).2
      have hterm_nn : ∀ z : V, 0 ≤ N.conductance w z * (φ w - φ z) := fun z ↦ by
        rcases eq_or_lt_of_le (N.conductance_nonneg w z) with hc0 | hcpos
        · rw [← hc0, zero_mul]
        · have hzC : z ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ z,
            hw_reach.trans (SimpleGraph.Adj.reachable ((N.supportGraph_adj w z).mpr hcpos))⟩
          exact mul_nonneg hcpos.le (sub_nonneg.mpr (hwu ▸ huMax z hzC))
      have hwt : w ≠ t := fun heq ↦ by
        subst heq; linarith [(hφ w).trans (unitDemand_apply_right hst),
          show 0 ≤ N.netCurrent φ w from by
            rw [N.netCurrent_apply]; exact Finset.sum_nonneg fun z _ ↦ hterm_nn z]
      have hnet0 : N.netCurrent φ w = 0 := (hφ w).trans (unitDemand_apply_of_ne hws hwt)
      rw [N.netCurrent_apply] at hnet0
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hterm_nn z).mp hnet0 y
        (Finset.mem_univ y)
      have hdiff0 : φ w - φ y = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left ((N.supportGraph_adj w y).mp hwy).ne'
      exact ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ y, hw_reach.trans (SimpleGraph.Adj.reachable hwy)⟩, by linarith⟩
    have hwalk : ∀ {a b : V}, N.supportGraph.Walk a b → b = s → a ∈ C → φ a = φ u →
        φ s = φ u := by
      intro a b p; induction p with
      | nil => intro hbs _ ha; exact hbs ▸ ha
      | @cons a c b hac _ ih =>
        intro hbs haC ha
        by_cases has : a = s
        · exact has ▸ ha
        · obtain ⟨hcC, hcu⟩ := hstep a haC ha has c hac; exact ih hbs hcC hcu
    obtain ⟨w⟩ := (Finset.mem_filter.mp huC).2.symm
    rw [hwalk w rfl huC rfl]; exact huMax x hxC

theorem isUnitPotential_neg [Fintype V] {N : ResistorNetwork V} {s t : V} {φ : V → ℝ}
    (hφ : N.IsUnitPotential s t φ) : N.IsUnitPotential t s (-φ) := fun x ↦ by
  have hlin := congrFun (N.laplacianLin.map_neg φ) x
  simp only [ResistorNetwork.laplacianLin_apply, Pi.neg_apply] at hlin
  rw [hlin, hφ x, unitDemand_def, unitDemand_def]; ring

theorem isUnitPotential_add [Fintype V] {N : ResistorNetwork V} {i j k : V} {φ₁ φ₂ : V → ℝ}
    (h₁ : N.IsUnitPotential i j φ₁) (h₂ : N.IsUnitPotential j k φ₂) :
    N.IsUnitPotential i k (φ₁ + φ₂) := fun x ↦ by
  have hlin := congrFun (N.laplacianLin.map_add φ₁ φ₂) x
  simp only [ResistorNetwork.laplacianLin_apply, Pi.add_apply] at hlin
  rw [hlin, h₁ x, h₂ x, unitDemand_def, unitDemand_def, unitDemand_def]; ring

theorem isUnitPotential_sink_le_of_reachable [Fintype V] {N : ResistorNetwork V}
    {s t x : V} {φ : V → ℝ} (hφ : N.IsUnitPotential s t φ)
    (htx : N.supportGraph.Reachable t x) : φ t ≤ φ x := by
  simpa only [Pi.neg_apply, neg_le_neg_iff] using
    isUnitPotential_le_source_of_reachable (isUnitPotential_neg hφ) htx

/-- **Two-sided discrete min/max principle:** `φ t ≤ φ x ∧ φ x ≤ φ s`. -/
theorem isUnitPotential_mem_Icc_of_reachable [Fintype V] {N : ResistorNetwork V}
    {s t x : V} {φ : V → ℝ} (hφ : N.IsUnitPotential s t φ)
    (hsx : N.supportGraph.Reachable s x) (hst : N.supportGraph.Reachable s t) :
    φ t ≤ φ x ∧ φ x ≤ φ s :=
  ⟨isUnitPotential_sink_le_of_reachable hφ (hst.symm.trans hsx),
    isUnitPotential_le_source_of_reachable hφ hsx⟩

/-- **Triangle inequality for effective resistance** on reachable pairs. -/
theorem effectiveResistance_triangle_of_reachable [Fintype V] (N : ResistorNetwork V)
    {i j k : V} (hij : N.supportGraph.Reachable i j) (hjk : N.supportGraph.Reachable j k) :
    N.effectiveResistance i k ≤ N.effectiveResistance i j + N.effectiveResistance j k := by
  obtain ⟨φ₁, hφ₁⟩ := (N.exists_isUnitPotential_iff_reachable i j).mpr hij
  obtain ⟨φ₂, hφ₂⟩ := (N.exists_isUnitPotential_iff_reachable j k).mpr hjk
  have h1 : φ₁ j ≤ φ₁ k := (isUnitPotential_mem_Icc_of_reachable hφ₁ (hij.trans hjk) hij).1
  have h2 : φ₂ i ≤ φ₂ j := (isUnitPotential_mem_Icc_of_reachable hφ₂ hij.symm hjk).2
  rw [N.effectiveResistance_eq_of_isUnitPotential (isUnitPotential_add hφ₁ hφ₂),
    N.effectiveResistance_eq_of_isUnitPotential hφ₁,
    N.effectiveResistance_eq_of_isUnitPotential hφ₂]
  simp only [Pi.add_apply]; linarith

/-- On any connected finite resistor network, effective resistance defines a `MetricSpace`
structure on `V` (non-instance `def`). On disconnected networks, `N.effectiveResistance` is
totalized to `0` on unreachable pairs rather than `∞`. -/
@[instance_reducible]
noncomputable def metricSpaceOfConnected [Fintype V] (N : ResistorNetwork V)
    (hconn : N.Connected) : MetricSpace V where
  dist := N.effectiveResistance
  dist_self := N.effectiveResistance_self
  dist_comm := N.effectiveResistance_symm
  dist_triangle i j k :=
    effectiveResistance_triangle_of_reachable N (hconn.preconnected i j)
      (hconn.preconnected j k)
  eq_of_dist_eq_zero {i j} hij := by
    by_contra hne
    exact (N.effectiveResistance_pos_of_ne_of_reachable hne (hconn.preconnected i j)).ne' hij

theorem metricSpaceOfConnected_def [Fintype V] (N : ResistorNetwork V) (hconn : N.Connected) :
    (metricSpaceOfConnected N hconn).toDist = ⟨N.effectiveResistance⟩ := by
  unfold metricSpaceOfConnected; rfl

theorem metricSpaceOfConnected_dist [Fintype V] (N : ResistorNetwork V) (hconn : N.Connected)
    (i j : V) :
    @dist V (metricSpaceOfConnected N hconn).toDist i j = N.effectiveResistance i j := by
  unfold metricSpaceOfConnected; rfl

theorem connected_mono_of_le {N₁ N₂ : ResistorNetwork V}
    (hconn : N₁.Connected) (hle : ∀ x y, N₁.conductance x y ≤ N₂.conductance x y) :
    N₂.Connected := by
  rw [ResistorNetwork.connected_iff] at hconn ⊢
  refine SimpleGraph.Connected.mono (fun x y hxy ↦ ?_) hconn
  rw [ResistorNetwork.supportGraph_adj] at hxy ⊢; exact lt_of_lt_of_le hxy (hle x y)

theorem effectiveResistance_anti_of_le_of_connected [Fintype V] {N₁ N₂ : ResistorNetwork V}
    (hconn : N₁.Connected) (hle : ∀ x y, N₁.conductance x y ≤ N₂.conductance x y)
    (s t : V) : N₂.effectiveResistance s t ≤ N₁.effectiveResistance s t :=
  N₁.effectiveResistance_anti_of_le hle (hconn.preconnected s t)

/-- Resistor network obtained from `N` by deleting the undirected edge `{u, v}`. -/
noncomputable def deleteEdge (N : ResistorNetwork V) (u v : V) : ResistorNetwork V where
  conductance x y := @ite ℝ (s(x, y) = s(u, v)) (Classical.propDecidable _) 0 (N.conductance x y)
  conductance_nonneg x y := by
    classical split_ifs <;> [exact le_rfl; exact N.conductance_nonneg x y]
  conductance_symm x y := by
    classical rw [Sym2.eq_swap]; split_ifs <;> [rfl; exact N.conductance_symm x y]
  conductance_self x := by classical split_ifs <;> [rfl; exact N.conductance_self x]

theorem deleteEdge_def (N : ResistorNetwork V) (u v x y : V) :
    (deleteEdge N u v).conductance x y =
      @ite ℝ (s(x, y) = s(u, v)) (Classical.propDecidable _) 0 (N.conductance x y) := by
  unfold deleteEdge; rfl

@[simp, grind =]
theorem deleteEdge_conductance_self (N : ResistorNetwork V) (u v : V) :
    (deleteEdge N u v).conductance u v = 0 := by classical simp [deleteEdge_def]

theorem deleteEdge_conductance_of_ne (N : ResistorNetwork V) {u v x y : V}
    (hne : s(x, y) ≠ s(u, v)) : (deleteEdge N u v).conductance x y = N.conductance x y := by
  classical simp [deleteEdge_def, hne]

theorem deleteEdge_conductance_le (N : ResistorNetwork V) (u v x y : V) :
    (deleteEdge N u v).conductance x y ≤ N.conductance x y := by
  classical rw [deleteEdge_def]; split_ifs <;> [exact N.conductance_nonneg x y; exact le_rfl]

theorem deleteEdge_supportGraph (N : ResistorNetwork V) (u v : V) :
    (deleteEdge N u v).supportGraph = N.supportGraph.deleteEdges {s(u, v)} := by
  ext x y
  rw [ResistorNetwork.supportGraph_adj, SimpleGraph.deleteEdges_adj,
    ResistorNetwork.supportGraph_adj, Set.mem_singleton_iff]
  by_cases h : s(x, y) = s(u, v)
  · rw [deleteEdge_def]; simp [h]
  · rw [deleteEdge_conductance_of_ne N h]; simp [h]

theorem effectiveResistance_le_deleteEdge [Fintype V] (N : ResistorNetwork V)
    (u v : V) {s t : V} (hreach : (deleteEdge N u v).supportGraph.Reachable s t) :
    N.effectiveResistance s t ≤ (deleteEdge N u v).effectiveResistance s t :=
  (deleteEdge N u v).effectiveResistance_anti_of_le (deleteEdge_conductance_le N u v) hreach

end MetricAndRayleigh

/-! ### 3. Relative Resistance, Cut Edges, and Unconditional Foster's Theorem -/

section RelativeResistance

variable {V : Type*}

private noncomputable def directEdgeFlow (i j : V) (x y : V) : ℝ :=
  @ite ℝ (x = i ∧ y = j) (Classical.propDecidable _) 1
    (@ite ℝ (x = j ∧ y = i) (Classical.propDecidable _) (-1) 0)

private lemma isUnitFlow_directEdgeFlow [Fintype V] {N : ResistorNetwork V} {i j : V}
    (hcpos : 0 < N.conductance i j) : N.IsUnitFlow i j (directEdgeFlow i j) := by
  classical
  have hij : i ≠ j := ((N.supportGraph_adj i j).mpr hcpos).ne
  rw [ResistorNetwork.isUnitFlow_def, ResistorNetwork.isFlow_iff]
  refine ⟨⟨fun x y ↦ by
      dsimp only [directEdgeFlow]
      by_cases hxi : x = i <;> by_cases hxj : x = j <;>
        by_cases hyi : y = i <;> by_cases hyj : y = j <;> simp [hxi, hxj, hyi, hyj, hij, hij.symm],
    fun x y h0 ↦ by
      dsimp only [directEdgeFlow]; split_ifs with h1 h2
      · exfalso; rw [h1.1, h1.2] at h0; linarith
      · exfalso; rw [h2.1, h2.2, N.conductance_symm] at h0; linarith
      · rfl⟩, fun x ↦ ?_⟩
  rw [flowDivergence_apply, unitDemand_def]
  by_cases hxi : x = i
  · subst hxi; have hr : ∀ y, directEdgeFlow x j x y = if y = j then 1 else 0 := fun y ↦ by
      dsimp only [directEdgeFlow]; by_cases hyj : y = j <;> simp [hyj, hij]
    simp_rw [hr]; simp [hij]
  · by_cases hxj : x = j
    · subst hxj; have hr : ∀ y, directEdgeFlow i x x y = if y = i then -1 else 0 := fun y ↦ by
        dsimp only [directEdgeFlow]; by_cases hyi : y = i <;> simp [hyi, hxi]
      simp_rw [hr]; simp [hij.symm]
    · have hr : ∀ y, directEdgeFlow i j x y = 0 := fun y ↦ by
        dsimp only [directEdgeFlow]; simp [hxi, hxj]
      simp [hr, hxi, hxj]

private lemma flowEnergy_directEdgeFlow [Fintype V] {N : ResistorNetwork V} {i j : V}
    (hij : i ≠ j) : N.flowEnergy (directEdgeFlow i j) = (N.conductance i j)⁻¹ := by
  classical
  rw [ResistorNetwork.flowEnergy_def]
  have hrow : ∀ x : V, (∑ y : V, N.resistance x y * (directEdgeFlow i j x y) ^ 2) =
      (if x = i then (N.conductance i j)⁻¹ else 0) +
        (if x = j then (N.conductance i j)⁻¹ else 0) := fun x ↦ by
    have ht : ∀ y : V, N.resistance x y * (directEdgeFlow i j x y) ^ 2 =
        if x = i ∧ y = j then (N.conductance i j)⁻¹
        else if x = j ∧ y = i then (N.conductance i j)⁻¹ else 0 := fun y ↦ by
      rw [N.resistance_def]; dsimp only [directEdgeFlow]
      by_cases hxi : x = i <;> by_cases hxj : x = j <;>
        by_cases hyi : y = i <;> by_cases hyj : y = j <;>
        simp [hxi, hxj, hyi, hyj, hij, hij.symm, N.conductance_symm]
    simp_rw [ht]
    by_cases hxi : x = i
    · subst hxi; simp [hij]
    · by_cases hxj : x = j
      · subst hxj; simp [hij.symm]
      · simp [hxi, hxj]
  simp_rw [hrow]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- Relative resistance `c_{ij} * ω_{ij}` of pair `(i, j)`. -/
noncomputable def relativeResistance [Fintype V] (N : ResistorNetwork V) (i j : V) : ℝ :=
  N.conductance i j * N.effectiveResistance i j

theorem relativeResistance_def [Fintype V] (N : ResistorNetwork V) (i j : V) :
    relativeResistance N i j = N.conductance i j * N.effectiveResistance i j := by
  unfold relativeResistance; rfl

theorem relativeResistance_nonneg [Fintype V] (N : ResistorNetwork V) (i j : V) :
    0 ≤ relativeResistance N i j := by
  rw [relativeResistance_def]
  exact mul_nonneg (N.conductance_nonneg i j) (N.effectiveResistance_nonneg i j)

theorem relativeResistance_symm [Fintype V] (N : ResistorNetwork V) (i j : V) :
    relativeResistance N i j = relativeResistance N j i := by
  rw [relativeResistance_def, relativeResistance_def, N.conductance_symm,
    N.effectiveResistance_symm]

@[simp, grind =]
theorem relativeResistance_self [Fintype V] (N : ResistorNetwork V) (i : V) :
    relativeResistance N i i = 0 := by rw [relativeResistance_def, N.conductance_self, zero_mul]

theorem relativeResistance_eq_zero_of_not_adj [Fintype V] {N : ResistorNetwork V} {i j : V}
    (hnadj : ¬ N.supportGraph.Adj i j) : relativeResistance N i j = 0 := by
  rw [N.supportGraph_adj] at hnadj
  rw [relativeResistance_def, le_antisymm (not_lt.mp hnadj) (N.conductance_nonneg i j), zero_mul]

theorem effectiveResistance_pos_of_adj [Fintype V] {N : ResistorNetwork V} {i j : V}
    (hadj : N.supportGraph.Adj i j) : 0 < N.effectiveResistance i j :=
  N.effectiveResistance_pos_of_ne_of_reachable hadj.ne hadj.reachable

theorem relativeResistance_pos_of_adj [Fintype V] {N : ResistorNetwork V} {i j : V}
    (hadj : N.supportGraph.Adj i j) : 0 < relativeResistance N i j := by
  rw [relativeResistance_def]
  exact mul_pos ((N.supportGraph_adj i j).mp hadj) (effectiveResistance_pos_of_adj hadj)

/-- Every relative resistance satisfies `c_{ij} * ω_{ij} ≤ 1`. -/
theorem relativeResistance_le_one [Fintype V] (N : ResistorNetwork V) (i j : V) :
    relativeResistance N i j ≤ 1 := by
  rcases eq_or_lt_of_le (N.conductance_nonneg i j) with hc0 | hcpos
  · rw [relativeResistance_def, ← hc0, zero_mul]; exact zero_le_one
  · have hij : i ≠ j := ((N.supportGraph_adj i j).mpr hcpos).ne
    have hR : N.effectiveResistance i j ≤ (N.conductance i j)⁻¹ := by
      rw [← flowEnergy_directEdgeFlow (N := N) hij]
      exact N.effectiveResistance_le_flowEnergy (isUnitFlow_directEdgeFlow hcpos)
    rw [relativeResistance_def]
    exact (mul_le_mul_of_nonneg_left hR hcpos.le).trans_eq (mul_inv_cancel₀ hcpos.ne')

/-- **Cut-edge characterization (reachability form):** on `i ∼ j`, `c_{ij} ω_{ij} = 1` iff
`i` and `j` are disconnected in `deleteEdge N i j`. -/
theorem relativeResistance_eq_one_iff_not_reachable_deleteEdge [Fintype V]
    {N : ResistorNetwork V} {i j : V} (hadj : N.supportGraph.Adj i j) :
    relativeResistance N i j = 1 ↔ ¬ (deleteEdge N i j).supportGraph.Reachable i j := by
  have hcpos : 0 < N.conductance i j := (N.supportGraph_adj i j).mp hadj
  have hij : i ≠ j := hadj.ne
  refine ⟨fun hrel hreach ↦ ?_, fun hnr ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := (N.exists_isUnitPotential_iff_reachable i j).mpr hadj.reachable
    have hE_eq : N.flowEnergy (directEdgeFlow i j) = N.flowEnergy (N.ohmCurrent φ) := by
      rw [flowEnergy_directEdgeFlow (N := N) hij, N.flowEnergy_ohmCurrent_eq_potential_diff hφ,
        ← N.effectiveResistance_eq_of_isUnitPotential hφ]
      rw [relativeResistance_def] at hrel; exact (eq_inv_of_mul_eq_one_right hrel).symm
    have hflow_eq : directEdgeFlow i j = N.ohmCurrent φ :=
      (N.flowEnergy_eq_ohmCurrent_iff hφ (isUnitFlow_directEdgeFlow hcpos)).mp hE_eq
    have hconst : ∀ {a b : V}, (deleteEdge N i j).supportGraph.Adj a b → φ a = φ b := by
      intro a b hab
      rw [deleteEdge_supportGraph, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        N.supportGraph_adj] at hab
      have h0 : directEdgeFlow i j a b = 0 := by
        classical dsimp only [directEdgeFlow]; split_ifs with h1 h2
        · exfalso; exact hab.2 (by rw [h1.1, h1.2])
        · exfalso; exact hab.2 (by rw [h2.1, h2.2, Sym2.eq_swap])
        · rfl
      have hohm : N.ohmCurrent φ a b = 0 := by rw [← hflow_eq, h0]
      rw [N.ohmCurrent_apply] at hohm; linarith [(mul_eq_zero.mp hohm).resolve_left hab.1.ne']
    have hwalk : ∀ {a b : V}, (deleteEdge N i j).supportGraph.Walk a b → φ a = φ b := by
      intro a b p; induction p with | nil => rfl | cons h _ ih => exact (hconst h).trans ih
    obtain ⟨w⟩ := hreach
    exact (effectiveResistance_pos_of_adj hadj).ne'
      (by rw [N.effectiveResistance_eq_of_isUnitPotential hφ, hwalk w, sub_self])
  · classical
    let S : V → Prop := fun x ↦ (deleteEdge N i j).supportGraph.Reachable i x
    let φ : V → ℝ := fun x ↦ @ite ℝ (S x) (Classical.propDecidable _) (N.conductance i j)⁻¹ 0
    have hSi : S i := SimpleGraph.Reachable.rfl
    have hSj : ¬ S j := hnr
    have hφ : N.IsUnitPotential i j φ := fun x ↦ by
      rw [N.netCurrent_apply, unitDemand_def]
      have hterm : ∀ y : V, N.conductance x y * (φ x - φ y) =
          if (x = i ∧ y = j) then 1 else if (x = j ∧ y = i) then -1 else 0 := fun y ↦ by
        rcases eq_or_lt_of_le (N.conductance_nonneg x y) with hc0 | hcxpos
        · rw [← hc0, zero_mul]; split_ifs with h1 h2
          · exfalso; rw [h1.1, h1.2] at hc0; linarith
          · exfalso; rw [h2.1, h2.2, N.conductance_symm] at hc0; linarith
          · rfl
        · have hxy : N.supportGraph.Adj x y := (N.supportGraph_adj x y).mpr hcxpos
          by_cases hpair : s(x, y) = s(i, j)
          · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [φ, hSi, hSj, mul_inv_cancel₀ hcxpos.ne']
            · simp [φ, hSi, hSj, hij.symm, N.conductance_symm, mul_inv_cancel₀ hcxpos.ne']
          · have hdel : (deleteEdge N i j).supportGraph.Adj x y := by
              rw [deleteEdge_supportGraph, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
              exact ⟨hxy, hpair⟩
            have hSxy : S x ↔ S y :=
              ⟨fun hx ↦ hx.trans hdel.reachable, fun hy ↦ hy.trans hdel.symm.reachable⟩
            have hφ_eq : φ x = φ y := by dsimp only [φ]; simp only [hSxy]
            rw [hφ_eq, sub_self, mul_zero]; split_ifs with h1 h2
            · exfalso; exact hpair (by rw [h1.1, h1.2])
            · exfalso; exact hpair (by rw [h2.1, h2.2, Sym2.eq_swap])
            · rfl
      simp_rw [hterm]
      by_cases hxi : x = i
      · subst hxi; simp [hij]
      · by_cases hxj : x = j
        · subst hxj; simp [hij.symm]
        · simp [hxi, hxj]
    rw [relativeResistance_def, N.effectiveResistance_eq_of_isUnitPotential hφ]
    simp [φ, hSi, hSj, mul_inv_cancel₀ hcpos.ne']

/-- **Cut-edge characterization:** for `i ∼ j`, `c_{ij} ω_{ij} = 1` iff `{i, j}` is a bridge. -/
theorem relativeResistance_eq_one_iff_isBridge [Fintype V] {N : ResistorNetwork V}
    {i j : V} (hadj : N.supportGraph.Adj i j) :
    relativeResistance N i j = 1 ↔ N.supportGraph.IsBridge s(i, j) := by
  rw [relativeResistance_eq_one_iff_not_reachable_deleteEdge hadj,
    deleteEdge_supportGraph N, SimpleGraph.isBridge_iff]

/-- Unordered-pair (`Sym2 V`) lift of `relativeResistance`. -/
noncomputable def relativeResistanceSym2 [Fintype V] (N : ResistorNetwork V) : Sym2 V → ℝ :=
  Sym2.lift ⟨relativeResistance N, relativeResistance_symm N⟩

theorem relativeResistanceSym2_def [Fintype V] (N : ResistorNetwork V) (e : Sym2 V) :
    relativeResistanceSym2 N e =
      Sym2.lift ⟨relativeResistance N, relativeResistance_symm N⟩ e := by
  unfold relativeResistanceSym2; rfl

@[simp, grind =]
theorem relativeResistanceSym2_mk [Fintype V] (N : ResistorNetwork V) (i j : V) :
    relativeResistanceSym2 N s(i, j) = relativeResistance N i j := by
  unfold relativeResistanceSym2; rfl

theorem relativeResistanceSym2_nonneg [Fintype V] (N : ResistorNetwork V) (e : Sym2 V) :
    0 ≤ relativeResistanceSym2 N e := by
  induction e using Sym2.ind with | _ i j => exact relativeResistance_nonneg N i j

theorem relativeResistanceSym2_le_one [Fintype V] (N : ResistorNetwork V) (e : Sym2 V) :
    relativeResistanceSym2 N e ≤ 1 := by
  induction e using Sym2.ind with | _ i j => exact relativeResistance_le_one N i j

theorem relativeResistanceSym2_eq_zero_of_notMem_edgeSet [Fintype V] {N : ResistorNetwork V}
    {e : Sym2 V} (he : e ∉ N.supportGraph.edgeSet) : relativeResistanceSym2 N e = 0 := by
  induction e using Sym2.ind with
  | _ i j => rw [SimpleGraph.mem_edgeSet] at he; exact relativeResistance_eq_zero_of_not_adj he

theorem relativeResistance_eq_mul_mpEffectiveResistance [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) (i j : V) :
    relativeResistance N i j = N.conductance i j * N.mpEffectiveResistance i j := by
  rcases eq_or_lt_of_le (N.conductance_nonneg i j) with hc0 | hcpos
  · rw [relativeResistance_def, ← hc0, zero_mul, zero_mul]
  · rw [relativeResistance_def, N.mpEffectiveResistance_eq_effectiveResistance
      (SimpleGraph.Adj.reachable ((N.supportGraph_adj i j).mpr hcpos))]

theorem relativeResistanceSym2_eq_mul_mpEffectiveResistanceSym2 [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) (e : Sym2 V) :
    relativeResistanceSym2 N e = N.conductanceSym2 e * N.mpEffectiveResistanceSym2 e := by
  induction e using Sym2.ind with
  | _ i j =>
    rw [relativeResistanceSym2_mk, ResistorNetwork.conductanceSym2_mk,
      ResistorNetwork.mpEffectiveResistanceSym2_mk]
    exact relativeResistance_eq_mul_mpEffectiveResistance N i j

/-- **Unconditional Foster's theorem** (ordered sum). -/
theorem foster_relativeResistance_sum [Fintype V] (N : ResistorNetwork V) :
    (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, relativeResistance N i j =
      (Fintype.card V : ℝ) - (componentCount N : ℝ) := by
  classical
  have : Finite N.supportGraph.ConnectedComponent := Finite.of_surjective _ Quot.exists_rep
  let : Fintype N.supportGraph.ConnectedComponent := Fintype.ofFinite _
  simp_rw [relativeResistance_eq_mul_mpEffectiveResistance N]
  rw [N.foster_eq_card_sub_card_components, componentCount_eq_fintype_card N]

/-- **Unconditional Foster's theorem** (`Sym2 V` sum). -/
theorem sum_sym2_relativeResistance_eq [Fintype V] (N : ResistorNetwork V) :
    ∑ e : Sym2 V, relativeResistanceSym2 N e =
      (Fintype.card V : ℝ) - (componentCount N : ℝ) := by
  classical
  simp_rw [relativeResistanceSym2_eq_mul_mpEffectiveResistanceSym2 N]
  rw [N.foster_sum_sym2_eq_rank, rank_laplacianMatrix_eq N,
    Nat.cast_sub (componentCount_le_card N)]

/-- **Unconditional Foster's theorem** (active edge sum). -/
theorem sum_edgeFinset_relativeResistanceSym2_eq [Fintype V] (N : ResistorNetwork V)
    [Fintype N.supportGraph.edgeSet] :
    ∑ e ∈ N.supportGraph.edgeFinset, relativeResistanceSym2 N e =
      (Fintype.card V : ℝ) - (componentCount N : ℝ) := by
  rw [← sum_sym2_relativeResistance_eq N]
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  rw [SimpleGraph.mem_edgeFinset] at he; exact relativeResistanceSym2_eq_zero_of_notMem_edgeSet he

/-- At any non-isolated vertex `i`, incident relative resistances sum to at least `1`. -/
theorem one_le_sum_relativeResistance_of_adj [Fintype V] {N : ResistorNetwork V}
    {i j₀ : V} (hadj : N.supportGraph.Adj i j₀) :
    1 ≤ ∑ j : V, relativeResistance N i j := by
  classical
  let P := N.laplacianMatrix.hermitianPseudoInverse
  let L := N.laplacianMatrix
  let k := weightedDegree N i
  have hk_pos : 0 < k := weightedDegree_pos_of_adj hadj
  let u : V → ℝ := L.mulVec (Pi.single i (1 : ℝ))
  have hP_psd := Matrix.posSemidef_hermitianPseudoInverse N.posSemidef_laplacianMatrix
  have hP_symm : Matrix.transpose P = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_hermitianPseudoInverse L).eq
  have hdot_symm : ∀ a b : V → ℝ, a ⬝ᵥ P.mulVec b = b ⬝ᵥ P.mulVec a := fun a b ↦ by
    rw [dotProduct_comm, ← Matrix.vecMul_transpose, hP_symm, Matrix.dotProduct_mulVec]
  have hu_sum : u = ∑ j : V, N.conductance i j • unitDemand i j := by
    ext x
    simp only [u, L, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, unitDemand_def, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    by_cases hxi : x = i
    · subst hxi
      simp only [↓reduceIte, mul_sub, mul_one, Finset.sum_sub_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, N.laplacianMatrix_apply_diag, N.conductance_self,
        sub_zero]
    · simp only [hxi, ↓reduceIte, zero_sub, mul_neg, mul_ite, mul_one, mul_zero,
        Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        N.laplacianMatrix_apply_ne hxi, N.conductance_symm]
  have hu_quad : u ⬝ᵥ P.mulVec u = k := by
    have hLPL : L * P * L = L := Matrix.mul_hermitianPseudoInverse_mul N.isHermitian_laplacianMatrix
    have hsymm : ∀ a b : V, L a b = L b a := fun a b ↦
      (congrFun (congrFun N.laplacianMatrix_transpose a) b).symm
    have hu_vec : u = Matrix.vecMul (Pi.single i (1 : ℝ)) L := by
      ext j
      simp only [u, Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.single_apply, mul_ite, mul_one,
        mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hsymm j i]
    calc u ⬝ᵥ P.mulVec u
        = (Matrix.vecMul (Pi.single i (1 : ℝ)) L) ⬝ᵥ P.mulVec u := by
          conv_lhs => arg 1; rw [hu_vec]
      _ = (Pi.single i (1 : ℝ)) ⬝ᵥ (L.mulVec (P.mulVec (L.mulVec (Pi.single i 1)))) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = (Pi.single i (1 : ℝ)) ⬝ᵥ ((L * P * L).mulVec (Pi.single i 1)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Pi.single i (1 : ℝ)) ⬝ᵥ L.mulVec (Pi.single i 1) := by rw [hLPL]
      _ = N.laplacianMatrix i i := by
          simp only [L, dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = k := by rw [N.laplacianMatrix_apply_diag]; rfl
  have hcross : ∑ j : V, N.conductance i j * (u ⬝ᵥ P.mulVec (unitDemand i j)) = k := by
    have h1 : ∀ j : V, N.conductance i j * (u ⬝ᵥ P.mulVec (unitDemand i j)) =
        u ⬝ᵥ P.mulVec (N.conductance i j • unitDemand i j) := fun j ↦ by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    simp_rw [h1, ← dotProduct_sum, ← Matrix.mulVec_sum, ← hu_sum, hu_quad]
  have hsum1 : ∑ j : V, N.conductance i j * (k ^ 2 * N.mpEffectiveResistance i j) =
      k ^ 2 * ∑ j : V, relativeResistance N i j := by
    have ht : ∀ j : V, N.conductance i j * (k ^ 2 * N.mpEffectiveResistance i j) =
        k ^ 2 * relativeResistance N i j := fun j ↦ by
      rw [relativeResistance_eq_mul_mpEffectiveResistance N]; ring
    simp_rw [ht, ← Finset.mul_sum]
  have hsum2 : ∑ j : V, N.conductance i j * (2 * k * (u ⬝ᵥ P.mulVec (unitDemand i j))) =
      2 * k * k := by
    have ht : ∀ j : V, N.conductance i j * (2 * k * (u ⬝ᵥ P.mulVec (unitDemand i j))) =
        (2 * k) * (N.conductance i j * (u ⬝ᵥ P.mulVec (unitDemand i j))) := fun j ↦ by ring
    simp_rw [ht, ← Finset.mul_sum, hcross]
  have hsum3 : ∑ j : V, N.conductance i j * (u ⬝ᵥ P.mulVec u) = k * k := by
    rw [← Finset.sum_mul, hu_quad, ← weightedDegree_def]
  have hexp : ∀ j : V, (k • unitDemand i j - u) ⬝ᵥ P.mulVec (k • unitDemand i j - u) =
      k ^ 2 * N.mpEffectiveResistance i j - 2 * k * (u ⬝ᵥ P.mulVec (unitDemand i j)) +
        (u ⬝ᵥ P.mulVec u) := fun j ↦ by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct]
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hdot_symm u (unitDemand i j),
      N.mpEffectiveResistance_def]
    ring
  have htot : 0 ≤ k ^ 2 * ((∑ j : V, relativeResistance N i j) - 1) := by
    calc 0 ≤ ∑ j : V, N.conductance i j *
          ((k • unitDemand i j - u) ⬝ᵥ P.mulVec (k • unitDemand i j - u)) :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (N.conductance_nonneg i j)
            (by simpa only [star_trivial] using hP_psd.dotProduct_mulVec_nonneg _)
      _ = k ^ 2 * ((∑ j : V, relativeResistance N i j) - 1) := by
          simp_rw [hexp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            hsum1, hsum2, hsum3]
          ring
  nlinarith [sq_pos_of_pos hk_pos]

end RelativeResistance

/-! ### 4. Node, Link, and Normalized Link Resistance Curvature and Scaling Laws -/

section Curvature

variable {V : Type*}

/-- Node resistance curvature `p_i = 1 - (1 / 2) * ∑ j, c_{ij} ω_{ij}`. -/
noncomputable def nodeCurvature [Fintype V] (N : ResistorNetwork V) (i : V) : ℝ :=
  1 - (1 / 2 : ℝ) * ∑ j : V, relativeResistance N i j

theorem nodeCurvature_def [Fintype V] (N : ResistorNetwork V) (i : V) :
    nodeCurvature N i = 1 - (1 / 2 : ℝ) * ∑ j : V, relativeResistance N i j := by
  unfold nodeCurvature; rfl

theorem nodeCurvature_eq_sub_half_sum_neighborFinset [Fintype V] (N : ResistorNetwork V)
    (i : V) [Fintype (N.supportGraph.neighborSet i)] :
    nodeCurvature N i =
      1 - (1 / 2 : ℝ) * ∑ j ∈ N.supportGraph.neighborFinset i, relativeResistance N i j := by
  rw [nodeCurvature_def]; congr 2; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [SimpleGraph.mem_neighborFinset] at hj; exact relativeResistance_eq_zero_of_not_adj hj

/-- Lower bound `1 - d_i / 2 ≤ p_i` on node resistance curvature. -/
theorem one_sub_half_combDegree_le_nodeCurvature [Fintype V] (N : ResistorNetwork V) (i : V) :
    1 - (combDegree N i : ℝ) / 2 ≤ nodeCurvature N i := by
  classical
  rw [nodeCurvature_eq_sub_half_sum_neighborFinset N, combDegree_eq_card_neighborFinset N]
  have hsum : ∑ j ∈ N.supportGraph.neighborFinset i, relativeResistance N i j ≤
      (N.supportGraph.neighborFinset i).card := by
    calc ∑ j ∈ N.supportGraph.neighborFinset i, relativeResistance N i j
        ≤ ∑ _j ∈ N.supportGraph.neighborFinset i, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ relativeResistance_le_one N i j
      _ = (N.supportGraph.neighborFinset i).card := by simp
  linarith

/-- Upper bound `p_i ≤ 1 / 2` for any vertex `i` with an active incident link. -/
theorem nodeCurvature_le_half_of_adj [Fintype V] {N : ResistorNetwork V} {i j : V}
    (hadj : N.supportGraph.Adj i j) : nodeCurvature N i ≤ 1 / 2 := by
  rw [nodeCurvature_def]; linarith [one_le_sum_relativeResistance_of_adj hadj]

theorem nodeCurvature_le_half_of_combDegree_pos [Fintype V] {N : ResistorNetwork V} {i : V}
    (hd : 0 < combDegree N i) : nodeCurvature N i ≤ 1 / 2 := by
  obtain ⟨_, hadj⟩ := exists_adj_of_combDegree_pos hd; exact nodeCurvature_le_half_of_adj hadj

/-- **Unconditional Gauss--Bonnet identity:** `∑ i, p_i = β(N)`. -/
theorem sum_nodeCurvature_eq_componentCount [Fintype V] (N : ResistorNetwork V) :
    ∑ i : V, nodeCurvature N i = (componentCount N : ℝ) := by
  simp_rw [nodeCurvature_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  rw [foster_relativeResistance_sum N]; ring

theorem sum_nodeCurvature_of_connected [Fintype V] {N : ResistorNetwork V} (hconn : N.Connected) :
    ∑ i : V, nodeCurvature N i = 1 := by
  rw [sum_nodeCurvature_eq_componentCount N, componentCount_of_connected hconn, Nat.cast_one]

/-- Link resistance curvature `κ_{ij} = 2 * (p_i + p_j) / ω_{ij}` on active edges `{i, j}`. -/
noncomputable def linkCurvature [Fintype V] (N : ResistorNetwork V) (i j : V) : ℝ :=
  @ite ℝ (N.supportGraph.Adj i j) (Classical.propDecidable _)
    (2 * (nodeCurvature N i + nodeCurvature N j) / N.effectiveResistance i j) 0

theorem linkCurvature_def [Fintype V] (N : ResistorNetwork V) (i j : V) :
    linkCurvature N i j = @ite ℝ (N.supportGraph.Adj i j) (Classical.propDecidable _)
      (2 * (nodeCurvature N i + nodeCurvature N j) / N.effectiveResistance i j) 0 := by
  unfold linkCurvature; rfl

theorem linkCurvature_apply [Fintype V] (N : ResistorNetwork V) (i j : V)
    [Decidable (N.supportGraph.Adj i j)] :
    linkCurvature N i j = if N.supportGraph.Adj i j then
      2 * (nodeCurvature N i + nodeCurvature N j) / N.effectiveResistance i j else 0 := by
  rw [linkCurvature_def]; by_cases h : N.supportGraph.Adj i j <;> simp only [h, ↓reduceIte]

theorem linkCurvature_eq_of_adj [Fintype V] {N : ResistorNetwork V} {i j : V}
    (hadj : N.supportGraph.Adj i j) : linkCurvature N i j =
      2 * (nodeCurvature N i + nodeCurvature N j) / N.effectiveResistance i j := by
  rw [linkCurvature_def]; simp only [hadj, ↓reduceIte]

theorem linkCurvature_eq_zero_of_not_adj [Fintype V] {N : ResistorNetwork V} {i j : V}
    (hnadj : ¬ N.supportGraph.Adj i j) : linkCurvature N i j = 0 := by
  rw [linkCurvature_def]; simp only [hnadj, ↓reduceIte]

@[simp, grind =]
theorem linkCurvature_self [Fintype V] (N : ResistorNetwork V) (i : V) :
    linkCurvature N i i = 0 :=
  linkCurvature_eq_zero_of_not_adj (N.supportGraph.loopless.irrefl i)

theorem linkCurvature_symm [Fintype V] (N : ResistorNetwork V) (i j : V) :
    linkCurvature N i j = linkCurvature N j i := by
  by_cases h : N.supportGraph.Adj i j
  · rw [linkCurvature_eq_of_adj h, linkCurvature_eq_of_adj h.symm,
      add_comm (nodeCurvature N i), N.effectiveResistance_symm]
  · rw [linkCurvature_eq_zero_of_not_adj h, linkCurvature_eq_zero_of_not_adj (fun h' ↦ h h'.symm)]

theorem linkCurvature_ge_of_adj [Fintype V] {N : ResistorNetwork V} {i j : V}
    (hadj : N.supportGraph.Adj i j) :
    (4 - (combDegree N i : ℝ) - (combDegree N j : ℝ)) / N.effectiveResistance i j ≤
      linkCurvature N i j := by
  have hi := one_sub_half_combDegree_le_nodeCurvature N i
  have hj := one_sub_half_combDegree_le_nodeCurvature N j
  rw [linkCurvature_eq_of_adj hadj]
  exact div_le_div_of_nonneg_right (by linarith) (effectiveResistance_pos_of_adj hadj).le

theorem linkCurvature_le_of_adj [Fintype V] {N : ResistorNetwork V} {i j : V}
    (hadj : N.supportGraph.Adj i j) :
    linkCurvature N i j ≤ 2 / N.effectiveResistance i j := by
  have hi := nodeCurvature_le_half_of_adj hadj
  have hj := nodeCurvature_le_half_of_adj hadj.symm
  rw [linkCurvature_eq_of_adj hadj]
  exact div_le_div_of_nonneg_right (by linarith) (effectiveResistance_pos_of_adj hadj).le

/-- Unordered-pair (`Sym2 V`) lift of `linkCurvature`. -/
noncomputable def linkCurvatureSym2 [Fintype V] (N : ResistorNetwork V) : Sym2 V → ℝ :=
  Sym2.lift ⟨linkCurvature N, linkCurvature_symm N⟩

theorem linkCurvatureSym2_def [Fintype V] (N : ResistorNetwork V) (e : Sym2 V) :
    linkCurvatureSym2 N e = Sym2.lift ⟨linkCurvature N, linkCurvature_symm N⟩ e := by
  unfold linkCurvatureSym2; rfl

@[simp, grind =]
theorem linkCurvatureSym2_mk [Fintype V] (N : ResistorNetwork V) (i j : V) :
    linkCurvatureSym2 N s(i, j) = linkCurvature N i j := by unfold linkCurvatureSym2; rfl

theorem linkCurvatureSym2_eq_zero_of_notMem_edgeSet [Fintype V] {N : ResistorNetwork V}
    {e : Sym2 V} (he : e ∉ N.supportGraph.edgeSet) : linkCurvatureSym2 N e = 0 := by
  induction e using Sym2.ind with
  | _ i j => rw [SimpleGraph.mem_edgeSet] at he; exact linkCurvature_eq_zero_of_not_adj he

/-- Degree-normalized link resistance curvature `2 * (p_i / k_i + p_j / k_j) / ω_{ij}` on
active edges `{i, j}`. -/
noncomputable def normalizedLinkCurvature [Fintype V] (N : ResistorNetwork V) (i j : V) : ℝ :=
  @ite ℝ (N.supportGraph.Adj i j) (Classical.propDecidable _)
    (2 * (nodeCurvature N i / weightedDegree N i + nodeCurvature N j / weightedDegree N j) /
      N.effectiveResistance i j) 0

theorem normalizedLinkCurvature_def [Fintype V] (N : ResistorNetwork V) (i j : V) :
    normalizedLinkCurvature N i j =
      @ite ℝ (N.supportGraph.Adj i j) (Classical.propDecidable _)
        (2 * (nodeCurvature N i / weightedDegree N i +
          nodeCurvature N j / weightedDegree N j) / N.effectiveResistance i j) 0 := by
  unfold normalizedLinkCurvature; rfl

theorem normalizedLinkCurvature_apply [Fintype V] (N : ResistorNetwork V) (i j : V)
    [Decidable (N.supportGraph.Adj i j)] :
    normalizedLinkCurvature N i j = if N.supportGraph.Adj i j then
      2 * (nodeCurvature N i / weightedDegree N i + nodeCurvature N j / weightedDegree N j) /
        N.effectiveResistance i j else 0 := by
  rw [normalizedLinkCurvature_def]
  by_cases h : N.supportGraph.Adj i j <;> simp only [h, ↓reduceIte]

theorem normalizedLinkCurvature_eq_of_adj [Fintype V] {N : ResistorNetwork V} {i j : V}
    (hadj : N.supportGraph.Adj i j) : normalizedLinkCurvature N i j =
      2 * (nodeCurvature N i / weightedDegree N i + nodeCurvature N j / weightedDegree N j) /
        N.effectiveResistance i j := by
  rw [normalizedLinkCurvature_def]; simp only [hadj, ↓reduceIte]

theorem normalizedLinkCurvature_eq_zero_of_not_adj [Fintype V] {N : ResistorNetwork V} {i j : V}
    (hnadj : ¬ N.supportGraph.Adj i j) : normalizedLinkCurvature N i j = 0 := by
  rw [normalizedLinkCurvature_def]; simp only [hnadj, ↓reduceIte]

@[simp, grind =]
theorem normalizedLinkCurvature_self [Fintype V] (N : ResistorNetwork V) (i : V) :
    normalizedLinkCurvature N i i = 0 :=
  normalizedLinkCurvature_eq_zero_of_not_adj (N.supportGraph.loopless.irrefl i)

theorem normalizedLinkCurvature_symm [Fintype V] (N : ResistorNetwork V) (i j : V) :
    normalizedLinkCurvature N i j = normalizedLinkCurvature N j i := by
  by_cases h : N.supportGraph.Adj i j
  · rw [normalizedLinkCurvature_eq_of_adj h, normalizedLinkCurvature_eq_of_adj h.symm,
      add_comm (nodeCurvature N i / weightedDegree N i), N.effectiveResistance_symm]
  · rw [normalizedLinkCurvature_eq_zero_of_not_adj h,
      normalizedLinkCurvature_eq_zero_of_not_adj (fun h' ↦ h h'.symm)]

/-- Unordered-pair (`Sym2 V`) lift of `normalizedLinkCurvature`. -/
noncomputable def normalizedLinkCurvatureSym2 [Fintype V] (N : ResistorNetwork V) : Sym2 V → ℝ :=
  Sym2.lift ⟨normalizedLinkCurvature N, normalizedLinkCurvature_symm N⟩

theorem normalizedLinkCurvatureSym2_def [Fintype V] (N : ResistorNetwork V) (e : Sym2 V) :
    normalizedLinkCurvatureSym2 N e =
      Sym2.lift ⟨normalizedLinkCurvature N, normalizedLinkCurvature_symm N⟩ e := by
  unfold normalizedLinkCurvatureSym2; rfl

@[simp, grind =]
theorem normalizedLinkCurvatureSym2_mk [Fintype V] (N : ResistorNetwork V) (i j : V) :
    normalizedLinkCurvatureSym2 N s(i, j) = normalizedLinkCurvature N i j := by
  unfold normalizedLinkCurvatureSym2; rfl

theorem normalizedLinkCurvatureSym2_eq_zero_of_notMem_edgeSet [Fintype V] {N : ResistorNetwork V}
    {e : Sym2 V} (he : e ∉ N.supportGraph.edgeSet) :
    normalizedLinkCurvatureSym2 N e = 0 := by
  induction e using Sym2.ind with
  | _ i j =>
    rw [SimpleGraph.mem_edgeSet] at he
    exact normalizedLinkCurvature_eq_zero_of_not_adj he

theorem supportGraph_scale_of_pos (N : ResistorNetwork V) {a : ℝ} (ha : 0 < a) :
    (N.scale a ha.le).supportGraph = N.supportGraph := by
  ext i j
  rw [ResistorNetwork.supportGraph_adj, ResistorNetwork.supportGraph_adj,
    ResistorNetwork.scale_conductance]
  exact mul_pos_iff_of_pos_left ha

theorem combDegree_scale_of_pos (N : ResistorNetwork V) {a : ℝ} (ha : 0 < a) (i : V) :
    combDegree (N.scale a ha.le) i = combDegree N i := by
  rw [combDegree_def, combDegree_def, supportGraph_scale_of_pos N ha]

theorem componentCount_scale_of_pos (N : ResistorNetwork V) {a : ℝ} (ha : 0 < a) :
    componentCount (N.scale a ha.le) = componentCount N := by
  rw [componentCount_def, componentCount_def, supportGraph_scale_of_pos N ha]

theorem linkCount_scale_of_pos (N : ResistorNetwork V) {a : ℝ} (ha : 0 < a) :
    linkCount (N.scale a ha.le) = linkCount N := by
  rw [linkCount_def, linkCount_def, supportGraph_scale_of_pos N ha]

theorem weightedDegree_scale [Fintype V] (N : ResistorNetwork V) {a : ℝ} (ha : 0 ≤ a) (i : V) :
    weightedDegree (N.scale a ha) i = a * weightedDegree N i := by
  simp_rw [weightedDegree_def, ResistorNetwork.scale_conductance, Finset.mul_sum]

theorem relativeResistance_scale_of_pos [Fintype V] (N : ResistorNetwork V) {a : ℝ} (ha : 0 < a)
    (i j : V) : relativeResistance (N.scale a ha.le) i j = relativeResistance N i j := by
  rw [relativeResistance_def, relativeResistance_def, ResistorNetwork.scale_conductance,
    N.effectiveResistance_scale ha i j]
  calc (a * N.conductance i j) * (a⁻¹ * N.effectiveResistance i j)
      = (a * a⁻¹) * (N.conductance i j * N.effectiveResistance i j) := by ring
    _ = N.conductance i j * N.effectiveResistance i j := by rw [mul_inv_cancel₀ ha.ne', one_mul]

theorem relativeResistanceSym2_scale_of_pos [Fintype V] (N : ResistorNetwork V) {a : ℝ}
    (ha : 0 < a) (e : Sym2 V) :
    relativeResistanceSym2 (N.scale a ha.le) e = relativeResistanceSym2 N e := by
  induction e using Sym2.ind with | _ i j => exact relativeResistance_scale_of_pos N ha i j

theorem nodeCurvature_scale_of_pos [Fintype V] (N : ResistorNetwork V) {a : ℝ} (ha : 0 < a)
    (i : V) : nodeCurvature (N.scale a ha.le) i = nodeCurvature N i := by
  simp_rw [nodeCurvature_def, relativeResistance_scale_of_pos N ha]

theorem linkCurvature_scale_of_pos [Fintype V] (N : ResistorNetwork V) {a : ℝ} (ha : 0 < a)
    (i j : V) : linkCurvature (N.scale a ha.le) i j = a * linkCurvature N i j := by
  by_cases hadj : N.supportGraph.Adj i j
  · have hadj' : (N.scale a ha.le).supportGraph.Adj i j := by
      rwa [supportGraph_scale_of_pos N ha]
    rw [linkCurvature_eq_of_adj hadj', linkCurvature_eq_of_adj hadj,
      nodeCurvature_scale_of_pos N ha i, nodeCurvature_scale_of_pos N ha j,
      N.effectiveResistance_scale ha i j]; field_simp [ha.ne']
  · have hnadj' : ¬ (N.scale a ha.le).supportGraph.Adj i j := by
      rwa [supportGraph_scale_of_pos N ha]
    rw [linkCurvature_eq_zero_of_not_adj hnadj', linkCurvature_eq_zero_of_not_adj hadj, mul_zero]

theorem linkCurvatureSym2_scale_of_pos [Fintype V] (N : ResistorNetwork V) {a : ℝ} (ha : 0 < a)
    (e : Sym2 V) : linkCurvatureSym2 (N.scale a ha.le) e = a * linkCurvatureSym2 N e := by
  induction e using Sym2.ind with | _ i j => exact linkCurvature_scale_of_pos N ha i j

theorem normalizedLinkCurvature_scale_of_pos [Fintype V] (N : ResistorNetwork V) {a : ℝ}
    (ha : 0 < a) (i j : V) :
    normalizedLinkCurvature (N.scale a ha.le) i j = normalizedLinkCurvature N i j := by
  by_cases hadj : N.supportGraph.Adj i j
  · have hadj' : (N.scale a ha.le).supportGraph.Adj i j := by
      rwa [supportGraph_scale_of_pos N ha]
    rw [normalizedLinkCurvature_eq_of_adj hadj', normalizedLinkCurvature_eq_of_adj hadj,
      nodeCurvature_scale_of_pos N ha i, nodeCurvature_scale_of_pos N ha j,
      weightedDegree_scale N ha.le i, weightedDegree_scale N ha.le j,
      N.effectiveResistance_scale ha i j]; field_simp [ha.ne']
  · have hnadj' : ¬ (N.scale a ha.le).supportGraph.Adj i j := by
      rwa [supportGraph_scale_of_pos N ha]
    rw [normalizedLinkCurvature_eq_zero_of_not_adj hnadj',
      normalizedLinkCurvature_eq_zero_of_not_adj hadj]

theorem normalizedLinkCurvatureSym2_scale_of_pos [Fintype V] (N : ResistorNetwork V) {a : ℝ}
    (ha : 0 < a) (e : Sym2 V) :
    normalizedLinkCurvatureSym2 (N.scale a ha.le) e = normalizedLinkCurvatureSym2 N e := by
  induction e using Sym2.ind with
  | _ i j => exact normalizedLinkCurvature_scale_of_pos N ha i j

end Curvature

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

private lemma natCard_bool_eq_two : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma effRes_fin {n : ℕ} (N : ResistorNetwork (Fin n)) (s t : Fin n) (φ : Fin n → ℝ)
    (h : ∀ x : Fin n, ∑ y : Fin n, N.conductance x y * (φ x - φ y) = unitDemand s t x) :
    N.effectiveResistance s t = φ s - φ t :=
  N.effectiveResistance_eq_of_isUnitPotential fun x ↦ by rw [N.netCurrent_apply]; exact h x

/-- Unit-weighted complete graph `K_3` witness. -/
theorem exists_K3_curvature_witness :
    let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1)
    N.Connected ∧ componentCount N = 1 ∧ linkCount N = 3 ∧ N.laplacianMatrix.rank = 2 ∧
      Module.finrank ℝ (LinearMap.ker N.laplacianMatrix.mulVecLin) = 1 ∧
      (∀ i : Fin 3, combDegree N i = 2 ∧ weightedDegree N i = 2 ∧ nodeCurvature N i = 1 / 3) ∧
      (∀ i j : Fin 3, i ≠ j →
        N.effectiveResistance i j = 2 / 3 ∧ relativeResistance N i j = 2 / 3 ∧
        ¬ N.supportGraph.IsBridge s(i, j) ∧
        linkCurvature N i j = 2 ∧ normalizedLinkCurvature N i j = 1) ∧
      ∑ i : Fin 3, nodeCurvature N i = 1 := by
  classical
  let G : SimpleGraph (Fin 3) := ⊤
  let N := weightedResistorNetwork G (fun _ ↦ 1)
  have hw1 : ∀ e ∈ G.edgeSet, (0 : ℝ) < 1 := fun _ _ ↦ one_pos
  have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G hw1
  have hN1 : N = G.resistorNetwork 1 := weightedResistorNetwork_one G
  have hconn : N.Connected := (weightedResistorNetwork_connected_iff G hw1).mpr
    (SimpleGraph.Connected.mk fun u v ↦ by
      by_cases huv : u = v <;> [subst huv; exact SimpleGraph.Adj.reachable huv]; exact .rfl)
  have hcomp : componentCount N = 1 := componentCount_of_connected hconn
  have hlink : linkCount N = 3 := by
    rw [linkCount_eq_card_edgeFinset N, hsup]
    convert SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin 3); decide
  have hrank : N.laplacianMatrix.rank = 2 := by rw [rank_laplacianMatrix_eq N, hcomp]; decide
  have hker : Module.finrank ℝ (LinearMap.ker N.laplacianMatrix.mulVecLin) = 1 := by
    rw [finrank_ker_laplacianMatrix_eq N, hcomp]
  have hR : ∀ i j : Fin 3, i ≠ j → N.effectiveResistance i j = 2 / 3 := fun i j hij ↦ by
    let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
    let σ : Equiv.Perm (Fin 3) := Equiv.swap (σ₁ 2) j * σ₁
    have h1 : σ₁ 0 = i := Equiv.swap_apply_left 0 i
    have h0 : σ 0 = i := by
      change Equiv.swap (σ₁ 2) j (σ₁ 0) = i
      rw [h1, Equiv.swap_apply_of_ne_of_ne (by rw [← h1]; exact σ₁.injective.ne (by decide)) hij]
    have h2 : σ 2 = j := Equiv.swap_apply_left _ _
    let iso : G ≃g G :=
      { toEquiv := σ
        map_rel_iff' := fun {a b} ↦ by
          dsimp only [G]; rw [SimpleGraph.top_adj, SimpleGraph.top_adj]; exact σ.injective.ne_iff }
    have hmap := G.effectiveResistance_map_iso iso 1 0 2
    rw [show iso 0 = i from h0, show iso 2 = j from h2, show G = ⊤ from rfl,
      SimpleGraph.effectiveResistance_top_fin_three one_pos, ← show G = ⊤ from rfl,
      SimpleGraph.effectiveResistance_def, ← hN1] at hmap
    linarith
  have hrel : ∀ i j : Fin 3, i ≠ j → relativeResistance N i j = 2 / 3 := fun i j hij ↦ by
    rw [relativeResistance_def, hR i j hij,
      weightedResistorNetwork_conductance_of_adj (hij : G.Adj i j) zero_le_one]
    norm_num
  have hnode : ∀ i : Fin 3,
      combDegree N i = 2 ∧ weightedDegree N i = 2 ∧ nodeCurvature N i = 1 / 3 := fun i ↦ by
    have hd : combDegree N i = 2 := by
      rw [combDegree_def, hsup]
      have hs : {j : Fin 3 | G.Adj i j} = ({i}ᶜ : Set (Fin 3)) := by ext j; simp [G, ne_comm]
      rw [hs, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hk : weightedDegree N i = 2 := by
      rw [weightedDegree_def, Fin.sum_univ_three]
      fin_cases i <;> dsimp only <;> simp [N, G] <;> norm_num
    have hp : nodeCurvature N i = 1 / 3 := by
      rw [nodeCurvature_def, Fin.sum_univ_three]
      fin_cases i
      · change 1 - 1 / 2 * (relativeResistance N 0 0 + relativeResistance N 0 1 +
          relativeResistance N 0 2) = 1 / 3
        rw [relativeResistance_self N, hrel 0 1 (by decide), hrel 0 2 (by decide)]; norm_num
      · change 1 - 1 / 2 * (relativeResistance N 1 0 + relativeResistance N 1 1 +
          relativeResistance N 1 2) = 1 / 3
        rw [hrel 1 0 (by decide), relativeResistance_self N, hrel 1 2 (by decide)]; norm_num
      · change 1 - 1 / 2 * (relativeResistance N 2 0 + relativeResistance N 2 1 +
          relativeResistance N 2 2) = 1 / 3
        rw [hrel 2 0 (by decide), hrel 2 1 (by decide), relativeResistance_self N]; norm_num
    exact ⟨hd, hk, hp⟩
  have hpair : ∀ i j : Fin 3, i ≠ j →
      N.effectiveResistance i j = 2 / 3 ∧ relativeResistance N i j = 2 / 3 ∧
      ¬ N.supportGraph.IsBridge s(i, j) ∧
      linkCurvature N i j = 2 ∧ normalizedLinkCurvature N i j = 1 := fun i j hij ↦ by
    have hadj : N.supportGraph.Adj i j := by rwa [hsup]
    refine ⟨hR i j hij, hrel i j hij, fun hb ↦ by
      linarith [(relativeResistance_eq_one_iff_isBridge hadj).mpr hb, hrel i j hij],
      by rw [linkCurvature_eq_of_adj hadj, (hnode i).2.2, (hnode j).2.2,
        hR i j hij]; norm_num,
      by rw [normalizedLinkCurvature_eq_of_adj hadj,
        (hnode i).2.2, (hnode j).2.2, (hnode i).2.1, (hnode j).2.1, hR i j hij]; norm_num⟩
  exact ⟨hconn, hcomp, hlink, hrank, hker, hnode, hpair, sum_nodeCurvature_of_connected hconn⟩

/-- Distinct-weight triangle witness (`w(0,1)=1, w(0,2)=2, w(1,2)=3` on `⊤ : SimpleGraph (Fin 3)`).
-/
theorem exists_weighted_triangle_curvature_witness :
    let w : Sym2 (Fin 3) → ℝ := fun e ↦
      if e = s(0, 1) then 1 else if e = s(0, 2) then 2 else if e = s(1, 2) then 3 else 0
    let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 3)) w
    N.Connected ∧ N.effectiveResistance 0 1 = 5 / 11 ∧ N.effectiveResistance 0 2 = 4 / 11 ∧
      N.effectiveResistance 1 2 = 3 / 11 ∧ relativeResistance N 0 1 = 5 / 11 ∧
      relativeResistance N 0 2 = 8 / 11 ∧ relativeResistance N 1 2 = 9 / 11 ∧
      nodeCurvature N 0 = 9 / 22 ∧ nodeCurvature N 1 = 4 / 11 ∧ nodeCurvature N 2 = 5 / 22 ∧
      linkCurvature N 0 1 = 17 / 5 ∧ linkCurvature N 0 2 = 7 / 2 ∧
      linkCurvature N 1 2 = 13 / 3 ∧ ∑ i : Fin 3, nodeCurvature N i = 1 := by
  classical
  let G : SimpleGraph (Fin 3) := ⊤
  let w : Sym2 (Fin 3) → ℝ := fun e ↦
    if e = s(0, 1) then 1 else if e = s(0, 2) then 2 else if e = s(1, 2) then 3 else 0
  let N := weightedResistorNetwork G w
  have hw_pos : ∀ e ∈ G.edgeSet, 0 < w e := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he; fin_cases a <;> fin_cases b <;> simp_all [G, w]
  have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G hw_pos
  have hconn : N.Connected := (weightedResistorNetwork_connected_iff G hw_pos).mpr
    (SimpleGraph.Connected.mk fun u v ↦ by
      by_cases huv : u = v <;> [subst huv; exact SimpleGraph.Adj.reachable huv]; exact .rfl)
  have hc01 : N.conductance 0 1 = 1 := by simp [N, G, w]
  have hc02 : N.conductance 0 2 = 2 := by simp [N, G, w]
  have hc12 : N.conductance 1 2 = 3 := by simp [N, G, w]
  have hR01 : N.effectiveResistance 0 1 = 5 / 11 := by
    rw [effRes_fin N 0 1 (fun | 0 => 5 / 11 | 1 => 0 | 2 => 2 / 11) fun x ↦ by
      rw [Fin.sum_univ_three, unitDemand_def]
      fin_cases x <;> simp [N, G, w] <;> norm_num]; norm_num
  have hR02 : N.effectiveResistance 0 2 = 4 / 11 := by
    rw [effRes_fin N 0 2 (fun | 0 => 4 / 11 | 1 => 1 / 11 | 2 => 0) fun x ↦ by
      rw [Fin.sum_univ_three, unitDemand_def]
      fin_cases x <;> simp [N, G, w] <;> norm_num]; norm_num
  have hR12 : N.effectiveResistance 1 2 = 3 / 11 := by
    rw [effRes_fin N 1 2 (fun | 0 => 1 / 11 | 1 => 3 / 11 | 2 => 0) fun x ↦ by
      rw [Fin.sum_univ_three, unitDemand_def]
      fin_cases x <;> simp [N, G, w] <;> norm_num]; norm_num
  have hrel01 : relativeResistance N 0 1 = 5 / 11 := by
    rw [relativeResistance_def, hc01, hR01]; norm_num
  have hrel02 : relativeResistance N 0 2 = 8 / 11 := by
    rw [relativeResistance_def, hc02, hR02]; norm_num
  have hrel12 : relativeResistance N 1 2 = 9 / 11 := by
    rw [relativeResistance_def, hc12, hR12]; norm_num
  have hp0 : nodeCurvature N 0 = 9 / 22 := by
    rw [nodeCurvature_def, Fin.sum_univ_three, relativeResistance_self N,
      hrel01, hrel02]; norm_num
  have hp1 : nodeCurvature N 1 = 4 / 11 := by
    rw [nodeCurvature_def, Fin.sum_univ_three, relativeResistance_symm N 1 0,
      hrel01, relativeResistance_self N, hrel12]; norm_num
  have hp2 : nodeCurvature N 2 = 5 / 22 := by
    rw [nodeCurvature_def, Fin.sum_univ_three, relativeResistance_symm N 2 0,
      hrel02, relativeResistance_symm N 2 1, hrel12, relativeResistance_self N]; norm_num
  have hk01 : linkCurvature N 0 1 = 17 / 5 := by
    rw [linkCurvature_eq_of_adj (by rw [hsup]; decide), hp0, hp1, hR01]; norm_num
  have hk02 : linkCurvature N 0 2 = 7 / 2 := by
    rw [linkCurvature_eq_of_adj (by rw [hsup]; decide), hp0, hp2, hR02]; norm_num
  have hk12 : linkCurvature N 1 2 = 13 / 3 := by
    rw [linkCurvature_eq_of_adj (by rw [hsup]; decide), hp1, hp2, hR12]; norm_num
  exact ⟨hconn, hR01, hR02, hR12, hrel01, hrel02, hrel12, hp0, hp1, hp2, hk01, hk02, hk12,
    sum_nodeCurvature_of_connected hconn⟩

/-- Connected weighted `Fin 4` witness (triangle `{0, 1, 2}` of conductance `2` plus bridge
`{2, 3}` of conductance `3`), verifying Rayleigh monotonicity, bridge characterization, negative
node curvature (`-1/6`), link curvatures, Laplacian rank `3`, and `∑ p_i = 1`. -/
theorem exists_connected_weighted_fin4_curvature_witness :
    ∃ N : ResistorNetwork (Fin 4),
      N.Connected ∧ componentCount N = 1 ∧ linkCount N = 4 ∧ N.laplacianMatrix.rank = 3 ∧
      Module.finrank ℝ (LinearMap.ker N.laplacianMatrix.mulVecLin) = 1 ∧
      combDegree N 0 = 2 ∧ combDegree N 2 = 3 ∧ combDegree N 3 = 1 ∧
      weightedDegree N 0 = 4 ∧ weightedDegree N 2 = 7 ∧ weightedDegree N 3 = 3 ∧
      N.effectiveResistance 0 1 = 1 / 3 ∧ N.effectiveResistance 2 3 = 1 / 3 ∧
      N.effectiveResistance 0 1 < (deleteEdge N 0 1).effectiveResistance 0 1 ∧
      relativeResistance N 0 1 = 2 / 3 ∧ relativeResistance N 2 3 = 1 ∧
      ¬ N.supportGraph.IsBridge s(0, 1) ∧ N.supportGraph.IsBridge s(2, 3) ∧
      nodeCurvature N 0 = 1 / 3 ∧ nodeCurvature N 1 = 1 / 3 ∧
      nodeCurvature N 2 = -1 / 6 ∧ nodeCurvature N 3 = 1 / 2 ∧
      linkCurvature N 0 1 = 4 ∧ linkCurvature N 0 2 = 1 ∧
      linkCurvature N 2 3 = 2 ∧ linkCurvature N 0 3 = 0 ∧
      ∑ i : Fin 4, nodeCurvature N i = (componentCount N : ℝ) := by
  classical
  let w : Sym2 (Fin 4) → ℝ := fun e ↦
    if e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(1, 2) then 2 else if e = s(2, 3) then 3 else 0
  let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 4)) w
  have hadj01 : N.supportGraph.Adj 0 1 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hadj02 : N.supportGraph.Adj 0 2 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hadj12 : N.supportGraph.Adj 1 2 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hadj23 : N.supportGraph.Adj 2 3 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hnadj03 : ¬ N.supportGraph.Adj 0 3 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hconn : N.Connected := by
    rw [ResistorNetwork.connected_iff]; refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hr : ∀ x : Fin 4, N.supportGraph.Reachable x 2 := fun x ↦ by
      fin_cases x <;> [exact hadj02.reachable; exact hadj12.reachable; exact .rfl;
        exact hadj23.symm.reachable]
    exact (hr u).trans (hr v).symm
  have hcomp : componentCount N = 1 := componentCount_of_connected hconn
  have hlink : linkCount N = 4 := by
    rw [linkCount_eq_card_edgeFinset N]
    have he : N.supportGraph.edgeFinset = {s(0, 1), s(0, 2), s(1, 2), s(2, 3)} := by
      ext e; induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, ResistorNetwork.supportGraph_adj]
      fin_cases a <;> fin_cases b <;> simp [N, w]
    rw [he]; decide
  have hrank : N.laplacianMatrix.rank = 3 := by rw [rank_laplacianMatrix_eq N, hcomp]; decide
  have hker : Module.finrank ℝ (LinearMap.ker N.laplacianMatrix.mulVecLin) = 1 := by
    rw [finrank_ker_laplacianMatrix_eq N, hcomp]
  have hd0 : combDegree N 0 = 2 := by
    rw [combDegree_eq_card_neighborFinset N]
    have hnb : N.supportGraph.neighborFinset 0 = {1, 2} := by
      ext x; rw [SimpleGraph.mem_neighborFinset, ResistorNetwork.supportGraph_adj]
      fin_cases x <;> simp [N, w]
    rw [hnb]; decide
  have hd2 : combDegree N 2 = 3 := by
    rw [combDegree_eq_card_neighborFinset N]
    have hnb : N.supportGraph.neighborFinset 2 = {0, 1, 3} := by
      ext x; rw [SimpleGraph.mem_neighborFinset, ResistorNetwork.supportGraph_adj]
      fin_cases x <;> simp [N, w]
    rw [hnb]; decide
  have hd3 : combDegree N 3 = 1 := by
    rw [combDegree_eq_card_neighborFinset N]
    have hnb : N.supportGraph.neighborFinset 3 = {2} := by
      ext x; rw [SimpleGraph.mem_neighborFinset, ResistorNetwork.supportGraph_adj]
      fin_cases x <;> simp [N, w]
    rw [hnb]; decide
  have hk0 : weightedDegree N 0 = 4 := by
    rw [weightedDegree_def, Fin.sum_univ_four]; simp [N, w]; norm_num
  have hk2 : weightedDegree N 2 = 7 := by
    rw [weightedDegree_def, Fin.sum_univ_four]; simp [N, w]; norm_num
  have hk3 : weightedDegree N 3 = 3 := by
    rw [weightedDegree_def, Fin.sum_univ_four]; simp [N, w]
  have hR01 : N.effectiveResistance 0 1 = 1 / 3 := by
    rw [effRes_fin N 0 1 (fun | 0 => 1 / 3 | 1 => 0 | 2 => 1 / 6 | 3 => 1 / 6) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N, w] <;> norm_num]; norm_num
  have hR02 : N.effectiveResistance 0 2 = 1 / 3 := by
    rw [effRes_fin N 0 2 (fun | 0 => 1 / 3 | 1 => 1 / 6 | 2 => 0 | 3 => 0) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N, w] <;> norm_num]; norm_num
  have hR12 : N.effectiveResistance 1 2 = 1 / 3 := by
    rw [effRes_fin N 1 2 (fun | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 0 | 3 => 0) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N, w] <;> norm_num]; norm_num
  have hR23 : N.effectiveResistance 2 3 = 1 / 3 := by
    rw [effRes_fin N 2 3 (fun | 0 => 1 / 3 | 1 => 1 / 3 | 2 => 1 / 3 | 3 => 0) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N, w]]; norm_num
  have hRdel : N.effectiveResistance 0 1 < (deleteEdge N 0 1).effectiveResistance 0 1 := by
    rw [effRes_fin (deleteEdge N 0 1) 0 1 (fun | 0 => 1 | 1 => 0 | 2 => 1 / 2 | 3 => 1 / 2)
      fun x ↦ by
        rw [Fin.sum_univ_four, unitDemand_def]; simp_rw [deleteEdge_def]
        fin_cases x <;> simp [N, w] <;> norm_num, hR01]; norm_num
  have hrel01 : relativeResistance N 0 1 = 2 / 3 := by
    rw [relativeResistance_def, hR01]; simp [N, w]; norm_num
  have hrel02 : relativeResistance N 0 2 = 2 / 3 := by
    rw [relativeResistance_def, hR02]; simp [N, w]; norm_num
  have hrel12 : relativeResistance N 1 2 = 2 / 3 := by
    rw [relativeResistance_def, hR12]; simp [N, w]; norm_num
  have hrel23 : relativeResistance N 2 3 = 1 := by
    rw [relativeResistance_def, hR23]; simp [N, w]
  have hbr01 : ¬ N.supportGraph.IsBridge s(0, 1) := fun h ↦ by
    linarith [(relativeResistance_eq_one_iff_isBridge hadj01).mpr h]
  have hbr23 : N.supportGraph.IsBridge s(2, 3) :=
    (relativeResistance_eq_one_iff_isBridge hadj23).mp hrel23
  have hrel03 : relativeResistance N 0 3 = 0 :=
    relativeResistance_eq_zero_of_not_adj hnadj03
  have hrel13 : relativeResistance N 1 3 = 0 := by
    apply relativeResistance_eq_zero_of_not_adj
    rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hp0 : nodeCurvature N 0 = 1 / 3 := by
    rw [nodeCurvature_def, Fin.sum_univ_four, relativeResistance_self N,
      hrel01, hrel02, hrel03]; norm_num
  have hp1 : nodeCurvature N 1 = 1 / 3 := by
    rw [nodeCurvature_def, Fin.sum_univ_four, relativeResistance_symm N 1 0,
      hrel01, relativeResistance_self N, hrel12, hrel13]; norm_num
  have hp2 : nodeCurvature N 2 = -1 / 6 := by
    rw [nodeCurvature_def, Fin.sum_univ_four, relativeResistance_symm N 2 0,
      hrel02, relativeResistance_symm N 2 1, hrel12, relativeResistance_self N, hrel23]
    norm_num
  have hp3 : nodeCurvature N 3 = 1 / 2 := by
    rw [nodeCurvature_def, Fin.sum_univ_four, relativeResistance_symm N 3 0,
      hrel03, relativeResistance_symm N 3 1, hrel13, relativeResistance_symm N 3 2, hrel23,
      relativeResistance_self N]; norm_num
  have hk01 : linkCurvature N 0 1 = 4 := by
    rw [linkCurvature_eq_of_adj hadj01, hp0, hp1, hR01]; norm_num
  have hk02 : linkCurvature N 0 2 = 1 := by
    rw [linkCurvature_eq_of_adj hadj02, hp0, hp2, hR02]; norm_num
  have hk23 : linkCurvature N 2 3 = 2 := by
    rw [linkCurvature_eq_of_adj hadj23, hp2, hp3, hR23]; norm_num
  have hk03 : linkCurvature N 0 3 = 0 := linkCurvature_eq_zero_of_not_adj hnadj03
  exact ⟨N, hconn, hcomp, hlink, hrank, hker, hd0, hd2, hd3, hk0, hk2, hk3,
    hR01, hR23, hRdel, hrel01, hrel23, hbr01, hbr23, hp0, hp1, hp2, hp3,
    hk01, hk02, hk23, hk03, sum_nodeCurvature_eq_componentCount N⟩

/-- Disconnected two-component `Fin 4` witness (`{0, 1}` with conductance `2`, `{2, 3}` with `5`).
-/
theorem exists_disconnected_two_component_fin4_curvature_witness :
    ∃ N : ResistorNetwork (Fin 4),
      ¬ N.Connected ∧ ¬ N.supportGraph.Reachable 0 2 ∧
      componentCount N = 2 ∧ linkCount N = 2 ∧ N.laplacianMatrix.rank = 2 ∧
      Module.finrank ℝ (LinearMap.ker N.laplacianMatrix.mulVecLin) = 2 ∧
      N.effectiveResistance 0 1 = 1 / 2 ∧ N.effectiveResistance 2 3 = 1 / 5 ∧
      relativeResistance N 0 1 = 1 ∧ relativeResistance N 2 3 = 1 ∧
      relativeResistance N 0 2 = 0 ∧ (∀ i : Fin 4, nodeCurvature N i = 1 / 2) ∧
      linkCurvature N 0 1 = 4 ∧ linkCurvature N 2 3 = 10 ∧ linkCurvature N 0 2 = 0 ∧
      ∑ i : Fin 4, nodeCurvature N i = (componentCount N : ℝ) := by
  classical
  let w : Sym2 (Fin 4) → ℝ := fun e ↦ if e = s(0, 1) then 2 else if e = s(2, 3) then 5 else 0
  let N := weightedResistorNetwork (⊤ : SimpleGraph (Fin 4)) w
  have hadj01 : N.supportGraph.Adj 0 1 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hadj23 : N.supportGraph.Adj 2 3 := by rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hreach_side : ∀ {a b : Fin 4}, N.supportGraph.Reachable a b →
      decide (a.val < 2) = decide (b.val < 2) := by
    intro a b ⟨p⟩; induction p with
    | nil => rfl
    | @cons u v _ huv _ ih =>
      rw [ResistorNetwork.supportGraph_adj] at huv
      exact (by fin_cases u <;> fin_cases v <;> simp [N, w] at huv ⊢ :
        decide (u.val < 2) = decide (v.val < 2)).trans ih
  have hnr02 : ¬ N.supportGraph.Reachable 0 2 := fun h ↦ by
    have hdec := hreach_side h; simp at hdec
  have hnc : ¬ N.Connected := fun hconn ↦ hnr02 (hconn.preconnected 0 2)
  have hcomp : componentCount N = 2 := by
    rw [componentCount_def]
    let e : N.supportGraph.ConnectedComponent ≃ Bool :=
      { toFun := Quot.lift (fun v ↦ decide (v.val < 2)) fun a b hab ↦ hreach_side hab
        invFun := fun b ↦
          if b then N.supportGraph.connectedComponentMk 0
          else N.supportGraph.connectedComponentMk 2
        left_inv := fun cc ↦ by
          induction cc using Quot.ind with | _ v =>
          fin_cases v <;> [rfl; exact SimpleGraph.ConnectedComponent.eq.mpr hadj01.reachable;
            rfl; exact SimpleGraph.ConnectedComponent.eq.mpr hadj23.reachable]
        right_inv := fun b ↦ by cases b <;> rfl }
    rw [Nat.card_congr e, natCard_bool_eq_two]
  have hlink : linkCount N = 2 := by
    rw [linkCount_eq_card_edgeFinset N]
    have he : N.supportGraph.edgeFinset = {s(0, 1), s(2, 3)} := by
      ext e; induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, ResistorNetwork.supportGraph_adj]
      fin_cases a <;> fin_cases b <;> simp [N, w]
    rw [he]; decide
  have hrank : N.laplacianMatrix.rank = 2 := by rw [rank_laplacianMatrix_eq N, hcomp]; decide
  have hker : Module.finrank ℝ (LinearMap.ker N.laplacianMatrix.mulVecLin) = 2 := by
    rw [finrank_ker_laplacianMatrix_eq N, hcomp]
  have hR01 : N.effectiveResistance 0 1 = 1 / 2 := by
    rw [effRes_fin N 0 1 (fun | 0 => 1 / 2 | 1 => 0 | 2 => 0 | 3 => 0) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N, w]]; norm_num
  have hR23 : N.effectiveResistance 2 3 = 1 / 5 := by
    rw [effRes_fin N 2 3 (fun | 0 => 0 | 1 => 0 | 2 => 1 / 5 | 3 => 0) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N, w]]; norm_num
  have hrel01 : relativeResistance N 0 1 = 1 := by
    rw [relativeResistance_def, hR01]; simp [N, w]
  have hrel23 : relativeResistance N 2 3 = 1 := by
    rw [relativeResistance_def, hR23]; simp [N, w]
  have hrel02 : relativeResistance N 0 2 = 0 := by
    apply relativeResistance_eq_zero_of_not_adj
    rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hrel03 : relativeResistance N 0 3 = 0 := by
    apply relativeResistance_eq_zero_of_not_adj
    rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hrel12 : relativeResistance N 1 2 = 0 := by
    apply relativeResistance_eq_zero_of_not_adj
    rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hrel13 : relativeResistance N 1 3 = 0 := by
    apply relativeResistance_eq_zero_of_not_adj
    rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  have hp : ∀ i : Fin 4, nodeCurvature N i = 1 / 2 := fun i ↦ by
    rw [nodeCurvature_def, Fin.sum_univ_four]
    fin_cases i
    · change 1 - 1 / 2 * (relativeResistance N 0 0 + relativeResistance N 0 1 +
        relativeResistance N 0 2 + relativeResistance N 0 3) = 1 / 2
      rw [relativeResistance_self N, hrel01, hrel02, hrel03]; norm_num
    · change 1 - 1 / 2 * (relativeResistance N 1 0 + relativeResistance N 1 1 +
        relativeResistance N 1 2 + relativeResistance N 1 3) = 1 / 2
      rw [relativeResistance_symm N 1 0, hrel01, relativeResistance_self N, hrel12, hrel13]
      norm_num
    · change 1 - 1 / 2 * (relativeResistance N 2 0 + relativeResistance N 2 1 +
        relativeResistance N 2 2 + relativeResistance N 2 3) = 1 / 2
      rw [relativeResistance_symm N 2 0, hrel02, relativeResistance_symm N 2 1, hrel12,
        relativeResistance_self N, hrel23]; norm_num
    · change 1 - 1 / 2 * (relativeResistance N 3 0 + relativeResistance N 3 1 +
        relativeResistance N 3 2 + relativeResistance N 3 3) = 1 / 2
      rw [relativeResistance_symm N 3 0, hrel03, relativeResistance_symm N 3 1, hrel13,
        relativeResistance_symm N 3 2, hrel23, relativeResistance_self N]; norm_num
  have hk01 : linkCurvature N 0 1 = 4 := by
    rw [linkCurvature_eq_of_adj hadj01, hp 0, hp 1, hR01]; norm_num
  have hk23 : linkCurvature N 2 3 = 10 := by
    rw [linkCurvature_eq_of_adj hadj23, hp 2, hp 3, hR23]; norm_num
  have hk02 : linkCurvature N 0 2 = 0 := by
    apply linkCurvature_eq_zero_of_not_adj
    rw [ResistorNetwork.supportGraph_adj]; simp [N, w]
  exact ⟨N, hnc, hnr02, hcomp, hlink, hrank, hker, hR01, hR23,
    hrel01, hrel23, hrel02, hp, hk01, hk23, hk02, sum_nodeCurvature_eq_componentCount N⟩

end Witnesses

attribute [nolint defsWithUnderscore]
  weightedResistorNetwork deleteEdge componentCount linkCount metricSpaceOfConnected
  relativeResistance relativeResistanceSym2 combDegree weightedDegree nodeCurvature
  linkCurvature linkCurvatureSym2 normalizedLinkCurvature normalizedLinkCurvatureSym2

end Papers.arxiv_2201_06385

end
