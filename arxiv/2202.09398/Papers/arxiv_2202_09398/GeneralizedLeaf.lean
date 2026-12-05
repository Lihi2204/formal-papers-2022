module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Fereydounian, Aryan Mokhtari,
   Ramtin Pedarsani, Hamed Hassani, "Provably Private Distributed Averaging Consensus: An
   Information-Theoretic Approach", arXiv:2202.09398, https://arxiv.org/abs/2202.09398, DOI:
   https://doi.org/10.1109/tit.2023.3300711. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2202_09398.MatrixDecomposition
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Generalized Leaves, Column-Span Rank Preservation, and Hamiltonian Graph Privacy

This module formalizes the graph-theoretic characterization of deterministic privacy failure versus
rank preservation in the Provably Private Averaging Consensus (PPAC) protocol under standard Lean
axioms:

1. **Generalized leaves**: predicates `IsGeneralizedLeaf` and `HasGeneralizedLeaf` capturing
   ordinary degree-1 leaves and degree-2 twin-neighborhood structures, together with invariance
   under graph isomorphisms.
2. **Deterministic recovery and infinite privacy leakage on generalized leaves**: explicit linear
   reconstruction of $u_j$ from node $i$'s initial observations $\mathfrak{D}_i(0)$ when $(j, i)$
   forms a generalized leaf, yielding $\pi_i^{(j)}(t) = \top$ for all $t \in \mathbb{N}$ and
   $\pi_i^{(j)}(\infty) = \top$.
3. **Neighbor-escape and column-span rank preservation without generalized leaves**: when $G$
   contains no generalized leaf and $i \ne j$, node $j$ has a neighbor $s \ne i$ adjacent to a
   vertex $b \notin \{i, j\}$, placing column `Sum.inl j` of any stacked PPAC observation matrix in
   the linear span of the remaining columns and preserving matrix rank upon deleting column $j$.
4. **Hamiltonian and cycle-graph privacy**: spanning supergraphs of $C_n$, Hamiltonian graphs on
   $|V| \ge 5$ vertices, and cycle graphs $C_n$ for $n \ge 5$ contain no generalized leaf, whereas
   $C_3$ and $C_4$ contain generalized leaves (establishing sharpness of $n \ge 5$).

## Main declarations

* `Papers.arxiv_2202_09398.IsGeneralizedLeaf`,
  `Papers.arxiv_2202_09398.isGeneralizedLeaf_def`,
  `Papers.arxiv_2202_09398.isGeneralizedLeaf_iff`,
  `Papers.arxiv_2202_09398.HasGeneralizedLeaf`,
  `Papers.arxiv_2202_09398.hasGeneralizedLeaf_def`,
  `Papers.arxiv_2202_09398.hasGeneralizedLeaf_iff`,
  `Papers.arxiv_2202_09398.isGeneralizedLeaf_of_degree_eq_one`,
  `Papers.arxiv_2202_09398.isGeneralizedLeaf_iff_of_iso`,
  `Papers.arxiv_2202_09398.hasGeneralizedLeaf_iff_of_iso`.
* `Papers.arxiv_2202_09398.exists_linear_recovery_obsZero_of_isGeneralizedLeaf`,
  `Papers.arxiv_2202_09398.ppacPrivacyLeakage_eq_top_of_isGeneralizedLeaf`,
  `Papers.arxiv_2202_09398.ppacPrivacyLeakageInf_eq_top_of_isGeneralizedLeaf`.
* `Papers.arxiv_2202_09398.exists_neighbor_outside_of_not_hasGeneralizedLeaf`,
  `Papers.arxiv_2202_09398.col_inl_mem_span_compl_of_not_hasGeneralizedLeaf`,
  `Papers.arxiv_2202_09398.rank_submatrix_compl_eq_of_not_hasGeneralizedLeaf`,
  `Papers.arxiv_2202_09398.rank_ppacObsMatrix_compl_eq_of_not_hasGeneralizedLeaf`.
* `Papers.arxiv_2202_09398.not_hasGeneralizedLeaf_of_cycleGraph_le`,
  `Papers.arxiv_2202_09398.not_hasGeneralizedLeaf_of_isHamiltonian`,
  `Papers.arxiv_2202_09398.not_hasGeneralizedLeaf_cycleGraph`,
  `Papers.arxiv_2202_09398.hasGeneralizedLeaf_cycleGraph_three`,
  `Papers.arxiv_2202_09398.hasGeneralizedLeaf_cycleGraph_four`.

## Source correspondence

*  (`leaf2.png`, Figure 1) and  in
  `arxiv.tex` (lines 323, 336–344, 442–445): `IsGeneralizedLeaf`,
  `HasGeneralizedLeaf`, `isGeneralizedLeaf_of_degree_eq_one`,
  `exists_linear_recovery_obsZero_of_isGeneralizedLeaf`,
  `ppacPrivacyLeakage_eq_top_of_isGeneralizedLeaf`,
  `ppacPrivacyLeakageInf_eq_top_of_isGeneralizedLeaf`.
*  in `arxiv.tex` (lines 446–448) and
   in `appendix.tex` (lines 397–583):
  `exists_neighbor_outside_of_not_hasGeneralizedLeaf`,
  `col_inl_mem_span_compl_of_not_hasGeneralizedLeaf`,
  `rank_submatrix_compl_eq_of_not_hasGeneralizedLeaf`,
  `rank_ppacObsMatrix_compl_eq_of_not_hasGeneralizedLeaf`.
*  in `appendix.tex` (lines 58, 64):
  `not_hasGeneralizedLeaf_of_cycleGraph_le`, `not_hasGeneralizedLeaf_of_isHamiltonian`,
  `not_hasGeneralizedLeaf_cycleGraph`, `hasGeneralizedLeaf_cycleGraph_three`,
  `hasGeneralizedLeaf_cycleGraph_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_09398

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Matrix

/-! ### 1. Generalized Leaf Definitions and Isomorphism Invariance -/

section GeneralizedLeafDefs

/-- A simple graph `G` has a generalized leaf with head `head` ($j$) and tail `tail` ($i$) if
`tail ≠ head` and every neighbor `s` of `head` distinct from `tail` has degree `2` in `G` and is
also adjacent to `tail`. -/
def IsGeneralizedLeaf {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (head tail : V) : Prop :=
  tail ≠ head ∧ ∀ s : V, G.Adj head s → s ≠ tail → G.degree s = 2 ∧ G.Adj tail s

/-- Logical characterization of `IsGeneralizedLeaf`. -/
theorem isGeneralizedLeaf_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (head tail : V) :
    IsGeneralizedLeaf G head tail ↔
      (tail ≠ head ∧ ∀ s : V, G.Adj head s → s ≠ tail → G.degree s = 2 ∧ G.Adj tail s) := by
  rfl

/-- Pointwise characterization of `IsGeneralizedLeaf`. -/
@[simp, grind =] theorem isGeneralizedLeaf_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (head tail : V) :
    IsGeneralizedLeaf G head tail ↔
      tail ≠ head ∧ ∀ s : V, G.Adj head s → s ≠ tail → G.degree s = 2 ∧ G.Adj tail s := by
  rfl

/-- A simple graph `G` contains a generalized leaf if some ordered pair `(head, tail)` forms a
generalized leaf in `G`. -/
def HasGeneralizedLeaf {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ head tail : V, IsGeneralizedLeaf G head tail

/-- Logical characterization of `HasGeneralizedLeaf`. -/
theorem hasGeneralizedLeaf_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasGeneralizedLeaf G ↔ ∃ head tail : V, IsGeneralizedLeaf G head tail := by
  rfl

/-- Existential characterization of `HasGeneralizedLeaf`. -/
@[simp, grind =] theorem hasGeneralizedLeaf_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    HasGeneralizedLeaf G ↔ ∃ head tail : V, IsGeneralizedLeaf G head tail := by
  rfl

/-- Every ordinary degree-1 leaf `head` with unique neighbor `tail` is a generalized leaf with
head `head` and tail `tail`. -/
theorem isGeneralizedLeaf_of_degree_eq_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {head tail : V} (hadj : G.Adj head tail) (hdeg : G.degree head = 1) :
    IsGeneralizedLeaf G head tail := by
  classical
  refine ⟨hadj.ne.symm, fun s hs hst ↦ ?_⟩
  exfalso
  have hsub : ({tail, s} : Finset V) ⊆ G.neighborFinset head := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rwa [G.mem_neighborFinset]
  have hle : 2 ≤ G.degree head := by
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_pair hst.symm]
    exact Finset.card_le_card hsub
  omega

/-- Graph isomorphisms preserve and reflect `IsGeneralizedLeaf`. -/
theorem isGeneralizedLeaf_iff_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (head tail : V) :
    IsGeneralizedLeaf H (e head) (e tail) ↔ IsGeneralizedLeaf G head tail := by
  simp only [isGeneralizedLeaf_iff, e.injective.ne_iff]
  refine and_congr_right fun _ ↦ ⟨fun h s hs hst ↦ ?_, fun h s' hs' hst' ↦ ?_⟩
  · obtain ⟨hd, ha⟩ := h (e s) (e.map_adj_iff.mpr hs) (e.injective.ne hst)
    exact ⟨(e.degree_eq s).symm.trans hd, e.map_adj_iff.mp ha⟩
  · obtain ⟨s, rfl⟩ := e.surjective s'
    obtain ⟨hd, ha⟩ := h s (e.map_adj_iff.mp hs') (fun h0 ↦ hst' (congrArg e h0))
    exact ⟨(e.degree_eq s).trans hd, e.map_adj_iff.mpr ha⟩

/-- Graph isomorphisms preserve and reflect `HasGeneralizedLeaf`. -/
theorem hasGeneralizedLeaf_iff_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : HasGeneralizedLeaf H ↔ HasGeneralizedLeaf G := by
  simp only [hasGeneralizedLeaf_iff]
  exact ⟨fun ⟨j', i', h⟩ ↦
      ⟨e.symm j', e.symm i', (isGeneralizedLeaf_iff_of_iso e.symm j' i').mpr h⟩,
    fun ⟨j, i, h⟩ ↦ ⟨e j, e i, (isGeneralizedLeaf_iff_of_iso e j i).mpr h⟩⟩

end GeneralizedLeafDefs

/-! ### 2. Deterministic Recovery and Infinite Leakage on Generalized Leaves -/

section GeneralizedLeafFailure

private lemma single_one_dotProduct {α : Type*} [Fintype α] [DecidableEq α] (a : α)
    (v : α → ℝ) : Pi.single a (1 : ℝ) ⬝ᵥ v = v a := by
  rw [dotProduct, Finset.sum_eq_single a (fun b _ hba ↦ by simp [Pi.single_eq_of_ne hba])
    (fun ha ↦ absurd (Finset.mem_univ a) ha)]
  simp

private lemma mutualInfoRV_eq_top_of_comp_eq {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → α} (hD : AEMeasurable D P) {X : Ω → ℝ} [HasPDF X P volume]
    {F : α → ℝ} (hF : Measurable F) (hcomp : F ∘ D = X) :
    mutualInfoRV D X P = ⊤ := by
  let Δ : Set (ℝ × ℝ) := { p | p.1 = p.2 }
  have hΔ : MeasurableSet Δ := isClosed_diagonal.measurableSet
  have hX : AEMeasurable X P := HasPDF.aemeasurable X P volume
  let ρ : Measure (ℝ × ℝ) := P.map fun ω ↦ (X ω, X ω)
  have hρ_Δ : ρ Δ = 1 := by
    rw [Measure.map_apply_of_aemeasurable (hX.prodMk hX) hΔ,
      show (fun ω ↦ (X ω, X ω)) ⁻¹' Δ = Set.univ by ext ω; simp [Δ], measure_univ]
  have hprod_Δ : (ρ.fst.prod ρ.snd) Δ = 0 := by
    rw [Measure.fst_map_prodMk₀ hX hX, Measure.snd_map_prodMk₀ hX hX, Measure.prod_apply hΔ]
    have hzero : ∀ x : ℝ, (P.map X) (Prod.mk x ⁻¹' Δ) = 0 := fun x ↦ by
      rw [show Prod.mk x ⁻¹' Δ = {x} by ext y; simp [Δ, eq_comm]]
      exact HasPDF.absolutelyContinuous Real.volume_singleton
    simp [hzero]
  have hself : mutualInfoRV X X P = ⊤ := by
    rw [mutualInfoRV_def, mutualInfo_def]
    exact klDiv_of_not_ac fun hac ↦ one_ne_zero (hρ_Δ ▸ hac hprod_Δ)
  have hle := mutualInfoRV_comp_le hD hX hF measurable_id
  rw [hcomp, Function.id_comp, hself] at hle
  exact top_le_iff.mp hle

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private noncomputable def ppacOutFragWeight (m : V → V) (i s : V) (his : G.Adj i s) :
    PPACObsRowIdx G m i 0 → ℝ :=
  if hs : s = m i then Pi.single (Sum.inl (Sum.inl (Sum.inl ()))) (1 : ℝ) -
      ∑ q : { q : V // G.Adj i q ∧ q ≠ m i }, Pi.single (Sum.inl (Sum.inl (Sum.inr q))) (1 : ℝ)
  else Pi.single (Sum.inl (Sum.inl (Sum.inr ⟨s, his, hs⟩))) (1 : ℝ)

private lemma ppacOutFragWeight_dotProduct {m : V → V} (W : Matrix V V ℝ) (u : V → ℝ)
    (η : PPACNoiseIdx G m → ℝ) (i s : V) (his : G.Adj i s) :
    ppacOutFragWeight m i s his ⬝ᵥ ppacObsVec G m W u η i 0 =
      ppacFragmentMatrix G m u η i s := by
  by_cases hs : s = m i
  · subst hs
    simp only [ppacOutFragWeight, ↓reduceDIte, sub_dotProduct, sum_dotProduct,
      single_one_dotProduct, ppacObsVec_inl, ppacPrepVec_inl_inl, ppacPrepVec_inl_inr]
    rw [ppacFragmentMatrix_apply_choice G m his]
    congr 1
    exact Finset.sum_congr rfl fun q _ ↦ ppacFragmentMatrix_apply_of_adj_ne G m q.2.1 q.2.2
  · simp only [ppacOutFragWeight, hs, ↓reduceDIte, single_one_dotProduct, ppacObsVec_inl,
      ppacPrepVec_inl_inr]

/-- Deterministic linear recovery of $u_j$ at iteration $t = 0$ on a generalized leaf: if `G` has
a generalized leaf with head `j` and tail `i` and `m` is a neighbor choice on `G`, there exists a
weight vector `w : PPACObsRowIdx G m i 0 → ℝ` depending only on `G`, `m`, `j`, and `i` such that
`w ⬝ᵥ ppacObsVec G m W u η i 0 = u j` for every `W`, `u`, and `η`. -/
theorem exists_linear_recovery_obsZero_of_isGeneralizedLeaf {m : V → V}
    (hm : IsNeighborChoice G m) {j i : V} (hleaf : IsGeneralizedLeaf G j i) :
    ∃ w : PPACObsRowIdx G m i 0 → ℝ, ∀ (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ),
      w ⬝ᵥ ppacObsVec G m W u η i 0 = u j := by
  obtain ⟨hij, hdeg_adj⟩ := (isGeneralizedLeaf_iff G j i).mp hleaf
  let wFrag : ∀ s : { s : V // s ∈ G.neighborFinset j }, PPACObsRowIdx G m i 0 → ℝ := fun s ↦
    have hjs : G.Adj j s.1 := (G.mem_neighborFinset j s.1).mp s.2
    if hsi : s.1 = i then Pi.single (Sum.inl (Sum.inr ⟨j, hsi ▸ hjs⟩)) (1 : ℝ)
    else Pi.single (Sum.inr (⟨s.1, (hdeg_adj s.1 hjs hsi).2⟩, 0)) (1 : ℝ) -
      ppacOutFragWeight m i s.1 (hdeg_adj s.1 hjs hsi).2
  refine ⟨∑ s : { s : V // s ∈ G.neighborFinset j }, wFrag s, fun W u η ↦ ?_⟩
  rw [sum_dotProduct]
  have hterm : ∀ s : { s : V // s ∈ G.neighborFinset j },
      wFrag s ⬝ᵥ ppacObsVec G m W u η i 0 = ppacFragmentMatrix G m u η j s.1 := fun s ↦ by
    have hjs : G.Adj j s.1 := (G.mem_neighborFinset j s.1).mp s.2
    by_cases hsi : s.1 = i
    · subst hsi
      simp only [wFrag, ↓reduceDIte, single_one_dotProduct, ppacObsVec_inl, ppacPrepVec_inr]
    · obtain ⟨hdeg_s, his⟩ := hdeg_adj s.1 hjs hsi
      simp only [wFrag, hsi, ↓reduceDIte, sub_dotProduct, single_one_dotProduct, ppacObsVec_inr,
        Fin.val_zero, ppacState_zero, ppacOutFragWeight_dotProduct W u η i s.1 his]
      have hsub : ({i, j} : Finset V) ⊆ G.neighborFinset s.1 := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;>
          [exact (G.mem_neighborFinset s.1 x).mpr his.symm;
           exact (G.mem_neighborFinset s.1 x).mpr hjs.symm]
      have hnbhd : G.neighborFinset s.1 = {i, j} := (Finset.eq_of_subset_of_card_le hsub
        (by rw [G.card_neighborFinset_eq_degree, hdeg_s, Finset.card_pair hij])).symm
      rw [ppacInit_apply, hnbhd, Finset.sum_pair hij, add_sub_cancel_left]
  simp_rw [hterm]
  rw [Finset.univ_eq_attach,
    Finset.sum_attach (G.neighborFinset j) (fun s ↦ ppacFragmentMatrix G m u η j s)]
  exact sum_ppacFragmentMatrix_neighborFinset G hm u η j

/-- Privacy failure at every finite horizon on a generalized leaf: under `IsPPACRandomness`, if `G`
has a generalized leaf with head `j` and tail `i` and `m` is a neighbor choice, then
`ppacPrivacyLeakage G m W u η P i j t = ⊤` for all `t : ℕ`. -/
theorem ppacPrivacyLeakage_eq_top_of_isGeneralizedLeaf {m : V → V}
    (hm : IsNeighborChoice G m) {j i : V} (hleaf : IsGeneralizedLeaf G j i)
    {Ω : Type*} [MeasurableSpace Ω] {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ}
    {P : Measure Ω} (hRand : IsPPACRandomness G m u η P) (W : Matrix V V ℝ) (t : ℕ) :
    ppacPrivacyLeakage G m W u η P i j t = ⊤ := by
  have _ : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  have _ : HasPDF (fun ω ↦ u ω j) P volume := by simpa using hRand.hasPDF (Sum.inl j)
  obtain ⟨w, hw⟩ := exists_linear_recovery_obsZero_of_isGeneralizedLeaf hm hleaf
  let proj0 : PPACObsRowIdx G m i 0 → PPACObsRowIdx G m i t :=
    Sum.map id (Prod.map id fun _ ↦ (0 : Fin (t + 1)))
  have hF_meas : Measurable (fun d : PPACObsRowIdx G m i t → ℝ ↦ w ⬝ᵥ (d ∘ proj0)) :=
    Finset.measurable_sum _ fun r _ ↦ measurable_const.mul (measurable_pi_apply (proj0 r))
  have hcomp : (fun d ↦ w ⬝ᵥ (d ∘ proj0)) ∘ ppacObsRV G m W u η i t = fun ω ↦ u ω j :=
    funext fun ω ↦ by
      have hd : (ppacObsRV G m W u η i t ω) ∘ proj0 = ppacObsVec G m W (u ω) (η ω) i 0 :=
        funext fun
          | Sum.inl r => by simp [proj0]
          | Sum.inr ⟨ℓ, k⟩ => by fin_cases k; simp [proj0]
      simpa [Function.comp_apply, hd] using hw W (u ω) (η ω)
  have hobs_ae : AEMeasurable (ppacObsRV G m W u η i t) P := by
    have hmv : ppacObsRV G m W u η i t =
        fun ω ↦ ppacObsMatrix G m W i t *ᵥ ppacSourceRV G m u η ω := funext fun ω ↦ by
      rw [ppacObsRV_def, ppacObsVec_eq_mulVec_ppacObsMatrix G hm, ppacSourceRV_def]
    rw [hmv]
    exact (by fun_prop : Continuous fun g ↦ ppacObsMatrix G m W i t *ᵥ g).measurable
      |>.comp_aemeasurable hRand.aemeasurable_sourceRV
  rw [ppacPrivacyLeakage_def]
  exact mutualInfoRV_eq_top_of_comp_eq hobs_ae hF_meas hcomp

/-- Infinite-horizon privacy failure on a generalized leaf: under `IsPPACRandomness`, if `G` has a
generalized leaf with head `j` and tail `i` and `m` is a neighbor choice, then
`ppacPrivacyLeakageInf G m W u η P i j = ⊤`. -/
theorem ppacPrivacyLeakageInf_eq_top_of_isGeneralizedLeaf {m : V → V}
    (hm : IsNeighborChoice G m) {j i : V} (hleaf : IsGeneralizedLeaf G j i)
    {Ω : Type*} [MeasurableSpace Ω] {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ}
    {P : Measure Ω} (hRand : IsPPACRandomness G m u η P) (W : Matrix V V ℝ) :
    ppacPrivacyLeakageInf G m W u η P i j = ⊤ := by
  have _ : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  have hmeas_res : Measurable (fun (d : PPACObsInfRowIdx G m i → ℝ) (r : PPACObsRowIdx G m i 0) ↦
      d (Sum.map id (Prod.map id fun _ : Fin 1 ↦ (0 : ℕ)) r)) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hobs_ae : AEMeasurable (ppacObsInfRV G m W u η i) P := aemeasurable_pi_iff.mpr fun r ↦ by
    have hr : (fun ω ↦ ppacObsInfRV G m W u η i ω r) =
        fun ω ↦ ppacObsInfRow G m W i r ⬝ᵥ ppacSourceRV G m u η ω := funext fun ω ↦ by
      rw [ppacObsInfRV_apply, ppacObsInfVec_apply_eq_dotProduct G hm, ppacSourceRV_def]
    rw [hr]
    have hcont : Continuous (fun g : PPACSourceIdx G m → ℝ ↦ ppacObsInfRow G m W i r ⬝ᵥ g) := by
      simp only [dotProduct]
      fun_prop
    exact hcont.measurable.comp_aemeasurable hRand.aemeasurable_sourceRV
  have hle := mutualInfoRV_comp_le hobs_ae (hRand.aemeasurable_u j) hmeas_res measurable_id
  have hcomp : (fun (d : PPACObsInfRowIdx G m i → ℝ) (r : PPACObsRowIdx G m i 0) ↦
      d (Sum.map id (Prod.map id fun _ : Fin 1 ↦ (0 : ℕ)) r)) ∘ ppacObsInfRV G m W u η i =
      ppacObsRV G m W u η i 0 :=
    funext fun _ ↦ funext fun
      | Sum.inl r => by simp
      | Sum.inr ⟨ℓ, k⟩ => by fin_cases k; simp
  have h0 := ppacPrivacyLeakage_eq_top_of_isGeneralizedLeaf hm hleaf hRand W 0
  rw [ppacPrivacyLeakage_def] at h0
  rw [hcomp, Function.id_comp, h0] at hle
  rw [ppacPrivacyLeakageInf_def]
  exact top_le_iff.mp hle

end GeneralizedLeafFailure

/-! ### 3. Column-Span Membership and Rank Preservation Without Generalized Leaves -/

section NoGeneralizedLeafRank

/-- Structural neighbor-escape property: if `G` has no generalized leaf and `i ≠ j`, then `j` has a
neighbor `s ≠ i` which in turn has a neighbor `b` distinct from both `i` and `j`. -/
theorem exists_neighbor_outside_of_not_hasGeneralizedLeaf {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hno : ¬ HasGeneralizedLeaf G)
    {i j : V} (hij : i ≠ j) : ∃ s b : V, G.Adj j s ∧ s ≠ i ∧ G.Adj s b ∧ b ≠ i ∧ b ≠ j := by
  classical
  have hnot_ji : ¬ IsGeneralizedLeaf G j i := fun h ↦ hno ⟨j, i, h⟩
  rw [isGeneralizedLeaf_iff G j i] at hnot_ji
  push Not at hnot_ji
  obtain ⟨s, hjs, hsi, hnot_s⟩ := hnot_ji hij
  have ⟨b, hsb, hbi, hbj⟩ : ∃ b : V, G.Adj s b ∧ b ≠ i ∧ b ≠ j := by
    by_contra hno_b
    push Not at hno_b
    have hsub_ij : ∀ b : V, G.Adj s b → b = i ∨ b = j := fun b hsb ↦
      if hbi : b = i then Or.inl hbi else Or.inr (hno_b b hsb hbi)
    by_cases his : G.Adj i s
    · have hnbhd : G.neighborFinset s = {i, j} := by
        ext b
        simp only [G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hsub_ij b, fun h ↦ h.elim (fun hbi ↦ hbi ▸ his.symm) (fun hbj ↦ hbj ▸ hjs.symm)⟩
      have hdeg_s : G.degree s = 2 := by
        rw [← G.card_neighborFinset_eq_degree, hnbhd, Finset.card_pair hij]
      exact hnot_s hdeg_s his
    · refine hno ⟨s, j, (isGeneralizedLeaf_iff G s j).mpr ⟨hjs.ne, fun q hsq hqj ↦ ?_⟩⟩
      exfalso
      rcases hsub_ij q hsq with rfl | rfl <;> [exact his hsq.symm; exact hqj rfl]
  exact ⟨s, b, hjs, hsi, hsb, hbi, hbj⟩

private noncomputable def ppacEffectiveCol {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → V) (W : Matrix V V ℝ) (i : V)
    {R : Type*} (seq : R → { ℓ : V // G.Adj i ℓ } × ℕ) (v s : V) (hvs : G.Adj v s)
    (r : PPACPrepRowIdx G m i ⊕ R) : ℝ :=
  let row : PPACSourceIdx G m → ℝ := match r with
    | Sum.inl r₀ => ppacPrepMatrix G m i r₀
    | Sum.inr r₁ => ppacCoeffVec G m W (seq r₁).1.1 (seq r₁).2
  if hs : s = m v then row (Sum.inl v) else row (Sum.inl v) + row (Sum.inr ⟨(v, s), hvs, hs⟩)

private lemma ppacEffectiveCol_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : V → V) (W : Matrix V V ℝ) {i s v : V}
    (hvi : v ≠ i) (hsi : s ≠ i) (hvs : G.Adj v s)
    {R : Type*} (seq : R → { ℓ : V // G.Adj i ℓ } × ℕ) :
    ppacEffectiveCol G m W i seq v s hvs =
      Sum.elim (fun _ ↦ (0 : ℝ)) (fun r ↦ (W ^ (seq r).2) (seq r).1.1 s) := by
  funext r
  by_cases hs : s = m v
  · rcases r with (d | ℓ) | r
    · simp only [ppacEffectiveCol, hs, ↓reduceDIte, Sum.elim_inl, ppacPrepMatrix_inl,
        ppacDeltaMatrix_def, Matrix.of_apply]
      rcases d with ⟨⟩ | q <;> [simp [hvi]; simp]
    · simp only [ppacEffectiveCol, hs, ↓reduceDIte, Sum.elim_inl, ppacPrepMatrix_inr,
        ppacLambdaMatrix_def, Matrix.of_apply]
      by_cases hi_mℓ : i = m ℓ.1
      · simp [hi_mℓ, show v ≠ ℓ.1 from fun hvℓ ↦ hsi (hs.trans (hvℓ ▸ hi_mℓ.symm))]
      · simp [hi_mℓ]
    · simp [ppacEffectiveCol, hs, ppacCoeffVec_inl, ppacAlpha_def]
  · rcases r with (d | ℓ) | r
    · simp only [ppacEffectiveCol, hs, ↓reduceDIte, Sum.elim_inl, ppacPrepMatrix_inl,
        ppacDeltaMatrix_def, Matrix.of_apply]
      rcases d with ⟨⟩ | q
      · simp [hvi]
      · simp [show (⟨(v, s), hvs, hs⟩ : PPACNoiseIdx G m) ≠ ⟨(i, q.1), q.2.1, q.2.2⟩ from
          fun heq ↦ hvi (congrArg (fun p : PPACNoiseIdx G m ↦ p.1.1) heq)]
    · simp only [ppacEffectiveCol, hs, ↓reduceDIte, Sum.elim_inl, ppacPrepMatrix_inr,
        ppacLambdaMatrix_def, Matrix.of_apply]
      by_cases hi_mℓ : i = m ℓ.1
      · by_cases hvℓ : v = ℓ.1 <;> simp [hi_mℓ, hvℓ]
      · simp [hi_mℓ, show (v, s) ≠ (ℓ.1, i) from fun hp ↦ hsi (Prod.mk.inj hp).2]
    · simp [ppacEffectiveCol, hs, ppacCoeffVec_inl, ppacCoeffVec_inr, ppacAlpha_def, ppacBeta_def]

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Column-span membership in the absence of generalized leaves: if `G` has no generalized leaf and
`i ≠ j`, then for any map `m`, consensus matrix `W`, and row sequence `seq`, column `Sum.inl j` of
the stacked PPAC matrix `M` lies in the `ℝ`-linear span of the remaining columns
`{ c // c ≠ Sum.inl j }`. -/
theorem col_inl_mem_span_compl_of_not_hasGeneralizedLeaf (hno : ¬ HasGeneralizedLeaf G)
    {i j : V} (hij : i ≠ j) (m : V → V) (W : Matrix V V ℝ)
    {R : Type*} (seq : R → { ℓ : V // G.Adj i ℓ } × ℕ) :
    let M : Matrix (PPACPrepRowIdx G m i ⊕ R) (PPACSourceIdx G m) ℝ :=
      Matrix.of (Sum.elim (ppacPrepMatrix G m i) fun r ↦ ppacCoeffVec G m W (seq r).1.1 (seq r).2)
    (fun r ↦ M r (Sum.inl j)) ∈
      Submodule.span ℝ
        (Set.range fun c : { c : PPACSourceIdx G m // c ≠ Sum.inl j } ↦ fun r ↦ M r c.1) := by
  dsimp only
  set M : Matrix (PPACPrepRowIdx G m i ⊕ R) (PPACSourceIdx G m) ℝ :=
    Matrix.of (Sum.elim (ppacPrepMatrix G m i) fun r ↦ ppacCoeffVec G m W (seq r).1.1 (seq r).2)
  set S_span := Submodule.span ℝ
    (Set.range fun c : { c : PPACSourceIdx G m // c ≠ Sum.inl j } ↦ fun r ↦ M r c.1)
  have hmem_col : ∀ (c : PPACSourceIdx G m) (hc : c ≠ Sum.inl j), (fun r ↦ M r c) ∈ S_span :=
    fun c hc ↦ Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
  obtain ⟨s, b, hjs, hsi, hsb, hbi, hbj⟩ :=
    exists_neighbor_outside_of_not_hasGeneralizedLeaf hno hij
  have heff_eq : ppacEffectiveCol G m W i seq j s hjs =
      ppacEffectiveCol G m W i seq b s hsb.symm := by
    rw [ppacEffectiveCol_eq G m W hij.symm hsi hjs seq,
      ppacEffectiveCol_eq G m W hbi hsi hsb.symm seq]
  have hcol_b : (fun r ↦ M r (Sum.inl b)) ∈ S_span :=
    hmem_col (Sum.inl b) (fun h ↦ hbj (Sum.inl.inj h))
  have heff_b_mem : ppacEffectiveCol G m W i seq b s hsb.symm ∈ S_span := by
    by_cases hsb_m : s = m b
    · have heq : ppacEffectiveCol G m W i seq b s hsb.symm = fun r ↦ M r (Sum.inl b) := by
        ext (r₀ | r₁) <;> simp only [ppacEffectiveCol, hsb_m, ↓reduceDIte] <;> rfl
      exact heq ▸ hcol_b
    · have hnoise_b : (fun r ↦ M r (Sum.inr ⟨(b, s), hsb.symm, hsb_m⟩)) ∈ S_span :=
        hmem_col _ Sum.inr_ne_inl
      have heq : ppacEffectiveCol G m W i seq b s hsb.symm =
          (fun r ↦ M r (Sum.inl b)) + (fun r ↦ M r (Sum.inr ⟨(b, s), hsb.symm, hsb_m⟩)) := by
        ext (r₀ | r₁) <;> simp only [ppacEffectiveCol, hsb_m, ↓reduceDIte] <;> rfl
      exact heq ▸ S_span.add_mem hcol_b hnoise_b
  rw [← heff_eq] at heff_b_mem
  by_cases hsj_m : s = m j
  · have heq : ppacEffectiveCol G m W i seq j s hjs = fun r ↦ M r (Sum.inl j) := by
      ext (r₀ | r₁) <;> simp only [ppacEffectiveCol, hsj_m, ↓reduceDIte] <;> rfl
    exact heq ▸ heff_b_mem
  · have hnoise_j : (fun r ↦ M r (Sum.inr ⟨(j, s), hjs, hsj_m⟩)) ∈ S_span :=
      hmem_col _ Sum.inr_ne_inl
    have heq : ppacEffectiveCol G m W i seq j s hjs =
        (fun r ↦ M r (Sum.inl j)) + (fun r ↦ M r (Sum.inr ⟨(j, s), hjs, hsj_m⟩)) := by
      ext (r₀ | r₁) <;> simp only [ppacEffectiveCol, hsj_m, ↓reduceDIte] <;> rfl
    rw [heq] at heff_b_mem
    simpa only [add_sub_cancel_right] using S_span.sub_mem heff_b_mem hnoise_j

/-- Rank preservation under deleting column `Sum.inl j`: if `G` has no generalized leaf and `i ≠ j`,
deleting column `Sum.inl j` from any stacked PPAC matrix `M` leaves its rank unchanged. -/
theorem rank_submatrix_compl_eq_of_not_hasGeneralizedLeaf (hno : ¬ HasGeneralizedLeaf G)
    {i j : V} (hij : i ≠ j) (m : V → V) (W : Matrix V V ℝ)
    {R : Type*} (seq : R → { ℓ : V // G.Adj i ℓ } × ℕ) :
    let M : Matrix (PPACPrepRowIdx G m i ⊕ R) (PPACSourceIdx G m) ℝ :=
      Matrix.of (Sum.elim (ppacPrepMatrix G m i) fun r ↦ ppacCoeffVec G m W (seq r).1.1 (seq r).2)
    (Matrix.of fun r (c : { c : PPACSourceIdx G m // c ≠ Sum.inl j }) ↦ M r c.1).rank =
      M.rank := by
  dsimp only
  let M : Matrix (PPACPrepRowIdx G m i ⊕ R) (PPACSourceIdx G m) ℝ :=
    Matrix.of (Sum.elim (ppacPrepMatrix G m i) fun r ↦ ppacCoeffVec G m W (seq r).1.1 (seq r).2)
  let M_sub : Matrix (PPACPrepRowIdx G m i ⊕ R)
      { c : PPACSourceIdx G m // c ≠ Sum.inl j } ℝ := Matrix.of fun r c ↦ M r c.1
  have hspan_eq : Submodule.span ℝ (Set.range M_sub.col) = Submodule.span ℝ (Set.range M.col) := by
    refine le_antisymm (Submodule.span_mono fun _ ⟨c, h⟩ ↦ ⟨c.1, h⟩) (Submodule.span_le.mpr ?_)
    rintro _ ⟨c, rfl⟩
    by_cases hc : c = Sum.inl j
    · subst hc
      exact col_inl_mem_span_compl_of_not_hasGeneralizedLeaf hno hij m W seq
    · exact Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
  rw [M_sub.rank_eq_finrank_span_cols, M.rank_eq_finrank_span_cols, hspan_eq]

/-- Specialization of `rank_submatrix_compl_eq_of_not_hasGeneralizedLeaf` to the finite-horizon
observation matrix `ppacObsMatrix G m W i t`. -/
theorem rank_ppacObsMatrix_compl_eq_of_not_hasGeneralizedLeaf (hno : ¬ HasGeneralizedLeaf G)
    {i j : V} (hij : i ≠ j) (m : V → V) (W : Matrix V V ℝ) (t : ℕ) :
    (Matrix.of fun r (c : { c : PPACSourceIdx G m // c ≠ Sum.inl j }) ↦
        ppacObsMatrix G m W i t r c.1).rank =
      (ppacObsMatrix G m W i t).rank := by
  have hr := rank_submatrix_compl_eq_of_not_hasGeneralizedLeaf hno hij m W
    (fun p : { ℓ : V // G.Adj i ℓ } × Fin (t + 1) ↦ (p.1, p.2.1))
  dsimp only at hr
  have hM := ppacObsMatrix_def G m W i t
  have hsub := congrArg (fun A : Matrix (PPACObsRowIdx G m i t) (PPACSourceIdx G m) ℝ ↦
    Matrix.of fun r (c : { c : PPACSourceIdx G m // c ≠ Sum.inl j }) ↦ A r c.1) hM
  exact (congrArg Matrix.rank hsub).trans (hr.trans (congrArg Matrix.rank hM.symm))

end NoGeneralizedLeafRank

/-! ### 4. Cycle and Hamiltonian Graph Privacy -/

section CycleAndHamiltonianPrivacy

private lemma fin_ofNat_add {n : ℕ} [NeZero n] (a b : ℕ) :
    Fin.ofNat n a + Fin.ofNat n b = Fin.ofNat n (a + b) :=
  Fin.ext (by simp [Fin.ofNat, Fin.add_def, Nat.add_mod])

private lemma fin_ne_of_sub_eq_ofNat {n : ℕ} [NeZero n] (hn : 5 ≤ n) {a b : Fin n}
    {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hsub : b - a = Fin.ofNat n k) : a ≠ b := by
  intro hab
  rw [hab, sub_self] at hsub
  have hval := congrArg Fin.val hsub.symm
  simp only [Fin.ofNat, Fin.val_zero, Nat.mod_eq_of_lt (by omega : k < n)] at hval
  omega

private lemma three_le_degree_of_adj_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s a b c : V} (ha : G.Adj s a) (hb : G.Adj s b) (hc : G.Adj s c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ G.degree s := by
  classical
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset s := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> rwa [G.mem_neighborFinset]
  rw [← G.card_neighborFinset_eq_degree, ← show ({a, b, c} : Finset V).card = 3 by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]]
  exact Finset.card_le_card hsub

/-- Any spanning supergraph `H` of `SimpleGraph.cycleGraph n` on `n ≥ 5` vertices has no
generalized leaf. -/
theorem not_hasGeneralizedLeaf_of_cycleGraph_le {n : ℕ} (hn : 5 ≤ n)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (hle : SimpleGraph.cycleGraph n ≤ H) :
    ¬ HasGeneralizedLeaf H := by
  have _ : NeZero n := ⟨by omega⟩
  have h11 : (1 : Fin n) + 1 = 2 := fin_ofNat_add 1 1
  rintro ⟨j, i, hleaf⟩
  obtain ⟨hij, hdeg_adj⟩ := (isGeneralizedLeaf_iff H j i).mp hleaf
  have hadj_succ : ∀ v : Fin n, H.Adj v (v + 1) := fun v ↦
    hle (TauCeti.cycleGraph_adj_add_one (by omega) v)
  have hadj_pred : ∀ v : Fin n, H.Adj v (v - 1) := fun v ↦ by
    have h := (hadj_succ (v - 1)).symm
    rwa [sub_add_cancel] at h
  have hadj_pred2 : H.Adj (j - 1) (j - 2) := by
    have h := hadj_pred (j - 1)
    have heq : j - 1 - 1 = j - 2 := (by abel : j - 1 - 1 = j - (1 + 1)).trans (by rw [h11])
    rwa [heq] at h
  have hne_jjm2 : j ≠ j - 2 := (fin_ne_of_sub_eq_ofNat hn (k := 2) (by omega) (by omega)
    (by change j - (j - 2) = 2; abel)).symm
  have hne_jj2 : j ≠ j + 2 := fin_ne_of_sub_eq_ofNat hn (k := 2) (by omega) (by omega)
    (by change j + 2 - j = 2; abel)
  by_cases hi_succ : i = j + 1
  · subst hi_succ
    have hs_ne : j - 1 ≠ j + 1 := fin_ne_of_sub_eq_ofNat hn (k := 2) (by omega) (by omega)
      ((by abel : (j + 1) - (j - 1) = (1 : Fin n) + 1).trans h11)
    obtain ⟨hdeg_s, his⟩ := hdeg_adj (j - 1) (hadj_pred j) hs_ne
    have hne13 : j ≠ j + 1 := fin_ne_of_sub_eq_ofNat hn (k := 1) (by omega) (by omega)
      (by change j + 1 - j = 1; abel)
    have hne23 : j - 2 ≠ j + 1 := fin_ne_of_sub_eq_ofNat hn (k := 3) (by omega) (by omega)
      ((by abel : (j + 1) - (j - 2) = (1 : Fin n) + 2).trans (fin_ofNat_add 1 2))
    have := three_le_degree_of_adj_three (hadj_pred j).symm hadj_pred2 his.symm hne_jjm2 hne13 hne23
    omega
  · obtain ⟨hdeg_s1, his1⟩ := hdeg_adj (j + 1) (hadj_succ j) (Ne.symm hi_succ)
    have h1_j2 : H.Adj (j + 1) (j + 2) := by
      have h := hadj_succ (j + 1)
      have heq : j + 1 + 1 = j + 2 := (by abel : j + 1 + 1 = j + (1 + 1)).trans (by rw [h11])
      rwa [heq] at h
    have hi_eq_j2 : i = j + 2 := by
      by_contra hi_ne_j2
      have := three_le_degree_of_adj_three (hadj_succ j).symm h1_j2 his1.symm
        hne_jj2 hij.symm (Ne.symm hi_ne_j2)
      omega
    subst hi_eq_j2
    have hs2_ne : j - 1 ≠ j + 2 := fin_ne_of_sub_eq_ofNat hn (k := 3) (by omega) (by omega)
      ((by abel : (j + 2) - (j - 1) = (2 : Fin n) + 1).trans (fin_ofNat_add 2 1))
    obtain ⟨hdeg_s2, his2⟩ := hdeg_adj (j - 1) (hadj_pred j) hs2_ne
    have hne_jm2j2 : j - 2 ≠ j + 2 := fin_ne_of_sub_eq_ofNat hn (k := 4) (by omega) (by omega)
      ((by abel : (j + 2) - (j - 2) = (2 : Fin n) + 2).trans (fin_ofNat_add 2 2))
    have := three_le_degree_of_adj_three (hadj_pred j).symm hadj_pred2 his2.symm
      hne_jjm2 hne_jj2 hne_jm2j2
    omega

/-- Every Hamiltonian simple graph on `5 ≤ Fintype.card V` vertices contains no generalized leaf. -/
theorem not_hasGeneralizedLeaf_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 5 ≤ Fintype.card V)
    (hHam : G.IsHamiltonian) : ¬ HasGeneralizedLeaf G := by
  obtain ⟨f⟩ := (G.isHamiltonian_iff_cycleGraph_isContained (by omega)).mp hHam
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, Fintype.card_fin _⟩)
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e
  let iso : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  rw [hasGeneralizedLeaf_iff_of_iso iso]
  exact not_hasGeneralizedLeaf_of_cycleGraph_le hcard fun u v huv ↦ f.toHom.map_adj huv

/-- For every `n ≥ 5`, `SimpleGraph.cycleGraph n` contains no generalized leaf. -/
theorem not_hasGeneralizedLeaf_cycleGraph {n : ℕ} (hn : 5 ≤ n) :
    ¬ HasGeneralizedLeaf (SimpleGraph.cycleGraph n) := by
  exact not_hasGeneralizedLeaf_of_cycleGraph_le hn le_rfl

/-- Sharpness witness on $C_3$: `SimpleGraph.cycleGraph 3` contains a generalized leaf. -/
theorem hasGeneralizedLeaf_cycleGraph_three : HasGeneralizedLeaf (SimpleGraph.cycleGraph 3) := by
  exact ⟨0, 1, (isGeneralizedLeaf_iff (SimpleGraph.cycleGraph 3) 0 1).mpr (by decide)⟩

/-- Sharpness witness on $C_4$: `SimpleGraph.cycleGraph 4` contains a generalized leaf. -/
theorem hasGeneralizedLeaf_cycleGraph_four : HasGeneralizedLeaf (SimpleGraph.cycleGraph 4) := by
  exact ⟨0, 2, (isGeneralizedLeaf_iff (SimpleGraph.cycleGraph 4) 0 2).mpr (by decide)⟩

end CycleAndHamiltonianPrivacy

end Papers.arxiv_2202_09398
