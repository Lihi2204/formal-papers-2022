module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Achigar, "Abstract entropy and
   expansiveness", arXiv:2203.10394, https://arxiv.org/abs/2203.10394, DOI:
   https://doi.org/10.1016/j.bulsci.2026.103933. Original paper copyright (c) 2027 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Amenable.CoverJoin
public import PaperLib.Dynamics.Topological.Expansivity
public import Papers.arxiv_2203_10394.TopologicalEntropy
public import Papers.arxiv_2203_10394.AbstractShifts

import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Compact

/-!
# Topological Mean Dimension and Topological Expansiveness

Formalization of Mauricio Achigar's *Abstract entropy and expansiveness* (`arXiv:2203.10394`),
Sections 4.2 and 4.3: topological mean dimension
via open-cover dimension, abstract entropy characterization on compact Hausdorff spaces with a
compact non-$T_1$ subadditivity counterexample, logarithmic laws and product inequalities,
bilateral formulas for homeomorphisms, classical and refinement expansiveness, finite-space
rigidity for positively expansive embeddings, topological generator systems, and mean-dimension
bounds for one-sided and two-sided shifts via both generator systems and abstract shifts. All
results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2203_10394`:

- Mean dimension: `mdimCoverH`, `meanDimRel`, `meanDim`,
  `meanDimRel_eq_limsup`, `meanDimRel_eq_limsup_dynSetCover`,
  `not_isEntropyFn_mdimCoverH_finThreeWedge_prod`, `isUnitalEntropyFn_mdimCoverH`,
  `isEntropyFn_mdimCoverH`, `isLowerMorphism_topPullback_mdim`,
  `isEntropyIso_topPullbackHomeo_mdim`, `abstractEntropy_topPullback_mdim_eq`,
  `isFiniteEntropy_mdimCoverH_of_compact`, `mdimCoverH_dynCover_subadditive`, `tendsto_meanDimRel`,
  `meanDimRel_eq_iInf`, `meanDim_iterate`, `meanDim_prodMap_le`, `tendsto_meanDimRel_bilateral`,
  `meanDim_homeomorph_symm`, `meanDim_homeomorph_zpow`.
- Expansiveness:
  `IsStrongGenerator`, `IsPosStrongGenerator`, `IsTopGenerator`, `IsRefinementExpansive`,
  `IsTopPosGenerator`, `IsPosRefinementExpansive`, `IsStrongGenerator.isTopGenerator`,
  `IsPosStrongGenerator.isTopPosGenerator`, `isRefinementExpansive_of_exists_isStrongGenerator`,
  `isPosRefinementExpansive_of_exists_isPosStrongGenerator`,
  `exists_isStrongGenerator_not_isTopGenerator`,
  `isPositivelyExpansive_iff_isPosRefinementExpansive`,
  `isTwoSidedExpansive_iff_isRefinementExpansive`, `topEntropy_eq_rel_of_isTopPosGenerator`,
  `topEntropy_eq_rel_of_isTopGenerator`, `topEntropy_eq_rel_of_isStrongGenerator`,
  `surjective_topPullback_of_isEmbedding`, `finite_of_isPosRefinementExpansive_isEmbedding`,
  `finite_of_isPositivelyExpansive_injective_metric`.
- Generator systems and shifts: `IsTopPosGeneratorSystem`,
  `IsTopGeneratorSystem`, `topEntropy_eq_iSup_of_isTopPosGeneratorSystem`,
  `topEntropy_eq_iSup_of_isTopGeneratorSystem`, `meanDim_eq_iSup_of_isTopPosGeneratorSystem`,
  `meanDim_eq_iSup_of_isTopGeneratorSystem`, `shiftNatGenCovers`, `shiftIntGenCovers`,
  `isTopPosGeneratorSystem_oneSidedShift`, `isTopGeneratorSystem_twoSidedShift`,
  `spaceEntropy_mdimCoverH_le_of_hasCoveringDimLE`, `spaceEntropy_mdimCoverH_le_natCast_iff`,
  `spaceEntropy_mdimCoverH_eq_coveringDim`, `meanDim_oneSidedShift_le_spaceEntropy`,
  `meanDim_twoSidedShift_le_spaceEntropy`, `meanDim_oneSidedShift_le_of_hasCoveringDimLE`,
  `meanDim_twoSidedShift_le_of_hasCoveringDimLE`, `meanDim_oneSidedShift_le_coveringDim`,
  `meanDim_twoSidedShift_le_coveringDim`, `mdimCoverH_openCoverPi_le`,
  `meanDim_oneSidedShift_le_via_abstractShift`, `meanDim_twoSidedShift_le_via_abstractShift`.

## Formalization Notes

1. : subadditivity $D(\alpha \wedge \beta) \le D(\alpha) + D(\beta)$
   cites Lindenstrauss–Weiss (2000), Corollary 2.5 (which requires compact Hausdorff $X$) without
   separation hypotheses. On the compact non-$T_1$ space `FinThreeWedge × FinThreeWedge`,
   `mdimCoverH` fails subadditivity (`not_isEntropyFn_mdimCoverH_finThreeWedge_prod`); adding
   `[CompactSpace X] [T2Space X]` restores the entropy-space property
   (`isUnitalEntropyFn_mdimCoverH`).
2. : the claim that every strong generator $\alpha$ on a compact
   space is a generator cites Keynes–Robertson (1969), Lemma 2.5, where covers are finite. For
   arbitrary open covers in $\mathscr{C}_X$, finiteness of $\alpha$ is necessary: on the compact
   metrizable two-sided shift `ℤ → Bool`, there exists an infinite clopen strong generator that is
   not a generator (`exists_isStrongGenerator_not_isTopGenerator`). The implication holds for
   finite strong generators (`IsStrongGenerator.isTopGenerator`), and existence of any strong
   generator still implies refinement expansiveness
   (`isRefinementExpansive_of_exists_isStrongGenerator`).
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2203_10394

private lemma topPullbackHomeo_coe {X : Type*} [TopologicalSpace X] (e : X ≃ₜ X) :
    (⇑(topPullbackHomeo e) : OpenCoverSpace X → OpenCoverSpace X) = topPullback e e.continuous :=
  funext (topPullbackHomeo_apply e)

private lemma topPullbackHomeo_symm_coe {X : Type*} [TopologicalSpace X] (e : X ≃ₜ X) :
    (⇑(topPullbackHomeo e).symm : OpenCoverSpace X → OpenCoverSpace X) =
      topPullback e.symm e.symm.continuous :=
  funext (topPullbackHomeo_symm_apply e)

/-! ### Section 4.2: Topological Mean Dimension -/

section TopologicalMeanDimension

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Cover-dimension entropy function $h_X(\alpha) = D(\alpha) \in [0, \infty]$ on
`OpenCoverSpace X`. -/
noncomputable def mdimCoverH (α : OpenCoverSpace X) : ℝ≥0∞ :=
  (Dynamics.setCoverDim α.sets).toENNReal
theorem mdimCoverH_def (α : OpenCoverSpace X) :
    mdimCoverH α = (Dynamics.setCoverDim α.sets).toENNReal := by rfl
@[simp] theorem mdimCoverH_empty [IsEmpty X] (α : OpenCoverSpace X) : mdimCoverH α = 0 := by
  rw [mdimCoverH_def, Dynamics.setCoverDim_empty_space, ENat.toENNReal_zero]
@[simp] theorem mdimCoverH_one : mdimCoverH (𝟙ᶜ : OpenCoverSpace X) = 0 := by
  rw [mdimCoverH_def, openCoverSpace_one_sets, Dynamics.setCoverDim_singleton_univ,
    ENat.toENNReal_zero]
theorem mdimCoverH_anti {α β : OpenCoverSpace X} (h : α ≤ β) : mdimCoverH β ≤ mdimCoverH α := by
  rw [mdimCoverH_def, mdimCoverH_def]
  exact ENat.toENNReal_mono (Dynamics.setCoverDim_mono_refinement h)
theorem mdimCoverH_topPullback_le (f : X → Y) (hf : Continuous f) (α : OpenCoverSpace Y) :
    mdimCoverH (topPullback f hf α) ≤ mdimCoverH α := by
  rw [mdimCoverH_def, mdimCoverH_def, topPullback_sets]
  exact ENat.toENNReal_mono (Dynamics.setCoverDim_coverPreimage_le hf α.sets)
theorem mdimCoverH_topPullback_homeo (e : X ≃ₜ Y) (α : OpenCoverSpace Y) :
    mdimCoverH (topPullback e e.continuous α) = mdimCoverH α := by
  refine le_antisymm (mdimCoverH_topPullback_le e e.continuous α) ?_
  have hinv : topPullback e.symm e.symm.continuous (topPullback e e.continuous α) = α := by
    rw [← topPullback_comp]
    exact (topPullback_congr _ continuous_id (funext e.apply_symm_apply) α).trans
      (topPullback_id_apply α)
  conv_lhs => rw [← hinv]
  exact mdimCoverH_topPullback_le e.symm e.symm.continuous _

/-- Mean dimension of $T$ of size $\alpha$, $\mathrm{mdim}(T, \alpha)$. -/
noncomputable def meanDimRel {T : X → X} (hT : Continuous T) (α : OpenCoverSpace X) : ℝ≥0∞ :=
  relEntropy mdimCoverH (topPullback T hT) α
theorem meanDimRel_def {T : X → X} (hT : Continuous T) (α : OpenCoverSpace X) :
    meanDimRel hT α = relEntropy mdimCoverH (topPullback T hT) α := by rfl
/-- Explicit `limsup` formula for `meanDimRel`. -/
theorem meanDimRel_eq_limsup {T : X → X} (hT : Continuous T) (α : OpenCoverSpace X) :
    meanDimRel hT α = Filter.limsup
      (fun n : ℕ ↦
        (Dynamics.setCoverDim (dynCover (topPullback T hT) α 0 (n - 1)).sets).toENNReal /
          (n : ℝ≥0∞)) Filter.atTop := by
  rw [meanDimRel_def, relEntropy_def]; rfl
/-- Bridge from `meanDimRel` to canonical `Dynamics.dynSetCover`. -/
theorem meanDimRel_eq_limsup_dynSetCover {T : X → X} (hT : Continuous T) (α : OpenCoverSpace X) :
    meanDimRel hT α = Filter.limsup
      (fun n : ℕ ↦
        (Dynamics.setCoverDim (Dynamics.dynSetCover T α.sets n)).toENNReal / (n : ℝ≥0∞))
      Filter.atTop := by
  rw [meanDimRel_eq_limsup]
  refine Filter.limsup_congr (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  rw [dynCover_topPullback_sets_eq hT α (n - 1), Nat.sub_add_cancel hn]

/-- Topological mean dimension $\mathrm{mdim}(T) = \sup_\alpha \mathrm{mdim}(T, \alpha)$. -/
noncomputable def meanDim {T : X → X} (hT : Continuous T) : ℝ≥0∞ :=
  ⨆ α : OpenCoverSpace X, meanDimRel hT α
theorem meanDim_def {T : X → X} (hT : Continuous T) :
    meanDim hT = ⨆ α : OpenCoverSpace X, meanDimRel hT α := by rfl
/-- Abstract entropy of `topPullback T hT` with respect to `mdimCoverH` equals `meanDim hT`. -/
theorem abstractEntropy_topPullback_mdim_eq {T : X → X} (hT : Continuous T) :
    abstractEntropy mdimCoverH (topPullback T hT) = meanDim hT := by
  rw [abstractEntropy_def, meanDim_def]; exact iSup_congr fun _ ↦ rfl

/-- Erratum witness for : on the compact non-$T_1$ product space
`FinThreeWedge × FinThreeWedge`, `mdimCoverH` fails subadditivity under cover meets. -/
theorem not_isEntropyFn_mdimCoverH_finThreeWedge_prod :
    ¬ IsEntropyFn (mdimCoverH (X := FinThreeWedge × FinThreeWedge)) := fun h ↦ by
  obtain ⟨hα_cov, hβ_cov, hα_le, hβ_le, hjoin_eq, _⟩ :=
    Dynamics.finThreeWedge_prod_coverJoin_sharpness
  let α : OpenCoverSpace (FinThreeWedge × FinThreeWedge) := ⟨_, hα_cov⟩
  let β : OpenCoverSpace (FinThreeWedge × FinThreeWedge) := ⟨_, hβ_cov⟩
  have h3 : mdimCoverH (α ⊓ᶜ β) = 3 := by
    rw [mdimCoverH_def, openCoverSpace_meet_sets, hjoin_eq]; norm_cast
  have hle1 : mdimCoverH α ≤ 1 := by
    rw [mdimCoverH_def]; exact (ENat.toENNReal_mono hα_le).trans_eq (by norm_cast)
  have hle2 : mdimCoverH β ≤ 1 := by
    rw [mdimCoverH_def]; exact (ENat.toENNReal_mono hβ_le).trans_eq (by norm_cast)
  have hcontra : (3 : ℝ≥0∞) ≤ 2 := calc
    (3 : ℝ≥0∞) = mdimCoverH (α ⊓ᶜ β) := h3.symm
    _ ≤ mdimCoverH α + mdimCoverH β := h.meet_add_le α β
    _ ≤ 1 + 1 := add_le_add hle1 hle2
    _ = 2 := by norm_num
  norm_num at hcontra

/-- On a compact Hausdorff space, `mdimCoverH` is a unital entropy function (repaired
, Lindenstrauss–Weiss Corollary 2.5). -/
theorem isUnitalEntropyFn_mdimCoverH [CompactSpace X] [T2Space X] :
    IsUnitalEntropyFn (mdimCoverH (X := X)) :=
  ⟨⟨fun hαβ ↦ mdimCoverH_anti hαβ, fun α β ↦ by
    rw [mdimCoverH_def, mdimCoverH_def, mdimCoverH_def, openCoverSpace_meet_sets,
      ← ENat.toENNReal_add]
    exact ENat.toENNReal_mono (Dynamics.setCoverDim_coverJoin_le α.sets β.sets)⟩, mdimCoverH_one⟩
instance isEntropyFn_mdimCoverH [CompactSpace X] [T2Space X] :
    IsEntropyFn (mdimCoverH (X := X)) :=
  isUnitalEntropyFn_mdimCoverH.1
/-- Pullback along any continuous map is a lower morphism for `mdimCoverH`. -/
theorem isLowerMorphism_topPullback_mdim (f : X → Y) (hf : Continuous f) :
    IsLowerMorphism mdimCoverH mdimCoverH (topPullback f hf) :=
  let hc := isCoverMorphism_topPullback f hf
  ⟨hc.1, hc.2, fun α ↦ mdimCoverH_topPullback_le f hf α⟩
/-- Pullback along a homeomorphism is an entropy isomorphism for `mdimCoverH`. -/
theorem isEntropyIso_topPullbackHomeo_mdim (e : X ≃ₜ X) :
    IsEntropyIso mdimCoverH mdimCoverH (topPullbackHomeo e) := by
  let hc₁ := isCoverMorphism_topPullback e e.continuous
  let hc₂ := isCoverMorphism_topPullback e.symm e.symm.continuous
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [topPullbackHomeo_coe]; exact hc₁.1
  · intro α β; simp only [topPullbackHomeo_apply]; exact hc₁.2 α β
  · intro α; rw [topPullbackHomeo_apply]; exact mdimCoverH_topPullback_homeo e α
  · rw [topPullbackHomeo_symm_coe]; exact hc₂.1
  · intro α β; simp only [topPullbackHomeo_symm_apply]; exact hc₂.2 α β
  · intro α; rw [topPullbackHomeo_symm_apply]; exact mdimCoverH_topPullback_homeo e.symm α
/-- On any compact space, `mdimCoverH` is finite. -/
theorem isFiniteEntropy_mdimCoverH_of_compact [CompactSpace X] :
    IsFiniteEntropy (mdimCoverH (X := X)) := by
  classical
  intro α
  obtain ⟨b, hb_sub, hb_fin, hb_cov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun U hU ↦ α.isOpen hU) (Set.sUnion_eq_biUnion.symm ▸ α.isSetCover)
  let G : Finset (Set X) := hb_fin.toFinset
  have hG_sub : (G : Set (Set X)) ⊆ α.sets := by simpa [G] using hb_sub
  have hG_cov : Dynamics.IsOpenCover Set.univ (G : Set (Set X)) :=
    Dynamics.isOpenCover_iff.mpr ⟨fun U hU ↦ α.isOpen (hG_sub hU),
      Dynamics.isSetCover_iff.mpr (Set.sUnion_eq_biUnion.symm ▸ by simpa [G] using hb_cov)⟩
  have hle : Dynamics.setCoverDim α.sets ≤ ((Dynamics.coverDim G - 1 : ℕ) : ℕ∞) := by
    rw [← Dynamics.setCoverDim_coe_finset_eq_sub_one hG_cov]
    exact Dynamics.setCoverDim_mono_subset hG_sub
  rw [mdimCoverH_def]
  exact (ENat.toENNReal_mono hle).trans_lt
    (by rw [ENat.toENNReal_coe]; exact ENNReal.natCast_lt_top _)

section MeanDimensionConsequences
variable [CompactSpace X] [T2Space X]

theorem mdimCoverH_dynCover_subadditive {T : X → X} (hT : Continuous T) (α : OpenCoverSpace X)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    mdimCoverH (dynCover (topPullback T hT) α 0 (m + n - 1)) ≤
      mdimCoverH (dynCover (topPullback T hT) α 0 (m - 1)) +
        mdimCoverH (dynCover (topPullback T hT) α 0 (n - 1)) :=
  entropy_dynCover_subadditive (isLowerMorphism_topPullback_mdim T hT).toIsLowerMap α hm hn
theorem tendsto_meanDimRel {T : X → X} (hT : Continuous T) (α : OpenCoverSpace X) :
    Filter.Tendsto
      (fun n : ℕ ↦ mdimCoverH (dynCover (topPullback T hT) α 0 (n - 1)) / (n : ℝ≥0∞))
      Filter.atTop (𝓝 (meanDimRel hT α)) :=
  tendsto_relEntropy_of_isLowerMap (isLowerMorphism_topPullback_mdim T hT).toIsLowerMap α
theorem meanDimRel_eq_iInf {T : X → X} (hT : Continuous T) (α : OpenCoverSpace X) :
    meanDimRel hT α = ⨅ n : {n : ℕ // 1 ≤ n},
      mdimCoverH (dynCover (topPullback T hT) α 0 (n.1 - 1)) / (n.1 : ℝ≥0∞) :=
  relEntropy_eq_iInf_of_isLowerMap (isLowerMorphism_topPullback_mdim T hT).toIsLowerMap α

/-- Logarithmic law $\mathrm{mdim}(T^m) = m \, \mathrm{mdim}(T)$ for $m \in \mathbb{N}$ on a
compact Hausdorff space (Section 4.2; Lindenstrauss–Weiss Proposition 2.7). -/
theorem meanDim_iterate {T : X → X} (hT : Continuous T) (m : ℕ) :
    meanDim (hT.iterate m) = (m : ℝ≥0∞) * meanDim hT := by
  have hfun : topPullback (T^[m]) (hT.iterate m) = (topPullback T hT)^[m] :=
    funext fun α ↦ (topPullback_iterate T hT m α).symm
  rw [← abstractEntropy_topPullback_mdim_eq (hT.iterate m),
    ← abstractEntropy_topPullback_mdim_eq hT, hfun]
  exact abstractEntropy_iterate_of_isMeet_of_isFinite isFiniteEntropy_mdimCoverH_of_compact
    (isLowerMorphism_topPullback_mdim T hT).toIsLowerMap m

theorem mdimCoverH_openCoverProd_le [CompactSpace Y] [T2Space Y]
    (α : OpenCoverSpace X) (β : OpenCoverSpace Y) :
    mdimCoverH (openCoverProd α β) ≤ mdimCoverH α + mdimCoverH β := by
  rw [mdimCoverH_def, mdimCoverH_def, mdimCoverH_def, ← ENat.toENNReal_add, openCoverProd_sets,
    ← Dynamics.coverProd_def]
  exact ENat.toENNReal_mono (Dynamics.setCoverDim_coverProd_le α.sets β.sets)
theorem isLowerMorphism_openCoverProd_mdim [CompactSpace Y] [T2Space Y] :
    IsLowerMorphism (fProdEntropy (· + ·) (mdimCoverH (X := X)) (mdimCoverH (X := Y)))
      mdimCoverH (fun p : BinProdCover (OpenCoverSpace X) (OpenCoverSpace Y) ↦
        openCoverProd p.fst p.snd) :=
  ⟨fun _ _ hpq ↦ openCoverProd_mono hpq.1 hpq.2,
   fun p q ↦ (openCoverProd_meet p.fst q.fst p.snd q.snd) ▸ coverEquiv_rfl,
   fun p ↦ by rw [fProdEntropy_apply]; exact mdimCoverH_openCoverProd_le p.fst p.snd⟩
theorem isLowerConnection_openCoverProd_mdim [CompactSpace Y] [T2Space Y]
    {T : X → X} (hT : Continuous T) {S : Y → Y} (hS : Continuous S) :
    IsLowerConnection (fProdEntropy (· + ·) (mdimCoverH (X := X)) (mdimCoverH (X := Y)))
      mdimCoverH (BinProdCover.map (topPullback T hT) (topPullback S hS))
      (topPullback (Prod.map T S) (hT.prodMap hS))
      (fun p : BinProdCover (OpenCoverSpace X) (OpenCoverSpace Y) ↦
        openCoverProd p.fst p.snd) :=
  ⟨isLowerMorphism_openCoverProd_mdim.toIsLowerMap, fun p ↦ by
    dsimp only; rw [BinProdCover.map_fst, BinProdCover.map_snd]
    exact (topPullback_prodMap_openCoverProd hT hS p.fst p.snd).ge⟩

/-- Product inequality $\mathrm{mdim}(T \times S) \le \mathrm{mdim}(T) + \mathrm{mdim}(S)$ on
compact Hausdorff spaces (Section 4.2; Lindenstrauss–Weiss Proposition 2.8). -/
theorem meanDim_prodMap_le [CompactSpace Y] [T2Space Y] {T : X → X} (hT : Continuous T)
    {S : Y → Y} (hS : Continuous S) :
    meanDim (hT.prodMap hS) ≤ meanDim hT + meanDim hS := by
  rw [← abstractEntropy_topPullback_mdim_eq (hT.prodMap hS),
    ← abstractEntropy_topPullback_mdim_eq hT, ← abstractEntropy_topPullback_mdim_eq hS]
  exact (abstractEntropy_le_of_isLowerConnection isCofinalMap_openCoverProd
    (isLowerConnection_openCoverProd_mdim hT hS) (monotone_topPullback _ _)).trans_eq
    (abstractEntropy_binProdCover_add_map_eq
      (isLowerMorphism_topPullback_mdim T hT).toIsLowerMap
      (isLowerMorphism_topPullback_mdim S hS).toIsLowerMap)

/-- Bilateral convergence formula for the mean dimension of size $\alpha$ of a homeomorphism on a
compact Hausdorff space ( (1)). -/
theorem tendsto_meanDimRel_bilateral (T : X ≃ₜ X) (α : OpenCoverSpace X) :
    Filter.Tendsto
      (fun n : ℕ ↦
        mdimCoverH (zDynCover (topPullbackHomeo T) α (-(n : ℤ)) (n : ℤ)) /
          ((2 * n + 1 : ℕ) : ℝ≥0∞))
      Filter.atTop (𝓝 (meanDimRel T.continuous α)) := by
  rw [meanDimRel_def, ← topPullbackHomeo_coe T]
  exact tendsto_relEntropy_zDynCover (isEntropyIso_topPullbackHomeo_mdim T) α

theorem meanDim_homeomorph_symm (T : X ≃ₜ X) :
    meanDim T.symm.continuous = meanDim T.continuous := by
  rw [← abstractEntropy_topPullback_mdim_eq T.symm.continuous,
    ← abstractEntropy_topPullback_mdim_eq T.continuous,
    ← topPullbackHomeo_symm_coe T, ← topPullbackHomeo_coe T]
  exact (abstractEntropy_symm_eq (isEntropyIso_topPullbackHomeo_mdim T)).symm

/-- Integer logarithmic law $\mathrm{mdim}(T^n) = |n| \, \mathrm{mdim}(T)$ for $n \in \mathbb{Z}$
on a compact Hausdorff space ( (2), with `0 * ⊤ = 0` at $n = 0$). -/
theorem meanDim_homeomorph_zpow (T : X ≃ₜ X) (n : ℤ) :
    meanDim (T ^ n).continuous = (n.natAbs : ℝ≥0∞) * meanDim T.continuous := by
  have hfun : topPullback ⇑(T ^ n) (T ^ n).continuous = ⇑((topPullbackHomeo T) ^ n) :=
    funext fun α ↦ (topPullbackHomeo_zpow T n α).symm
  rw [← abstractEntropy_topPullback_mdim_eq (T ^ n).continuous,
    ← abstractEntropy_topPullback_mdim_eq T.continuous, hfun, ← topPullbackHomeo_coe T]
  exact abstractEntropy_zpow_of_isMeet_of_isFinite isFiniteEntropy_mdimCoverH_of_compact
    (isEntropyIso_topPullbackHomeo_mdim T) n

end MeanDimensionConsequences
end TopologicalMeanDimension

/-! ### Section 4.3: Topological Expansiveness -/

section TopologicalExpansiveness

section ClassicalExpansiveness
variable {X : Type*} [TopologicalSpace X]

/-- Strong generator $\alpha$ for $T : X \simeq_t X$ (,
Keynes–Robertson Definition 2.4): for every bi-sequence $(U_n)_{n \in \mathbb{Z}}$ in $\alpha$,
$\bigcap_{n \in \mathbb{Z}} T^n \overline{U_n}$ has at most one point. -/
def IsStrongGenerator (T : X ≃ₜ X) (α : OpenCoverSpace X) : Prop :=
  ∀ U : ℤ → Set X, (∀ n : ℤ, U n ∈ α.sets) → (⋂ n : ℤ, (T ^ n) '' closure (U n)).Subsingleton
theorem isStrongGenerator_def (T : X ≃ₜ X) (α : OpenCoverSpace X) :
    IsStrongGenerator T α =
      ∀ U : ℤ → Set X, (∀ n : ℤ, U n ∈ α.sets) →
        (⋂ n : ℤ, (T ^ n) '' closure (U n)).Subsingleton := by rfl
@[simp, grind =] theorem isStrongGenerator_iff {T : X ≃ₜ X} {α : OpenCoverSpace X} :
    IsStrongGenerator T α ↔
      ∀ U : ℤ → Set X, (∀ n : ℤ, U n ∈ α.sets) →
        (⋂ n : ℤ, (T ^ n) '' closure (U n)).Subsingleton := Iff.rfl

/-- Positive strong generator $\alpha$ for $T : X \to X$: for every sequence $(U_n)_{n \in
\mathbb{N}}$ in $\alpha$, $\bigcap_{n \in \mathbb{N}} T^{-n} \overline{U_n}$ has at most one
point. -/
def IsPosStrongGenerator (T : X → X) (α : OpenCoverSpace X) : Prop :=
  ∀ U : ℕ → Set X, (∀ n : ℕ, U n ∈ α.sets) → (⋂ n : ℕ, T^[n] ⁻¹' closure (U n)).Subsingleton
theorem isPosStrongGenerator_def (T : X → X) (α : OpenCoverSpace X) :
    IsPosStrongGenerator T α =
      ∀ U : ℕ → Set X, (∀ n : ℕ, U n ∈ α.sets) →
        (⋂ n : ℕ, T^[n] ⁻¹' closure (U n)).Subsingleton := by rfl
@[simp, grind =] theorem isPosStrongGenerator_iff {T : X → X} {α : OpenCoverSpace X} :
    IsPosStrongGenerator T α ↔
      ∀ U : ℕ → Set X, (∀ n : ℕ, U n ∈ α.sets) →
        (⋂ n : ℕ, T^[n] ⁻¹' closure (U n)).Subsingleton := Iff.rfl

/-- Topological two-sided generator for $T : X \simeq_t X$. -/
def IsTopGenerator (T : X ≃ₜ X) (α : OpenCoverSpace X) : Prop :=
  IsGenerator (topPullbackHomeo T) α
theorem isTopGenerator_def (T : X ≃ₜ X) (α : OpenCoverSpace X) :
    IsTopGenerator T α = IsGenerator (topPullbackHomeo T) α := by rfl
@[simp, grind =] theorem isTopGenerator_iff {T : X ≃ₜ X} {α : OpenCoverSpace X} :
    IsTopGenerator T α ↔ IsGenerator (topPullbackHomeo T) α := Iff.rfl

/-- Refinement expansiveness of $T : X \simeq_t X$. -/
def IsRefinementExpansive (T : X ≃ₜ X) : Prop := IsExpansive (topPullbackHomeo T)
theorem isRefinementExpansive_def (T : X ≃ₜ X) :
    IsRefinementExpansive T = IsExpansive (topPullbackHomeo T) := by rfl
theorem isRefinementExpansive_iff {T : X ≃ₜ X} :
    IsRefinementExpansive T ↔ ∃ α : OpenCoverSpace X, IsTopGenerator T α := by
  rw [isRefinementExpansive_def, isExpansive_iff]; rfl

/-- Topological positive generator for $T : X \to X$. -/
def IsTopPosGenerator {T : X → X} (hT : Continuous T) (α : OpenCoverSpace X) : Prop :=
  IsPosGenerator (topPullback T hT) α
theorem isTopPosGenerator_def {T : X → X} (hT : Continuous T) (α : OpenCoverSpace X) :
    IsTopPosGenerator hT α = IsPosGenerator (topPullback T hT) α := by rfl
@[simp, grind =] theorem isTopPosGenerator_iff {T : X → X} {hT : Continuous T}
    {α : OpenCoverSpace X} :
    IsTopPosGenerator hT α ↔ IsPosGenerator (topPullback T hT) α := Iff.rfl

/-- Positive refinement expansiveness of $T : X \to X$. -/
def IsPosRefinementExpansive {T : X → X} (hT : Continuous T) : Prop :=
  IsPosExpansive (topPullback T hT)
theorem isPosRefinementExpansive_def {T : X → X} (hT : Continuous T) :
    IsPosRefinementExpansive hT = IsPosExpansive (topPullback T hT) := by rfl
theorem isPosRefinementExpansive_iff {T : X → X} {hT : Continuous T} :
    IsPosRefinementExpansive hT ↔ ∃ α : OpenCoverSpace X, IsTopPosGenerator hT α := by
  rw [isPosRefinementExpansive_def, isPosExpansive_iff]; rfl

private lemma mem_iterMeet_openCover_iff (f : ℕ → OpenCoverSpace X) (r : ℕ) (E : Set X) :
    E ∈ (iterMeet f 0 r).sets ↔
      ∃ U : ℕ → Set X, (∀ k ≤ r, U k ∈ (f k).sets) ∧ (⋂ k ∈ Finset.range (r + 1), U k) = E := by
  induction r generalizing E with
  | zero =>
    rw [iterMeet_of_le f le_rfl]
    have h0 : ∀ U : ℕ → Set X, (⋂ k ∈ Finset.range 1, U k) = U 0 := fun U ↦ by ext x; simp
    simp only [Nat.le_zero, Nat.zero_add, h0]
    exact ⟨fun hE ↦ ⟨fun _ ↦ E, fun k hk ↦ hk ▸ hE, rfl⟩, fun ⟨U, hU, hEq⟩ ↦ hEq ▸ hU 0 rfl⟩
  | succ r ih =>
    rw [iterMeet_succ_right f (Nat.zero_le r), openCoverSpace_meet_sets, Dynamics.mem_coverJoin_iff]
    constructor
    · rintro ⟨E₁, hE₁, B, hB, rfl⟩
      obtain ⟨U, hU, rfl⟩ := (ih E₁).mp hE₁
      refine ⟨fun k ↦ if k ≤ r then U k else B, fun k hk ↦ ?_, ?_⟩
      · by_cases hkr : k ≤ r
        · simp [hkr, hU k hkr]
        · have hke : k = r + 1 := by omega
          subst hke; simp [hkr, hB]
      · ext x; simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff]
        refine ⟨fun hx ↦ ⟨fun k hk ↦ by simpa [show k ≤ r by omega] using hx k (by omega),
          by simpa [show ¬ r + 1 ≤ r by omega] using hx (r + 1) (by omega)⟩,
          fun ⟨h1, h2⟩ k hk ↦ ?_⟩
        by_cases hkr : k ≤ r
        · simp [hkr, h1 k (by omega)]
        · have hke : k = r + 1 := by omega
          subst hke; simp [hkr, h2]
    · rintro ⟨U, hU, rfl⟩
      refine ⟨⋂ k ∈ Finset.range (r + 1), U k, (ih _).mpr ⟨U, fun k hk ↦ hU k (by omega), rfl⟩,
        U (r + 1), hU (r + 1) le_rfl, ?_⟩
      ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
      exact ⟨fun h ↦ ⟨fun k hk ↦ h k (by omega), h (r + 1) (Nat.lt_succ_self _)⟩,
        fun ⟨h1, h2⟩ k hk ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (h1 k) (fun h ↦ h ▸ h2)⟩

private lemma mem_dynCover_topPullback_iff {T : X → X} (hT : Continuous T)
    (α : OpenCoverSpace X) (m : ℕ) (E : Set X) :
    E ∈ (dynCover (topPullback T hT) α 0 m).sets ↔
      ∃ U : ℕ → Set X, (∀ k ≤ m, U k ∈ α.sets) ∧
        (⋂ k ∈ Finset.range (m + 1), T^[k] ⁻¹' U k) = E := by
  classical
  rw [dynCover_def, mem_iterMeet_openCover_iff]
  constructor
  · rintro ⟨V, hV, rfl⟩
    choose! U hU hUeq using fun k (hk : k ≤ m) ↦ by
      have hk' := hV k hk
      rwa [topPullback_iterate, topPullback_sets, Dynamics.mem_coverPreimage_iff] at hk'
    refine ⟨U, hU, ?_⟩
    ext x; simp only [Set.mem_iInter, Finset.mem_range]
    exact forall₂_congr fun k hk ↦ by rw [hUeq k (by omega)]
  · rintro ⟨U, hU, rfl⟩
    refine ⟨fun k ↦ T^[k] ⁻¹' U k, fun k hk ↦ ?_, rfl⟩
    rw [topPullback_iterate, topPullback_sets, Dynamics.mem_coverPreimage_iff]
    exact ⟨U k, hU k hk, rfl⟩

private lemma mem_zDynCover_topPullbackHomeo_iff (T : X ≃ₜ X)
    (α : OpenCoverSpace X) (m : ℕ) (E : Set X) :
    E ∈ (zDynCover (topPullbackHomeo T) α (-(m : ℤ)) (m : ℤ)).sets ↔
      ∃ U : ℤ → Set X, (∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ m → U k ∈ α.sets) ∧
        (⋂ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (T ^ k) ⁻¹' U k) = E := by
  classical
  rw [zDynCover_def, show ((m : ℤ) - -(m : ℤ)).toNat = 2 * m by omega, mem_iterMeet_openCover_iff]
  constructor
  · rintro ⟨V, hV, rfl⟩
    choose! W hW hWeq using fun k (hk : k ≤ 2 * m) ↦ by
      have hk' := hV k hk
      rwa [topPullbackHomeo_zpow, topPullback_sets, Dynamics.mem_coverPreimage_iff] at hk'
    refine ⟨fun j ↦ W (j + m).toNat, fun j hj1 hj2 ↦ hW _ (by omega), ?_⟩
    ext x; simp only [Set.mem_iInter, Finset.mem_Icc, Finset.mem_range]
    refine ⟨fun hx k hk ↦ ?_, fun hx j ⟨hj1, hj2⟩ ↦ ?_⟩
    · have hxk := hx (-(m : ℤ) + (k : ℤ)) ⟨by omega, by omega⟩
      rw [show (-(m : ℤ) + (k : ℤ) + (m : ℤ)).toNat = k by omega, hWeq k (by omega)] at hxk
      exact hxk
    · have hxk := hx (j + m).toNat (by omega)
      rw [← hWeq _ (by omega), show -(m : ℤ) + ((j + m).toNat : ℤ) = j by omega] at hxk
      exact hxk
  · rintro ⟨U, hU, rfl⟩
    refine ⟨fun k ↦ (T ^ (-(m : ℤ) + (k : ℤ))) ⁻¹' U (-(m : ℤ) + (k : ℤ)), fun k hk ↦ ?_, ?_⟩
    · rw [topPullbackHomeo_zpow, topPullback_sets, Dynamics.mem_coverPreimage_iff]
      exact ⟨U (-(m : ℤ) + (k : ℤ)), hU _ (by omega) (by omega), rfl⟩
    · ext x; simp only [Set.mem_iInter, Finset.mem_Icc, Finset.mem_range]
      refine ⟨fun hx j ⟨hj1, hj2⟩ ↦ ?_, fun hx k hk ↦ hx _ ⟨by omega, by omega⟩⟩
      have hkj : -(m : ℤ) + ((j + m).toNat : ℤ) = j := by omega
      have hxk := hx (j + m).toNat (by omega)
      rwa [hkj] at hxk

private lemma homeomorph_zpow_image_eq_preimage (T : X ≃ₜ X) (n : ℤ) (S : Set X) :
    (T ^ n) '' S = (T ^ (-n)) ⁻¹' S := by
  ext x; simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
    subst hyx; have h : (T ^ (-n)) ((T ^ n) y) = y := by change (T ^ (-n) * T ^ n) y = y; simp
    rwa [h],
    fun hx ↦ ⟨(T ^ (-n)) x, hx, by change (T ^ n * T ^ (-n)) x = x; simp⟩⟩

private lemma exists_finite_subcover_openCover [CompactSpace X] (α : OpenCoverSpace X) :
    ∃ α₀ : OpenCoverSpace X, α₀.sets ⊆ α.sets ∧ α₀.sets.Finite := by
  classical
  obtain ⟨b, hb_sub, hb_fin, hb_cov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun U hU ↦ α.isOpen hU) (Set.sUnion_eq_biUnion.symm ▸ α.isSetCover)
  exact ⟨⟨b, Dynamics.isOpenCover_iff.mpr ⟨fun U hU ↦ α.isOpen (hb_sub hU),
    Dynamics.isSetCover_iff.mpr (Set.sUnion_eq_biUnion.symm ▸ hb_cov)⟩⟩, hb_sub, hb_fin⟩

private lemma exists_finset_inter_refines_of_subsingleton_iInter [CompactSpace X] [Nonempty X]
    {ι : Type*} {I : ℕ → Finset ι} (hI_mono : Monotone I) (hI_cov : ∀ k : ι, ∃ N : ℕ, k ∈ I N)
    {g : ι → X → X} (hg : ∀ k, Continuous (g k)) {α : OpenCoverSpace X} (hfin : α.sets.Finite)
    (hsub : ∀ U : ι → Set X, (∀ k, U k ∈ α.sets) → (⋂ k : ι, g k ⁻¹' closure (U k)).Subsingleton)
    (β : OpenCoverSpace X) :
    ∃ m : ℕ, ∀ U : ι → Set X, (∀ k ∈ I m, U k ∈ α.sets) →
      ∃ V ∈ β.sets, (⋂ k ∈ I m, g k ⁻¹' U k) ⊆ V := by
  classical
  by_contra hnot; push Not at hnot
  choose Uraw hUraw_mem hUraw_bad using hnot
  obtain ⟨U₀, hU₀⟩ := α.sets_nonempty
  let Useq : ℕ → (ι → α.sets) := fun m k ↦
    if hk : k ∈ I m then ⟨Uraw m k, hUraw_mem m k hk⟩ else ⟨U₀, hU₀⟩
  let _ : TopologicalSpace α.sets := ⊥
  have _ : DiscreteTopology α.sets := ⟨rfl⟩
  have _ : Finite α.sets := hfin.to_subtype
  have _ : CompactSpace α.sets := Finite.compactSpace
  obtain ⟨U, -, hUcl⟩ := isCompact_univ.exists_clusterPt
    (f := Filter.map Useq Filter.atTop) (by simp)
  have hfreq : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k ∈ I N, Useq m k = U k := fun N ↦ by
    let S : Set (ι → α.sets) := (I N : Set ι).pi fun k ↦ {U k}
    have hSo : IsOpen S := isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _
    obtain ⟨m, hmN, hmS⟩ := Filter.frequently_atTop.mp
      ((mapClusterPt_iff_frequently.mp hUcl) S (hSo.mem_nhds fun _ _ ↦ rfl)) N
    exact ⟨m, hmN, fun k hk ↦ hmS k hk⟩
  let K : ℕ → Set X := fun N ↦ ⋂ k ∈ I N, g k ⁻¹' closure (U k : Set X)
  have hK_closed : ∀ N : ℕ, IsClosed (K N) := fun N ↦
    isClosed_biInter fun k _ ↦ isClosed_closure.preimage (hg k)
  have hK_bad : ∀ N : ℕ, ∀ V ∈ β.sets, ¬ K N ⊆ V := fun N V hV hKV ↦ by
    obtain ⟨m, hmN, hmU⟩ := hfreq N
    refine hUraw_bad m V hV fun x hx ↦ hKV (Set.mem_iInter₂.mpr fun k hk ↦ ?_)
    have hkm : k ∈ I m := hI_mono hmN hk
    have heq : Uraw m k = (U k : Set X) := by
      simpa [Useq, hkm] using congrArg Subtype.val (hmU k hk)
    exact subset_closure (heq ▸ Set.mem_iInter₂.mp hx k hkm)
  have hKall_sub : (⋂ N : ℕ, K N).Subsingleton := by
    have heq : (⋂ N : ℕ, K N) = ⋂ k : ι, g k ⁻¹' closure (U k : Set X) := by
      ext x; simp only [Set.mem_iInter, K]
      exact ⟨fun hx k ↦ let ⟨N, hN⟩ := hI_cov k; hx N k hN, fun hx _ k _ ↦ hx k⟩
    rw [heq]; exact hsub (fun k ↦ (U k : Set X)) (fun k ↦ (U k).2)
  obtain ⟨V, hV, hKallV⟩ : ∃ V ∈ β.sets, (⋂ N : ℕ, K N) ⊆ V := by
    rcases (⋂ N : ℕ, K N).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · obtain ⟨V, hV⟩ := β.sets_nonempty; exact ⟨V, hV, hemp ▸ Set.empty_subset V⟩
    · obtain ⟨V, hV, hx₀V⟩ := β.mem_sets_exists x₀
      exact ⟨V, hV, fun x hx ↦ (hKall_sub hx hx₀).symm ▸ hx₀V⟩
  let t : ℕ → Set X := fun N ↦ K N ∩ Vᶜ
  have ht_closed : ∀ N : ℕ, IsClosed (t N) := fun N ↦
    (hK_closed N).inter (β.isOpen hV).isClosed_compl
  have ht_ne : ∀ N : ℕ, (t N).Nonempty := fun N ↦ by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hK_bad N V hV fun x hx ↦ by_contra fun hxV ↦ Set.notMem_empty x (hemp ▸ ⟨hx, hxV⟩)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun N ↦ Set.inter_subset_inter_left Vᶜ fun y hy ↦ Set.mem_iInter₂.mpr fun k hk ↦
      Set.mem_iInter₂.mp hy k (hI_mono (Nat.le_succ N) hk))
    ht_ne (ht_closed 0).isCompact ht_closed
  exact (Set.mem_iInter.mp hx 0).2 (hKallV (Set.mem_iInter.mpr fun N ↦ (Set.mem_iInter.mp hx N).1))

/-- Every finite strong generator on a nonempty compact space is a topological generator
(, Keynes–Robertson Lemma 2.5). -/
theorem IsStrongGenerator.isTopGenerator [CompactSpace X] [Nonempty X] {T : X ≃ₜ X}
    {α : OpenCoverSpace X} (hfin : α.sets.Finite) (hα : IsStrongGenerator T α) :
    IsTopGenerator T α := by
  rw [isTopGenerator_iff, isGenerator_iff]; intro β
  have hsub : ∀ U : ℤ → Set X, (∀ k : ℤ, U k ∈ α.sets) →
      (⋂ k : ℤ, (T ^ k) ⁻¹' closure (U k)).Subsingleton := fun U hU ↦ by
    have heq : (⋂ k : ℤ, (T ^ k) ⁻¹' closure (U k)) =
        ⋂ n : ℤ, (T ^ n) '' closure (U (-n)) := by
      ext x; simp only [Set.mem_iInter, homeomorph_zpow_image_eq_preimage]
      exact ⟨fun hx n ↦ hx (-n), fun hx k ↦ by simpa using hx (-k)⟩
    rw [heq]; exact hα (fun n ↦ U (-n)) (fun n ↦ hU (-n))
  obtain ⟨m, hm⟩ := exists_finset_inter_refines_of_subsingleton_iInter
    (I := fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))
    (fun a b hab k hk ↦ Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hk).1; omega, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
    (fun k ↦ ⟨k.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
    (fun k ↦ (T ^ k).continuous) hfin hsub β
  refine ⟨m, fun E hE ↦ ?_⟩
  obtain ⟨U, hU, rfl⟩ := (mem_zDynCover_topPullbackHomeo_iff T α m E).mp hE
  exact hm U fun k hk ↦ hU k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

/-- Every finite positive strong generator on a nonempty compact space is a positive topological
generator. -/
theorem IsPosStrongGenerator.isTopPosGenerator [CompactSpace X] [Nonempty X] {T : X → X}
    (hT : Continuous T) {α : OpenCoverSpace X} (hfin : α.sets.Finite)
    (hα : IsPosStrongGenerator T α) : IsTopPosGenerator hT α := by
  rw [isTopPosGenerator_iff, isPosGenerator_iff]; intro β
  obtain ⟨m, hm⟩ := exists_finset_inter_refines_of_subsingleton_iInter
    (I := fun N : ℕ ↦ Finset.range (N + 1))
    (fun a b hab k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    (fun k ↦ ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩)
    (fun k ↦ hT.iterate k) hfin hα β
  refine ⟨m, fun E hE ↦ ?_⟩
  obtain ⟨U, hU, rfl⟩ := (mem_dynCover_topPullback_iff hT α m E).mp hE
  exact hm U fun k hk ↦ hU k (by have := Finset.mem_range.mp hk; omega)

/-- Existence of any (possibly infinite) strong generator on a compact space implies refinement
expansiveness. -/
theorem isRefinementExpansive_of_exists_isStrongGenerator [CompactSpace X] {T : X ≃ₜ X}
    (h : ∃ α : OpenCoverSpace X, IsStrongGenerator T α) : IsRefinementExpansive T := by
  rcases isEmpty_or_nonempty X with hX | _
  · let α₀ : OpenCoverSpace X :=
      ⟨∅, Dynamics.isOpenCover_iff.mpr ⟨fun _ h ↦ False.elim h, fun x _ ↦ (hX.false x).elim⟩⟩
    refine isRefinementExpansive_iff.mpr
      ⟨α₀, isTopGenerator_iff.mpr (isGenerator_iff.mpr fun _ ↦ ⟨0, fun E hE ↦ ?_⟩)⟩
    obtain ⟨U, hU, _⟩ := (mem_zDynCover_topPullbackHomeo_iff T α₀ 0 E).mp hE
    exact False.elim (hU 0 le_rfl le_rfl)
  · obtain ⟨α, hα⟩ := h; obtain ⟨α₀, hsub, hfin⟩ := exists_finite_subcover_openCover α
    exact isRefinementExpansive_iff.mpr
      ⟨α₀, IsStrongGenerator.isTopGenerator hfin fun U hU ↦ hα U fun n ↦ hsub (hU n)⟩

/-- Existence of any (possibly infinite) positive strong generator on a compact space implies
positive refinement expansiveness. -/
theorem isPosRefinementExpansive_of_exists_isPosStrongGenerator [CompactSpace X] {T : X → X}
    (hT : Continuous T) (h : ∃ α : OpenCoverSpace X, IsPosStrongGenerator T α) :
    IsPosRefinementExpansive hT := by
  rcases isEmpty_or_nonempty X with hX | _
  · let α₀ : OpenCoverSpace X :=
      ⟨∅, Dynamics.isOpenCover_iff.mpr ⟨fun _ h ↦ False.elim h, fun x _ ↦ (hX.false x).elim⟩⟩
    refine isPosRefinementExpansive_iff.mpr
      ⟨α₀, isTopPosGenerator_iff.mpr (isPosGenerator_iff.mpr fun _ ↦ ⟨0, fun E hE ↦ ?_⟩)⟩
    obtain ⟨U, hU, _⟩ := (mem_dynCover_topPullback_iff hT α₀ 0 E).mp hE
    exact False.elim (hU 0 le_rfl)
  · obtain ⟨α, hα⟩ := h; obtain ⟨α₀, hsub, hfin⟩ := exists_finite_subcover_openCover α
    exact isPosRefinementExpansive_iff.mpr
      ⟨α₀, IsPosStrongGenerator.isTopPosGenerator hT hfin fun U hU ↦ hα U fun n ↦ hsub (hU n)⟩

/-- Erratum witness for : on the compact metrizable two-sided shift
`ℤ → Bool`, there exists an infinite clopen strong generator that is not a topological generator. -/
theorem exists_isStrongGenerator_not_isTopGenerator :
    ∃ α : OpenCoverSpace (ℤ → Bool),
      IsStrongGenerator (Dynamics.twoSidedShift Bool) α ∧
        ¬ IsTopGenerator (Dynamics.twoSidedShift Bool) α := by
  let T := Dynamics.twoSidedShift Bool
  let a : ℕ → (ℤ → Bool) := fun k i ↦ decide (i = (k : ℤ) + 1 ∨ i = 3 * (k : ℤ) + 2)
  let b : ℕ → (ℤ → Bool) := fun k i ↦ decide (i = 0 ∨ i = (k : ℤ) + 1 ∨ i = 3 * (k : ℤ) + 3)
  let cyl : (ℤ → Bool) → ℤ → Set (ℤ → Bool) := fun z r ↦
    (Finset.Icc (-r) r : Set ℤ).pi fun i ↦ {z i}
  have hcyl_clopen : ∀ z r, IsClopen (cyl z r) := fun z r ↦ by
    rw [show cyl z r = ⋂ i ∈ Finset.Icc (-r) r, (fun x : ℤ → Bool ↦ x i) ⁻¹' {z i} by
      ext x; simp [cyl]]
    exact isClopen_biInter_finset fun i _ ↦ (isClopen_discrete {z i}).preimage (continuous_apply i)
  let V : ℕ → ℤ → Set (ℤ → Bool) := fun k j ↦
    cyl ((T ^ j) (a k)) (4 * (k : ℤ) + 4) ∪ cyl ((T ^ j) (b k)) (4 * (k : ℤ) + 4)
  let C0 : Set (ℤ → Bool) := (fun x : ℤ → Bool ↦ x 0) ⁻¹' {false}
  let C1 : Set (ℤ → Bool) := (fun x : ℤ → Bool ↦ x 0) ⁻¹' {true}
  have hC0 : IsClopen C0 := (isClopen_discrete {false}).preimage (continuous_apply 0)
  have hC1 : IsClopen C1 := (isClopen_discrete {true}).preimage (continuous_apply 0)
  have hC_cov : Dynamics.IsOpenCover Set.univ ({C0, C1} : Set (Set (ℤ → Bool))) :=
    Dynamics.isOpenCover_iff.mpr
      ⟨fun _ hW ↦ by rcases hW with rfl | rfl <;> [exact hC0.isOpen; exact hC1.isOpen],
       Dynamics.isSetCover_iff.mpr fun x _ ↦ by
         cases hx : x 0
         · exact Set.mem_sUnion.mpr ⟨C0, Or.inl rfl, hx⟩
         · exact Set.mem_sUnion.mpr ⟨C1, Or.inr rfl, hx⟩⟩
  let S : Set (Set (ℤ → Bool)) :=
    {C0, C1} ∪ {W | ∃ k : ℕ, 1 ≤ k ∧ ∃ j : ℤ, -(k : ℤ) ≤ j ∧ j ≤ k ∧ W = V k j}
  have hS_clopen : ∀ W ∈ S, IsClopen W := fun W hW ↦ by
    rcases hW with (rfl | rfl) | ⟨k, _, j, _, _, rfl⟩
    · exact hC0
    · exact hC1
    · exact (hcyl_clopen _ _).union (hcyl_clopen _ _)
  let α : OpenCoverSpace (ℤ → Bool) := ⟨S, Dynamics.isOpenCover_iff.mpr
    ⟨fun W hW ↦ (hS_clopen W hW).isOpen, Dynamics.isSetCover_iff.mpr fun x hx ↦
      let ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp (hC_cov.isSetCover hx)
      Set.mem_sUnion.mpr ⟨W, Or.inl hW, hxW⟩⟩⟩
  refine ⟨α, ?_, ?_⟩
  · intro U hU x hx y hy
    have hmem : ∀ z ∈ ⋂ n : ℤ, (T ^ n) '' closure (U n), ∀ m : ℤ, (T ^ m) z ∈ U (-m) :=
      fun z hz m ↦ by
        have hm := Set.mem_iInter.mp hz (-m)
        rwa [homeomorph_zpow_image_eq_preimage, neg_neg,
          (hS_clopen _ (hU (-m))).isClosed.closure_eq] at hm
    have hV0 : ∀ (p q : ℤ → Bool), (∀ m, (T ^ m) p ∈ U (-m)) → (∀ m, (T ^ m) q ∈ U (-m)) →
        ∀ m : ℤ, p m ≠ q m → ∃ k : ℕ, 1 ≤ k ∧ U (-m) = V k 0 := fun p q hp hq m hpq ↦ by
      have hpm := hp m; have hqm := hq m
      rcases hU (-m) with (hEq | hEq) | ⟨k, hk, j, hj1, hj2, hEq⟩
      · rw [hEq] at hpm hqm
        have h1 : p m = false := by simpa [C0, T, Dynamics.twoSidedShift_zpow_apply] using hpm
        have h2 : q m = false := by simpa [C0, T, Dynamics.twoSidedShift_zpow_apply] using hqm
        exact absurd (h1.trans h2.symm) hpq
      · rw [hEq] at hpm hqm
        have h1 : p m = true := by simpa [C1, T, Dynamics.twoSidedShift_zpow_apply] using hpm
        have h2 : q m = true := by simpa [C1, T, Dynamics.twoSidedShift_zpow_apply] using hqm
        exact absurd (h1.trans h2.symm) hpq
      · rw [hEq] at hpm hqm
        have hj0 : j = 0 := by
          by_contra hjne
          have h0 : ∀ z ∈ V k j, z 0 = false := fun z hz ↦ by
            have h0m : (0 : ℤ) ∈ Finset.Icc (-(4 * (k : ℤ) + 4)) (4 * (k : ℤ) + 4) :=
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            rcases hz with hza | hzb
            · have hz0 := hza 0 h0m
              simp only [Set.mem_singleton_iff, T, Dynamics.twoSidedShift_zpow_apply, zero_add]
                at hz0
              rw [hz0]; simp only [a, decide_eq_false_iff_not]; omega
            · have hz0 := hzb 0 h0m
              simp only [Set.mem_singleton_iff, T, Dynamics.twoSidedShift_zpow_apply, zero_add]
                at hz0
              rw [hz0]; simp only [b, decide_eq_false_iff_not]; omega
          have h1 : p m = false := by simpa [T, Dynamics.twoSidedShift_zpow_apply] using h0 _ hpm
          have h2 : q m = false := by simpa [T, Dynamics.twoSidedShift_zpow_apply] using h0 _ hqm
          exact hpq (h1.trans h2.symm)
        exact ⟨k, hk, hj0 ▸ hEq⟩
    by_contra hne
    obtain ⟨m₀, hm₀⟩ : ∃ m : ℤ, x m ≠ y m := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hxm := hmem x hx; have hym := hmem y hy
    obtain ⟨k, hk, hUm₀⟩ := hV0 x y hxm hym m₀ hm₀
    have hstep : ∀ (p q : ℤ → Bool), (∀ m, (T ^ m) p ∈ U (-m)) → (∀ m, (T ^ m) q ∈ U (-m)) →
        (T ^ m₀) p ∈ cyl ((T ^ (0 : ℤ)) (a k)) (4 * (k : ℤ) + 4) →
        (T ^ m₀) q ∈ cyl ((T ^ (0 : ℤ)) (b k)) (4 * (k : ℤ) + 4) → False :=
      fun p q hp hq hpa hqb ↦ by
        have hp_eq : ∀ i : ℤ, -(4 * (k : ℤ) + 4) ≤ i → i ≤ 4 * (k : ℤ) + 4 →
            p (m₀ + i) = a k i := fun i h1 h2 ↦ by
          simpa [T, Dynamics.twoSidedShift_zpow_apply, add_comm] using
            hpa i (Finset.mem_Icc.mpr ⟨h1, h2⟩)
        have hq_eq : ∀ i : ℤ, -(4 * (k : ℤ) + 4) ≤ i → i ≤ 4 * (k : ℤ) + 4 →
            q (m₀ + i) = b k i := fun i h1 h2 ↦ by
          simpa [T, Dynamics.twoSidedShift_zpow_apply, add_comm] using
            hqb i (Finset.mem_Icc.mpr ⟨h1, h2⟩)
        let m₁ : ℤ := m₀ + (3 * (k : ℤ) + 2)
        have hp1 : p m₁ = true := by rw [hp_eq _ (by omega) (by omega)]; simp [a]
        have hq1 : q m₁ = false := by
          rw [hq_eq _ (by omega) (by omega)]; simp only [b, decide_eq_false_iff_not]; omega
        have hq2 : q (m₁ + 1) = true := by
          rw [show m₁ + 1 = m₀ + (3 * (k : ℤ) + 3) by omega, hq_eq _ (by omega) (by omega)]
          simp [b]
        obtain ⟨k', hk', hEq'⟩ := hV0 p q hp hq m₁ (by rw [hp1, hq1]; decide)
        rcases (hEq' ▸ hq m₁ : (T ^ m₁) q ∈ V k' 0) with hqa | hqb'
        · have h1 := hqa 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          simp only [Set.mem_singleton_iff, T, Dynamics.twoSidedShift_zpow_apply, add_zero,
            add_comm (1 : ℤ) m₁] at h1
          have ha1 : a k' 1 = false := by simp only [a, decide_eq_false_iff_not]; omega
          rw [hq2, ha1] at h1; exact absurd h1 (by decide)
        · have h0 := hqb' 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          simp only [Set.mem_singleton_iff, T, Dynamics.twoSidedShift_zpow_apply, add_zero,
            zero_add] at h0
          have hb0 : b k' 0 = true := by simp [b]
          rw [hq1, hb0] at h0; exact absurd h0 (by decide)
    have h0m : (0 : ℤ) ∈ Finset.Icc (-(4 * (k : ℤ) + 4)) (4 * (k : ℤ) + 4) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rcases (hUm₀ ▸ hxm m₀ : (T ^ m₀) x ∈ V k 0) with hxa | hxb <;>
      rcases (hUm₀ ▸ hym m₀ : (T ^ m₀) y ∈ V k 0) with hya | hyb
    · have h1 : x m₀ = a k 0 := by simpa [T, Dynamics.twoSidedShift_zpow_apply] using hxa 0 h0m
      have h2 : y m₀ = a k 0 := by simpa [T, Dynamics.twoSidedShift_zpow_apply] using hya 0 h0m
      exact hm₀ (h1.trans h2.symm)
    · exact hstep x y hxm hym hxa hyb
    · exact hstep y x hym hxm hya hxb
    · have h1 : x m₀ = b k 0 := by simpa [T, Dynamics.twoSidedShift_zpow_apply] using hxb 0 h0m
      have h2 : y m₀ = b k 0 := by simpa [T, Dynamics.twoSidedShift_zpow_apply] using hyb 0 h0m
      exact hm₀ (h1.trans h2.symm)
  · intro hgen
    obtain ⟨m, hm⟩ := (isGenerator_iff.mp (isTopGenerator_iff.mp hgen)) ⟨{C0, C1}, hC_cov⟩
    let k : ℕ := max m 1
    let E : Set (ℤ → Bool) := ⋂ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (T ^ j) ⁻¹' V k j
    have hE : E ∈ (zDynCover (topPullbackHomeo T) α (-(m : ℤ)) (m : ℤ)).sets :=
      (mem_zDynCover_topPullbackHomeo_iff T α m E).mpr
        ⟨fun j ↦ V k j, fun j hj1 hj2 ↦ Or.inr ⟨k, le_max_right m 1, j, by omega, by omega, rfl⟩,
          rfl⟩
    obtain ⟨W, hW, hEW⟩ := hm E hE
    rcases hW with rfl | rfl
    · have hb0 : b k 0 = false := hEW (Set.mem_iInter₂.mpr fun j _ ↦ Or.inr fun _ _ ↦ rfl)
      have : b k 0 = true := by simp [b]
      exact absurd (this.symm.trans hb0) (by decide)
    · have ha0 : a k 0 = true := hEW (Set.mem_iInter₂.mpr fun j _ ↦ Or.inl fun _ _ ↦ rfl)
      have : a k 0 = false := by simp only [a, decide_eq_false_iff_not]; omega
      exact absurd (this.symm.trans ha0) (by decide)

private lemma exists_finite_ball_openCover {M : Type*} [MetricSpace M] [CompactSpace M]
    {r : ℝ} (hr : 0 < r) :
    ∃ α : OpenCoverSpace M, α.sets.Finite ∧ ∀ U ∈ α.sets, ∃ z : M, U = Metric.ball z r := by
  classical
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ Metric.ball x r)
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  refine ⟨⟨(fun x : M ↦ Metric.ball x r) '' (F : Set M), Dynamics.isOpenCover_iff.mpr
    ⟨fun _ ⟨_, _, hW⟩ ↦ hW ▸ Metric.isOpen_ball, Dynamics.isSetCover_iff.mpr fun x _ ↦
      let ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ x))
      Set.mem_sUnion.mpr ⟨Metric.ball z r, ⟨z, hzF, rfl⟩, hxz⟩⟩⟩,
    F.finite_toSet.image _, fun _ ⟨z, _, hEq⟩ ↦ ⟨z, hEq.symm⟩⟩

private def pairComplOpenCover {M : Type*} [TopologicalSpace M] [T1Space M]
    {x y : M} (hxy : x ≠ y) : OpenCoverSpace M :=
  ⟨{{x}ᶜ, {y}ᶜ}, Dynamics.isOpenCover_iff.mpr
    ⟨fun _ hW ↦ by rcases hW with rfl | rfl <;> exact isClosed_singleton.isOpen_compl,
     Dynamics.isSetCover_iff.mpr fun z _ ↦ by
       by_cases hzx : z = x
       · exact Set.mem_sUnion.mpr ⟨{y}ᶜ, Or.inr rfl, hzx ▸ hxy⟩
       · exact Set.mem_sUnion.mpr ⟨{x}ᶜ, Or.inl rfl, hzx⟩⟩⟩

private lemma not_subset_pairCompl {M : Type*} [TopologicalSpace M] [T1Space M] {x y : M}
    (hxy : x ≠ y) {E W : Set M} (hW : W ∈ (pairComplOpenCover hxy).sets) (hEW : E ⊆ W)
    (hx : x ∈ E) (hy : y ∈ E) : False :=
  hW.elim (fun h ↦ (h ▸ hEW) hx rfl) (fun h ↦ (h ▸ hEW) hy rfl)

private lemma dist_le_of_mem_closure_ball {M : Type*} [MetricSpace M] {z x y : M} {c : ℝ}
    (hc : 0 < c) (hx : x ∈ closure (Metric.ball z (c / 3)))
    (hy : y ∈ closure (Metric.ball z (c / 3))) : dist x y ≤ c :=
  calc dist x y ≤ dist x z + dist y z := dist_triangle_right _ _ _
    _ ≤ c / 3 + c / 3 := add_le_add (Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall
        hx)) (Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hy))
    _ ≤ c := by linarith

private lemma exists_lebesgue_openCover {M : Type*} [MetricSpace M] [CompactSpace M]
    (α : OpenCoverSpace M) : ∃ δ > 0, ∀ x : M, ∃ U : α.sets, Metric.ball x δ ⊆ U := by
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun U : α.sets ↦ α.isOpen U.2)
    (fun x _ ↦ let ⟨U, hU, hxU⟩ := α.mem_sets_exists x; Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩)
  exact ⟨δ, hδ_pos, fun x ↦ hδ x (Set.mem_univ _)⟩

/-- On a compact metric space, positive expansiveness coincides with positive refinement
expansiveness. -/
theorem isPositivelyExpansive_iff_isPosRefinementExpansive {M : Type*} [MetricSpace M]
    [CompactSpace M] {T : M → M} (hT : Continuous T) :
    Dynamics.IsPositivelyExpansive T ↔ IsPosRefinementExpansive hT := by
  classical
  constructor
  · intro hexp
    obtain ⟨c, hc_pos, hexp_c⟩ := Dynamics.isPositivelyExpansive_iff.mp hexp
    rcases isEmpty_or_nonempty M with hM | _
    · exact isPosRefinementExpansive_of_exists_isPosStrongGenerator hT
        ⟨𝟙ᶜ, fun _ _ x _ _ _ ↦ (hM.false x).elim⟩
    · obtain ⟨α, hfin, hballs⟩ := exists_finite_ball_openCover (M := M) (r := c / 3) (by linarith)
      have hstrong : IsPosStrongGenerator T α := fun U hU x hx y hy ↦ hexp_c fun n ↦ by
        obtain ⟨z, hUz⟩ := hballs (U n) (hU n)
        exact dist_le_of_mem_closure_ball hc_pos (hUz ▸ Set.mem_iInter.mp hx n)
          (hUz ▸ Set.mem_iInter.mp hy n)
      exact isPosRefinementExpansive_iff.mpr ⟨α, hstrong.isTopPosGenerator hT hfin⟩
  · intro hexp
    obtain ⟨α, hα⟩ := isPosRefinementExpansive_iff.mp hexp
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_lebesgue_openCover α
    refine Dynamics.isPositivelyExpansive_iff.mpr ⟨δ / 2, by linarith, fun x y hdist ↦ ?_⟩
    by_contra hxy
    obtain ⟨m, hm⟩ := (isPosGenerator_iff.mp (isTopPosGenerator_iff.mp hα)) (pairComplOpenCover hxy)
    choose U hU_ball using fun n : ℕ ↦ hδ (T^[n] x)
    let E : Set M := ⋂ k ∈ Finset.range (m + 1), T^[k] ⁻¹' (U k : Set M)
    obtain ⟨W, hW, hEW⟩ := hm E ((mem_dynCover_topPullback_iff hT α m E).mpr
      ⟨fun k ↦ (U k : Set M), fun k _ ↦ (U k).2, rfl⟩)
    exact not_subset_pairCompl hxy hW hEW
      (Set.mem_iInter₂.mpr fun k _ ↦ hU_ball k (Metric.mem_ball_self hδ_pos))
      (Set.mem_iInter₂.mpr fun k _ ↦ hU_ball k (by
        rw [Metric.mem_ball, dist_comm]; exact (hdist k).trans_lt (by linarith)))

/-- On a compact metric space, two-sided expansiveness coincides with refinement expansiveness. -/
theorem isTwoSidedExpansive_iff_isRefinementExpansive {M : Type*} [MetricSpace M]
    [CompactSpace M] (T : M ≃ₜ M) :
    Dynamics.IsTwoSidedExpansive T ↔ IsRefinementExpansive T := by
  classical
  constructor
  · intro hexp
    obtain ⟨c, hc_pos, hexp_c⟩ := Dynamics.isTwoSidedExpansive_iff.mp hexp
    rcases isEmpty_or_nonempty M with hM | _
    · exact isRefinementExpansive_of_exists_isStrongGenerator
        ⟨𝟙ᶜ, fun _ _ x _ _ _ ↦ (hM.false x).elim⟩
    · obtain ⟨α, hfin, hballs⟩ := exists_finite_ball_openCover (M := M) (r := c / 3) (by linarith)
      have hstrong : IsStrongGenerator T α := fun U hU x hx y hy ↦ hexp_c fun n ↦ by
        obtain ⟨z, hUz⟩ := hballs (U (-n)) (hU (-n))
        have hxn := Set.mem_iInter.mp hx (-n); have hyn := Set.mem_iInter.mp hy (-n)
        rw [homeomorph_zpow_image_eq_preimage, neg_neg] at hxn hyn
        exact dist_le_of_mem_closure_ball hc_pos (hUz ▸ hxn) (hUz ▸ hyn)
      exact isRefinementExpansive_iff.mpr ⟨α, hstrong.isTopGenerator hfin⟩
  · intro hexp
    obtain ⟨α, hα⟩ := isRefinementExpansive_iff.mp hexp
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_lebesgue_openCover α
    refine Dynamics.isTwoSidedExpansive_iff.mpr ⟨δ / 2, by linarith, fun x y hdist ↦ ?_⟩
    by_contra hxy
    obtain ⟨m, hm⟩ := (isGenerator_iff.mp (isTopGenerator_iff.mp hα)) (pairComplOpenCover hxy)
    choose U hU_ball using fun n : ℤ ↦ hδ ((T ^ n) x)
    let E : Set M := ⋂ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (T ^ k) ⁻¹' (U k : Set M)
    obtain ⟨W, hW, hEW⟩ := hm E ((mem_zDynCover_topPullbackHomeo_iff T α m E).mpr
      ⟨fun k ↦ (U k : Set M), fun k _ _ ↦ (U k).2, rfl⟩)
    exact not_subset_pairCompl hxy hW hEW
      (Set.mem_iInter₂.mpr fun k _ ↦ hU_ball k (Metric.mem_ball_self hδ_pos))
      (Set.mem_iInter₂.mpr fun k _ ↦ hU_ball k (by
        rw [Metric.mem_ball, dist_comm]; exact (hdist k).trans_lt (by linarith)))

/-- Topological entropy equals the relative entropy of any positive generator. -/
theorem topEntropy_eq_rel_of_isTopPosGenerator {T : X → X} (hT : Continuous T)
    {α : OpenCoverSpace X} (hα : IsTopPosGenerator hT α) :
    topEntropy hT = topRelEntropy hT α := by
  rw [← abstractEntropy_topPullback_eq hT, topRelEntropy_eq_relEntropy]
  exact abstractEntropy_eq_relEntropy_of_isPosGenerator (isCoverMorphism_topPullback T hT) hα

/-- Topological entropy of a homeomorphism equals the relative entropy of any two-sided generator
(, Keynes–Robertson Theorem 2.6). -/
theorem topEntropy_eq_rel_of_isTopGenerator (T : X ≃ₜ X) {α : OpenCoverSpace X}
    (hα : IsTopGenerator T α) : topEntropy T.continuous = topRelEntropy T.continuous α := by
  rw [← abstractEntropy_topPullback_eq T.continuous, topRelEntropy_eq_relEntropy,
    ← topPullbackHomeo_coe T]
  exact abstractEntropy_eq_relEntropy_of_isGenerator (isEntropyIso_topPullbackHomeo T) hα

/-- Keynes–Robertson Theorem 2.6: on a compact space, any finite strong generator computes
the topological entropy. -/
theorem topEntropy_eq_rel_of_isStrongGenerator [CompactSpace X] (T : X ≃ₜ X)
    {α : OpenCoverSpace X} (hfin : α.sets.Finite) (hα : IsStrongGenerator T α) :
    topEntropy T.continuous = topRelEntropy T.continuous α := by
  rcases isEmpty_or_nonempty X with _ | _
  · rw [topEntropy_empty, topRelEntropy_def]; simp
  · exact topEntropy_eq_rel_of_isTopGenerator T (hα.isTopGenerator hfin)

end ClassicalExpansiveness

/-! #### Positively Expansive Embeddings -/

section PositivelyExpansiveEmbeddings
variable {X : Type*} [TopologicalSpace X]

/-- If $T : X \to X$ is a topological embedding with extension-closed range, then
`topPullback T hT.continuous` is surjective. -/
theorem surjective_topPullback_of_isEmbedding {T : X → X} (hT : Topology.IsEmbedding T)
    (hext : IsExtensionClosed (Set.range T)) :
    Function.Surjective (topPullback T hT.continuous) := by
  intro α
  rcases isEmpty_or_nonempty X with _ | _
  · refine ⟨α, ?_⟩
    ext E; simp only [topPullback_sets, Dynamics.mem_coverPreimage_iff]
    exact ⟨fun ⟨A, hA, _⟩ ↦ by
      rwa [show E = A from (Set.eq_empty_of_isEmpty E).trans (Set.eq_empty_of_isEmpty A).symm],
      fun hE ↦ ⟨E, hE, (Set.eq_empty_of_isEmpty _).trans (Set.eq_empty_of_isEmpty _).symm⟩⟩
  · let e : X ≃ₜ Set.range T := hT.toHomeomorph
    let γ : OpenCoverSpace (Set.range T) := topPullback e.symm e.symm.continuous α
    have hγne : γ.sets.Nonempty := by
      obtain ⟨U, hU⟩ := α.sets_nonempty
      rw [topPullback_sets]; exact ⟨e.symm ⁻¹' U, ⟨U, hU, rfl⟩⟩
    obtain ⟨β, hβ⟩ := (isExtensionClosed_iff.mp hext) γ hγne
    refine ⟨β, ?_⟩
    have hTcomp : T = (Subtype.val : Set.range T → X) ∘ e := rfl
    rw [topPullback_congr hT.continuous (continuous_subtype_val.comp e.continuous) hTcomp β,
      topPullback_comp Subtype.val continuous_subtype_val e e.continuous β,
      ← openCoverTrace_def, hβ, ← topPullback_comp]
    exact (topPullback_congr _ continuous_id (funext e.symm_apply_apply) α).trans
      (topPullback_id_apply α)

/-- Every compact $T_1$ space admitting a positively refinement expansive embedding with
extension-closed range is finite. -/
theorem finite_of_isPosRefinementExpansive_isEmbedding [CompactSpace X] [T1Space X] {T : X → X}
    (hT : Topology.IsEmbedding T) (hexp : IsPosRefinementExpansive hT.continuous)
    (hext : IsExtensionClosed (Set.range T)) : Finite X := by
  classical
  rcases isEmpty_or_nonempty X with _ | _
  · exact inferInstance
  have hcof : IsCofinalMap (topPullback T hT.continuous) := fun α ↦
    let ⟨β, hβ⟩ := surjective_topPullback_of_isEmbedding hT hext α; ⟨β, hβ.le⟩
  obtain ⟨β, -, hcofβ⟩ := exists_antitone_cofinal_orbit_of_isPosExpansive_cofinal
    (isCoverMorphism_topPullback T hT.continuous) hexp hcof
  obtain ⟨b, hb_sub, hb_fin, hb_cov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun U hU ↦ β.isOpen hU) (Set.sUnion_eq_biUnion.symm ▸ β.isSetCover)
  let F : Finset (Set X) := hb_fin.toFinset
  have hF_sub : (F : Set (Set X)) ⊆ β.sets := by simpa [F] using hb_sub
  have hF_cov : ∀ x : X, ∃ U ∈ F, x ∈ U := fun x ↦
    let ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (hb_cov (Set.mem_univ x))
    ⟨U, hb_fin.mem_toFinset.mpr hU, hxU⟩
  by_contra hinf
  have _ : Infinite X := not_finite_iff_infinite.mp hinf
  let k : ℕ := F.card
  let f : Fin (k + 1) → X := fun i ↦ Infinite.natEmbedding X i.1
  have hf_inj : Function.Injective f := fun i j h ↦ Fin.ext ((Infinite.natEmbedding X).injective h)
  let W : Fin (k + 1) → Set X := fun i ↦ (f '' {j : Fin (k + 1) | j ≠ i})ᶜ
  let γ : OpenCoverSpace X := ⟨Set.range W, Dynamics.isOpenCover_iff.mpr
    ⟨fun _ ⟨i, hE⟩ ↦ hE ▸ ((Set.toFinite _).image f).isClosed.isOpen_compl,
     Dynamics.isSetCover_iff.mpr fun x _ ↦ by
       by_cases hx : ∃ i : Fin (k + 1), f i = x
       · obtain ⟨i, rfl⟩ := hx
         exact Set.mem_sUnion.mpr ⟨W i, ⟨i, rfl⟩, fun ⟨j, hji, hfj⟩ ↦ hji (hf_inj hfj)⟩
       · exact Set.mem_sUnion.mpr ⟨W 0, ⟨0, rfl⟩, fun ⟨j, _, hfj⟩ ↦ hx ⟨j, hfj⟩⟩⟩⟩
  obtain ⟨n, hn⟩ := hcofβ γ
  rw [topPullback_iterate] at hn
  choose g hgF hgf using fun i : Fin (k + 1) ↦ hF_cov (T^[n] (f i))
  obtain ⟨i, j, hij, hge⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (k + 1) ↦ (⟨g i, hgF i⟩ : F)) (by simp [k])
  have hgi_eq : g i = g j := congrArg Subtype.val hge
  have hpre_mem : T^[n] ⁻¹' g i ∈ (topPullback (T^[n]) (hT.continuous.iterate n) β).sets := by
    rw [topPullback_sets, Dynamics.mem_coverPreimage_iff]; exact ⟨g i, hF_sub (hgF i), rfl⟩
  obtain ⟨_, ⟨r, rfl⟩, hsub⟩ := hn (T^[n] ⁻¹' g i) hpre_mem
  have hfiW : f i ∈ W r := hsub (hgf i)
  have hfjW : f j ∈ W r := hsub (hgi_eq.symm ▸ hgf j)
  have hir : i = r := by_contra fun hne ↦ hfiW ⟨i, hne, rfl⟩
  have hjr : j = r := by_contra fun hne ↦ hfjW ⟨j, hne, rfl⟩
  exact hij (hir.trans hjr.symm)

/-- Coven–Keane theorem (Remark after ): every compact metric space
admitting a continuous injective positively expansive self-map is finite. -/
theorem finite_of_isPositivelyExpansive_injective_metric {M : Type*} [MetricSpace M]
    [CompactSpace M] {T : M → M} (hT : Continuous T) (hinj : Function.Injective T)
    (hexp : Dynamics.IsPositivelyExpansive T) : Finite M := by
  have hce : Topology.IsClosedEmbedding T := hT.isClosedEmbedding hinj
  exact finite_of_isPosRefinementExpansive_isEmbedding hce.isEmbedding
    ((isPositivelyExpansive_iff_isPosRefinementExpansive hT).mp hexp)
    (IsClosed.isExtensionClosed hce.isClosed_range)

end PositivelyExpansiveEmbeddings

/-! #### Topological Generator Systems and Shifts -/

section TopologicalGeneratorSystemsAndShifts
variable {X : Type*} [TopologicalSpace X]

/-- Topological positive generator system for $T : X \to X$. -/
def IsTopPosGeneratorSystem {T : X → X} (hT : Continuous T) (A : Set (OpenCoverSpace X)) : Prop :=
  IsPosGeneratorSystem (topPullback T hT) A
theorem isTopPosGeneratorSystem_def {T : X → X} (hT : Continuous T) (A : Set (OpenCoverSpace X)) :
    IsTopPosGeneratorSystem hT A = IsPosGeneratorSystem (topPullback T hT) A := by rfl
@[simp, grind =] theorem isTopPosGeneratorSystem_iff {T : X → X} {hT : Continuous T}
    {A : Set (OpenCoverSpace X)} :
    IsTopPosGeneratorSystem hT A ↔ IsPosGeneratorSystem (topPullback T hT) A := Iff.rfl

/-- Topological two-sided generator system for $T : X \simeq_t X$. -/
def IsTopGeneratorSystem (T : X ≃ₜ X) (A : Set (OpenCoverSpace X)) : Prop :=
  IsGeneratorSystem (topPullbackHomeo T) A
theorem isTopGeneratorSystem_def (T : X ≃ₜ X) (A : Set (OpenCoverSpace X)) :
    IsTopGeneratorSystem T A = IsGeneratorSystem (topPullbackHomeo T) A := by rfl
@[simp, grind =] theorem isTopGeneratorSystem_iff {T : X ≃ₜ X} {A : Set (OpenCoverSpace X)} :
    IsTopGeneratorSystem T A ↔ IsGeneratorSystem (topPullbackHomeo T) A := Iff.rfl

/-- Topological entropy equals the supremum of relative entropies over any positive generator
system. -/
theorem topEntropy_eq_iSup_of_isTopPosGeneratorSystem {T : X → X} (hT : Continuous T)
    {A : Set (OpenCoverSpace X)} (hA : IsTopPosGeneratorSystem hT A) :
    topEntropy hT = ⨆ α ∈ A, topRelEntropy hT α := by
  rw [← abstractEntropy_topPullback_eq hT]
  simpa only [topRelEntropy_eq_relEntropy] using
    abstractEntropy_eq_iSup_of_isPosGeneratorSystem (h := topCoverH)
      (isCoverMorphism_topPullback T hT) hA

/-- Topological entropy equals the supremum of relative entropies over any two-sided generator
system. -/
theorem topEntropy_eq_iSup_of_isTopGeneratorSystem (T : X ≃ₜ X)
    {A : Set (OpenCoverSpace X)} (hA : IsTopGeneratorSystem T A) :
    topEntropy T.continuous = ⨆ α ∈ A, topRelEntropy T.continuous α := by
  rw [← abstractEntropy_topPullback_eq T.continuous, ← topPullbackHomeo_coe T,
    abstractEntropy_eq_iSup_of_isGeneratorSystem (h := topCoverH)
      (isEntropyIso_topPullbackHomeo T) hA]
  exact iSup_congr fun α ↦ iSup_congr fun _ ↦ by
    rw [topRelEntropy_eq_relEntropy, topPullbackHomeo_coe T]

/-- Mean dimension equals the supremum of relative mean dimensions over any positive generator
system on a compact Hausdorff space. -/
theorem meanDim_eq_iSup_of_isTopPosGeneratorSystem [CompactSpace X] [T2Space X] {T : X → X}
    (hT : Continuous T) {A : Set (OpenCoverSpace X)} (hA : IsTopPosGeneratorSystem hT A) :
    meanDim hT = ⨆ α ∈ A, meanDimRel hT α := by
  rw [← abstractEntropy_topPullback_mdim_eq hT]
  exact abstractEntropy_eq_iSup_of_isPosGeneratorSystem (h := mdimCoverH)
    (isCoverMorphism_topPullback T hT) hA

/-- Mean dimension equals the supremum of relative mean dimensions over any two-sided generator
system on a compact Hausdorff space. -/
theorem meanDim_eq_iSup_of_isTopGeneratorSystem [CompactSpace X] [T2Space X] (T : X ≃ₜ X)
    {A : Set (OpenCoverSpace X)} (hA : IsTopGeneratorSystem T A) :
    meanDim T.continuous = ⨆ α ∈ A, meanDimRel T.continuous α := by
  rw [← abstractEntropy_topPullback_mdim_eq T.continuous, ← topPullbackHomeo_coe T,
    abstractEntropy_eq_iSup_of_isGeneratorSystem (h := mdimCoverH)
      (isEntropyIso_topPullbackHomeo_mdim T) hA]
  exact iSup_congr fun α ↦ iSup_congr fun _ ↦ by rw [meanDimRel_def, topPullbackHomeo_coe T]

section ShiftGenCoverDefs
variable (X)

/-- Coordinate-`0` pullback open covers $\mathscr{A}_{\mathbb{N}}$ on $X^{\mathbb{N}}$. -/
def shiftNatGenCovers : Set (OpenCoverSpace (ℕ → X)) :=
  Set.range (topPullback (fun x : ℕ → X ↦ x 0) (continuous_apply 0))
theorem shiftNatGenCovers_def :
    shiftNatGenCovers X =
      Set.range (topPullback (fun x : ℕ → X ↦ x 0) (continuous_apply 0)) := by rfl

/-- Coordinate-`0` pullback open covers $\mathscr{A}_{\mathbb{Z}}$ on $X^{\mathbb{Z}}$. -/
def shiftIntGenCovers : Set (OpenCoverSpace (ℤ → X)) :=
  Set.range (topPullback (fun x : ℤ → X ↦ x 0) (continuous_apply 0))
theorem shiftIntGenCovers_def :
    shiftIntGenCovers X =
      Set.range (topPullback (fun x : ℤ → X ↦ x 0) (continuous_apply 0)) := by rfl

end ShiftGenCoverDefs

@[simp, grind =] theorem mem_shiftNatGenCovers {β : OpenCoverSpace (ℕ → X)} :
    β ∈ shiftNatGenCovers X ↔
      ∃ α : OpenCoverSpace X, topPullback (fun x : ℕ → X ↦ x 0) (continuous_apply 0) α = β :=
  Iff.rfl
@[simp, grind =] theorem mem_shiftIntGenCovers {β : OpenCoverSpace (ℤ → X)} :
    β ∈ shiftIntGenCovers X ↔
      ∃ α : OpenCoverSpace X, topPullback (fun x : ℤ → X ↦ x 0) (continuous_apply 0) α = β :=
  Iff.rfl

private lemma topPullback_oneSidedShift_openCoverPi
    (γ : CoprodCover (fun _ : ℕ ↦ OpenCoverSpace X)) :
    topPullback (Dynamics.oneSidedShift (A := X)) Dynamics.continuous_oneSidedShift
        (openCoverPi γ) =
      openCoverPi (natForwardShift γ) := by
  ext W
  simp only [topPullback_sets, openCoverPi_sets, Dynamics.mem_coverPreimage_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
    refine ⟨fun n ↦ match n with | 0 => Set.univ | k + 1 => U k, fun n ↦ ?_, ?_⟩
    · cases n with
      | zero => simp [openCoverSpace_one_sets]
      | succ k => simpa using hU k
    · ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, Dynamics.oneSidedShift_apply]
      exact ⟨fun hx n ↦ by cases n with | zero => trivial | succ k => exact hx k,
        fun hx n ↦ by simpa using hx (n + 1)⟩
  · rintro ⟨V, hV, rfl⟩
    refine ⟨Set.univ.pi (fun n ↦ V (n + 1)),
      ⟨fun n ↦ V (n + 1), fun n ↦ by simpa using hV (n + 1), rfl⟩, ?_⟩
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, Dynamics.oneSidedShift_apply]
    refine ⟨fun hx n ↦ ?_, fun hx n ↦ hx (n + 1)⟩
    cases n with
    | zero =>
      have hV0 : V 0 = Set.univ := by simpa [openCoverSpace_one_sets] using hV 0
      rw [hV0]; trivial
    | succ k => exact hx k

private lemma topPullback_twoSidedShift_openCoverPi
    (γ : CoprodCover (fun _ : ℤ ↦ OpenCoverSpace X)) :
    topPullback ⇑(Dynamics.twoSidedShift X) (Dynamics.twoSidedShift X).continuous
        (openCoverPi γ) =
      openCoverPi (intForwardShift γ) := by
  ext W
  simp only [topPullback_sets, openCoverPi_sets, Dynamics.mem_coverPreimage_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
    refine ⟨fun i ↦ U (i - 1), fun i ↦ by simpa using hU (i - 1), ?_⟩
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, Dynamics.twoSidedShift_apply]
    exact ⟨fun hx i ↦ by simpa [sub_add_cancel] using hx (i - 1),
      fun hx i ↦ by simpa [add_sub_cancel_right] using hx (i + 1)⟩
  · rintro ⟨V, hV, rfl⟩
    refine ⟨Set.univ.pi (fun i ↦ V (i + 1)),
      ⟨fun i ↦ V (i + 1), fun i ↦ by simpa [add_sub_cancel_right] using hV (i + 1), rfl⟩, ?_⟩
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, Dynamics.twoSidedShift_apply]
    exact ⟨fun hx i ↦ by simpa [sub_add_cancel] using hx (i - 1), fun hx i ↦ hx (i + 1)⟩

private lemma openCoverPi_iterMeet {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    (f : ℕ → CoprodCover (fun i : ι ↦ OpenCoverSpace (Y i))) (r : ℕ) :
    openCoverPi (iterMeet f 0 r) = iterMeet (fun k ↦ openCoverPi (f k)) 0 r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iterMeet_succ_right f (Nat.zero_le r), iterMeet_succ_right _ (Nat.zero_le r),
      openCoverPi_meet, ih]

private lemma openCoverPi_dynCover_natForwardShift
    (γ : CoprodCover (fun _ : ℕ ↦ OpenCoverSpace X)) (m : ℕ) :
    openCoverPi (dynCover (natForwardShift (C := OpenCoverSpace X)) γ 0 m) =
      dynCover (topPullback (Dynamics.oneSidedShift (A := X)) Dynamics.continuous_oneSidedShift)
        (openCoverPi γ) 0 m := by
  have hiter : ∀ k : ℕ, openCoverPi ((natForwardShift (C := OpenCoverSpace X))^[k] γ) =
      (topPullback (Dynamics.oneSidedShift (A := X)) Dynamics.continuous_oneSidedShift)^[k]
        (openCoverPi γ) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← topPullback_oneSidedShift_openCoverPi, ih]
  rw [dynCover_def, dynCover_def, openCoverPi_iterMeet]; congr 1; funext k; exact hiter k

private lemma openCoverPi_zDynCover_intForwardShift
    (γ : CoprodCover (fun _ : ℤ ↦ OpenCoverSpace X)) (m : ℕ) :
    openCoverPi (zDynCover (intForwardShift (C := OpenCoverSpace X)) γ (-(m : ℤ)) (m : ℤ)) =
      zDynCover (topPullbackHomeo (Dynamics.twoSidedShift X))
        (openCoverPi γ) (-(m : ℤ)) (m : ℤ) := by
  have hsymm : ∀ δ : CoprodCover (fun _ : ℤ ↦ OpenCoverSpace X),
      openCoverPi (intForwardShift.symm δ) =
        (topPullbackHomeo (Dynamics.twoSidedShift X)).symm (openCoverPi δ) := fun δ ↦ by
    apply (topPullbackHomeo (Dynamics.twoSidedShift X)).injective
    rw [Equiv.apply_symm_apply, topPullbackHomeo_apply, topPullback_twoSidedShift_openCoverPi,
      Equiv.apply_symm_apply]
  have hzpow : ∀ (k : ℤ), openCoverPi (((intForwardShift (C := OpenCoverSpace X)) ^ k) γ) =
      ((topPullbackHomeo (Dynamics.twoSidedShift X)) ^ k) (openCoverPi γ) := fun k ↦ by
    cases k with
    | ofNat n =>
      change openCoverPi ((intForwardShift ^ n) γ) =
        ((topPullbackHomeo (Dynamics.twoSidedShift X)) ^ n) (openCoverPi γ)
      rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ← topPullback_twoSidedShift_openCoverPi, ← topPullbackHomeo_apply, ih]
    | negSucc n =>
      have hc₁ : (⇑((intForwardShift (C := OpenCoverSpace X)) ^ Int.negSucc n)) =
          (⇑(intForwardShift (C := OpenCoverSpace X)).symm)^[n + 1] := by
        rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
      have hc₂ : (⇑((topPullbackHomeo (Dynamics.twoSidedShift X)) ^ Int.negSucc n)) =
          (⇑(topPullbackHomeo (Dynamics.twoSidedShift X)).symm)^[n + 1] := by
        rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
      rw [hc₁, hc₂]
      induction n + 1 with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hsymm, ih]
  rw [zDynCover_def, zDynCover_def, openCoverPi_iterMeet]; congr 1; funext k; exact hzpow _

/-- On a compact space $X$, `shiftNatGenCovers X` is a positive generator system for the
one-sided shift `Dynamics.oneSidedShift`. -/
theorem isTopPosGeneratorSystem_oneSidedShift [CompactSpace X] :
    IsTopPosGeneratorSystem (Dynamics.continuous_oneSidedShift (A := X)) (shiftNatGenCovers X) := by
  rw [isTopPosGeneratorSystem_iff, isPosGeneratorSystem_iff]; intro β
  obtain ⟨γ, hγβ⟩ := isCofinalMap_openCoverPi (X := fun _ : ℕ ↦ X) β
  obtain ⟨δ, hδ, m, hm⟩ :=
    (isPosGeneratorSystem_iff.mp (isPosGeneratorSystem_natForwardShift (C := OpenCoverSpace X))) γ
  obtain ⟨α, rfl⟩ := mem_natShiftGenSet.mp hδ
  refine ⟨topPullback (fun x : ℕ → X ↦ x 0) (continuous_apply 0) α, ⟨α, rfl⟩, m, ?_⟩
  rw [← openCoverPi_single (X := fun _ : ℕ ↦ X) 0 α, ← shiftSingleNat_def,
    ← openCoverPi_dynCover_natForwardShift]
  exact (openCoverPi_mono hm).trans hγβ

/-- On a compact space $X$, `shiftIntGenCovers X` is a two-sided generator system for the
two-sided shift `Dynamics.twoSidedShift X`. -/
theorem isTopGeneratorSystem_twoSidedShift [CompactSpace X] :
    IsTopGeneratorSystem (Dynamics.twoSidedShift X) (shiftIntGenCovers X) := by
  rw [isTopGeneratorSystem_iff, isGeneratorSystem_iff]; intro β
  obtain ⟨γ, hγβ⟩ := isCofinalMap_openCoverPi (X := fun _ : ℤ ↦ X) β
  obtain ⟨δ, hδ, m, hm⟩ :=
    (isGeneratorSystem_iff.mp (isGeneratorSystem_intForwardShift (C := OpenCoverSpace X))) γ
  obtain ⟨α, rfl⟩ := mem_intShiftGenSet.mp hδ
  refine ⟨topPullback (fun x : ℤ → X ↦ x 0) (continuous_apply 0) α, ⟨α, rfl⟩, m, ?_⟩
  rw [← openCoverPi_single (X := fun _ : ℤ ↦ X) 0 α, ← shiftSingleInt_def,
    ← openCoverPi_zDynCover_intForwardShift]
  exact (openCoverPi_mono hm).trans hγβ

/-- On a compact space of covering dimension at most $d$, `spaceEntropy mdimCoverH ≤ d`. -/
theorem spaceEntropy_mdimCoverH_le_of_hasCoveringDimLE [CompactSpace X] {d : ℕ}
    (hdim : HasCoveringDimLE X d) :
    spaceEntropy (mdimCoverH (X := X)) ≤ (d : ℝ≥0∞) :=
  spaceEntropy_le_iff.mpr fun α ↦ by
    rw [mdimCoverH_def]
    exact (ENat.toENNReal_mono (Dynamics.setCoverDim_le_of_hasCoveringDimLE hdim
      α.isOpenCover)).trans_eq (ENat.toENNReal_coe d)

/-- On any compact space, `spaceEntropy (mdimCoverH (X := X)) ≤ d` iff `HasCoveringDimLE X d`. -/
theorem spaceEntropy_mdimCoverH_le_natCast_iff [CompactSpace X] {d : ℕ} :
    spaceEntropy (mdimCoverH (X := X)) ≤ (d : ℝ≥0∞) ↔ HasCoveringDimLE X d := by
  classical
  refine ⟨fun h k U hUo hUcov ↦ ?_, spaceEntropy_mdimCoverH_le_of_hasCoveringDimLE⟩
  let α : OpenCoverSpace X := ⟨Set.range U, Dynamics.isOpenCover_iff.mpr
    ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ hUo i, Dynamics.isSetCover_iff.mpr (by rw [Set.sUnion_range, hUcov])⟩⟩
  have hαd : Dynamics.setCoverDim α.sets ≤ d := ENat.toENNReal_le.mp <| by
    rw [ENat.toENNReal_coe]; exact (le_spaceEntropy mdimCoverH α).trans h
  obtain ⟨D, hDo, hDr, hDord⟩ := Dynamics.setCoverDim_le_natCast_iff.mp hαd
  obtain ⟨b, hb_sub, hb_fin, hb_cov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun W hW ↦ hDo.isOpen hW) (Set.sUnion_eq_biUnion.symm ▸ hDo.isSetCover)
  let G : Finset (Set X) := hb_fin.toFinset
  have hG_sub : (G : Set (Set X)) ⊆ D := by simpa [G] using hb_sub
  have hG_ply : Dynamics.setCoverPly (G : Set (Set X)) ≤ ((d + 1 : ℕ) : ℕ∞) :=
    Dynamics.setCoverOrder_le_iff.mp ((Dynamics.setCoverOrder_mono_subset hG_sub).trans hDord)
  refine exists_open_shrinking_of_refinement (W := fun W : G ↦ (W : Set X))
    (fun W ↦ hDo.isOpen (hG_sub W.2))
    (fun W ↦ let ⟨_, ⟨i, hi⟩, hWA⟩ := hDr W.1 (hG_sub W.2); ⟨i, hi ▸ hWA⟩)
    (Set.eq_univ_iff_forall.mpr fun x ↦
      let ⟨W, hWb, hxW⟩ := Set.mem_iUnion₂.mp (hb_cov (Set.mem_univ x))
      Set.mem_iUnion.mpr ⟨⟨W, hb_fin.mem_toFinset.mpr hWb⟩, hxW⟩)
    (fun x ↦ ?_)
  have himg : Subtype.val '' {W : G | x ∈ (W : Set X)} = {A ∈ (G : Set (Set X)) | x ∈ A} := by
    ext A; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Finset.mem_coe]
    exact ⟨fun ⟨B, hB, hxB, hBA⟩ ↦ hBA ▸ ⟨hB, hxB⟩, fun ⟨hA, hxA⟩ ↦ ⟨A, hA, hxA, rfl⟩⟩
  have henc : ({W : G | x ∈ (W : Set X)}).encard ≤ ((d + 1 : ℕ) : ℕ∞) := by
    rw [← Subtype.val_injective.encard_image, himg]
    exact Dynamics.setCoverPly_le_iff.mp hG_ply x
  rw [← (Set.toFinite _).cast_ncard_eq] at henc; exact_mod_cast henc

/-- On a nonempty compact space, `spaceEntropy mdimCoverH` equals the canonical covering
dimension ( proof remark $\dim(X) = \sup_\alpha D(\alpha)$). -/
theorem spaceEntropy_mdimCoverH_eq_coveringDim [CompactSpace X] [Nonempty X] :
    spaceEntropy (mdimCoverH (X := X)) =
      ((coveringDim X).unbot
        (coveringDim_eq_bot_iff.not.mpr (not_isEmpty_iff.mpr inferInstance))).toENNReal := by
  have hbot : coveringDim X ≠ ⊥ :=
    coveringDim_eq_bot_iff.not.mpr (not_isEmpty_iff.mpr inferInstance)
  set c : ℕ∞ := (coveringDim X).unbot hbot
  have hc : (c : WithBot ℕ∞) = coveringDim X := WithBot.coe_unbot _ hbot
  rcases eq_or_ne c ⊤ with htop | hne
  · rw [htop, ENat.toENNReal_top]
    have hnotfin : ¬ HasFiniteCoveringDim X :=
      coveringDim_eq_top_iff.mp (by rw [← hc, htop]; rfl)
    refine eq_top_iff.mpr (le_of_forall_lt fun r hr ↦ ?_)
    obtain ⟨n, hn⟩ := exists_nat_gt r.toReal
    have hnotle : ¬ spaceEntropy (mdimCoverH (X := X)) ≤ (n : ℝ≥0∞) := fun h ↦
      hnotfin ⟨n, spaceEntropy_mdimCoverH_le_natCast_iff.mp h⟩
    have hrn : r < (n : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hr.ne, ← ENNReal.ofReal_natCast n]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hn)).mpr hn
    exact hrn.trans (lt_of_not_ge hnotle)
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hd, ENat.toENNReal_coe]
    have hdim_eq : coveringDim X = (d : WithBot ℕ∞) := by rw [← hc, ← hd]; rfl
    refine le_antisymm
      (spaceEntropy_mdimCoverH_le_natCast_iff.mpr (coveringDim_le_iff.mp hdim_eq.le)) ?_
    cases d with
    | zero => simp
    | succ m =>
      have hnotle : ¬ HasCoveringDimLE X m := fun h ↦ by
        have h1 : coveringDim X ≤ (m : WithBot ℕ∞) := coveringDim_le_iff.mpr h
        rw [hdim_eq] at h1
        have h2 : (m + 1 : ℕ) ≤ m := by exact_mod_cast h1
        omega
      have hgt : (m : ℝ≥0∞) < spaceEntropy (mdimCoverH (X := X)) :=
        lt_of_not_ge fun h ↦ hnotle (spaceEntropy_mdimCoverH_le_natCast_iff.mp h)
      rw [spaceEntropy_def, lt_iSup_iff] at hgt
      obtain ⟨α, hα⟩ := hgt
      have hα' : (m : ℕ∞) < Dynamics.setCoverDim α.sets := by
        rw [mdimCoverH_def, ← ENat.toENNReal_coe m] at hα; exact ENat.toENNReal_lt.mp hα
      calc ((m + 1 : ℕ) : ℝ≥0∞) = ((m + 1 : ℕ) : ℕ∞).toENNReal := (ENat.toENNReal_coe _).symm
        _ ≤ mdimCoverH α := ENat.toENNReal_mono (Order.add_one_le_of_lt hα')
        _ ≤ spaceEntropy (mdimCoverH (X := X)) := le_spaceEntropy mdimCoverH α

/-- Mean dimension of the one-sided shift is bounded above by `spaceEntropy mdimCoverH`. -/
theorem meanDim_oneSidedShift_le_spaceEntropy [CompactSpace X] [T2Space X] :
    meanDim (Dynamics.continuous_oneSidedShift (A := X)) ≤
      spaceEntropy (mdimCoverH (X := X)) := by
  rw [meanDim_eq_iSup_of_isTopPosGeneratorSystem _ isTopPosGeneratorSystem_oneSidedShift]
  refine iSup₂_le fun β hβ ↦ ?_
  obtain ⟨α, rfl⟩ := mem_shiftNatGenCovers.mp hβ
  calc meanDimRel (Dynamics.continuous_oneSidedShift (A := X))
          (topPullback (fun x : ℕ → X ↦ x 0) (continuous_apply 0) α)
      ≤ mdimCoverH (topPullback (fun x : ℕ → X ↦ x 0) (continuous_apply 0) α) :=
        relEntropy_le_entropy_of_isLowerMap (isLowerMorphism_topPullback_mdim _ _).toIsLowerMap _
    _ ≤ mdimCoverH α := mdimCoverH_topPullback_le _ _ α
    _ ≤ spaceEntropy (mdimCoverH (X := X)) := le_spaceEntropy mdimCoverH α

/-- Mean dimension of the two-sided shift is bounded above by `spaceEntropy mdimCoverH`
(, Lindenstrauss–Weiss Proposition 3.1). -/
theorem meanDim_twoSidedShift_le_spaceEntropy [CompactSpace X] [T2Space X] :
    meanDim (Dynamics.twoSidedShift X).continuous ≤ spaceEntropy (mdimCoverH (X := X)) := by
  rw [meanDim_eq_iSup_of_isTopGeneratorSystem _ isTopGeneratorSystem_twoSidedShift]
  refine iSup₂_le fun β hβ ↦ ?_
  obtain ⟨α, rfl⟩ := mem_shiftIntGenCovers.mp hβ
  calc meanDimRel (Dynamics.twoSidedShift X).continuous
          (topPullback (fun x : ℤ → X ↦ x 0) (continuous_apply 0) α)
      ≤ mdimCoverH (topPullback (fun x : ℤ → X ↦ x 0) (continuous_apply 0) α) :=
        relEntropy_le_entropy_of_isLowerMap (isLowerMorphism_topPullback_mdim _ _).toIsLowerMap _
    _ ≤ mdimCoverH α := mdimCoverH_topPullback_le _ _ α
    _ ≤ spaceEntropy (mdimCoverH (X := X)) := le_spaceEntropy mdimCoverH α

/-- Shift mean-dimension bound under `HasCoveringDimLE X d`. -/
theorem meanDim_oneSidedShift_le_of_hasCoveringDimLE [CompactSpace X] [T2Space X] {d : ℕ}
    (hdim : HasCoveringDimLE X d) :
    meanDim (Dynamics.continuous_oneSidedShift (A := X)) ≤ (d : ℝ≥0∞) :=
  (meanDim_oneSidedShift_le_spaceEntropy (X := X)).trans
    (spaceEntropy_mdimCoverH_le_of_hasCoveringDimLE hdim)
theorem meanDim_twoSidedShift_le_of_hasCoveringDimLE [CompactSpace X] [T2Space X] {d : ℕ}
    (hdim : HasCoveringDimLE X d) :
    meanDim (Dynamics.twoSidedShift X).continuous ≤ (d : ℝ≥0∞) :=
  (meanDim_twoSidedShift_le_spaceEntropy (X := X)).trans
    (spaceEntropy_mdimCoverH_le_of_hasCoveringDimLE hdim)
/-- Shift mean-dimension bound by `coveringDim X`. -/
theorem meanDim_oneSidedShift_le_coveringDim [CompactSpace X] [T2Space X] [Nonempty X] :
    meanDim (Dynamics.continuous_oneSidedShift (A := X)) ≤
      ((coveringDim X).unbot
        (coveringDim_eq_bot_iff.not.mpr (not_isEmpty_iff.mpr inferInstance))).toENNReal :=
  (meanDim_oneSidedShift_le_spaceEntropy (X := X)).trans_eq
    (spaceEntropy_mdimCoverH_eq_coveringDim (X := X))
theorem meanDim_twoSidedShift_le_coveringDim [CompactSpace X] [T2Space X] [Nonempty X] :
    meanDim (Dynamics.twoSidedShift X).continuous ≤
      ((coveringDim X).unbot
        (coveringDim_eq_bot_iff.not.mpr (not_isEmpty_iff.mpr inferInstance))).toENNReal :=
  (meanDim_twoSidedShift_le_spaceEntropy (X := X)).trans_eq
    (spaceEntropy_mdimCoverH_eq_coveringDim (X := X))

/-- Cylinder-cover dimension bound for arbitrary products of compact Hausdorff spaces. -/
theorem mdimCoverH_openCoverPi_le {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    [∀ i, CompactSpace (Y i)] [∀ i, T2Space (Y i)]
    (α : CoprodCover (fun i : ι ↦ OpenCoverSpace (Y i))) :
    mdimCoverH (openCoverPi α) ≤ coprodEntropy (fun i ↦ mdimCoverH (X := Y i)) α := by
  classical
  have haux : ∀ (s : Finset ι) (γ : CoprodCover (fun i : ι ↦ OpenCoverSpace (Y i))),
      (∀ i, γ.val i ≠ 𝟙ᶜ → i ∈ s) →
      mdimCoverH (openCoverPi γ) ≤ ∑ i ∈ s, mdimCoverH (γ.val i) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro γ hγ
      have h1 : γ = 𝟙ᶜ := CoprodCover.ext (funext fun i ↦ by_contra fun hne ↦
        Finset.notMem_empty i (hγ i hne))
      rw [h1, openCoverPi_one, mdimCoverH_one, Finset.sum_empty]
    | insert j s hjs ih =>
      intro γ hγ
      let γ' : CoprodCover (fun i : ι ↦ OpenCoverSpace (Y i)) :=
        ⟨fun i ↦ if i = j then 𝟙ᶜ else γ.val i,
          γ.finite_support.subset fun i hi h1 ↦ hi (by simp [h1])⟩
      have hsplit : γ =
          CoprodCover.single (C := fun i ↦ OpenCoverSpace (Y i)) j (γ.val j) ⊓ᶜ γ' :=
        CoprodCover.ext (funext fun i ↦ by
          rw [CoprodCover.meet_val]
          by_cases hij : i = j
          · subst hij; simp [γ', openCoverSpace_meet_one]
          · simp [γ', hij, CoprodCover.single_val_ne hij, openCoverSpace_one_meet])
      have hγ'_supp : ∀ i, γ'.val i ≠ 𝟙ᶜ → i ∈ s := fun i hi ↦ by
        have hij : i ≠ j := fun h ↦ hi (by simp [γ', h])
        exact (Finset.mem_insert.mp (hγ i (by simpa [γ', hij] using hi))).resolve_left hij
      have hsum : ∑ i ∈ s, mdimCoverH (γ'.val i) = ∑ i ∈ s, mdimCoverH (γ.val i) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [γ', show i ≠ j from fun h ↦ hjs (h ▸ hi)]
      rw [Finset.sum_insert hjs, ← hsum]
      calc mdimCoverH (openCoverPi γ)
          = mdimCoverH (openCoverPi (CoprodCover.single j (γ.val j)) ⊓ᶜ openCoverPi γ') := by
            nth_rw 1 [hsplit]; rw [openCoverPi_meet]
        _ ≤ mdimCoverH (openCoverPi (CoprodCover.single j (γ.val j))) +
              mdimCoverH (openCoverPi γ') := IsEntropyFn.meet_add_le _ _
        _ = mdimCoverH (topPullback (Function.eval j) (continuous_apply j) (γ.val j)) +
              mdimCoverH (openCoverPi γ') := by rw [openCoverPi_single]
        _ ≤ mdimCoverH (γ.val j) + ∑ i ∈ s, mdimCoverH (γ'.val i) :=
            add_le_add (mdimCoverH_topPullback_le _ _ (γ.val j)) (ih γ' hγ'_supp)
  rw [coprodEntropy_eq_finset_sum (fun _ ↦ mdimCoverH_one) α
    (F := α.finite_support.toFinset) fun i hi ↦ α.finite_support.mem_toFinset.mpr hi]
  exact haux α.finite_support.toFinset α fun i hi ↦ α.finite_support.mem_toFinset.mpr hi

/-- Alternative derivation of the one-sided shift mean-dimension bound from
via the cofinal lower connection `openCoverPi` (Remark following ). -/
theorem meanDim_oneSidedShift_le_via_abstractShift [CompactSpace X] [T2Space X] :
    meanDim (Dynamics.continuous_oneSidedShift (A := X)) ≤
      spaceEntropy (mdimCoverH (X := X)) := by
  have hconn : IsLowerConnection (coprodEntropy fun _ : ℕ ↦ mdimCoverH (X := X)) mdimCoverH
      (natForwardShift (C := OpenCoverSpace X))
      (topPullback (Dynamics.oneSidedShift (A := X)) Dynamics.continuous_oneSidedShift)
      (openCoverPi (X := fun _ : ℕ ↦ X)) :=
    ⟨⟨openCoverPi_mono, fun α β ↦ (openCoverPi_meet α β).le, mdimCoverH_openCoverPi_le⟩,
     fun α ↦ (topPullback_oneSidedShift_openCoverPi α).ge⟩
  rw [← abstractEntropy_topPullback_mdim_eq]
  exact (abstractEntropy_le_of_isLowerConnection isCofinalMap_openCoverPi hconn
    (monotone_topPullback _ _)).trans_eq
    (abstractEntropy_natForwardShift_eq (isUnitalEntropyFn_mdimCoverH (X := X)))

/-- Alternative derivation of the two-sided shift mean-dimension bound from
via the cofinal lower connection `openCoverPi` (Remark following ). -/
theorem meanDim_twoSidedShift_le_via_abstractShift [CompactSpace X] [T2Space X] :
    meanDim (Dynamics.twoSidedShift X).continuous ≤ spaceEntropy (mdimCoverH (X := X)) := by
  have hconn : IsLowerConnection (coprodEntropy fun _ : ℤ ↦ mdimCoverH (X := X)) mdimCoverH
      (intForwardShift (C := OpenCoverSpace X))
      (topPullback ⇑(Dynamics.twoSidedShift X) (Dynamics.twoSidedShift X).continuous)
      (openCoverPi (X := fun _ : ℤ ↦ X)) :=
    ⟨⟨openCoverPi_mono, fun α β ↦ (openCoverPi_meet α β).le, mdimCoverH_openCoverPi_le⟩,
     fun α ↦ (topPullback_twoSidedShift_openCoverPi α).ge⟩
  rw [← abstractEntropy_topPullback_mdim_eq]
  exact (abstractEntropy_le_of_isLowerConnection isCofinalMap_openCoverPi hconn
    (monotone_topPullback _ _)).trans_eq
    (abstractEntropy_intForwardShift_eq (isUnitalEntropyFn_mdimCoverH (X := X)))

end TopologicalGeneratorSystemsAndShifts
end TopologicalExpansiveness
end Papers.arxiv_2203_10394
