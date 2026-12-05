module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Khakimov, M. T. Makhammadaliev, U. A.
   Rozikov, "Gibbs measures for HC-model with a countable set of spin values on a Cayley tree",
   arXiv:2205.02025 (v1), https://arxiv.org/abs/2205.02025v1, DOI:
   https://doi.org/10.1007/s11040-023-09453-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02025.GibbsMeasures

import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# Unnormalized Boundary Laws, Two-Site Marginals, and Automorphism / Subgroup Invariance

This module establishes the core structural properties of the infinite-volume Gibbs measures
$\mu_l$ constructed in `Papers.arxiv_2205_02025.GibbsMeasures` for the countable-spin hard-core
model on a Cayley tree $\Gamma^k$ (`Section 2` and `Section 4` of R. M. Khakimov, M. T.
Makhammadaliev, and U. A. Rozikov, *Gibbs measures for HC-model with a countable set of spin
values on a Cayley tree*, `arXiv:2205.02025v1`), proved under standard Lean axioms.

## Main declarations

* `generalBoundaryLawGibbsMeasure`, `generalBoundaryLawGibbsMeasure_def`,
  `instIsProbabilityMeasureGeneralBoundaryLawGibbsMeasure`,
  `generalBoundaryLawGibbsMeasure_eq_of_isNormalized`: extension of `boundaryLawGibbsMeasure` to
  arbitrary (not necessarily `0`-normalized) normalisable boundary laws (`Definition 1(1)–(2)`,
  `(2.5)`).
* `boundaryLawGibbsMeasure_two_site_ratio`, `boundaryLawGibbsMeasure_injective`: exact two-site
  marginal ratio $\mu_l(\sigma(x) = i, \sigma(y) = 0) = l_{xy}(i)\,\mu_l(\sigma(x) = 0, \sigma(y) =
  0)$ on adjacent vertices $\langle x, y \rangle$ and injectivity of $l \mapsto \mu_l$ among
  normalized normalisable boundary laws (`Remark 2(a)`).
* `boundaryLawGibbsMeasure_map_iso`, `IsSubgroupInvariantMeasure`, `isSubgroupInvariantMeasure_def`,
  `isSubgroupInvariantMeasure_boundaryLawGibbsMeasure`,
  `isSubgroupPeriodicBoundaryLaw_of_subgroup_invariant`,
  `isSubgroupInvariantMeasure_iff_isSubgroupPeriodicBoundaryLaw`,
  `isTranslationInvariantBoundaryLaw_of_isSubgroupPeriodicBoundaryLaw_top`,
  `isTranslationInvariantBoundaryLaw_of_subgroupInvariant_top`,
  `isTranslationInvariantBoundaryLaw_iff_subgroupInvariant_top`,
  `isTranslationInvariantBoundaryLaw_of_iso_invariant`: equivariance of $\mu_l$ under graph
  isomorphisms $\Gamma_1 \simeq_g \Gamma_2$, exact equivalence between $\widehat{G}_k$-invariance
  of $\mu_l$ and $\widehat{G}_k$-periodicity of $l$ (`Definition 2`), and translation invariance of
  $G_k$-invariant boundary-law Gibbs measures.

## Source correspondence

* `RKhM-HardCore-grad-English.tex` (`arXiv:2205.02025v1`):
  * `Section 2`, `Definition 1(1)–(2)` & `(2.5)` (`lines 347–370`):
    `generalBoundaryLawGibbsMeasure`, `generalBoundaryLawGibbsMeasure_eq_of_isNormalized`.
  * `Section 2`, `Remark 2(a)` (`lines 374–375`): `boundaryLawGibbsMeasure_two_site_ratio`,
    `boundaryLawGibbsMeasure_injective`.
  * `Section 4`, `Definition 2` (`lines 570–579`): `boundaryLawGibbsMeasure_map_iso`,
    `IsSubgroupInvariantMeasure`, `isSubgroupInvariantMeasure_boundaryLawGibbsMeasure`,
    `isSubgroupPeriodicBoundaryLaw_of_subgroup_invariant`,
    `isSubgroupInvariantMeasure_iff_isSubgroupPeriodicBoundaryLaw`,
    `isTranslationInvariantBoundaryLaw_of_subgroupInvariant_top`,
    `isTranslationInvariantBoundaryLaw_of_iso_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory SimpleGraph Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_02025

/-! ### 1. Unnormalized boundary-law Gibbs measure (`Definition 1(1)–(2)`, `(2.5)`) -/

section UnnormalizedBoundaryLawGibbs

/-- Infinite-volume Gibbs measure $\mu_l$ on `V → ℤ` associated to any normalisable boundary law
`l` (not necessarily normalized at `0`) by rescaling `l'_{xy}(i) = l_{xy}(i) / l_{xy}(0)`
(`Definition 1(1)–(2)`, `(2.5)`). -/
noncomputable def generalBoundaryLawGibbsMeasure {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) : Measure (V → ℤ) :=
  boundaryLawGibbsMeasure hk hΓ hlam (isBoundaryLaw_normalizeBoundaryLaw hBL)
    (isNormalisableBoundaryLaw_normalizeBoundaryLaw hBL hnorm_bl)
    (isNormalizedBoundaryLaw_normalizeBoundaryLaw fun x y hxy ↦ hBL.1 x y hxy 0)

theorem generalBoundaryLawGibbsMeasure_def {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) :
    generalBoundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl =
      boundaryLawGibbsMeasure hk hΓ hlam (isBoundaryLaw_normalizeBoundaryLaw hBL)
        (isNormalisableBoundaryLaw_normalizeBoundaryLaw hBL hnorm_bl)
        (isNormalizedBoundaryLaw_normalizeBoundaryLaw fun x y hxy ↦ hBL.1 x y hxy 0) :=
  rfl

instance instIsProbabilityMeasureGeneralBoundaryLawGibbsMeasure {V : Type*} [DecidableEq V]
    [Nonempty V] {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k)
    (hΓ : IsCayleyTree k Γ) {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) :
    IsProbabilityMeasure (generalBoundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl) :=
  instIsProbabilityMeasureBoundaryLawGibbsMeasure hk hΓ hlam _ _ _

/-- When `l` is already normalized at spin `0`, `generalBoundaryLawGibbsMeasure` coincides with
`boundaryLawGibbsMeasure`. -/
theorem generalBoundaryLawGibbsMeasure_eq_of_isNormalized {V : Type*} [DecidableEq V]
    [Nonempty V] {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k)
    (hΓ : IsCayleyTree k Γ) {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l)
    (hnorm : IsNormalizedBoundaryLaw Γ l) :
    generalBoundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl =
      boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm := by
  refine boundaryLawGibbsMeasure_congr hk hΓ hlam _ _ _ hBL hnorm_bl hnorm fun x y hxy i ↦ ?_
  simp [normalizeBoundaryLaw_def, hnorm x y hxy]

end UnnormalizedBoundaryLawGibbs

/-! ### 2. Two-site marginal ratio and boundary-law injectivity (`Remark 2(a)`) -/

section TwoSiteMarginal

private noncomputable def pairConfig {V : Type*} [DecidableEq V] (x y : V) (a b : ℤ) :
    ({x, y} : Finset V) → ℤ :=
  fun u ↦ if u.1 = x then a else b

private lemma pairConfig_left {V : Type*} [DecidableEq V] (x y : V) (a b : ℤ) :
    pairConfig x y a b ⟨x, by simp⟩ = a := by simp [pairConfig]

private lemma pairConfig_right {V : Type*} [DecidableEq V] {x y : V} (hxy : x ≠ y) (a b : ℤ) :
    pairConfig x y a b ⟨y, by simp⟩ = b := by simp [pairConfig, hxy.symm]

private lemma pairConfig_eq_iff {V : Type*} [DecidableEq V] {x y : V} (hxy : x ≠ y)
    (η : ({x, y} : Finset V) → ℤ) (a b : ℤ) :
    η = pairConfig x y a b ↔ η ⟨x, by simp⟩ = a ∧ η ⟨y, by simp⟩ = b := by
  refine ⟨by rintro rfl; exact ⟨pairConfig_left x y a b, pairConfig_right hxy a b⟩, ?_⟩
  rintro ⟨hx, hy⟩; ext ⟨u, hu⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · simpa [pairConfig] using hx
  · simpa [pairConfig, hxy.symm] using hy

private lemma boundaryLawWeight_pair_formulas {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) {l : V → V → ℤ → ℝ}
    (hBL : IsBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    {x y : V} (hxy : Γ.Adj x y) (i : SpinNonzero) :
    0 < boundaryLawWeight Γ lam l {x, y} (pairConfig x y 0 0) ∧
    boundaryLawWeight Γ lam l {x, y} (pairConfig x y i.1 0) =
      l x y i.1 * boundaryLawWeight Γ lam l {x, y} (pairConfig x y 0 0) := by
  classical
  have hne : x ≠ y := hxy.ne
  have huniv : (Finset.univ : Finset ({x, y} : Finset V)) =
      insert ⟨x, by simp⟩ {⟨y, by simp⟩} := by
    ext ⟨u, hu⟩
    simpa only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq] using hu
  have hnotmem : (⟨x, by simp⟩ : ({x, y} : Finset V)) ∉ ({⟨y, by simp⟩} : Finset _) := by
    simp [hne]
  have hadm_all : ∀ a : ℤ, ∀ u v : ({x, y} : Finset V), Γ.Adj u.1 v.1 →
      hcAdj (pairConfig x y a 0 u) (pairConfig x y a 0 v) := by
    intro a ⟨u, hu⟩ ⟨v, hv⟩ huv
    rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact (Γ.loopless.irrefl _ huv).elim
    · have := Finset.mem_singleton.mp hv'; subst this; simp [pairConfig, hne.symm]
    · have := Finset.mem_singleton.mp hu'; subst this; simp [pairConfig, hne.symm]
    · have h1 := Finset.mem_singleton.mp hu'; have h2 := Finset.mem_singleton.mp hv'
      subst h1; subst h2; exact (Γ.loopless.irrefl _ huv).elim
  have hfilt : ∀ p q : V, (Γ.neighborFinset p).filter (· ∉ ({p, q} : Finset V)) =
      (Γ.neighborFinset p).erase q := fun p q ↦ by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_or,
      Finset.mem_erase, mem_neighborFinset]
    exact ⟨fun ⟨h, _, hq⟩ ↦ ⟨hq, h⟩, fun ⟨hq, h⟩ ↦ ⟨h, fun hwp ↦ Γ.ne_of_adj h hwp.symm, hq⟩⟩
  have hfilt_y : (Γ.neighborFinset y).filter (· ∉ ({x, y} : Finset V)) =
      (Γ.neighborFinset y).erase x := by
    rw [Finset.pair_comm]; exact hfilt y x
  have hweight_a : ∀ a : ℤ,
      boundaryLawWeight Γ lam l {x, y} (pairConfig x y a 0) =
        lam a * lam 0 *
          (∏ w ∈ (Γ.neighborFinset x).erase y, boundaryEdgeFactor l w x a) *
          (∏ w ∈ (Γ.neighborFinset y).erase x, boundaryEdgeFactor l w y 0) := fun a ↦ by
    rw [boundaryLawWeight_def]
    split_ifs with h_adm
    · rw [one_mul, huniv, Finset.prod_insert hnotmem, Finset.prod_singleton,
        Finset.prod_insert hnotmem, Finset.prod_singleton]
      dsimp only
      rw [pairConfig_left, pairConfig_right hne, hfilt x y, hfilt_y]; ring
    · exact (h_adm (hadm_all a)).elim
  have hhc := (isBoundaryLaw_hc_iff Γ hlam hnorm).mp hBL
  have hbd_x0 : (∏ w ∈ (Γ.neighborFinset x).erase y, boundaryEdgeFactor l w x 0) =
      ∏ w ∈ (Γ.neighborFinset x).erase y, (1 + ∑' j : SpinNonzero, l w x j.1) :=
    Finset.prod_congr rfl fun w hw ↦
      boundaryEdgeFactor_zero_spin hnorm ((mem_neighborFinset Γ x w).mp
        (Finset.mem_of_mem_erase hw)).symm ((hhc.2 x y hxy).1 w hw)
  have hbd_xi : (∏ w ∈ (Γ.neighborFinset x).erase y, boundaryEdgeFactor l w x i.1) = 1 :=
    Finset.prod_eq_one fun w hw ↦
      boundaryEdgeFactor_nonzero_spin hnorm ((mem_neighborFinset Γ x w).mp
        (Finset.mem_of_mem_erase hw)).symm i.2
  have hpos_x0 : 0 < ∏ w ∈ (Γ.neighborFinset x).erase y, (1 + ∑' j : SpinNonzero, l w x j.1) :=
    Finset.prod_pos fun w hw ↦ by
      have hnn : 0 ≤ ∑' j : SpinNonzero, l w x j.1 :=
        tsum_nonneg fun j ↦ (hBL.1 w x ((mem_neighborFinset Γ x w).mp
          (Finset.mem_of_mem_erase hw)).symm j.1).le
      linarith
  have hpos_y0 : 0 < ∏ w ∈ (Γ.neighborFinset y).erase x, boundaryEdgeFactor l w y 0 :=
    Finset.prod_pos fun w hw ↦
      boundaryEdgeFactor_pos hBL.1 hnorm ((mem_neighborFinset Γ y w).mp
        (Finset.mem_of_mem_erase hw)).symm ((hhc.2 y x hxy.symm).1 w hw) 0
  refine ⟨?_, ?_⟩
  · rw [hweight_a 0, hbd_x0]
    exact mul_pos (mul_pos (mul_pos (hlam 0) (hlam 0)) hpos_x0) hpos_y0
  · rw [hweight_a i.1, hweight_a 0, hbd_xi, hbd_x0, (hhc.2 x y hxy).2 i, Finset.prod_inv_distrib]
    have hlam0_ne : lam 0 ≠ 0 := (hlam 0).ne'
    have hprod_ne : (∏ w ∈ (Γ.neighborFinset x).erase y,
        (1 + ∑' j : SpinNonzero, l w x j.1)) ≠ 0 := hpos_x0.ne'
    field_simp

private lemma boundaryLawGibbsMeasure_two_site_real_eq {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    {x y : V} (hxy : Γ.Adj x y) :
    ∃ c > 0, ∀ a : ℤ,
      (boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm).real
        {σ : V → ℤ | σ x = a ∧ σ y = 0} =
        c * boundaryLawWeight Γ lam l {x, y} (pairConfig x y a 0) := by
  classical
  let J : Finset V := {x, y}
  let B : Finset V := cayleyBallFinset hΓ.isTree x 1
  have hne : x ≠ y := hxy.ne
  have hdist_xy : Γ.dist x y = 1 := by
    have h1 : Γ.dist x y ≤ 1 := by simpa using SimpleGraph.dist_le (Walk.cons hxy Walk.nil)
    have hpos : 0 < Γ.dist x y := hΓ.isTree.connected.pos_dist_of_ne hne
    omega
  have hJB : J ⊆ B := fun u hu ↦ by
    rw [mem_cayleyBallFinset_iff]
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · simp
    · have := Finset.mem_singleton.mp hu'; subst this; omega
  have hxJ : x ∈ J := by simp [J]
  have hancJ : ∀ u ∈ J, u ≠ x → hΓ.isTree.treeParent x u ∈ J := fun u hu hux ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact (hux rfl).elim
    · have := Finset.mem_singleton.mp hu'; subst this
      have hch : hΓ.isTree.IsChild x x u :=
        hΓ.isTree.isChild_iff_adj_and_dist_eq.mpr ⟨hxy, by simp [hdist_xy]⟩
      rw [hΓ.isTree.isAncestor_treeParent_of_isChild hch]; exact hxJ
  obtain ⟨C, hC_pos, hsum_iff, htsum_eq⟩ :=
    boundaryLawWeight_peel_ancestorClosed hΓ.isTree hk hΓ.2 hlam hBL hnorm x hxJ hJB hancJ
      (cayleyBallFinset_ancestorClosed hΓ.isTree x x 1 (hJB hxJ))
  have hsp_B := summable_and_pos_boundaryLawWeight_ball hk hΓ hlam hBL hnorm_bl hnorm x 1
  have hsum_J : Summable (boundaryLawWeight Γ lam l J) := hsum_iff.mp hsp_B.1
  let ZB := ∑' η : B → ℤ, boundaryLawWeight Γ lam l B η
  have hsup : J.sup (Γ.dist x) = 1 := by
    change ({x, y} : Finset V).sup (Γ.dist x) = 1
    rw [Finset.sup_insert, Finset.sup_singleton, SimpleGraph.dist_self, hdist_xy]; rfl
  refine ⟨C / ZB, div_pos hC_pos hsp_B.2, fun a ↦ ?_⟩
  let η0 : J → ℤ := pairConfig x y a 0
  have hcyl_eq : MeasureTheory.cylinder (α := fun _ : V ↦ ℤ) J ({η0} : Set (J → ℤ)) =
      {σ : V → ℤ | σ x = a ∧ σ y = 0} := by
    ext σ; simp only [MeasureTheory.mem_cylinder, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact pairConfig_eq_iff hne (J.restrict σ) a 0
  have hproj :=
    (isProjectiveLimit_boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm x).measure_cylinder
      J (measurableSet_singleton η0)
  rw [measureReal_def, ← hcyl_eq, hproj, finsetBoundaryLawMeasure_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton η0)]
  let res1 : (cayleyBallFinset hΓ.isTree x (J.sup (Γ.dist x)) → ℤ) → (J → ℤ) :=
    fun η v ↦ η ⟨v.1, (mem_cayleyBallFinset_iff hΓ.isTree x v.1 _).mpr (Finset.le_sup v.2)⟩
  let eB : (cayleyBallFinset hΓ.isTree x (J.sup (Γ.dist x)) → ℤ) ≃ (B → ℤ) :=
    Equiv.piCongrLeft' (fun _ ↦ ℤ) (Equiv.subtypeEquivRight fun v ↦ by simp [B, hsup])
  rw [ballBoundaryLawMeasure_def, ← Measure.tsum_indicator_apply_singleton _ _
    (MeasurableSet.preimage (measurableSet_singleton η0) Measurable.of_discrete)]
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ballBoundaryLawPMF_apply]
  let B' := cayleyBallFinset hΓ.isTree x (J.sup (Γ.dist x))
  have htsum_reidx : (∑' η : B' → ℤ,
      if res1 η = η0 then
        ENNReal.ofReal (boundaryLawWeight Γ lam l B' η /
          ∑' η' : B' → ℤ, boundaryLawWeight Γ lam l B' η')
      else 0) =
    ∑' η : B → ℤ, ENNReal.ofReal ((if (fun v : J ↦ η ⟨v.1, hJB v.2⟩) = η0 then
      boundaryLawWeight Γ lam l B η else 0) / ZB) := by
    rw [← eB.symm.tsum_eq]
    refine tsum_congr fun η ↦ ?_
    have hw_eq : ∀ η' : B → ℤ, boundaryLawWeight Γ lam l B' (eB.symm η') =
        boundaryLawWeight Γ lam l B η' := by
      have haux : ∀ (m : ℕ) (hm : m = 1) (η' : B → ℤ),
          boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x m)
            ((Equiv.piCongrLeft' (fun _ ↦ ℤ)
              (Equiv.subtypeEquivRight fun v ↦ by simp [B, hm])).symm η') =
            boundaryLawWeight Γ lam l B η' := by
        rintro m rfl η'
        rfl
      exact haux _ hsup
    have hdenom : (∑' η' : B' → ℤ, boundaryLawWeight Γ lam l B' η') = ZB := by
      rw [← eB.symm.tsum_eq]; exact tsum_congr hw_eq
    have hres_eq : res1 (eB.symm η) = (fun v : J ↦ η ⟨v.1, hJB v.2⟩) := by
      funext v; rfl
    rw [hdenom, hw_eq η, hres_eq]; split_ifs <;> simp
  rw [htsum_reidx]
  have hnn : ∀ η : B → ℤ, 0 ≤ (if (fun v : J ↦ η ⟨v.1, hJB v.2⟩) = η0 then
      boundaryLawWeight Γ lam l B η else 0) / ZB := fun η ↦
    div_nonneg (by split_ifs; exacts [boundaryLawWeight_nonneg Γ hlam hBL.1 B η, le_rfl]) hsp_B.2.le
  have hsumm_num : Summable (fun η : B → ℤ ↦
      if (fun v : J ↦ η ⟨v.1, hJB v.2⟩) = η0 then boundaryLawWeight Γ lam l B η else 0) :=
    hsp_B.1.of_nonneg_of_le
      (fun η ↦ by split_ifs; exacts [boundaryLawWeight_nonneg Γ hlam hBL.1 B η, le_rfl])
      (fun η ↦ by split_ifs; exacts [le_rfl, boundaryLawWeight_nonneg Γ hlam hBL.1 B η])
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hsumm_num.div_const ZB),
    ENNReal.toReal_ofReal (tsum_nonneg hnn), tsum_div_const,
    htsum_eq (fun η' : J → ℤ ↦ η' = η0) hsum_J, tsum_eq_single η0 (fun η' hη' ↦ by simp [hη'])]
  simp only [ite_true, J, η0]; ring

/-- Exact two-site marginal ratio on adjacent vertices $\langle x, y \rangle$ (`Remark 2(a)`):
$\mu_l(\sigma(x) = 0, \sigma(y) = 0) > 0$ and
$\mu_l(\sigma(x) = i, \sigma(y) = 0) = l_{xy}(i)\,\mu_l(\sigma(x) = 0, \sigma(y) = 0)$ for all
$i \in \mathbb{Z}_0$. -/
theorem boundaryLawGibbsMeasure_two_site_ratio {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    {x y : V} (hxy : Γ.Adj x y) (i : SpinNonzero) :
    let μ := boundaryLawGibbsMeasure hk hΓ hlam hBL hnorm_bl hnorm
    0 < μ.real {σ : V → ℤ | σ x = 0 ∧ σ y = 0} ∧
    μ.real {σ : V → ℤ | σ x = i.1 ∧ σ y = 0} =
      l x y i.1 * μ.real {σ : V → ℤ | σ x = 0 ∧ σ y = 0} := by
  dsimp only
  obtain ⟨c, hc_pos, hreal⟩ :=
    boundaryLawGibbsMeasure_two_site_real_eq hk hΓ hlam hBL hnorm_bl hnorm hxy
  obtain ⟨hw0, hwi⟩ := boundaryLawWeight_pair_formulas Γ hlam hBL hnorm hxy i
  exact ⟨by rw [hreal 0]; exact mul_pos hc_pos hw0, by rw [hreal i.1, hreal 0, hwi]; ring⟩

/-- Injectivity of the map $l \mapsto \mu_l$ on normalized normalisable boundary laws
(`Remark 2(a)`): if $\mu_{l_1} = \mu_{l_2}$, then $l_1(x, y, i) = l_2(x, y, i)$ for every
oriented edge $\langle x, y \rangle$ and every $i \in \mathbb{Z}$. -/
theorem boundaryLawGibbsMeasure_injective {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l₁ l₂ : V → V → ℤ → ℝ}
    (hBL₁ : IsBoundaryLaw Γ lam l₁) (hnorm_bl₁ : IsNormalisableBoundaryLaw Γ lam l₁)
    (hnorm₁ : IsNormalizedBoundaryLaw Γ l₁)
    (hBL₂ : IsBoundaryLaw Γ lam l₂) (hnorm_bl₂ : IsNormalisableBoundaryLaw Γ lam l₂)
    (hnorm₂ : IsNormalizedBoundaryLaw Γ l₂)
    (hμ : boundaryLawGibbsMeasure hk hΓ hlam hBL₁ hnorm_bl₁ hnorm₁ =
      boundaryLawGibbsMeasure hk hΓ hlam hBL₂ hnorm_bl₂ hnorm₂) :
    ∀ x y : V, Γ.Adj x y → ∀ i : ℤ, l₁ x y i = l₂ x y i := by
  intro x y hxy i
  by_cases hi : i = 0
  · subst hi; rw [hnorm₁ x y hxy, hnorm₂ x y hxy]
  · obtain ⟨h0_pos, hr₁⟩ :=
      boundaryLawGibbsMeasure_two_site_ratio hk hΓ hlam hBL₁ hnorm_bl₁ hnorm₁ hxy ⟨i, hi⟩
    obtain ⟨_, hr₂⟩ :=
      boundaryLawGibbsMeasure_two_site_ratio hk hΓ hlam hBL₂ hnorm_bl₂ hnorm₂ hxy ⟨i, hi⟩
    rw [hμ] at h0_pos hr₁
    exact mul_right_cancel₀ h0_pos.ne' (hr₁.symm.trans hr₂)

end TwoSiteMarginal

/-! ### 3. Graph-automorphism equivariance and subgroup invariance (`Definition 2`) -/

section AutomorphismAndSubgroupInvariance

private lemma iso_dist_eq {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (φ : Γ₁ ≃g Γ₂) (x y : V₁) : Γ₂.dist (φ x) (φ y) = Γ₁.dist x y := by
  by_cases hreach : Γ₁.Reachable x y
  · have hreach2 : Γ₂.Reachable (φ x) (φ y) := hreach.map φ.toHom
    have h2 : Γ₁.dist (φ.symm (φ x)) (φ.symm (φ y)) ≤ Γ₂.dist (φ x) (φ y) :=
      SimpleGraph.Hom.dist_le φ.symm.toHom hreach2
    simp only [RelIso.symm_apply_apply] at h2
    exact le_antisymm (SimpleGraph.Hom.dist_le φ.toHom hreach) h2
  · have hnot2 : ¬ Γ₂.Reachable (φ x) (φ y) := fun h ↦ by
      have h' : Γ₁.Reachable (φ.symm (φ x)) (φ.symm (φ y)) := h.map φ.symm.toHom
      simp only [RelIso.symm_apply_apply] at h'
      exact hreach h'
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hreach,
      SimpleGraph.dist_eq_zero_of_not_reachable hnot2]

private lemma iso_mem_neighborFinset_iff {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} [Γ₁.LocallyFinite]
    {Γ₂ : SimpleGraph V₂} [Γ₂.LocallyFinite] (φ : Γ₁ ≃g Γ₂) (u w : V₁) :
    φ w ∈ Γ₂.neighborFinset (φ u) ↔ w ∈ Γ₁.neighborFinset u := by
  rw [mem_neighborFinset, mem_neighborFinset]; exact φ.map_rel_iff

/-- Equivariance of `boundaryLawGibbsMeasure` under graph isomorphisms
$\varphi : \Gamma_1 \simeq_g \Gamma_2$: if $l_2(\varphi(x), \varphi(y), i) = l_1(x, y, i)$ for
all edges $\langle x, y \rangle$, then $(\varphi_* \mu_{l_1}) = \mu_{l_2}$ (`Definition 2`). -/
theorem boundaryLawGibbsMeasure_map_iso {V₁ V₂ : Type*} [DecidableEq V₁] [Nonempty V₁]
    {Γ₁ : SimpleGraph V₁} [Γ₁.LocallyFinite] [DecidableEq V₂] [Nonempty V₂]
    {Γ₂ : SimpleGraph V₂} [Γ₂.LocallyFinite] {k : ℕ} (hk : 1 ≤ k)
    (hΓ₁ : IsCayleyTree k Γ₁) (hΓ₂ : IsCayleyTree k Γ₂)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l₁ : V₁ → V₁ → ℤ → ℝ} (hBL₁ : IsBoundaryLaw Γ₁ lam l₁)
    (hnorm_bl₁ : IsNormalisableBoundaryLaw Γ₁ lam l₁) (hnorm₁ : IsNormalizedBoundaryLaw Γ₁ l₁)
    {l₂ : V₂ → V₂ → ℤ → ℝ} (hBL₂ : IsBoundaryLaw Γ₂ lam l₂)
    (hnorm_bl₂ : IsNormalisableBoundaryLaw Γ₂ lam l₂) (hnorm₂ : IsNormalizedBoundaryLaw Γ₂ l₂)
    (φ : Γ₁ ≃g Γ₂)
    (hl : ∀ x y : V₁, Γ₁.Adj x y → ∀ i : ℤ, l₂ (φ x) (φ y) i = l₁ x y i) :
    (boundaryLawGibbsMeasure hk hΓ₁ hlam hBL₁ hnorm_bl₁ hnorm₁).map
      (fun σ v ↦ σ (φ.symm v)) =
      boundaryLawGibbsMeasure hk hΓ₂ hlam hBL₂ hnorm_bl₂ hnorm₂ := by
  classical
  let x₀ : V₁ := Classical.arbitrary V₁
  let Φ : (V₁ → ℤ) → (V₂ → ℤ) := fun σ v ↦ σ (φ.symm v)
  have hΦ_meas : Measurable Φ := Measurable.of_eval fun v ↦ measurable_pi_apply (φ.symm v)
  rw [boundaryLawGibbsMeasure_eq_rooted hk hΓ₂ hlam hBL₂ hnorm_bl₂ hnorm₂ (φ x₀),
    rootedBoundaryLawGibbsMeasure_def]
  refine MeasureTheory.projectiveLimit_eq_of_isProjectiveLimit (α := fun _ : V₂ ↦ ℤ) _ ?_
  intro J
  let J₁ : Finset V₁ := J.map ⟨φ.symm, φ.symm.injective⟩
  have hsup_eq : J₁.sup (Γ₁.dist x₀) = J.sup (Γ₂.dist (φ x₀)) := by
    apply le_antisymm
    · refine Finset.sup_le fun u hu ↦ ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu
      have hd : Γ₁.dist x₀ (φ.symm v) = Γ₂.dist (φ x₀) v := by
        simpa using (iso_dist_eq φ x₀ (φ.symm v)).symm
      exact hd ▸ Finset.le_sup hv
    · refine Finset.sup_le fun v hv ↦ ?_
      have hd : Γ₂.dist (φ x₀) v = Γ₁.dist x₀ (φ.symm v) := by
        simpa using iso_dist_eq φ x₀ (φ.symm v)
      exact hd ▸ Finset.le_sup (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
  let n := J.sup (Γ₂.dist (φ x₀))
  let B₁ := cayleyBallFinset hΓ₁.isTree x₀ n
  let B₂ := cayleyBallFinset hΓ₂.isTree (φ x₀) n
  have hmemB : ∀ u : V₁, u ∈ B₁ ↔ φ u ∈ B₂ := fun u ↦ by
    simp only [B₁, B₂, mem_cayleyBallFinset_iff, iso_dist_eq]
  let eB : B₁ ≃ B₂ :=
    { toFun := fun u ↦ ⟨φ u.1, (hmemB u.1).mp u.2⟩
      invFun := fun v ↦ ⟨φ.symm v.1, (hmemB (φ.symm v.1)).mpr (by simp)⟩
      left_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (φ.apply_symm_apply v.1) }
  have hw_iso : ∀ η₂ : B₂ → ℤ,
      boundaryLawWeight Γ₂ lam l₂ B₂ η₂ =
        boundaryLawWeight Γ₁ lam l₁ B₁ (fun u ↦ η₂ (eB u)) := fun η₂ ↦ by
    rw [boundaryLawWeight_def, boundaryLawWeight_def]
    have hadm_iff : (∀ u v : B₂, Γ₂.Adj u.1 v.1 → hcAdj (η₂ u) (η₂ v)) ↔
        (∀ u v : B₁, Γ₁.Adj u.1 v.1 → hcAdj (η₂ (eB u)) (η₂ (eB v))) :=
      ⟨fun h u v huv ↦ h (eB u) (eB v) (φ.map_rel_iff.mpr huv), fun h u v huv ↦ by
        simpa only [Equiv.apply_symm_apply] using
          h (eB.symm u) (eB.symm v) (φ.symm.map_rel_iff.mpr huv)⟩
    have hlam_eq : (∏ u : B₂, lam (η₂ u)) = ∏ u : B₁, lam (η₂ (eB u)) :=
      (Fintype.prod_equiv eB _ _ fun _ ↦ rfl).symm
    have hbd_eq : (∏ u : B₂, ∏ w ∈ (Γ₂.neighborFinset u.1).filter (· ∉ B₂),
          boundaryEdgeFactor l₂ w u.1 (η₂ u)) =
        ∏ u : B₁, ∏ w ∈ (Γ₁.neighborFinset u.1).filter (· ∉ B₁),
          boundaryEdgeFactor l₁ w u.1 (η₂ (eB u)) := by
      refine (Fintype.prod_equiv eB _ _ fun u ↦ ?_).symm
      refine Finset.prod_bij (fun w _ ↦ φ w) ?_ (fun _ _ _ _ h ↦ φ.injective h) ?_ ?_
      · intro w hw; simp only [Finset.mem_filter] at hw ⊢
        exact ⟨(iso_mem_neighborFinset_iff φ u.1 w).mpr hw.1, fun hmem ↦ hw.2 ((hmemB w).mpr hmem)⟩
      · intro w₂ hw₂; simp only [Finset.mem_filter] at hw₂ ⊢
        refine ⟨φ.symm w₂, ⟨?_, fun hmem ↦ hw₂.2 ?_⟩, φ.apply_symm_apply w₂⟩
        · rw [← iso_mem_neighborFinset_iff φ u.1 (φ.symm w₂), φ.apply_symm_apply]; exact hw₂.1
        · simpa [φ.apply_symm_apply] using (hmemB (φ.symm w₂)).mp hmem
      · intro w hw
        have hwu : Γ₁.Adj w u.1 :=
          ((mem_neighborFinset Γ₁ u.1 w).mp (Finset.mem_filter.mp hw).1).symm
        change boundaryEdgeFactor l₁ w u.1 (η₂ (eB u)) =
          boundaryEdgeFactor l₂ (φ w) (φ u.1) (η₂ (eB u))
        rw [boundaryEdgeFactor_def, boundaryEdgeFactor_def]
        exact tsum_congr fun j ↦ by rw [hl w u.1 hwu j]
    rw [hlam_eq, hbd_eq]
    congr 2
    by_cases h2 : ∀ u v : B₂, Γ₂.Adj u.1 v.1 → hcAdj (η₂ u) (η₂ v)
    · have h1 := hadm_iff.mp h2
      split_ifs; rfl
    · have h1 : ¬ ∀ u v : B₁, Γ₁.Adj u.1 v.1 → hcAdj (η₂ (eB u)) (η₂ (eB v)) :=
        fun h ↦ h2 (hadm_iff.mpr h)
      split_ifs; rfl
  let eCfg : (B₂ → ℤ) ≃ (B₁ → ℤ) := Equiv.piCongrLeft' (fun _ ↦ ℤ) eB.symm
  have hw_eCfg : ∀ η₁ : B₁ → ℤ,
      boundaryLawWeight Γ₂ lam l₂ B₂ (eCfg.symm η₁) = boundaryLawWeight Γ₁ lam l₁ B₁ η₁ := fun η₁ ↦
    by rw [hw_iso]; congr 1; funext u; simp [eCfg]
  have hball_map : (ballBoundaryLawMeasure hk hΓ₁ hlam hBL₁ hnorm_bl₁ hnorm₁ x₀ n).map eCfg.symm =
      ballBoundaryLawMeasure hk hΓ₂ hlam hBL₂ hnorm_bl₂ hnorm₂ (φ x₀) n := by
    ext S _
    rw [Measure.map_apply Measurable.of_discrete .of_discrete, ballBoundaryLawMeasure_def,
      ballBoundaryLawMeasure_def, ← Measure.tsum_indicator_apply_singleton _ _ .of_discrete,
      ← Measure.tsum_indicator_apply_singleton _ _ .of_discrete]
    simp only [Set.indicator_apply, Set.mem_preimage,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ballBoundaryLawPMF_apply]
    have hZ_eq : (∑' η₂ : B₂ → ℤ, boundaryLawWeight Γ₂ lam l₂ B₂ η₂) =
        ∑' η₁ : B₁ → ℤ, boundaryLawWeight Γ₁ lam l₁ B₁ η₁ := by
      rw [← eCfg.symm.tsum_eq]; exact tsum_congr hw_eCfg
    rw [← eCfg.symm.tsum_eq]
    exact tsum_congr fun η₁ ↦ by rw [hZ_eq, hw_eCfg]
  have hproj₁ :=
    (isProjectiveLimit_boundaryLawGibbsMeasure hk hΓ₁ hlam hBL₁ hnorm_bl₁ hnorm₁ x₀) J₁
  have hfactor : (J.restrict ∘ Φ) =
      (fun η (v : J) ↦ η ⟨φ.symm v.1, Finset.mem_map.mpr ⟨v.1, v.2, rfl⟩⟩) ∘ J₁.restrict := rfl
  have hJ_meas : Measurable (Finset.restrict (π := fun _ : V₂ ↦ ℤ) J) :=
    Measurable.of_eval fun (v : J) ↦ measurable_pi_apply v.1
  have hJ₁_meas : Measurable (Finset.restrict (π := fun _ : V₁ ↦ ℤ) J₁) :=
    Measurable.of_eval fun (u : J₁) ↦ measurable_pi_apply u.1
  rw [Measure.map_map hJ_meas hΦ_meas, hfactor,
    ← Measure.map_map Measurable.of_discrete hJ₁_meas, hproj₁,
    finsetBoundaryLawMeasure_def, finsetBoundaryLawMeasure_def, ← hball_map,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hball₁_eq : ballBoundaryLawMeasure hk hΓ₁ hlam hBL₁ hnorm_bl₁ hnorm₁ x₀
      (J₁.sup (Γ₁.dist x₀)) =
      (ballBoundaryLawMeasure hk hΓ₁ hlam hBL₁ hnorm_bl₁ hnorm₁ x₀ n).map
        (fun η (u : cayleyBallFinset hΓ₁.isTree x₀ (J₁.sup (Γ₁.dist x₀))) ↦
          η ⟨u.1, by simpa [hsup_eq, n, B₁] using u.2⟩) :=
    (map_ballBoundaryLawMeasure_of_le hk hΓ₁ hlam hBL₁ hnorm_bl₁ hnorm₁ x₀
      (le_of_eq hsup_eq)).symm
  rw [hball₁_eq, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1; funext η₁ v
  dsimp only [Function.comp_apply, eCfg, Equiv.piCongrLeft'_symm_apply, eB, B₁, B₂]; simp

/-- A probability measure $\mu$ on `CayleyGroup k → ℤ` is **$\widehat{G}_k$-invariant**
(`Definition 2`, `lines 307–312` & `lines 570–579`) if left translation $(g \cdot \sigma)(x) =
\sigma(g^{-1} x)$ preserves $\mu$ for every $g \in \widehat{G}_k$. -/
def IsSubgroupInvariantMeasure {k : ℕ} (N : Subgroup (CayleyGroup k))
    (μ : Measure (CayleyGroup k → ℤ)) : Prop :=
  ∀ g ∈ N, μ.map (fun σ x ↦ σ (g⁻¹ * x)) = μ

theorem isSubgroupInvariantMeasure_def {k : ℕ} (N : Subgroup (CayleyGroup k))
    (μ : Measure (CayleyGroup k → ℤ)) :
    IsSubgroupInvariantMeasure N μ ↔ ∀ g ∈ N, μ.map (fun σ x ↦ σ (g⁻¹ * x)) = μ :=
  Iff.rfl

private lemma isBoundaryLaw_comp_iso {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {Γ₁ : SimpleGraph V₁} [Γ₁.LocallyFinite] {Γ₂ : SimpleGraph V₂} [Γ₂.LocallyFinite]
    {lam : ℤ → ℝ} {l : V₁ → V₁ → ℤ → ℝ} (hBL : IsBoundaryLaw Γ₁ lam l) (φ : Γ₁ ≃g Γ₂) :
    IsBoundaryLaw Γ₂ lam (fun x y i ↦ l (φ.symm x) (φ.symm y) i) := by
  refine ⟨fun x y hxy i ↦ hBL.1 (φ.symm x) (φ.symm y) (φ.symm.map_rel_iff.mpr hxy) i,
    fun x y hxy ↦ ?_⟩
  obtain ⟨c, hc_pos, hspec⟩ := hBL.2 (φ.symm x) (φ.symm y) (φ.symm.map_rel_iff.mpr hxy)
  refine ⟨c, hc_pos, fun i ↦ ?_⟩
  obtain ⟨hsum, heq⟩ := hspec i
  refine ⟨fun z hz ↦ hsum (φ.symm z) ?_, ?_⟩
  · rw [Finset.mem_erase, mem_neighborFinset] at hz ⊢
    exact ⟨fun h ↦ hz.1 (φ.symm.injective h), φ.symm.map_rel_iff.mpr hz.2⟩
  · dsimp only
    rw [heq]; congr 1
    refine Finset.prod_bij (fun w _ ↦ φ w) ?_ (fun _ _ _ _ h ↦ φ.injective h) ?_ (fun _ _ ↦ by simp)
    · intro w hw; rw [Finset.mem_erase, mem_neighborFinset] at hw ⊢
      exact ⟨fun h ↦ hw.1 (by simpa using congrArg φ.symm h), by simpa using φ.map_rel_iff.mpr hw.2⟩
    · intro z hz; rw [Finset.mem_erase, mem_neighborFinset] at hz
      exact ⟨φ.symm z, Finset.mem_erase.mpr
        ⟨fun h ↦ hz.1 (φ.symm.injective h), (mem_neighborFinset _ _ _).mpr
          (φ.symm.map_rel_iff.mpr hz.2)⟩, φ.apply_symm_apply z⟩

private lemma isNormalisableBoundaryLaw_comp_iso {V₁ V₂ : Type*}
    {Γ₁ : SimpleGraph V₁} [Γ₁.LocallyFinite] {Γ₂ : SimpleGraph V₂} [Γ₂.LocallyFinite]
    {lam : ℤ → ℝ} {l : V₁ → V₁ → ℤ → ℝ}
    (hnorm_bl : IsNormalisableBoundaryLaw Γ₁ lam l) (φ : Γ₁ ≃g Γ₂) :
    IsNormalisableBoundaryLaw Γ₂ lam (fun x y i ↦ l (φ.symm x) (φ.symm y) i) := by
  refine ⟨fun x z hz i ↦ hnorm_bl.1 (φ.symm x) (φ.symm z)
    ((mem_neighborFinset _ _ _).mpr (φ.symm.map_rel_iff.mpr ((mem_neighborFinset _ _ _).mp hz))) i,
    fun x ↦ ?_⟩
  refine (hnorm_bl.2 (φ.symm x)).congr fun i ↦ ?_; congr 1
  refine Finset.prod_bij (fun w _ ↦ φ w) ?_ (fun _ _ _ _ h ↦ φ.injective h) ?_ (fun _ _ ↦ by simp)
  · intro w hw; rw [mem_neighborFinset] at hw ⊢; simpa using φ.map_rel_iff.mpr hw
  · intro z hz; rw [mem_neighborFinset] at hz
    exact ⟨φ.symm z, (mem_neighborFinset _ _ _).mpr (φ.symm.map_rel_iff.mpr hz),
      φ.apply_symm_apply z⟩

private lemma isNormalizedBoundaryLaw_comp_iso {V₁ V₂ : Type*}
    {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂} {l : V₁ → V₁ → ℤ → ℝ}
    (hnorm : IsNormalizedBoundaryLaw Γ₁ l) (φ : Γ₁ ≃g Γ₂) :
    IsNormalizedBoundaryLaw Γ₂ (fun x y i ↦ l (φ.symm x) (φ.symm y) i) :=
  fun x y hxy ↦ hnorm (φ.symm x) (φ.symm y) (φ.symm.map_rel_iff.mpr hxy)

/-- Every $\widehat{G}_k$-periodic normalisable normalized boundary law on $G_k$ generates a
$\widehat{G}_k$-invariant infinite-volume Gibbs measure (`Definition 2`, `lines 576–579`). -/
theorem isSubgroupInvariantMeasure_boundaryLawGibbsMeasure {k : ℕ} (hk : 1 ≤ k)
    (N : Subgroup (CayleyGroup k)) {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : CayleyGroup k → CayleyGroup k → ℤ → ℝ}
    (hBL : IsBoundaryLaw (cayleyGroupGraph k) lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw (cayleyGroupGraph k) lam l)
    (hnorm : IsNormalizedBoundaryLaw (cayleyGroupGraph k) l)
    (hper : IsSubgroupPeriodicBoundaryLaw N l) :
    IsSubgroupInvariantMeasure N
      (boundaryLawGibbsMeasure hk (isCayleyTree_cayleyGroupGraph k) hlam hBL hnorm_bl hnorm) := by
  intro g hg
  let φ := SimpleGraph.involutionCayleyMulLeftIso (α := Fin (k + 1)) g
  have hmap := boundaryLawGibbsMeasure_map_iso hk (isCayleyTree_cayleyGroupGraph k)
    (isCayleyTree_cayleyGroupGraph k) hlam hBL hnorm_bl hnorm hBL hnorm_bl hnorm φ
    (fun x y hxy i ↦ by
      simpa only [φ, SimpleGraph.involutionCayleyMulLeftIso_apply] using hper g hg x y hxy i)
  have hfun : (fun (σ : CayleyGroup k → ℤ) (v : CayleyGroup k) ↦ σ (φ.symm v)) =
      fun σ x ↦ σ (g⁻¹ * x) :=
    funext fun σ ↦ funext fun x ↦ congrArg σ (SimpleGraph.involutionCayleyMulLeftIso_symm_apply g x)
  rwa [hfun] at hmap

/-- Converse of `isSubgroupInvariantMeasure_boundaryLawGibbsMeasure` (`Definition 2` &
`Remark 2(a)`): if $\mu_l$ is $\widehat{G}_k$-invariant for a subgroup
$\widehat{G}_k \le G_k$, then the normalized normalisable boundary law $l$ is
$\widehat{G}_k$-periodic. -/
theorem isSubgroupPeriodicBoundaryLaw_of_subgroup_invariant {k : ℕ} (hk : 1 ≤ k)
    (N : Subgroup (CayleyGroup k)) {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : CayleyGroup k → CayleyGroup k → ℤ → ℝ}
    (hBL : IsBoundaryLaw (cayleyGroupGraph k) lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw (cayleyGroupGraph k) lam l)
    (hnorm : IsNormalizedBoundaryLaw (cayleyGroupGraph k) l)
    (hinv : IsSubgroupInvariantMeasure N
      (boundaryLawGibbsMeasure hk (isCayleyTree_cayleyGroupGraph k) hlam hBL hnorm_bl hnorm)) :
    IsSubgroupPeriodicBoundaryLaw N l := by
  intro g hg x u hxu i
  let φ := SimpleGraph.involutionCayleyMulLeftIso (α := Fin (k + 1)) g⁻¹
  let l' : CayleyGroup k → CayleyGroup k → ℤ → ℝ := fun a b j ↦ l (φ.symm a) (φ.symm b) j
  have hBL' := isBoundaryLaw_comp_iso hBL φ
  have hnorm_bl' := isNormalisableBoundaryLaw_comp_iso hnorm_bl φ
  have hnorm' := isNormalizedBoundaryLaw_comp_iso hnorm φ
  have hmap := boundaryLawGibbsMeasure_map_iso hk (isCayleyTree_cayleyGroupGraph k)
    (isCayleyTree_cayleyGroupGraph k) hlam hBL hnorm_bl hnorm hBL' hnorm_bl' hnorm' φ
    (fun a b _ j ↦ by simp only [RelIso.symm_apply_apply])
  have hfun : (fun (σ : CayleyGroup k → ℤ) (v : CayleyGroup k) ↦ σ (φ.symm v)) =
      fun σ v ↦ σ ((g⁻¹)⁻¹ * v) := funext fun σ ↦ funext fun v ↦
    congrArg σ (SimpleGraph.involutionCayleyMulLeftIso_symm_apply g⁻¹ v)
  have hμ_eq :
      boundaryLawGibbsMeasure hk (isCayleyTree_cayleyGroupGraph k) hlam hBL' hnorm_bl' hnorm' =
      boundaryLawGibbsMeasure hk (isCayleyTree_cayleyGroupGraph k) hlam hBL hnorm_bl hnorm := by
    rw [← hmap, hfun]; exact hinv g⁻¹ (N.inv_mem hg)
  have hll' := boundaryLawGibbsMeasure_injective hk (isCayleyTree_cayleyGroupGraph k) hlam
    hBL' hnorm_bl' hnorm' hBL hnorm_bl hnorm hμ_eq x u hxu i
  simpa only [l', φ, SimpleGraph.involutionCayleyMulLeftIso_symm_apply, inv_inv] using hll'

/-- Exact correspondence between $\widehat{G}_k$-invariance of $\mu_l$ and
$\widehat{G}_k$-periodicity of the normalized normalisable boundary law $l$ (`Definition 2` &
`Remark 2(a)`). -/
theorem isSubgroupInvariantMeasure_iff_isSubgroupPeriodicBoundaryLaw {k : ℕ} (hk : 1 ≤ k)
    (N : Subgroup (CayleyGroup k)) {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : CayleyGroup k → CayleyGroup k → ℤ → ℝ}
    (hBL : IsBoundaryLaw (cayleyGroupGraph k) lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw (cayleyGroupGraph k) lam l)
    (hnorm : IsNormalizedBoundaryLaw (cayleyGroupGraph k) l) :
    IsSubgroupInvariantMeasure N
        (boundaryLawGibbsMeasure hk (isCayleyTree_cayleyGroupGraph k) hlam hBL hnorm_bl hnorm) ↔
      IsSubgroupPeriodicBoundaryLaw N l :=
  ⟨isSubgroupPeriodicBoundaryLaw_of_subgroup_invariant hk N hlam hBL hnorm_bl hnorm,
    isSubgroupInvariantMeasure_boundaryLawGibbsMeasure hk N hlam hBL hnorm_bl hnorm⟩

/-- Any normalized hard-core boundary law on $G_k$ that is invariant under all left translations
(`IsSubgroupPeriodicBoundaryLaw ⊤ l`) is automatically independent of the generator index and hence
translation-invariant (`Definition 1(4)` & `Definition 2`). -/
theorem isTranslationInvariantBoundaryLaw_of_isSubgroupPeriodicBoundaryLaw_top {k : ℕ}
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : CayleyGroup k → CayleyGroup k → ℤ → ℝ}
    (hBL : IsBoundaryLaw (cayleyGroupGraph k) lam l)
    (hnorm : IsNormalizedBoundaryLaw (cayleyGroupGraph k) l)
    (hper : IsSubgroupPeriodicBoundaryLaw ⊤ l) :
    IsTranslationInvariantBoundaryLaw (cayleyGroupGraph k) l := by
  have hl_shift : ∀ (x : CayleyGroup k) (r : Fin (k + 1)) (i : ℤ),
      l x (x * cayleyGen k r) i = l 1 (cayleyGen k r) i := fun x r i ↦ by
    have h1r : (cayleyGroupGraph k).Adj (1 : CayleyGroup k) (cayleyGen k r) :=
      cayleyGroupGraph_adj_iff.mpr ⟨r, (one_mul _).symm⟩
    simpa only [mul_one] using hper x (Subgroup.mem_top x) 1 (cayleyGen k r) h1r i
  by_cases hk0 : k = 0
  · subst hk0
    intro x y x' y' hxy hx'y' i
    obtain ⟨r, rfl⟩ := cayleyGroupGraph_adj_iff.mp hxy
    obtain ⟨r', rfl⟩ := cayleyGroupGraph_adj_iff.mp hx'y'
    have hrr' : r = r' := Fin.ext (by omega)
    rw [hl_shift x r i, hl_shift x' r' i, hrr']
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hl_rev : ∀ (r : Fin (k + 1)) (i : ℤ),
        l (cayleyGen k r) 1 i = l 1 (cayleyGen k r) i := fun r i ↦ by
      simpa only [cayleyGen_mul_self] using hl_shift (cayleyGen k r) r i
    have hhc := (isBoundaryLaw_hc_iff (cayleyGroupGraph k) hlam hnorm).mp hBL
    have hsum_r : ∀ r : Fin (k + 1),
        Summable (fun j : SpinNonzero ↦ l 1 (cayleyGen k r) j.1) := fun r ↦ by
      obtain ⟨r', hr'⟩ : ∃ r' : Fin (k + 1), r' ≠ r := by
        by_cases h0 : r.1 = 0
        · exact ⟨⟨1, by omega⟩, fun h ↦ by have hval : (1 : ℕ) = r.1 := congrArg Fin.val h; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ by have hval : (0 : ℕ) = r.1 := congrArg Fin.val h; omega⟩
      have h1r' : (cayleyGroupGraph k).Adj (1 : CayleyGroup k) (cayleyGen k r') :=
        cayleyGroupGraph_adj_iff.mpr ⟨r', (one_mul _).symm⟩
      have hmem : cayleyGen k r ∈
          ((cayleyGroupGraph k).neighborFinset 1).erase (cayleyGen k r') := by
        rw [Finset.mem_erase, mem_neighborFinset]
        exact ⟨fun h ↦ hr'.symm (cayleyGen_injective k h),
          cayleyGroupGraph_adj_iff.mpr ⟨r, (one_mul _).symm⟩⟩
      exact ((hhc.2 1 (cayleyGen k r') h1r').1 (cayleyGen k r) hmem).congr fun j ↦ hl_rev r j.1
    let U : Fin (k + 1) → ℝ := fun r ↦ 1 + ∑' j : SpinNonzero, l 1 (cayleyGen k r) j.1
    have hU_gt1 : ∀ r : Fin (k + 1), 1 < U r := fun r ↦ by
      have h1r : (cayleyGroupGraph k).Adj (1 : CayleyGroup k) (cayleyGen k r) :=
        cayleyGroupGraph_adj_iff.mpr ⟨r, (one_mul _).symm⟩
      have hpos_sum : 0 < ∑' j : SpinNonzero, l 1 (cayleyGen k r) j.1 :=
        (hsum_r r).tsum_pos (fun j ↦ (hBL.1 1 (cayleyGen k r) h1r j.1).le) (posSpin 0)
          (hBL.1 1 (cayleyGen k r) h1r (posSpin 0).1)
      dsimp only [U]; linarith
    have hl_1r : ∀ (r : Fin (k + 1)) (i : SpinNonzero),
        l 1 (cayleyGen k r) i.1 =
          (lam i.1 / lam 0) * ∏ m ∈ Finset.univ.erase r, (U m)⁻¹ := fun r i ↦ by
      have h1r : (cayleyGroupGraph k).Adj (1 : CayleyGroup k) (cayleyGen k r) :=
        cayleyGroupGraph_adj_iff.mpr ⟨r, (one_mul _).symm⟩
      rw [(hhc.2 1 (cayleyGen k r) h1r).2 i]; congr 1
      have hnb : ((cayleyGroupGraph k).neighborFinset 1).erase (cayleyGen k r) =
          (Finset.univ.erase r).image (cayleyGen k) := by
        ext w; rw [Finset.mem_erase, mem_neighborFinset, Finset.mem_image]
        refine ⟨fun ⟨hne, h1w⟩ ↦ ?_, fun ⟨m, hm, hw⟩ ↦ ?_⟩
        · obtain ⟨m, rfl⟩ := cayleyGroupGraph_adj_iff.mp h1w; rw [one_mul] at hne ⊢
          exact ⟨m, Finset.mem_erase.mpr ⟨fun hmr ↦ hne (congrArg _ hmr), Finset.mem_univ m⟩, rfl⟩
        · subst hw
          exact ⟨fun hw ↦ (Finset.mem_erase.mp hm).1 (cayleyGen_injective k hw),
            cayleyGroupGraph_adj_iff.mpr ⟨m, (one_mul _).symm⟩⟩
      rw [hnb, Finset.prod_image (fun _ _ _ _ hmn ↦ cayleyGen_injective k hmn)]
      exact Finset.prod_congr rfl fun m _ ↦ by dsimp only [U]; simp_rw [hl_rev m]
    let r0 : Fin (k + 1) := ⟨0, by omega⟩
    have hprod_pos : ∀ r : Fin (k + 1), 0 < ∏ m ∈ Finset.univ.erase r, (U m)⁻¹ := fun r ↦
      Finset.prod_pos fun m _ ↦ inv_pos.mpr (by linarith [hU_gt1 m])
    have hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1 / lam 0) :=
      ((hsum_r r0).div_const (∏ m ∈ Finset.univ.erase r0, (U m)⁻¹)).congr fun j ↦ by
        rw [hl_1r r0 j, mul_div_cancel_right₀ _ (hprod_pos r0).ne']
    set Λ' := ∑' j : SpinNonzero, lam j.1 / lam 0
    have hU_inv_eq : ∀ r : Fin (k + 1), 1 - (U r)⁻¹ = Λ' * ∏ m : Fin (k + 1), (U m)⁻¹ := fun r ↦ by
      have hUr_ne : U r ≠ 0 := by linarith [hU_gt1 r]
      have hU_eq : U r - 1 = Λ' * ∏ m ∈ Finset.univ.erase r, (U m)⁻¹ := by
        dsimp only [U]; rw [add_sub_cancel_left]; simp_rw [hl_1r r]; exact tsum_mul_right
      calc 1 - (U r)⁻¹ = (U r - 1) * (U r)⁻¹ := by rw [sub_mul, mul_inv_cancel₀ hUr_ne, one_mul]
        _ = (Λ' * ∏ m ∈ Finset.univ.erase r, (U m)⁻¹) * (U r)⁻¹ := by rw [hU_eq]
        _ = Λ' * ((U r)⁻¹ * ∏ m ∈ Finset.univ.erase r, (U m)⁻¹) := by ring
        _ = Λ' * ∏ m : Fin (k + 1), (U m)⁻¹ := by
            rw [Finset.mul_prod_erase Finset.univ (fun m ↦ (U m)⁻¹) (Finset.mem_univ r)]
    have hU_all : ∀ r : Fin (k + 1), U r = U r0 := fun r ↦
      inv_injective (by linarith [(hU_inv_eq r).trans (hU_inv_eq r0).symm])
    have hl_1r_eq : ∀ (r : Fin (k + 1)) (i : SpinNonzero),
        l 1 (cayleyGen k r) i.1 = l 1 (cayleyGen k r0) i.1 := fun r i ↦ by
      rw [hl_1r r i, hl_1r r0 i]; congr 1
      rw [Finset.prod_congr rfl (fun m _ ↦ by rw [hU_all m]), Finset.prod_const,
        Finset.prod_congr rfl (fun m _ ↦ by rw [hU_all m]), Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_erase_of_mem (Finset.mem_univ r0)]
    intro x y x' y' hxy hx'y' i
    by_cases hi : i = 0
    · subst hi; rw [hnorm x y hxy, hnorm x' y' hx'y']
    · obtain ⟨r, rfl⟩ := cayleyGroupGraph_adj_iff.mp hxy
      obtain ⟨r', rfl⟩ := cayleyGroupGraph_adj_iff.mp hx'y'
      rw [hl_shift x r i, hl_shift x' r' i, hl_1r_eq r ⟨i, hi⟩, hl_1r_eq r' ⟨i, hi⟩]

/-- Every $G_k$-invariant infinite-volume boundary-law Gibbs measure on `cayleyGroupGraph k` comes
from a translation-invariant boundary law (`Definition 1(4)` & `Definition 2`). -/
theorem isTranslationInvariantBoundaryLaw_of_subgroupInvariant_top {k : ℕ} (hk : 1 ≤ k)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : CayleyGroup k → CayleyGroup k → ℤ → ℝ}
    (hBL : IsBoundaryLaw (cayleyGroupGraph k) lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw (cayleyGroupGraph k) lam l)
    (hnorm : IsNormalizedBoundaryLaw (cayleyGroupGraph k) l)
    (hinv : IsSubgroupInvariantMeasure ⊤
      (boundaryLawGibbsMeasure hk (isCayleyTree_cayleyGroupGraph k) hlam hBL hnorm_bl hnorm)) :
    IsTranslationInvariantBoundaryLaw (cayleyGroupGraph k) l :=
  isTranslationInvariantBoundaryLaw_of_isSubgroupPeriodicBoundaryLaw_top hlam hBL hnorm
    (isSubgroupPeriodicBoundaryLaw_of_subgroup_invariant hk ⊤ hlam hBL hnorm_bl hnorm hinv)

/-- Equivalence between full $G_k$-invariance of $\mu_l$ and translation invariance of the
normalized normalisable boundary law $l$ on `cayleyGroupGraph k`. -/
theorem isTranslationInvariantBoundaryLaw_iff_subgroupInvariant_top {k : ℕ} (hk : 1 ≤ k)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : CayleyGroup k → CayleyGroup k → ℤ → ℝ}
    (hBL : IsBoundaryLaw (cayleyGroupGraph k) lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw (cayleyGroupGraph k) lam l)
    (hnorm : IsNormalizedBoundaryLaw (cayleyGroupGraph k) l) :
    IsTranslationInvariantBoundaryLaw (cayleyGroupGraph k) l ↔
      IsSubgroupInvariantMeasure ⊤
        (boundaryLawGibbsMeasure hk (isCayleyTree_cayleyGroupGraph k) hlam hBL hnorm_bl hnorm) := by
  refine ⟨fun hTI ↦ ?_,
    isTranslationInvariantBoundaryLaw_of_subgroupInvariant_top hk hlam hBL hnorm_bl hnorm⟩
  refine isSubgroupInvariantMeasure_boundaryLawGibbsMeasure hk ⊤ hlam hBL hnorm_bl hnorm ?_
  intro g _ x u hxu i
  exact hTI (g * x) (g * u) x u
    ((SimpleGraph.involutionCayleyMulLeftIso (α := Fin (k + 1)) g).map_rel_iff.mpr hxu) hxu i

/-- If $\mu_l$ on `cayleyGroupGraph k` is invariant under all graph automorphisms
$\varphi : \Gamma^k \simeq_g \Gamma^k$, then the normalized normalisable boundary law $l$ is
translation-invariant. -/
theorem isTranslationInvariantBoundaryLaw_of_iso_invariant {k : ℕ} (hk : 1 ≤ k)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : CayleyGroup k → CayleyGroup k → ℤ → ℝ}
    (hBL : IsBoundaryLaw (cayleyGroupGraph k) lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw (cayleyGroupGraph k) lam l)
    (hnorm : IsNormalizedBoundaryLaw (cayleyGroupGraph k) l)
    (hiso : ∀ φ : cayleyGroupGraph k ≃g cayleyGroupGraph k,
      (boundaryLawGibbsMeasure hk (isCayleyTree_cayleyGroupGraph k) hlam hBL hnorm_bl hnorm).map
        (fun σ v ↦ σ (φ.symm v)) =
      boundaryLawGibbsMeasure hk (isCayleyTree_cayleyGroupGraph k) hlam hBL hnorm_bl hnorm) :
    IsTranslationInvariantBoundaryLaw (cayleyGroupGraph k) l := by
  refine isTranslationInvariantBoundaryLaw_of_subgroupInvariant_top hk hlam hBL hnorm_bl hnorm ?_
  intro g _
  have h := hiso (SimpleGraph.involutionCayleyMulLeftIso (α := Fin (k + 1)) g)
  have hfun : (fun (σ : CayleyGroup k → ℤ) (v : CayleyGroup k) ↦
      σ ((SimpleGraph.involutionCayleyMulLeftIso (α := Fin (k + 1)) g).symm v)) =
      fun σ x ↦ σ (g⁻¹ * x) := funext fun σ ↦ funext fun x ↦
    congrArg σ (SimpleGraph.involutionCayleyMulLeftIso_symm_apply g x)
  rwa [hfun] at h

end AutomorphismAndSubgroupInvariance

end Papers.arxiv_2205_02025
