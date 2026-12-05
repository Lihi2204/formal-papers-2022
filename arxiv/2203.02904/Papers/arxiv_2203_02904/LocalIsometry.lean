module

/- Source paper attribution (adapted work):
Title: Isometric Embeddings of Bounded Metric Spaces into the Gromov-Hausdorff Class
Authors: Alexander O. Ivanov, Alexey A. Tuzhilin
Source: arXiv:2203.02904 (v1), https://arxiv.org/abs/2203.02904
Copyright: Copyright (c) 2022 Alexander O. Ivanov, Alexey A. Tuzhilin
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2203_02904.GenericSpace
public import Papers.arxiv_2203_02904.MetricCones

/-!
# Local Isometry of the Canonical Projection near Generic Metric Spaces

This module formalizes Section 3's local geometry results ( and
) of Ivanov and Tuzhilin (`arXiv:2203.02904v1`):

1. **Local isometry $\pi|_{U_\varepsilon(w) \cap C_n} : U_\varepsilon(w) \cap C_n \to
   \mathcal{GH}_{[n]}$**:
   For any cardinal $n \ge 3$, set $I$ with $\#I = n$, totally discrete and totally asymmetric
   metric space $M$ of cardinality $n$, point $w \in \pi^{-1}(M) \subseteq C_n$, and
   $\varepsilon \in (0, s(M) / 8]$ with $\varepsilon < e(M) / 8$, the canonical projection
   `coneProj hn` restricts to an isometry on $U_\varepsilon(w) \cap C_n$.
2. **Finite-$n$ local isometry onto $U_\varepsilon(M) \cap \mathcal{M}_{[n]}$ and cone interior**:
   For finite $n \ge 3$ and $N = n(n - 1)/2$, `coneProj` restricts to a surjective isometry from
   $U_\varepsilon(w) \cap C$ onto the open ball $U_\varepsilon(M) \cap \mathcal{M}_{[n]}$, and
   when $M$ is generic ($t(M) > 0$) and $\varepsilon \le t(M) / 6$, the entire ball
   $U_\varepsilon(w) \subseteq \mathbb{R}^N$ lies in the interior of the metric cone $C$.

## Main declarations

- `edist_coneProj_eq_of_edist_lt`, `toReal_edist_coneProj_eq_of_edist_lt`,
  `isometry_coneProj_restrict`, `edist_coneProj_eq_of_ghCard_isTotallyAsymmetric`: local
  isometry of `coneProj` on $U_\varepsilon(w) \cap C_n$.
- `edist_coneProj_fin_eq_of_edist_lt`, `image_coneProj_fin_ball_eq_ghCard_ball`,
  `mem_distanceCone_of_edist_lt_of_isGenericMetricSpace`, `image_ball_subset_interior_finiteCone`:
  finite-$n$ surjective local isometry and interior-of-cone theorem.

## Source correspondence

- : `edist_coneProj_eq_of_edist_lt`,
  `toReal_edist_coneProj_eq_of_edist_lt`, `isometry_coneProj_restrict`,
  `edist_coneProj_eq_of_ghCard_isTotallyAsymmetric`.
- Section 3 finite-$n$ surjectivity discussion (lines 529–530):
  `image_coneProj_fin_ball_eq_ghCard_ball`.
- : `edist_coneProj_fin_eq_of_edist_lt`,
  `image_coneProj_fin_ball_eq_ghCard_ball`, `mem_distanceCone_of_edist_lt_of_isGenericMetricSpace`,
  `image_ball_subset_interior_finiteCone`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_02904

@[expose] public section
noncomputable section

open Metric GromovHausdorff Sym2

open scoped ENNReal NNReal Cardinal Topology

universe u v

/-! ### Helper Lemmas for Low-Distortion Correspondences Near `w = distVec η` -/

section Helpers

private lemma abs_dist_distVec_sub_lt {I : Type u} {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {η₁ : I ≃ X} {η₂ : I ≃ Y} {ε : ℝ}
    (h : edist (distVec η₁) (distVec η₂) < ENNReal.ofReal ε) (i j : I) :
    |dist (η₁ i) (η₁ j) - dist (η₂ i) (η₂ j)| < 2 * ε := by
  by_cases hij : i = j
  · subst hij
    have hε : 0 < ε := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
    simp only [dist_self, sub_self, abs_zero]
    positivity
  · simpa only [distVec_coord] using
      PairSpace.abs_coord_sub_lt_two_mul_of_edist_lt_ofReal h hij

private lemma singleton_relImage_and_equiv_of_edist_lt {I : Type u} {M : Type v}
    [MetricSpace M] (η : I ≃ M) {a : distanceCone I} {ε : ℝ}
    (hε_sep : ε ≤ minSep M / 8) (ha : edist a.1 (distVec η) < ENNReal.ofReal ε)
    {R : Set (M × ConeMetricSpace a.1 a.2)} (hR : IsCorrespondence R)
    (hedR : edistortion R < ENNReal.ofReal (2 * ε)) :
    ∃ η_X : I ≃ ConeMetricSpace a.1 a.2,
      (∀ i : I, relImage R (η i) = {η_X i}) ∧
      R = enumGraph η η_X ∧
      edistortion R = 2 * edist (distVec η_X) (distVec η) := by
  have hε_pos : 0 < ε := ENNReal.ofReal_pos.mp (bot_le.trans_lt ha)
  have hε2 : ε ≤ minSep M / 2 := by linarith
  let x_pt : I → ConeMetricSpace a.1 a.2 :=
    fun i ↦ (IsCorrespondence.nonempty_relImage hR (η i)).choose
  have hx_mem : ∀ i : I, x_pt i ∈ relImage R (η i) :=
    fun i ↦ (IsCorrespondence.nonempty_relImage hR (η i)).choose_spec
  have hx_uniq : ∀ (i : I) (x' : ConeMetricSpace a.1 a.2), x' ∈ relImage R (η i) → x' = x_pt i := by
    intro i x' hx'
    by_contra hne
    have hval_ne : x'.val ≠ (x_pt i).val := fun hv ↦ hne (ConeMetricSpace.ext hv)
    have hd_lt : dist x' (x_pt i) < 2 * ε := by
      have hdiam := diam_relImage_lt hedR (η i)
      exact (dist_le_diam_of_mem (isBounded_relImage_of_edistortion_lt hedR (η i))
        hx' (hx_mem i)).trans_lt hdiam
    rw [ConeMetricSpace.dist_eq_of_ne hval_ne] at hd_lt
    have hcoord := PairSpace.abs_coord_sub_lt_two_mul_of_edist_lt_ofReal ha hval_ne
    rw [distVec_coord] at hcoord
    have hsep : minSep M ≤ dist (η x'.val) (η (x_pt i).val) :=
      minSep_le_dist (η.injective.ne hval_ne)
    linarith [abs_sub_lt_iff.mp hcoord]
  have hfiber : ∀ i : I, relImage R (η i) = {x_pt i} := fun i ↦ by
    ext x'
    exact ⟨fun hx' ↦ Set.mem_singleton_iff.mpr (hx_uniq i x' hx'),
      fun hx' ↦ Set.mem_singleton_iff.mp hx' ▸ hx_mem i⟩
  have hinj : Function.Injective x_pt := by
    intro i j hij
    by_contra hne
    have hdisj := disjoint_relImage_of_edistortion_lt hε2 hedR (η.injective.ne hne)
    exact Set.disjoint_left.mp hdisj (hx_mem i) (hij ▸ hx_mem j)
  have hsurj : Function.Surjective x_pt := by
    intro z
    obtain ⟨m, hm⟩ := hR.exists_left z
    refine ⟨η.symm m, ?_⟩
    have hz : z ∈ relImage R (η (η.symm m)) := by simpa using hm
    rw [hfiber] at hz
    exact (Set.mem_singleton_iff.mp hz).symm
  let η_X : I ≃ ConeMetricSpace a.1 a.2 := Equiv.ofBijective x_pt ⟨hinj, hsurj⟩
  have hη_apply : ∀ i : I, η_X i = x_pt i := fun _ ↦ rfl
  have hR_eq : R = enumGraph η η_X := by
    ext ⟨m, z⟩
    simp only [enumGraph_def, Set.mem_ofPred_eq, hη_apply]
    constructor
    · intro hm
      have hz : z ∈ relImage R (η (η.symm m)) := by simpa using hm
      rw [hfiber] at hz
      exact Set.mem_singleton_iff.mp hz
    · rintro rfl
      simpa using hx_mem (η.symm m)
  refine ⟨η_X, fun i ↦ by rw [hfiber, hη_apply], hR_eq, ?_⟩
  rw [hR_eq, edistortion_enumGraph, edist_comm]

private lemma unique_cone_rep_of_edist_lt {I : Type u} {M : Type v} [MetricSpace M]
    (η : I ≃ M) {a : distanceCone I} {ε : ℝ} (hε_sep : ε ≤ minSep M / 8)
    (hε_asym : ENNReal.ofReal ε < minEAsymm M / 8)
    (ha : edist a.1 (distVec η) < ENNReal.ofReal ε)
    {R : Set (M × ConeMetricSpace a.1 a.2)} (hR : IsCorrespondence R)
    (hedR : edistortion R < ENNReal.ofReal (2 * ε)) :
    a.1 = distVec (singleton_relImage_and_equiv_of_edist_lt η hε_sep ha hR hedR).choose := by
  have hε_pos : 0 < ε := ENNReal.ofReal_pos.mp (bot_le.trans_lt ha)
  let η_X := (singleton_relImage_and_equiv_of_edist_lt η hε_sep ha hR hedR).choose
  have hed_eq : edistortion R = 2 * edist (distVec η_X) (distVec η) :=
    (singleton_relImage_and_equiv_of_edist_lt η hε_sep ha hR hedR).choose_spec.2.2
  have hed_ηX : edist (distVec η_X) (distVec η) < ENNReal.ofReal ε := by
    have hlt : 2 * edist (distVec η_X) (distVec η) < 2 * ENNReal.ofReal ε := by
      rw [hed_eq, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at hedR
      exact hedR
    by_contra hnot
    push Not at hnot
    exact not_lt_of_ge (mul_le_mul_of_nonneg_left hnot bot_le) hlt
  let η'_X := ConeMetricSpace.equivVal a.1 a.2
  have ha_vec : a.1 = distVec η'_X := (distVec_coneMetricSpace a.1 a.2).symm
  suffices hη_eq : η'_X = η_X from ha_vec.trans (congrArg distVec hη_eq)
  by_contra hne
  let σ_X : I ≃ I := η'_X.trans η_X.symm
  have hσ_X_ne : σ_X ≠ Equiv.refl I := fun h ↦ hne <| Equiv.ext fun i ↦ by
    have hi : η_X.symm (η'_X i) = i := Equiv.congr_fun h i
    exact η_X.symm.injective (hi.trans (η_X.symm_apply_apply _).symm)
  let σ_M : M ≃ M := η.symm.trans (σ_X.trans η)
  have hσ_M_ne : σ_M ≠ Equiv.refl M := fun h ↦ hσ_X_ne <| Equiv.ext fun i ↦ by
    have hi := Equiv.congr_fun h (η i)
    simp only [σ_M, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.refl_apply] at hi
    exact η.injective hi
  have h8ε : ENNReal.ofReal (8 * ε) < minEAsymm M := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)] at hε_asym
    rwa [mul_comm, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)] at hε_asym
  obtain ⟨m₁, m₂, hm12⟩ := exists_abs_dist_sub_gt_of_lt_minEAsymm h8ε hσ_M_ne
  set i₁ := η.symm m₁
  set i₂ := η.symm m₂
  have hm1 : η i₁ = m₁ := η.apply_symm_apply m₁
  have hm2 : η i₂ = m₂ := η.apply_symm_apply m₂
  have hσm1 : σ_M m₁ = η (σ_X i₁) := by simp [σ_M, i₁]
  have hσm2 : σ_M m₂ = η (σ_X i₂) := by simp [σ_M, i₂]
  have hd1 := abs_dist_distVec_sub_lt hed_ηX (σ_X i₁) (σ_X i₂)
  have hηX_σ1 : η_X (σ_X i₁) = η'_X i₁ := by simp [σ_X]
  have hηX_σ2 : η_X (σ_X i₂) = η'_X i₂ := by simp [σ_X]
  rw [hηX_σ1, hηX_σ2] at hd1
  have ha' : edist (distVec η'_X) (distVec η) < ENNReal.ofReal ε := ha_vec ▸ ha
  have hd2 := abs_dist_distVec_sub_lt ha' i₁ i₂
  rw [hσm1, hσm2] at hm12
  rw [← hm1, ← hm2] at hm12
  have htri : |dist (η i₁) (η i₂) - dist (η (σ_X i₁)) (η (σ_X i₂))| ≤
      |dist (η i₁) (η i₂) - dist (η'_X i₁) (η'_X i₂)| +
        |dist (η'_X i₁) (η'_X i₂) - dist (η (σ_X i₁)) (η (σ_X i₂))| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (dist (η i₁) (η i₂) - dist (η'_X i₁) (η'_X i₂))
        (dist (η'_X i₁) (η'_X i₂) - dist (η (σ_X i₁)) (η (σ_X i₂)))
  rw [abs_sub_comm] at hd2
  linarith [hε_pos]

end Helpers

/-! ### Theorem 2:
Local Isometry of $\pi : C_n \to \mathcal{GH}_{[n]}$ -/

section TheoremTwo

/-- Local isometry of the canonical projection $\pi : C_n \to \mathcal{GH}_{[n]}$ near a totally
discrete and totally asymmetric space $M$: if $w \in \pi^{-1}(M)$,
$\varepsilon \le s(M) / 8$, and $\varepsilon < e(M) / 8$, then $\pi$ preserves extended distances
between all points of $U_\varepsilon(w) \cap C_n$. -/
theorem edist_coneProj_eq_of_edist_lt {I : Type u} [Nonempty I] {n : Cardinal.{u}} (hn : #I = n)
    {M : Type u} [MetricSpace M] [Nonempty M] (hM_card : #M = n)
    (hM_disc : IsTotallyDiscrete M) (hM_asym : IsTotallyAsymmetric M)
    {w : distanceCone I} (hw : coneProj hn w = toGHCard M hM_card)
    {ε : ℝ} (hε_sep : ε ≤ minSep M / 8) (hε_asym : ENNReal.ofReal ε < minEAsymm M / 8)
    {a b : distanceCone I} (ha : edist a.1 w.1 < ENNReal.ofReal ε)
    (hb : edist b.1 w.1 < ENNReal.ofReal ε) :
    edist (coneProj hn a) (coneProj hn b) = edist a.1 b.1 := by
  have _ := hM_disc
  have _ := hM_asym
  obtain ⟨η, hw_eq⟩ := (coneProj_eq_toGHCard_iff hn hM_card).mp hw
  have ha_η : edist a.1 (distVec η) < ENNReal.ofReal ε := hw_eq ▸ ha
  have hb_η : edist b.1 (distVec η) < ENNReal.ofReal ε := hw_eq ▸ hb
  let X := ConeMetricSpace a.1 a.2
  let Y := ConeMetricSpace b.1 b.2
  have hMX : correspondenceEGHDist M X < ENNReal.ofReal ε := by
    have h1 : correspondenceEGHDist M X = edist (coneProj hn w) (coneProj hn a) := by
      rw [hw, coneProj_def, edist_toGHCard]
    rw [h1]
    exact (edist_coneProj_le hn w a).trans_lt (by rwa [edist_comm])
  have hMY : correspondenceEGHDist M Y < ENNReal.ofReal ε := by
    have h1 : correspondenceEGHDist M Y = edist (coneProj hn w) (coneProj hn b) := by
      rw [hw, coneProj_def, edist_toGHCard]
    rw [h1]
    exact (edist_coneProj_le hn w b).trans_lt (by rwa [edist_comm])
  obtain ⟨R_X, hRX, hedX, -, -⟩ := exists_correspondence_edistortion_lt hMX
  obtain ⟨R_Y, hRY, hedY, -, -⟩ := exists_correspondence_edistortion_lt hMY
  have hX_sing := singleton_relImage_and_equiv_of_edist_lt η hε_sep ha_η hRX hedX
  have hY_sing := singleton_relImage_and_equiv_of_edist_lt η hε_sep hb_η hRY hedY
  let η_X := hX_sing.choose
  let η_Y := hY_sing.choose
  have hfiber_X : ∀ i : I, relImage R_X (η i) = {η_X i} := hX_sing.choose_spec.1
  have hfiber_Y : ∀ i : I, relImage R_Y (η i) = {η_Y i} := hY_sing.choose_spec.1
  have ha_rep : a.1 = distVec η_X :=
    unique_cone_rep_of_edist_lt η hε_sep hε_asym ha_η hRX hedX
  have hb_rep : b.1 = distVec η_Y :=
    unique_cone_rep_of_edist_lt η hε_sep hε_asym hb_η hRY hedY
  have h_all_eq : ∀ R : Set (X × Y), IsCorrespondence R →
      edistortion R < ENNReal.ofReal (4 * ε) → R = enumGraph η_X η_Y := by
    intro R hR hedR
    obtain ⟨R_sub, hcorr, -, hunion⟩ :=
      id_decomp_correspondence_of_relImage hε_sep hε_asym hRX hedX hRY hedY hR hedR
    ext ⟨x, y⟩
    simp only [enumGraph_def]
    constructor
    · intro hxy
      rw [hunion, Set.mem_iUnion] at hxy
      obtain ⟨m, p, hp_mem, hp_eq⟩ := hxy
      have hx_eq : p.1.1 = x := (Prod.ext_iff.mp hp_eq).1
      have hy_eq : p.2.1 = y := (Prod.ext_iff.mp hp_eq).2
      have hx_m : x ∈ relImage R_X (η (η.symm m)) := by simpa [hx_eq] using p.1.2
      have hy_m : y ∈ relImage R_Y (η (η.symm m)) := by simpa [hy_eq] using p.2.2
      rw [hfiber_X, Set.mem_singleton_iff] at hx_m
      rw [hfiber_Y, Set.mem_singleton_iff] at hy_m
      change y = η_Y (η_X.symm x)
      rw [hx_m, hy_m, Equiv.symm_apply_apply]
    · rintro (hy_eq : y = η_Y (η_X.symm x))
      subst hy_eq
      set i := η_X.symm x
      have hx_i : η_X i ∈ relImage R_X (η i) := by rw [hfiber_X]; exact Set.mem_singleton _
      obtain ⟨⟨y', hy'⟩, hmem_i⟩ := (hcorr (η i)).1 ⟨η_X i, hx_i⟩
      have hy'_eq : y' = η_Y i := by
        rw [hfiber_Y] at hy'
        exact Set.mem_singleton_iff.mp hy'
      rw [hunion]
      refine Set.mem_iUnion.mpr ⟨η i, ⟨(⟨η_X i, hx_i⟩, ⟨y', hy'⟩), hmem_i, ?_⟩⟩
      ext
      · simp [i]
      · simp [hy'_eq]
  obtain ⟨R₀, hR₀, hedR₀⟩ :=
    (exists_correspondence_and_id_decomp_of_isTotallyAsymmetric hε_sep hε_asym hMX hMY).2.2.1
  have hR₀_eq : R₀ = enumGraph η_X η_Y := h_all_eq R₀ hR₀ hedR₀
  have hopt : edistortion (enumGraph η_X η_Y) = 2 * correspondenceEGHDist X Y := by
    refine le_antisymm ?_ ?_
    · rw [correspondenceEGHDist_def, mul_comm,
        ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
      refine le_iInf₂ fun R' hR' ↦ ?_
      by_cases hlt : edistortion R' < ENNReal.ofReal (4 * ε)
      · rw [h_all_eq R' hR' hlt]
      · exact (hR₀_eq ▸ hedR₀).le.trans (not_lt.mp hlt)
    · rw [correspondenceEGHDist_def, mul_comm,
        ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
      exact iInf₂_le (enumGraph η_X η_Y) (isCorrespondence_enumGraph η_X η_Y)
  have hproj_dist : edist (coneProj hn a) (coneProj hn b) = correspondenceEGHDist X Y := by
    rw [coneProj_def, coneProj_def, edist_toGHCard]
  calc
    edist (coneProj hn a) (coneProj hn b) = correspondenceEGHDist X Y := hproj_dist
    _ = edistortion (enumGraph η_X η_Y) / 2 := by
        rw [hopt, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
    _ = edist (distVec η_X) (distVec η_Y) := by
        rw [edistortion_enumGraph, mul_comm,
          ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
    _ = edist a.1 b.1 := congrArg₂ edist ha_rep.symm hb_rep.symm

/-- Real-valued extended-distance equality on $U_\varepsilon(w) \cap C_n$:
`(edist (coneProj hn a) (coneProj hn b)).toReal = (edist a.1 b.1).toReal`. -/
theorem toReal_edist_coneProj_eq_of_edist_lt {I : Type u} [Nonempty I] {n : Cardinal.{u}}
    (hn : #I = n) {M : Type u} [MetricSpace M] [Nonempty M] (hM_card : #M = n)
    (hM_disc : IsTotallyDiscrete M) (hM_asym : IsTotallyAsymmetric M)
    {w : distanceCone I} (hw : coneProj hn w = toGHCard M hM_card)
    {ε : ℝ} (hε_sep : ε ≤ minSep M / 8) (hε_asym : ENNReal.ofReal ε < minEAsymm M / 8)
    {a b : distanceCone I} (ha : edist a.1 w.1 < ENNReal.ofReal ε)
    (hb : edist b.1 w.1 < ENNReal.ofReal ε) :
    (edist (coneProj hn a) (coneProj hn b)).toReal = (edist a.1 b.1).toReal :=
  congrArg ENNReal.toReal
    (edist_coneProj_eq_of_edist_lt hn hM_card hM_disc hM_asym hw hε_sep hε_asym ha hb)

/-- Subtype `Isometry` formulation of Theorem 2: restricting
`coneProj hn` to $U_\varepsilon(w) \cap C_n$ yields an `Isometry` into `GHCard n`. -/
theorem isometry_coneProj_restrict {I : Type u} [Nonempty I] {n : Cardinal.{u}} (hn : #I = n)
    {M : Type u} [MetricSpace M] [Nonempty M] (hM_card : #M = n)
    (hM_disc : IsTotallyDiscrete M) (hM_asym : IsTotallyAsymmetric M)
    {w : distanceCone I} (hw : coneProj hn w = toGHCard M hM_card)
    {ε : ℝ} (hε_sep : ε ≤ minSep M / 8) (hε_asym : ENNReal.ofReal ε < minEAsymm M / 8) :
    Isometry (fun a : {a : distanceCone I // edist a.1 w.1 < ENNReal.ofReal ε} ↦
      coneProj hn a.1) :=
  fun a b ↦ edist_coneProj_eq_of_edist_lt hn hM_card hM_disc hM_asym hw hε_sep hε_asym a.2 b.2

/-- Moduli-element formulation of Theorem 2: stated directly for
$p \in \mathcal{GH}_{[n]}$ whose canonical representative `p.1.Rep` is totally discrete and
totally asymmetric. -/
theorem edist_coneProj_eq_of_ghCard_isTotallyAsymmetric {I : Type u} [Nonempty I]
    {n : Cardinal.{u}} (hn : #I = n) (p : GHCard.{u} n)
    (hp_disc : IsTotallyDiscrete p.1.Rep) (hp_asym : IsTotallyAsymmetric p.1.Rep)
    {w : distanceCone I} (hw : coneProj hn w = p)
    {ε : ℝ} (hε_sep : ε ≤ minSep p.1.Rep / 8)
    (hε_asym : ENNReal.ofReal ε < minEAsymm p.1.Rep / 8)
    {a b : distanceCone I} (ha : edist a.1 w.1 < ENNReal.ofReal ε)
    (hb : edist b.1 w.1 < ENNReal.ofReal ε) :
    edist (coneProj hn a) (coneProj hn b) = edist a.1 b.1 :=
  edist_coneProj_eq_of_edist_lt hn (mem_ghCard_iff.mp p.2) hp_disc hp_asym
    (hw.trans (Subtype.ext p.1.toGHLe_rep.symm)) hε_sep hε_asym ha hb

end TheoremTwo

/-! ### Corollary 17: Finite-$n$ Surjectivity and Cone Interior -/

section CorollaryFinite

/-- Local isometry of $\pi : C \to \mathcal{M}_{[n]}$ for finite $n \ge 3$
(, first part). -/
theorem edist_coneProj_fin_eq_of_edist_lt {n : ℕ} [NeZero n]
    {M : Type} [MetricSpace M] [Nonempty M] (hM_card : #M = (n : Cardinal.{0}))
    (hM_disc : IsTotallyDiscrete M) (hM_asym : IsTotallyAsymmetric M)
    {w : distanceCone (Fin n)} (hw : coneProj (Cardinal.mk_fin n) w = toGHCard M hM_card)
    {ε : ℝ} (hε_sep : ε ≤ minSep M / 8) (hε_asym : ε < minAsymm M / 8)
    {a b : distanceCone (Fin n)} (ha : edist a.1 w.1 < ENNReal.ofReal ε)
    (hb : edist b.1 w.1 < ENNReal.ofReal ε) :
    edist (coneProj (Cardinal.mk_fin n) a) (coneProj (Cardinal.mk_fin n) b) = edist a.1 b.1 := by
  have hε_pos : 0 < ε := ENNReal.ofReal_pos.mp (bot_le.trans_lt ha)
  have hasym : ENNReal.ofReal ε < minEAsymm M / 8 := by
    have hfin : Finite M := Cardinal.lt_aleph0_iff_finite.mp (hM_card ▸ Cardinal.natCast_lt_aleph0)
    have : Fintype M := Fintype.ofFinite M
    rw [← ofReal_minAsymm_of_boundedSpace hM_disc.two_le_mk, ← ENNReal.ofReal_ofNat 8,
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hε_asym
  exact edist_coneProj_eq_of_edist_lt (Cardinal.mk_fin n) hM_card hM_disc hM_asym hw
    hε_sep hasym ha hb

/-- Surjectivity onto the open ball in $\mathcal{M}_{[n]}$ for finite $n \ge 3$ (lines 529–530 and
):
$\pi(U_\varepsilon(w) \cap C) = U_\varepsilon(M) \cap \mathcal{M}_{[n]}$. -/
theorem image_coneProj_fin_ball_eq_ghCard_ball {n : ℕ} [NeZero n]
    {M : Type} [MetricSpace M] [Nonempty M] (hM_card : #M = (n : Cardinal.{0}))
    (hM_disc : IsTotallyDiscrete M)
    {w : distanceCone (Fin n)} (hw : coneProj (Cardinal.mk_fin n) w = toGHCard M hM_card)
    {ε : ℝ} (hε_sep : ε ≤ minSep M / 8) :
    coneProj (Cardinal.mk_fin n) ''
      {a : distanceCone (Fin n) | edist a.1 w.1 < ENNReal.ofReal ε} =
    {p : GHCard.{0} (n : Cardinal.{0}) | edist p (toGHCard M hM_card) < ENNReal.ofReal ε} := by
  have _ := hM_disc.minSep_pos
  have hfin_M : Finite M := Cardinal.lt_aleph0_iff_finite.mp (hM_card ▸ Cardinal.natCast_lt_aleph0)
  let _ : Fintype M := Fintype.ofFinite M
  have hcard_M : Fintype.card M = n := by
    have hc : (Fintype.card M : Cardinal.{0}) = (n : Cardinal.{0}) := by
      rw [← Cardinal.mk_fintype, hM_card]
    exact Nat.cast_injective hc
  obtain ⟨η, hw_eq⟩ := (coneProj_eq_toGHCard_iff (Cardinal.mk_fin n) hM_card).mp hw
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨a, ha, rfl⟩
    rw [← hw]
    exact (edist_coneProj_le (Cardinal.mk_fin n) a w).trans_lt ha
  · have hε_pos : 0 < ε := ENNReal.ofReal_pos.mp (bot_le.trans_lt hp)
    let Z := p.1.Rep
    have hZ_card : #Z = (n : Cardinal.{0}) := mem_ghCard_iff.mp p.2
    have hfin_Z : Finite Z :=
      Cardinal.lt_aleph0_iff_finite.mp (hZ_card ▸ Cardinal.natCast_lt_aleph0)
    let _ : Fintype Z := Fintype.ofFinite Z
    have hcard_Z : Fintype.card Z = n := by
      have hc : (Fintype.card Z : Cardinal.{0}) = (n : Cardinal.{0}) := by
        rw [← Cardinal.mk_fintype, hZ_card]
      exact Nat.cast_injective hc
    have hMZ : correspondenceEGHDist M Z < ENNReal.ofReal ε := by
      have hp' : edist (toGHCard M hM_card) p < ENNReal.ofReal ε := by rwa [edist_comm]
      have hp_eq : p = toGHCard Z hZ_card := Subtype.ext p.1.toGHLe_rep.symm
      rwa [hp_eq, edist_toGHCard] at hp'
    obtain ⟨R, -, hR_opt⟩ := (exists_isClosed_isOptimalCorrespondence_and_ghRealization M Z).1
    have hedR_lt : edistortion R < ENNReal.ofReal (2 * ε) := by
      rw [hR_opt.2, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      exact ENNReal.mul_lt_mul_right two_ne_zero ENNReal.ofNat_ne_top hMZ
    have hε2 : ε ≤ minSep M / 2 := by linarith
    let f : M → Z := fun m ↦ (IsCorrespondence.nonempty_relImage hR_opt.1 m).choose
    have hf_mem : ∀ m : M, f m ∈ relImage R m :=
      fun m ↦ (IsCorrespondence.nonempty_relImage hR_opt.1 m).choose_spec
    have hf_inj : Function.Injective f := by
      intro m₁ m₂ hfm
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_relImage_of_edistortion_lt hε2 hedR_lt hne)
        (hf_mem m₁) (hfm ▸ hf_mem m₂)
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_M.trans hcard_Z.symm⟩
    have hfiber_single : ∀ (m : M) (z : Z), z ∈ relImage R m → z = f m := by
      intro m z hz
      obtain ⟨m', rfl⟩ := hf_bij.2 z
      have hm_eq : m' = m := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_relImage_of_edistortion_lt hε2 hedR_lt hne)
          (hf_mem m') hz
      subst hm_eq
      rfl
    let φ : M ≃ Z := Equiv.ofBijective f hf_bij
    let η_Z : Fin n ≃ Z := η.trans φ
    refine ⟨⟨distVec η_Z, distVec_mem_distanceCone η_Z⟩, ?_, ?_⟩
    · have hed_eq : edist (distVec η_Z) w.1 = edistortion R / 2 := by
        rw [edist_comm, hw_eq, edist_distVec_eq_half_mapEDistortion]
        congr 1
        have hgraph : {q : M × Z | q.2 = (η.symm.trans η_Z) q.1} = R := by
          ext ⟨m, z⟩
          simp only [Set.mem_ofPred_eq, η_Z, Equiv.trans_apply, Equiv.ofBijective_apply, φ]
          rw [η.apply_symm_apply]
          exact ⟨fun h ↦ h ▸ hf_mem m, fun hz ↦ hfiber_single m z hz⟩
        rw [← edistortion_graph_eq_mapEDistortion, hgraph]
      rw [hed_eq, hR_opt.2, mul_comm,
        ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
      exact hMZ
    · rw [coneProj_distVec (Cardinal.mk_fin n) hZ_card η_Z]
      exact Subtype.ext p.1.toGHLe_rep

/-- Interior-of-cone coordinate and triangle-slack bounds (, second part):
if $M$ is generic ($s(M), t(M), e(M) > 0$), $w \in \pi^{-1}(M)$, and
$0 < \varepsilon \le \min(s(M) / 8, t(M) / 6)$, then every vector $v \in U_\varepsilon(w)$ has
strictly positive coordinates and satisfies all triangle inequalities strictly (hence lies in
`distanceCone (Fin n)`). -/
theorem mem_distanceCone_of_edist_lt_of_isGenericMetricSpace {n : ℕ} [NeZero n]
    {M : Type} [MetricSpace M] [Nonempty M] (hM_card : #M = (n : Cardinal.{0}))
    (hM_gen : IsGenericMetricSpace M)
    {w : distanceCone (Fin n)} (hw : coneProj (Cardinal.mk_fin n) w = toGHCard M hM_card)
    {ε : ℝ} (hε_sep : ε ≤ minSep M / 8) (hε_tri : ε ≤ minTriangleSlack M / 6)
    {v : PairSpace (Fin n)} (hv : edist v w.1 < ENNReal.ofReal ε) :
    (∀ p : OffDiagSym2 (Fin n), 0 < v p) ∧
    (∀ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
      v.coord hik < v.coord hij + v.coord hjk) ∧
    v ∈ distanceCone (Fin n) := by
  have hε_pos : 0 < ε := ENNReal.ofReal_pos.mp (bot_le.trans_lt hv)
  have _ := hM_gen
  obtain ⟨η, hw_eq⟩ := (coneProj_eq_toGHCard_iff (Cardinal.mk_fin n) hM_card).mp hw
  have hpos : ∀ p : OffDiagSym2 (Fin n), 0 < v p := by
    intro p
    rcases OffDiagSym2.exists_eq_mkOfNe p with ⟨i, j, hij, rfl⟩
    have hcoord := PairSpace.abs_coord_sub_lt_two_mul_of_edist_lt_ofReal hv hij
    rw [hw_eq, distVec_coord] at hcoord
    have hsep : minSep M ≤ dist (η i) (η j) := minSep_le_dist (η.injective.ne hij)
    change 0 < v.coord hij
    linarith [abs_sub_lt_iff.mp hcoord]
  have htri : ∀ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
      v.coord hik < v.coord hij + v.coord hjk := by
    intro i j k hij hjk hik
    have hc_ij := PairSpace.abs_coord_sub_lt_two_mul_of_edist_lt_ofReal hv hij
    have hc_jk := PairSpace.abs_coord_sub_lt_two_mul_of_edist_lt_ofReal hv hjk
    have hc_ik := PairSpace.abs_coord_sub_lt_two_mul_of_edist_lt_ofReal hv hik
    rw [hw_eq, distVec_coord] at hc_ij hc_jk hc_ik
    have hslack : minTriangleSlack M ≤ dist (η i) (η j) + dist (η j) (η k) - dist (η i) (η k) :=
      minTriangleSlack_le ⟨η.injective.ne hij, η.injective.ne hjk, η.injective.ne hik.symm⟩
    linarith [abs_sub_lt_iff.mp hc_ij, abs_sub_lt_iff.mp hc_jk, abs_sub_lt_iff.mp hc_ik]
  exact ⟨hpos, htri, ⟨hpos, fun i j k hij hjk hik ↦ (htri i j k hij hjk hik).le⟩⟩

/-- Topological interior formulation in $\mathbb{R}^N$ (, second part):
under `PairSpace.linearEquivFinChooseTwo (Fin n)`, the image of $U_\varepsilon(w)$ lies inside
the topological `interior` of the finite metric cone $C \subseteq \mathbb{R}^N$. -/
theorem image_ball_subset_interior_finiteCone {n : ℕ} [NeZero n]
    {M : Type} [MetricSpace M] [Nonempty M] (hM_card : #M = (n : Cardinal.{0}))
    (hM_gen : IsGenericMetricSpace M)
    {w : distanceCone (Fin n)} (hw : coneProj (Cardinal.mk_fin n) w = toGHCard M hM_card)
    {ε : ℝ} (hε_sep : ε ≤ minSep M / 8) (hε_tri : ε ≤ minTriangleSlack M / 6) :
    PairSpace.linearEquivFinChooseTwo (Fin n) ''
      {v : PairSpace (Fin n) | edist v w.1 < ENNReal.ofReal ε} ⊆
    interior (PairSpace.linearEquivFinChooseTwo (Fin n) '' distanceCone (Fin n)) := by
  let e := PairSpace.linearEquivFinChooseTwo (Fin n)
  let N := (Fintype.card (Fin n)).choose 2
  let evalPair : OffDiagSym2 (Fin n) → (Fin N → ℝ) →ₗ[ℝ] ℝ := fun p ↦
    { toFun := fun q ↦ (e.symm q) p
      map_add' := fun q₁ q₂ ↦ by rw [map_add, PairSpace.add_apply]
      map_smul' := fun r q ↦ by
        rw [map_smul, PairSpace.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul] }
  let U_RN : Set (Fin N → ℝ) :=
    {q : Fin N → ℝ |
      (∀ p : OffDiagSym2 (Fin n), 0 < evalPair p q) ∧
      (∀ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        evalPair (OffDiagSym2.mkOfNe hik) q <
          evalPair (OffDiagSym2.mkOfNe hij) q + evalPair (OffDiagSym2.mkOfNe hjk) q)}
  have hU_open : IsOpen U_RN := by
    have hcont : ∀ p : OffDiagSym2 (Fin n), Continuous (evalPair p) := by
      intro p
      have hlin_eq : (evalPair p : (Fin N → ℝ) → ℝ) =
          fun q ↦ ∑ idx : Fin N, q idx * evalPair p (Pi.single idx 1) := by
        ext q
        have hq : q = ∑ idx : Fin N, q idx • Pi.single idx (1 : ℝ) := by
          ext idx'
          simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hq, map_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      rw [hlin_eq]
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_apply a).mul continuous_const).add ih
    have h1 : IsOpen {q : Fin N → ℝ | ∀ p : OffDiagSym2 (Fin n), 0 < evalPair p q} := by
      have heq : {q : Fin N → ℝ | ∀ p : OffDiagSym2 (Fin n), 0 < evalPair p q} =
          ⋂ p : OffDiagSym2 (Fin n), {q : Fin N → ℝ | 0 < evalPair p q} := by ext q; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun p ↦ isOpen_lt continuous_const (hcont p)
    have h2 : IsOpen {q : Fin N → ℝ |
        ∀ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
          evalPair (OffDiagSym2.mkOfNe hik) q <
            evalPair (OffDiagSym2.mkOfNe hij) q + evalPair (OffDiagSym2.mkOfNe hjk) q} := by
      have heq : {q : Fin N → ℝ |
          ∀ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
            evalPair (OffDiagSym2.mkOfNe hik) q <
              evalPair (OffDiagSym2.mkOfNe hij) q + evalPair (OffDiagSym2.mkOfNe hjk) q} =
          ⋂ (t : Fin n × Fin n × Fin n),
            if hne : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 then
              {q : Fin N → ℝ |
                evalPair (OffDiagSym2.mkOfNe hne.2.2) q <
                  evalPair (OffDiagSym2.mkOfNe hne.1) q +
                    evalPair (OffDiagSym2.mkOfNe hne.2.1) q}
            else Set.univ := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        refine ⟨fun h ⟨i, j, k⟩ ↦ ?_, fun h i j k hij hjk hik ↦ ?_⟩
        · split_ifs with hne
          · exact h i j k hne.1 hne.2.1 hne.2.2
          · trivial
        · have hne : i ≠ j ∧ j ≠ k ∧ i ≠ k := ⟨hij, hjk, hik⟩
          have hijk := h (i, j, k)
          rw [dite_eq_left hne] at hijk
          exact hijk
      rw [heq]
      refine isOpen_iInter_of_finite fun t ↦ ?_
      split_ifs with hne
      · exact isOpen_lt (hcont _) ((hcont _).add (hcont _))
      · exact isOpen_univ
    exact h1.inter h2
  have hball_sub : e '' {v : PairSpace (Fin n) | edist v w.1 < ENNReal.ofReal ε} ⊆ U_RN := by
    rintro _ ⟨v, hv, rfl⟩
    have hmem := mem_distanceCone_of_edist_lt_of_isGenericMetricSpace hM_card hM_gen hw
      hε_sep hε_tri hv
    refine ⟨fun p ↦ ?_, fun i j k hij hjk hik ↦ ?_⟩
    · change 0 < (e.symm (e v)) p
      rw [LinearEquiv.symm_apply_apply]
      exact hmem.1 p
    · change (e.symm (e v)) (OffDiagSym2.mkOfNe hik) <
        (e.symm (e v)) (OffDiagSym2.mkOfNe hij) + (e.symm (e v)) (OffDiagSym2.mkOfNe hjk)
      rw [LinearEquiv.symm_apply_apply]
      exact hmem.2.1 i j k hij hjk hik
  have hU_sub_cone : U_RN ⊆ e '' distanceCone (Fin n) := by
    intro q hq
    refine ⟨e.symm q, ⟨hq.1, fun i j k hij hjk hik ↦ (hq.2 i j k hij hjk hik).le⟩,
      e.apply_symm_apply q⟩
  exact hball_sub.trans (interior_maximal hU_sub_cone hU_open)

end CorollaryFinite

end
end

end Papers.arxiv_2203_02904
