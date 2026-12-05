module

/- Source paper attribution (adapted work):
   Adapted from: Alejandro Illanes, Verónica Martínez-de-la-Vega,
   Jorge M. Martínez-Montejano, Daria Michalik, "Diagonals separating the square of a continuum",
   arXiv:2212.09893 (v1), https://arxiv.org/abs/2212.09893.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import PaperLib.Topology.Connected.Decomposability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# No Sufficiency for Decomposability in Diagonal Separation

This module formalizes Section 2 of Alejandro Illanes, Verónica Martínez-de-la-Vega,
Jorge M. Martínez-Montejano, and Daria Michalik, *Diagonals separating the square of a continuum*
(`arXiv:2212.09893v1`), proving that decomposability does not suffice for the complement of the
diagonal in the square of a non-arc continuum to be continuumwise connected:

1. **Arc-like continua and diagonal intersection**: every continuum `K ⊆ X × X` containing `(p, q)`
   and `(q, p)` for `p ≠ q` in an arc-like metric space `X` meets the diagonal `Set.diagonal X`
   (`Papers.arxiv_2212_09893.arcLike_inter_diagonal_nonempty`), so `(Set.diagonal X)ᶜ` is never
   continuumwise connected
   (`Papers.arxiv_2212_09893.not_isContinuumwiseConnected_compl_diagonal_of_isArcLike`).
2. **Closed topologist's sine curve**: `Papers.arxiv_2212_09893.topologistSineCurve` and its
   subspace `Papers.arxiv_2212_09893.TopologistSineSpace` form a compact, connected, nontrivial
   metric space that is decomposable
   (`Papers.arxiv_2212_09893.isDecomposable_topologistSineSpace`), fails to be locally connected
   and hence is not a topological arc
   (`Papers.arxiv_2212_09893.not_isTopologicalArc_topologistSineSpace`), and is arc-like
   (`Papers.arxiv_2212_09893.isArcLike_topologistSineSpace`).
3. **Refutation of sufficiency**: combining these yields a decomposable non-arc metric continuum
   whose square minus the diagonal is not continuumwise connected
   (`Papers.arxiv_2212_09893.no_sufficiency_question_dos`).

## Main declarations

- `Papers.arxiv_2212_09893.arcLike_inter_diagonal_nonempty`,
  `Papers.arxiv_2212_09893.not_isContinuumwiseConnected_compl_diagonal_of_isArcLike`.
- `Papers.arxiv_2212_09893.topologistSineCurve`,
  `Papers.arxiv_2212_09893.topologistSineCurve_def`,
  `Papers.arxiv_2212_09893.mem_topologistSineCurve_iff`,
  `Papers.arxiv_2212_09893.TopologistSineSpace`,
  `Papers.arxiv_2212_09893.isCompact_topologistSineCurve`,
  `Papers.arxiv_2212_09893.instCompactSpaceTopologistSineSpace`,
  `Papers.arxiv_2212_09893.isConnected_topologistSineCurve`,
  `Papers.arxiv_2212_09893.instConnectedSpaceTopologistSineSpace`,
  `Papers.arxiv_2212_09893.instNontrivialTopologistSineSpace`.
- `Papers.arxiv_2212_09893.isDecomposable_topologistSineSpace`,
  `Papers.arxiv_2212_09893.not_isTopologicalArc_topologistSineSpace`,
  `Papers.arxiv_2212_09893.isArcLike_topologistSineSpace`,
  `Papers.arxiv_2212_09893.not_isContinuumwiseConnected_compl_diagonal_topologistSineSpace`,
  `Papers.arxiv_2212_09893.no_sufficiency_question_dos`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2212.09893v1`), Section 2
  (`No Sufficiency`, lines 162–194):
  - : `Papers.arxiv_2212_09893.arcLike_inter_diagonal_nonempty`.
  - :
    `Papers.arxiv_2212_09893.not_isContinuumwiseConnected_compl_diagonal_of_isArcLike`.
  -  (non-sufficiency via the $\sin(1/x)$-curve):
    `Papers.arxiv_2212_09893.topologistSineCurve`,
    `Papers.arxiv_2212_09893.TopologistSineSpace`,
    `Papers.arxiv_2212_09893.isCompact_topologistSineCurve`,
    `Papers.arxiv_2212_09893.isConnected_topologistSineCurve`,
    `Papers.arxiv_2212_09893.isDecomposable_topologistSineSpace`,
    `Papers.arxiv_2212_09893.not_isTopologicalArc_topologistSineSpace`,
    `Papers.arxiv_2212_09893.isArcLike_topologistSineSpace`,
    `Papers.arxiv_2212_09893.not_isContinuumwiseConnected_compl_diagonal_topologistSineSpace`,
    `Papers.arxiv_2212_09893.no_sufficiency_question_dos`.

## Formalization Notes

None for Section 2 (compiled text).
-/

public section

namespace Papers.arxiv_2212_09893

open TopologicalSpace

open scoped Topology

section ArcLikeDiagonal

open Set

/-- If `X` is an arc-like metric space and `p ≠ q` in `X`, then every continuum `K ⊆ X × X`
containing `(p, q)` and `(q, p)` intersects the diagonal `Set.diagonal X`. -/
theorem arcLike_inter_diagonal_nonempty {X : Type*} [MetricSpace X] (hX : Metric.IsArcLike X)
    {p q : X} (hpq : p ≠ q) {K : Set (X × X)} (hK : IsContinuum K)
    (hp : (p, q) ∈ K) (hq : (q, p) ∈ K) :
    (K ∩ Set.diagonal X).Nonempty := by
  by_contra h_empty
  let d : X × X → ℝ := fun z ↦ dist z.1 z.2
  have hd_cont : Continuous d := continuous_fst.dist continuous_snd
  obtain ⟨z₀, hz₀K, hz₀_min⟩ :=
    hK.isCompact.exists_isMinOn hK.nonempty hd_cont.continuousOn
  set m : ℝ := d z₀
  have hm_pos : 0 < m := dist_pos.mpr <| by
    by_cases hz0 : z₀ = (p, q)
    · exact hz0 ▸ hpq
    · exact fun hzd ↦ h_empty ⟨z₀, hz₀K, Set.mem_diagonal_iff.mpr hzd⟩
  have hm_le : ∀ z ∈ K, m ≤ dist z.1 z.2 := fun z hz ↦ hz₀_min hz
  obtain ⟨f, hf⟩ := (Metric.isArcLike_iff.mp hX).2.2.2 (m / 2) (half_pos hm_pos)
  obtain ⟨_, hf_cont, _, hf_diam⟩ := Metric.isEpsilonMap_iff.mp hf
  have hf_ne : ∀ z ∈ K, f z.1 ≠ f z.2 := by
    intro z hz hfz
    have hbdd : Bornology.IsBounded (f ⁻¹' {f z.1}) := (hf_diam (f z.1)).1
    have hz1 : z.1 ∈ f ⁻¹' {f z.1} := rfl
    have hz2 : z.2 ∈ f ⁻¹' {f z.1} := Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hfz.symm)
    have hle := (Metric.dist_le_diam_of_mem hbdd hz1 hz2).trans_lt (hf_diam (f z.1)).2
    linarith [hm_le z hz]
  let g : X × X → ℝ := fun z ↦ (f z.1 : ℝ) - (f z.2 : ℝ)
  have hg_cont : Continuous g :=
    ((continuous_subtype_val.comp hf_cont).comp continuous_fst).sub
      ((continuous_subtype_val.comp hf_cont).comp continuous_snd)
  have hg_pre : IsPreconnected (g '' K) := hK.isPreconnected.image g hg_cont.continuousOn
  have hg_ne_zero : ∀ z ∈ K, g z ≠ 0 :=
    fun z hz hgz ↦ hf_ne z hz (Subtype.ext (sub_eq_zero.mp hgz))
  have h0_mem : (0 : ℝ) ∈ g '' K := by
    have hgp : g (p, q) ∈ g '' K := Set.mem_image_of_mem g hp
    have hgq : g (q, p) ∈ g '' K := Set.mem_image_of_mem g hq
    have hneg : g (q, p) = -g (p, q) := by simp only [g]; ring
    rcases le_total (0 : ℝ) (g (p, q)) with hpos | hneg_le
    · exact hg_pre.ordConnected.out hgq hgp ⟨by linarith, hpos⟩
    · exact hg_pre.ordConnected.out hgp hgq ⟨hneg_le, by linarith⟩
  obtain ⟨z, hzK, hgz⟩ := h0_mem
  exact hg_ne_zero z hzK hgz

/-- For every arc-like metric space `X`, the complement `(Set.diagonal X)ᶜ` of the diagonal in
`X × X` is not continuumwise connected. -/
theorem not_isContinuumwiseConnected_compl_diagonal_of_isArcLike {X : Type*} [MetricSpace X]
    (hX : Metric.IsArcLike X) :
    ¬ IsContinuumwiseConnected (Set.diagonal X)ᶜ := by
  intro hcw
  have : Nontrivial X := hX.nontrivial
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  have hp_mem : (p, q) ∈ (Set.diagonal X)ᶜ :=
    Set.mem_compl (fun h ↦ hpq (Set.mem_diagonal_iff.mp h))
  have hq_mem : (q, p) ∈ (Set.diagonal X)ᶜ :=
    Set.mem_compl (fun h ↦ hpq.symm (Set.mem_diagonal_iff.mp h))
  obtain ⟨K, hK, hpK, hqK, hK_sub⟩ :=
    (isContinuumwiseConnected_iff.mp hcw) (p, q) hp_mem (q, p) hq_mem
  obtain ⟨z, hzK, hz_diag⟩ := arcLike_inter_diagonal_nonempty hX hpq hK hpK hqK
  exact hK_sub hzK hz_diag

end ArcLikeDiagonal

section TopologistSineCurve

open Set

/-- The closed topologist's sine curve
$(\{0\} \times [-1, 1]) \cup \{(x, \sin(1 / x)) \mid x \in (0, 1]\} \subseteq \mathbb{R}^2$. -/
@[expose]
def topologistSineCurve : Set (ℝ × ℝ) :=
  {p | p.1 = 0 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1} ∪
    {p | p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 = Real.sin (1 / p.1)}

/-- Defining formula for `Papers.arxiv_2212_09893.topologistSineCurve`. -/
lemma topologistSineCurve_def :
    topologistSineCurve =
      {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1} ∪
        {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 = Real.sin (1 / p.1)} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2212_09893.topologistSineCurve`. -/
@[simp, grind =]
lemma mem_topologistSineCurve_iff {p : ℝ × ℝ} :
    p ∈ topologistSineCurve ↔
      (p.1 = 0 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1) ∨
        (p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 = Real.sin (1 / p.1)) :=
  Iff.rfl

/-- The closed topologist's sine curve as a metric subspace of $\mathbb{R}^2$. -/
abbrev TopologistSineSpace : Type :=
  topologistSineCurve

private lemma isClosed_topologistSineCurve : IsClosed topologistSineCurve := by
  rw [← closure_subset_iff_isClosed]
  rintro ⟨x, y⟩ hxy
  have hBox : topologistSineCurve ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨a, b⟩ (⟨rfl, hb⟩ | ⟨⟨ha0, ha1⟩, hb⟩)
    · exact ⟨⟨le_rfl, zero_le_one⟩, hb⟩
    · dsimp at ha0 ha1 hb
      exact ⟨⟨ha0.le, ha1⟩, hb ▸ Real.neg_one_le_sin _, hb ▸ Real.sin_le_one _⟩
  have hxyBox : (x, y) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    (isClosed_Icc.prod isClosed_Icc).closure_subset_iff.mpr hBox hxy
  rcases eq_or_lt_of_le hxyBox.1.1 with rfl | hx_pos
  · exact Or.inl ⟨rfl, hxyBox.2⟩
  · refine Or.inr ⟨⟨hx_pos, hxyBox.1.2⟩, ?_⟩
    have hSinCont : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 - Real.sin (1 / p.1)) (x, y) := by
      refine continuousAt_snd.sub (Real.continuous_sin.continuousAt.comp ?_)
      exact continuousAt_const.div continuousAt_fst hx_pos.ne'
    let S : Set (ℝ × ℝ) := {p | p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 = Real.sin (1 / p.1)}
    have hMemSine : (x, y) ∈ closure S := by
      rw [mem_closure_iff] at hxy ⊢
      intro U hU hxyU
      have hU' : IsOpen (U ∩ (Ioi (0 : ℝ) ×ˢ univ)) := hU.inter (isOpen_Ioi.prod isOpen_univ)
      obtain ⟨q, ⟨hqU, hq0, _⟩, hqL | hqS⟩ := hxy _ hU' ⟨hxyU, hx_pos, trivial⟩
      · exact absurd hqL.1 hq0.ne'
      · exact ⟨q, hqU, hqS⟩
    have hZero : (x, y).2 - Real.sin (1 / (x, y).1) = 0 := by
      by_contra hne
      have hNear : (fun p : ℝ × ℝ ↦ p.2 - Real.sin (1 / p.1)) ⁻¹' {0}ᶜ ∈ 𝓝 (x, y) :=
        hSinCont.preimage_mem_nhds (isOpen_ne.mem_nhds hne)
      obtain ⟨q, hq1, hq2⟩ := (mem_closure_iff_nhds.mp hMemSine) _ hNear
      exact hq1 (sub_eq_zero.mpr hq2.2)
    exact sub_eq_zero.mp hZero

/-- The closed topologist's sine curve `topologistSineCurve` is compact in `ℝ × ℝ`. -/
theorem isCompact_topologistSineCurve : IsCompact topologistSineCurve := by
  have hSub : topologistSineCurve ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨a, b⟩ (⟨rfl, hb⟩ | ⟨⟨ha0, ha1⟩, hb⟩)
    · exact ⟨⟨le_rfl, zero_le_one⟩, hb⟩
    · dsimp at ha0 ha1 hb
      exact ⟨⟨ha0.le, ha1⟩, hb ▸ Real.neg_one_le_sin _, hb ▸ Real.sin_le_one _⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_topologistSineCurve hSub

/-- `TopologistSineSpace` is a compact topological space. -/
instance instCompactSpaceTopologistSineSpace : CompactSpace TopologistSineSpace :=
  isCompact_iff_compactSpace.mp isCompact_topologistSineCurve

private lemma limitSegment_subset_closure_sineGraph {c : ℝ} (hc : 0 < c) :
    {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1} ⊆
      closure {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) c ∧ p.2 = Real.sin (1 / p.1)} := by
  rintro ⟨x, y⟩ ⟨rfl, hy1, hy2⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((max (1 / c) (1 / ε) + Real.pi / 2) / (2 * Real.pi))
  set θ : ℝ := Real.arcsin y
  have hθ_lo : -(Real.pi / 2) ≤ θ := Real.neg_pi_div_two_le_arcsin y
  have hpi : 0 < Real.pi := Real.pi_pos
  set d : ℝ := θ + ((N + 1 : ℕ) : ℝ) * (2 * Real.pi)
  have hN_mul : max (1 / c) (1 / ε) + Real.pi / 2 < (N : ℝ) * (2 * Real.pi) :=
    (div_lt_iff₀ (by positivity)).mp hN
  have hd_gt : max (1 / c) (1 / ε) < d := by
    have hN1 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hmul : (N : ℝ) * (2 * Real.pi) ≤ ((N + 1 : ℕ) : ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hN1 (by positivity)
    dsimp only [d]
    linarith
  have hd_pos : 0 < d :=
    lt_trans (lt_of_lt_of_le (one_div_pos.mpr hc) (le_max_left _ _)) hd_gt
  refine ⟨(1 / d, Real.sin (1 / (1 / d))), ?_, ?_⟩
  · refine ⟨⟨one_div_pos.mpr hd_pos, ?_⟩, rfl⟩
    have hc_inv : 1 / c < d := lt_of_le_of_lt (le_max_left _ _) hd_gt
    exact ((one_div_lt hd_pos hc).mpr hc_inv).le
  · have hsin : Real.sin (1 / (1 / d)) = y := by
      rw [one_div_one_div]
      dsimp only [d]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_arcsin hy1 hy2]
    rw [hsin, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos (one_div_pos.mpr hd_pos)]
    have hε_inv : 1 / ε < d := lt_of_le_of_lt (le_max_right _ _) hd_gt
    exact (one_div_lt hd_pos hε).mpr hε_inv

private lemma isConnected_limitSegment_union_sineGraph {c : ℝ} (hc : 0 < c) :
    IsConnected ({p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1} ∪
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) c ∧ p.2 = Real.sin (1 / p.1)}) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) c ∧ p.2 = Real.sin (1 / p.1)}
  have hImg : (fun x : ℝ ↦ (x, Real.sin (1 / x))) '' Set.Ioc (0 : ℝ) c = S := by
    ext ⟨x, y⟩
    simp only [S, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
    exact ⟨fun ⟨t, ht, htx, hty⟩ ↦ ⟨htx ▸ ht, hty.symm.trans (by rw [htx])⟩,
      fun ⟨hx, hy⟩ ↦ ⟨x, hx, rfl, hy.symm⟩⟩
  have hCont : ContinuousOn (fun x : ℝ ↦ (x, Real.sin (1 / x))) (Set.Ioc (0 : ℝ) c) := by
    refine continuousOn_id.prodMk (Real.continuous_sin.comp_continuousOn ?_)
    exact continuousOn_const.div continuousOn_id fun x hx ↦ hx.1.ne'
  have hS_conn : IsConnected S := by
    rw [← hImg]
    exact (isConnected_Ioc hc).image _ hCont
  exact hS_conn.subset_closure Set.subset_union_right
    (Set.union_subset (limitSegment_subset_closure_sineGraph hc) subset_closure)

/-- The closed topologist's sine curve `topologistSineCurve` is connected in `ℝ × ℝ`. -/
theorem isConnected_topologistSineCurve : IsConnected topologistSineCurve := by
  rw [topologistSineCurve_def]
  exact isConnected_limitSegment_union_sineGraph zero_lt_one

/-- `TopologistSineSpace` is a connected topological space. -/
instance instConnectedSpaceTopologistSineSpace : ConnectedSpace TopologistSineSpace :=
  isConnected_iff_connectedSpace.mp isConnected_topologistSineCurve

/-- `TopologistSineSpace` is nontrivial, witnessed by `(0, 0) ≠ (1, Real.sin 1)`. -/
instance instNontrivialTopologistSineSpace : Nontrivial TopologistSineSpace := by
  refine ⟨⟨(0, 0), Or.inl ⟨rfl, by norm_num, by norm_num⟩⟩,
    ⟨(1, Real.sin 1), Or.inr ⟨⟨zero_lt_one, le_rfl⟩, by simp only [div_one]⟩⟩, fun h ↦ ?_⟩
  have h1 : (0 : ℝ) = 1 := congrArg (fun p : TopologistSineSpace ↦ p.1.1) h
  norm_num at h1

/-- `TopologistSineSpace` is decomposable, witnessed by `{p | p.1.1 ≤ 1 / 2}` and
`{p | 1 / 2 ≤ p.1.1}`. -/
theorem isDecomposable_topologistSineSpace : IsDecomposable TopologistSineSpace := by
  let A : Set TopologistSineSpace := {p | p.1.1 ≤ 1 / 2}
  let B : Set TopologistSineSpace := {p | 1 / 2 ≤ p.1.1}
  let p0 : TopologistSineSpace := ⟨(0, 0), Or.inl ⟨rfl, by norm_num, by norm_num⟩⟩
  let p1 : TopologistSineSpace :=
    ⟨(1, Real.sin 1), Or.inr ⟨⟨zero_lt_one, le_rfl⟩, by simp only [div_one]⟩⟩
  have hA_closed : IsClosed A :=
    isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const
  have hB_closed : IsClosed B :=
    isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)
  have hA_ne : A.Nonempty := ⟨p0, show (0 : ℝ) ≤ 1 / 2 by norm_num⟩
  have hB_ne : B.Nonempty := ⟨p1, show (1 / 2 : ℝ) ≤ 1 by norm_num⟩
  have hA_pre : Subtype.val '' A =
      {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1} ∪
        {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧ p.2 = Real.sin (1 / p.1)} := by
    ext ⟨x, y⟩
    simp only [A, mem_image, mem_ofPred_eq, Subtype.exists, mem_topologistSineCurve_iff,
      mem_union, mem_Ioc]
    constructor
    · rintro ⟨⟨a, b⟩, ha_curve, ha_le, hab⟩
      rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
      rcases ha_curve with ⟨hx0, hy⟩ | ⟨⟨hx0, _⟩, hy⟩
      · exact Or.inl ⟨hx0, hy⟩
      · exact Or.inr ⟨⟨hx0, ha_le⟩, hy⟩
    · rintro (⟨hx0, hy⟩ | ⟨⟨hx0, hx_le⟩, hy⟩)
      · exact ⟨(0, y), Or.inl ⟨rfl, hy⟩, by norm_num, Prod.ext hx0.symm rfl⟩
      · exact ⟨(x, y), Or.inr ⟨⟨hx0, hx_le.trans (by norm_num)⟩, hy⟩, hx_le, rfl⟩
  have hA_conn : IsConnected A := by
    refine ⟨hA_ne, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, hA_pre]
    exact (isConnected_limitSegment_union_sineGraph (by norm_num)).isPreconnected
  let φ : Icc (1 / 2 : ℝ) 1 → TopologistSineSpace := fun x ↦
    ⟨((x : ℝ), Real.sin (1 / (x : ℝ))),
      Or.inr ⟨⟨lt_of_lt_of_le (by norm_num) x.2.1, x.2.2⟩, rfl⟩⟩
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk (continuous_subtype_val.prodMk ?_) _
    exact Real.continuous_sin.comp (continuous_const.div continuous_subtype_val
      fun x ↦ (lt_of_lt_of_le (by norm_num) x.2.1).ne')
  have hφ_rng : range φ = B := by
    ext p
    simp only [φ, mem_range, B, mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2.1
    · intro hp
      rcases p.2 with ⟨hp0, _⟩ | ⟨⟨_, hp1⟩, hpy⟩
      · linarith
      · refine ⟨⟨p.1.1, hp, hp1⟩, Subtype.ext ?_⟩
        exact Prod.ext rfl hpy.symm
  have hB_conn : IsConnected B := by
    rw [← hφ_rng]
    have : ConnectedSpace (Icc (1 / 2 : ℝ) 1) :=
      isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
    exact isConnected_range hφ_cont
  refine ⟨inferInstance, inferInstance, A, B, ⟨hA_ne, hA_closed.isCompact, hA_conn⟩,
    ⟨hB_ne, hB_closed.isCompact, hB_conn⟩, ?_, ?_, ?_⟩
  · intro hA_univ
    have hp1_mem : p1 ∈ A := hA_univ.symm ▸ mem_univ p1
    have hle : (1 : ℝ) ≤ 1 / 2 := hp1_mem
    norm_num at hle
  · intro hB_univ
    have hp0_mem : p0 ∈ B := hB_univ.symm ▸ mem_univ p0
    have hle : (1 / 2 : ℝ) ≤ 0 := hp0_mem
    norm_num at hle
  · ext p
    simp only [A, B, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total p.1.1 (1 / 2)

private lemma locallyConnectedSpace_unitInterval : LocallyConnectedSpace unitInterval := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨Metric.ball x ε, hball, Metric.isOpen_ball, Metric.mem_ball_self hε,
    ⟨x, Metric.mem_ball_self hε⟩, ?_⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, isPreconnected_iff_ordConnected,
    Set.ordConnected_def]
  rintro a ⟨u, hu, rfl⟩ b ⟨v, hv, rfl⟩ z hz
  have hz_mem : z ∈ unitInterval := ⟨u.2.1.trans hz.1, hz.2.trans v.2.2⟩
  refine ⟨⟨z, hz_mem⟩, ?_, rfl⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hu hv ⊢
  rw [abs_sub_lt_iff] at hu hv ⊢
  exact ⟨by linarith [hz.2, hv.1], by linarith [hz.1, hu.2]⟩

/-- `TopologistSineSpace` is not a topological arc (since it fails to be locally connected at
`(0, 0)`). -/
theorem not_isTopologicalArc_topologistSineSpace :
    ¬ IsTopologicalArc TopologistSineSpace := by
  intro harc
  obtain ⟨e⟩ := isTopologicalArc_iff.mp harc
  let p0 : TopologistSineSpace := ⟨(0, 0), Or.inl ⟨rfl, by norm_num, by norm_num⟩⟩
  let W : Set TopologistSineSpace := Metric.ball p0 (1 / 2)
  have hW_nhds : e.symm ⁻¹' W ∈ 𝓝 (e p0) := by
    have hWo : IsOpen W := Metric.isOpen_ball
    have hp0W : p0 ∈ W := Metric.mem_ball_self (by norm_num)
    exact e.symm.continuous.continuousAt.preimage_mem_nhds
      (by simpa only [Homeomorph.symm_apply_apply] using hWo.mem_nhds hp0W)
  obtain ⟨V, hVW, hVo, heV, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      locallyConnectedSpace_unitInterval (e p0) (e.symm ⁻¹' W) hW_nhds
  let U : Set TopologistSineSpace := e ⁻¹' V
  have hUW : U ⊆ W := fun p hp ↦ by
    have hpe : e.symm (e p) ∈ W := hVW hp
    simpa only [Homeomorph.symm_apply_apply] using hpe
  have hUo : IsOpen U := hVo.preimage e.continuous
  have hp0U : p0 ∈ U := heV
  have hUc : IsConnected U := by
    have hpre : e.symm '' V = U := e.toEquiv.image_symm_eq_preimage V
    rw [← hpre]
    exact hVc.image e.symm e.symm.continuous.continuousOn
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo p0 hp0U
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (1 / (2 * Real.pi * δ)))
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hN_ge1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < N := lt_trans zero_lt_one hN_ge1
  let c : ℝ := 1 / (2 * Real.pi * (N : ℝ) + Real.pi / 2)
  have hc_denom_pos : 0 < 2 * Real.pi * (N : ℝ) + Real.pi / 2 := by positivity
  have hc_pos : 0 < c := one_div_pos.mpr hc_denom_pos
  have hc_le1 : c ≤ 1 := by
    rw [div_le_one hc_denom_pos]
    nlinarith
  have hsin_c : Real.sin (1 / c) = 1 := by
    have harg : 1 / c = Real.pi / 2 + (N : ℝ) * (2 * Real.pi) := by
      dsimp only [c]
      rw [one_div_one_div]
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hU_ne_c : ∀ p ∈ U, p.1.1 ≠ c := by
    intro p hpU hpc
    have hp_ball : dist p p0 < 1 / 2 := hUW hpU
    have hp_snd : p.1.2 = 1 := by
      rcases p.2 with ⟨hp0, _⟩ | ⟨_, hpy⟩
      · linarith [hc_pos, hp0, hpc]
      · rw [hpy, hpc, hsin_c]
    have hdist_ge : (1 : ℝ) ≤ dist p p0 := by
      rw [Subtype.dist_eq, Prod.dist_eq]
      refine le_trans ?_ (le_max_right _ _)
      rw [hp_snd, Real.dist_eq, sub_zero, abs_one]
    linarith
  let x1 : ℝ := 1 / (2 * Real.pi * (N : ℝ))
  have hx1_pos : 0 < x1 := by positivity
  have hx1_le1 : x1 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hx1_lt_delta : x1 < δ := by
    have hN_gt : 1 / (2 * Real.pi * δ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hdiv : 1 / (2 * Real.pi * (N : ℝ)) < δ := by
      rw [div_lt_iff₀ (by positivity)] at hN_gt ⊢
      linarith
    exact hdiv
  have hsin_x1 : Real.sin (1 / x1) = 0 := by
    have harg : 1 / x1 = (0 : ℝ) + (N : ℝ) * (2 * Real.pi) := by
      dsimp only [x1]
      rw [one_div_one_div]
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  let q1 : TopologistSineSpace := ⟨(x1, 0), Or.inr ⟨⟨hx1_pos, hx1_le1⟩, hsin_x1.symm⟩⟩
  have hq1_U : q1 ∈ U := by
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
    simp only [q1, p0, dist_self, Real.dist_eq, sub_zero, abs_of_pos hx1_pos,
      max_eq_left hx1_pos.le]
    exact hx1_lt_delta
  have hc_lt_x1 : c < x1 := by
    dsimp only [c, x1]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  let O1 : Set TopologistSineSpace := {p | p.1.1 < c}
  let O2 : Set TopologistSineSpace := {p | c < p.1.1}
  have hO1 : IsOpen O1 := isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
  have hO2 : IsOpen O2 := isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
  have hcov : U ⊆ O1 ∪ O2 := fun p hpU ↦ lt_or_gt_of_ne (hU_ne_c p hpU)
  obtain ⟨z, _, hz1, hz2⟩ := hUc.isPreconnected O1 O2 hO1 hO2 hcov
    ⟨p0, hp0U, hc_pos⟩ ⟨q1, hq1_U, hc_lt_x1⟩
  dsimp only [O1, O2, mem_ofPred_eq] at hz1 hz2
  exact lt_asymm hz1 hz2

/-- `TopologistSineSpace` is arc-like (`Metric.IsArcLike`). -/
theorem isArcLike_topologistSineSpace : Metric.IsArcLike TopologistSineSpace := by
  refine Metric.isArcLike_iff.mpr ⟨inferInstance, inferInstance, inferInstance, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (1 / ε))
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hN_ge1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN_eps : 1 / ε < N := lt_of_le_of_lt (le_max_right _ _) hN
  let a : ℝ := 1 / (2 * Real.pi * (N : ℝ) + Real.pi / 2)
  have ha_denom_pos : 0 < 2 * Real.pi * (N : ℝ) + Real.pi / 2 := by positivity
  have ha_pos : 0 < a := one_div_pos.mpr ha_denom_pos
  have ha_lt1 : a < 1 := by
    rw [div_lt_one ha_denom_pos]
    nlinarith
  have ha_lt_eps : a < ε := by
    have ha_inv : 1 / ε < 2 * Real.pi * (N : ℝ) + Real.pi / 2 := by nlinarith
    exact (one_div_lt ha_denom_pos hε).mpr ha_inv
  have hsin_a : Real.sin (1 / a) = 1 := by
    have harg : 1 / a = Real.pi / 2 + (N : ℝ) * (2 * Real.pi) := by
      dsimp only [a]
      rw [one_div_one_div]
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  let g0 : TopologistSineSpace → ℝ :=
    fun p ↦ if p.1.1 ≤ a then p.1.2 else 1 + (p.1.1 - a) / (1 - a)
  have hg0_cont : Continuous g0 := by
    refine Continuous.if_le (continuous_snd.comp continuous_subtype_val) ?_
      (continuous_fst.comp continuous_subtype_val) continuous_const fun p hp ↦ ?_
    · refine continuous_const.add ((continuous_fst.comp continuous_subtype_val |>.sub
        continuous_const).div_const _)
    · have hp_snd : p.1.2 = 1 := by
        rcases p.2 with ⟨hp0, _⟩ | ⟨_, hpy⟩
        · linarith [ha_pos, hp0, hp]
        · rw [hpy, hp, hsin_a]
      rw [hp_snd, hp, sub_self, zero_div, add_zero]
  have hp_fst_bounds : ∀ p : TopologistSineSpace, 0 ≤ p.1.1 ∧ p.1.1 ≤ 1 := fun p ↦ by
    rcases p.2 with ⟨hp0, _⟩ | ⟨⟨hp0, hp1⟩, _⟩
    · exact ⟨hp0.ge, hp0.le.trans zero_le_one⟩
    · exact ⟨hp0.le, hp1⟩
  have hp_snd_bounds : ∀ p : TopologistSineSpace, p.1.2 ∈ Icc (-1 : ℝ) 1 := fun p ↦ by
    rcases p.2 with ⟨_, hy⟩ | ⟨_, hpy⟩
    · exact hy
    · exact ⟨hpy ▸ Real.neg_one_le_sin _, hpy ▸ Real.sin_le_one _⟩
  have hg0_mem : ∀ p : TopologistSineSpace, g0 p ∈ Icc (-1 : ℝ) 2 := fun p ↦ by
    dsimp only [g0]
    split_ifs with hpa
    · have hy := hp_snd_bounds p
      exact ⟨hy.1, hy.2.trans (by norm_num)⟩
    · have hgt : a < p.1.1 := lt_of_not_ge hpa
      have h1a : 0 < 1 - a := sub_pos.mpr ha_lt1
      have hp1 : p.1.1 ≤ 1 := (hp_fst_bounds p).2
      have hdiv_nonneg : 0 ≤ (p.1.1 - a) / (1 - a) := div_nonneg (sub_nonneg.mpr hgt.le) h1a.le
      have hdiv_le1 : (p.1.1 - a) / (1 - a) ≤ 1 := (div_le_one h1a).mpr (sub_le_sub_right hp1 a)
      exact ⟨by linarith, by linarith⟩
  let g1 : TopologistSineSpace → Icc (-1 : ℝ) 2 := fun p ↦ ⟨g0 p, hg0_mem p⟩
  have hg1_cont : Continuous g1 := Continuous.subtype_mk hg0_cont hg0_mem
  let e : Icc (-1 : ℝ) 2 ≃ₜ unitInterval := iccHomeomorphUnitInterval (by norm_num : (-1 : ℝ) < 2)
  let f : TopologistSineSpace → unitInterval := e ∘ g1
  refine ⟨f, Metric.isEpsilonMap_iff.mpr ⟨hε, e.continuous.comp hg1_cont, ?_,
    fun t ↦ ⟨isCompact_univ.isBounded.subset (Set.subset_univ _), ?_⟩⟩⟩
  · intro t
    set y : ℝ := (e.symm t : ℝ)
    have hy_mem : y ∈ Icc (-1 : ℝ) 2 := (e.symm t).2
    have hex_p : ∃ p : TopologistSineSpace, g0 p = y := by
      rcases le_or_gt y 1 with hy_le1 | hy_gt1
      · refine ⟨⟨(0, y), Or.inl ⟨rfl, hy_mem.1, hy_le1⟩⟩, ?_⟩
        simp only [g0, ha_pos.le, ↓reduceIte]
      · set x : ℝ := a + (y - 1) * (1 - a)
        have hx_gt_a : a < x := by nlinarith [sub_pos.mpr ha_lt1, sub_pos.mpr hy_gt1]
        have hx_pos : 0 < x := lt_trans ha_pos hx_gt_a
        have hx_le1 : x ≤ 1 := by
          have hy2 : y ≤ 2 := hy_mem.2
          have h1a : 0 ≤ 1 - a := (sub_pos.mpr ha_lt1).le
          nlinarith
        refine ⟨⟨(x, Real.sin (1 / x)), Or.inr ⟨⟨hx_pos, hx_le1⟩, rfl⟩⟩, ?_⟩
        have hnot : ¬ x ≤ a := not_le.mpr hx_gt_a
        simp only [g0, hnot, ↓reduceIte]
        have h1a_ne : 1 - a ≠ 0 := (sub_pos.mpr ha_lt1).ne'
        dsimp only [x]
        field_simp [h1a_ne]
        ring
    obtain ⟨p, hp⟩ := hex_p
    refine ⟨p, ?_⟩
    have hg1_eq : g1 p = e.symm t := Subtype.ext hp
    simp only [f, Function.comp_apply, hg1_eq, e.apply_symm_apply]
  · set y : ℝ := (e.symm t : ℝ)
    have hdiam_le : Metric.diam (f ⁻¹' {t}) ≤ a := by
      refine Metric.diam_le_of_forall_dist_le ha_pos.le fun p1 hp1 p2 hp2 ↦ ?_
      have hp1_eq : g0 p1 = y := by
        have h1 : g1 p1 = e.symm t := e.injective (by
          simpa only [f, Function.comp_apply, mem_preimage, mem_singleton_iff,
            e.apply_symm_apply] using hp1)
        exact congrArg Subtype.val h1
      have hp2_eq : g0 p2 = y := by
        have h2 : g1 p2 = e.symm t := e.injective (by
          simpa only [f, Function.comp_apply, mem_preimage, mem_singleton_iff,
            e.apply_symm_apply] using hp2)
        exact congrArg Subtype.val h2
      rcases le_or_gt y 1 with hy_le1 | hy_gt1
      · have h_of_le1 : ∀ p : TopologistSineSpace, g0 p = y → p.1.1 ≤ a ∧ p.1.2 = y := by
          intro p hp
          by_cases hpa : p.1.1 ≤ a
          · refine ⟨hpa, ?_⟩
            simpa only [g0, hpa, ↓reduceIte] using hp
          · exfalso
            have hgt : a < p.1.1 := lt_of_not_ge hpa
            have h1a : 0 < 1 - a := sub_pos.mpr ha_lt1
            have hdiv_pos : 0 < (p.1.1 - a) / (1 - a) := div_pos (sub_pos.mpr hgt) h1a
            have hgp : 1 < g0 p := by
              simp only [g0, hpa, ↓reduceIte]
              linarith
            linarith
        obtain ⟨hp1a, hp1y⟩ := h_of_le1 p1 hp1_eq
        obtain ⟨hp2a, hp2y⟩ := h_of_le1 p2 hp2_eq
        have hp1_nonneg : 0 ≤ p1.1.1 := (hp_fst_bounds p1).1
        have hp2_nonneg : 0 ≤ p2.1.1 := (hp_fst_bounds p2).1
        rw [Subtype.dist_eq, Prod.dist_eq, hp1y, hp2y, dist_self, max_eq_left dist_nonneg,
          Real.dist_eq, abs_le]
        exact ⟨by linarith, by linarith⟩
      · have h_of_gt1 : ∀ p : TopologistSineSpace, g0 p = y →
            a < p.1.1 ∧ p.1.1 = a + (y - 1) * (1 - a) := by
          intro p hp
          by_cases hpa : p.1.1 ≤ a
          · exfalso
            have hp_snd : p.1.2 ≤ 1 := (hp_snd_bounds p).2
            have hgp : g0 p ≤ 1 := by
              simpa only [g0, hpa, ↓reduceIte] using hp_snd
            linarith
          · have hgt : a < p.1.1 := lt_of_not_ge hpa
            have h1a_ne : 1 - a ≠ 0 := (sub_pos.mpr ha_lt1).ne'
            have hgp : 1 + (p.1.1 - a) / (1 - a) = y := by
              simpa only [g0, hpa, ↓reduceIte] using hp
            refine ⟨hgt, ?_⟩
            field_simp [h1a_ne] at hgp
            linarith
        obtain ⟨hp1_gt, hp1_x⟩ := h_of_gt1 p1 hp1_eq
        obtain ⟨hp2_gt, hp2_x⟩ := h_of_gt1 p2 hp2_eq
        have hx_eq : p1.1.1 = p2.1.1 := hp1_x.trans hp2_x.symm
        have hp1_y : p1.1.2 = Real.sin (1 / p1.1.1) := by
          rcases p1.2 with ⟨hp0, _⟩ | ⟨_, hpy⟩
          · linarith
          · exact hpy
        have hp2_y : p2.1.2 = Real.sin (1 / p2.1.1) := by
          rcases p2.2 with ⟨hp0, _⟩ | ⟨_, hpy⟩
          · linarith
          · exact hpy
        have hp_eq : p1 = p2 := Subtype.ext (Prod.ext hx_eq (by rw [hp1_y, hp2_y, hx_eq]))
        rw [hp_eq, dist_self]
        exact ha_pos.le
    exact lt_of_le_of_lt hdiam_le ha_lt_eps

/-- The complement `(Set.diagonal TopologistSineSpace)ᶜ` in the square of the closed topologist's
sine curve is not continuumwise connected. -/
theorem not_isContinuumwiseConnected_compl_diagonal_topologistSineSpace :
    ¬ IsContinuumwiseConnected (Set.diagonal TopologistSineSpace)ᶜ :=
  not_isContinuumwiseConnected_compl_diagonal_of_isArcLike isArcLike_topologistSineSpace

/-- Decomposability does not suffice for continuumwise connectedness of the complement of the
diagonal: there exists a decomposable non-arc compact connected nontrivial metric space `X` such
that `(Set.diagonal X)ᶜ` is not continuumwise connected. -/
theorem no_sufficiency_question_dos :
    ∃ (X : Type) (_ : MetricSpace X),
      CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧
        ¬ IsTopologicalArc X ∧ IsDecomposable X ∧
        ¬ IsContinuumwiseConnected (Set.diagonal X)ᶜ :=
  ⟨TopologistSineSpace, inferInstance, inferInstance, inferInstance, inferInstance,
    not_isTopologicalArc_topologistSineSpace, isDecomposable_topologistSineSpace,
    not_isContinuumwiseConnected_compl_diagonal_topologistSineSpace⟩

end TopologistSineCurve

end Papers.arxiv_2212_09893
