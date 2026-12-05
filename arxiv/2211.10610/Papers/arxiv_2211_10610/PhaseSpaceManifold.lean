/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iuliu Lazaroiu, "On the slow roll
   expansion of one-field cosmological models", arXiv:2211.10610 (v1),
   https://arxiv.org/abs/2211.10610, DOI: https://doi.org/10.1016/j.nuclphysb.2024.116466.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2211_10610.ModelDefs

import PaperLib.Analysis.Calculus.EvenSmoothFactorization
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Regular Phase-Space Submanifolds as Smooth 1D Embedded Manifolds with Boundary

This file proves the 1D smooth extension lemma along endpoints of non-degenerate intervals and
establishes that every smooth graph `{ (x, v x) | x ∈ J }` over a non-degenerate interval `J`
carries a `C^∞` 1-dimensional manifold-with-boundary structure (`EuclideanHalfSpace 1`) smoothly
embedded into phase space `ℝ × ℝ`. Consequently every smooth nonvanishing graph is an
`IsRegularSubmanifold`, and we also exhibit a non-graph regular submanifold `{0} ×ˢ Set.Ioo 1 2`.

## Main declarations

* `exists_contDiffOn_open_eqOn`: local `C^∞` extension of a smooth function on any non-degenerate
  interval `J ⊂ ℝ` to an open neighborhood of any point `x₀ ∈ J` (including boundary endpoints).
* `exists_smoothEmbedding_graph`: every smooth graph over a non-degenerate interval `J` admits a
  `C^∞` `EuclideanHalfSpace 1` manifold structure smoothly embedded into `ℝ × ℝ`.
* `isRegularSubmanifold_graph`: every graph of a smooth nonvanishing speed function `v : J → ℝ^×`
  over a non-degenerate interval `J` is an `IsRegularSubmanifold`.
* `isRegularSubmanifold_vertical_Ioo`: non-graph witness `{0} ×ˢ Set.Ioo 1 2` is an
  `IsRegularSubmanifold`.

## Source correspondence

* `single.tex` (`sec:models`, Definition of regular 1D submanifolds
  and Proposition `prop:cO`, `single.tex:892–926`).
-/

public section

namespace Papers.arxiv_2211_10610

open Set
open scoped ContDiff Manifold Topology

/-! ### 1. Smooth extension from non-degenerate intervals to open neighborhoods -/

private noncomputable def zeroExtendLeft (x₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  by classical exact if x₀ ≤ t then f t else 0

private lemma zeroExtendLeft_of_le {x₀ t : ℝ} (ht : x₀ ≤ t) (f : ℝ → ℝ) :
    zeroExtendLeft x₀ f t = f t := by
  classical simp [zeroExtendLeft, ht]

private lemma zeroExtendLeft_of_lt {x₀ t : ℝ} (ht : t < x₀) (f : ℝ → ℝ) :
    zeroExtendLeft x₀ f t = 0 := by
  classical simp [zeroExtendLeft, not_le.mpr ht]

private lemma hasDerivWithinAt_zeroExtendLeft {x₀ b : ℝ} (hx₀b : x₀ < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ico x₀ b))
    (hf0 : f x₀ = 0) (hf1 : derivWithin f (Set.Ico x₀ b) x₀ = 0)
    {t : ℝ} (ht : t ∈ Set.Iio b) :
    HasDerivWithinAt (zeroExtendLeft x₀ f)
      (zeroExtendLeft x₀ (derivWithin f (Set.Ico x₀ b)) t) (Set.Iio b) t := by
  rcases lt_trichotomy t x₀ with hlt | hteq | hgt
  · rw [zeroExtendLeft_of_lt hlt]
    refine (hasDerivWithinAt_const t (Set.Iio b) (0 : ℝ)).congr_of_eventuallyEq ?_
      (zeroExtendLeft_of_lt hlt f)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with y hy
    exact zeroExtendLeft_of_lt hy f
  · rw [hteq, zeroExtendLeft_of_le le_rfl, hf1]
    have hleft : HasDerivWithinAt (zeroExtendLeft x₀ f) 0 (Set.Iic x₀) x₀ := by
      refine (hasDerivWithinAt_const x₀ (Set.Iic x₀) (0 : ℝ)).congr (fun y hy ↦ ?_)
        (by rw [zeroExtendLeft_of_le le_rfl, hf0])
      rcases lt_or_eq_of_le hy with hy_lt | rfl
      · exact zeroExtendLeft_of_lt hy_lt f
      · rw [zeroExtendLeft_of_le le_rfl, hf0]
    have hright : HasDerivWithinAt (zeroExtendLeft x₀ f) 0 (Set.Ico x₀ b) x₀ := by
      have hd := ((hf.differentiableOn (by simp)) x₀ ⟨le_rfl, hx₀b⟩).hasDerivWithinAt
      rw [hf1] at hd
      exact hd.congr (fun y hy ↦ zeroExtendLeft_of_le hy.1 f)
        (zeroExtendLeft_of_le le_rfl f)
    have hunion : Set.Iic x₀ ∪ Set.Ico x₀ b = Set.Iio b := by
      ext y
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ico, Set.mem_Iio]
      constructor
      · rintro (hy | hy)
        · exact hy.trans_lt hx₀b
        · exact hy.2
      · intro hy
        rcases le_or_gt y x₀ with hy' | hy'
        · exact Or.inl hy'
        · exact Or.inr ⟨hy'.le, hy⟩
    rw [← hunion]
    exact hleft.union hright
  · rw [zeroExtendLeft_of_le hgt.le]
    have hd_within :
        HasDerivWithinAt f (derivWithin f (Set.Ico x₀ b) t) (Set.Ico x₀ b) t :=
      ((hf.differentiableOn (by simp)) t ⟨hgt.le, ht⟩).hasDerivWithinAt
    have hnhds : Set.Ico x₀ b ∈ 𝓝 t :=
      mem_nhds_iff.mpr ⟨Set.Ioo x₀ b, Set.Ioo_subset_Ico_self, isOpen_Ioo, ⟨hgt, ht⟩⟩
    have hd_at := (hd_within.hasDerivAt hnhds).hasDerivWithinAt (s := Set.Iio b)
    refine hd_at.congr_of_eventuallyEq ?_ (zeroExtendLeft_of_le hgt.le f)
    have hIoo : Set.Ioo x₀ b ∈ 𝓝[Set.Iio b] t :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hgt, ht⟩)
    filter_upwards [hIoo] with y hy
    exact zeroExtendLeft_of_le hy.1.le f

private lemma contDiffOn_nat_zeroExtendLeft {x₀ b : ℝ} (hx₀b : x₀ < b) :
    ∀ (n : ℕ) (f : ℝ → ℝ),
      ContDiffOn ℝ ∞ f (Set.Ico x₀ b) →
      (∀ k : ℕ, iteratedDerivWithin k f (Set.Ico x₀ b) x₀ = 0) →
      ContDiffOn ℝ (n : ℕ∞ω) (zeroExtendLeft x₀ f) (Set.Iio b) := by
  have hS_nondeg : IsNondegInterval (Set.Ico x₀ b) :=
    (isNondegInterval_def _).mpr ⟨ordConnected_Ico,
      ⟨x₀, ⟨le_rfl, hx₀b⟩, (x₀ + b) / 2, ⟨by linarith, by linarith⟩, by linarith⟩⟩
  have hS_ud : UniqueDiffOn ℝ (Set.Ico x₀ b) := hS_nondeg.uniqueDiffOn
  intro n
  induction n with
  | zero =>
    intro f hf hflat
    rw [Nat.cast_zero, contDiffOn_zero]
    intro t ht
    have hf0 : f x₀ = 0 := by simpa [iteratedDerivWithin_zero] using hflat 0
    have hf1 : derivWithin f (Set.Ico x₀ b) x₀ = 0 := by
      simpa [iteratedDerivWithin_one] using hflat 1
    exact (hasDerivWithinAt_zeroExtendLeft hx₀b hf hf0 hf1 ht).continuousWithinAt
  | succ n ih =>
    intro f hf hflat
    have hf0 : f x₀ = 0 := by simpa [iteratedDerivWithin_zero] using hflat 0
    have hf1 : derivWithin f (Set.Ico x₀ b) x₀ = 0 := by
      simpa [iteratedDerivWithin_one] using hflat 1
    have hhas : ∀ t ∈ Set.Iio b,
        HasDerivWithinAt (zeroExtendLeft x₀ f)
          (zeroExtendLeft x₀ (derivWithin f (Set.Ico x₀ b)) t) (Set.Iio b) t :=
      fun t ht ↦ hasDerivWithinAt_zeroExtendLeft hx₀b hf hf0 hf1 ht
    have hdiff : DifferentiableOn ℝ (zeroExtendLeft x₀ f) (Set.Iio b) :=
      fun t ht ↦ (hhas t ht).differentiableWithinAt
    have hderiv_eq : EqOn (deriv (zeroExtendLeft x₀ f))
        (zeroExtendLeft x₀ (derivWithin f (Set.Ico x₀ b))) (Set.Iio b) := by
      intro t ht
      have hda := (hhas t ht).hasDerivAt (isOpen_Iio.mem_nhds ht)
      exact hda.deriv
    have hDf_cd : ContDiffOn ℝ ∞ (derivWithin f (Set.Ico x₀ b)) (Set.Ico x₀ b) :=
      hf.derivWithin hS_ud (by simp)
    have hDf_flat : ∀ k : ℕ,
        iteratedDerivWithin k (derivWithin f (Set.Ico x₀ b)) (Set.Ico x₀ b) x₀ = 0 := by
      intro k
      rw [← iteratedDerivWithin_succ']
      exact hflat (k + 1)
    have hcd_deriv : ContDiffOn ℝ (n : ℕ∞ω) (deriv (zeroExtendLeft x₀ f)) (Set.Iio b) :=
      (ih _ hDf_cd hDf_flat).congr hderiv_eq
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
    refine ⟨hdiff, ?_, hcd_deriv⟩
    intro hn
    exact absurd hn (by simp)

private lemma exists_contDiffOn_open_eqOn_left {J : Set ℝ} {v : ℝ → ℝ} {x₀ : ℝ}
    (hJ : IsNondegInterval J) (hv : ContDiffOn ℝ ∞ v J) (hx₀ : x₀ ∈ J)
    (hleft : ∀ y ∈ J, x₀ ≤ y) :
    ∃ U : Set ℝ, IsOpen U ∧ x₀ ∈ U ∧
      ∃ v_ext : ℝ → ℝ, ContDiffOn ℝ ∞ v_ext U ∧ EqOn v_ext v (J ∩ U) := by
  obtain ⟨b, hb, hbx₀⟩ := hJ.nontrivial.exists_ne x₀
  have hx₀b : x₀ < b := lt_of_le_of_ne (hleft b hb) hbx₀.symm
  let S : Set ℝ := Set.Ico x₀ b
  have hS_sub : S ⊆ J := Set.Ico_subset_Icc_self.trans (hJ.ordConnected.out hx₀ hb)
  have hS_nondeg : IsNondegInterval S :=
    (isNondegInterval_def _).mpr ⟨ordConnected_Ico,
      ⟨x₀, ⟨le_rfl, hx₀b⟩, (x₀ + b) / 2, ⟨by linarith, by linarith⟩, by linarith⟩⟩
  have hS_ud : UniqueDiffOn ℝ S := hS_nondeg.uniqueDiffOn
  have hvS : ContDiffOn ℝ ∞ v S := hv.mono hS_sub
  obtain ⟨g, hg, hg_deriv⟩ :=
    ContDiff.exists_contDiff_iteratedDeriv_zero (fun k ↦ iteratedDerivWithin k v S x₀)
  let g₀ : ℝ → ℝ := fun t ↦ g (t - x₀)
  have hg₀ : ContDiff ℝ ∞ g₀ := hg.comp (contDiff_id.sub contDiff_const)
  let h : ℝ → ℝ := fun t ↦ v t - g₀ t
  have hh_cd : ContDiffOn ℝ ∞ h S := hvS.sub hg₀.contDiffOn
  have hh_flat : ∀ k : ℕ, iteratedDerivWithin k h S x₀ = 0 := by
    intro k
    have hx₀S : x₀ ∈ S := ⟨le_rfl, hx₀b⟩
    have hsub := iteratedDerivWithin_sub (n := k) hx₀S hS_ud
      ((hvS.contDiffWithinAt hx₀S).of_le (by simp))
      ((hg₀.contDiffWithinAt (s := S) (x := x₀)).of_le (by simp))
    change iteratedDerivWithin k h S x₀ =
      iteratedDerivWithin k v S x₀ - iteratedDerivWithin k g₀ S x₀ at hsub
    have hg₀_eq : iteratedDerivWithin k g₀ S x₀ = iteratedDerivWithin k v S x₀ := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hS_ud
        ((hg₀.contDiffAt (x := x₀)).of_le (by simp)) hx₀S]
      have hcomp := congrFun (iteratedDeriv_comp_sub_const (n := k) (f := g) (s := x₀)) x₀
      rw [hcomp, sub_self, hg_deriv k]
    rw [hsub, hg₀_eq, sub_self]
  have hext_cd : ContDiffOn ℝ ∞ (zeroExtendLeft x₀ h) (Set.Iio b) :=
    contDiffOn_infty.mpr fun n ↦ contDiffOn_nat_zeroExtendLeft hx₀b n h hh_cd hh_flat
  refine ⟨Set.Iio b, isOpen_Iio, hx₀b, fun t ↦ zeroExtendLeft x₀ h t + g₀ t,
    hext_cd.add hg₀.contDiffOn, fun t ht ↦ ?_⟩
  dsimp only
  rw [zeroExtendLeft_of_le (hleft t ht.1)]
  dsimp only [h]
  ring

/-- Local `C^∞` extension of a smooth function on any non-degenerate interval `J ⊂ ℝ` to an
open neighborhood of any point `x₀ ∈ J` (interior or boundary endpoint). -/
theorem exists_contDiffOn_open_eqOn {J : Set ℝ} {v : ℝ → ℝ} {x₀ : ℝ}
    (hJ : IsNondegInterval J) (hv : ContDiffOn ℝ ∞ v J) (hx₀ : x₀ ∈ J) :
    ∃ U : Set ℝ, IsOpen U ∧ x₀ ∈ U ∧
      ∃ v_ext : ℝ → ℝ, ContDiffOn ℝ ∞ v_ext U ∧ EqOn v_ext v (J ∩ U) := by
  by_cases hint : x₀ ∈ interior J
  · exact ⟨interior J, isOpen_interior, hint, v, hv.mono interior_subset, fun _ _ ↦ rfl⟩
  · have hside : (∀ y ∈ J, x₀ ≤ y) ∨ (∀ y ∈ J, y ≤ x₀) := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨⟨a, ha, ha_lt⟩, ⟨b, hb, hb_lt⟩⟩
      have hIoo : Set.Ioo a b ⊆ J := Set.Ioo_subset_Icc_self.trans (hJ.ordConnected.out ha hb)
      exact hint (interior_maximal hIoo isOpen_Ioo ⟨ha_lt, hb_lt⟩)
    rcases hside with hleft | hright
    · exact exists_contDiffOn_open_eqOn_left hJ hv hx₀ hleft
    · let J' : Set ℝ := Neg.neg '' J
      have hJ' : IsNondegInterval J' := by
        refine (isNondegInterval_def _).mpr ⟨⟨?_⟩, hJ.nontrivial.image neg_injective⟩
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hz1, hz2⟩
        refine ⟨-z, hJ.ordConnected.out hb ha ⟨by linarith, by linarith⟩, neg_neg z⟩
      let v' : ℝ → ℝ := fun t ↦ v (-t)
      have hv' : ContDiffOn ℝ ∞ v' J' := by
        refine hv.comp contDiff_neg.contDiffOn ?_
        rintro _ ⟨y, hy, rfl⟩
        simpa using hy
      have hx₀' : -x₀ ∈ J' := ⟨x₀, hx₀, rfl⟩
      have hleft' : ∀ y ∈ J', -x₀ ≤ y := by
        rintro _ ⟨y, hy, rfl⟩
        exact neg_le_neg (hright y hy)
      obtain ⟨U', hU', hx₀U', v'_ext, hv'_ext, heq'⟩ :=
        exists_contDiffOn_open_eqOn_left hJ' hv' hx₀' hleft'
      refine ⟨Neg.neg ⁻¹' U', hU'.preimage continuous_neg, hx₀U',
        fun t ↦ v'_ext (-t), hv'_ext.comp contDiff_neg.contDiffOn (mapsTo_preimage _ _),
        fun t ht ↦ ?_⟩
      have hmem : -t ∈ J' ∩ U' := ⟨⟨t, ht.1, rfl⟩, ht.2⟩
      simpa [v'] using heq' hmem

/-! ### 2. Smooth manifold structure and graph embedding into phase space -/

private noncomputable def mkCodChart {S U T : Set ℝ} (hS : IsOpen S) (hT : IsOpen T)
    (hSU : S ⊆ U) {v_ext : ℝ → ℝ} (hv_ext : ContDiffOn ℝ ∞ v_ext U)
    {g g_inv : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g S) (hg_inv : ContDiffOn ℝ ∞ g_inv T)
    (hmap : MapsTo g S T) (hmap_inv : MapsTo g_inv T S)
    (hleft : LeftInvOn g_inv g S) (hright : RightInvOn g_inv g T) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) where
  toFun p := (g p.1, p.2 - v_ext p.1)
  invFun q := (g_inv q.1, q.2 + v_ext (g_inv q.1))
  source := S ×ˢ Set.univ
  target := T ×ˢ Set.univ
  map_source' p hp := ⟨hmap hp.1, trivial⟩
  map_target' q hq := ⟨hmap_inv hq.1, trivial⟩
  left_inv' p hp := by
    apply Prod.ext
    · exact hleft hp.1
    · rw [hleft hp.1]; ring
  right_inv' q hq := by
    apply Prod.ext
    · exact hright hq.1
    · ring
  open_source := hS.prod isOpen_univ
  open_target := hT.prod isOpen_univ
  continuousOn_toFun :=
    (hg.continuousOn.comp (continuous_fst.continuousOn (s := S ×ˢ Set.univ))
      (fun _ hp ↦ hp.1)).prodMk
      ((continuous_snd.continuousOn (s := S ×ˢ Set.univ)).sub
        ((hv_ext.mono hSU).continuousOn.comp
          (continuous_fst.continuousOn (s := S ×ˢ Set.univ)) (fun _ hp ↦ hp.1)))
  continuousOn_invFun :=
    (hg_inv.continuousOn.comp (continuous_fst.continuousOn (s := T ×ˢ Set.univ))
      (fun _ hq ↦ hq.1)).prodMk
      ((continuous_snd.continuousOn (s := T ×ˢ Set.univ)).add
        ((hv_ext.mono hSU).continuousOn.comp
          (hg_inv.continuousOn.comp (continuous_fst.continuousOn (s := T ×ˢ Set.univ))
            (fun _ hq ↦ hq.1))
          (fun _ hq ↦ hmap_inv hq.1)))

private lemma mkCodChart_mem_maximalAtlas {S U T : Set ℝ} (hS : IsOpen S) (hT : IsOpen T)
    (hSU : S ⊆ U) {v_ext : ℝ → ℝ} (hv_ext : ContDiffOn ℝ ∞ v_ext U)
    {g g_inv : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g S) (hg_inv : ContDiffOn ℝ ∞ g_inv T)
    (hmap : MapsTo g S T) (hmap_inv : MapsTo g_inv T S)
    (hleft : LeftInvOn g_inv g S) (hright : RightInvOn g_inv g T) :
    mkCodChart hS hT hSU hv_ext hg hg_inv hmap hmap_inv hleft hright ∈
      IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ) := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · rw [contMDiffOn_iff_contDiffOn]
    exact (hg.comp (contDiff_fst.contDiffOn (s := S ×ˢ Set.univ)) (fun _ hp ↦ hp.1)).prodMk
      ((contDiff_snd.contDiffOn (s := S ×ˢ Set.univ)).sub
        ((hv_ext.mono hSU).comp (contDiff_fst.contDiffOn (s := S ×ˢ Set.univ))
          (fun _ hp ↦ hp.1)))
  · rw [contMDiffOn_iff_contDiffOn]
    exact (hg_inv.comp (contDiff_fst.contDiffOn (s := T ×ˢ Set.univ)) (fun _ hq ↦ hq.1)).prodMk
      ((contDiff_snd.contDiffOn (s := T ×ˢ Set.univ)).add
        (((hv_ext.mono hSU).comp hg_inv hmap_inv).comp
          (contDiff_fst.contDiffOn (s := T ×ˢ Set.univ)) (fun _ hq ↦ hq.1)))

private lemma isImmersionAt_graph_of_chart {J : Set ℝ} {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ ∞ v J)
    [ChartedSpace (EuclideanHalfSpace 1) J]
    [IsManifold (modelWithCornersEuclideanHalfSpace 1) ∞ J]
    {x₀ : J}
    {U S T : Set ℝ} (hS : IsOpen S) (hT : IsOpen T)
    (hx₀S : x₀.1 ∈ S) (hSU : S ⊆ U)
    {v_ext : ℝ → ℝ} (hv_ext : ContDiffOn ℝ ∞ v_ext U) (heqv : EqOn v_ext v (J ∩ U))
    (g g_inv : ℝ → ℝ) (hg : ContDiffOn ℝ ∞ g S) (hg_inv : ContDiffOn ℝ ∞ g_inv T)
    (hmap : MapsTo g S T) (hmap_inv : MapsTo g_inv T S)
    (hleft : LeftInvOn g_inv g S) (hright : RightInvOn g_inv g T)
    (e₀ : OpenPartialHomeomorph J (EuclideanHalfSpace 1))
    (he₀_src : x₀ ∈ e₀.source)
    (he₀_atlas : e₀ ∈ IsManifold.maximalAtlas (modelWithCornersEuclideanHalfSpace 1) ∞ J)
    (he₀_eq : ∀ y ∈ e₀.source, (e₀ y).val 0 = g y.1) :
    Manifold.IsImmersionAtOfComplement ℝ (modelWithCornersEuclideanHalfSpace 1)
      (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞ (fun x : J ↦ (x.1, v x.1)) x₀ := by
  let domChart : OpenPartialHomeomorph J (EuclideanHalfSpace 1) :=
    e₀.restrOpen (Subtype.val ⁻¹' S) (hS.preimage continuous_subtype_val)
  let codChart := mkCodChart hS hT hSU hv_ext hg hg_inv hmap hmap_inv hleft hright
  have hdom_atlas :
      domChart ∈ IsManifold.maximalAtlas (modelWithCornersEuclideanHalfSpace 1) ∞ J := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn domChart ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas he₀_atlas).mono Set.inter_subset_left
    · exact (contMDiffOn_symm_of_mem_maximalAtlas he₀_atlas).mono Set.inter_subset_left
  have hcod_atlas := mkCodChart_mem_maximalAtlas hS hT hSU hv_ext hg hg_inv hmap hmap_inv
    hleft hright
  have hf_cont : ContinuousAt (fun x : J ↦ (x.1, v x.1)) x₀ :=
    continuousAt_subtype_val.prodMk
      (continuousOn_iff_continuous_domRestrict.mp hv.continuousOn).continuousAt
  let eqv : (EuclideanSpace ℝ (Fin 1) × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hf_cont eqv domChart codChart
    ⟨he₀_src, hx₀S⟩ (show (x₀.1, v x₀.1) ∈ codChart.source from ⟨hx₀S, trivial⟩)
    hdom_atlas hcod_atlas ?_
  intro u hu
  let y : J := (domChart.extend (modelWithCornersEuclideanHalfSpace 1)).symm u
  have hy_mem : y ∈ domChart.source := by
    have hmem := (domChart.extend (modelWithCornersEuclideanHalfSpace 1)).map_target hu
    rwa [OpenPartialHomeomorph.extend_source] at hmem
  have hy_e₀ : y ∈ e₀.source := hy_mem.1
  have hy_S : y.1 ∈ S := hy_mem.2
  have hu_eq : (e₀ y).val = u := by
    have hr := (domChart.extend (modelWithCornersEuclideanHalfSpace 1)).right_inv hu
    change (modelWithCornersEuclideanHalfSpace 1) (domChart y) = u at hr
    rw [OpenPartialHomeomorph.coe_restrOpen, modelWithCornersEuclideanHalfSpace_apply] at hr
    exact hr
  have hv_eq : v y.1 = v_ext y.1 := (heqv ⟨y.2, hSU hy_S⟩).symm
  dsimp only [Function.comp_def]
  change codChart (y.1, v y.1) = eqv (u, 0)
  have hcod_val : codChart (y.1, v y.1) = (g y.1, v y.1 - v_ext y.1) := rfl
  have heqv_val : eqv (u, 0) = (u 0, 0) := rfl
  rw [hcod_val, heqv_val]
  apply Prod.ext
  · rw [← he₀_eq y hy_e₀, hu_eq]
  · rw [hv_eq, sub_self]

private lemma smoothEmbedding_of_charted_J {J : Set ℝ} {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v J)
    [ChartedSpace (EuclideanHalfSpace 1) J]
    [IsManifold (modelWithCornersEuclideanHalfSpace 1) ∞ J]
    (himm : Manifold.IsImmersionOfComplement ℝ (modelWithCornersEuclideanHalfSpace 1)
      (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞ (fun x : J ↦ (x.1, v x.1))) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 1) { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 }),
      IsManifold (modelWithCornersEuclideanHalfSpace 1) ∞ { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 } ∧
        Manifold.IsSmoothEmbedding (modelWithCornersEuclideanHalfSpace 1)
          (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞
          (Subtype.val : { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 } → ℝ × ℝ) := by
  let O := { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 }
  let e : J ≃ₜ O :=
    { toFun := fun x ↦ ⟨(x.1, v x.1), x.2, rfl⟩
      invFun := fun p ↦ ⟨p.1.1, p.2.1⟩
      left_inv := fun x ↦ by ext; rfl
      right_inv := fun p ↦ by ext <;> [rfl; exact p.2.2.symm]
      continuous_toFun := continuous_subtype_val.prodMk
        (continuousOn_iff_continuous_domRestrict.mp hv_cont) |>.subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _ }
  let : ChartedSpace (EuclideanHalfSpace 1) O := e.symm.pullbackChartedSpace
  have : IsManifold (modelWithCornersEuclideanHalfSpace 1) ∞ O :=
    e.symm.pullback_isManifold (modelWithCornersEuclideanHalfSpace 1) ∞
  let d : O ≃ₘ^∞⟮modelWithCornersEuclideanHalfSpace 1,
      modelWithCornersEuclideanHalfSpace 1⟯ J :=
    e.symm.pullbackDiffeomorph (modelWithCornersEuclideanHalfSpace 1) ∞
  have himm_O : Manifold.IsImmersionOfComplement ℝ (modelWithCornersEuclideanHalfSpace 1)
      (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞ (Subtype.val : O → ℝ × ℝ) := by
    have hfun : (Subtype.val : O → ℝ × ℝ) = (fun x : J ↦ (x.1, v x.1)) ∘ d := by
      have hd : ∀ p : O, d p = e.symm p := fun p ↦ by
        dsimp only [d]
        rw [Homeomorph.coe_pullbackDiffeomorph]
      ext p
      · change p.1.1 = (d p).1
        rw [hd p]
        rfl
      · change p.1.2 = v (d p).1
        rw [hd p]
        exact p.2.2
    rw [hfun]
    exact TauCeti.isImmersionOfComplement_comp_diffeomorph d himm
  exact ⟨inferInstance, inferInstance, ⟨himm_O.isImmersion, Topology.IsEmbedding.subtypeVal⟩⟩

private lemma exists_smoothEmbedding_graph_Icc {a b : ℝ} (hab : a < b) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ ∞ v (Set.Icc a b)) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 1) (Set.Icc a b)),
      IsManifold (modelWithCornersEuclideanHalfSpace 1) ∞ (Set.Icc a b) ∧
        Manifold.IsImmersionOfComplement ℝ (modelWithCornersEuclideanHalfSpace 1)
          (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞
          (fun x : Set.Icc a b ↦ (x.1, v x.1)) := by
  have : Fact (a < b) := ⟨hab⟩
  refine ⟨inferInstance, inferInstance, fun x₀ ↦ ?_⟩
  have hJ : IsNondegInterval (Set.Icc a b) :=
    (isNondegInterval_def _).mpr
      ⟨ordConnected_Icc, ⟨a, Set.left_mem_Icc.mpr hab.le, b, Set.right_mem_Icc.mpr hab.le, hab.ne⟩⟩
  obtain ⟨U, hU, hx₀U, v_ext, hv_ext, heqv⟩ := exists_contDiffOn_open_eqOn hJ hv x₀.2
  by_cases hlt : x₀.1 < b
  · let T : Set ℝ := (fun t ↦ t + a) ⁻¹' U
    have hT : IsOpen T := hU.preimage (continuous_id.add continuous_const)
    refine isImmersionAt_graph_of_chart hv hU hT hx₀U Subset.rfl hv_ext heqv
      (fun x ↦ x - a) (fun t ↦ t + a)
      (contDiff_id.sub contDiff_const).contDiffOn (contDiff_id.add contDiff_const).contDiffOn
      (fun x hx ↦ by simpa [T] using hx)
      (fun t ht ↦ ht) (fun x _ ↦ by ring) (fun t _ ↦ by ring)
      (IccLeftChart a b) hlt
      (by rw [← Icc_chartedSpaceChartAt_of_le_top hlt]
          exact IsManifold.chart_mem_maximalAtlas x₀)
      (fun y _ ↦ by simp [IccLeftChart_apply])
  · let T : Set ℝ := (fun t ↦ b - t) ⁻¹' U
    have hT : IsOpen T := hU.preimage (continuous_const.sub continuous_id)
    have ha_lt : a < x₀.1 := hab.trans_le (not_lt.mp hlt)
    refine isImmersionAt_graph_of_chart hv hU hT hx₀U Subset.rfl hv_ext heqv
      (fun x ↦ b - x) (fun t ↦ b - t)
      (contDiff_const.sub contDiff_id).contDiffOn (contDiff_const.sub contDiff_id).contDiffOn
      (fun x hx ↦ by dsimp only [T, Set.mem_preimage]; simpa [sub_sub_cancel] using hx)
      (fun t ht ↦ ht) (fun x _ ↦ by ring) (fun t _ ↦ by ring)
      (IccRightChart a b) ha_lt
      (by rw [← Icc_chartedSpaceChartAt_of_top_le (not_lt.mp hlt)]
          exact IsManifold.chart_mem_maximalAtlas x₀)
      (fun y _ ↦ by simp [IccRightChart_apply])

private lemma smoothEmbedding_graph_of_openEmbedding {J : Set ℝ} {v : ℝ → ℝ}
    (hJ : IsNondegInterval J) (hv : ContDiffOn ℝ ∞ v J)
    [Nonempty J] {f : J → EuclideanHalfSpace 1} (hf_open : Topology.IsOpenEmbedding f)
    {g g_inv : ℝ → ℝ} (preT : Set ℝ → Set ℝ)
    (hpreT_open : ∀ U : Set ℝ, IsOpen U → IsOpen (preT U))
    (hg : ∀ U : Set ℝ, IsOpen U → ContDiffOn ℝ ∞ g U)
    (hg_inv : ∀ U : Set ℝ, IsOpen U → ContDiffOn ℝ ∞ g_inv (preT U))
    (hmap : ∀ (U : Set ℝ) (x : ℝ), x ∈ U → g x ∈ preT U)
    (hmap_inv : ∀ (U : Set ℝ) (t : ℝ), t ∈ preT U → g_inv t ∈ U)
    (hleft : ∀ (U : Set ℝ) (x : ℝ), x ∈ U → g_inv (g x) = x)
    (hright : ∀ (U : Set ℝ) (t : ℝ), t ∈ preT U → g (g_inv t) = t)
    (hf_eq : ∀ y : J, (f y).val 0 = g y.1) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 1) { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 }),
      IsManifold (modelWithCornersEuclideanHalfSpace 1) ∞ { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 } ∧
        Manifold.IsSmoothEmbedding (modelWithCornersEuclideanHalfSpace 1)
          (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞
          (Subtype.val : { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 } → ℝ × ℝ) := by
  let : ChartedSpace (EuclideanHalfSpace 1) J := hf_open.singletonChartedSpace
  have : IsManifold (modelWithCornersEuclideanHalfSpace 1) ∞ J := hf_open.isManifold_singleton
  have himm : Manifold.IsImmersionOfComplement ℝ (modelWithCornersEuclideanHalfSpace 1)
      (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞ (fun x : J ↦ (x.1, v x.1)) := by
    intro x₀
    obtain ⟨U, hU, hx₀U, v_ext, hv_ext, heqv⟩ := exists_contDiffOn_open_eqOn hJ hv x₀.2
    let e₀ := chartAt (EuclideanHalfSpace 1) x₀
    refine isImmersionAt_graph_of_chart hv hU (hpreT_open U hU) hx₀U Subset.rfl hv_ext heqv
      g g_inv (hg U hU) (hg_inv U hU) (fun x hx ↦ hmap U x hx) (fun t ht ↦ hmap_inv U t ht)
      (fun x hx ↦ hleft U x hx) (fun t ht ↦ hright U t ht)
      e₀ (mem_chart_source _ x₀) (IsManifold.chart_mem_maximalAtlas x₀)
      (fun y _ ↦ by
        have hc : ⇑e₀ = f := hf_open.singletonChartedSpace_chartAt_eq
        rw [hc]
        exact hf_eq y)
  exact smoothEmbedding_of_charted_J hv.continuousOn himm

private lemma exists_smoothEmbedding_graph_half_left {J : Set ℝ} {v : ℝ → ℝ}
    (hJ : IsNondegInterval J) (hv : ContDiffOn ℝ ∞ v J)
    {a : ℝ} (ha : a ∈ J) (hmin : ∀ y ∈ J, a ≤ y) (hnoMax : ¬ ∃ b ∈ J, ∀ y ∈ J, y ≤ b) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 1) { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 }),
      IsManifold (modelWithCornersEuclideanHalfSpace 1) ∞ { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 } ∧
        Manifold.IsSmoothEmbedding (modelWithCornersEuclideanHalfSpace 1)
          (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞
          (Subtype.val : { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 } → ℝ × ℝ) := by
  let U' : Set (EuclideanHalfSpace 1) := { w | w.1 0 + a ∈ J }
  have hU'_open : IsOpen U' := by
    rw [isOpen_iff_forall_mem_open]
    intro w hw
    have hnot : ¬ ∀ y ∈ J, y ≤ w.1 0 + a := fun h ↦ hnoMax ⟨w.1 0 + a, hw, h⟩
    push Not at hnot
    obtain ⟨c, hc, hwc⟩ := hnot
    refine ⟨{ w' : EuclideanHalfSpace 1 | w'.1 0 < c - a }, fun w' hw' ↦ ?_, ?_, ?_⟩
    · have hle : a ≤ w'.1 0 + a := le_add_of_nonneg_left (w'.2 : 0 ≤ w'.1 0)
      exact hJ.ordConnected.out ha hc ⟨hle, by linarith [show w'.1 0 < c - a from hw']⟩
    · exact isOpen_lt
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
          (continuous_subtype_val : Continuous fun w' : EuclideanHalfSpace 1 ↦ w'.val))
        continuous_const
    · change w.1 0 < c - a; linarith
  let hhomeo : J ≃ₜ U' :=
    { toFun := fun x ↦ ⟨⟨WithLp.toLp 2 fun _ : Fin 1 ↦ x.1 - a,
        by simp [hmin x.1 x.2]⟩, by simp [U', x.2]⟩
      invFun := fun w ↦ ⟨w.1.1 0 + a, w.2⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun w ↦ by
        ext i; fin_cases i; simp
      continuous_toFun := by
        refine (Continuous.subtype_mk ?_ _).subtype_mk _
        exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 ↦ ℝ)).comp
          (continuous_pi fun _ ↦ continuous_subtype_val.sub continuous_const)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
          ((continuous_subtype_val : Continuous fun w : EuclideanHalfSpace 1 ↦ w.val).comp
            continuous_subtype_val)).add continuous_const }
  let f : J → EuclideanHalfSpace 1 := Subtype.val ∘ hhomeo
  have hf_open : Topology.IsOpenEmbedding f :=
    hU'_open.isOpenEmbedding_subtypeVal.comp hhomeo.isOpenEmbedding
  have : Nonempty J := ⟨⟨a, ha⟩⟩
  exact smoothEmbedding_graph_of_openEmbedding hJ hv hf_open
    (g := fun x ↦ x - a) (g_inv := fun t ↦ t + a)
    (fun U ↦ (fun t ↦ t + a) ⁻¹' U)
    (fun _ hU ↦ hU.preimage (continuous_id.add continuous_const))
    (fun _ _ ↦ (contDiff_id.sub contDiff_const).contDiffOn)
    (fun _ _ ↦ (contDiff_id.add contDiff_const).contDiffOn)
    (fun _ _ hx ↦ by simpa using hx)
    (fun _ _ ht ↦ ht) (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring)
    (fun y ↦ by simp [f, hhomeo])

private lemma exists_smoothEmbedding_graph_half_right {J : Set ℝ} {v : ℝ → ℝ}
    (hJ : IsNondegInterval J) (hv : ContDiffOn ℝ ∞ v J)
    (hnoMin : ¬ ∃ a ∈ J, ∀ y ∈ J, a ≤ y) {b : ℝ} (hb : b ∈ J) (hmax : ∀ y ∈ J, y ≤ b) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 1) { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 }),
      IsManifold (modelWithCornersEuclideanHalfSpace 1) ∞ { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 } ∧
        Manifold.IsSmoothEmbedding (modelWithCornersEuclideanHalfSpace 1)
          (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞
          (Subtype.val : { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 } → ℝ × ℝ) := by
  let U' : Set (EuclideanHalfSpace 1) := { w | b - w.1 0 ∈ J }
  have hU'_open : IsOpen U' := by
    rw [isOpen_iff_forall_mem_open]
    intro w hw
    have hnot : ¬ ∀ y ∈ J, b - w.1 0 ≤ y := fun h ↦ hnoMin ⟨b - w.1 0, hw, h⟩
    push Not at hnot
    obtain ⟨c, hc, hwc⟩ := hnot
    refine ⟨{ w' : EuclideanHalfSpace 1 | w'.1 0 < b - c }, fun w' hw' ↦ ?_, ?_, ?_⟩
    · have hle : b - w'.1 0 ≤ b := sub_le_self b (w'.2 : 0 ≤ w'.1 0)
      exact hJ.ordConnected.out hc hb ⟨by linarith [show w'.1 0 < b - c from hw'], hle⟩
    · exact isOpen_lt
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
          (continuous_subtype_val : Continuous fun w' : EuclideanHalfSpace 1 ↦ w'.val))
        continuous_const
    · change w.1 0 < b - c; linarith
  let hhomeo : J ≃ₜ U' :=
    { toFun := fun x ↦ ⟨⟨WithLp.toLp 2 fun _ : Fin 1 ↦ b - x.1,
        by simp [sub_nonneg.mpr (hmax x.1 x.2)]⟩, by simp [U', x.2]⟩
      invFun := fun w ↦ ⟨b - w.1.1 0, w.2⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun w ↦ by
        ext i; fin_cases i; simp
      continuous_toFun := by
        refine (Continuous.subtype_mk ?_ _).subtype_mk _
        exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 ↦ ℝ)).comp
          (continuous_pi fun _ ↦ continuous_const.sub continuous_subtype_val)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_const.sub ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
          ((continuous_subtype_val : Continuous fun w : EuclideanHalfSpace 1 ↦ w.val).comp
            continuous_subtype_val)) }
  let f : J → EuclideanHalfSpace 1 := Subtype.val ∘ hhomeo
  have hf_open : Topology.IsOpenEmbedding f :=
    hU'_open.isOpenEmbedding_subtypeVal.comp hhomeo.isOpenEmbedding
  have : Nonempty J := ⟨⟨b, hb⟩⟩
  exact smoothEmbedding_graph_of_openEmbedding hJ hv hf_open
    (g := fun x ↦ b - x) (g_inv := fun t ↦ b - t)
    (fun U ↦ (fun t ↦ b - t) ⁻¹' U)
    (fun _ hU ↦ hU.preimage (continuous_const.sub continuous_id))
    (fun _ _ ↦ (contDiff_const.sub contDiff_id).contDiffOn)
    (fun _ _ ↦ (contDiff_const.sub contDiff_id).contDiffOn)
    (fun _ _ hx ↦ by simpa [sub_sub_cancel] using hx)
    (fun _ _ ht ↦ ht) (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring)
    (fun y ↦ by simp [f, hhomeo])

private lemma exists_smoothEmbedding_graph_open {J : Set ℝ} {v : ℝ → ℝ}
    (hJ : IsNondegInterval J) (hv : ContDiffOn ℝ ∞ v J)
    (hnoMin : ¬ ∃ a ∈ J, ∀ y ∈ J, a ≤ y) (hnoMax : ¬ ∃ b ∈ J, ∀ y ∈ J, y ≤ b) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 1) { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 }),
      IsManifold (modelWithCornersEuclideanHalfSpace 1) ∞ { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 } ∧
        Manifold.IsSmoothEmbedding (modelWithCornersEuclideanHalfSpace 1)
          (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞
          (Subtype.val : { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 } → ℝ × ℝ) := by
  let U' : Set (EuclideanHalfSpace 1) := { w | 0 < w.1 0 ∧ Real.log (w.1 0) ∈ J }
  have hJ_open : IsOpen J := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have hnot1 : ¬ ∀ y ∈ J, x ≤ y := fun h ↦ hnoMin ⟨x, hx, h⟩
    have hnot2 : ¬ ∀ y ∈ J, y ≤ x := fun h ↦ hnoMax ⟨x, hx, h⟩
    push Not at hnot1 hnot2
    obtain ⟨a, ha, hax⟩ := hnot1
    obtain ⟨b, hb, hxb⟩ := hnot2
    exact ⟨Set.Ioo a b, Set.Ioo_subset_Icc_self.trans (hJ.ordConnected.out ha hb), isOpen_Ioo,
      ⟨hax, hxb⟩⟩
  have hU'_open : IsOpen U' := by
    let coord0 : EuclideanHalfSpace 1 → ℝ := fun w ↦ w.1 0
    have hcoord0_cont : Continuous coord0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_subtype_val : Continuous fun w : EuclideanHalfSpace 1 ↦ w.val)
    have hcont : ContinuousOn (fun w : EuclideanHalfSpace 1 ↦ Real.log (coord0 w))
        { w : EuclideanHalfSpace 1 | 0 < coord0 w } :=
      ((Real.contDiffOn_log (n := ∞)).continuousOn.comp hcoord0_cont.continuousOn
        (fun w (hw : 0 < coord0 w) ↦ hw.ne'))
    have hpos_open : IsOpen { w : EuclideanHalfSpace 1 | 0 < coord0 w } :=
      isOpen_lt continuous_const hcoord0_cont
    exact hcont.isOpen_inter_preimage hpos_open hJ_open
  let hhomeo : J ≃ₜ U' :=
    { toFun := fun x ↦ ⟨⟨WithLp.toLp 2 fun _ : Fin 1 ↦ Real.exp x.1,
        by simp [(Real.exp_pos _).le]⟩,
        by simp [U', Real.exp_pos, x.2]⟩
      invFun := fun w ↦ ⟨Real.log (w.1.1 0), w.2.2⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun w ↦ by
        ext i; fin_cases i; simp [Real.exp_log w.2.1]
      continuous_toFun := by
        refine (Continuous.subtype_mk ?_ _).subtype_mk _
        exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 ↦ ℝ)).comp
          (continuous_pi fun _ ↦ Real.continuous_exp.comp continuous_subtype_val)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine (Real.contDiffOn_log (n := ∞)).continuousOn.comp_continuous ?_ fun w ↦
          ne_of_gt w.2.1
        exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
          ((continuous_subtype_val : Continuous fun w : EuclideanHalfSpace 1 ↦ w.val).comp
            continuous_subtype_val) }
  let f : J → EuclideanHalfSpace 1 := Subtype.val ∘ hhomeo
  have hf_open : Topology.IsOpenEmbedding f :=
    hU'_open.isOpenEmbedding_subtypeVal.comp hhomeo.isOpenEmbedding
  have : Nonempty J := hJ.nonempty.to_subtype
  exact smoothEmbedding_graph_of_openEmbedding hJ hv hf_open
    (g := Real.exp) (g_inv := Real.log)
    (fun U ↦ Set.Ioi 0 ∩ Real.log ⁻¹' U)
    (fun _ hU ↦ ((Real.contDiffOn_log (n := ∞)).continuousOn.mono fun _ hx ↦
      ne_of_gt hx).isOpen_inter_preimage isOpen_Ioi hU)
    (fun _ _ ↦ Real.contDiff_exp.contDiffOn)
    (fun _ _ ↦ (Real.contDiffOn_log (n := ∞)).mono fun _ ht ↦ ne_of_gt ht.1)
    (fun _ _ hx ↦ ⟨Real.exp_pos _, by simpa using hx⟩)
    (fun _ _ ht ↦ ht.2) (fun _ _ _ ↦ Real.log_exp _) (fun _ _ ht ↦ Real.exp_log ht.1)
    (fun y ↦ by simp [f, hhomeo])

/-- Every graph of a smooth function `v : J → ℝ` over a non-degenerate interval `J` carries a
`C^∞` 1-dimensional manifold-with-boundary structure (`EuclideanHalfSpace 1`) smoothly embedded
into phase space `ℝ × ℝ`. -/
theorem exists_smoothEmbedding_graph {J : Set ℝ} {v : ℝ → ℝ}
    (hJ : IsNondegInterval J) (hv : ContDiffOn ℝ ∞ v J) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 1) { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 }),
      IsManifold (modelWithCornersEuclideanHalfSpace 1) ∞ { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 } ∧
        Manifold.IsSmoothEmbedding (modelWithCornersEuclideanHalfSpace 1)
          (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞
          (Subtype.val : { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 } → ℝ × ℝ) := by
  by_cases hmin : ∃ a ∈ J, ∀ y ∈ J, a ≤ y
  · obtain ⟨a, ha, ha_min⟩ := hmin
    by_cases hmax : ∃ b ∈ J, ∀ y ∈ J, y ≤ b
    · obtain ⟨b, hb, hb_max⟩ := hmax
      have hab : a < b := by
        obtain ⟨c, hc, hca⟩ := hJ.nontrivial.exists_ne a
        exact (lt_of_le_of_ne (ha_min c hc) hca.symm).trans_le (hb_max c hc)
      have hJ_eq : J = Set.Icc a b := by
        ext y
        exact ⟨fun hy ↦ ⟨ha_min y hy, hb_max y hy⟩,
          fun hy ↦ hJ.ordConnected.out ha hb hy⟩
      subst hJ_eq
      obtain ⟨cs, hman, himm⟩ := exists_smoothEmbedding_graph_Icc hab hv
      exact @smoothEmbedding_of_charted_J (Set.Icc a b) v hv.continuousOn cs hman himm
    · exact exists_smoothEmbedding_graph_half_left hJ hv ha ha_min hmax
  · by_cases hmax : ∃ b ∈ J, ∀ y ∈ J, y ≤ b
    · obtain ⟨b, hb, hb_max⟩ := hmax
      exact exists_smoothEmbedding_graph_half_right hJ hv hmin hb hb_max
    · exact exists_smoothEmbedding_graph_open hJ hv hmin hmax

/-- Every graph of a smooth nonvanishing speed function `v : J → ℝ^×` over a non-degenerate
interval `J` is a regular phase-space submanifold (`IsRegularSubmanifold`). -/
theorem isRegularSubmanifold_graph {J : Set ℝ} {v : ℝ → ℝ}
    (hJ : IsNondegInterval J) (hv : ContDiffOn ℝ ∞ v J) (hv_ne : ∀ x ∈ J, v x ≠ 0) :
    IsRegularSubmanifold { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 } := by
  rw [isRegularSubmanifold_def]
  refine ⟨exists_smoothEmbedding_graph hJ hv, ?_, ?_⟩
  · let g : J → ℝ × ℝ := fun x ↦ (x.1, v x.1)
    have hg_cont : Continuous g :=
      continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.mp hv.continuousOn)
    have : ConnectedSpace J := Subtype.connectedSpace ⟨hJ.nonempty, hJ.isPreconnected⟩
    have himg : { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 } = g '' Set.univ := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, Subtype.exists,
        Prod.ext_iff, g]
      exact ⟨fun ⟨hx, hy⟩ ↦ ⟨x, hx, rfl, hy.symm⟩, fun ⟨x', hx', hx1, hx2⟩ ↦
        ⟨hx1 ▸ hx', hx1 ▸ hx2.symm⟩⟩
    rw [himg]
    exact isConnected_univ.image g hg_cont.continuousOn
  · rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hxJ, hy⟩ hy0
    rw [mem_zeroSection_iff] at hy0
    exact hv_ne x hxJ (hy.symm.trans hy0)

/-- Sanity witness of a non-graph regular submanifold: the vertical segment `{0} × (1, 2)` has
non-injective projection `π₁`, yet satisfies `IsRegularSubmanifold`. -/
theorem isRegularSubmanifold_vertical_Ioo :
    IsRegularSubmanifold ({(0 : ℝ)} ×ˢ Set.Ioo (1 : ℝ) 2) := by
  let J : Set ℝ := Set.Ioo (1 : ℝ) 2
  have hJ : IsNondegInterval J :=
    (isNondegInterval_def _).mpr ⟨ordConnected_Ioo, ⟨(4 / 3 : ℝ), ⟨by norm_num, by norm_num⟩,
      (5 / 3 : ℝ), ⟨by norm_num, by norm_num⟩, by norm_num⟩⟩
  let G := { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = 0 }
  obtain ⟨csG, hmanG, hembG⟩ := exists_smoothEmbedding_graph hJ (contDiffOn_const (c := (0 : ℝ)))
  let _ := csG
  have _ := hmanG
  let V : Set (ℝ × ℝ) := {(0 : ℝ)} ×ˢ J
  let e : V ≃ₜ G :=
    { toFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2.2, p.2.1⟩
      invFun := fun q ↦ ⟨(q.1.2, q.1.1), q.2.2, q.2.1⟩
      left_inv := fun p ↦ by ext <;> rfl
      right_inv := fun q ↦ by ext <;> rfl
      continuous_toFun :=
        ((continuous_snd.comp continuous_subtype_val).prodMk
          (continuous_fst.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        ((continuous_snd.comp continuous_subtype_val).prodMk
          (continuous_fst.comp continuous_subtype_val)).subtype_mk _ }
  let : ChartedSpace (EuclideanHalfSpace 1) V := e.pullbackChartedSpace
  have : IsManifold (modelWithCornersEuclideanHalfSpace 1) ∞ V :=
    e.pullback_isManifold (modelWithCornersEuclideanHalfSpace 1) ∞
  let d : V ≃ₘ^∞⟮modelWithCornersEuclideanHalfSpace 1,
      modelWithCornersEuclideanHalfSpace 1⟯ G :=
    e.pullbackDiffeomorph (modelWithCornersEuclideanHalfSpace 1) ∞
  let swapD : (ℝ × ℝ) ≃ₘ^∞⟮modelWithCornersSelf ℝ (ℝ × ℝ),
      modelWithCornersSelf ℝ (ℝ × ℝ)⟯ (ℝ × ℝ) :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toDiffeomorph
  have himm_val : Manifold.IsImmersion (modelWithCornersEuclideanHalfSpace 1)
      (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞ (Subtype.val : V → ℝ × ℝ) := by
    have hfun : (Subtype.val : V → ℝ × ℝ) = swapD ∘ (Subtype.val : G → ℝ × ℝ) ∘ d := by
      have hd : ∀ p : V, d p = e p := fun p ↦ by
        dsimp only [d]
        rw [Homeomorph.coe_pullbackDiffeomorph]
      ext p
      · change p.1.1 = (swapD ((d p : G) : ℝ × ℝ)).1
        rw [hd p]; rfl
      · change p.1.2 = (swapD ((d p : G) : ℝ × ℝ)).2
        rw [hd p]; rfl
    rw [hfun]
    exact (TauCeti.isImmersion_comp_diffeomorph d hembG.isImmersion).comp_diffeomorph swapD
  rw [isRegularSubmanifold_def]
  refine ⟨⟨inferInstance, inferInstance, ⟨himm_val, Topology.IsEmbedding.subtypeVal⟩⟩, ?_, ?_⟩
  · exact isConnected_singleton.prod (isConnected_Ioo one_lt_two)
  · rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨_, hy⟩ hy0
    rw [mem_zeroSection_iff] at hy0
    linarith [hy.1]

end Papers.arxiv_2211_10610
