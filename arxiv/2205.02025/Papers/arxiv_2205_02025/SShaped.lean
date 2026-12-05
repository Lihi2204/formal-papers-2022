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

public import Mathlib.Analysis.Calculus.ContDiff.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# S-Shaped Functions and Kesten's Two-Cycle Lemma

This module formalizes the real-analytic fixed-point and period-two orbit results from Section 4
(`lines 657–672`) of R. M. Khakimov, M. T. Makhammadaliev, and U. A. Rozikov, *Gibbs measures for
HC-model with a countable set of spin values on a Cayley tree* (`arXiv:2205.02025v1`), proved under
standard Lean axioms.

Specifically, in `namespace Papers.arxiv_2205_02025` we establish:

* **$S$-shaped maps on `[0, ∞)`** (`IsSShaped`): twice continuously differentiable self-maps of
  `[0, ∞)` that are monotone with `0 < f 0`, bounded above on `[0, ∞)`, and admit an inflection
  point `x₀ > 0` with `deriv f` strictly increasing on `(0, x₀)` and strictly decreasing on
  `(x₀, ∞)`. We prove strict positivity of `deriv f` on `(0, ∞)` (`IsSShaped.deriv_pos`), strict
  monotonicity on `[0, ∞)` (`IsSShaped.strictMonoOn`), uniqueness of the inflection point
  (`IsSShaped.existsUnique_inflection`), and vanishing of the second derivative
  `deriv^[2] f x₀ = 0` (`IsSShaped.deriv_deriv_eq_zero_of_inflection`).
* **At-most-three fixed points**: Rolle's theorem rules out four strictly ordered fixed points in
  `[0, ∞)` (`not_four_fixedPoints_of_isSShaped`), yielding finiteness
  (`IsSShaped.finite_fixedPoints`) and the upper bound `ncard ≤ 3`
  (`IsSShaped.ncard_fixedPoints_le_three`) on `{x : ℝ | 0 ≤ x ∧ f x = x}`.
* **Kesten's two-cycle lemma**: any continuous self-map of `[0, 1]` fixing `ξ ∈ (0, 1)` with slope
  strictly below `-1` at `ξ` admits a nontrivial period-two orbit `0 ≤ x₀ < ξ < x₁ ≤ 1` with
  `f x₀ = x₁` and `f x₁ = x₀`, formulated both for `deriv`
  (`exists_two_cycle_of_deriv_lt_neg_one`) and for `derivWithin` on `[0, 1]`
  (`exists_two_cycle_of_derivWithin_lt_neg_one`).
* **Non-vacuity and sharpness witnesses**: concrete rational witnesses for `IsSShaped` and the
  necessity of its inflection condition (`isSShaped_rational_witness`,
  `not_isSShaped_concave_witness`), together with a cubic witness at `ξ = 1 / 2` with slope
  `-3 / 2 < -1` (`exists_two_cycle_cubic_witness`) and an affine sharpness witness at
  `ξ = 1 / 2` with slope `-1 / 2 > -1` admitting no nontrivial two-cycle
  (`not_exists_two_cycle_affine_witness`).

## Main declarations

* `IsSShaped`, `isSShaped_def`, `isSShaped_iff`.
* `IsSShaped.contDiffOn`, `IsSShaped.mapsTo`, `IsSShaped.monotoneOn`, `IsSShaped.pos_zero`,
  `IsSShaped.bddAbove`, `IsSShaped.continuousOn`, `IsSShaped.differentiableAt_of_pos`,
  `IsSShaped.differentiableAt_deriv_of_pos`, `IsSShaped.deriv_pos`, `IsSShaped.strictMonoOn`.
* `IsSShaped.existsUnique_inflection`, `IsSShaped.deriv_deriv_eq_zero_of_inflection`.
* `not_four_fixedPoints_of_isSShaped`, `IsSShaped.finite_fixedPoints`,
  `IsSShaped.ncard_fixedPoints_le_three`.
* `exists_two_cycle_of_deriv_lt_neg_one`, `exists_two_cycle_of_derivWithin_lt_neg_one`.
* `isSShaped_rational_witness`, `not_isSShaped_concave_witness`, `exists_two_cycle_cubic_witness`,
  `not_exists_two_cycle_affine_witness`.

## Source correspondence

* `RKhM-HardCore-grad-English.tex` (`arXiv:2205.02025v1`):
  * Section 4, Definition 4 (`lines 657–664`): `IsSShaped`, `IsSShaped.strictMonoOn`,
    `IsSShaped.existsUnique_inflection`, `IsSShaped.deriv_deriv_eq_zero_of_inflection`.
  * Section 4 (`line 665`, citing Galvin–Martinelli–Ramanan–Tetali 2011):
    `not_four_fixedPoints_of_isSShaped`, `IsSShaped.finite_fixedPoints`,
    `IsSShaped.ncard_fixedPoints_le_three`.
  * Section 4, Lemma 3 (`\label{LK}`, `lines 667–672`, citing Kesten 1970):
    `exists_two_cycle_of_deriv_lt_neg_one`, `exists_two_cycle_of_derivWithin_lt_neg_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2205_02025

/-! ### Definition and calculus of $S$-shaped functions -/

/-- A twice continuously differentiable map `f : ℝ → ℝ` on `[0, ∞)` is **$S$-shaped** if it maps
`[0, ∞)` into `[0, ∞)`, is monotone on `[0, ∞)` with `0 < f 0` and bounded image `f '' [0, ∞)`,
and admits `x₀ > 0` such that `deriv f` is strictly increasing on `(0, x₀)` and strictly
decreasing on `(x₀, ∞)`. -/
def IsSShaped (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Set.Ici 0) ∧
    Set.MapsTo f (Set.Ici 0) (Set.Ici 0) ∧
    MonotoneOn f (Set.Ici 0) ∧
    0 < f 0 ∧
    BddAbove (f '' Set.Ici 0) ∧
    ∃ x₀ > 0, StrictMonoOn (deriv f) (Set.Ioo 0 x₀) ∧ StrictAntiOn (deriv f) (Set.Ioi x₀)

theorem isSShaped_def (f : ℝ → ℝ) :
    IsSShaped f =
      (ContDiffOn ℝ 2 f (Set.Ici 0) ∧
        Set.MapsTo f (Set.Ici 0) (Set.Ici 0) ∧
        MonotoneOn f (Set.Ici 0) ∧
        0 < f 0 ∧
        BddAbove (f '' Set.Ici 0) ∧
        ∃ x₀ > 0, StrictMonoOn (deriv f) (Set.Ioo 0 x₀) ∧
          StrictAntiOn (deriv f) (Set.Ioi x₀)) := rfl

@[simp, grind =]
theorem isSShaped_iff {f : ℝ → ℝ} :
    IsSShaped f ↔
      ContDiffOn ℝ 2 f (Set.Ici 0) ∧
        Set.MapsTo f (Set.Ici 0) (Set.Ici 0) ∧
        MonotoneOn f (Set.Ici 0) ∧
        0 < f 0 ∧
        BddAbove (f '' Set.Ici 0) ∧
        ∃ x₀ > 0, StrictMonoOn (deriv f) (Set.Ioo 0 x₀) ∧
          StrictAntiOn (deriv f) (Set.Ioi x₀) := Iff.rfl

/-- Twice continuous differentiability on `[0, ∞)` of an $S$-shaped map. -/
theorem IsSShaped.contDiffOn {f : ℝ → ℝ} (hf : IsSShaped f) : ContDiffOn ℝ 2 f (Set.Ici 0) :=
  hf.1

/-- Invariance of `[0, ∞)` under an $S$-shaped map. -/
theorem IsSShaped.mapsTo {f : ℝ → ℝ} (hf : IsSShaped f) :
    Set.MapsTo f (Set.Ici 0) (Set.Ici 0) :=
  hf.2.1

/-- Monotonicity on `[0, ∞)` of an $S$-shaped map. -/
theorem IsSShaped.monotoneOn {f : ℝ → ℝ} (hf : IsSShaped f) : MonotoneOn f (Set.Ici 0) :=
  hf.2.2.1

/-- Strict positivity at `0` of an $S$-shaped map. -/
theorem IsSShaped.pos_zero {f : ℝ → ℝ} (hf : IsSShaped f) : 0 < f 0 :=
  hf.2.2.2.1

/-- Boundedness above on `[0, ∞)` of an $S$-shaped map. -/
theorem IsSShaped.bddAbove {f : ℝ → ℝ} (hf : IsSShaped f) : BddAbove (f '' Set.Ici 0) :=
  hf.2.2.2.2.1

/-- Continuity on `[0, ∞)` of an $S$-shaped map. -/
theorem IsSShaped.continuousOn {f : ℝ → ℝ} (hf : IsSShaped f) : ContinuousOn f (Set.Ici 0) :=
  hf.contDiffOn.continuousOn

private lemma IsSShaped.contDiffOn_deriv_Ioi {f : ℝ → ℝ} (hf : IsSShaped f) :
    ContDiffOn ℝ 1 (deriv f) (Set.Ioi 0) :=
  (hf.contDiffOn.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi (by norm_num)

/-- Differentiability of an $S$-shaped map at every `x > 0`. -/
theorem IsSShaped.differentiableAt_of_pos {f : ℝ → ℝ} (hf : IsSShaped f) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ f x := by
  have h1 : ContDiffOn ℝ 1 f (Set.Ioi 0) :=
    (hf.contDiffOn.mono Set.Ioi_subset_Ici_self).of_le (by norm_num)
  exact ((contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mp h1).1.differentiableAt
    (Ioi_mem_nhds hx)

/-- Differentiability of `deriv f` at every `x > 0` when `f` is $S$-shaped. -/
theorem IsSShaped.differentiableAt_deriv_of_pos {f : ℝ → ℝ} (hf : IsSShaped f) {x : ℝ}
    (hx : 0 < x) : DifferentiableAt ℝ (deriv f) x :=
  ((contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mp
    hf.contDiffOn_deriv_Ioi).1.differentiableAt (Ioi_mem_nhds hx)

private lemma IsSShaped.continuousAt_deriv_of_pos {f : ℝ → ℝ} (hf : IsSShaped f) {x : ℝ}
    (hx : 0 < x) : ContinuousAt (deriv f) x :=
  (hf.differentiableAt_deriv_of_pos hx).continuousAt

private lemma strictMonoOn_Ioc_of_Ioo {g : ℝ → ℝ} {b : ℝ} (hmono : StrictMonoOn g (Set.Ioo 0 b))
    (hcont : ContinuousAt g b) : StrictMonoOn g (Set.Ioc 0 b) := by
  intro x hx y hy hxy
  rcases lt_or_eq_of_le hy.2 with hyb | hy_eq
  · exact hmono ⟨hx.1, hxy.trans hyb⟩ ⟨hx.1.trans hxy, hyb⟩ hxy
  · subst hy_eq
    obtain ⟨m, hxm, hmy⟩ := exists_between hxy
    have hgm : g x < g m := hmono ⟨hx.1, hxy⟩ ⟨hx.1.trans hxm, hmy⟩ hxm
    refine hgm.trans_le (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcont (Iio_mem_nhds hlt))
    obtain ⟨z, hmax_z, hzy⟩ := exists_between (max_lt hmy (sub_lt_self y hδ))
    have hmz : m < z := (le_max_left m (y - δ)).trans_lt hmax_z
    have hyδ_z : y - δ < z := (le_max_right m (y - δ)).trans_lt hmax_z
    have hdist : dist z y < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hzy)]; linarith
    exact lt_asymm (hmono ⟨hx.1.trans hxm, hmy⟩ ⟨(hx.1.trans hxm).trans hmz, hzy⟩ hmz)
      (hball hdist)

private lemma strictAntiOn_Ici_of_Ioi {g : ℝ → ℝ} {b : ℝ} (hanti : StrictAntiOn g (Set.Ioi b))
    (hcont : ContinuousAt g b) : StrictAntiOn g (Set.Ici b) := by
  intro x hx y _ hxy
  rcases lt_or_eq_of_le (Set.mem_Ici.mp hx) with hbx | hbx_eq
  · exact hanti hbx (hbx.trans hxy) hxy
  · subst hbx_eq
    obtain ⟨m, hbm, hmy⟩ := exists_between hxy
    have hgm : g y < g m := hanti hbm hxy hmy
    refine hgm.trans_le (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcont (Iio_mem_nhds hlt))
    obtain ⟨z, hbz, hz_min⟩ := exists_between (lt_min hbm (lt_add_of_pos_right b hδ))
    have hzm : z < m := hz_min.trans_le (min_le_left m (b + δ))
    have hz_bδ : z < b + δ := hz_min.trans_le (min_le_right m (b + δ))
    have hdist : dist z b < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hbz)]; linarith
    exact lt_asymm (hanti hbz hbm hzm) (hball hdist)

private lemma deriv_nonneg_of_monotoneOn_Ici {f : ℝ → ℝ} (hmono : MonotoneOn f (Set.Ici 0))
    {x : ℝ} (hx : 0 < x) : 0 ≤ deriv f x := by
  by_cases hdiff : DifferentiableAt ℝ f x
  · refine ge_of_tendsto hdiff.hasDerivAt.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [smul_eq_mul, inv_mul_eq_div]
    exact div_nonneg
      (sub_nonneg.mpr (hmono (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)))
      ht.le
  · simp [deriv_zero_of_not_differentiableAt hdiff]

/-- Every $S$-shaped function has strictly positive derivative at every `x > 0`. -/
theorem IsSShaped.deriv_pos {f : ℝ → ℝ} (hf : IsSShaped f) {x : ℝ} (hx : 0 < x) :
    0 < deriv f x := by
  obtain ⟨x₀, hx₀, hmono, hanti⟩ := hf.2.2.2.2.2
  have hmono' := strictMonoOn_Ioc_of_Ioo hmono (hf.continuousAt_deriv_of_pos hx₀)
  have hanti' := strictAntiOn_Ici_of_Ioi hanti (hf.continuousAt_deriv_of_pos hx₀)
  rcases le_total x x₀ with hle | hge
  · have hpos_half : 0 < x / 2 := half_pos hx
    have h0 : 0 ≤ deriv f (x / 2) := deriv_nonneg_of_monotoneOn_Ici hf.monotoneOn hpos_half
    exact h0.trans_lt (hmono' ⟨hpos_half, by linarith⟩ ⟨hx, hle⟩ (by linarith))
  · have h0 : 0 ≤ deriv f (x + 1) := deriv_nonneg_of_monotoneOn_Ici hf.monotoneOn (by linarith)
    exact h0.trans_lt (hanti' (Set.mem_Ici.mpr hge) (Set.mem_Ici.mpr (by linarith)) (by linarith))

/-- Every $S$-shaped function is strictly increasing on `[0, ∞)`. -/
theorem IsSShaped.strictMonoOn {f : ℝ → ℝ} (hf : IsSShaped f) : StrictMonoOn f (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hf.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact hf.deriv_pos hx

private lemma inflection_le_of_strictMonoOn_strictAntiOn {g : ℝ → ℝ} {x₀ x₁ : ℝ} (hx₁ : 0 < x₁)
    (hm : StrictMonoOn g (Set.Ioo 0 x₀)) (ha : StrictAntiOn g (Set.Ioi x₁)) : x₀ ≤ x₁ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, hx₁a, hax₀⟩ := exists_between hlt
  obtain ⟨b, hab, hbx₀⟩ := exists_between hax₀
  exact lt_asymm (hm ⟨hx₁.trans hx₁a, hax₀⟩ ⟨(hx₁.trans hx₁a).trans hab, hbx₀⟩ hab)
    (ha hx₁a (hx₁a.trans hab) hab)

/-- An $S$-shaped function has a unique inflection point `x₀ > 0` separating the strictly
increasing and strictly decreasing regimes of `deriv f`. -/
theorem IsSShaped.existsUnique_inflection {f : ℝ → ℝ} (hf : IsSShaped f) :
    ∃! x₀ : ℝ, 0 < x₀ ∧ StrictMonoOn (deriv f) (Set.Ioo 0 x₀) ∧
      StrictAntiOn (deriv f) (Set.Ioi x₀) := by
  obtain ⟨x₀, hx₀, hm₀, ha₀⟩ := hf.2.2.2.2.2
  refine ⟨x₀, ⟨hx₀, hm₀, ha₀⟩, fun x₁ ⟨hx₁, hm₁, ha₁⟩ ↦
    le_antisymm (inflection_le_of_strictMonoOn_strictAntiOn hx₀ hm₁ ha₀)
      (inflection_le_of_strictMonoOn_strictAntiOn hx₁ hm₀ ha₁)⟩

/-- At the inflection point `x₀ > 0` of an $S$-shaped function `f`, the second derivative
`deriv^[2] f x₀` vanishes. -/
theorem IsSShaped.deriv_deriv_eq_zero_of_inflection {f : ℝ → ℝ} (hf : IsSShaped f) {x₀ : ℝ}
    (hx₀ : 0 < x₀) (hm : StrictMonoOn (deriv f) (Set.Ioo 0 x₀))
    (ha : StrictAntiOn (deriv f) (Set.Ioi x₀)) : deriv^[2] f x₀ = 0 := by
  have hm' := strictMonoOn_Ioc_of_Ioo hm (hf.continuousAt_deriv_of_pos hx₀)
  have ha' := strictAntiOn_Ici_of_Ioi ha (hf.continuousAt_deriv_of_pos hx₀)
  have hmax : IsLocalMax (deriv f) x₀ := by
    filter_upwards [Ioi_mem_nhds hx₀] with y (hy : 0 < y)
    rcases le_total y x₀ with hle | hge
    · exact hm'.monotoneOn ⟨hy, hle⟩ ⟨hx₀, le_rfl⟩ hle
    · exact ha'.antitoneOn (le_rfl : x₀ ≤ x₀) hge hge
  exact hmax.deriv_eq_zero

/-! ### Fixed-point cardinality bound for $S$-shaped functions -/

/-- An $S$-shaped function cannot have four strictly ordered fixed points in `[0, ∞)`. -/
theorem not_four_fixedPoints_of_isSShaped {f : ℝ → ℝ} (hf : IsSShaped f) {x₁ x₂ x₃ x₄ : ℝ}
    (hx₁ : 0 ≤ x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄)
    (hf1 : f x₁ = x₁) (hf2 : f x₂ = x₂) (hf3 : f x₃ = x₃) (hf4 : f x₄ = x₄) : False := by
  obtain ⟨x₀, hx₀, hm, ha⟩ := hf.2.2.2.2.2
  have hm' := strictMonoOn_Ioc_of_Ioo hm (hf.continuousAt_deriv_of_pos hx₀)
  have ha' := strictAntiOn_Ici_of_Ioi ha (hf.continuousAt_deriv_of_pos hx₀)
  set g : ℝ → ℝ := fun x ↦ f x - x
  have hg_cont : ContinuousOn g (Set.Ici 0) := hf.continuousOn.sub continuousOn_id
  have hrolle : ∀ a b : ℝ, 0 ≤ a → a < b → f a = a → f b = b →
      ∃ c ∈ Set.Ioo a b, deriv f c = 1 := fun a b ha0 hab hfa hfb ↦ by
    obtain ⟨c, hc, hgc⟩ := exists_deriv_eq_zero hab
      (hg_cont.mono (fun z hz ↦ ha0.trans hz.1)) (by simp [g, hfa, hfb])
    have hc_pos : 0 < c := lt_of_le_of_lt ha0 hc.1
    have hd : HasDerivAt g (deriv f c - 1) c :=
      (hf.differentiableAt_of_pos hc_pos).hasDerivAt.sub (hasDerivAt_id c)
    exact ⟨c, hc, by linarith [hd.deriv]⟩
  obtain ⟨c₁, hc₁, hd₁⟩ := hrolle x₁ x₂ hx₁ h12 hf1 hf2
  obtain ⟨c₂, hc₂, hd₂⟩ := hrolle x₂ x₃ (hx₁.trans h12.le) h23 hf2 hf3
  obtain ⟨c₃, hc₃, hd₃⟩ := hrolle x₃ x₄ (hx₁.trans (h12.trans h23).le) h34 hf3 hf4
  have hc1_pos : 0 < c₁ := lt_of_le_of_lt hx₁ hc₁.1
  have hc12 : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hc23 : c₂ < c₃ := hc₂.2.trans hc₃.1
  rcases le_total c₂ x₀ with hle | hge
  · linarith [hm' ⟨hc1_pos, hc12.le.trans hle⟩ ⟨hc1_pos.trans hc12, hle⟩ hc12]
  · linarith [ha' hge (hge.trans hc23.le) hc23]

private lemma not_subset_fixedPoints_card_four {f : ℝ → ℝ} (hf : IsSShaped f) {T : Finset ℝ}
    (hTS : (↑T : Set ℝ) ⊆ {x : ℝ | 0 ≤ x ∧ f x = x}) (hcard : T.card = 4) : False := by
  set e := T.orderEmbOfFin hcard
  have hmem : ∀ i : Fin 4, e i ∈ {x : ℝ | 0 ≤ x ∧ f x = x} :=
    fun i ↦ hTS (T.orderEmbOfFin_mem hcard i)
  exact not_four_fixedPoints_of_isSShaped hf
    (hmem 0).1 (e.strictMono (by decide : (0 : Fin 4) < 1))
    (e.strictMono (by decide : (1 : Fin 4) < 2))
    (e.strictMono (by decide : (2 : Fin 4) < 3))
    (hmem 0).2 (hmem 1).2 (hmem 2).2 (hmem 3).2

/-- The set of fixed points in `[0, ∞)` of an $S$-shaped function is finite. -/
theorem IsSShaped.finite_fixedPoints {f : ℝ → ℝ} (hf : IsSShaped f) :
    {x : ℝ | 0 ≤ x ∧ f x = x}.Finite := by
  by_contra hinf
  obtain ⟨T, hTS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf 4
  exact not_subset_fixedPoints_card_four hf hTS hcard

/-- Any $S$-shaped function has at most three fixed points in `[0, ∞)`. -/
theorem IsSShaped.ncard_fixedPoints_le_three {f : ℝ → ℝ} (hf : IsSShaped f) :
    {x : ℝ | 0 ≤ x ∧ f x = x}.ncard ≤ 3 := by
  have hfin := hf.finite_fixedPoints
  rw [Set.ncard_eq_toFinset_card _ hfin]
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTsub, hcard⟩ := Finset.exists_subset_card_eq hgt
  exact not_subset_fixedPoints_card_four hf (fun x hx ↦ hfin.mem_toFinset.mp (hTsub hx)) hcard

/-! ### Kesten's period-two orbit theorem on `[0, 1]` -/

/-- **Kesten's two-cycle theorem.** If `f : ℝ → ℝ` is continuous on `[0, 1]`, maps `[0, 1]` into
`[0, 1]`, fixes `ξ ∈ (0, 1)`, and is differentiable at `ξ` with `deriv f ξ < -1`, then there exist
`x₀` and `x₁` with `0 ≤ x₀ < ξ < x₁ ≤ 1` satisfying `f x₀ = x₁` and `f x₁ = x₀`. -/
theorem exists_two_cycle_of_deriv_lt_neg_one {f : ℝ → ℝ} {ξ : ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (hmap : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1))
    (hξ : ξ ∈ Set.Ioo 0 1) (hfix : f ξ = ξ)
    (hdiff : DifferentiableAt ℝ f ξ) (hlt : deriv f ξ < -1) :
    ∃ x₀ x₁ : ℝ, 0 ≤ x₀ ∧ x₀ < ξ ∧ ξ < x₁ ∧ x₁ ≤ 1 ∧ f x₀ = x₁ ∧ f x₁ = x₀ := by
  set L := deriv f ξ
  have hf_deriv : HasDerivAt f L ξ := hdiff.hasDerivAt
  have hff_deriv : HasDerivAt (fun x ↦ f (f x)) (L * L) ξ :=
    (hfix.symm ▸ hf_deriv).comp ξ hf_deriv
  set g : ℝ → ℝ := fun x ↦ f (f x) - x
  have hg_deriv : HasDerivAt g (L * L - 1) ξ := hff_deriv.sub (hasDerivAt_id ξ)
  have hL_neg : L < 0 := by linarith
  have hLL_pos : 0 < L * L - 1 := by nlinarith
  have hnhds1 : {x : ℝ | slope f ξ x < 0} ∈ 𝓝[≠] ξ :=
    hf_deriv.tendsto_slope (Iio_mem_nhds hL_neg)
  have hnhds2 : {x : ℝ | 0 < slope g ξ x} ∈ 𝓝[≠] ξ :=
    hg_deriv.tendsto_slope (Ioi_mem_nhds hLL_pos)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem hnhds1 hnhds2)
  set c := max (ξ / 2) (ξ - δ / 2)
  have hc_pos : 0 < c := lt_of_lt_of_le (half_pos hξ.1) (le_max_left _ _)
  have hc_lt : c < ξ := max_lt (by linarith [hξ.1]) (by linarith)
  have hc_ball : dist c ξ < δ ∧ c ∈ ({ξ} : Set ℝ)ᶜ := by
    refine ⟨?_, ne_of_lt hc_lt⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc_lt)]
    linarith [le_max_right (ξ / 2) (ξ - δ / 2)]
  obtain ⟨hslope_fc, hslope_gc⟩ := hball hc_ball
  rw [Set.mem_ofPred] at hslope_fc hslope_gc
  have hfc_gt : ξ < f c := by
    rw [slope_def_field, hfix, div_lt_iff_of_neg (sub_neg.mpr hc_lt), zero_mul] at hslope_fc
    linarith
  have hgc_lt : g c < 0 := by
    have hgξ : g ξ = 0 := by simp [g, hfix]
    rw [slope_def_field, hgξ, sub_zero] at hslope_gc
    by_contra hge
    push Not at hge
    have hle : g c / (c - ξ) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hge (sub_nonpos.mpr hc_lt.le)
    linarith
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (hcont.comp hcont hmap).sub continuousOn_id
  have hg0_nonneg : 0 ≤ g 0 := by
    have hf0 : f 0 ∈ Set.Icc 0 1 := hmap ⟨le_rfl, zero_le_one⟩
    have hff0 : f (f 0) ∈ Set.Icc 0 1 := hmap hf0
    simpa [g] using hff0.1
  set S := {x ∈ Set.Icc 0 c | f x ≤ ξ}
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ := intermediate_value_Icc' hc_pos.le
      (hg_cont.mono (fun x hx ↦ ⟨hx.1, hx.2.trans (hc_lt.le.trans hξ.2.le)⟩))
      ⟨hgc_lt.le, hg0_nonneg⟩
    have hx₀_notMem : x₀ ∉ S := by simp [hS_emp]
    have hfx₀_gt : ξ < f x₀ := by
      by_contra hle; push Not at hle; exact hx₀_notMem ⟨hx₀_mem, hle⟩
    have hx₀_Icc : x₀ ∈ Set.Icc 0 1 := ⟨hx₀_mem.1, hx₀_mem.2.trans (hc_lt.le.trans hξ.2.le)⟩
    exact ⟨x₀, f x₀, hx₀_mem.1, hx₀_mem.2.trans_lt hc_lt, hfx₀_gt, (hmap hx₀_Icc).2, rfl,
      sub_eq_zero.mp hx₀_zero⟩
  · have hS_bdd : BddAbove S := ⟨c, fun x hx ↦ hx.1.2⟩
    set a := sSup S
    have ha0 : 0 ≤ a := by
      obtain ⟨s, hs⟩ := hS_ne
      exact hs.1.1.trans (le_csSup hS_bdd hs)
    have hac : a ≤ c := csSup_le hS_ne fun x hx ↦ hx.1.2
    have ha_Icc0c : a ∈ Set.Icc 0 c := ⟨ha0, hac⟩
    have hf_cont_0c : ContinuousOn f (Set.Icc 0 c) :=
      hcont.mono fun x hx ↦ ⟨hx.1, hx.2.trans (hc_lt.le.trans hξ.2.le)⟩
    have hfa_le : f a ≤ ξ := by
      by_contra hgt
      push Not at hgt
      obtain ⟨ε, hε, hε_ball⟩ := Metric.mem_nhdsWithin_iff.mp
        (hf_cont_0c.continuousWithinAt ha_Icc0c (Ioi_mem_nhds hgt))
      obtain ⟨s, hs, has⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self a hε)
      have hsa : s ≤ a := le_csSup hS_bdd hs
      have hdist : dist s a < ε := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsa)]
        linarith
      exact lt_irrefl ξ (lt_of_lt_of_le (hε_ball ⟨hdist, hs.1⟩) hs.2)
    have ha_lt_c : a < c := lt_of_le_of_ne hac fun heq ↦ by linarith [heq ▸ hfa_le]
    have hfa_eq : f a = ξ := by
      refine le_antisymm hfa_le ?_
      by_contra hlt_fa
      push Not at hlt_fa
      obtain ⟨ε, hε, hε_ball⟩ := Metric.mem_nhdsWithin_iff.mp
        (hf_cont_0c.continuousWithinAt ha_Icc0c (Iio_mem_nhds hlt_fa))
      set z := min c (a + ε / 2)
      have haz : a < z := lt_min ha_lt_c (by linarith)
      have hzc : z ≤ c := min_le_left _ _
      have hz_Icc : z ∈ Set.Icc 0 c := ⟨ha0.trans haz.le, hzc⟩
      have hdist : dist z a < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr haz)]
        linarith [min_le_right c (a + ε / 2)]
      have hfz_lt : f z < ξ := hε_ball ⟨hdist, hz_Icc⟩
      exact haz.not_ge (le_csSup hS_bdd ⟨hz_Icc, hfz_lt.le⟩)
    have hga_pos : 0 < g a := by
      have hga_eq : g a = ξ - a := by simp [g, hfa_eq, hfix]
      linarith
    obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ := intermediate_value_Icc' ha_lt_c.le
      (hg_cont.mono (fun x hx ↦ ⟨ha0.trans hx.1, hx.2.trans (hc_lt.le.trans hξ.2.le)⟩))
      ⟨hgc_lt.le, hga_pos.le⟩
    have ha_lt_x₀ : a < x₀ := lt_of_le_of_ne hx₀_mem.1 fun heq ↦ by linarith [heq ▸ hga_pos]
    have hx₀_Icc0c : x₀ ∈ Set.Icc 0 c := ⟨ha0.trans hx₀_mem.1, hx₀_mem.2⟩
    have hfx₀_gt : ξ < f x₀ := by
      by_contra hle
      push Not at hle
      exact ha_lt_x₀.not_ge (le_csSup hS_bdd ⟨hx₀_Icc0c, hle⟩)
    have hx₀_Icc01 : x₀ ∈ Set.Icc 0 1 := ⟨hx₀_Icc0c.1, hx₀_Icc0c.2.trans (hc_lt.le.trans hξ.2.le)⟩
    exact ⟨x₀, f x₀, hx₀_Icc0c.1, hx₀_mem.2.trans_lt hc_lt, hfx₀_gt, (hmap hx₀_Icc01).2, rfl,
      sub_eq_zero.mp hx₀_zero⟩

/-- Intrinsic `[0, 1]`-domain form of `exists_two_cycle_of_deriv_lt_neg_one`, assuming
`DifferentiableWithinAt ℝ f (Set.Icc 0 1) ξ` and `derivWithin f (Set.Icc 0 1) ξ < -1` at an
interior fixed point `ξ ∈ (0, 1)`. -/
theorem exists_two_cycle_of_derivWithin_lt_neg_one {f : ℝ → ℝ} {ξ : ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (hmap : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1))
    (hξ : ξ ∈ Set.Ioo 0 1) (hfix : f ξ = ξ)
    (hdiff : DifferentiableWithinAt ℝ f (Set.Icc 0 1) ξ)
    (hlt : derivWithin f (Set.Icc 0 1) ξ < -1) :
    ∃ x₀ x₁ : ℝ, 0 ≤ x₀ ∧ x₀ < ξ ∧ ξ < x₁ ∧ x₁ ≤ 1 ∧ f x₀ = x₁ ∧ f x₁ = x₀ := by
  have hnhds : Set.Icc 0 1 ∈ 𝓝 ξ := Icc_mem_nhds hξ.1 hξ.2
  exact exists_two_cycle_of_deriv_lt_neg_one hcont hmap hξ hfix
    (hdiff.differentiableAt hnhds) (by rwa [← derivWithin_of_mem_nhds hnhds])

/-! ### Non-vacuity and sharpness witnesses -/

/-- Concrete rational witness showing that `x ↦ 1 - (3 + x²)⁻¹` is $S$-shaped on `[0, ∞)` (with
unique inflection point `x₀ = 1`). -/
theorem isSShaped_rational_witness : IsSShaped (fun x : ℝ ↦ 1 - (3 + x ^ 2)⁻¹) := by
  set f : ℝ → ℝ := fun x ↦ 1 - (3 + x ^ 2)⁻¹
  have hpos : ∀ x : ℝ, 0 < 3 + x ^ 2 := fun x ↦ by positivity
  have hdf : ∀ x : ℝ, HasDerivAt f (2 * x / (3 + x ^ 2) ^ 2) x := fun x ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ 3 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 3
    exact ((hasDerivAt_const x 1).sub (hq.inv (hpos x).ne')).congr_deriv (by ring)
  have hderiv_eq : deriv f = fun x : ℝ ↦ 2 * x / (3 + x ^ 2) ^ 2 := funext fun x ↦ (hdf x).deriv
  have hdd : ∀ x : ℝ, HasDerivAt (deriv f)
      (6 * (3 + x ^ 2) * (1 - x ^ 2) / ((3 + x ^ 2) ^ 2) ^ 2) x := fun x ↦ by
    rw [hderiv_eq]
    have hu : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hq : HasDerivAt (fun t : ℝ ↦ 3 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 3
    have hv : HasDerivAt (fun t : ℝ ↦ (3 + t ^ 2) ^ 2) (4 * x * (3 + x ^ 2)) x :=
      (hq.pow 2).congr_deriv (by ring)
    exact (hu.div hv (pow_pos (hpos x) 2).ne').congr_deriv (by ring)
  have hcont_df : Continuous (deriv f) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hdd x).continuousAt
  refine ⟨?_, ?_, ?_, by norm_num [f], ?_, 1, zero_lt_one, ?_, ?_⟩
  · exact contDiffOn_const.sub
      ((contDiffOn_const.add (contDiffOn_id.pow 2)).inv fun x _ ↦ (hpos x).ne')
  · intro x (hx : 0 ≤ x)
    have hle : (3 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    exact Set.mem_Ici.mpr (by dsimp [f]; linarith)
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hdf x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdf x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hdf x).deriv]
    exact div_nonneg (by linarith [Set.mem_Ioi.mp hx]) (by positivity)
  · refine ⟨1, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    dsimp [f]
    linarith [inv_pos.mpr (hpos x)]
  · refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) hcont_df.continuousOn fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    rw [(hdd x).deriv]
    exact div_pos (mul_pos (by positivity) (by nlinarith [hx.1, hx.2])) (by positivity)
  · refine strictAntiOn_of_deriv_neg (convex_Ioi 1) hcont_df.continuousOn fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    rw [(hdd x).deriv]
    have hx1 : 1 < x := hx
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by nlinarith))
      (by positivity)

/-- Concrete concave-increasing witness showing that the inflection-point requirement in `IsSShaped`
is non-redundant: `x ↦ 2 - (1 + x)⁻¹` is smooth on `[0, ∞)`, maps `[0, ∞)` into `[0, ∞)`, is
monotone with positive value at `0`, and is bounded above on `[0, ∞)`, yet is not $S$-shaped. -/
theorem not_isSShaped_concave_witness :
    ContDiffOn ℝ 2 (fun x : ℝ ↦ 2 - (1 + x)⁻¹) (Set.Ici 0) ∧
      Set.MapsTo (fun x : ℝ ↦ 2 - (1 + x)⁻¹) (Set.Ici 0) (Set.Ici 0) ∧
      MonotoneOn (fun x : ℝ ↦ 2 - (1 + x)⁻¹) (Set.Ici 0) ∧
      0 < (fun x : ℝ ↦ 2 - (1 + x)⁻¹) 0 ∧
      BddAbove ((fun x : ℝ ↦ 2 - (1 + x)⁻¹) '' Set.Ici 0) ∧
      ¬ IsSShaped (fun x : ℝ ↦ 2 - (1 + x)⁻¹) := by
  set g : ℝ → ℝ := fun x ↦ 2 - (1 + x)⁻¹
  have hdg : ∀ x : ℝ, 0 ≤ x → HasDerivAt g ((1 + x) ^ 2)⁻¹ x := fun x hx ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    exact ((hasDerivAt_const x 2).sub (h1.inv (by linarith))).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_, by norm_num [g], ?_, ?_⟩
  · exact contDiffOn_const.sub
      ((contDiffOn_const.add contDiffOn_id).inv fun x (hx : 0 ≤ x) ↦ by dsimp; linarith)
  · intro x (hx : 0 ≤ x)
    have hle : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact Set.mem_Ici.mpr (by dsimp [g]; linarith)
  · intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
    have hinv : (1 + b)⁻¹ ≤ (1 + a)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    dsimp [g]
    linarith
  · refine ⟨2, ?_⟩
    rintro _ ⟨x, hx : 0 ≤ x, rfl⟩
    dsimp [g]
    linarith [inv_pos.mpr (by linarith : 0 < 1 + x)]
  · intro hS
    obtain ⟨x₀, hx₀, hm, _⟩ := hS.2.2.2.2.2
    obtain ⟨a, ha_pos, hax₀⟩ := exists_between hx₀
    obtain ⟨b, hab, hbx₀⟩ := exists_between hax₀
    have hb_pos : 0 < b := ha_pos.trans hab
    have hlt := hm ⟨ha_pos, hax₀⟩ ⟨hb_pos, hbx₀⟩ hab
    rw [(hdg a ha_pos.le).deriv, (hdg b hb_pos.le).deriv] at hlt
    exact lt_asymm hlt (inv_strictAnti₀ (by positivity) (by nlinarith))

/-- Concrete cubic witness `x ↦ 1 - 3x² + 2x³` on `[0, 1]` at `ξ = 1 / 2` jointly satisfying all
hypotheses of `exists_two_cycle_of_deriv_lt_neg_one` with `deriv _ (1 / 2) = -3 / 2 < -1` and
admitting a period-two orbit straddling `1 / 2`. -/
theorem exists_two_cycle_cubic_witness :
    ContinuousOn (fun x : ℝ ↦ 1 - 3 * x ^ 2 + 2 * x ^ 3) (Set.Icc 0 1) ∧
      Set.MapsTo (fun x : ℝ ↦ 1 - 3 * x ^ 2 + 2 * x ^ 3) (Set.Icc 0 1) (Set.Icc 0 1) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
      (fun x : ℝ ↦ 1 - 3 * x ^ 2 + 2 * x ^ 3) (1 / 2) = 1 / 2 ∧
      DifferentiableAt ℝ (fun x : ℝ ↦ 1 - 3 * x ^ 2 + 2 * x ^ 3) (1 / 2) ∧
      deriv (fun x : ℝ ↦ 1 - 3 * x ^ 2 + 2 * x ^ 3) (1 / 2) = -3 / 2 ∧
      ∃ x₀ x₁ : ℝ, 0 ≤ x₀ ∧ x₀ < 1 / 2 ∧ 1 / 2 < x₁ ∧ x₁ ≤ 1 ∧
        1 - 3 * x₀ ^ 2 + 2 * x₀ ^ 3 = x₁ ∧ 1 - 3 * x₁ ^ 2 + 2 * x₁ ^ 3 = x₀ := by
  set f : ℝ → ℝ := fun x ↦ 1 - 3 * x ^ 2 + 2 * x ^ 3
  have hcont : ContinuousOn f (Set.Icc 0 1) := by fun_prop
  have hmap : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) := fun x hx ↦
    ⟨by dsimp [f]; nlinarith [hx.1, hx.2, sq_nonneg (1 - x)],
      by dsimp [f]; nlinarith [hx.1, hx.2, sq_nonneg x]⟩
  have hξ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hfix : f (1 / 2) = 1 / 2 := by norm_num [f]
  have hd : HasDerivAt f (-3 / 2) (1 / 2) :=
    (((hasDerivAt_const (1 / 2 : ℝ) 1).sub ((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul 3)).add
      ((hasDerivAt_pow 3 (1 / 2 : ℝ)).const_mul 2)).congr_deriv (by norm_num)
  refine ⟨hcont, hmap, hξ, hfix, hd.differentiableAt, hd.deriv, ?_⟩
  exact exists_two_cycle_of_deriv_lt_neg_one hcont hmap hξ hfix hd.differentiableAt
    (by rw [hd.deriv]; norm_num)

/-- Sharpness of the slope threshold `deriv f ξ < -1` in `exists_two_cycle_of_deriv_lt_neg_one`:
the affine map `x ↦ (3 - 2x) / 4` is continuous on `[0, 1]`, maps `[0, 1]` into `[0, 1]`, fixes
`1 / 2 ∈ (0, 1)`, and is differentiable at `1 / 2` with `deriv _ (1 / 2) = -1 / 2 > -1`, yet its
second iterate fixes `x` if and only if `x = 1 / 2` and no period-two orbit with `x₀ < 1 / 2 < x₁`
exists. -/
theorem not_exists_two_cycle_affine_witness :
    ContinuousOn (fun x : ℝ ↦ (3 - 2 * x) / 4) (Set.Icc 0 1) ∧
      Set.MapsTo (fun x : ℝ ↦ (3 - 2 * x) / 4) (Set.Icc 0 1) (Set.Icc 0 1) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
      (fun x : ℝ ↦ (3 - 2 * x) / 4) (1 / 2) = 1 / 2 ∧
      DifferentiableAt ℝ (fun x : ℝ ↦ (3 - 2 * x) / 4) (1 / 2) ∧
      deriv (fun x : ℝ ↦ (3 - 2 * x) / 4) (1 / 2) = -1 / 2 ∧
      (∀ x : ℝ, (3 - 2 * ((3 - 2 * x) / 4)) / 4 = x ↔ x = 1 / 2) ∧
      ¬ ∃ x₀ x₁ : ℝ, x₀ < 1 / 2 ∧ 1 / 2 < x₁ ∧
        (3 - 2 * x₀) / 4 = x₁ ∧ (3 - 2 * x₁) / 4 = x₀ := by
  set f : ℝ → ℝ := fun x ↦ (3 - 2 * x) / 4
  have hcont : ContinuousOn f (Set.Icc 0 1) := by fun_prop
  have hmap : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun x hx ↦ ⟨by dsimp [f]; linarith [hx.2], by dsimp [f]; linarith [hx.1]⟩
  have hd : HasDerivAt f (-1 / 2) (1 / 2) :=
    (((hasDerivAt_const (1 / 2 : ℝ) 3).sub
      ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2)).div_const 4).congr_deriv (by norm_num)
  refine ⟨hcont, hmap, by norm_num, by norm_num [f], hd.differentiableAt, hd.deriv,
    fun x ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, ?_⟩
  rintro ⟨x₀, x₁, hx₀, _, h01, h10⟩
  linarith

end Papers.arxiv_2205_02025
