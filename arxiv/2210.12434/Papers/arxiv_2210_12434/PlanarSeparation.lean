module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Ren, "Box dimension of the graphs of
   the generalized Weierstrass-type functions", arXiv:2210.12434,
   https://arxiv.org/abs/2210.12434, DOI: https://doi.org/10.3934/dcds.2023068. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Module.FilledHull

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Planar Separation, Perturbed Curves, and Threshold Constants

This file formalizes the planar separation geometry, the separation radius $\varepsilon(\phi)$, the
general diameter-trapping inclusion lemma, the perturbed curves $\ell_\beta$, and the algebraic
threshold constants $c_0, c_1$ from Haojie Ren's paper on the box dimension of graphs of generalized
Weierstrass-type functions (`arXiv:2210.12434`).

## Main declarations

* `Papers.arxiv_2210_12434.one_lt_rank_euclideanSpace_fin_two`: `1 < Module.rank ℝ (EuclideanSpace
  ℝ (Fin 2))`.
* `Papers.arxiv_2210_12434.unboundedComponent_eq_compl_filledHull`: for a bounded planar set `K`,
  the complement of its filled hull is connected, unbounded, and coincides with
  `connectedComponentIn` in `Kᶜ` of every point outside `TauCeti.filledHull K`.
* `Papers.arxiv_2210_12434.SeparatesBallFromInfty`: predicate asserting `0 < ε` and `Metric.ball 0
  ε ⊆ TauCeti.filledHull K \ K`.
* `Papers.arxiv_2210_12434.sepRadius`: the maximal separation radius $\varepsilon(f)$.
* `Papers.arxiv_2210_12434.exists_translate_separatesBallFromInfty`: if a continuous `1`-periodic
  planar curve has disconnected complement, some translate separates a positive ball around `0` from
  infinity.
* `Papers.arxiv_2210_12434.two_mul_le_diam_of_separatesBallFromInfty`: `2 * ε ≤ Metric.diam K`
  whenever a bounded planar set `K` separates `B(0, ε)` from infinity.
* `Papers.arxiv_2210_12434.range_eq_image_Ico_of_periodic`,
  `Papers.arxiv_2210_12434.diam_range_eq_diam_image_Ico`: a `1`-periodic curve has the same range
  and diameter on `[0, 1)` as on `ℝ`.
* `Papers.arxiv_2210_12434.image_Ico_add_ball_subset_iUnion_smul`: general diameter-trapping
  inclusion for continuous curves `g` and separating curves `φ`.
* `Papers.arxiv_2210_12434.range_add_ball_subset_iUnion_smul`: planar covering inclusion for a
  separating continuous `1`-periodic curve.
* `Papers.arxiv_2210_12434.perturbedCurve`: the perturbed curve $\ell_\beta$.
* `Papers.arxiv_2210_12434.perturbedCurve_add_ball_subset_iUnion_smul`: planar covering inclusion
  for $\ell_\beta$.
* `Papers.arxiv_2210_12434.cubicThreshold`, `Papers.arxiv_2210_12434.quadThreshold`: the
  threshold constants $c_0, c_1$ together with their fixed-point equations, uniqueness, and
  downstream error inequalities.

## Source correspondence

* Section 3 (`\label{sec:entpor}`, lines 136–197): `Papers.arxiv_2210_12434.sepRadius`,
  `range_add_ball_subset_iUnion_smul`, `cubicThreshold` (lines 195–196).
* Section 4 (lines 273–305): `Papers.arxiv_2210_12434.perturbedCurve`,
  `perturbedCurve_add_ball_subset_iUnion_smul`, `quadThreshold` (lines 303–304).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12434

open Bornology Metric Set
open scoped NNReal Pointwise

/-- A two-dimensional Euclidean plane has real rank strictly greater than `1`. -/
theorem one_lt_rank_euclideanSpace_fin_two :
    (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [← Module.finrank_eq_rank, hfin]
  norm_num

/-- For a bounded subset `K` of the plane, the complement of `TauCeti.filledHull K` is connected
and unbounded, coincides with `connectedComponentIn Kᶜ x` for every `x ∉ TauCeti.filledHull K`,
and satisfies `Kᶜ \ (TauCeti.filledHull K)ᶜ = TauCeti.filledHull K \ K`. -/
theorem unboundedComponent_eq_compl_filledHull {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsBounded K) :
    IsConnected (TauCeti.filledHull K)ᶜ ∧
      ¬ IsBounded (TauCeti.filledHull K)ᶜ ∧
      (∀ x ∈ (TauCeti.filledHull K)ᶜ, connectedComponentIn Kᶜ x = (TauCeti.filledHull K)ᶜ) ∧
      Kᶜ \ (TauCeti.filledHull K)ᶜ = TauCeti.filledHull K \ K := by
  have hrank := one_lt_rank_euclideanSpace_fin_two
  refine ⟨TauCeti.isConnected_compl_filledHull hrank hK, ?_, fun x hx ↦
    (TauCeti.compl_filledHull_eq_connectedComponentIn hrank hK hx).symm, by ext x; simp [and_comm]⟩
  intro hb
  have huniv : IsBounded (univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    union_compl_self (TauCeti.filledHull K) ▸ (TauCeti.isBounded_filledHull.mpr hK).union hb
  exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 2)) huniv

/-- Translation commutes with `TauCeti.filledHull` in a normed additive commutative group. -/
theorem filledHull_image_sub_right {E : Type*} [NormedAddCommGroup E]
    (K : Set E) (z₀ : E) :
    TauCeti.filledHull ((· - z₀) '' K) = (· - z₀) '' TauCeti.filledHull K := by
  have hiso : Isometry (fun x : E ↦ x - z₀) := fun x y ↦ by simp [edist_dist, dist_eq_norm]
  have hiso' : Isometry (fun x : E ↦ x + z₀) := fun x y ↦ by simp [edist_dist, dist_eq_norm]
  have hcompl : ((· - z₀) '' K)ᶜ = (· - z₀) '' Kᶜ := by
    simpa only [Homeomorph.coe_subRight] using ((Homeomorph.subRight z₀).image_compl K).symm
  have hcomp_eq : ∀ x ∈ Kᶜ,
      (· - z₀) '' connectedComponentIn Kᶜ x = connectedComponentIn ((· - z₀) '' K)ᶜ (x - z₀) := by
    intro x hx
    simpa only [Homeomorph.coe_subRight, hcompl] using
      (Homeomorph.subRight z₀).image_connectedComponentIn (s := Kᶜ) hx
  ext y
  constructor
  · intro hy
    refine ⟨y + z₀, ?_, add_sub_cancel_right y z₀⟩
    rw [TauCeti.mem_filledHull_iff] at hy ⊢
    by_cases hmem : y + z₀ ∈ Kᶜ
    · have hbd : IsBounded ((· - z₀) '' connectedComponentIn Kᶜ (y + z₀)) := by
        have hcomp := hcomp_eq (y + z₀) hmem
        rw [add_sub_cancel_right] at hcomp
        exact hcomp ▸ hy
      have hback : connectedComponentIn Kᶜ (y + z₀) =
          (· + z₀) '' ((· - z₀) '' connectedComponentIn Kᶜ (y + z₀)) := by
        ext w; simp only [mem_image, exists_exists_and_eq_and, sub_add_cancel, exists_eq_right]
      exact hback ▸ hiso'.lipschitzWith.isBounded_image hbd
    · rw [connectedComponentIn_eq_empty hmem]; exact isBounded_empty
  · rintro ⟨x, hx, rfl⟩
    rw [TauCeti.mem_filledHull_iff] at hx ⊢
    by_cases hmem : x ∈ Kᶜ
    · rw [← hcomp_eq x hmem]; exact hiso.lipschitzWith.isBounded_image hx
    · have hmem' : x - z₀ ∉ ((· - z₀) '' K)ᶜ := by
        rw [hcompl]; rintro ⟨w, hw, hwx⟩; exact hmem (sub_left_injective hwx ▸ hw)
      rw [connectedComponentIn_eq_empty hmem']; exact isBounded_empty

/-- A planar subset `K` separates the open ball `Metric.ball 0 ε` from infinity when `0 < ε`
and the ball lies inside the bounded complementary components `TauCeti.filledHull K \ K`. -/
def SeparatesBallFromInfty (K : Set (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) : Prop :=
  0 < ε ∧ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε ⊆ TauCeti.filledHull K \ K

theorem separatesBallFromInfty_def (K : Set (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    SeparatesBallFromInfty K ε =
      (0 < ε ∧ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε ⊆ TauCeti.filledHull K \ K) :=
  rfl

@[simp, grind =]
theorem separatesBallFromInfty_iff (K : Set (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    SeparatesBallFromInfty K ε ↔
      0 < ε ∧ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε ⊆ TauCeti.filledHull K \ K :=
  Iff.rfl

/-- The supremum radius of an open ball around `0` separated from infinity by the range of `f`,
defaulting to `0` when no such positive radius exists. -/
noncomputable def sepRadius (f : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup {r : ℝ | 0 < r ∧
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ TauCeti.filledHull (range f) \ range f}

theorem sepRadius_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    sepRadius f =
      sSup {r : ℝ | 0 < r ∧
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ TauCeti.filledHull (range f) \ range f} :=
  rfl

/-- The separation radius `sepRadius f` is always nonnegative. -/
theorem sepRadius_nonneg (f : ℝ → EuclideanSpace ℝ (Fin 2)) : 0 ≤ sepRadius f :=
  Real.sSup_nonneg fun _ hr ↦ hr.1.le

/-- When `range f` is bounded, the set of valid separation radii is bounded above. -/
theorem bddAbove_sepRadius_set {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : IsBounded (range f)) :
    BddAbove {r : ℝ | 0 < r ∧
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ TauCeti.filledHull (range f) \ range f} := by
  refine ⟨Metric.diam (range f) / 2, fun r hr ↦ ?_⟩
  have hdiam : 2 * r ≤ Metric.diam (range f) :=
    (Metric.diam_ball_eq (0 : EuclideanSpace ℝ (Fin 2)) hr.1.le).symm.trans_le
      (TauCeti.diam_le_diam_of_subset_filledHull hf (hr.2.trans sdiff_subset))
  linarith

/-- Any radius witnessing `SeparatesBallFromInfty (range f) ε` is at most `sepRadius f`
when `range f` is bounded. -/
theorem le_sepRadius_of_separatesBallFromInfty {f : ℝ → EuclideanSpace ℝ (Fin 2)} {ε : ℝ}
    (hf : IsBounded (range f)) (hsep : SeparatesBallFromInfty (range f) ε) :
    ε ≤ sepRadius f :=
  le_csSup (bddAbove_sepRadius_set hf) hsep

/-- If `range f` is bounded and separates a ball of radius `ε` from infinity, then
`0 < sepRadius f`. -/
theorem sepRadius_pos_of_separatesBallFromInfty {f : ℝ → EuclideanSpace ℝ (Fin 2)} {ε : ℝ}
    (hf : IsBounded (range f)) (hsep : SeparatesBallFromInfty (range f) ε) :
    0 < sepRadius f :=
  hsep.1.trans_le (le_sepRadius_of_separatesBallFromInfty hf hsep)

/-- Any planar map with positive separation radius `sepRadius φ` separates the open ball
`Metric.ball 0 (sepRadius φ)` from infinity. -/
theorem separatesBallFromInfty_sepRadius {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < sepRadius φ) :
    SeparatesBallFromInfty (range φ) (sepRadius φ) := by
  refine ⟨hpos, fun x hx ↦ ?_⟩
  rw [mem_ball_zero_iff] at hx
  have hne : {r : ℝ | 0 < r ∧ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
      TauCeti.filledHull (range φ) \ range φ}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [sepRadius_def, hempty, Real.sSup_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨r, hr, hxr⟩ := exists_lt_of_lt_csSup hne (by simpa only [sepRadius_def] using hx)
  exact hr.2 (mem_ball_zero_iff.mpr hxr)

/-- For a `1`-periodic function, `range φ` coincides with the image of `[0, 1)`. -/
theorem range_eq_image_Ico_of_periodic {α : Type*} {φ : ℝ → α}
    (hper : Function.Periodic φ 1) :
    range φ = φ '' Ico 0 1 := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ zero_lt_one x
  exact ⟨y, hy, hxy.symm⟩

/-- For a `1`-periodic planar function, the diameter of `range φ` equals the diameter of
`φ '' [0, 1)`. -/
theorem diam_range_eq_diam_image_Ico {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hper : Function.Periodic φ 1) :
    Metric.diam (range φ) = Metric.diam (φ '' Ico 0 1) := by
  rw [range_eq_image_Ico_of_periodic hper]

/-- If a continuous `1`-periodic planar curve has disconnected complement, then some translate
`fun x ↦ φ x - z₀` separates a positive ball around `0` from infinity. -/
theorem exists_translate_separatesBallFromInfty {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hcont : Continuous φ) (hper : Function.Periodic φ 1)
    (hdisc : ¬ IsConnected (range φ)ᶜ) :
    ∃ z₀ : EuclideanSpace ℝ (Fin 2), ∃ ε : ℝ,
      SeparatesBallFromInfty (range (fun x ↦ φ x - z₀)) ε ∧
      0 < sepRadius (fun x ↦ φ x - z₀) := by
  have hcomp : IsCompact (range φ) := hper.compact_of_continuous one_ne_zero hcont
  have hconn_compl := (unboundedComponent_eq_compl_filledHull hcomp.isBounded).1
  have hne : (TauCeti.filledHull (range φ) \ range φ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have heq : TauCeti.filledHull (range φ) = range φ :=
      Subset.antisymm (sdiff_eq_empty.mp hempty) TauCeti.subset_filledHull
    exact hdisc (heq ▸ hconn_compl)
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hcomp.isClosed.isOpen_filledHull_sdiff z₀ hz₀
  have hrange_eq : range (fun x ↦ φ x - z₀) = (· - z₀) '' range φ := by
    ext y; simp only [mem_range, mem_image, exists_exists_eq_and]
  have hsep : SeparatesBallFromInfty (range (fun x ↦ φ x - z₀)) ε := by
    refine ⟨hεpos, fun y hy ↦ ?_⟩
    rw [mem_ball_zero_iff] at hy
    have hmem := hball (by rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact hy)
    rw [hrange_eq, filledHull_image_sub_right]
    refine ⟨⟨y + z₀, hmem.1, add_sub_cancel_right y z₀⟩, ?_⟩
    rintro ⟨w, hw, hwy⟩
    exact hmem.2 ((by simpa only [sub_add_cancel] using congrArg (· + z₀) hwy : w = y + z₀) ▸ hw)
  have hper' : Function.Periodic (fun x ↦ φ x - z₀) 1 := fun x ↦ by simp [hper x]
  have hbd' : IsBounded (range (fun x ↦ φ x - z₀)) :=
    hper'.isBounded_of_continuous one_ne_zero (hcont.sub continuous_const)
  exact ⟨z₀, ε, hsep, sepRadius_pos_of_separatesBallFromInfty hbd' hsep⟩

/-- If a bounded planar set `K` separates `Metric.ball 0 ε` from infinity, then
`2 * ε ≤ Metric.diam K`. -/
theorem two_mul_le_diam_of_separatesBallFromInfty {K : Set (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    (hK : IsBounded K) (hsep : SeparatesBallFromInfty K ε) :
    2 * ε ≤ Metric.diam K :=
  (Metric.diam_ball_eq (0 : EuclideanSpace ℝ (Fin 2)) hsep.1.le).symm.trans_le
    (TauCeti.diam_le_diam_of_subset_filledHull hK (hsep.2.trans sdiff_subset))

/-- If a bounded planar set `K` separates `Metric.ball 0 ε` from infinity, then its diameter
is strictly positive. -/
theorem diam_pos_of_separatesBallFromInfty {K : Set (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    (hK : IsBounded K) (hsep : SeparatesBallFromInfty K ε) :
    0 < Metric.diam K := by
  linarith [two_mul_le_diam_of_separatesBallFromInfty hK hsep, hsep.1]

/-- A `1`-periodic Lipschitz planar curve separating a ball of radius `ε` from infinity has
Lipschitz constant at least `2 * ε`. -/
theorem two_mul_le_lipschitz_of_separatesBallFromInfty {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {L : ℝ≥0} {ε : ℝ} (hlip : LipschitzWith L φ) (hper : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (range φ) ε) :
    2 * ε ≤ (L : ℝ) := by
  have hbd := hper.isBounded_of_continuous one_ne_zero hlip.continuous
  refine (two_mul_le_diam_of_separatesBallFromInfty hbd hsep).trans ?_
  rw [diam_range_eq_diam_image_Ico hper]
  refine Metric.diam_le_of_forall_dist_le (NNReal.coe_nonneg L) ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have hab : dist a b ≤ 1 := by
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  exact (hlip.dist_le_mul a b).trans (mul_le_of_le_one_right (NNReal.coe_nonneg L) hab)

/-- A `1`-periodic Lipschitz planar curve separating a positive ball from infinity has strictly
positive Lipschitz constant. -/
theorem lipschitz_pos_of_separatesBallFromInfty {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {L : ℝ≥0} {ε : ℝ} (hlip : LipschitzWith L φ) (hper : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (range φ) ε) :
    0 < (L : ℝ) := by
  linarith [two_mul_le_lipschitz_of_separatesBallFromInfty hlip hper hsep, hsep.1]

/-! ### General Diameter-Trapping Lemma and Planar Covering -/

/-- General diameter-trapping lemma (pointwise form): if `φ` is continuous and `1`-periodic and
separates `B(0, ε)` from infinity, `g` is continuous, `0 < lam`, and
`lam * Metric.diam (range φ) < Metric.diam (g '' Ico 0 1)`, then every point of
`g '' [0, 1) + B(0, ε * lam)` lies in `g s + lam • range φ` for some `s ∈ [0, 1)`. -/
theorem exists_mem_range_of_mem_image_Ico_add_ball {φ g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {ε lam : ℝ} (hφ : Continuous φ) (hg : Continuous g) (hper : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (range φ) ε) (hlam0 : 0 < lam)
    (hdiam : lam * Metric.diam (range φ) < Metric.diam (g '' Ico (0 : ℝ) 1))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ico (0 : ℝ) 1) {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam)) :
    ∃ s ∈ Ico (0 : ℝ) 1, ∃ w ∈ range φ, g s₀ + p₀ = g s + lam • w := by
  by_contra hnot
  push Not at hnot
  let h : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ lam⁻¹ • (g s₀ + p₀ - g s)
  have hh_cont : Continuous h := by fun_prop
  have hpre : IsPreconnected (h '' Ico (0 : ℝ) 1) :=
    isPreconnected_Ico.image h hh_cont.continuousOn
  have hdisj : Disjoint (h '' Ico (0 : ℝ) 1) (range φ) := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hw
    refine hnot s hs (h s) hw ?_
    have : lam • h s = g s₀ + p₀ - g s := by
      simp only [h, smul_smul, mul_inv_cancel₀ hlam0.ne', one_smul]
    rw [this, add_sub_cancel]
  have hp₀_ball : h s₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε := by
    rw [mem_ball_zero_iff] at hp₀ ⊢
    simp only [h, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam0]
    rw [inv_mul_lt_iff₀ hlam0]
    simpa only [mul_comm] using hp₀
  have hle : Metric.diam (h '' Ico (0 : ℝ) 1) ≤ Metric.diam (range φ) :=
    hpre.diam_le_diam_of_disjoint hdisj ⟨h s₀, mem_image_of_mem h hs₀, (hsep.2 hp₀_ball).1⟩
      (hper.isBounded_of_continuous one_ne_zero hφ)
  have hdiam_h : Metric.diam (h '' Ico (0 : ℝ) 1) =
      lam⁻¹ * Metric.diam (g '' Ico (0 : ℝ) 1) := by
    have hiso : Isometry (fun y : EuclideanSpace ℝ (Fin 2) ↦ g s₀ + p₀ - y) := fun x y ↦ by
      simp only [edist_dist, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
    have himg : h '' Ico (0 : ℝ) 1 =
        lam⁻¹ • ((fun y ↦ g s₀ + p₀ - y) '' (g '' Ico (0 : ℝ) 1)) := by
      ext z; simp only [h, mem_image, mem_smul_set, exists_exists_and_eq_and]
    rw [himg, diam_smul₀, hiso.diam_image, Real.norm_eq_abs, abs_inv, abs_of_pos hlam0]
  rw [hdiam_h, inv_mul_le_iff₀ hlam0] at hle
  linarith

/-- General diameter-trapping lemma in pointwise set-sum form:
`g '' [0, 1) + B(0, ε * lam) ⊆ ⋃ s ∈ [0, 1), (g s + lam • ·) '' range φ`. -/
theorem image_Ico_add_ball_subset_iUnion_smul {φ g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {ε lam : ℝ} (hφ : Continuous φ) (hg : Continuous g) (hper : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (range φ) ε) (hlam0 : 0 < lam)
    (hdiam : lam * Metric.diam (range φ) < Metric.diam (g '' Ico (0 : ℝ) 1)) :
    g '' Ico (0 : ℝ) 1 + Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam) ⊆
      ⋃ s ∈ Ico (0 : ℝ) 1, (fun y ↦ g s + lam • y) '' range φ := by
  rintro x ⟨_, ⟨s₀, hs₀, rfl⟩, p₀, hp₀, rfl⟩
  obtain ⟨s, hs, w, hw, hEq⟩ :=
    exists_mem_range_of_mem_image_Ico_add_ball hφ hg hper hsep hlam0 hdiam hs₀ hp₀
  exact mem_iUnion₂.mpr ⟨s, hs, w, hw, hEq.symm⟩

/-- For a continuous `1`-periodic planar curve `φ` separating `B(0, ε)` from infinity and any
`lam ∈ (0, 1)`, the thickened image `range φ + B(0, ε * lam)` is covered by the scaled translates
`φ s + lam • range φ` for `s ∈ [0, 1)`. -/
theorem range_add_ball_subset_iUnion_smul {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {ε lam : ℝ} (hφ : Continuous φ) (hper : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (range φ) ε) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    range φ + Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam) ⊆
      ⋃ s ∈ Ico (0 : ℝ) 1, (fun y ↦ φ s + lam • y) '' range φ := by
  have hdiam_pos := diam_pos_of_separatesBallFromInfty
    (hper.isBounded_of_continuous one_ne_zero hφ) hsep
  have hdiam : lam * Metric.diam (range φ) < Metric.diam (φ '' Ico (0 : ℝ) 1) := by
    rw [← diam_range_eq_diam_image_Ico hper]; nlinarith
  have hsub := image_Ico_add_ball_subset_iUnion_smul hφ hφ hper hsep hlam0 hdiam
  rwa [← range_eq_image_Ico_of_periodic hper] at hsub

/-! ### Perturbed Curve `ℓ_β` and Its Planar Covering -/

/-- The perturbed curve `ℓ_β(s) = φ(s) + λ⁻¹ • (φ(β + s / b) - φ(β))` used in the quadratic
regime `b * λ² > c`. -/
noncomputable def perturbedCurve (φ : ℝ → EuclideanSpace ℝ (Fin 2)) (lam : ℝ) (b : ℕ)
    (β s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  φ s + lam⁻¹ • (φ (β + s / (b : ℝ)) - φ β)

theorem perturbedCurve_def (φ : ℝ → EuclideanSpace ℝ (Fin 2)) (lam : ℝ) (b : ℕ) (β s : ℝ) :
    perturbedCurve φ lam b β s = φ s + lam⁻¹ • (φ (β + s / (b : ℝ)) - φ β) :=
  rfl

/-- If `φ` is continuous, then `perturbedCurve φ lam b β` is continuous in `s`. -/
theorem continuous_perturbedCurve {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : Continuous φ)
    (lam : ℝ) (b : ℕ) (β : ℝ) :
    Continuous (perturbedCurve φ lam b β) := by
  unfold perturbedCurve
  fun_prop

/-- Shifting `β` by an integer leaves `perturbedCurve φ lam b β` unchanged when `φ` is
`1`-periodic. -/
theorem perturbedCurve_add_int_beta {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hper : Function.Periodic φ 1) (lam : ℝ) (b : ℕ) (β : ℝ) (m : ℤ) (s : ℝ) :
    perturbedCurve φ lam b (β + m) s = perturbedCurve φ lam b β s := by
  have hm : ∀ x : ℝ, φ (x + m) = φ x := fun x ↦ by simpa only [mul_one] using hper.int_mul m x
  simp only [perturbedCurve_def]
  have h1 : β + (m : ℝ) + s / (b : ℝ) = (β + s / (b : ℝ)) + (m : ℝ) := by ring
  rw [h1, hm (β + s / (b : ℝ)), hm β]

/-- For a `1`-periodic curve `φ` and `1 ≤ b`, the perturbed curve at `(k * b + j) / b` coincides
with the perturbed curve at `j / b`. -/
theorem perturbedCurve_add_nat_div {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hper : Function.Periodic φ 1) (lam : ℝ) {b : ℕ} (hb : 1 ≤ b) (k j : ℕ) (s : ℝ) :
    perturbedCurve φ lam b (((k * b + j : ℕ) : ℝ) / (b : ℝ)) s =
      perturbedCurve φ lam b ((j : ℝ) / (b : ℝ)) s := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : (((k * b + j : ℕ) : ℝ) / (b : ℝ)) = (j : ℝ) / (b : ℝ) + ((k : ℤ) : ℝ) := by
    push_cast; field_simp [hb0]; ring
  rw [hsplit]
  exact perturbedCurve_add_int_beta hper lam b ((j : ℝ) / (b : ℝ)) k s

/-- Uniform deviation of `perturbedCurve φ lam b β s` from `φ s` on `[0, 1)`. -/
theorem norm_perturbedCurve_sub_self_le {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ≥0}
    {lam : ℝ} {b : ℕ} (hlip : LipschitzWith L φ) (hlam : 0 < lam) (hb : 1 ≤ b) (β : ℝ)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ‖perturbedCurve φ lam b β s - φ s‖ ≤ (L : ℝ) / ((b : ℝ) * lam) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [perturbedCurve_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hlam]
  have hdist : ‖φ (β + s / (b : ℝ)) - φ β‖ ≤ (L : ℝ) * (s / (b : ℝ)) := by
    have h := hlip.dist_le_mul (β + s / (b : ℝ)) β
    rw [dist_eq_norm, Real.dist_eq, add_sub_cancel_left,
      abs_of_nonneg (div_nonneg hs.1 hbpos.le)] at h
    exact h
  calc lam⁻¹ * ‖φ (β + s / (b : ℝ)) - φ β‖
      ≤ lam⁻¹ * ((L : ℝ) * (s / (b : ℝ))) := mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ lam⁻¹ * ((L : ℝ) * (1 / (b : ℝ))) := by gcongr; exact hs.2.le
    _ = (L : ℝ) / ((b : ℝ) * lam) := by field_simp [hbpos.ne', hlam.ne']

/-- Lipschitz bound for `perturbedCurve φ lam b β`. -/
theorem norm_perturbedCurve_sub_le {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ≥0}
    {lam : ℝ} {b : ℕ} (hlip : LipschitzWith L φ) (hlam : 0 < lam) (hb : 1 ≤ b) (β s₁ s₂ : ℝ) :
    ‖perturbedCurve φ lam b β s₁ - perturbedCurve φ lam b β s₂‖ ≤
      (L : ℝ) * (1 + ((b : ℝ) * lam)⁻¹) * |s₁ - s₂| := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrewrite : perturbedCurve φ lam b β s₁ - perturbedCurve φ lam b β s₂ =
      (φ s₁ - φ s₂) + lam⁻¹ • (φ (β + s₁ / (b : ℝ)) - φ (β + s₂ / (b : ℝ))) := by
    simp only [perturbedCurve_def, smul_sub]
    abel
  rw [hrewrite]
  have h1 : ‖φ s₁ - φ s₂‖ ≤ (L : ℝ) * |s₁ - s₂| := by
    have h := hlip.dist_le_mul s₁ s₂
    rwa [dist_eq_norm, Real.dist_eq] at h
  have h2 : ‖φ (β + s₁ / (b : ℝ)) - φ (β + s₂ / (b : ℝ))‖ ≤ (L : ℝ) * (|s₁ - s₂| / (b : ℝ)) := by
    have h := hlip.dist_le_mul (β + s₁ / (b : ℝ)) (β + s₂ / (b : ℝ))
    rw [dist_eq_norm, Real.dist_eq, add_sub_add_left_eq_sub, ← sub_div, abs_div,
      abs_of_pos hbpos] at h
    exact h
  calc ‖(φ s₁ - φ s₂) + lam⁻¹ • (φ (β + s₁ / (b : ℝ)) - φ (β + s₂ / (b : ℝ)))‖
      ≤ ‖φ s₁ - φ s₂‖ + ‖lam⁻¹ • (φ (β + s₁ / (b : ℝ)) - φ (β + s₂ / (b : ℝ)))‖ :=
        norm_add_le _ _
    _ = ‖φ s₁ - φ s₂‖ + lam⁻¹ * ‖φ (β + s₁ / (b : ℝ)) - φ (β + s₂ / (b : ℝ))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam]
    _ ≤ (L : ℝ) * |s₁ - s₂| + lam⁻¹ * ((L : ℝ) * (|s₁ - s₂| / (b : ℝ))) := by gcongr
    _ = (L : ℝ) * (1 + ((b : ℝ) * lam)⁻¹) * |s₁ - s₂| := by field_simp [hbpos.ne', hlam.ne']

/-- Lower bound on the diameter of `perturbedCurve φ lam b β '' [0, 1)` in terms of
`Metric.diam (range φ)`. -/
theorem diam_range_sub_le_diam_perturbedCurve {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ≥0}
    {lam : ℝ} {b : ℕ} (hlip : LipschitzWith L φ) (hper : Function.Periodic φ 1)
    (hlam : 0 < lam) (hb : 1 ≤ b) (β : ℝ) :
    Metric.diam (range φ) - (L : ℝ) / ((b : ℝ) * lam) ≤
      Metric.diam (perturbedCurve φ lam b β '' Ico (0 : ℝ) 1) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbd : IsBounded (perturbedCurve φ lam b β '' Ico (0 : ℝ) 1) :=
    (isCompact_Icc.image (continuous_perturbedCurve hlip.continuous lam b β)).isBounded.subset
      (image_mono Ico_subset_Icc_self)
  rw [sub_le_iff_le_add, diam_range_eq_diam_image_Ico hper]
  refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
  have hpert_dist : dist (perturbedCurve φ lam b β s₁) (perturbedCurve φ lam b β s₂) ≤
      Metric.diam (perturbedCurve φ lam b β '' Ico (0 : ℝ) 1) :=
    Metric.dist_le_diam_of_mem hbd (mem_image_of_mem _ hs₁) (mem_image_of_mem _ hs₂)
  have hdiff : ‖φ (β + s₁ / (b : ℝ)) - φ (β + s₂ / (b : ℝ))‖ ≤ (L : ℝ) / (b : ℝ) := by
    have h := hlip.dist_le_mul (β + s₁ / (b : ℝ)) (β + s₂ / (b : ℝ))
    rw [dist_eq_norm, Real.dist_eq, add_sub_add_left_eq_sub, ← sub_div, abs_div,
      abs_of_pos hbpos] at h
    have hab : |s₁ - s₂| ≤ 1 := abs_le.mpr ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
    calc ‖φ (β + s₁ / (b : ℝ)) - φ (β + s₂ / (b : ℝ))‖
        ≤ (L : ℝ) * (|s₁ - s₂| / (b : ℝ)) := h
      _ ≤ (L : ℝ) * (1 / (b : ℝ)) := by gcongr
      _ = (L : ℝ) / (b : ℝ) := by ring
  have hsplit : φ s₁ - φ s₂ =
      (perturbedCurve φ lam b β s₁ - perturbedCurve φ lam b β s₂) -
        lam⁻¹ • (φ (β + s₁ / (b : ℝ)) - φ (β + s₂ / (b : ℝ))) := by
    simp only [perturbedCurve_def, smul_sub]
    abel
  calc dist (φ s₁) (φ s₂)
      = ‖(perturbedCurve φ lam b β s₁ - perturbedCurve φ lam b β s₂) -
          lam⁻¹ • (φ (β + s₁ / (b : ℝ)) - φ (β + s₂ / (b : ℝ)))‖ := by
        rw [dist_eq_norm, hsplit]
    _ ≤ ‖perturbedCurve φ lam b β s₁ - perturbedCurve φ lam b β s₂‖ +
          ‖lam⁻¹ • (φ (β + s₁ / (b : ℝ)) - φ (β + s₂ / (b : ℝ)))‖ := norm_sub_le _ _
    _ = dist (perturbedCurve φ lam b β s₁) (perturbedCurve φ lam b β s₂) +
          lam⁻¹ * ‖φ (β + s₁ / (b : ℝ)) - φ (β + s₂ / (b : ℝ))‖ := by
        rw [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam]
    _ ≤ Metric.diam (perturbedCurve φ lam b β '' Ico (0 : ℝ) 1) + lam⁻¹ * ((L : ℝ) / (b : ℝ)) := by
        gcongr
    _ = Metric.diam (perturbedCurve φ lam b β '' Ico (0 : ℝ) 1) + (L : ℝ) / ((b : ℝ) * lam) := by
        field_simp [hbpos.ne', hlam.ne']

/-- Covering lemma for `perturbedCurve φ lam b β` (pointwise form): when `b * lam` exceeds
`L / (Metric.diam (range φ) * (1 - lam))`, every point of `ℓ_β '' [0, 1) + B(0, ε * lam)` lies
in `ℓ_β(s) + lam • range φ` for some `s ∈ [0, 1)`. -/
theorem exists_mem_range_of_mem_perturbedCurve_add_ball {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {L : ℝ≥0} {ε lam : ℝ} {b : ℕ} (hlip : LipschitzWith L φ) (hper : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (range φ) ε) (hb : 2 ≤ b) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (β : ℝ)
    (hcond : (L : ℝ) / (Metric.diam (range φ) * (1 - lam)) < (b : ℝ) * lam)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ico (0 : ℝ) 1) {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam)) :
    ∃ s ∈ Ico (0 : ℝ) 1, ∃ w ∈ range φ,
      perturbedCurve φ lam b β s₀ + p₀ = perturbedCurve φ lam b β s + lam • w := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDpos := diam_pos_of_separatesBallFromInfty
    (hper.isBounded_of_continuous one_ne_zero hlip.continuous) hsep
  have hLlt : (L : ℝ) / ((b : ℝ) * lam) < Metric.diam (range φ) * (1 - lam) := by
    rw [div_lt_iff₀ (mul_pos hbpos hlam0)]
    linarith [(div_lt_iff₀ (mul_pos hDpos (sub_pos.mpr hlam1))).mp hcond]
  have hb1 : 1 ≤ b := by omega
  have hdiam : lam * Metric.diam (range φ) <
      Metric.diam (perturbedCurve φ lam b β '' Ico (0 : ℝ) 1) := by
    linarith [diam_range_sub_le_diam_perturbedCurve hlip hper hlam0 hb1 β]
  exact exists_mem_range_of_mem_image_Ico_add_ball hlip.continuous
    (continuous_perturbedCurve hlip.continuous lam b β) hper hsep hlam0 hdiam hs₀ hp₀

/-- Covering lemma for the perturbed curve `perturbedCurve φ lam b β` in pointwise set-sum form:
`ℓ_β '' [0, 1) + B(0, ε * lam) ⊆ ⋃ s ∈ [0, 1), (ℓ_β(s) + lam • ·) '' range φ`. -/
theorem perturbedCurve_add_ball_subset_iUnion_smul {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {L : ℝ≥0} {ε lam : ℝ} {b : ℕ} (hlip : LipschitzWith L φ) (hper : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (range φ) ε) (hb : 2 ≤ b) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (β : ℝ)
    (hcond : (L : ℝ) / (Metric.diam (range φ) * (1 - lam)) < (b : ℝ) * lam) :
    perturbedCurve φ lam b β '' Ico (0 : ℝ) 1 +
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam) ⊆
      ⋃ s ∈ Ico (0 : ℝ) 1, (fun y ↦ perturbedCurve φ lam b β s + lam • y) '' range φ := by
  rintro x ⟨_, ⟨s₀, hs₀, rfl⟩, p₀, hp₀, rfl⟩
  obtain ⟨s, hs, w, hw, hEq⟩ := exists_mem_range_of_mem_perturbedCurve_add_ball hlip hper hsep hb
    hlam0 hlam1 β hcond hs₀ hp₀
  exact mem_iUnion₂.mpr ⟨s, hs, w, hw, hEq.symm⟩

/-! ### Algebraic Threshold Constants `c₀` and `c₁` -/

/-- The cubic-regime threshold constant `c₀ > 1` satisfying `c₀ = (L / ε) * (2 + 1 / (c₀ - 1))`. -/
noncomputable def cubicThreshold (L ε : ℝ) : ℝ :=
  1 + ((2 * L / ε - 1) + Real.sqrt ((2 * L / ε - 1) ^ 2 + 4 * L / ε)) / 2

theorem cubicThreshold_def (L ε : ℝ) :
    cubicThreshold L ε =
      1 + ((2 * L / ε - 1) + Real.sqrt ((2 * L / ε - 1) ^ 2 + 4 * L / ε)) / 2 :=
  rfl

/-- The quadratic-regime threshold constant `c₁ > 1` satisfying
`c₁ = (L / ε) * (4 + 1 / (c₁ - 1))`. -/
noncomputable def quadThreshold (L ε : ℝ) : ℝ :=
  1 + ((4 * L / ε - 1) + Real.sqrt ((4 * L / ε - 1) ^ 2 + 4 * L / ε)) / 2

theorem quadThreshold_def (L ε : ℝ) :
    quadThreshold L ε =
      1 + ((4 * L / ε - 1) + Real.sqrt ((4 * L / ε - 1) ^ 2 + 4 * L / ε)) / 2 :=
  rfl

private theorem threshold_gt_one_and_eq {a q : ℝ} (hq : 0 < q) :
    let t := ((a * q - 1) + Real.sqrt ((a * q - 1) ^ 2 + 4 * q)) / 2
    0 < t ∧ 1 + t = q * (a + 1 / t) := by
  dsimp only
  set d := (a * q - 1) ^ 2 + 4 * q
  set t := ((a * q - 1) + Real.sqrt d) / 2
  have hd_nonneg : 0 ≤ d := by positivity
  have hsqrt_gt : |a * q - 1| < Real.sqrt d := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have ht_pos : 0 < t := by
    have hneg : -(a * q - 1) ≤ |a * q - 1| := neg_le_abs (a * q - 1)
    change 0 < ((a * q - 1) + Real.sqrt d) / 2
    linarith
  refine ⟨ht_pos, ?_⟩
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_nonneg
  have hmul : (1 + t) * t = q * (a * t + 1) := by
    have : (2 * t - (a * q - 1)) ^ 2 = d := by
      have ht2 : 2 * t - (a * q - 1) = Real.sqrt d := by simp only [t]; ring
      rw [ht2, hsq]
    nlinarith
  have ht_ne : t ≠ 0 := ht_pos.ne'
  rw [eq_comm, mul_add, mul_one_div]
  apply mul_right_cancel₀ ht_ne
  rw [add_mul, div_mul_cancel₀ _ ht_ne]
  nlinarith

private theorem threshold_unique {a q c : ℝ} (hq : 0 < q) (hc1 : 1 < c)
    (heq : c = q * (a + 1 / (c - 1))) :
    c = 1 + ((a * q - 1) + Real.sqrt ((a * q - 1) ^ 2 + 4 * q)) / 2 := by
  set t := c - 1
  have ht_pos : 0 < t := sub_pos.mpr hc1
  have hquad : t ^ 2 - (a * q - 1) * t - q = 0 := by
    have h1 : t + 1 = q * (a + 1 / t) := by simpa only [t, sub_add_cancel] using heq
    have h2 : (t + 1) * t = q * (a * t + 1) := by
      have := congrArg (· * t) h1
      field_simp [ht_pos.ne'] at this
      linarith
    nlinarith
  have hcomp : (2 * t - (a * q - 1)) ^ 2 = (a * q - 1) ^ 2 + 4 * q := by nlinarith
  have hsqrt_eq : Real.sqrt ((a * q - 1) ^ 2 + 4 * q) = |2 * t - (a * q - 1)| := by
    rw [← hcomp, Real.sqrt_sq_eq_abs]
  have hpos_diff : 0 ≤ 2 * t - (a * q - 1) := by
    by_contra hneg
    push Not at hneg
    have : (2 * t - (a * q - 1)) ^ 2 < (a * q - 1) ^ 2 := by nlinarith
    linarith
  rw [abs_of_nonneg hpos_diff] at hsqrt_eq
  linarith

/-- For positive `L` and `ε`, `1 < cubicThreshold L ε`. -/
theorem one_lt_cubicThreshold {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    1 < cubicThreshold L ε := by
  have h := (threshold_gt_one_and_eq (a := 2) (div_pos hL hε)).1
  have h2 : 2 * (L / ε) = 2 * L / ε := by ring
  have h4 : 4 * (L / ε) = 4 * L / ε := by ring
  rw [h2, h4] at h; rw [cubicThreshold_def]; linarith

/-- `cubicThreshold L ε` satisfies `c₀ = (L / ε) * (2 + 1 / (c₀ - 1))`. -/
theorem cubicThreshold_eq {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    cubicThreshold L ε = (L / ε) * (2 + 1 / (cubicThreshold L ε - 1)) := by
  have h := (threshold_gt_one_and_eq (a := 2) (div_pos hL hε)).2
  have h2 : 2 * (L / ε) = 2 * L / ε := by ring
  have h4 : 4 * (L / ε) = 4 * L / ε := by ring
  rw [h2, h4] at h; rw [cubicThreshold_def]
  simpa only [add_sub_cancel_left] using h

/-- `cubicThreshold L ε` is the unique root greater than `1` of
`c = (L / ε) * (2 + 1 / (c - 1))`. -/
theorem eq_cubicThreshold_of_eq {L ε c : ℝ} (hL : 0 < L) (hε : 0 < ε) (hc1 : 1 < c)
    (heq : c = (L / ε) * (2 + 1 / (c - 1))) :
    c = cubicThreshold L ε := by
  have h := threshold_unique (a := 2) (div_pos hL hε) hc1 heq
  have h2 : 2 * (L / ε) = 2 * L / ε := by ring
  have h4 : 4 * (L / ε) = 4 * L / ε := by ring
  rw [h2, h4] at h
  exact h.trans (cubicThreshold_def L ε).symm

/-- For positive `L` and `ε`, `1 < quadThreshold L ε`. -/
theorem one_lt_quadThreshold {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    1 < quadThreshold L ε := by
  have h := (threshold_gt_one_and_eq (a := 4) (div_pos hL hε)).1
  have h4 : 4 * (L / ε) = 4 * L / ε := by ring
  rw [h4] at h; rw [quadThreshold_def]; linarith

/-- `quadThreshold L ε` satisfies `c₁ = (L / ε) * (4 + 1 / (c₁ - 1))`. -/
theorem quadThreshold_eq {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    quadThreshold L ε = (L / ε) * (4 + 1 / (quadThreshold L ε - 1)) := by
  have h := (threshold_gt_one_and_eq (a := 4) (div_pos hL hε)).2
  have h4 : 4 * (L / ε) = 4 * L / ε := by ring
  rw [h4] at h; rw [quadThreshold_def]
  simpa only [add_sub_cancel_left] using h

/-- `quadThreshold L ε` is the unique root greater than `1` of
`c = (L / ε) * (4 + 1 / (c - 1))`. -/
theorem eq_quadThreshold_of_eq {L ε c : ℝ} (hL : 0 < L) (hε : 0 < ε) (hc1 : 1 < c)
    (heq : c = (L / ε) * (4 + 1 / (c - 1))) :
    c = quadThreshold L ε := by
  have h := threshold_unique (a := 4) (div_pos hL hε) hc1 heq
  have h4 : 4 * (L / ε) = 4 * L / ε := by ring
  rw [h4] at h
  exact h.trans (quadThreshold_def L ε).symm

/-- The quadratic threshold `quadThreshold L ε` strictly exceeds `2 * L / Metric.diam K`
whenever a bounded planar set `K` separates `B(0, ε)` from infinity. -/
theorem two_mul_div_diam_lt_quadThreshold {K : Set (EuclideanSpace ℝ (Fin 2))} {L ε : ℝ}
    (hK : IsBounded K) (hsep : SeparatesBallFromInfty K ε) (hL : 0 < L) :
    2 * L / Metric.diam K < quadThreshold L ε := by
  have hε := hsep.1
  have h2ε := two_mul_le_diam_of_separatesBallFromInfty hK hsep
  have hdiv : 2 * L / Metric.diam K ≤ L / ε :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) h2ε).trans_eq
      (by field_simp [hε.ne'])
  have hlt : L / ε < quadThreshold L ε := by
    rw [quadThreshold_eq hL hε]
    have hpos : 0 < 1 / (quadThreshold L ε - 1) :=
      div_pos zero_lt_one (sub_pos.mpr (one_lt_quadThreshold hL hε))
    have hq : 0 < L / ε := div_pos hL hε
    nlinarith
  exact hdiv.trans_lt hlt

/-- Downstream error bound in the cubic regime `cubicThreshold L ε < b * lam ^ 3`:
`1 < b * lam` and `L * (b⁻¹ + (b * lam)⁻¹ / (1 - (b * lam)⁻¹)) < ε * lam ^ 2`. -/
theorem cubicThreshold_error_bound {L ε lam : ℝ} {b : ℕ}
    (hL : 0 < L) (hε : 0 < ε) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hb : 1 ≤ b)
    (hc : cubicThreshold L ε < (b : ℝ) * lam ^ 3) :
    1 < (b : ℝ) * lam ∧
      L * ((b : ℝ)⁻¹ + ((b : ℝ) * lam)⁻¹ / (1 - ((b : ℝ) * lam)⁻¹)) < ε * lam ^ 2 := by
  set c₀ := cubicThreshold L ε
  have hc₀_gt1 : 1 < c₀ := one_lt_cubicThreshold hL hε
  have hc₀_pos : 0 < c₀ := zero_lt_one.trans hc₀_gt1
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam3_lt : lam ^ 3 < lam := by
    have hlam2 : lam ^ 2 < 1 := by nlinarith
    nlinarith
  have hblam_gt : c₀ < (b : ℝ) * lam :=
    hc.trans (mul_lt_mul_of_pos_left hlam3_lt hbpos)
  have hblam_gt1 : 1 < (b : ℝ) * lam := hc₀_gt1.trans hblam_gt
  refine ⟨hblam_gt1, ?_⟩
  set γ := ((b : ℝ) * lam)⁻¹
  have hγ_lt_c₀ : γ < c₀⁻¹ := inv_strictAnti₀ hc₀_pos hblam_gt
  have h1γ_pos : 0 < 1 - γ :=
    sub_pos.mpr ((inv_lt_one₀ (zero_lt_one.trans hblam_gt1)).mpr hblam_gt1)
  have h1c₀_pos : 0 < 1 - c₀⁻¹ := sub_pos.mpr ((inv_lt_one₀ hc₀_pos).mpr hc₀_gt1)
  have hident : 2 + 1 / (c₀ - 1) = 1 + 1 / (1 - c₀⁻¹) := by
    field_simp [hc₀_pos.ne', (sub_pos.mpr hc₀_gt1).ne', h1c₀_pos.ne']; ring
  have hc₀_eq : c₀ = (L / ε) * (1 + 1 / (1 - c₀⁻¹)) := by
    rw [← hident]; exact cubicThreshold_eq hL hε
  have hstep1 : 1 / (1 - γ) < 1 / (1 - c₀⁻¹) :=
    one_div_lt_one_div_of_lt h1c₀_pos (by linarith)
  have hstep2 : (L / ε) * (lam + 1 / (1 - γ)) < (b : ℝ) * lam ^ 3 :=
    (mul_lt_mul_of_pos_left (by linarith) (div_pos hL hε)).trans (hc₀_eq ▸ hc)
  have hmul := mul_lt_mul_of_pos_right hstep2 (div_pos hε (mul_pos hbpos hlam0))
  have hlhs : (L / ε) * (lam + 1 / (1 - γ)) * (ε / ((b : ℝ) * lam)) =
      L * ((b : ℝ)⁻¹ + γ / (1 - γ)) := by
    have : γ = 1 / ((b : ℝ) * lam) := (one_div _).symm
    rw [this]; field_simp [hε.ne', hbpos.ne', hlam0.ne', h1γ_pos.ne']
  have hrhs : (b : ℝ) * lam ^ 3 * (ε / ((b : ℝ) * lam)) = ε * lam ^ 2 := by
    field_simp [hbpos.ne', hlam0.ne']
  linarith

/-- Downstream error bounds in the quadratic regime `quadThreshold L ε < b * lam ^ 2`:
`quadThreshold L ε < b * lam`, `3 * L / b < ε * lam ^ 2`, and
`L * (3 / b + (b * lam)⁻¹ ^ 2 / (1 - (b * lam)⁻¹)) < ε * lam ^ 2`. -/
theorem quadThreshold_error_bounds {L ε lam : ℝ} {b : ℕ}
    (hL : 0 < L) (hε : 0 < ε) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hb : 2 ≤ b)
    (hc : quadThreshold L ε < (b : ℝ) * lam ^ 2) :
    quadThreshold L ε < (b : ℝ) * lam ∧
      3 * L / (b : ℝ) < ε * lam ^ 2 ∧
      L * (3 / (b : ℝ) + ((b : ℝ) * lam)⁻¹ ^ 2 / (1 - ((b : ℝ) * lam)⁻¹)) < ε * lam ^ 2 := by
  set c₁ := quadThreshold L ε
  have hc₁_gt1 : 1 < c₁ := one_lt_quadThreshold hL hε
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁_gt1
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hblam_gt : c₁ < (b : ℝ) * lam :=
    hc.trans (mul_lt_mul_of_pos_left (by nlinarith) hbpos)
  have hblam_gt1 : 1 < (b : ℝ) * lam := hc₁_gt1.trans hblam_gt
  set γ := ((b : ℝ) * lam)⁻¹
  have hγ_lt_c₁ : γ < c₁⁻¹ := inv_strictAnti₀ hc₁_pos hblam_gt
  have h1γ_pos : 0 < 1 - γ :=
    sub_pos.mpr ((inv_lt_one₀ (zero_lt_one.trans hblam_gt1)).mpr hblam_gt1)
  have h1c₁_pos : 0 < 1 - c₁⁻¹ := sub_pos.mpr ((inv_lt_one₀ hc₁_pos).mpr hc₁_gt1)
  have hc₁_eq0 : c₁ = (L / ε) * (4 + 1 / (c₁ - 1)) := quadThreshold_eq hL hε
  have h3_lt : 3 * L / (b : ℝ) < ε * lam ^ 2 := by
    have hq : 0 < L / ε := div_pos hL hε
    have hpos : 0 < 1 / (c₁ - 1) := div_pos zero_lt_one (sub_pos.mpr hc₁_gt1)
    have h3 : 3 * (L / ε) < (b : ℝ) * lam ^ 2 := (by nlinarith : 3 * (L / ε) < c₁).trans hc
    have hmul := mul_lt_mul_of_pos_right h3 (div_pos hε hbpos)
    have hlhs : 3 * (L / ε) * (ε / (b : ℝ)) = 3 * L / (b : ℝ) := by field_simp [hε.ne', hbpos.ne']
    have hrhs : (b : ℝ) * lam ^ 2 * (ε / (b : ℝ)) = ε * lam ^ 2 := by field_simp [hbpos.ne']
    linarith
  have herr : L * (3 / (b : ℝ) + γ ^ 2 / (1 - γ)) < ε * lam ^ 2 := by
    have hident : 4 + 1 / (c₁ - 1) = 3 + 1 / (1 - c₁⁻¹) := by
      field_simp [hc₁_pos.ne', (sub_pos.mpr hc₁_gt1).ne', h1c₁_pos.ne']; ring
    have hc₁_eq : c₁ = (L / ε) * (3 + 1 / (1 - c₁⁻¹)) := hident ▸ hc₁_eq0
    have hbγ2_lt : (b : ℝ) * γ ^ 2 < c₁⁻¹ := by
      have heq : (b : ℝ) * γ ^ 2 = ((b : ℝ) * lam ^ 2)⁻¹ := by
        simp only [γ]; field_simp [hbpos.ne', hlam0.ne']
      exact heq ▸ inv_strictAnti₀ hc₁_pos hc
    have hfrac_lt : (b : ℝ) * γ ^ 2 / (1 - γ) < 1 / (1 - c₁⁻¹) :=
      (div_lt_div_of_pos_right hbγ2_lt h1γ_pos).trans
        ((div_lt_div_of_pos_right ((inv_lt_one₀ hc₁_pos).mpr hc₁_gt1) h1γ_pos).trans
          (one_div_lt_one_div_of_lt h1c₁_pos (by linarith)))
    have hstep : (L / ε) * (3 + (b : ℝ) * γ ^ 2 / (1 - γ)) < (b : ℝ) * lam ^ 2 :=
      (mul_lt_mul_of_pos_left (by linarith) (div_pos hL hε)).trans (hc₁_eq ▸ hc)
    have hmul := mul_lt_mul_of_pos_right hstep (div_pos hε hbpos)
    have hlhs : (L / ε) * (3 + (b : ℝ) * γ ^ 2 / (1 - γ)) * (ε / (b : ℝ)) =
        L * (3 / (b : ℝ) + γ ^ 2 / (1 - γ)) := by field_simp [hε.ne', hbpos.ne', h1γ_pos.ne']
    have hrhs : (b : ℝ) * lam ^ 2 * (ε / (b : ℝ)) = ε * lam ^ 2 := by field_simp [hbpos.ne']
    linarith
  exact ⟨hblam_gt, h3_lt, herr⟩

end Papers.arxiv_2210_12434
