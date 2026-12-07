module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magdalena Nowak, "Pointwise attractors
   which are not strict", arXiv:2206.03244, https://arxiv.org/abs/2206.03244. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03244.RetractAttractors
public import Mathlib.Topology.Compactification.OnePoint.Sphere

import Mathlib.Analysis.Complex.Tietze
import Mathlib.Data.Nat.Nth

/-!
# Remark 4.4: Two-Map IFS for Finite Subsets of `Circle`

This module formalizes Remark 4.4 of Magdalena Nowak, *Pointwise attractors which are not strict*
(`arXiv:2206.03244v3`), building on `RetractAttractors`:

1. **Remark 4.4 (Two-map IFS for finite subsets of `Circle`)**:
   - `circleArcShift`: continuous piecewise-linear arc-ratio rotation across the complementary
     arcs of a finite set `{Circle.exp (θ k) | k : Fin m}`.
   - `exists_two_map_ifs_circle_finite_ge_two`: for `m ≥ 2`, the two-map IFS `{φ, ψ}` with
     `ψ = φ ∘ w` has `A` as a pointwise, non-strict attractor with global basin `Set.univ`.
   - `exists_single_map_ifs_circle_singleton`: for `m = 1`, `w = id` and `{φ, ψ} = {φ}`,
     collapsing to a single-map IFS on `Circle`.

Example 4.5, Remark 4.6, and Example 4.7 on `ℝ`, `ℂ`, and `OnePoint ℂ` / `S²`
are formalized in `Papers.arxiv_2206_03244.RealLineExamples`,
`Papers.arxiv_2206_03244.ComplexSphereExamples`, and
`Papers.arxiv_2206_03244.PlanarSphereAttractors`.

## Main declarations

- `Papers.arxiv_2206_03244.exists_single_map_ifs_circle_singleton`
- `Papers.arxiv_2206_03244.cyclicNextAngle`
- `Papers.arxiv_2206_03244.circleArcShift`
- `Papers.arxiv_2206_03244.exists_two_map_ifs_circle_finite_ge_two`

## Source correspondence

- `arXiv:2206.03244v3`, Section 4, Remark 4.4:
  - `m = 1` singleton case: `exists_single_map_ifs_circle_singleton`.
  - `m ≥ 2` two-map IFS `{φ, φ ∘ w}`: `cyclicNextAngle`, `circleArcShift`,
    `exists_two_map_ifs_circle_finite_ge_two`.
- Example 4.5, Remark 4.6, and Example 4.7: see
  `Papers.arxiv_2206_03244.RealLineExamples`, `Papers.arxiv_2206_03244.ComplexSphereExamples`,
  and `Papers.arxiv_2206_03244.PlanarSphereAttractors`.

## Formalization Notes

- **Remark 4.4**: when `m = 1` (`A = {a₀} ⊂ S¹`), the piecewise-linear arc-ratio map `w`
  mapping `I₀ = S¹ \ {a₀}` to `I_{0 + 1 mod 1} = I₀` is the identity, so `ψ = φ ∘ w = φ` and
  `{φ, ψ} = {φ}` collapses to a one-map IFS (`exists_single_map_ifs_circle_singleton`), whereas
  for `m ≥ 2` the maps `φ` and `ψ` are distinct (`exists_two_map_ifs_circle_finite_ge_two`).
-/

@[expose] public section

open Filter Function Metric Set Topology TopologicalSpace
open scoped OnePoint Topology

namespace Papers.arxiv_2206_03244

/-! ### Remark 4.4: Two-Map IFS for Finite Subsets of `Circle` -/

section CircleFiniteRemark

/-- **Remark 4.4 (`m = 1` case)**: For a singleton `A = {Circle.exp θ₀} ⊂ Circle`, the
arc-ratio shift `w` fixes `I₀ = Circle \ A` and hence `ψ = φ ∘ w = φ`, so the one-map IFS `{φ}`
has `A` as a pointwise, non-strict attractor with global basin `Set.univ`. -/
theorem exists_single_map_ifs_circle_singleton (θ₀ : ℝ) :
    let A : NonemptyCompacts Circle := {Circle.exp θ₀}
    ∃ φ : C(Circle, Circle),
      pointwiseBasin {φ} A = univ ∧ IsPointwiseAttractor {φ} A ∧ ¬ IsStrictAttractor {φ} A := by
  intro A
  let φ : C(Circle, Circle) := ⟨circleFullALR θ₀, (isALRMap_circleFullALR θ₀).continuous⟩
  have hbasin : pointwiseBasin {φ} A = univ := by
    ext z
    simp only [mem_univ, iff_true, mem_pointwiseBasin_iff_of_nonempty (Finset.singleton_nonempty _)]
    have horb : ifsPointOrbit (Finset.singleton_nonempty φ) z =
        fun n ↦ ({(⇑φ)^[n] z} : NonemptyCompacts Circle) := by
      ext1 n; exact ifsPointOrbit_singleton φ z n
    rw [horb]
    obtain ⟨g, hg, hlim⟩ := (isALRMap_circleFullALR θ₀).isAttractingMap.2 z
    have hg' : g = Circle.exp θ₀ := by
      have : g ∈ fixedPoints (circleFullALR θ₀) := hg
      rwa [fixedPoints_circleFullALR, mem_singleton_iff] at this
    rw [hg'] at hlim
    exact NonemptyCompacts.continuous_singleton.continuousAt.tendsto.comp hlim
  refine ⟨φ, hbasin, isPointwiseAttractor_of_pointwiseBasin_eq_univ hbasin, ?_⟩
  have hfix : (A : Set Circle) = fixedPoints (⇑φ) := by
    rw [NonemptyCompacts.coe_singleton]
    exact (fixedPoints_circleFullALR θ₀).symm
  exact not_isStrictAttractor_fixedPoints_of_hasLocalRepellor (Finset.mem_singleton_self φ)
    hfix (isALRMap_circleFullALR θ₀).hasLocalRepellor

/-- Helper: cyclic successor angle `θ_next k` for sorted angles `θ : Fin m → ℝ` (`m ≥ 2`) with
`θ 0 < θ 1 < ... < θ (m - 1) < θ 0 + 2π`. -/
noncomputable def cyclicNextAngle {m : ℕ} (hm : 1 ≤ m) (θ : Fin m → ℝ) (k : Fin m) : ℝ :=
  if hk : k.1 + 1 < m then θ ⟨k.1 + 1, hk⟩ else θ ⟨0, hm⟩ + 2 * Real.pi

lemma cyclicNextAngle_pos {m : ℕ} (hm2 : 2 ≤ m) (θ : Fin m → ℝ)
    (hlt : ∀ k : Fin m, (hk : k.1 + 1 < m) → θ k < θ ⟨k.1 + 1, hk⟩)
    (hwrap : θ ⟨m - 1, by omega⟩ < θ ⟨0, by omega⟩ + 2 * Real.pi) (k : Fin m) :
    θ k < cyclicNextAngle (by omega) θ k := by
  dsimp only [cyclicNextAngle]
  split_ifs with hk
  · exact hlt k hk
  · have hkeq : k = ⟨m - 1, by omega⟩ := by
      apply Fin.ext; exact Nat.eq_sub_of_add_eq (Nat.le_antisymm k.2 (Nat.not_lt.mp hk))
    rw [hkeq]; exact hwrap

private lemma angle_mono_of_step_lt {m : ℕ} (θ : Fin m → ℝ)
    (hlt : ∀ k : Fin m, (hk : k.1 + 1 < m) → θ k < θ ⟨k.1 + 1, hk⟩)
    (a b : ℕ) (ha : a < m) (hb : b < m) (hab : a ≤ b) :
    θ ⟨a, ha⟩ ≤ θ ⟨b, hb⟩ := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with heq | hltab
    · have : (⟨a, ha⟩ : Fin m) = ⟨b + 1, hb⟩ := by ext; exact heq
      rw [this]
    · have hb' : b < m := Nat.lt_of_succ_lt hb
      exact (ih hb' (Nat.le_of_lt_succ hltab)).trans (hlt ⟨b, hb'⟩ hb).le

lemma cyclicNextAngle_sub_lt_two_pi {m : ℕ} (hm2 : 2 ≤ m) (θ : Fin m → ℝ)
    (hlt : ∀ k : Fin m, (hk : k.1 + 1 < m) → θ k < θ ⟨k.1 + 1, hk⟩)
    (hwrap : θ ⟨m - 1, by omega⟩ < θ ⟨0, by omega⟩ + 2 * Real.pi) (k : Fin m) :
    cyclicNextAngle (by omega) θ k - θ k < 2 * Real.pi := by
  have hm : 1 ≤ m := by omega
  have h_mono := angle_mono_of_step_lt θ hlt
  dsimp only [cyclicNextAngle]
  split_ifs with hk
  · have h0 : θ ⟨0, hm⟩ ≤ θ k := h_mono 0 k.1 hm k.2 (Nat.zero_le _)
    have h1 : θ ⟨k.1 + 1, hk⟩ ≤ θ ⟨m - 1, by omega⟩ :=
      h_mono (k.1 + 1) (m - 1) hk (by omega) (Nat.le_pred_of_lt hk)
    linarith [hwrap]
  · have hkeq : k = ⟨m - 1, by omega⟩ := by
      apply Fin.ext; exact Nat.eq_sub_of_add_eq (Nat.le_antisymm k.2 (Nat.not_lt.mp hk))
    have h01 : θ ⟨0, hm⟩ < θ ⟨1, hm2⟩ := hlt ⟨0, hm⟩ hm2
    have h1k : θ ⟨1, hm2⟩ ≤ θ ⟨m - 1, by omega⟩ :=
      h_mono 1 (m - 1) hm2 (by omega) (by omega)
    rw [hkeq]
    linarith

/-- The complementary closed arcs determined by `m ≥ 2` sorted angles cover `Circle`. -/
theorem circleArcShift_cover {m : ℕ} (hm2 : 2 ≤ m) (θ : Fin m → ℝ) :
    (⋃ k : Fin m, arcSet (θ k) (cyclicNextAngle (by omega) θ k)) = univ := by
  have hm : 1 ≤ m := by omega
  let nextθ := cyclicNextAngle hm θ
  ext z
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  let q : ℤ := ⌊(t - θ ⟨0, hm⟩) / (2 * Real.pi)⌋
  set t' := t - (q : ℝ) * (2 * Real.pi)
  have ht'_ge : θ ⟨0, hm⟩ ≤ t' := by
    have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((t - θ ⟨0, hm⟩) / (2 * Real.pi)))
    dsimp only [t']; linarith
  have ht'_lt : t' < θ ⟨0, hm⟩ + 2 * Real.pi := by
    have := (div_lt_iff₀ Real.two_pi_pos).mp
      (Int.lt_floor_add_one ((t - θ ⟨0, hm⟩) / (2 * Real.pi)))
    dsimp only [t']; linarith
  have hexp_eq : Circle.exp t' = Circle.exp t := by
    rw [Circle.exp_eq_exp]; exact ⟨-q, by dsimp only [t']; push_cast; ring⟩
  by_cases hlast : θ ⟨m - 1, by omega⟩ ≤ t'
  · refine ⟨⟨m - 1, by omega⟩, t', ⟨hlast, ?_⟩, hexp_eq⟩
    dsimp only [nextθ, cyclicNextAngle]
    have hnot : ¬ ((m - 1) + 1 < m) := by omega
    rw [dite_eq_right (fun h' ↦ absurd h' hnot)]
    exact ht'_lt.le
  · push Not at hlast
    have hex : ∃ j : ℕ, ∃ hj : j < m, t' < θ ⟨j, hj⟩ := ⟨m - 1, by omega, hlast⟩
    classical
    let j := Nat.find hex
    have hj_spec := Nat.find_spec hex
    obtain ⟨hj_lt, hj_val⟩ := hj_spec
    have hj_pos : 0 < j := by
      by_contra hj0
      have hj0_eq : j = 0 := by omega
      have h0 : t' < θ ⟨0, hm⟩ := by
        have hidx : (⟨j, hj_lt⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext hj0_eq
        rwa [hidx] at hj_val
      linarith
    have hj1_lt : j - 1 < m := by omega
    have hj1_le : θ ⟨j - 1, hj1_lt⟩ ≤ t' := by
      by_contra hlt_prev
      push Not at hlt_prev
      have hfind := Nat.find_min hex (m := j - 1) (by omega)
      exact hfind ⟨hj1_lt, hlt_prev⟩
    refine ⟨⟨j - 1, hj1_lt⟩, t', ⟨hj1_le, ?_⟩, hexp_eq⟩
    dsimp only [nextθ, cyclicNextAngle]
    have hj_succ : (j - 1) + 1 < m := by omega
    split_ifs
    have heq_idx : (⟨(j - 1) + 1, hj_succ⟩ : Fin m) = ⟨j, hj_lt⟩ := by
      ext; simp [Nat.sub_add_cancel hj_pos]
    rw [heq_idx]
    exact hj_val.le

/-- Piecewise-linear arc-ratio map sending the `k`-th complementary closed arc of `Circle` onto
the `(k + 1) mod m`-th complementary closed arc. -/
noncomputable def circleArcShiftPiece {m : ℕ} (hm2 : 2 ≤ m) (θ : Fin m → ℝ)
    (hlt : ∀ k : Fin m, (hk : k.1 + 1 < m) → θ k < θ ⟨k.1 + 1, hk⟩)
    (hwrap : θ ⟨m - 1, by omega⟩ < θ ⟨0, by omega⟩ + 2 * Real.pi)
    (k : Fin m) (z : arcSet (θ k) (cyclicNextAngle (by omega) θ k)) : Circle :=
  let hm : 1 ≤ m := by omega
  let nextθ := cyclicNextAngle hm θ
  let succIdx : Fin m := if hk : k.1 + 1 < m then ⟨k.1 + 1, hk⟩ else ⟨0, hm⟩
  let h := arcHomeomorphIcc (θ k) (nextθ k) (cyclicNextAngle_sub_lt_two_pi hm2 θ hlt hwrap k)
  let t : ℝ := (h.symm z).1
  Circle.exp (θ succIdx + (nextθ succIdx - θ succIdx) * (t - θ k) / (nextθ k - θ k))

private lemma continuous_circleArcShiftPiece {m : ℕ} (hm2 : 2 ≤ m) (θ : Fin m → ℝ)
    (hlt : ∀ k : Fin m, (hk : k.1 + 1 < m) → θ k < θ ⟨k.1 + 1, hk⟩)
    (hwrap : θ ⟨m - 1, by omega⟩ < θ ⟨0, by omega⟩ + 2 * Real.pi)
    (k : Fin m) : Continuous (circleArcShiftPiece hm2 θ hlt hwrap k) := by
  set hm : 1 ≤ m := by omega
  set nextθ := cyclicNextAngle hm θ
  set succIdx : Fin m := if hk : k.1 + 1 < m then ⟨k.1 + 1, hk⟩ else ⟨0, hm⟩
  set h := arcHomeomorphIcc (θ k) (nextθ k) (cyclicNextAngle_sub_lt_two_pi hm2 θ hlt hwrap k)
  have ht_cont : Continuous (fun z : arcSet (θ k) (nextθ k) ↦ (h.symm z).1) :=
    continuous_subtype_val.comp h.symm.continuous
  have harg_cont : Continuous (fun z : arcSet (θ k) (nextθ k) ↦
      θ succIdx + (nextθ succIdx - θ succIdx) * ((h.symm z).1 - θ k) / (nextθ k - θ k)) :=
    continuous_const.add
      ((continuous_const.mul (ht_cont.sub continuous_const)).div_const _)
  exact Circle.exp.continuous.comp harg_cont

private lemma circleArcShiftPiece_exp {m : ℕ} (hm2 : 2 ≤ m) (θ : Fin m → ℝ)
    (hlt : ∀ k : Fin m, (hk : k.1 + 1 < m) → θ k < θ ⟨k.1 + 1, hk⟩)
    (hwrap : θ ⟨m - 1, by omega⟩ < θ ⟨0, by omega⟩ + 2 * Real.pi)
    (k : Fin m) {t : ℝ} (ht : t ∈ Icc (θ k) (cyclicNextAngle (by omega) θ k))
    (hx : Circle.exp t ∈ arcSet (θ k) (cyclicNextAngle (by omega) θ k)) :
    let hm : 1 ≤ m := by omega
    let nextθ := cyclicNextAngle hm θ
    let succIdx : Fin m := if hk : k.1 + 1 < m then ⟨k.1 + 1, hk⟩ else ⟨0, hm⟩
    circleArcShiftPiece hm2 θ hlt hwrap k ⟨Circle.exp t, hx⟩ =
      Circle.exp (θ succIdx + (nextθ succIdx - θ succIdx) * (t - θ k) / (nextθ k - θ k)) := by
  dsimp only [circleArcShiftPiece]
  set hm : 1 ≤ m := by omega
  set nextθ := cyclicNextAngle hm θ
  set h := arcHomeomorphIcc (θ k) (nextθ k) (cyclicNextAngle_sub_lt_two_pi hm2 θ hlt hwrap k)
  have h_eq : h ⟨t, ht⟩ = ⟨Circle.exp t, hx⟩ := rfl
  have hsymm : h.symm ⟨Circle.exp t, hx⟩ = ⟨t, ht⟩ := h.symm_apply_eq.mpr h_eq.symm
  rw [hsymm]

private lemma circleArcShift_inter {m : ℕ} (hm2 : 2 ≤ m) (θ : Fin m → ℝ)
    (hlt : ∀ k : Fin m, (hk : k.1 + 1 < m) → θ k < θ ⟨k.1 + 1, hk⟩)
    (hwrap : θ ⟨m - 1, by omega⟩ < θ ⟨0, by omega⟩ + 2 * Real.pi)
    (k₁ k₂ : Fin m) (hne : k₁ ≠ k₂) (x : Circle)
    (h1 : x ∈ arcSet (θ k₁) (cyclicNextAngle (by omega) θ k₁))
    (h2 : x ∈ arcSet (θ k₂) (cyclicNextAngle (by omega) θ k₂)) :
    circleArcShiftPiece hm2 θ hlt hwrap k₁ ⟨x, h1⟩ =
      circleArcShiftPiece hm2 θ hlt hwrap k₂ ⟨x, h2⟩ := by
  have hm : 1 ≤ m := by omega
  set nextθ := cyclicNextAngle hm θ
  let succIdx : Fin m → Fin m := fun k ↦ if hk : k.1 + 1 < m then ⟨k.1 + 1, hk⟩ else ⟨0, hm⟩
  have hgap : ∀ k : Fin m, θ k < nextθ k := cyclicNextAngle_pos hm2 θ hlt hwrap
  have h_mono := angle_mono_of_step_lt θ hlt
  have h_in_Ico : ∀ j : Fin m, θ ⟨0, hm⟩ ≤ θ j ∧ nextθ j ≤ θ ⟨0, hm⟩ + 2 * Real.pi := by
    intro j
    have h0 : θ ⟨0, hm⟩ ≤ θ j := h_mono 0 j.1 hm j.2 (Nat.zero_le _)
    have h1j : nextθ j ≤ θ ⟨0, hm⟩ + 2 * Real.pi := by
      dsimp only [nextθ, cyclicNextAngle]
      split_ifs with hj
      · rcases eq_or_lt_of_le (Nat.le_pred_of_lt hj) with heq | hlt_last
        · have : (⟨j.1 + 1, hj⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; exact heq
          rw [this]; exact hwrap.le
        · exact (h_mono (j.1 + 1) (m - 1) hj (by omega) hlt_last.le).trans hwrap.le
      · exact le_rfl
    exact ⟨h0, h1j⟩
  have hpiece_left : ∀ (k : Fin m) (hx : Circle.exp (θ k) ∈ arcSet (θ k) (nextθ k)),
      circleArcShiftPiece hm2 θ hlt hwrap k ⟨Circle.exp (θ k), hx⟩ =
        Circle.exp (θ (succIdx k)) := fun k hx ↦ by
    rw [circleArcShiftPiece_exp hm2 θ hlt hwrap k (left_mem_Icc.mpr (hgap k).le) hx]
    simp [succIdx]
  have hpiece_right : ∀ (k : Fin m) (hx : Circle.exp (nextθ k) ∈ arcSet (θ k) (nextθ k)),
      circleArcShiftPiece hm2 θ hlt hwrap k ⟨Circle.exp (nextθ k), hx⟩ =
        Circle.exp (nextθ (succIdx k)) := fun k hx ↦ by
    rw [circleArcShiftPiece_exp hm2 θ hlt hwrap k (right_mem_Icc.mpr (hgap k).le) hx]
    have hne_k : nextθ k - θ k ≠ 0 := (sub_pos.mpr (hgap k)).ne'
    congr 1
    dsimp only [succIdx]
    rw [mul_div_cancel_right₀ _ hne_k, add_sub_cancel]
  have h_exp_succ : ∀ k : Fin m, Circle.exp (nextθ k) = Circle.exp (θ (succIdx k)) := fun k ↦ by
    dsimp only [nextθ, cyclicNextAngle, succIdx]
    split_ifs with hk
    · rfl
    · exact Circle.exp_add_two_pi _
  obtain ⟨t₁, ht₁, hxt₁⟩ := h1
  obtain ⟨t₂, ht₂, hxt₂⟩ := h2
  have ht1_b : t₁ ∈ Icc (θ ⟨0, hm⟩) (θ ⟨0, hm⟩ + 2 * Real.pi) :=
    ⟨(h_in_Ico k₁).1.trans ht₁.1, ht₁.2.trans (h_in_Ico k₁).2⟩
  have ht2_b : t₂ ∈ Icc (θ ⟨0, hm⟩) (θ ⟨0, hm⟩ + 2 * Real.pi) :=
    ⟨(h_in_Ico k₂).1.trans ht₂.1, ht₂.2.trans (h_in_Ico k₂).2⟩
  obtain ⟨q, hq⟩ := Circle.exp_eq_exp.mp (hxt₁.trans hxt₂.symm)
  have hq_gt : -2 < (q : ℝ) := by
    have : -(2 * Real.pi) ≤ t₁ - t₂ := by linarith [ht1_b.1, ht2_b.2]
    have : -(2 : ℝ) * (2 * Real.pi) < (q : ℝ) * (2 * Real.pi) := by linarith [Real.two_pi_pos]
    exact (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp this
  have hq_lt : (q : ℝ) < 2 := by
    have : t₁ - t₂ ≤ 2 * Real.pi := by linarith [ht1_b.2, ht2_b.1]
    have : (q : ℝ) * (2 * Real.pi) < 2 * (2 * Real.pi) := by linarith [Real.two_pi_pos]
    exact (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp this
  have hq_vals : q = -1 ∨ q = 0 ∨ q = 1 := by
    have h1_lt : (-2 : ℤ) < q := by exact_mod_cast hq_gt
    have h2_lt : q < (2 : ℤ) := by exact_mod_cast hq_lt
    omega
  have h_step_mono : ∀ a b : ℕ, (ha : a < m) → (hb : b < m) → a < b →
      nextθ ⟨a, ha⟩ ≤ θ ⟨b, hb⟩ := fun a b ha hb hab ↦ by
    have ha1 : a + 1 < m := lt_of_le_of_lt hab hb
    dsimp only [nextθ, cyclicNextAngle]
    split_ifs
    exact h_mono (a + 1) b ha1 hb hab
  rcases hq_vals with rfl | rfl | rfl
  · rw [Int.cast_neg, Int.cast_one] at hq
    have ht1_eq : t₁ = θ ⟨0, hm⟩ := by linarith [ht1_b.1, ht2_b.2]
    have ht2_eq : t₂ = θ ⟨0, hm⟩ + 2 * Real.pi := by linarith [ht1_b.1, ht2_b.2]
    have hk1_0 : k₁ = ⟨0, hm⟩ := by
      by_contra hne0
      have hpos : 0 < k₁.1 := Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0)
      have h0k : nextθ ⟨0, hm⟩ ≤ θ k₁ := h_step_mono 0 k₁.1 hm k₁.2 hpos
      have hgap0 := hgap ⟨0, hm⟩
      linarith [ht₁.1, ht1_eq, h0k, hgap0]
    have hk2_last : k₂ = ⟨m - 1, by omega⟩ := by
      by_contra hnel
      have hlt_last : k₂.1 < m - 1 := by
        have := k₂.2; exact lt_of_le_of_ne (Nat.le_pred_of_lt this) (fun h ↦ hnel (Fin.ext h))
      have hk2_lt : nextθ k₂ ≤ θ ⟨m - 1, by omega⟩ := by
        dsimp only [nextθ, cyclicNextAngle]
        have hk2' : k₂.1 + 1 < m := by omega
        split_ifs
        exact h_mono (k₂.1 + 1) (m - 1) hk2' (by omega) (Nat.succ_le_of_lt hlt_last)
      linarith [ht₂.2, ht2_eq, hwrap, hk2_lt]
    subst hk1_0 hk2_last
    have hnext_last : nextθ ⟨m - 1, by omega⟩ = θ ⟨0, hm⟩ + 2 * Real.pi := by
      dsimp only [nextθ, cyclicNextAngle]
      have hnot : ¬ ((m - 1) + 1 < m) := by omega
      exact dite_eq_right (fun h' ↦ absurd h' hnot)
    have ht1_pt : x = Circle.exp (θ ⟨0, hm⟩) := hxt₁.symm.trans (congrArg Circle.exp ht1_eq)
    have ht1_pt2 : x = Circle.exp (nextθ ⟨m - 1, by omega⟩) := by
      rw [ht1_pt, hnext_last, Circle.exp_add_two_pi]
    have hsucc_last : succIdx ⟨m - 1, by omega⟩ = ⟨0, hm⟩ := by
      dsimp only [succIdx]
      have hnot : ¬ ((m - 1) + 1 < m) := by omega
      exact dite_eq_right (fun h' ↦ absurd h' hnot)
    have h_eq1 : (⟨x, h1⟩ : arcSet (θ ⟨0, hm⟩) (nextθ ⟨0, hm⟩)) =
        ⟨Circle.exp (θ ⟨0, hm⟩), ht1_pt ▸ h1⟩ := Subtype.ext ht1_pt
    have h_eq2 : (⟨x, h2⟩ : arcSet (θ ⟨m - 1, by omega⟩) (nextθ ⟨m - 1, by omega⟩)) =
        ⟨Circle.exp (nextθ ⟨m - 1, by omega⟩), ht1_pt2 ▸ h2⟩ := Subtype.ext ht1_pt2
    rw [h_eq1, h_eq2, hpiece_left, hpiece_right, h_exp_succ, hsucc_last]
  · have ht_eq : t₁ = t₂ := by simpa using hq
    rw [← ht_eq] at ht₂
    rcases Nat.lt_trichotomy k₁.1 k₂.1 with hlt12 | heq | hgt12
    · have hle_mid := h_step_mono k₁.1 k₂.1 k₁.2 k₂.2 hlt12
      have ht1_n : t₁ = nextθ k₁ := by linarith [ht₁.2, ht₂.1, hle_mid]
      have ht2_t : t₁ = θ k₂ := by linarith [ht₁.2, ht₂.1, hle_mid]
      have hk2_eq : k₂ = succIdx k₁ := by
        by_cases hk2' : k₂.1 = k₁.1 + 1
        · apply Fin.ext; dsimp only [succIdx]
          have hlt1 : k₁.1 + 1 < m := by omega
          split_ifs; exact hk2'
        · exfalso
          have hlt_mid : k₁.1 + 1 < k₂.1 := by omega
          have hlt1 : k₁.1 + 1 < m := lt_trans hlt_mid k₂.2
          have hmid : nextθ ⟨k₁.1 + 1, hlt1⟩ ≤ θ k₂ :=
            h_step_mono (k₁.1 + 1) k₂.1 hlt1 k₂.2 hlt_mid
          have hpos_mid := hgap ⟨k₁.1 + 1, hlt1⟩
          have hnext1 : nextθ k₁ = θ ⟨k₁.1 + 1, hlt1⟩ := by
            dsimp only [nextθ, cyclicNextAngle]; split_ifs; rfl
          linarith
      have hpx1 : x = Circle.exp (nextθ k₁) := hxt₁.symm.trans (congrArg Circle.exp ht1_n)
      have hpx2 : x = Circle.exp (θ k₂) := hxt₁.symm.trans (congrArg Circle.exp ht2_t)
      have h_eq1 : (⟨x, h1⟩ : arcSet (θ k₁) (nextθ k₁)) =
          ⟨Circle.exp (nextθ k₁), hpx1 ▸ h1⟩ := Subtype.ext hpx1
      have h_eq2 : (⟨x, h2⟩ : arcSet (θ k₂) (nextθ k₂)) =
          ⟨Circle.exp (θ k₂), hpx2 ▸ h2⟩ := Subtype.ext hpx2
      rw [h_eq1, h_eq2, hpiece_right, hpiece_left, h_exp_succ, hk2_eq]
    · exact False.elim (hne (Fin.ext heq))
    · have hle_mid := h_step_mono k₂.1 k₁.1 k₂.2 k₁.2 hgt12
      have ht2_n : t₁ = nextθ k₂ := by linarith [ht₂.2, ht₁.1, hle_mid]
      have ht1_t : t₁ = θ k₁ := by linarith [ht₂.2, ht₁.1, hle_mid]
      have hk1_eq : k₁ = succIdx k₂ := by
        by_cases hk1' : k₁.1 = k₂.1 + 1
        · apply Fin.ext; dsimp only [succIdx]
          have hlt2 : k₂.1 + 1 < m := by omega
          split_ifs; exact hk1'
        · exfalso
          have hlt_mid : k₂.1 + 1 < k₁.1 := by omega
          have hlt2 : k₂.1 + 1 < m := lt_trans hlt_mid k₁.2
          have hmid : nextθ ⟨k₂.1 + 1, hlt2⟩ ≤ θ k₁ :=
            h_step_mono (k₂.1 + 1) k₁.1 hlt2 k₁.2 hlt_mid
          have hpos_mid := hgap ⟨k₂.1 + 1, hlt2⟩
          have hnext2 : nextθ k₂ = θ ⟨k₂.1 + 1, hlt2⟩ := by
            dsimp only [nextθ, cyclicNextAngle]; split_ifs; rfl
          linarith
      have hpx1 : x = Circle.exp (θ k₁) := hxt₁.symm.trans (congrArg Circle.exp ht1_t)
      have hpx2 : x = Circle.exp (nextθ k₂) := hxt₁.symm.trans (congrArg Circle.exp ht2_n)
      have h_eq1 : (⟨x, h1⟩ : arcSet (θ k₁) (nextθ k₁)) =
          ⟨Circle.exp (θ k₁), hpx1 ▸ h1⟩ := Subtype.ext hpx1
      have h_eq2 : (⟨x, h2⟩ : arcSet (θ k₂) (nextθ k₂)) =
          ⟨Circle.exp (nextθ k₂), hpx2 ▸ h2⟩ := Subtype.ext hpx2
      rw [h_eq1, h_eq2, hpiece_left, hpiece_right, h_exp_succ, hk1_eq]
  · rw [Int.cast_one] at hq
    have ht2_eq : t₂ = θ ⟨0, hm⟩ := by linarith [ht2_b.1, ht1_b.2]
    have ht1_eq : t₁ = θ ⟨0, hm⟩ + 2 * Real.pi := by linarith [ht2_b.1, ht1_b.2]
    have hk2_0 : k₂ = ⟨0, hm⟩ := by
      by_contra hne0
      have hpos : 0 < k₂.1 := Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0)
      have h0k : nextθ ⟨0, hm⟩ ≤ θ k₂ := h_step_mono 0 k₂.1 hm k₂.2 hpos
      have hgap0 := hgap ⟨0, hm⟩
      linarith [ht₂.1, ht2_eq, h0k, hgap0]
    have hk1_last : k₁ = ⟨m - 1, by omega⟩ := by
      by_contra hnel
      have hlt_last : k₁.1 < m - 1 := by
        have := k₁.2; exact lt_of_le_of_ne (Nat.le_pred_of_lt this) (fun h ↦ hnel (Fin.ext h))
      have hk1_lt : nextθ k₁ ≤ θ ⟨m - 1, by omega⟩ := by
        dsimp only [nextθ, cyclicNextAngle]
        have hk1' : k₁.1 + 1 < m := by omega
        split_ifs
        exact h_mono (k₁.1 + 1) (m - 1) hk1' (by omega) (Nat.succ_le_of_lt hlt_last)
      linarith [ht₁.2, ht1_eq, hwrap, hk1_lt]
    subst hk2_0 hk1_last
    have hnext_last : nextθ ⟨m - 1, by omega⟩ = θ ⟨0, hm⟩ + 2 * Real.pi := by
      dsimp only [nextθ, cyclicNextAngle]
      have hnot : ¬ ((m - 1) + 1 < m) := by omega
      exact dite_eq_right (fun h' ↦ absurd h' hnot)
    have ht1_pt : x = Circle.exp (nextθ ⟨m - 1, by omega⟩) :=
      hxt₁.symm.trans (congrArg Circle.exp (ht1_eq.trans hnext_last.symm))
    have ht1_pt2 : x = Circle.exp (θ ⟨0, hm⟩) := by
      rw [ht1_pt, hnext_last, Circle.exp_add_two_pi]
    have hsucc_last : succIdx ⟨m - 1, by omega⟩ = ⟨0, hm⟩ := by
      dsimp only [succIdx]
      have hnot : ¬ ((m - 1) + 1 < m) := by omega
      exact dite_eq_right (fun h' ↦ absurd h' hnot)
    have h_eq1 : (⟨x, h1⟩ : arcSet (θ ⟨m - 1, by omega⟩) (nextθ ⟨m - 1, by omega⟩)) =
        ⟨Circle.exp (nextθ ⟨m - 1, by omega⟩), ht1_pt ▸ h1⟩ := Subtype.ext ht1_pt
    have h_eq2 : (⟨x, h2⟩ : arcSet (θ ⟨0, hm⟩) (nextθ ⟨0, hm⟩)) =
        ⟨Circle.exp (θ ⟨0, hm⟩), ht1_pt2 ▸ h2⟩ := Subtype.ext ht1_pt2
    rw [h_eq1, h_eq2, hpiece_right, hpiece_left, h_exp_succ, hsucc_last]

/-- Continuous piecewise-linear arc-ratio shift `w : C(Circle, Circle)` for `m ≥ 2` sorted
angles `θ 0 < θ 1 < ... < θ (m - 1) < θ 0 + 2π`: on each closed arc
`arcSet (θ k) (cyclicNextAngle _ θ k)`, `w` maps linearly onto the next closed arc
`arcSet (θ (k + 1)) (cyclicNextAngle _ θ (k + 1))`. -/
noncomputable def circleArcShift {m : ℕ} (hm2 : 2 ≤ m) (θ : Fin m → ℝ)
    (hlt : ∀ k : Fin m, (hk : k.1 + 1 < m) → θ k < θ ⟨k.1 + 1, hk⟩)
    (hwrap : θ ⟨m - 1, by omega⟩ < θ ⟨0, by omega⟩ + 2 * Real.pi) :
    C(Circle, Circle) :=
  let nextθ := cyclicNextAngle (by omega) θ
  let hcov := circleArcShift_cover hm2 θ
  let e : (⋃ k : Fin m, arcSet (θ k) (nextθ k)) ≃ₜ Circle :=
    (Homeomorph.setCongr hcov).trans (Homeomorph.Set.univ Circle)
  let g : (⋃ k : Fin m, arcSet (θ k) (nextθ k)) → Circle := fun z ↦
    let k := (mem_iUnion.mp z.2).choose
    circleArcShiftPiece hm2 θ hlt hwrap k ⟨z.1, (mem_iUnion.mp z.2).choose_spec⟩
  have hg_apply : ∀ (k : Fin m) (z : ⋃ j, arcSet (θ j) (nextθ j))
      (hz : z.1 ∈ arcSet (θ k) (nextθ k)),
      g z = circleArcShiftPiece hm2 θ hlt hwrap k ⟨z.1, hz⟩ := fun k z hz ↦ by
    dsimp only [g]
    set k' := (mem_iUnion.mp z.2).choose
    set hz' := (mem_iUnion.mp z.2).choose_spec
    by_cases hkk : k' = k
    · subst hkk; rfl
    · exact circleArcShift_inter hm2 θ hlt hwrap k' k hkk z.1 hz' hz
  have hg_cont : Continuous g := by
    rw [continuous_iff_isClosed]
    intro s hs
    have hpre : g ⁻¹' s = ⋃ k : Fin m,
        (((↑) : ⋃ j, arcSet (θ j) (nextθ j) → Circle) ⁻¹' arcSet (θ k) (nextθ k)) ∩
          g ⁻¹' s := by
      ext z
      simp only [mem_preimage, mem_iUnion, mem_inter_iff]
      constructor
      · intro hzs
        obtain ⟨k, hk⟩ := mem_iUnion.mp z.2
        exact ⟨k, hk, hzs⟩
      · rintro ⟨k, _, hzs⟩
        exact hzs
    rw [hpre]
    refine isClosed_iUnion_of_finite fun k ↦ ?_
    let ιk : arcSet (θ k) (nextθ k) → ⋃ j, arcSet (θ j) (nextθ j) :=
      fun x ↦ ⟨x.1, mem_iUnion.mpr ⟨k, x.2⟩⟩
    have hιk_cont : Continuous ιk := continuous_subtype_val.subtype_mk _
    have hcomp_space : CompactSpace (arcSet (θ k) (nextθ k)) :=
      isCompact_iff_compactSpace.mp (isCompact_Icc.image Circle.exp.continuous)
    have h_eq : (((↑) : ⋃ j, arcSet (θ j) (nextθ j) → Circle) ⁻¹' arcSet (θ k) (nextθ k)) ∩
        g ⁻¹' s = ιk '' (circleArcShiftPiece hm2 θ hlt hwrap k ⁻¹' s) := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists]
      constructor
      · rintro ⟨hz1, hz2⟩
        refine ⟨z.1, hz1, ?_, rfl⟩
        rwa [← hg_apply k z hz1]
      · rintro ⟨x, hx, hxs, hxz⟩
        have hzx : z = ιk ⟨x, hx⟩ := Subtype.ext (congrArg Subtype.val hxz.symm)
        rw [hzx]
        refine ⟨hx, ?_⟩
        rw [hg_apply k (ιk ⟨x, hx⟩) hx]
        exact hxs
    rw [h_eq]
    exact ((hs.preimage (continuous_circleArcShiftPiece hm2 θ hlt hwrap k)).isCompact.image
      hιk_cont).isClosed
  ⟨g ∘ e.symm, hg_cont.comp e.symm.continuous⟩

private lemma circleArcShift_apply_of_mem_arcSet {m : ℕ} (hm2 : 2 ≤ m) (θ : Fin m → ℝ)
    (hlt : ∀ k : Fin m, (hk : k.1 + 1 < m) → θ k < θ ⟨k.1 + 1, hk⟩)
    (hwrap : θ ⟨m - 1, by omega⟩ < θ ⟨0, by omega⟩ + 2 * Real.pi)
    (k : Fin m) {x : Circle} (hx : x ∈ arcSet (θ k) (cyclicNextAngle (by omega) θ k)) :
    circleArcShift hm2 θ hlt hwrap x = circleArcShiftPiece hm2 θ hlt hwrap k ⟨x, hx⟩ := by
  dsimp only [circleArcShift]
  set nextθ := cyclicNextAngle (by omega) θ
  set e : (⋃ j : Fin m, arcSet (θ j) (nextθ j)) ≃ₜ Circle :=
    (Homeomorph.setCongr (circleArcShift_cover hm2 θ)).trans (Homeomorph.Set.univ Circle)
  set z : ⋃ j : Fin m, arcSet (θ j) (nextθ j) := e.symm x
  have hzx : z.1 = x := rfl
  have hz_mem : z.1 ∈ arcSet (θ k) (nextθ k) := hzx ▸ hx
  set k' := (mem_iUnion.mp z.2).choose
  set hz' := (mem_iUnion.mp z.2).choose_spec
  by_cases hkk : k' = k
  · subst hkk; rfl
  · exact circleArcShift_inter hm2 θ hlt hwrap k' k hkk z.1 hz' hz_mem

private lemma circleArcShift_exp_self {m : ℕ} (hm2 : 2 ≤ m) (θ : Fin m → ℝ)
    (hlt : ∀ k : Fin m, (hk : k.1 + 1 < m) → θ k < θ ⟨k.1 + 1, hk⟩)
    (hwrap : θ ⟨m - 1, by omega⟩ < θ ⟨0, by omega⟩ + 2 * Real.pi) (k : Fin m) :
    let hm : 1 ≤ m := by omega
    let succIdx : Fin m := if hk : k.1 + 1 < m then ⟨k.1 + 1, hk⟩ else ⟨0, hm⟩
    circleArcShift hm2 θ hlt hwrap (Circle.exp (θ k)) = Circle.exp (θ succIdx) := by
  have hlt_k := cyclicNextAngle_pos hm2 θ hlt hwrap k
  have hx : Circle.exp (θ k) ∈ arcSet (θ k) (cyclicNextAngle (by omega) θ k) :=
    ⟨θ k, left_mem_Icc.mpr hlt_k.le, rfl⟩
  rw [circleArcShift_apply_of_mem_arcSet hm2 θ hlt hwrap k hx,
    circleArcShiftPiece_exp hm2 θ hlt hwrap k (left_mem_Icc.mpr hlt_k.le) hx]
  simp

/-- **Remark 4.4 (`m ≥ 2` case)**: For any finite subset `A = {Circle.exp (θ k) | k : Fin m}` of
`Circle` with `m ≥ 2` and sorted angles `θ 0 < θ 1 < ... < θ (m - 1) < θ 0 + 2π`, the two-map
IFS `F = {φ, ψ}` where `φ` glues `arcQuadALR` across the complementary closed arcs `[θ k, nextθ k]`
and `ψ = φ ∘ circleArcShift` has `A` as a pointwise, non-strict attractor with global pointwise
basin `Set.univ`. -/
theorem exists_two_map_ifs_circle_finite_ge_two
    {m : ℕ} (hm2 : 2 ≤ m) (θ : Fin m → ℝ)
    (hlt : ∀ k : Fin m, (hk : k.1 + 1 < m) → θ k < θ ⟨k.1 + 1, hk⟩)
    (hwrap : θ ⟨m - 1, by omega⟩ < θ ⟨0, by omega⟩ + 2 * Real.pi) :
    let A_set : Set Circle := ⋃ k : Fin m, {Circle.exp (θ k)}
    have hA_comp : IsCompact A_set := isCompact_iUnion fun _ ↦ isCompact_singleton
    have hA_ne : A_set.Nonempty :=
      ⟨Circle.exp (θ ⟨0, by omega⟩), mem_iUnion.mpr ⟨⟨0, by omega⟩, rfl⟩⟩
    let A : NonemptyCompacts Circle := ⟨⟨A_set, hA_comp⟩, hA_ne⟩
    let _ := Classical.decEq C(Circle, Circle)
    ∃ φ ψ : C(Circle, Circle),
      pointwiseBasin (insert φ {ψ} : Finset C(Circle, Circle)) A = univ ∧
      IsPointwiseAttractor (insert φ {ψ} : Finset C(Circle, Circle)) A ∧
      ¬ IsStrictAttractor (insert φ {ψ} : Finset C(Circle, Circle)) A := by
  classical
  intro A_set hA_comp hA_ne A _
  let hm : 1 ≤ m := by omega
  let nextθ := cyclicNextAngle hm θ
  have hgap : ∀ k : Fin m, θ k < nextθ k := cyclicNextAngle_pos hm2 θ hlt hwrap
  have hgap_2pi : ∀ k : Fin m, nextθ k - θ k < 2 * Real.pi :=
    cyclicNextAngle_sub_lt_two_pi hm2 θ hlt hwrap
  let X_fam : Fin m → Set Circle := fun k ↦ arcSet (θ k) (nextθ k)
  let φ_fam : ∀ k : Fin m, X_fam k → X_fam k := fun k ↦
    arcQuadALR (θ k) (nextθ k) (hgap k) (hgap_2pi k)
  have hcov : (⋃ k, X_fam k) = univ := circleArcShift_cover hm2 θ
  have hcl : ∀ k : Fin m, IsClosed (((↑) : ⋃ j, X_fam j → Circle) ⁻¹' X_fam k) := fun k ↦
    (isCompact_Icc.image Circle.exp.continuous).isClosed.preimage continuous_subtype_val
  have hatt : ∀ k : Fin m, IsAttractingMap (φ_fam k) := fun k ↦
    (isALRMap_arcQuadALR (θ k) (nextθ k) (hgap k) (hgap_2pi k)).isAttractingMap
  have hinter : ∀ i j : Fin m, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
      (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) ∧
        (⟨x, hj⟩ : X_fam j) ∈ fixedPoints (φ_fam j) := by
    have h_mono : ∀ a b : ℕ, (ha : a < m) → (hb : b < m) → a < b →
        nextθ ⟨a, ha⟩ ≤ θ ⟨b, hb⟩ := fun a b ha hb hab ↦ by
      have ha1 : a + 1 < m := lt_of_le_of_lt hab hb
      dsimp only [nextθ, cyclicNextAngle]
      split_ifs
      have hle_step : ∀ p : ℕ, (hp : p < m) → a + 1 ≤ p →
          θ ⟨a + 1, ha1⟩ ≤ θ ⟨p, hp⟩ := fun p hp hap ↦ by
        induction p with
        | zero => omega
        | succ p ih =>
          rcases eq_or_lt_of_le hap with heq | hltp
          · have : (⟨a + 1, ha1⟩ : Fin m) = ⟨p + 1, hp⟩ := by ext; exact heq
            rw [this]
          · have hp' := Nat.lt_of_succ_lt hp
            exact (ih hp' (Nat.le_of_lt_succ hltp)).trans (hlt ⟨p, hp'⟩ hp).le
      exact hle_step b hb hab
    have h_in_Ico : ∀ j : Fin m, θ ⟨0, hm⟩ ≤ θ j ∧ nextθ j ≤ θ ⟨0, hm⟩ + 2 * Real.pi := by
      intro j
      have h0 : θ ⟨0, hm⟩ ≤ θ j := by
        rcases eq_or_lt_of_le (Nat.zero_le j.1) with heq | hpos
        · have : ⟨0, hm⟩ = j := Fin.ext heq; rw [this]
        · exact (hgap ⟨0, hm⟩).le.trans (h_mono 0 j.1 hm j.2 hpos)
      have h1 : nextθ j ≤ θ ⟨0, hm⟩ + 2 * Real.pi := by
        dsimp only [nextθ, cyclicNextAngle]
        split_ifs with hj
        · rcases eq_or_lt_of_le (Nat.le_pred_of_lt hj) with heq | hlt_last
          · have : (⟨j.1 + 1, hj⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; exact heq
            rw [this]; exact hwrap.le
          · exact (hgap ⟨j.1 + 1, hj⟩).le.trans
              ((h_mono (j.1 + 1) (m - 1) hj (by omega) hlt_last).trans hwrap.le)
        · exact le_rfl
      exact ⟨h0, h1⟩
    have h_half : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → ∀ x,
        x ∈ X_fam k₁ → x ∈ X_fam k₂ →
        x = Circle.exp (θ k₁) ∨ x = Circle.exp (nextθ k₁) := by
      intro k₁ k₂ hne x ⟨t₁, ht₁, hxt₁⟩ ⟨t₂, ht₂, hxt₂⟩
      have ht1_b : t₁ ∈ Icc (θ ⟨0, hm⟩) (θ ⟨0, hm⟩ + 2 * Real.pi) :=
        ⟨(h_in_Ico k₁).1.trans ht₁.1, ht₁.2.trans (h_in_Ico k₁).2⟩
      have ht2_b : t₂ ∈ Icc (θ ⟨0, hm⟩) (θ ⟨0, hm⟩ + 2 * Real.pi) :=
        ⟨(h_in_Ico k₂).1.trans ht₂.1, ht₂.2.trans (h_in_Ico k₂).2⟩
      obtain ⟨q, hq⟩ := Circle.exp_eq_exp.mp (hxt₁.trans hxt₂.symm)
      have hq_gt : -2 < (q : ℝ) := by
        have : -(2 * Real.pi) ≤ t₁ - t₂ := by linarith [ht1_b.1, ht2_b.2]
        have : -(2 : ℝ) * (2 * Real.pi) < (q : ℝ) * (2 * Real.pi) := by linarith [Real.two_pi_pos]
        exact (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp this
      have hq_lt : (q : ℝ) < 2 := by
        have : t₁ - t₂ ≤ 2 * Real.pi := by linarith [ht1_b.2, ht2_b.1]
        have : (q : ℝ) * (2 * Real.pi) < 2 * (2 * Real.pi) := by linarith [Real.two_pi_pos]
        exact (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp this
      have hq_vals : q = -1 ∨ q = 0 ∨ q = 1 := by
        have h1_lt : (-2 : ℤ) < q := by exact_mod_cast hq_gt
        have h2_lt : q < (2 : ℤ) := by exact_mod_cast hq_lt
        omega
      rcases hq_vals with rfl | rfl | rfl
      · rw [Int.cast_neg, Int.cast_one] at hq
        have ht1_eq : t₁ = θ ⟨0, hm⟩ := by linarith [ht1_b.1, ht2_b.2]
        have hk1_0 : k₁ = ⟨0, hm⟩ := by
          by_contra hne0
          have hpos : 0 < k₁.1 := Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0)
          have := h_mono 0 k₁.1 hm k₁.2 hpos
          have := hgap ⟨0, hm⟩
          linarith [ht₁.1, ht1_eq]
        left; rw [← hxt₁, ht1_eq, hk1_0]
      · have ht_eq : t₁ = t₂ := by simpa using hq
        rw [← ht_eq] at ht₂
        rcases Nat.lt_trichotomy k₁.1 k₂.1 with hlt12 | heq | hgt12
        · have := h_mono k₁.1 k₂.1 k₁.2 k₂.2 hlt12
          right; rw [← hxt₁, show t₁ = nextθ k₁ by linarith [ht₁.2, ht₂.1]]
        · exact False.elim (hne (Fin.ext heq))
        · have := h_mono k₂.1 k₁.1 k₂.2 k₁.2 hgt12
          left; rw [← hxt₁, show t₁ = θ k₁ by linarith [ht₁.1, ht₂.2]]
      · rw [Int.cast_one] at hq
        have ht1_eq : t₁ = θ ⟨0, hm⟩ + 2 * Real.pi := by linarith [ht2_b.1, ht1_b.2]
        have hk1_last : k₁ = ⟨m - 1, by omega⟩ := by
          by_contra hnel
          have hlt_last : k₁.1 < m - 1 := by
            have := k₁.2; exact lt_of_le_of_ne (Nat.le_pred_of_lt this) (fun h ↦ hnel (Fin.ext h))
          have hk1_lt : nextθ k₁ ≤ θ ⟨m - 1, by omega⟩ := by
            dsimp only [nextθ, cyclicNextAngle]
            have hk1' : k₁.1 + 1 < m := by omega
            split_ifs
            rcases eq_or_lt_of_le (Nat.le_pred_of_lt hk1') with heq | hlt'
            · have : (⟨k₁.1 + 1, hk1'⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; exact heq
              rw [this]
            · exact (hgap ⟨k₁.1 + 1, hk1'⟩).le.trans
                (h_mono (k₁.1 + 1) (m - 1) hk1' (by omega) hlt')
          linarith [ht₁.2, ht1_eq, hwrap]
        have hnext_last : nextθ ⟨m - 1, by omega⟩ = θ ⟨0, hm⟩ + 2 * Real.pi := by
          dsimp only [nextθ, cyclicNextAngle]
          have hnot : ¬ ((m - 1) + 1 < m) := by omega
          exact dite_eq_right (fun h' ↦ absurd h' hnot)
        right; rw [← hxt₁, ht1_eq, hk1_last, hnext_last]
    intro i j hij x hi hj
    refine ⟨?_, ?_⟩
    · change (⟨x, hi⟩ : arcSet (θ i) (nextθ i)) ∈
        fixedPoints (arcQuadALR (θ i) (nextθ i) (hgap i) (hgap_2pi i))
      rw [fixedPoints_arcQuadALR]
      rcases h_half i j hij x hi hj with h_eq | h_eq
      · left; exact Subtype.ext h_eq
      · right; exact Subtype.ext h_eq
    · change (⟨x, hj⟩ : arcSet (θ j) (nextθ j)) ∈
        fixedPoints (arcQuadALR (θ j) (nextθ j) (hgap j) (hgap_2pi j))
      rw [fixedPoints_arcQuadALR]
      rcases h_half j i hij.symm x hj hi with h_eq | h_eq
      · left; exact Subtype.ext h_eq
      · right; exact Subtype.ext h_eq
  let e : (⋃ k, X_fam k) ≃ₜ Circle :=
    (Homeomorph.setCongr hcov).trans (Homeomorph.Set.univ Circle)
  have halr_raw := isALRMap_gluedMap_of_finite_isClosed X_fam φ_fam hcl hatt hinter
    (i₀ := ⟨0, hm⟩) (isALRMap_arcQuadALR (θ ⟨0, hm⟩) (nextθ ⟨0, hm⟩) (hgap ⟨0, hm⟩)
      (hgap_2pi ⟨0, hm⟩)).hasLocalRepellor
  have halr := (isALRMap_conj_iff e).mpr halr_raw
  let φ : C(Circle, Circle) := ⟨e ∘ gluedMap X_fam φ_fam ∘ e.symm, halr.continuous⟩
  have hfix_φ : fixedPoints (⇑φ) = A_set := by
    change fixedPoints (e ∘ gluedMap X_fam φ_fam ∘ e.symm) = A_set
    rw [fixedPoints_conj, gluedMap_fixedPoints X_fam φ_fam hinter]
    ext z
    simp only [mem_image, mem_iUnion, mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨w, hw, ⟨k, hk, hfix_k⟩, rfl⟩
      have he_w : e ⟨w, mem_iUnion.mpr hw⟩ = w := rfl
      rw [he_w]
      change (⟨w, hk⟩ : arcSet (θ k) (nextθ k)) ∈
        fixedPoints (arcQuadALR (θ k) (nextθ k) (hgap k) (hgap_2pi k)) at hfix_k
      rw [fixedPoints_arcQuadALR] at hfix_k
      rcases hfix_k with h_eq | h_eq
      · have hw_eq : w = Circle.exp (θ k) := congrArg Subtype.val h_eq
        rw [hw_eq]
        exact mem_iUnion.mpr ⟨k, rfl⟩
      · have hw_eq : w = Circle.exp (nextθ k) := congrArg Subtype.val h_eq
        rw [hw_eq]
        dsimp only [nextθ, cyclicNextAngle]
        split_ifs with hk1
        · exact mem_iUnion.mpr ⟨⟨k.1 + 1, hk1⟩, rfl⟩
        · rw [Circle.exp_add_two_pi]
          exact mem_iUnion.mpr ⟨⟨0, hm⟩, rfl⟩
    · intro hz
      obtain ⟨k, hk_eq⟩ := mem_iUnion.mp hz
      have hzk : z ∈ X_fam k := by
        rw [mem_singleton_iff] at hk_eq
        rw [hk_eq]
        exact ⟨θ k, left_mem_Icc.mpr (hgap k).le, rfl⟩
      have hzm : z ∈ ⋃ j, X_fam j := by rw [hcov]; exact mem_univ z
      refine ⟨z, mem_iUnion.mp hzm, ⟨k, hzk, ?_⟩, rfl⟩
      change (⟨z, hzk⟩ : arcSet (θ k) (nextθ k)) ∈
        fixedPoints (arcQuadALR (θ k) (nextθ k) (hgap k) (hgap_2pi k))
      rw [fixedPoints_arcQuadALR]
      left
      exact Subtype.ext hk_eq
  let w := circleArcShift hm2 θ hlt hwrap
  let ψ : C(Circle, Circle) := φ.comp w
  have hφ_tend : ∀ x : Circle, ∃ g ∈ A_set, Tendsto (fun n : ℕ ↦ (⇑φ)^[n] x) atTop (𝓝 g) := by
    intro x
    obtain ⟨g, hg, hlim⟩ := halr.isAttractingMap.2 x
    rw [← hfix_φ]
    exact ⟨g, hg, hlim⟩
  have hw_exp : ∀ k : Fin m, w (Circle.exp (θ k)) =
      Circle.exp (θ (if hk : k.1 + 1 < m then ⟨k.1 + 1, hk⟩ else ⟨0, hm⟩)) :=
    circleArcShift_exp_self hm2 θ hlt hwrap
  have hφ_fix_mem : ∀ y ∈ A_set, φ y = y := fun y hy ↦ by
    rw [← hfix_φ] at hy; exact hy.eq
  have h_reach_all : ∀ g ∈ A_set, ∀ y ∈ A_set, ∃ n < m, (⇑ψ)^[n] g = y := by
    intro g hg y hy
    obtain ⟨k₀, rfl⟩ := mem_iUnion.mp hg
    obtain ⟨k₁, rfl⟩ := mem_iUnion.mp hy
    let succIdx : Fin m → Fin m := fun k ↦
      if hk : k.1 + 1 < m then ⟨k.1 + 1, hk⟩ else ⟨0, hm⟩
    have hsucc_iter : ∀ n : ℕ, (⇑ψ)^[n] (Circle.exp (θ k₀)) =
        Circle.exp (θ (succIdx^[n] k₀)) := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [iterate_succ_apply', ih]
        change φ (w (Circle.exp (θ (succIdx^[n] k₀)))) = _
        rw [hw_exp (succIdx^[n] k₀)]
        have hstep : (if hk : (succIdx^[n] k₀).1 + 1 < m then
            ⟨(succIdx^[n] k₀).1 + 1, hk⟩ else ⟨0, hm⟩) = succIdx^[n + 1] k₀ := by
          rw [iterate_succ_apply']
        rw [hstep]
        exact hφ_fix_mem (Circle.exp (θ (succIdx^[n + 1] k₀)))
          (mem_iUnion.mpr ⟨succIdx^[n + 1] k₀, rfl⟩)
    have hsucc_mod : ∀ n : ℕ, (succIdx^[n] k₀).1 = (k₀.1 + n) % m := fun n ↦ by
      induction n with
      | zero => simp [Nat.mod_eq_of_lt k₀.2]
      | succ n ih =>
        rw [iterate_succ_apply']
        dsimp only [succIdx]
        split_ifs with hlt_n
        · have h1 : (k₀.1 + n) % m + 1 < m := by
            have hlt_n' : (succIdx^[n] k₀).1 + 1 < m := hlt_n
            rwa [ih] at hlt_n'
          calc (succIdx^[n] k₀).1 + 1 = (k₀.1 + n) % m + 1 := by rw [ih]
            _ = ((k₀.1 + n) % m + 1) % m := (Nat.mod_eq_of_lt h1).symm
            _ = (k₀.1 + (n + 1)) % m := by rw [← Nat.add_assoc, Nat.mod_add_mod]
        · have h_eq : (k₀.1 + n) % m = m - 1 := by
            have hlt_n' : (k₀.1 + n) % m + 1 ≥ m := Nat.not_lt.mp (ih ▸ hlt_n)
            have := Nat.mod_lt (k₀.1 + n) (by omega : 0 < m)
            omega
          have h1 : (k₀.1 + (n + 1)) % m = 0 := by
            rw [← Nat.add_assoc, Nat.add_mod, h_eq, show (1 : ℕ) % m = 1 from Nat.mod_eq_of_lt hm2,
              show m - 1 + 1 = m by omega, Nat.mod_self]
          exact h1.symm
    let d : ℕ := (k₁.1 + m - k₀.1) % m
    have hd_lt : d < m := Nat.mod_lt _ (by omega)
    refine ⟨d, hd_lt, ?_⟩
    rw [hsucc_iter d]
    congr 2
    apply Fin.ext
    rw [hsucc_mod d]
    dsimp only [d]
    have h1 : (k₀.1 + (k₁.1 + m - k₀.1) % m) % m = (k₀.1 + (k₁.1 + m - k₀.1)) % m :=
      Nat.add_mod_mod _ _ _
    rw [h1, show k₀.1 + (k₁.1 + m - k₀.1) = k₁.1 + m by have := k₀.2; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k₁.2]
  let F : Finset C(Circle, Circle) := {φ, ψ}
  have hF_ne : F.Nonempty := Finset.insert_nonempty _ _
  have hbasin : pointwiseBasin F A = univ := by
    ext x
    simp only [mem_univ, iff_true]
    rw [mem_pointwiseBasin_iff_of_nonempty hF_ne]
    obtain ⟨g, hg, hlim_φ⟩ := hφ_tend x
    have hLi : A_set ⊆ seqSetLiminf fun n ↦ (ifsPointOrbit hF_ne x n : Set Circle) := by
      intro y hy
      obtain ⟨r, _, hr_eq⟩ := h_reach_all g hg y hy
      rw [TopologicalSpace.mem_seqSetLiminf_iff]
      intro U hU
      have hU_open : IsOpen (interior U) := isOpen_interior
      have hyU : y ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
      have hU_pre : ((⇑ψ)^[r]) ⁻¹' interior U ∈ 𝓝 g :=
        (ψ.continuous.iterate r).continuousAt.preimage_mem_nhds
          (hr_eq.symm ▸ hU_open.mem_nhds hyU)
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim_φ.eventually hU_pre)
      refine eventually_atTop.mpr ⟨N₀ + r, fun n hn ↦ ?_⟩
      have hn_r : N₀ ≤ n - r := by omega
      have hmem_orb : (⇑ψ)^[r] ((⇑φ)^[n - r] x) ∈ (ifsPointOrbit hF_ne x n : Set Circle) := by
        have h_iter : ∀ a b : ℕ, (⇑ψ)^[a] ((⇑φ)^[b] x) ∈
            (ifsPointOrbit hF_ne x (a + b) : Set Circle) := fun a b ↦ by
          induction a with
          | zero =>
            simp only [iterate_zero, id_eq, zero_add]
            clear hr_eq hU hU_open hyU hU_pre hN₀ hn hn_r
            induction b with
            | zero => simp
            | succ b ihb =>
              rw [iterate_succ_apply', coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff]
              refine ⟨φ, Finset.mem_insert_self _ _, (⇑φ)^[b] x, ?_, rfl⟩
              simpa [coe_ifsPointOrbit] using ihb
          | succ a iha =>
            rw [Nat.succ_add, iterate_succ_apply', coe_ifsPointOrbit, ifsSetOp_iterate_succ,
              mem_ifsSetOp_iff]
            refine ⟨ψ, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), _, ?_, rfl⟩
            simpa [coe_ifsPointOrbit] using iha
        have h_add : r + (n - r) = n := by omega
        have h_res := h_iter r (n - r)
        rwa [h_add] at h_res
      exact ⟨(⇑ψ)^[r] ((⇑φ)^[n - r] x), interior_subset (hN₀ (n - r) hn_r), hmem_orb⟩
    have h_u_step : ∀ (k : Fin m) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1),
        let len_k := nextθ k - θ k
        let succIdx : Fin m := if hk : k.1 + 1 < m then ⟨k.1 + 1, hk⟩ else ⟨0, hm⟩
        let len_s := nextθ succIdx - θ succIdx
        φ (Circle.exp (θ k + u * len_k)) = Circle.exp (θ k + u ^ 2 * len_k) ∧
        ψ (Circle.exp (θ k + u * len_k)) = Circle.exp (θ succIdx + u ^ 2 * len_s) := by
      intro k u hu len_k succIdx len_s
      have htk : θ k + u * len_k ∈ Icc (θ k) (nextθ k) := by
        have hlen_pos : 0 ≤ len_k := (sub_pos.mpr (hgap k)).le
        exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      have hx_mem : Circle.exp (θ k + u * len_k) ∈ X_fam k := ⟨_, htk, rfl⟩
      have hφ_eq : φ (Circle.exp (θ k + u * len_k)) = Circle.exp (θ k + u ^ 2 * len_k) := by
        have hxm : Circle.exp (θ k + u * len_k) ∈ ⋃ j, X_fam j := by rw [hcov]; exact mem_univ _
        have hval : φ (Circle.exp (θ k + u * len_k)) =
            (φ_fam k ⟨Circle.exp (θ k + u * len_k), hx_mem⟩ : Circle) := by
          change (gluedMap X_fam φ_fam ⟨_, hxm⟩ : Circle) = _
          rw [gluedMap_apply_of_mem X_fam φ_fam hinter hx_mem]
        rw [hval]
        simp only [φ_fam, arcQuadALR_apply]
        set h := arcHomeomorphIcc (θ k) (nextθ k) (hgap_2pi k)
        have h_eq : h ⟨θ k + u * len_k, htk⟩ = ⟨Circle.exp (θ k + u * len_k), hx_mem⟩ := rfl
        have hsymm : h.symm ⟨Circle.exp (θ k + u * len_k), hx_mem⟩ = ⟨θ k + u * len_k, htk⟩ :=
          h.symm_apply_eq.mpr h_eq.symm
        change Circle.exp (intervalQuadALR (θ k) (nextθ k) (hgap k)
          (h.symm ⟨Circle.exp (θ k + u * len_k), hx_mem⟩)).1 = _
        rw [hsymm]
        simp only [intervalQuadALR_apply_coe]
        have hne : nextθ k - θ k ≠ 0 := (sub_pos.mpr (hgap k)).ne'
        congr 1
        dsimp only [len_k]
        field_simp [hne]
        ring
      have hψ_eq : ψ (Circle.exp (θ k + u * len_k)) = Circle.exp (θ succIdx + u ^ 2 * len_s) := by
        change φ (w (Circle.exp (θ k + u * len_k))) = _
        have hw_mem : Circle.exp (θ k + u * len_k) ∈ arcSet (θ k) (nextθ k) := hx_mem
        rw [circleArcShift_apply_of_mem_arcSet hm2 θ hlt hwrap k hw_mem,
          circleArcShiftPiece_exp hm2 θ hlt hwrap k htk hw_mem]
        have h_arg : θ succIdx + (nextθ succIdx - θ succIdx) * (θ k + u * len_k - θ k) /
            (nextθ k - θ k) = θ succIdx + u * len_s := by
          have hne : nextθ k - θ k ≠ 0 := (sub_pos.mpr (hgap k)).ne'
          dsimp only [len_k, len_s]
          field_simp [hne]
          ring
        rw [h_arg]
        have hts : θ succIdx + u * len_s ∈ Icc (θ succIdx) (nextθ succIdx) := by
          have hlen_pos : 0 ≤ len_s := (sub_pos.mpr (hgap succIdx)).le
          exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
        have hxs_mem : Circle.exp (θ succIdx + u * len_s) ∈ X_fam succIdx := ⟨_, hts, rfl⟩
        have hxm : Circle.exp (θ succIdx + u * len_s) ∈ ⋃ j, X_fam j := by
          rw [hcov]; exact mem_univ _
        have hval : φ (Circle.exp (θ succIdx + u * len_s)) =
            (φ_fam succIdx ⟨Circle.exp (θ succIdx + u * len_s), hxs_mem⟩ : Circle) := by
          change (gluedMap X_fam φ_fam ⟨_, hxm⟩ : Circle) = _
          rw [gluedMap_apply_of_mem X_fam φ_fam hinter hxs_mem]
        rw [hval]
        simp only [φ_fam, arcQuadALR_apply]
        set hs := arcHomeomorphIcc (θ succIdx) (nextθ succIdx) (hgap_2pi succIdx)
        have h_eqs : hs ⟨θ succIdx + u * len_s, hts⟩ =
            ⟨Circle.exp (θ succIdx + u * len_s), hxs_mem⟩ := rfl
        have hsymms : hs.symm ⟨Circle.exp (θ succIdx + u * len_s), hxs_mem⟩ =
            ⟨θ succIdx + u * len_s, hts⟩ := hs.symm_apply_eq.mpr h_eqs.symm
        change Circle.exp (intervalQuadALR (θ succIdx) (nextθ succIdx) (hgap succIdx)
          (hs.symm ⟨Circle.exp (θ succIdx + u * len_s), hxs_mem⟩)).1 = _
        rw [hsymms]
        simp only [intervalQuadALR_apply_coe]
        have hne : nextθ succIdx - θ succIdx ≠ 0 := (sub_pos.mpr (hgap succIdx)).ne'
        congr 1
        dsimp only [len_s]
        field_simp [hne]
        ring
      exact ⟨hφ_eq, hψ_eq⟩
    have hx_param : ∃ k₀ : Fin m, ∃ u₀ ∈ Icc (0 : ℝ) 1,
        x = Circle.exp (θ k₀ + u₀ * (nextθ k₀ - θ k₀)) := by
      have hxm : x ∈ ⋃ k, X_fam k := by rw [hcov]; exact mem_univ x
      obtain ⟨k₀, t, ht, rfl⟩ := mem_iUnion.mp hxm
      have hlen_pos : 0 < nextθ k₀ - θ k₀ := sub_pos.mpr (hgap k₀)
      refine ⟨k₀, (t - θ k₀) / (nextθ k₀ - θ k₀),
        ⟨div_nonneg (sub_nonneg.mpr ht.1) hlen_pos.le,
          (div_le_one hlen_pos).mpr (sub_le_sub_right ht.2 _)⟩, ?_⟩
      congr 1
      rw [div_mul_cancel₀ _ hlen_pos.ne']
      ring
    obtain ⟨k₀, u₀, hu₀, hx_eq⟩ := hx_param
    have h_orb_form : ∀ n : ℕ, ∀ z ∈ (ifsPointOrbit hF_ne x n : Set Circle),
        ∃ k : Fin m, z = Circle.exp (θ k + u₀ ^ (2 ^ n) * (nextθ k - θ k)) := by
      intro n
      induction n with
      | zero =>
        intro z hz
        simp only [coe_ifsPointOrbit, ifsSetOp_iterate_zero, mem_singleton_iff] at hz
        subst hz
        exact ⟨k₀, by simpa using hx_eq⟩
      | succ n ihn =>
        intro z hz
        rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hz
        rcases hz with ⟨f, hf, y, hy, rfl⟩
        obtain ⟨k, rfl⟩ := ihn y (by simpa [coe_ifsPointOrbit] using hy)
        have hu_pow : u₀ ^ (2 ^ n) ∈ Icc (0 : ℝ) 1 :=
          ⟨pow_nonneg hu₀.1 _, pow_le_one₀ hu₀.1 hu₀.2⟩
        have hstep := h_u_step k hu_pow
        rw [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · refine ⟨k, ?_⟩
          rw [hstep.1, show (u₀ ^ 2 ^ n) ^ 2 = u₀ ^ 2 ^ (n + 1) by rw [← pow_mul, pow_succ]]
        · refine ⟨if hk : k.1 + 1 < m then ⟨k.1 + 1, hk⟩ else ⟨0, hm⟩, ?_⟩
          rw [hstep.2, show (u₀ ^ 2 ^ n) ^ 2 = u₀ ^ 2 ^ (n + 1) by rw [← pow_mul, pow_succ]]
    have hLs : seqSetLimsup (fun n ↦ (ifsPointOrbit hF_ne x n : Set Circle)) ⊆ A_set := by
      intro y hy
      have hne_orb : ∀ n, (ifsPointOrbit hF_ne x n : Set Circle).Nonempty := fun n ↦
        (ifsPointOrbit hF_ne x n).nonempty
      rw [mem_seqSetLimsup_iff_exists_seq_subseq hne_orb] at hy
      obtain ⟨z_seq, φ_sub, hz_mem, hφ_mono, hz_tend⟩ := hy
      have hk_exists : ∀ n : ℕ, ∃ k : Fin m,
          z_seq (φ_sub n) = Circle.exp (θ k + u₀ ^ (2 ^ (φ_sub n)) * (nextθ k - θ k)) :=
        fun n ↦ h_orb_form (φ_sub n) (z_seq (φ_sub n)) (hz_mem (φ_sub n))
      choose k_seq hk_seq using hk_exists
      obtain ⟨k_const, hk_inf⟩ := Finite.exists_infinite_fiber k_seq
      have h_inf_set : (k_seq ⁻¹' {k_const}).Infinite := Set.infinite_coe_iff.mp hk_inf
      have h_sub2 : ∃ sub2 : ℕ → ℕ, StrictMono sub2 ∧ ∀ n, k_seq (sub2 n) = k_const :=
        ⟨Nat.nth (· ∈ k_seq ⁻¹' {k_const}), Nat.nth_strictMono h_inf_set,
          fun n ↦ Nat.nth_mem_of_infinite h_inf_set n⟩
      obtain ⟨sub2, hsub2_mono, hk_const⟩ := h_sub2
      have h_pow_sub : Tendsto (fun n ↦ u₀ ^ (2 ^ (φ_sub (sub2 n)))) atTop
          (𝓝 (if u₀ = 1 then 1 else 0)) := by
        rcases eq_or_lt_of_le hu₀.2 with rfl | hu_lt1
        · simp
        · have hexp : Tendsto (fun n ↦ 2 ^ (φ_sub (sub2 n))) atTop atTop :=
            (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
              ((hφ_mono.comp hsub2_mono).tendsto_atTop)
          have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hu₀.1 hu_lt1).comp hexp
          simpa [hu_lt1.ne, Function.comp_def] using hpow
      have h_arg_tend : Tendsto (fun n ↦
          θ k_const + u₀ ^ (2 ^ (φ_sub (sub2 n))) * (nextθ k_const - θ k_const))
          atTop (𝓝 (θ k_const + (if u₀ = 1 then 1 else 0) * (nextθ k_const - θ k_const))) :=
        tendsto_const_nhds.add (h_pow_sub.mul tendsto_const_nhds)
      have hz_sub_eq : (fun n ↦ z_seq (φ_sub (sub2 n))) = fun n ↦
          Circle.exp (θ k_const + u₀ ^ (2 ^ (φ_sub (sub2 n))) * (nextθ k_const - θ k_const)) := by
        ext1 n
        rw [hk_seq (sub2 n), hk_const n]
      have hz_lim1 : Tendsto (fun n ↦ z_seq (φ_sub (sub2 n))) atTop
          (𝓝 (Circle.exp (θ k_const +
            (if u₀ = 1 then 1 else 0) * (nextθ k_const - θ k_const)))) := by
        rw [hz_sub_eq]
        exact (Circle.exp.continuous.tendsto _).comp h_arg_tend
      have hz_lim2 : Tendsto (fun n ↦ z_seq (φ_sub (sub2 n))) atTop (𝓝 y) :=
        hz_tend.comp hsub2_mono.tendsto_atTop
      have hy_eq : y = Circle.exp (θ k_const +
          (if u₀ = 1 then 1 else 0) * (nextθ k_const - θ k_const)) :=
        tendsto_nhds_unique hz_lim2 hz_lim1
      rw [hy_eq]
      split_ifs with hu1
      · rw [one_mul, add_sub_cancel]
        dsimp only [nextθ, cyclicNextAngle]
        split_ifs with hk1
        · exact mem_iUnion.mpr ⟨⟨k_const.1 + 1, hk1⟩, rfl⟩
        · rw [Circle.exp_add_two_pi]
          exact mem_iUnion.mpr ⟨⟨0, hm⟩, rfl⟩
      · rw [zero_mul, add_zero]
        exact mem_iUnion.mpr ⟨k_const, rfl⟩
    rw [tendsto_iff_isKuratowskiLimit, isKuratowskiLimit_iff_subset]
    exact ⟨hLi, hLs⟩
  refine ⟨φ, ψ, hbasin, isPointwiseAttractor_of_pointwiseBasin_eq_univ hbasin, ?_⟩
  have hrep : HasLocalRepellor (⇑φ) := halr.hasLocalRepellor
  exact not_isStrictAttractor_fixedPoints_of_hasLocalRepellor (Finset.mem_insert_self _ _)
    hfix_φ.symm hrep

end CircleFiniteRemark

end Papers.arxiv_2206_03244
