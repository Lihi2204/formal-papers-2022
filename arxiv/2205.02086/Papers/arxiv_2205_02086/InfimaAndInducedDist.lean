module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato, Enrico Le Donne,
   "Intrinsically Lipschitz sections and applications to metric groups", arXiv:2205.02086v2,
   https://arxiv.org/abs/2205.02086v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.SelfSimilarCovering
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2205_02086.Defs
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Topology.Order.IntermediateValue

/-!
# Infima of Intrinsically Lipschitz Sections and the Induced Fiber Distance

This module formalizes Sections 2.5 and 2.6 of Daniela Di Donato and Enrico Le Donne,
*Intrinsically Lipschitz sections and applications to metric groups* (`arXiv:2205.02086`,
`2023_10_02-DD_LD.tex`).

## Main declarations

- **Infima of intrinsically Lipschitz sections (Section 2.5)**:
  - `infTauVal`, `infTauVal_def`, `infTauVal_ne_top`, `infTauVal_eq_bot_iff`,
    `infTauVal_eq_coe_sInf`: `EReal`-valued pointwise fiber infimum.
  - `infSection`, `infSection_def`, `pi_infSection`, `leftInverse_infSection`, `tau_infSection`:
    pointwise infimum section $\phi(y) = \tau|_{\pi^{-1}(y)}^{-1}(\inf_{j \in J} \tau(\phi_j(y)))$.
  - `isCompact_closure_of_properSpace`, `isCompact_closure_of_properSpace_sublevel`: properness
    criteria implying the fiber bounded-compactness assumption.
  - `crossing_dist_le`, `bddBelow_of_bddBelow`, `isIntrinsicallyLipschitz_infSection`,
    `infSection_dichotomy`, `infSection_dichotomy_ereal`, `exists_infSection_dichotomy`:
    geodesic crossing estimate, boundedness transfer, and the dichotomy that the infimum is either
    identically $-\infty$ or an intrinsically $(k^2 + 2k)$-Lipschitz section.
- **Induced fiber distance (Section 2.6)**:
  - `fiberDist`, `fiberDist_def`, `fiberDist_nonneg`, `fiberDist_self`, `fiberDist_comm`,
    `fiberDist_eq_zero_of_eq`, `fiberDist_le_dist`, `fiberDist_eq_zero_iff`,
    `fiberDist_eq_zero_iff_preimage_eq`, `fiberDist_eq_zero_iff_of_continuous`,
    `fiberDist_not_triangle`, `fiberDist_pos_of_ne_on_range_of_isClosed_preimage`,
    `fiberDist_pos_of_ne_on_range`.
  - `setInfDist_preimage_le_infDist`, `isLipschitzQuotientWith_infDist_le_sq_mul_setInfDist`,
    `isLipschitzQuotientWith_one_infDist_eq_setInfDist`,
    `isLipschitzQuotientWith_one_fiberDist_eq_setInfDist`,
    `isLipschitzQuotientWith_infDist_sq_sharp`: comparison with `Metric.setInfDist` for
    Lipschitz quotients and submetries, together with a sharpness witness for $k^2$.
  - `fiberDist_le_dist_and_dist_le_mul_fiberDist`, `fiberDist_triangle_mul`,
    `image_ball_subset_image_ball_inter_range`: bi-Lipschitz equivalence on graphs, relaxed
    triangle inequality, and ball-image inclusions.

## Source correspondence

In `2023_10_02-DD_LD.tex` (`arXiv:2205.02086`):
- `\label{propINFIMUM}`: `infSection_dichotomy`, `infSection_dichotomy_ereal`,
  `exists_infSection_dichotomy`.
- `\label{defidf0}` and properties `(i)`–`(iv)`: `fiberDist`, `fiberDist_comm`,
  `fiberDist_eq_zero_iff`, `fiberDist_not_triangle`, `fiberDist_pos_of_ne_on_range`.
- Observations 1–2 (Section 2.6): `isLipschitzQuotientWith_infDist_le_sq_mul_setInfDist`,
  `isLipschitzQuotientWith_one_infDist_eq_setInfDist`.
- `\label{pseudodistance}` (`\label{equiBIlip}`, `\label{inclusionepalle}`):
  `fiberDist_le_dist_and_dist_le_mul_fiberDist`, `fiberDist_triangle_mul`,
  `image_ball_subset_image_ball_inter_range`.

## Formalization notes

Two constant adjustments relative to `2023_10_02-DD_LD.tex` (`arXiv:2205.02086`):
1. In `\label{propINFIMUM}`, the proof establishes the intrinsic Lipschitz constant $k^2 + 2k$
   (matching the introductory prose allowing a different constant), whereas the statement and final
   display write $k$. Here the proved constant $k^2 + 2k$ is formalized.
2. In Observation 1 of Section 2.6, a $k$-Lipschitz quotient satisfies
   $d(g_1, \mathcal{F}_{g_2}) \le k^2 d(\mathcal{F}_{g_1}, \mathcal{F}_{g_2})$ rather than $k$,
   and `isLipschitzQuotientWith_infDist_sq_sharp` shows that $k^2$ is attained.
-/

public section

namespace Papers.arxiv_2205_02086

open Filter Function Metric Set Topology
open scoped ENNReal NNReal

/-! ### Section 2.5: Infima of Intrinsically Lipschitz Sections -/

section InfimumSection

variable {X Y J : Type*}

/-- The `EReal`-valued pointwise infimum `⨅ j : J, (τ (φ j y) : EReal)` of a family of sections
`φ : J → Y → X` composed with a fiber coordinate `τ : X → ℝ`. -/
@[expose] noncomputable def infTauVal (τ : X → ℝ) (φ : J → Y → X) (y : Y) : EReal :=
  ⨅ j : J, (τ (φ j y) : EReal)

/-- Definitional unfolding of `infTauVal`. -/
theorem infTauVal_def (τ : X → ℝ) (φ : J → Y → X) (y : Y) :
    infTauVal τ φ y = ⨅ j : J, (τ (φ j y) : EReal) :=
  rfl

/-- For a nonempty index type `J`, `infTauVal τ φ y` is never `⊤`. -/
theorem infTauVal_ne_top [Nonempty J] (τ : X → ℝ) (φ : J → Y → X) (y : Y) :
    infTauVal τ φ y ≠ ⊤ := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hle : infTauVal τ φ y ≤ (τ (φ j₀ y) : EReal) := by
    rw [infTauVal_def]
    exact iInf_le (fun j ↦ (τ (φ j y) : EReal)) j₀
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

/-- `infTauVal τ φ y = ⊥` if and only if `Set.range fun j ↦ τ (φ j y)` is not bounded below
in `ℝ`. -/
theorem infTauVal_eq_bot_iff (τ : X → ℝ) (φ : J → Y → X) (y : Y) :
    infTauVal τ φ y = ⊥ ↔ ¬ BddBelow (Set.range fun j ↦ τ (φ j y)) := by
  constructor
  · intro hbot ⟨c, hc⟩
    have hle : (c : EReal) ≤ infTauVal τ φ y := by
      rw [infTauVal_def]
      exact le_iInf fun j ↦ EReal.coe_le_coe_iff.mpr (hc ⟨j, rfl⟩)
    rw [hbot] at hle
    exact EReal.coe_ne_bot c (le_bot_iff.mp hle)
  · intro hnbdd
    rw [infTauVal_def, EReal.eq_bot_iff_forall_lt]
    intro r
    have hnot : ¬ ∀ x ∈ Set.range (fun j ↦ τ (φ j y)), r ≤ x := fun h ↦ hnbdd ⟨r, h⟩
    push Not at hnot
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hnot
    exact lt_of_le_of_lt (iInf_le (fun j ↦ (τ (φ j y) : EReal)) j)
      (EReal.coe_lt_coe_iff.mpr hj)

/-- When `Set.range fun j ↦ τ (φ j y)` is bounded below, `infTauVal τ φ y` equals its real
infimum coerced into `EReal`. -/
theorem infTauVal_eq_coe_sInf [Nonempty J] {τ : X → ℝ} {φ : J → Y → X} {y : Y}
    (hbdd : BddBelow (Set.range fun j ↦ τ (φ j y))) :
    infTauVal τ φ y = ((sInf (Set.range fun j ↦ τ (φ j y)) : ℝ) : EReal) := by
  have hcoe : ((infTauVal τ φ y).toReal : EReal) = infTauVal τ φ y :=
    EReal.coe_toReal (infTauVal_ne_top τ φ y) (fun h ↦ (infTauVal_eq_bot_iff τ φ y).mp h hbdd)
  refine le_antisymm ?_ ?_
  · rw [← hcoe, EReal.coe_le_coe_iff]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨j, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hcoe.trans_le (iInf_le (fun j ↦ (τ (φ j y) : EReal)) j))
  · rw [infTauVal_def]
    exact le_iInf fun j ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨j, rfl⟩)

/-- The pointwise infimum section `y ↦ (e y).symm (sInf (Set.range fun j ↦ τ (φ j y)))` defined
using fiber homeomorphisms `e y : (π ⁻¹' {y}) ≃ₜ ℝ`. -/
@[expose] noncomputable def infSection [TopologicalSpace X] {π : X → Y}
    (e : ∀ y : Y, (π ⁻¹' {y}) ≃ₜ ℝ) (τ : X → ℝ) (φ : J → Y → X) (y : Y) : X :=
  ((e y).symm (sInf (Set.range fun j ↦ τ (φ j y))) : X)

/-- Definitional unfolding of `infSection`. -/
theorem infSection_def [TopologicalSpace X] {π : X → Y}
    (e : ∀ y : Y, (π ⁻¹' {y}) ≃ₜ ℝ) (τ : X → ℝ) (φ : J → Y → X) (y : Y) :
    infSection e τ φ y = ((e y).symm (sInf (Set.range fun j ↦ τ (φ j y))) : X) :=
  rfl

/-- `infSection` maps every `y : Y` into the fiber `π ⁻¹' {y}`. -/
theorem pi_infSection [TopologicalSpace X] {π : X → Y}
    (e : ∀ y : Y, (π ⁻¹' {y}) ≃ₜ ℝ) (τ : X → ℝ) (φ : J → Y → X) (y : Y) :
    π (infSection e τ φ y) = y := by
  rw [infSection_def]
  exact ((e y).symm (sInf (Set.range fun j ↦ τ (φ j y)))).property

/-- `infSection` is a section of `π`. -/
theorem leftInverse_infSection [TopologicalSpace X] {π : X → Y}
    (e : ∀ y : Y, (π ⁻¹' {y}) ≃ₜ ℝ) (τ : X → ℝ) (φ : J → Y → X) :
    Function.LeftInverse π (infSection e τ φ) :=
  pi_infSection e τ φ

/-- Evaluating the fiber coordinate `τ` on `infSection` recovers the pointwise infimum. -/
theorem tau_infSection [TopologicalSpace X] {π : X → Y}
    (e : ∀ y : Y, (π ⁻¹' {y}) ≃ₜ ℝ) {τ : X → ℝ}
    (he : ∀ y (x : π ⁻¹' {y}), e y x = τ x) (φ : J → Y → X) (y : Y) :
    τ (infSection e τ φ y) = sInf (Set.range fun j ↦ τ (φ j y)) := by
  rw [infSection_def, ← he y ((e y).symm _), Homeomorph.apply_symm_apply]

/-- A proper pseudometric space automatically satisfies the fiber bounded-compactness condition. -/
theorem isCompact_closure_of_properSpace [PseudoMetricSpace X] [ProperSpace X]
    (π : X → Y) (τ : X → ℝ) :
    ∀ y : Y, ∀ B : Set X, Bornology.IsBounded B →
      B ⊆ {x : X | π x = y ∧ τ x < 0} → IsCompact (closure B) :=
  fun _ _ hB _ ↦ hB.isCompact_closure

/-- If every sublevel fiber `{x : X // π x = y ∧ τ x ≤ 0}` in a metric space is proper, then the
fiber bounded-compactness condition holds. -/
theorem isCompact_closure_of_properSpace_sublevel [MetricSpace X]
    (π : X → Y) (τ : X → ℝ)
    (hprop : ∀ y : Y, ProperSpace {x : X // π x = y ∧ τ x ≤ 0}) :
    ∀ y : Y, ∀ B : Set X, Bornology.IsBounded B →
      B ⊆ {x : X | π x = y ∧ τ x < 0} → IsCompact (closure B) := by
  intro y B hB hBsub
  have _ : ProperSpace {x : X // π x = y ∧ τ x ≤ 0} := hprop y
  let S := {x : X // π x = y ∧ τ x ≤ 0}
  let B' : Set S := Subtype.val ⁻¹' B
  have hB'_bdd : Bornology.IsBounded B' := by
    rw [Metric.isBounded_iff] at hB ⊢
    obtain ⟨C, hC⟩ := hB
    exact ⟨C, fun a ha b hb ↦ hC ha hb⟩
  have hK : IsCompact (Subtype.val '' closure B' : Set X) :=
    hB'_bdd.isCompact_closure.image continuous_subtype_val
  have hBK : B ⊆ Subtype.val '' closure B' := fun x hx ↦
    ⟨⟨x, (hBsub hx).1, (hBsub hx).2.le⟩, subset_closure hx, rfl⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hBK hK.isClosed)

/-- Geodesic crossing estimate for two intrinsically `k`-Lipschitz sections `φ₁, φ₂` of an open
quotient map `π : X → Y` from a geodesic space `X`. If `τ` is continuous and injective on fibers,
and `φ₁` lies below `φ₂` at `y₁` while `φ₂` lies below `φ₁` at `y₂`, then for every
`xbar₁ ∈ π ⁻¹' {y₁}`, `dist (φ₁ y₁) (φ₂ y₂) ≤ (k ^ 2 + 2 * k) * dist (φ₂ y₂) xbar₁`. -/
theorem crossing_dist_le [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {τ : X → ℝ} (hτ_cont : Continuous τ)
    (hτ_inj : ∀ y : Y, Set.InjOn τ (π ⁻¹' {y}))
    {k : ℝ} {φ₁ φ₂ : Y → X}
    (hφ₁ : IsIntrinsicallyLipschitz π φ₁ k) (hφ₂ : IsIntrinsicallyLipschitz π φ₂ k)
    {y₁ y₂ : Y} {xbar₁ : X} (hxbar₁ : π xbar₁ = y₁)
    (h1 : τ (φ₁ y₁) ≤ τ (φ₂ y₁)) (h2 : τ (φ₂ y₂) ≤ τ (φ₁ y₂)) :
    dist (φ₁ y₁) (φ₂ y₂) ≤ (k ^ 2 + 2 * k) * dist (φ₂ y₂) xbar₁ := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (φ₂ y₂) xbar₁
  let g : ℝ → ℝ := fun t ↦ τ (φ₁ (π (γ t))) - τ (φ₂ (π (γ t)))
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    ((hτ_cont.comp ((hφ₁.continuous hπ).comp hπ.continuous)).comp_continuousOn hγ.continuousOn).sub
      ((hτ_cont.comp ((hφ₂.continuous hπ).comp hπ.continuous)).comp_continuousOn hγ.continuousOn)
  have hg0 : 0 ≤ g 0 := by
    simp only [g, hγ.source, hφ₂.leftInverse y₂]
    linarith
  have hg1 : g 1 ≤ 0 := by
    simp only [g, hγ.target, hxbar₁]
    linarith
  obtain ⟨t, ht, hgt⟩ :=
    intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hg_cont ⟨hg1, hg0⟩
  set y_star : Y := π (γ t)
  have hz_eq : φ₁ y_star = φ₂ y_star :=
    hτ_inj y_star (hφ₁.leftInverse y_star) (hφ₂.leftInverse y_star) (sub_eq_zero.mp hgt)
  set z_star : X := φ₁ y_star
  have h2_bound : dist (φ₂ y₂) z_star ≤ k * dist (φ₂ y₂) xbar₁ := by
    have hstep1 : dist (φ₂ y₂) z_star ≤ k * dist (φ₂ y₂) (γ t) := by
      simpa only [z_star, hz_eq, y_star] using hφ₂.dist_le_mul_dist y₂ (γ t)
    have hstep2 : dist (φ₂ y₂) (γ t) ≤ dist (φ₂ y₂) xbar₁ := by
      rw [hγ.dist_source_apply ht]
      nlinarith [ht.2, dist_nonneg (x := φ₂ y₂) (y := xbar₁)]
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hφ₂.pos.le)
  have h1_bound : dist (φ₁ y₁) z_star ≤ (k ^ 2 + k) * dist (φ₂ y₂) xbar₁ := by
    have hstep1 : dist z_star (φ₁ y₁) ≤ k * dist z_star xbar₁ := by
      simpa only [z_star, hxbar₁] using hφ₁.dist_le_mul_dist y_star xbar₁
    have hstep2 : dist z_star xbar₁ ≤ dist (φ₂ y₂) z_star + dist (φ₂ y₂) xbar₁ := by
      rw [dist_comm (φ₂ y₂) z_star]
      exact dist_triangle z_star (φ₂ y₂) xbar₁
    have hstep3 : dist (φ₁ y₁) z_star ≤ k * (dist (φ₂ y₂) z_star + dist (φ₂ y₂) xbar₁) := by
      rw [dist_comm]
      exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hφ₁.pos.le)
    nlinarith [hφ₁.pos.le, h2_bound]
  linarith [dist_triangle (φ₁ y₁) z_star (φ₂ y₂), dist_comm (φ₂ y₂) z_star]

private theorem symm_tau_eq_self [TopologicalSpace X] {π : X → Y}
    (e : ∀ y : Y, (π ⁻¹' {y}) ≃ₜ ℝ) {τ : X → ℝ}
    (he : ∀ y (x : π ⁻¹' {y}), e y x = τ x) {y : Y} {x : X} (hx : π x = y) :
    ((e y).symm (τ x) : X) = x := by
  have h1 : e y ⟨x, hx⟩ = τ x := he y ⟨x, hx⟩
  rw [← h1, Homeomorph.symm_apply_apply]

private theorem injOn_tau_of_fiberHomeomorph [TopologicalSpace X] {π : X → Y}
    (e : ∀ y : Y, (π ⁻¹' {y}) ≃ₜ ℝ) {τ : X → ℝ}
    (he : ∀ y (x : π ⁻¹' {y}), e y x = τ x) (y : Y) :
    Set.InjOn τ (π ⁻¹' {y}) := by
  intro a ha b hb hab
  rw [← symm_tau_eq_self e he ha, ← symm_tau_eq_self e he hb, hab]

/-- Boundedness transfer across fibers: if `Set.range fun j ↦ τ (φ j y₀)` is bounded below at one
point `y₀ : Y`, then `Set.range fun j ↦ τ (φ j y)` is bounded below at every `y : Y`. -/
theorem bddBelow_of_bddBelow [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
    [TopologicalSpace Y] [Nonempty J]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {τ : X → ℝ} (hτ_cont : Continuous τ)
    (e : ∀ y : Y, (π ⁻¹' {y}) ≃ₜ ℝ) (he : ∀ y (x : π ⁻¹' {y}), e y x = τ x)
    (hbc : ∀ y : Y, ∀ B : Set X, Bornology.IsBounded B →
      B ⊆ {x : X | π x = y ∧ τ x < 0} → IsCompact (closure B))
    {k : ℝ} {φ : J → Y → X} (hφ : ∀ j : J, IsIntrinsicallyLipschitz π (φ j) k)
    {y₀ : Y} (hy₀ : BddBelow (Set.range fun j ↦ τ (φ j y₀))) (y : Y) :
    BddBelow (Set.range fun j ↦ τ (φ j y)) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  set xbar : X := φ j₀ y
  have hxbar : π xbar = y := (hφ j₀).leftInverse y
  let m₀ : ℝ := sInf (Set.range fun j ↦ τ (φ j y₀))
  let K₀ : Set X := Subtype.val '' ((e y₀).symm '' Icc m₀ (τ (φ j₀ y₀)))
  have hK₀_compact : IsCompact K₀ :=
    (isCompact_Icc.image (e y₀).symm.continuous).image continuous_subtype_val
  obtain ⟨M₀, hM₀⟩ := hK₀_compact.isBounded.subset_closedBall xbar
  let B : Set X := {x : X | ∃ j : J, x = φ j y ∧ τ (φ j y) < min 0 (τ (φ j₀ y))}
  have hB_sub : B ⊆ {x : X | π x = y ∧ τ x < 0} := by
    rintro x ⟨j, rfl, hj⟩
    exact ⟨(hφ j).leftInverse y, lt_of_lt_of_le hj (min_le_left _ _)⟩
  let R : ℝ := max ((k + 1) * M₀) ((k ^ 2 + 2 * k + 1) * dist (φ j₀ y₀) xbar)
  have hB_bdd : Bornology.IsBounded B := by
    refine (isBounded_closedBall (x := xbar) (r := R)).subset fun x hx ↦ ?_
    obtain ⟨j, rfl, hj⟩ := hx
    rw [Metric.mem_closedBall]
    by_cases hcmp : τ (φ j y₀) ≤ τ (φ j₀ y₀)
    · have hmemK₀ : φ j y₀ ∈ K₀ :=
        ⟨(e y₀).symm (τ (φ j y₀)), ⟨τ (φ j y₀), ⟨csInf_le hy₀ ⟨j, rfl⟩, hcmp⟩, rfl⟩,
          symm_tau_eq_self e he ((hφ j).leftInverse y₀)⟩
      have hd₀ : dist (φ j y₀) xbar ≤ M₀ := Metric.mem_closedBall.mp (hM₀ hmemK₀)
      have hlip : dist (φ j y₀) (φ j y) ≤ k * dist (φ j y₀) xbar := by
        simpa only [hxbar] using (hφ j).dist_le_mul_dist y₀ xbar
      have hbound : dist (φ j y) xbar ≤ (k + 1) * M₀ := by
        nlinarith [(hφ j).pos.le, dist_triangle (φ j y) (φ j y₀) xbar,
          dist_comm (φ j y₀) (φ j y), hlip, hd₀]
      exact hbound.trans (le_max_left _ _)
    · have hcross : dist (φ j y) (φ j₀ y₀) ≤ (k ^ 2 + 2 * k) * dist (φ j₀ y₀) xbar :=
        crossing_dist_le hπ hτ_cont (injOn_tau_of_fiberHomeomorph e he) (hφ j) (hφ j₀) hxbar
          (lt_of_lt_of_le hj (min_le_right _ _)).le (le_of_not_ge hcmp)
      have hbound : dist (φ j y) xbar ≤ (k ^ 2 + 2 * k + 1) * dist (φ j₀ y₀) xbar := by
        linarith [dist_triangle (φ j y) (φ j₀ y₀) xbar]
      exact hbound.trans (le_max_right _ _)
  obtain ⟨c, hc⟩ := ((hbc y B hB_bdd hB_sub).image hτ_cont).bddBelow
  refine ⟨min c (min 0 (τ (φ j₀ y))), ?_⟩
  rintro _ ⟨j, rfl⟩
  by_cases hlt : τ (φ j y) < min 0 (τ (φ j₀ y))
  · exact (min_le_left _ _).trans (hc ⟨φ j y, subset_closure ⟨j, rfl, hlt⟩, rfl⟩)
  · exact (min_le_right _ _).trans (le_of_not_gt hlt)

/-- If the pointwise fiber infima are finite everywhere, then `infSection e τ φ` is an
intrinsically `(k ^ 2 + 2 * k)`-Lipschitz section of `π`. -/
theorem isIntrinsicallyLipschitz_infSection [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
    [TopologicalSpace Y] [Nonempty J]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {τ : X → ℝ} (hτ_cont : Continuous τ)
    (e : ∀ y : Y, (π ⁻¹' {y}) ≃ₜ ℝ) (he : ∀ y (x : π ⁻¹' {y}), e y x = τ x)
    {k : ℝ} {φ : J → Y → X} (hφ : ∀ j : J, IsIntrinsicallyLipschitz π (φ j) k)
    (hbdd : ∀ y : Y, BddBelow (Set.range fun j ↦ τ (φ j y))) :
    IsIntrinsicallyLipschitz π (infSection e τ φ) (k ^ 2 + 2 * k) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hk1 : 1 ≤ k := (hφ j₀).one_le
  set K : ℝ := k ^ 2 + 2 * k
  have hK_ge : 1 ≤ K := by nlinarith
  have hK_pos : 0 < K := by linarith
  have hk_le : k ≤ K := by nlinarith
  have hC_pos : 0 < 2 + K := by linarith
  refine isIntrinsicallyLipschitz_iff.mpr ⟨leftInverse_infSection e τ φ, hK_ge, fun y₂ y₁ ↦ ?_⟩
  suffices hswap :
      dist (infSection e τ φ y₁) (infSection e τ φ y₂) ≤
        K * infDist (infSection e τ φ y₂) (π ⁻¹' {y₁}) by
    rwa [dist_comm] at hswap
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := δ / (2 + K)
  have hε : 0 < ε := div_pos hδ hC_pos
  have happrox : ∀ y : Y, ∃ η : ℝ, 0 < η ∧
      ∀ j : J, τ (φ j y) < sInf (Set.range fun j' ↦ τ (φ j' y)) + η →
        dist (φ j y) (infSection e τ φ y) < ε := by
    intro y
    have hcont : Continuous (fun t : ℝ ↦ ((e y).symm t : X)) :=
      continuous_subtype_val.comp (e y).symm.continuous
    obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
    refine ⟨η, hη, fun j hj ↦ ?_⟩
    have hle : sInf (Set.range fun j' ↦ τ (φ j' y)) ≤ τ (φ j y) := csInf_le (hbdd y) ⟨j, rfl⟩
    have hdist_t : dist (τ (φ j y)) (sInf (Set.range fun j' ↦ τ (φ j' y))) < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith
    have hres := hball hdist_t
    rwa [symm_tau_eq_self e he ((hφ j).leftInverse y)] at hres
  obtain ⟨η₁, hη₁, hclose₁⟩ := happrox y₁
  obtain ⟨η₂, hη₂, hclose₂⟩ := happrox y₂
  obtain ⟨_, ⟨j₁, rfl⟩, hj₁⟩ :=
    exists_lt_of_csInf_lt (Set.range_nonempty (fun j ↦ τ (φ j y₁))) (lt_add_of_pos_right _ hη₁)
  obtain ⟨_, ⟨j₂, rfl⟩, hj₂⟩ :=
    exists_lt_of_csInf_lt (Set.range_nonempty (fun j ↦ τ (φ j y₂))) (lt_add_of_pos_right _ hη₂)
  have hd₁ : dist (φ j₁ y₁) (infSection e τ φ y₁) < ε := hclose₁ j₁ hj₁
  have hd₂ : dist (φ j₂ y₂) (infSection e τ φ y₂) < ε := hclose₂ j₂ hj₂
  have hstep_from : ∀ (p₁ p₂ : X),
      dist p₁ (infSection e τ φ y₁) < ε →
      dist p₂ (infSection e τ φ y₂) < ε →
      dist p₁ p₂ ≤ K * infDist p₂ (π ⁻¹' {y₁}) →
      dist (infSection e τ φ y₁) (infSection e τ φ y₂) ≤
        K * infDist (infSection e τ φ y₂) (π ⁻¹' {y₁}) + δ := by
    intro p₁ p₂ hp₁ hp₂ hp₁₂
    have hinf_lip := infDist_le_infDist_add_dist (x := p₂) (y := infSection e τ φ y₂)
      (s := π ⁻¹' {y₁})
    have htri :
        dist (infSection e τ φ y₁) (infSection e τ φ y₂) ≤
          dist p₁ (infSection e τ φ y₁) + dist p₁ p₂ + dist p₂ (infSection e τ φ y₂) := by
      linarith [dist_triangle (infSection e τ φ y₁) p₁ (infSection e τ φ y₂),
        dist_triangle p₁ p₂ (infSection e τ φ y₂), dist_comm (infSection e τ φ y₁) p₁]
    have hmul : (2 + K) * ε = δ := mul_div_cancel₀ δ hC_pos.ne'
    nlinarith [hK_pos, hinf_lip, htri, hp₁, hp₂, hp₁₂, hmul]
  by_cases hA : τ (φ j₂ y₁) < τ (φ j₁ y₁)
  · refine hstep_from (φ j₂ y₁) (φ j₂ y₂) (hclose₁ j₂ (hA.trans hj₁)) hd₂ ?_
    rw [dist_comm]
    exact ((hφ j₂).dist_le_mul_infDist y₂ y₁).trans
      (mul_le_mul_of_nonneg_right hk_le infDist_nonneg)
  · by_cases hB : τ (φ j₁ y₂) < τ (φ j₂ y₂)
    · refine hstep_from (φ j₁ y₁) (φ j₁ y₂) hd₁ (hclose₂ j₁ (hB.trans hj₂)) ?_
      rw [dist_comm]
      exact ((hφ j₁).dist_le_mul_infDist y₂ y₁).trans
        (mul_le_mul_of_nonneg_right hk_le infDist_nonneg)
    · refine hstep_from (φ j₁ y₁) (φ j₂ y₂) hd₁ hd₂ ?_
      have hne : (π ⁻¹' {y₁}).Nonempty := ⟨φ j₁ y₁, (hφ j₁).leftInverse y₁⟩
      rw [← div_le_iff₀' hK_pos, le_infDist hne]
      intro xbar₁ hxbar₁
      rw [div_le_iff₀' hK_pos]
      exact crossing_dist_le hπ hτ_cont (injOn_tau_of_fiberHomeomorph e he) (hφ j₁) (hφ j₂)
        hxbar₁ (le_of_not_gt hA) (le_of_not_gt hB)

/-- Dichotomy for infima of uniformly intrinsically `k`-Lipschitz sections on a geodesic space:
either the pointwise infimum of `τ (φ j y)` is unbounded below at every `y : Y`, or it is bounded
below everywhere and `infSection e τ φ` is an intrinsically `(k ^ 2 + 2 * k)`-Lipschitz section. -/
theorem infSection_dichotomy [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
    [TopologicalSpace Y] [Nonempty J]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {τ : X → ℝ} (hτ_cont : Continuous τ)
    (e : ∀ y : Y, (π ⁻¹' {y}) ≃ₜ ℝ) (he : ∀ y (x : π ⁻¹' {y}), e y x = τ x)
    (hbc : ∀ y : Y, ∀ B : Set X, Bornology.IsBounded B →
      B ⊆ {x : X | π x = y ∧ τ x < 0} → IsCompact (closure B))
    {k : ℝ} {φ : J → Y → X} (hφ : ∀ j : J, IsIntrinsicallyLipschitz π (φ j) k) :
    (∀ y : Y, ¬ BddBelow (Set.range fun j ↦ τ (φ j y))) ∨
      ((∀ y : Y, BddBelow (Set.range fun j ↦ τ (φ j y))) ∧
        IsIntrinsicallyLipschitz π (infSection e τ φ) (k ^ 2 + 2 * k)) := by
  by_cases hall : ∀ y : Y, ¬ BddBelow (Set.range fun j ↦ τ (φ j y))
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨y₀, hy₀⟩ := hall
    have hbdd : ∀ y : Y, BddBelow (Set.range fun j ↦ τ (φ j y)) :=
      fun y ↦ bddBelow_of_bddBelow hπ hτ_cont e he hbc hφ hy₀ y
    exact Or.inr ⟨hbdd, isIntrinsicallyLipschitz_infSection hπ hτ_cont e he hφ hbdd⟩

/-- `EReal` reformulation of `infSection_dichotomy`: either `infTauVal τ φ` is identically `⊥`,
or it is finite everywhere and `infSection e τ φ` is intrinsically `(k ^ 2 + 2 * k)`-Lipschitz. -/
theorem infSection_dichotomy_ereal [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
    [TopologicalSpace Y] [Nonempty J]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {τ : X → ℝ} (hτ_cont : Continuous τ)
    (e : ∀ y : Y, (π ⁻¹' {y}) ≃ₜ ℝ) (he : ∀ y (x : π ⁻¹' {y}), e y x = τ x)
    (hbc : ∀ y : Y, ∀ B : Set X, Bornology.IsBounded B →
      B ⊆ {x : X | π x = y ∧ τ x < 0} → IsCompact (closure B))
    {k : ℝ} {φ : J → Y → X} (hφ : ∀ j : J, IsIntrinsicallyLipschitz π (φ j) k) :
    (∀ y : Y, infTauVal τ φ y = ⊥) ∨
      ((∀ y : Y, infTauVal τ φ y = ((sInf (Set.range fun j ↦ τ (φ j y)) : ℝ) : EReal)) ∧
        IsIntrinsicallyLipschitz π (infSection e τ φ) (k ^ 2 + 2 * k)) := by
  rcases infSection_dichotomy hπ hτ_cont e he hbc hφ with hbot | ⟨hbdd, hlip⟩
  · exact Or.inl fun y ↦ (infTauVal_eq_bot_iff τ φ y).mpr (hbot y)
  · exact Or.inr ⟨fun y ↦ infTauVal_eq_coe_sInf (hbdd y), hlip⟩

/-- Existential fiber-homeomorphism form of `infSection_dichotomy`, taking only the existence of a
homeomorphism on each fiber extending `τ` and returning the unique infimum section. -/
theorem exists_infSection_dichotomy [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
    [TopologicalSpace Y] [Nonempty J]
    {π : X → Y} (hπ : IsOpenQuotientMap π) {τ : X → ℝ} (hτ_cont : Continuous τ)
    (hτ_fib : ∀ y : Y, ∃ e : (π ⁻¹' {y}) ≃ₜ ℝ, ∀ x : π ⁻¹' {y}, e x = τ x)
    (hbc : ∀ y : Y, ∀ B : Set X, Bornology.IsBounded B →
      B ⊆ {x : X | π x = y ∧ τ x < 0} → IsCompact (closure B))
    {k : ℝ} {φ : J → Y → X} (hφ : ∀ j : J, IsIntrinsicallyLipschitz π (φ j) k) :
    (∀ y : Y, ¬ BddBelow (Set.range fun j ↦ τ (φ j y))) ∨
      ((∀ y : Y, BddBelow (Set.range fun j ↦ τ (φ j y))) ∧
        ∃ φ_inf : Y → X,
          IsIntrinsicallyLipschitz π φ_inf (k ^ 2 + 2 * k) ∧
            ∀ y : Y, τ (φ_inf y) = sInf (Set.range fun j ↦ τ (φ j y))) := by
  classical
  let e : ∀ y : Y, (π ⁻¹' {y}) ≃ₜ ℝ := fun y ↦ (hτ_fib y).choose
  have he : ∀ y (x : π ⁻¹' {y}), e y x = τ x := fun y ↦ (hτ_fib y).choose_spec
  rcases infSection_dichotomy hπ hτ_cont e he hbc hφ with hbot | ⟨hbdd, hlip⟩
  · exact Or.inl hbot
  · exact Or.inr ⟨hbdd, infSection e τ φ, hlip, fun y ↦ tau_infSection e he φ y⟩

end InfimumSection

/-! ### Section 2.6: The Induced Fiber Distance -/

section InducedDistance

variable {X Y : Type*}

/-- The symmetrized fiber distance
`d_F(g₁, g₂) = (infDist g₁ (π ⁻¹' {π g₂}) + infDist g₂ (π ⁻¹' {π g₁})) / 2`
induced by a projection `π : X → Y`. -/
@[expose] noncomputable def fiberDist [PseudoMetricSpace X] (π : X → Y) (g₁ g₂ : X) : ℝ :=
  (infDist g₁ (π ⁻¹' {π g₂}) + infDist g₂ (π ⁻¹' {π g₁})) / 2

/-- Definitional unfolding of `fiberDist`. -/
theorem fiberDist_def [PseudoMetricSpace X] (π : X → Y) (g₁ g₂ : X) :
    fiberDist π g₁ g₂ = (infDist g₁ (π ⁻¹' {π g₂}) + infDist g₂ (π ⁻¹' {π g₁})) / 2 :=
  rfl

/-- `fiberDist` is always nonnegative. -/
theorem fiberDist_nonneg [PseudoMetricSpace X] (π : X → Y) (g₁ g₂ : X) :
    0 ≤ fiberDist π g₁ g₂ :=
  div_nonneg (add_nonneg infDist_nonneg infDist_nonneg) (by norm_num)

/-- `fiberDist` vanishes on the diagonal. -/
@[simp, grind =]
theorem fiberDist_self [PseudoMetricSpace X] (π : X → Y) (g : X) :
    fiberDist π g g = 0 := by
  rw [fiberDist_def, infDist_zero_of_mem (Set.mem_preimage.mpr rfl)]
  norm_num

/-- `fiberDist` is symmetric. -/
theorem fiberDist_comm [PseudoMetricSpace X] (π : X → Y) (g₁ g₂ : X) :
    fiberDist π g₁ g₂ = fiberDist π g₂ g₁ := by
  rw [fiberDist_def, fiberDist_def, add_comm]

/-- Points in the same fiber have zero `fiberDist`. -/
theorem fiberDist_eq_zero_of_eq [PseudoMetricSpace X] {π : X → Y} {g₁ g₂ : X}
    (h : π g₁ = π g₂) : fiberDist π g₁ g₂ = 0 := by
  rw [fiberDist_def, infDist_zero_of_mem (Set.mem_preimage.mpr h),
    infDist_zero_of_mem (Set.mem_preimage.mpr h.symm)]
  norm_num

/-- `fiberDist` is bounded above by the ambient metric distance `dist`. -/
theorem fiberDist_le_dist [PseudoMetricSpace X] (π : X → Y) (g₁ g₂ : X) :
    fiberDist π g₁ g₂ ≤ dist g₁ g₂ := by
  rw [fiberDist_def]
  have h1 : infDist g₁ (π ⁻¹' {π g₂}) ≤ dist g₁ g₂ :=
    infDist_le_dist_of_mem (Set.mem_preimage.mpr rfl)
  have h2 : infDist g₂ (π ⁻¹' {π g₁}) ≤ dist g₁ g₂ := by
    rw [dist_comm]
    exact infDist_le_dist_of_mem (Set.mem_preimage.mpr rfl)
  linarith

/-- When every fiber `π ⁻¹' {y}` is closed, `fiberDist π g₁ g₂ = 0` if and only if `g₁` and `g₂`
lie in the same fiber (`π g₁ = π g₂`). -/
theorem fiberDist_eq_zero_iff [PseudoMetricSpace X] {π : X → Y}
    (hclosed : ∀ y : Y, IsClosed (π ⁻¹' {y})) (g₁ g₂ : X) :
    fiberDist π g₁ g₂ = 0 ↔ π g₁ = π g₂ := by
  refine ⟨fun h0 ↦ ?_, fiberDist_eq_zero_of_eq⟩
  rw [fiberDist_def] at h0
  have hinf1 : infDist g₁ (π ⁻¹' {π g₂}) = 0 := by
    linarith [infDist_nonneg (x := g₁) (s := π ⁻¹' {π g₂}),
      infDist_nonneg (x := g₂) (s := π ⁻¹' {π g₁})]
  have hmem : g₁ ∈ closure (π ⁻¹' {π g₂}) :=
    (Metric.mem_closure_iff_infDist_zero ⟨g₂, Set.mem_preimage.mpr rfl⟩).mpr hinf1
  rwa [(hclosed (π g₂)).closure_eq] at hmem

/-- Equivalent fiber-equality formulation of `fiberDist_eq_zero_iff`. -/
theorem fiberDist_eq_zero_iff_preimage_eq [PseudoMetricSpace X] {π : X → Y}
    (hclosed : ∀ y : Y, IsClosed (π ⁻¹' {y})) (g₁ g₂ : X) :
    fiberDist π g₁ g₂ = 0 ↔ π ⁻¹' {π g₁} = π ⁻¹' {π g₂} := by
  rw [fiberDist_eq_zero_iff hclosed]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have hmem : g₁ ∈ π ⁻¹' {π g₂} := by rw [← h]; exact Set.mem_preimage.mpr rfl
  exact hmem

/-- For a continuous map `π : X → Y` into a `T1Space Y`, `fiberDist π g₁ g₂ = 0 ↔ π g₁ = π g₂`. -/
theorem fiberDist_eq_zero_iff_of_continuous [PseudoMetricSpace X] [TopologicalSpace Y] [T1Space Y]
    {π : X → Y} (hπ : Continuous π) (g₁ g₂ : X) :
    fiberDist π g₁ g₂ = 0 ↔ π g₁ = π g₂ :=
  fiberDist_eq_zero_iff (fun _ ↦ isClosed_singleton.preimage hπ) g₁ g₂

/-- Explicit counterexample showing that `fiberDist` need not satisfy the triangle inequality, even
for an open quotient map from a metric space to a Hausdorff space. -/
theorem fiberDist_not_triangle :
    ∃ (π : ({(0 : ℝ), 1, 10, 11} : Set ℝ) → Fin 3),
      IsOpenQuotientMap π ∧
      ∃ g₁ g₂ g₃, fiberDist π g₁ g₃ + fiberDist π g₃ g₂ < fiberDist π g₁ g₂ := by
  let S : Set ℝ := {(0 : ℝ), 1, 10, 11}
  let π : S → Fin 3 := fun x ↦ if x.1 = 0 then 0 else if x.1 = 11 then 2 else 1
  let g₁ : S := ⟨0, by simp [S]⟩
  let g₃ : S := ⟨1, by simp [S]⟩
  let g₄ : S := ⟨10, by simp [S]⟩
  let g₂ : S := ⟨11, by simp [S]⟩
  have hπ1 : π g₁ = 0 := by simp [π, g₁]
  have hπ3 : π g₃ = 1 := by simp [π, g₃]
  have hπ4 : π g₄ = 1 := by simp [π, g₄]
  have hπ2 : π g₂ = 2 := by simp [π, g₂]
  have _ : Finite S := (by simp [S] : S.Finite).to_subtype
  have _ : DiscreteTopology S := Finite.instDiscreteTopology
  have hopen : IsOpenQuotientMap π := by
    refine ⟨fun y ↦ ?_, continuous_of_discreteTopology, fun _ _ ↦ isOpen_discrete _⟩
    fin_cases y
    · exact ⟨g₁, hπ1⟩
    · exact ⟨g₃, hπ3⟩
    · exact ⟨g₂, hπ2⟩
  have hfib1 : π ⁻¹' {π g₁} = {g₁} := by
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hπ1, Subtype.mk.injEq, g₁]
    rcases hx with rfl | rfl | rfl | rfl <;> simp [π]
  have hfib2 : π ⁻¹' {π g₂} = {g₂} := by
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hπ2, Subtype.mk.injEq, g₂]
    rcases hx with rfl | rfl | rfl | rfl <;> simp [π]
  have hd12 : fiberDist π g₁ g₂ = 11 := by
    rw [fiberDist_def, hfib1, hfib2, infDist_singleton, infDist_singleton, dist_comm g₂ g₁,
      Subtype.dist_eq, Real.dist_eq]
    norm_num [g₁, g₂]
  have hd13 : fiberDist π g₁ g₃ ≤ 1 :=
    (fiberDist_le_dist π g₁ g₃).trans (by rw [Subtype.dist_eq, Real.dist_eq]; norm_num [g₁, g₃])
  have hd32 : fiberDist π g₃ g₂ ≤ 11 / 2 := by
    rw [fiberDist_def]
    have ha : infDist g₃ (π ⁻¹' {π g₂}) ≤ 10 :=
      (infDist_le_dist_of_mem (Set.mem_preimage.mpr rfl)).trans
        (by rw [Subtype.dist_eq, Real.dist_eq]; norm_num [g₃, g₂])
    have hb : infDist g₂ (π ⁻¹' {π g₃}) ≤ 1 :=
      (infDist_le_dist_of_mem (by simp [hπ4, hπ3] : g₄ ∈ π ⁻¹' {π g₃})).trans
        (by rw [Subtype.dist_eq, Real.dist_eq]; norm_num [g₂, g₄])
    linarith
  exact ⟨π, hopen, g₁, g₂, g₃, by linarith⟩

/-- Restricted to the image of any section `φ` of a map `π` with closed fibers, distinct points
have strictly positive `fiberDist`. -/
theorem fiberDist_pos_of_ne_on_range_of_isClosed_preimage [PseudoMetricSpace X] {π : X → Y}
    {φ : Y → X} (hφ : Function.LeftInverse π φ) (hclosed : ∀ y : Y, IsClosed (π ⁻¹' {y}))
    {p₁ p₂ : X} (hp₁ : p₁ ∈ Set.range φ) (hp₂ : p₂ ∈ Set.range φ) (hne : p₁ ≠ p₂) :
    0 < fiberDist π p₁ p₂ := by
  refine lt_of_le_of_ne (fiberDist_nonneg π p₁ p₂) fun h0 ↦ ?_
  have hπeq : π p₁ = π p₂ := (fiberDist_eq_zero_iff hclosed p₁ p₂).mp h0.symm
  obtain ⟨y₁, rfl⟩ := hp₁; obtain ⟨y₂, rfl⟩ := hp₂
  rw [hφ y₁, hφ y₂] at hπeq
  exact hne (congrArg φ hπeq)

/-- On the graph `Set.range φ` of an intrinsically `L`-Lipschitz section `φ`, the ambient distance
is bounded by `L * fiberDist π p₁ p₂`. -/
theorem IsIntrinsicallyLipschitz.dist_le_mul_fiberDist [PseudoMetricSpace X] {π : X → Y}
    {φ : Y → X} {L : ℝ} (hφ : IsIntrinsicallyLipschitz π φ L)
    {p₁ p₂ : X} (hp₁ : p₁ ∈ Set.range φ) (hp₂ : p₂ ∈ Set.range φ) :
    dist p₁ p₂ ≤ L * fiberDist π p₁ p₂ := by
  have hmem := (isIntrinsicallyLipschitz_iff_mem_range.mp hφ).2.2
  have h1 : dist p₁ p₂ ≤ L * infDist p₁ (π ⁻¹' {π p₂}) := hmem p₁ hp₁ p₂ hp₂
  have h2 : dist p₁ p₂ ≤ L * infDist p₂ (π ⁻¹' {π p₁}) := by
    rw [dist_comm]; exact hmem p₂ hp₂ p₁ hp₁
  rw [fiberDist_def]; linarith

/-- Restricted to the graph `Set.range φ` of an intrinsically Lipschitz section in a metric space,
distinct points have strictly positive `fiberDist`. -/
theorem fiberDist_pos_of_ne_on_range [MetricSpace X] {π : X → Y} {φ : Y → X} {L : ℝ}
    (hφ : IsIntrinsicallyLipschitz π φ L)
    {p₁ p₂ : X} (hp₁ : p₁ ∈ Set.range φ) (hp₂ : p₂ ∈ Set.range φ) (hne : p₁ ≠ p₂) :
    0 < fiberDist π p₁ p₂ := by
  nlinarith [dist_pos.mpr hne, hφ.dist_le_mul_fiberDist hp₁ hp₂, hφ.pos]

/-! #### Comparison with Set-to-Set Fiber Distance for Lipschitz Quotients and Submetries -/

/-- The distance between fibers `π ⁻¹' {π g₁}` and `π ⁻¹' {π g₂}` never exceeds the point-to-fiber
distance `infDist g₁ (π ⁻¹' {π g₂})`. -/
theorem setInfDist_preimage_le_infDist [PseudoMetricSpace X] (π : X → Y) (g₁ g₂ : X) :
    Metric.setInfDist (π ⁻¹' {π g₁}) (π ⁻¹' {π g₂}) ≤ infDist g₁ (π ⁻¹' {π g₂}) :=
  (le_infDist ⟨g₂, Set.mem_preimage.mpr rfl⟩).mpr fun _ hb ↦
    Metric.setInfDist_le_dist (Set.mem_preimage.mpr rfl) hb

/-- For a `k`-Lipschitz quotient map `π : X → Y`, the point-to-fiber distance satisfies the sharp
bound `infDist g₁ (π ⁻¹' {π g₂}) ≤ k ^ 2 * setInfDist (π ⁻¹' {π g₁}) (π ⁻¹' {π g₂})`. -/
theorem isLipschitzQuotientWith_infDist_le_sq_mul_setInfDist [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {k : ℝ≥0} {π : X → Y} (hk : IsLipschitzQuotientWith k π) (g₁ g₂ : X) :
    infDist g₁ (π ⁻¹' {π g₂}) ≤
      (k : ℝ) ^ 2 * Metric.setInfDist (π ⁻¹' {π g₁}) (π ⁻¹' {π g₂}) := by
  have hk_pos : (0 : ℝ) < k := NNReal.coe_pos.mpr hk.pos
  have h1 : infDist g₁ (π ⁻¹' {π g₂}) ≤ (k : ℝ) * dist (π g₁) (π g₂) :=
    isLipschitzQuotientWith_infDist_le_mul_dist hk g₁ g₂
  have h2 : dist (π g₁) (π g₂) ≤
      (k : ℝ) * Metric.setInfDist (π ⁻¹' {π g₁}) (π ⁻¹' {π g₂}) := by
    rw [← div_le_iff₀' hk_pos,
      Metric.le_setInfDist_iff ⟨g₁, Set.mem_preimage.mpr rfl⟩ ⟨g₂, Set.mem_preimage.mpr rfl⟩]
    intro a ha b hb
    rw [Set.mem_preimage, Set.mem_singleton_iff] at ha hb
    rw [div_le_iff₀' hk_pos, ← ha, ← hb]
    exact hk.dist_le a b
  calc
    infDist g₁ (π ⁻¹' {π g₂}) ≤ (k : ℝ) * dist (π g₁) (π g₂) := h1
    _ ≤ (k : ℝ) * ((k : ℝ) * Metric.setInfDist (π ⁻¹' {π g₁}) (π ⁻¹' {π g₂})) :=
      mul_le_mul_of_nonneg_left h2 hk_pos.le
    _ = (k : ℝ) ^ 2 * Metric.setInfDist (π ⁻¹' {π g₁}) (π ⁻¹' {π g₂}) := by ring

/-- For a submetry (`IsLipschitzQuotientWith 1 π`), the point-to-fiber distance equals the
set-to-set distance between the corresponding fibers. -/
theorem isLipschitzQuotientWith_one_infDist_eq_setInfDist [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {π : X → Y} (hπ : IsLipschitzQuotientWith 1 π) (g₁ g₂ : X) :
    infDist g₁ (π ⁻¹' {π g₂}) = Metric.setInfDist (π ⁻¹' {π g₁}) (π ⁻¹' {π g₂}) := by
  refine le_antisymm ?_ (setInfDist_preimage_le_infDist π g₁ g₂)
  simpa using isLipschitzQuotientWith_infDist_le_sq_mul_setInfDist hπ g₁ g₂

/-- For a submetry (`IsLipschitzQuotientWith 1 π`), `fiberDist π g₁ g₂` coincides with the
set-to-set distance between fibers. -/
theorem isLipschitzQuotientWith_one_fiberDist_eq_setInfDist [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {π : X → Y} (hπ : IsLipschitzQuotientWith 1 π) (g₁ g₂ : X) :
    fiberDist π g₁ g₂ = Metric.setInfDist (π ⁻¹' {π g₁}) (π ⁻¹' {π g₂}) := by
  rw [fiberDist_def, isLipschitzQuotientWith_one_infDist_eq_setInfDist hπ g₁ g₂,
    isLipschitzQuotientWith_one_infDist_eq_setInfDist hπ g₂ g₁, Metric.setInfDist_comm]
  ring

/-- Sharpness witness for `isLipschitzQuotientWith_infDist_le_sq_mul_setInfDist`: the folded
piecewise-linear map `π : ℝ → Set.Ici (0 : ℝ)` with slopes `-2` on `(-∞, 0]` and `1/2` on
`[0, ∞)` is a `2`-Lipschitz quotient attaining `infDist g₁ (π ⁻¹' {π g₂}) = 2 ^ 2 * setInfDist`,
showing that the factor `k ^ 2` cannot be improved to `k`. -/
theorem isLipschitzQuotientWith_infDist_sq_sharp :
    ∃ (π : ℝ → Set.Ici (0 : ℝ)),
      IsLipschitzQuotientWith 2 π ∧
      ∃ g₁ g₂ : ℝ,
        infDist g₁ (π ⁻¹' {π g₂}) =
          ((2 : ℝ≥0) : ℝ) ^ 2 * Metric.setInfDist (π ⁻¹' {π g₁}) (π ⁻¹' {π g₂}) ∧
        ((2 : ℝ≥0) : ℝ) * Metric.setInfDist (π ⁻¹' {π g₁}) (π ⁻¹' {π g₂}) <
          infDist g₁ (π ⁻¹' {π g₂}) := by
  let π : ℝ → Set.Ici (0 : ℝ) := fun x ↦
    if hx : 0 ≤ x then ⟨x / 2, Set.mem_Ici.mpr (by linarith)⟩
    else ⟨-2 * x, Set.mem_Ici.mpr (by linarith)⟩
  have hπ_val : ∀ x : ℝ, (π x : ℝ) = if 0 ≤ x then x / 2 else -2 * x := by
    intro x; by_cases hx : 0 ≤ x <;> simp [π, hx]
  have hπ_lq : IsLipschitzQuotientWith 2 π := by
    rw [isLipschitzQuotientWith_iff]
    refine ⟨by norm_num, fun x r hr ↦ ⟨?_, ?_⟩⟩
    · intro y hy
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hπ_val] at hy
      have hy0 : (0 : ℝ) ≤ y.1 := y.2
      by_cases hx : 0 ≤ x
      · simp only [hx, ↓reduceIte] at hy
        refine ⟨2 * y.1, ?_, by ext; rw [hπ_val]; split_ifs <;> linarith⟩
        rw [Metric.mem_ball, Real.dist_eq,
          show (2 : ℝ) * y.1 - x = 2 * (y.1 - x / 2) by ring, abs_mul]
        norm_num at hy ⊢; linarith
      · simp only [hx, ↓reduceIte] at hy
        refine ⟨-(y.1 / 2), ?_, by ext; rw [hπ_val]; split_ifs <;> linarith⟩
        rw [Metric.mem_ball, Real.dist_eq,
          show -(y.1 / 2) - x = (-1 / 2) * (y.1 - -2 * x) by ring, abs_mul]
        norm_num at hy ⊢; linarith
    · rintro _ ⟨z, hz, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq] at hz
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hπ_val, hπ_val]
      have hlip : |(if 0 ≤ z then z / 2 else -2 * z) - (if 0 ≤ x then x / 2 else -2 * x)| ≤
          2 * |z - x| := by
        split_ifs
        · rw [show z / 2 - x / 2 = (1 / 2) * (z - x) by ring, abs_mul]
          norm_num; linarith [abs_nonneg (z - x)]
        · rw [abs_of_nonneg (show 0 ≤ z - x by linarith), abs_le]; constructor <;> linarith
        · rw [abs_of_nonpos (show z - x ≤ 0 by linarith), abs_le]; constructor <;> linarith
        · rw [show -2 * z - -2 * x = (-2) * (z - x) by ring, abs_mul]; norm_num
      exact hlip.trans_lt (by norm_num; linarith)
  have hfib : ∀ c : ℝ, 0 < c → π ⁻¹' {π (2 * c)} = {-c / 2, 2 * c} := by
    intro c hc; ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, Subtype.ext_iff,
      hπ_val]
    split_ifs <;> constructor
    · intro h; right; linarith
    · rintro (rfl | rfl) <;> linarith
    · intro h; linarith
    · intro _; linarith
    · intro h; left; linarith
    · rintro (rfl | rfl) <;> linarith
    · intro _; linarith
    · intro _; linarith
  have hfib1 : π ⁻¹' {π 2} = {-1 / 2, 2} := by
    simpa [show (2 : ℝ) * 1 = 2 by norm_num] using hfib 1 zero_lt_one
  have hfib2 : π ⁻¹' {π 4} = {-1, 4} := by
    simpa [show (2 : ℝ) * 2 = 4 by norm_num, show -(2 : ℝ) / 2 = -1 by norm_num] using
      hfib 2 (by norm_num)
  have hinf : infDist (2 : ℝ) (π ⁻¹' {π 4}) = 2 := by
    rw [hfib2]
    refine le_antisymm
      ((infDist_le_dist_of_mem (by simp : (4 : ℝ) ∈ ({-1, 4} : Set ℝ))).trans
        (by rw [Real.dist_eq]; norm_num))
      ((le_infDist (by simp)).mpr fun b hb ↦ by
        rcases hb with rfl | rfl <;> (rw [Real.dist_eq]; norm_num))
  have hset : Metric.setInfDist (π ⁻¹' {π 2}) (π ⁻¹' {π 4}) = 1 / 2 := by
    rw [hfib1, hfib2]
    refine le_antisymm
      ((Metric.setInfDist_le_dist (by simp : (-1 / 2 : ℝ) ∈ ({-1 / 2, 2} : Set ℝ))
        (by simp : (-1 : ℝ) ∈ ({-1, 4} : Set ℝ))).trans (by rw [Real.dist_eq]; norm_num))
      ((Metric.le_setInfDist_iff (by simp) (by simp)).mpr fun a ha b hb ↦ by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (rw [Real.dist_eq]; norm_num))
  exact ⟨π, hπ_lq, 2, 4, by rw [hinf, hset]; norm_num, by rw [hinf, hset]; norm_num⟩

/-! #### Proposition on `fiberDist` Restricted to an Intrinsically Lipschitz Graph -/

/-- On the graph `Set.range φ` of an intrinsically `L`-Lipschitz section `φ`, the ambient distance
`dist` and the fiber distance `fiberDist π` are `L`-bi-Lipschitz equivalent:
`fiberDist π p₁ p₂ ≤ dist p₁ p₂ ∧ dist p₁ p₂ ≤ L * fiberDist π p₁ p₂`. -/
theorem fiberDist_le_dist_and_dist_le_mul_fiberDist [PseudoMetricSpace X] {π : X → Y}
    {φ : Y → X} {L : ℝ} (hφ : IsIntrinsicallyLipschitz π φ L)
    {p₁ p₂ : X} (hp₁ : p₁ ∈ Set.range φ) (hp₂ : p₂ ∈ Set.range φ) :
    fiberDist π p₁ p₂ ≤ dist p₁ p₂ ∧ dist p₁ p₂ ≤ L * fiberDist π p₁ p₂ :=
  ⟨fiberDist_le_dist π p₁ p₂, hφ.dist_le_mul_fiberDist hp₁ hp₂⟩

/-- On the graph `Set.range φ` of an intrinsically `L`-Lipschitz section `φ`, `fiberDist π`
satisfies the relaxed triangle inequality up to multiplication by `L`. -/
theorem fiberDist_triangle_mul [PseudoMetricSpace X] {π : X → Y}
    {φ : Y → X} {L : ℝ} (hφ : IsIntrinsicallyLipschitz π φ L)
    {p₁ p₂ p₃ : X} (hp₁ : p₁ ∈ Set.range φ) (hp₂ : p₂ ∈ Set.range φ)
    (hp₃ : p₃ ∈ Set.range φ) :
    fiberDist π p₁ p₂ ≤ L * (fiberDist π p₁ p₃ + fiberDist π p₃ p₂) := by
  calc
    fiberDist π p₁ p₂ ≤ dist p₁ p₂ := fiberDist_le_dist π p₁ p₂
    _ ≤ dist p₁ p₃ + dist p₃ p₂ := dist_triangle p₁ p₃ p₂
    _ ≤ L * fiberDist π p₁ p₃ + L * fiberDist π p₃ p₂ :=
      add_le_add (hφ.dist_le_mul_fiberDist hp₁ hp₃) (hφ.dist_le_mul_fiberDist hp₃ hp₂)
    _ = L * (fiberDist π p₁ p₃ + fiberDist π p₃ p₂) := (mul_add _ _ _).symm

/-- For every point `p ∈ Set.range φ` on the graph of an intrinsically `L`-Lipschitz section `φ`
and every `r : ℝ`, the projected balls satisfy
`π '' Metric.ball p (r / L) ⊆ π '' (Metric.ball p r ∩ Set.range φ) ⊆ π '' Metric.ball p r`. -/
theorem image_ball_subset_image_ball_inter_range [PseudoMetricSpace X] {π : X → Y}
    {φ : Y → X} {L : ℝ} (hφ : IsIntrinsicallyLipschitz π φ L)
    {p : X} (hp : p ∈ Set.range φ) {r : ℝ} :
    π '' Metric.ball p (r / L) ⊆ π '' (Metric.ball p r ∩ Set.range φ) ∧
      π '' (Metric.ball p r ∩ Set.range φ) ⊆ π '' Metric.ball p r := by
  refine ⟨?_, Set.image_mono Set.inter_subset_left⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨y₀, rfl⟩ := hp
  refine ⟨φ (π q), ⟨?_, ⟨π q, rfl⟩⟩, hφ.leftInverse (π q)⟩
  rw [Metric.mem_ball, dist_comm] at hq ⊢
  calc
    dist (φ y₀) (φ (π q)) ≤ L * dist (φ y₀) q := hφ.dist_le_mul_dist y₀ q
    _ < L * (r / L) := mul_lt_mul_of_pos_left hq hφ.pos
    _ = r := mul_div_cancel₀ r hφ.pos.ne'

end InducedDistance

end Papers.arxiv_2205_02086
