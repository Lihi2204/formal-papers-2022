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

public import Papers.arxiv_2212_09893.Suspension
public import Mathlib.Topology.Instances.CantorSet

import Mathlib.Topology.Metrizable.Uniformity
import TauCeti.Topology.Perfect

/-!
# Colocal Connectedness of the Diagonal in the Square of a Suspension Continuum

This module formalizes Section 3 of Illanes, Martínez-de-la-Vega, Martínez-Montejano, and
Michalik, *Diagonals separating the square of a continuum* (`arXiv:2212.09893v1`), proving that
for a homeomorphism `f : cantorSet ≃ₜ cantorSet` with dense orbits (`ℤ`-orbits or forward
`ℕ`-orbits) and a dense orbit for `f × f`, `CantorSuspension f` is an indecomposable continuum
whose diagonal is colocally connected in its Cartesian square.

## Main declarations

- `Papers.arxiv_2212_09893.suspensionV1`, `Papers.arxiv_2212_09893.suspensionV2`,
  `Papers.arxiv_2212_09893.suspensionV3`, `Papers.arxiv_2212_09893.suspensionV0`,
  `Papers.arxiv_2212_09893.suspensionK`, `Papers.arxiv_2212_09893.suspensionM`,
  with `_def`/`mem_*` APIs, `Papers.arxiv_2212_09893.isOpen_suspensionV0`,
  `Papers.arxiv_2212_09893.isClosed_suspensionK`,
  `Papers.arxiv_2212_09893.isCompact_suspensionK`,
  `Papers.arxiv_2212_09893.suspensionM_subset_suspensionK`.
- `Papers.arxiv_2212_09893.claim_one`, `Papers.arxiv_2212_09893.claim_two`,
  `Papers.arxiv_2212_09893.claim_three`, `Papers.arxiv_2212_09893.claim_four`:
  continuum-connection lemmas in `K` and `σ(K)`.
- `Papers.arxiv_2212_09893.isContinuum_sigmaMap_suspensionK`,
  `Papers.arxiv_2212_09893.diagonal_subset_compl_sigmaMap_suspensionK`,
  `Papers.arxiv_2212_09893.compl_sigmaMap_suspensionK_subset_of_metric`: continuum property of
  `σ(K)` and squeezing `Δ ⊆ (σ(K))ᶜ ⊆ U` inside open neighborhoods of the diagonal.
- `Papers.arxiv_2212_09893.isColocallyConnectedIn_diagonal_cantorSuspension`,
  `Papers.arxiv_2212_09893.section3_theorem`,
  `Papers.arxiv_2212_09893.section3_theorem_of_forwardOrbit`,
  `Papers.arxiv_2212_09893.not_isColocallyConnectedIn_diagonal_cantorSuspension_refl_cantorSet`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2212.09893v1`), Section 3
  (`No Necessity`, lines 235–335):
  - `V₁, V₂, V₃, V₀, K, M`: `Papers.arxiv_2212_09893.suspensionV1`,
    `Papers.arxiv_2212_09893.suspensionV2`, `Papers.arxiv_2212_09893.suspensionV3`,
    `Papers.arxiv_2212_09893.suspensionV0`, `Papers.arxiv_2212_09893.suspensionK`,
    `Papers.arxiv_2212_09893.suspensionM`.
  - Claim 1–Claim 4: `Papers.arxiv_2212_09893.claim_one`,
    `Papers.arxiv_2212_09893.claim_two`, `Papers.arxiv_2212_09893.claim_three`,
    `Papers.arxiv_2212_09893.claim_four`.
  - Properties (a)–(b): `Papers.arxiv_2212_09893.isContinuum_sigmaMap_suspensionK`,
    `Papers.arxiv_2212_09893.diagonal_subset_compl_sigmaMap_suspensionK`,
    `Papers.arxiv_2212_09893.compl_sigmaMap_suspensionK_subset_of_metric`.
  - Section 3 `Theorem`: `Papers.arxiv_2212_09893.section3_theorem` and
    `Papers.arxiv_2212_09893.section3_theorem_of_forwardOrbit`.
  - Note: `Papers.arxiv_2212_09893.suspensionM_subset_suspensionK` and
    `Papers.arxiv_2212_09893.claim_four` require only `δ < 1 / 10`, while
    `Papers.arxiv_2212_09893.diagonal_subset_compl_sigmaMap_suspensionK` requires only `0 < δ`.

## Formalization Notes

None for Section 3 (compiled text).
-/

public section

namespace Papers.arxiv_2212_09893

open TopologicalSpace

section ColocalSetup

open Set

/-- Neighborhood of the literal diagonal in `(C × unitInterval)²` of radius `δ`. -/
@[expose] def suspensionV1 {C : Type*} [MetricSpace C] (δ : ℝ) :
    Set ((C × unitInterval) × (C × unitInterval)) :=
  {z | dist z.1.1 z.2.1 < δ ∧ |(z.2.2 : ℝ) - (z.1.2 : ℝ)| < δ}

lemma suspensionV1_def (C : Type*) [MetricSpace C] (δ : ℝ) :
    suspensionV1 (C := C) δ = {z : (C × unitInterval) × (C × unitInterval) |
      dist z.1.1 z.2.1 < δ ∧ |(z.2.2 : ℝ) - (z.1.2 : ℝ)| < δ} := rfl

@[simp, grind =]
lemma mem_suspensionV1_iff {C : Type*} [MetricSpace C] {δ : ℝ}
    {z : (C × unitInterval) × (C × unitInterval)} :
    z ∈ suspensionV1 δ ↔ dist z.1.1 z.2.1 < δ ∧ |(z.2.2 : ℝ) - (z.1.2 : ℝ)| < δ := Iff.rfl

/-- Neighborhood of the gluing locus `{((f q, 0), (q, 1))}` in `(C × unitInterval)²`. -/
@[expose] def suspensionV2 {C : Type*} [MetricSpace C] (f : C ≃ₜ C) (δ : ℝ) :
    Set ((C × unitInterval) × (C × unitInterval)) :=
  {z | dist z.1.1 (f z.2.1) < δ ∧ (z.1.2 : ℝ) < δ ∧ 1 - δ < (z.2.2 : ℝ)}

lemma suspensionV2_def {C : Type*} [MetricSpace C] (f : C ≃ₜ C) (δ : ℝ) :
    suspensionV2 f δ = {z : (C × unitInterval) × (C × unitInterval) |
      dist z.1.1 (f z.2.1) < δ ∧ (z.1.2 : ℝ) < δ ∧ 1 - δ < (z.2.2 : ℝ)} := rfl

@[simp, grind =]
lemma mem_suspensionV2_iff {C : Type*} [MetricSpace C] {f : C ≃ₜ C} {δ : ℝ}
    {z : (C × unitInterval) × (C × unitInterval)} :
    z ∈ suspensionV2 f δ ↔ dist z.1.1 (f z.2.1) < δ ∧ (z.1.2 : ℝ) < δ ∧ 1 - δ < (z.2.2 : ℝ) :=
  Iff.rfl

/-- Neighborhood of the swapped gluing locus `{((p, 1), (f p, 0))}` in `(C × unitInterval)²`. -/
@[expose] def suspensionV3 {C : Type*} [MetricSpace C] (f : C ≃ₜ C) (δ : ℝ) :
    Set ((C × unitInterval) × (C × unitInterval)) :=
  {z | dist (f z.1.1) z.2.1 < δ ∧ (z.2.2 : ℝ) < δ ∧ 1 - δ < (z.1.2 : ℝ)}

lemma suspensionV3_def {C : Type*} [MetricSpace C] (f : C ≃ₜ C) (δ : ℝ) :
    suspensionV3 f δ = {z : (C × unitInterval) × (C × unitInterval) |
      dist (f z.1.1) z.2.1 < δ ∧ (z.2.2 : ℝ) < δ ∧ 1 - δ < (z.1.2 : ℝ)} := rfl

@[simp, grind =]
lemma mem_suspensionV3_iff {C : Type*} [MetricSpace C] {f : C ≃ₜ C} {δ : ℝ}
    {z : (C × unitInterval) × (C × unitInterval)} :
    z ∈ suspensionV3 f δ ↔ dist (f z.1.1) z.2.1 < δ ∧ (z.2.2 : ℝ) < δ ∧ 1 - δ < (z.1.2 : ℝ) :=
  Iff.rfl

/-- Open neighborhood `V₀ = V₁ ∪ V₂ ∪ V₃` of the diagonal preimage in `(C × unitInterval)²`. -/
@[expose] def suspensionV0 {C : Type*} [MetricSpace C] (f : C ≃ₜ C) (δ : ℝ) :
    Set ((C × unitInterval) × (C × unitInterval)) :=
  suspensionV1 δ ∪ suspensionV2 f δ ∪ suspensionV3 f δ

lemma suspensionV0_def {C : Type*} [MetricSpace C] (f : C ≃ₜ C) (δ : ℝ) :
    suspensionV0 f δ = suspensionV1 δ ∪ suspensionV2 f δ ∪ suspensionV3 f δ := rfl

@[simp, grind =]
lemma mem_suspensionV0_iff {C : Type*} [MetricSpace C] {f : C ≃ₜ C} {δ : ℝ}
    {z : (C × unitInterval) × (C × unitInterval)} :
    z ∈ suspensionV0 f δ ↔ z ∈ suspensionV1 δ ∨ z ∈ suspensionV2 f δ ∨ z ∈ suspensionV3 f δ := by
  simp only [suspensionV0, mem_union, or_assoc]

/-- Closed complement `K = (V₀)ᶜ` in `(C × unitInterval)²`. -/
@[expose] def suspensionK {C : Type*} [MetricSpace C] (f : C ≃ₜ C) (δ : ℝ) :
    Set ((C × unitInterval) × (C × unitInterval)) :=
  (suspensionV0 f δ)ᶜ

lemma suspensionK_def {C : Type*} [MetricSpace C] (f : C ≃ₜ C) (δ : ℝ) :
    suspensionK f δ = (suspensionV0 f δ)ᶜ := rfl

@[simp, grind =]
lemma mem_suspensionK_iff {C : Type*} [MetricSpace C] {f : C ≃ₜ C} {δ : ℝ}
    {z : (C × unitInterval) × (C × unitInterval)} :
    z ∈ suspensionK f δ ↔ z ∉ suspensionV1 δ ∧ z ∉ suspensionV2 f δ ∧ z ∉ suspensionV3 f δ := by
  simp only [suspensionK, mem_compl_iff, mem_suspensionV0_iff, not_or]

/-- The midpoint base slice `M = (C × {0}) × (C × {1 / 2})` in `(C × unitInterval)²`. -/
@[expose] noncomputable def suspensionM (C : Type*) :
    Set ((C × unitInterval) × (C × unitInterval)) :=
  (Set.univ ×ˢ {0}) ×ˢ (Set.univ ×ˢ {⟨1 / 2, by norm_num, by norm_num⟩})

lemma suspensionM_def (C : Type*) :
    suspensionM C = (Set.univ ×ˢ {(0 : unitInterval)}) ×ˢ
      (Set.univ ×ˢ {⟨1 / 2, by norm_num, by norm_num⟩}) := rfl

@[simp, grind =]
lemma mem_suspensionM_iff {C : Type*} {z : (C × unitInterval) × (C × unitInterval)} :
    z ∈ suspensionM C ↔ z.1.2 = 0 ∧ z.2.2 = ⟨1 / 2, by norm_num, by norm_num⟩ := by
  simp [suspensionM]

/-- The union `suspensionV0 f δ` is open in `(C × unitInterval)²`. -/
theorem isOpen_suspensionV0 {C : Type*} [MetricSpace C] (f : C ≃ₜ C) (δ : ℝ) :
    IsOpen (suspensionV0 f δ) := by
  have hc1 : Continuous fun z : (C × unitInterval) × (C × unitInterval) ↦ z.1.1 :=
    continuous_fst.comp continuous_fst
  have hc2 : Continuous fun z : (C × unitInterval) × (C × unitInterval) ↦ z.2.1 :=
    continuous_fst.comp continuous_snd
  have ht1 : Continuous fun z : (C × unitInterval) × (C × unitInterval) ↦ (z.1.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have ht2 : Continuous fun z : (C × unitInterval) × (C × unitInterval) ↦ (z.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact ((isOpen_Iio.preimage (hc1.dist hc2)).inter (isOpen_Iio.preimage (ht2.sub ht1).abs)).union
    ((isOpen_Iio.preimage (hc1.dist (f.continuous.comp hc2))).inter
      ((isOpen_Iio.preimage ht1).inter (isOpen_Ioi.preimage ht2))) |>.union
    ((isOpen_Iio.preimage ((f.continuous.comp hc1).dist hc2)).inter
      ((isOpen_Iio.preimage ht2).inter (isOpen_Ioi.preimage ht1)))

/-- The complement `suspensionK f δ` is closed in `(C × unitInterval)²`. -/
theorem isClosed_suspensionK {C : Type*} [MetricSpace C] (f : C ≃ₜ C) (δ : ℝ) :
    IsClosed (suspensionK f δ) := (isOpen_suspensionV0 f δ).isClosed_compl

/-- When `C` is compact, `suspensionK f δ` is compact in `(C × unitInterval)²`. -/
theorem isCompact_suspensionK {C : Type*} [MetricSpace C] [CompactSpace C] (f : C ≃ₜ C) (δ : ℝ) :
    IsCompact (suspensionK f δ) := (isClosed_suspensionK f δ).isCompact

/-- For `δ < 1 / 10`, the midpoint slice `suspensionM C` is contained in `suspensionK f δ`. -/
theorem suspensionM_subset_suspensionK {C : Type*} [MetricSpace C] (f : C ≃ₜ C) {δ : ℝ}
    (hδ1 : δ < 1 / 10) : suspensionM C ⊆ suspensionK f δ := by
  intro z hz
  rw [mem_suspensionM_iff] at hz; rw [mem_suspensionK_iff]
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have habs : |(1 / 2 : ℝ) - 0| < δ := by simpa [hz.1, hz.2] using h1.2
    norm_num at habs; linarith
  · have hlt : 1 - δ < (1 / 2 : ℝ) := by simpa [hz.2] using h2.2.2
    linarith
  · have hlt : 1 - δ < (0 : ℝ) := by simpa [hz.1] using h3.2.2
    linarith

end ColocalSetup

section Claims

open Set

private noncomputable def affineUnit (a₀ a₁ r : unitInterval) : unitInterval :=
  ⟨(r : ℝ) * (a₁ : ℝ) + (1 - (r : ℝ)) * (a₀ : ℝ),
    ⟨by nlinarith [unitInterval.nonneg r, unitInterval.le_one r,
          unitInterval.nonneg a₀, unitInterval.nonneg a₁],
     by nlinarith [unitInterval.nonneg r, unitInterval.le_one r,
          unitInterval.le_one a₀, unitInterval.le_one a₁]⟩⟩

private lemma continuous_affineUnit (a₀ a₁ : unitInterval) : Continuous (affineUnit a₀ a₁) :=
  Continuous.subtype_mk ((continuous_subtype_val.mul continuous_const).add
    ((continuous_const.sub continuous_subtype_val).mul continuous_const)) _

private lemma affineUnit_zero (a₀ a₁ : unitInterval) : affineUnit a₀ a₁ 0 = a₀ := by
  ext; simp [affineUnit]

private lemma affineUnit_one (a₀ a₁ : unitInterval) : affineUnit a₀ a₁ 1 = a₁ := by
  ext; simp [affineUnit]

private lemma affineUnit_half_diff (r : unitInterval) :
    (affineUnit ⟨1 / 2, by norm_num, by norm_num⟩ 1 r : ℝ) -
      (affineUnit 0 ⟨1 / 2, by norm_num, by norm_num⟩ r : ℝ) = 1 / 2 := by
  simp only [affineUnit, Set.Icc.coe_zero, Set.Icc.coe_one]; ring

private noncomputable def affineSeg {C : Type*} (p q : C) (a₀ a₁ b₀ b₁ : unitInterval) :
    Set ((C × unitInterval) × (C × unitInterval)) :=
  Set.range fun r : unitInterval ↦ ((p, affineUnit a₀ a₁ r), (q, affineUnit b₀ b₁ r))

private lemma isContinuum_affineSeg {C : Type*} [TopologicalSpace C] (p q : C)
    (a₀ a₁ b₀ b₁ : unitInterval) : IsContinuum (affineSeg p q a₀ a₁ b₀ b₁) := by
  rw [affineSeg, ← Set.image_univ]
  exact isContinuum_univ.image ((continuous_const.prodMk (continuous_affineUnit a₀ a₁)).prodMk
    (continuous_const.prodMk (continuous_affineUnit b₀ b₁))).continuousOn

private lemma left_mem_affineSeg {C : Type*} (p q : C) (a₀ a₁ b₀ b₁ : unitInterval) :
    ((p, a₀), (q, b₀)) ∈ affineSeg p q a₀ a₁ b₀ b₁ := ⟨0, by simp [affineUnit_zero]⟩

private lemma right_mem_affineSeg {C : Type*} (p q : C) (a₀ a₁ b₀ b₁ : unitInterval) :
    ((p, a₁), (q, b₁)) ∈ affineSeg p q a₀ a₁ b₀ b₁ := ⟨1, by simp [affineUnit_one]⟩

private lemma isContinuum_union_of_nonempty {α : Type*} [TopologicalSpace α]
    {A B : Set α} (hA : IsContinuum A) (hB : IsContinuum B) (hAB : (A ∩ B).Nonempty) :
    IsContinuum (A ∪ B) :=
  ⟨hA.nonempty.mono subset_union_left, hA.isCompact.union hB.isCompact,
    hA.isConnected.union hAB hB.isConnected⟩

variable {C : Type*} [MetricSpace C]

private lemma claim_one_case1 (f : C ≃ₜ C) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    {z : (C × unitInterval) × (C × unitInterval)} (hz : z ∈ suspensionK f δ) (hle : z.1.2 ≤ z.2.2)
    (hcase : 2 * δ ≤ (z.1.2 : ℝ) ∨ (z.2.2 : ℝ) ≤ 1 - δ) :
    ∃ A : Set ((C × unitInterval) × (C × unitInterval)), IsContinuum A ∧ z ∈ A ∧
      ((z.1.1, 0), (z.2.1, ⟨1 / 2, by norm_num, by norm_num⟩)) ∈ A ∧ A ⊆ suspensionK f δ := by
  rcases z with ⟨⟨p, s⟩, ⟨q, t⟩⟩
  have hleR : (s : ℝ) ≤ (t : ℝ) := Subtype.coe_le_coe.mpr hle
  change 2 * δ ≤ (s : ℝ) ∨ (t : ℝ) ≤ 1 - δ at hcase
  let ts : unitInterval := ⟨(t : ℝ) - (s : ℝ), sub_nonneg.mpr hleR,
    by linarith [unitInterval.nonneg s, unitInterval.le_one t]⟩
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let A₁ := affineSeg p q s 0 t ts; let A₂ := affineSeg p q 0 0 ts half
  have hdiff : ∀ r : unitInterval,
      (affineUnit t ts r : ℝ) - (affineUnit s 0 r : ℝ) = (t : ℝ) - (s : ℝ) := fun r ↦ by
    simp only [affineUnit, Set.Icc.coe_zero, ts]; ring
  have hA₁_sub : A₁ ⊆ suspensionK f δ := by
    rintro _ ⟨r, rfl⟩; rw [mem_suspensionK_iff]
    refine ⟨fun h1 ↦ (mem_suspensionK_iff.mp hz).1 ⟨h1.1, by simpa [hdiff r] using h1.2⟩,
      fun h2 ↦ ?_, fun h3 ↦ by linarith [hdiff r, h3.2.1, h3.2.2]⟩
    have hv_eq : (affineUnit t ts r : ℝ) = (t : ℝ) - (r : ℝ) * (s : ℝ) := by
      simp only [affineUnit, ts]; ring
    rcases hcase with hs2 | ht1
    · by_cases hr : (r : ℝ) ≤ 1 / 2
      · have hur : (affineUnit s 0 r : ℝ) = (1 - (r : ℝ)) * (s : ℝ) := by
          simp only [affineUnit, Set.Icc.coe_zero]; ring
        exact absurd h2.2.1 (not_lt.mpr (by nlinarith))
      · exact absurd h2.2.2 (not_lt.mpr (by nlinarith [unitInterval.le_one t]))
    · exact absurd h2.2.2 (not_lt.mpr
        (by nlinarith [mul_nonneg (unitInterval.nonneg r) (unitInterval.nonneg s)]))
  have hmid_K : ((p, 0), (q, ts)) ∈ suspensionK f δ := hA₁_sub (right_mem_affineSeg p q s 0 t ts)
  have hA₂_sub : A₂ ⊆ suspensionK f δ := by
    rintro _ ⟨r, rfl⟩
    have hwr : (affineUnit ts half r : ℝ) =
        (r : ℝ) * (1 / 2) + (1 - (r : ℝ)) * ((t : ℝ) - (s : ℝ)) := rfl
    have hr0 := unitInterval.nonneg r; have hr1 := unitInterval.le_one r
    rw [mem_suspensionK_iff]
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ by
        linarith [(by simpa [affineUnit] using h3.2.2 : 1 - δ < (0 : ℝ))]⟩
    · rcases (mem_suspensionV1_iff.not.mp (mem_suspensionK_iff.mp hmid_K).1)
        |> not_and_or.mp with hdist | habs
      · exact hdist h1.1
      · have hts_ge : δ ≤ (t : ℝ) - (s : ℝ) := by
          by_contra hlt; push Not at hlt
          exact habs (by simpa [ts, abs_of_nonneg (sub_nonneg.mpr hleR)] using hlt)
        have hlt : |(affineUnit ts half r : ℝ) - (affineUnit 0 0 r : ℝ)| < δ := h1.2
        have h0_eq : (affineUnit 0 0 r : ℝ) = 0 := by simp only [affineUnit, Set.Icc.coe_zero]; ring
        rw [h0_eq, sub_zero, abs_of_nonneg (unitInterval.nonneg _)] at hlt; nlinarith
    · rcases (mem_suspensionV2_iff.not.mp (mem_suspensionK_iff.mp hmid_K).2.1)
        |> not_and_or.mp with hdist | hrest
      · exact hdist h2.1
      · rcases not_and_or.mp hrest with h0 | hts_le
        · exact h0 (by simpa using hδ0)
        · push Not at hts_le; exact absurd h2.2.2 (not_lt.mpr (by nlinarith))
  exact ⟨A₁ ∪ A₂, isContinuum_union_of_nonempty (isContinuum_affineSeg p q s 0 t ts)
      (isContinuum_affineSeg p q 0 0 ts half)
      ⟨((p, 0), (q, ts)), right_mem_affineSeg p q s 0 t ts, left_mem_affineSeg p q 0 0 ts half⟩,
    Or.inl (left_mem_affineSeg p q s 0 t ts), Or.inr (right_mem_affineSeg p q 0 0 ts half),
    union_subset hA₁_sub hA₂_sub⟩

/-- For `0 < δ < 1 / 10` and `z = ((p, s), (q, t)) ∈ K` with `s ≤ t`, there exists a continuum
`A ⊆ K` containing `z` and `((p, 0), (q, 1 / 2))`. -/
theorem claim_one (f : C ≃ₜ C) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    {z : (C × unitInterval) × (C × unitInterval)}
    (hz : z ∈ suspensionK f δ) (hle : z.1.2 ≤ z.2.2) :
    ∃ A : Set ((C × unitInterval) × (C × unitInterval)), IsContinuum A ∧ z ∈ A ∧
      ((z.1.1, 0), (z.2.1, ⟨1 / 2, by norm_num, by norm_num⟩)) ∈ A ∧ A ⊆ suspensionK f δ := by
  by_cases hcase : 2 * δ ≤ (z.1.2 : ℝ) ∨ (z.2.2 : ℝ) ≤ 1 - δ
  · exact claim_one_case1 f hδ0 hδ1 hz hle hcase
  · push Not at hcase; rcases z with ⟨⟨p, s⟩, ⟨q, t⟩⟩; dsimp only at hcase
    let u1d : unitInterval := ⟨1 - δ, by linarith, by linarith⟩
    let A₃ := affineSeg p q s s t u1d
    have hA₃_sub : A₃ ⊆ suspensionK f δ := by
      rintro _ ⟨r, rfl⟩
      have hy_ge : 1 - δ ≤ (affineUnit t u1d r : ℝ) := by
        have hyr : (affineUnit t u1d r : ℝ) = (r : ℝ) * (1 - δ) + (1 - (r : ℝ)) * (t : ℝ) := rfl
        nlinarith [unitInterval.nonneg r, unitInterval.le_one r, hcase.2]
      have hs_fix : (affineUnit s s r : ℝ) = (s : ℝ) := by simp only [affineUnit]; ring
      rw [mem_suspensionK_iff]
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ (mem_suspensionK_iff.mp hz).2.1
        ⟨h2.1, by simpa [hs_fix] using h2.2.1, hcase.2⟩,
        fun h3 ↦ by linarith [(h3.2.1 : (affineUnit t u1d r : ℝ) < δ)]⟩
      have hlt : |(affineUnit t u1d r : ℝ) - (affineUnit s s r : ℝ)| < δ := h1.2
      linarith [le_abs_self ((affineUnit t u1d r : ℝ) - (affineUnit s s r : ℝ)), hcase.1, hs_fix]
    let z0 : (C × unitInterval) × (C × unitInterval) := ((p, s), (q, u1d))
    obtain ⟨A₄, hA₄_cont, hz0_A₄, hmid_A₄, hA₄_sub⟩ := claim_one_case1 f hδ0 hδ1
      (hA₃_sub (right_mem_affineSeg p q s s t u1d))
      (Subtype.coe_le_coe.mp (by dsimp [z0, u1d]; linarith [hcase.1])) (Or.inr le_rfl)
    exact ⟨A₃ ∪ A₄, isContinuum_union_of_nonempty (isContinuum_affineSeg p q s s t u1d) hA₄_cont
        ⟨z0, right_mem_affineSeg p q s s t u1d, hz0_A₄⟩,
      Or.inl (left_mem_affineSeg p q s s t u1d), Or.inr hmid_A₄, union_subset hA₃_sub hA₄_sub⟩

private lemma swap_mem_suspensionK_iff (f : C ≃ₜ C) (δ : ℝ)
    {z : (C × unitInterval) × (C × unitInterval)} :
    Prod.swap z ∈ suspensionK f δ ↔ z ∈ suspensionK f δ := by
  simp only [mem_suspensionK_iff, mem_suspensionV1_iff, mem_suspensionV2_iff,
    mem_suspensionV3_iff, Prod.fst_swap, Prod.snd_swap]
  rw [dist_comm z.2.1 z.1.1, abs_sub_comm (z.1.2 : ℝ) (z.2.2 : ℝ),
    dist_comm z.2.1 (f z.1.1), dist_comm (f z.2.1) z.1.1]
  tauto

/-- Symmetric form of `claim_one`: for `0 < δ < 1 / 10` and `z = ((p, s), (q, t)) ∈ K` with
`t ≤ s`, there exists a continuum `A ⊆ K` containing `z` and `((p, 1 / 2), (q, 0))`. -/
theorem claim_two (f : C ≃ₜ C) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    {z : (C × unitInterval) × (C × unitInterval)}
    (hz : z ∈ suspensionK f δ) (hle : z.2.2 ≤ z.1.2) :
    ∃ A : Set ((C × unitInterval) × (C × unitInterval)), IsContinuum A ∧ z ∈ A ∧
      ((z.1.1, ⟨1 / 2, by norm_num, by norm_num⟩), (z.2.1, 0)) ∈ A ∧ A ⊆ suspensionK f δ := by
  obtain ⟨A', hA'_cont, hz_A', hmid_A', hA'_sub⟩ :=
    claim_one f hδ0 hδ1 ((swap_mem_suspensionK_iff f δ).mpr hz) hle
  refine ⟨Prod.swap '' A', hA'_cont.image continuous_swap.continuousOn,
    ⟨Prod.swap z, hz_A', Prod.swap_swap z⟩, ⟨_, hmid_A', rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩; exact (swap_mem_suspensionK_iff f δ).mpr (hA'_sub hw)

private lemma mem_suspensionK_of_sub_eq_half (f : C ≃ₜ C) {δ : ℝ} (hδ1 : δ < 1 / 10)
    {a b : unitInterval} {p q : C} (hdiff : (a : ℝ) - (b : ℝ) = 1 / 2) :
    ((p, b), (q, a)) ∈ suspensionK f δ ∧ ((p, a), (q, b)) ∈ suspensionK f δ := by
  have ha_ge : (1 / 2 : ℝ) ≤ (a : ℝ) := by linarith [unitInterval.nonneg b]
  have hb_le : (b : ℝ) ≤ 1 / 2 := by linarith [unitInterval.le_one a]
  rw [mem_suspensionK_iff, mem_suspensionK_iff]
  refine ⟨⟨fun h1 ↦ ?_, fun h2 ↦ by linarith [h2.2.1, h2.2.2], fun h3 ↦ by linarith [h3.2.2]⟩,
    ⟨fun h1 ↦ ?_, fun h2 ↦ by linarith [h2.2.1], fun h3 ↦ by linarith [h3.2.1, h3.2.2]⟩⟩
  · have hlt : (1 / 2 : ℝ) < δ := by simpa [hdiff] using h1.2
    linarith
  · have hsub : (b : ℝ) - (a : ℝ) = -(1 / 2) := by linarith
    have hlt : (1 / 2 : ℝ) < δ := by simpa [hsub, abs_neg] using h1.2
    linarith

/-- For `0 < δ < 1 / 10` and `z ∈ K`, there exists a continuum `B ⊆ σ(K)` containing `σ(z)` and
meeting `σ(M)`. -/
theorem claim_three (f : C ≃ₜ C) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    {z : (C × unitInterval) × (C × unitInterval)} (hz : z ∈ suspensionK f δ) :
    ∃ B : Set (CantorSuspension f × CantorSuspension f),
      IsContinuum B ∧ sigmaMap f z ∈ B ∧ B ⊆ sigmaMap f '' suspensionK f δ ∧
        (B ∩ sigmaMap f '' suspensionM C).Nonempty := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  rcases le_total z.1.2 z.2.2 with hle | hle
  · obtain ⟨A, hA_cont, hz_A, hmid_A, hA_sub⟩ := claim_one f hδ0 hδ1 hz hle
    exact ⟨sigmaMap f '' A, hA_cont.image (continuous_sigmaMap f).continuousOn,
      mem_image_of_mem _ hz_A, image_mono hA_sub,
      ⟨sigmaMap f ((z.1.1, 0), (z.2.1, half)), mem_image_of_mem _ hmid_A,
        mem_image_of_mem _ (mem_suspensionM_iff.mpr ⟨rfl, rfl⟩)⟩⟩
  · obtain ⟨A₄, hA₄_cont, hz_A₄, hmid_A₄, hA₄_sub⟩ := claim_two f hδ0 hδ1 hz hle
    let A₅ := affineSeg z.1.1 z.2.1 half 1 0 half
    have hA₅_sub : A₅ ⊆ suspensionK f δ := by
      rintro _ ⟨r, rfl⟩; exact (mem_suspensionK_of_sub_eq_half f hδ1 (affineUnit_half_diff r)).2
    have hA_cont : IsContinuum (A₄ ∪ A₅) :=
      isContinuum_union_of_nonempty hA₄_cont (isContinuum_affineSeg z.1.1 z.2.1 half 1 0 half)
        ⟨((z.1.1, half), (z.2.1, 0)), hmid_A₄, left_mem_affineSeg z.1.1 z.2.1 half 1 0 half⟩
    let m : (C × unitInterval) × (C × unitInterval) := ((f z.1.1, 0), (z.2.1, half))
    have hm_eq : sigmaMap f ((z.1.1, 1), (z.2.1, half)) = sigmaMap f m := by
      rw [sigmaMap_apply, sigmaMap_apply, phi_one_eq_phi_zero f z.1.1]
    exact ⟨sigmaMap f '' (A₄ ∪ A₅), hA_cont.image (continuous_sigmaMap f).continuousOn,
      mem_image_of_mem _ (Or.inl hz_A₄), image_mono (union_subset hA₄_sub hA₅_sub),
      ⟨sigmaMap f m, ⟨((z.1.1, 1), (z.2.1, half)),
        Or.inr (right_mem_affineSeg z.1.1 z.2.1 half 1 0 half), hm_eq⟩,
        mem_image_of_mem _ (mem_suspensionM_iff.mpr ⟨rfl, rfl⟩)⟩⟩

/-- For `δ < 1 / 10` and `z = ((p, 0), (q, 1 / 2)) ∈ M`, there exists a continuum `E ⊆ σ(K)`
containing both `σ(z)` and `σ(((f p, 0), (f q, 1 / 2)))`. -/
theorem claim_four (f : C ≃ₜ C) {δ : ℝ} (hδ1 : δ < 1 / 10)
    {z : (C × unitInterval) × (C × unitInterval)} (hz : z ∈ suspensionM C) :
    ∃ E : Set (CantorSuspension f × CantorSuspension f),
      IsContinuum E ∧ sigmaMap f z ∈ E ∧
        sigmaMap f ((f z.1.1, 0), (f z.2.1, ⟨1 / 2, by norm_num, by norm_num⟩)) ∈ E ∧
        E ⊆ sigmaMap f '' suspensionK f δ := by
  obtain ⟨hs0, ht_half⟩ := mem_suspensionM_iff.mp hz
  rcases z with ⟨⟨p, s⟩, ⟨q, t⟩⟩; dsimp only at hs0 ht_half ⊢; subst hs0; subst ht_half
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let A₁ := affineSeg p q 0 half half 1; let A₂ := affineSeg p (f q) half 1 0 half
  have hA₁_sub : A₁ ⊆ suspensionK f δ := by
    rintro _ ⟨r, rfl⟩; exact (mem_suspensionK_of_sub_eq_half f hδ1 (affineUnit_half_diff r)).1
  have hA₂_sub : A₂ ⊆ suspensionK f δ := by
    rintro _ ⟨r, rfl⟩; exact (mem_suspensionK_of_sub_eq_half f hδ1 (affineUnit_half_diff r)).2
  have hE₁ := (isContinuum_affineSeg p q 0 half half 1).image (continuous_sigmaMap f).continuousOn
  have hE₂ :=
    (isContinuum_affineSeg p (f q) half 1 0 half).image (continuous_sigmaMap f).continuousOn
  have hinter : (sigmaMap f '' A₁ ∩ sigmaMap f '' A₂).Nonempty := by
    refine ⟨sigmaMap f ((p, half), (q, 1)),
      mem_image_of_mem _ (right_mem_affineSeg p q 0 half half 1),
      ⟨((p, half), (f q, 0)), left_mem_affineSeg p (f q) half 1 0 half, ?_⟩⟩
    rw [sigmaMap_apply, sigmaMap_apply, phi_one_eq_phi_zero f q]
  refine ⟨sigmaMap f '' A₁ ∪ sigmaMap f '' A₂, isContinuum_union_of_nonempty hE₁ hE₂ hinter,
    Or.inl (mem_image_of_mem _ (left_mem_affineSeg p q 0 half half 1)),
    Or.inr ⟨((p, 1), (f q, half)), right_mem_affineSeg p (f q) half 1 0 half, ?_⟩,
    union_subset (image_mono hA₁_sub) (image_mono hA₂_sub)⟩
  rw [sigmaMap_apply, sigmaMap_apply, phi_one_eq_phi_zero f p]

private lemma zpow_add_one_apply {α : Type*} [TopologicalSpace α] (g : α ≃ₜ α) (n : ℤ) (x : α) :
    (g ^ (n + 1 : ℤ)) x = g ((g ^ n) x) := by
  rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]

/-- When `C` is compact and `f × f` has a dense `ℤ`-orbit, `σ(K)` is a continuum
for `0 < δ < 1 / 10`. -/
theorem isContinuum_sigmaMap_suspensionK [CompactSpace C]
    (f : C ≃ₜ C) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hprod : ∃ p₀ : C × C, Dense (Set.range fun n : ℤ ↦ ((f.prodCongr f) ^ n) p₀)) :
    IsContinuum (sigmaMap f '' suspensionK f δ) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hprod
  let g : C × C ≃ₜ C × C := f.prodCongr f; let x : ℤ → C × C := fun n ↦ (g ^ n) p₀
  let m : ℤ → (C × unitInterval) × (C × unitInterval) :=
    fun n ↦ (((x n).1, 0), ((x n).2, ⟨1 / 2, by norm_num, by norm_num⟩))
  have hstep : ∀ n : ℤ, ∃ E : Set (CantorSuspension f × CantorSuspension f),
      IsContinuum E ∧ sigmaMap f (m n) ∈ E ∧ sigmaMap f (m (n + 1)) ∈ E ∧
        E ⊆ sigmaMap f '' suspensionK f δ := fun n ↦ by
    obtain ⟨E, hE, hn, hn1, hEsub⟩ :=
      claim_four f hδ1 ((mem_suspensionM_iff (z := m n)).mpr ⟨rfl, rfl⟩)
    have hx : x (n + 1) = (f (x n).1, f (x n).2) := zpow_add_one_apply g n p₀
    have hsucc : ((f (m n).1.1, 0), (f (m n).2.1, ⟨1 / 2, by norm_num, by norm_num⟩)) =
        m (n + 1) := by simp [m, hx]
    exact ⟨E, hE, hn, hsucc ▸ hn1, hEsub⟩
  choose E hE_cont hEn hEn1 hE_sub using hstep
  let BN : ℕ → Set (CantorSuspension f × CantorSuspension f) :=
    fun N ↦ ⋃ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), E k
  have hBN_conn : ∀ N : ℕ, IsConnected (BN N) := by
    intro N
    induction N with
    | zero =>
      have hB0 : BN 0 = E 0 := by
        ext y; simp only [BN, mem_iUnion, Finset.mem_Icc, Nat.cast_zero, neg_zero, exists_prop]
        exact ⟨fun ⟨k, hk, hy⟩ ↦ (show k = 0 by omega) ▸ hy, fun hy ↦ ⟨0, ⟨le_rfl, le_rfl⟩, hy⟩⟩
      exact hB0 ▸ (hE_cont 0).isConnected
    | succ N ih =>
      have hB_eq : BN (N + 1) = (BN N ∪ E ((N : ℤ) + 1)) ∪ E (-(N + 1 : ℤ)) := by
        ext y; simp only [BN, mem_iUnion, Finset.mem_Icc, mem_union, exists_prop]
        refine ⟨fun ⟨k, hk, hyk⟩ ↦ ?_, ?_⟩
        · rcases (by omega : -(N : ℤ) ≤ k ∧ k ≤ N ∨ k = (N : ℤ) + 1 ∨ k = -(N + 1 : ℤ))
            with h | rfl | rfl
          exacts [Or.inl (Or.inl ⟨k, h, hyk⟩), Or.inl (Or.inr hyk), Or.inr hyk]
        · rintro ((⟨k, _, hyk⟩ | hyk) | hyk)
          exacts [⟨k, by omega, hyk⟩, ⟨(N : ℤ) + 1, by omega, hyk⟩, ⟨-(N + 1 : ℤ), by omega, hyk⟩]
      have h1 : IsConnected (BN N ∪ E ((N : ℤ) + 1)) := ih.union ⟨sigmaMap f (m ((N : ℤ) + 1)),
        subset_biUnion_of_mem (Finset.mem_Icc.mpr (by omega)) (hEn1 N), hEn ((N : ℤ) + 1)⟩
        (hE_cont ((N : ℤ) + 1)).isConnected
      have hneg : sigmaMap f (m (-(N : ℤ))) ∈ E (-(N + 1 : ℤ)) := by
        simpa only [show -(N + 1 : ℤ) + 1 = -(N : ℤ) by omega] using hEn1 (-(N + 1 : ℤ))
      rw [hB_eq]
      exact h1.union ⟨sigmaMap f (m (-(N : ℤ))),
        Or.inl (subset_biUnion_of_mem (Finset.mem_Icc.mpr (by omega)) (hEn (-(N : ℤ)))), hneg⟩
        (hE_cont (-(N + 1 : ℤ))).isConnected
  let B : Set (CantorSuspension f × CantorSuspension f) := ⋃ N : ℕ, BN N
  have hm0_BN : ∀ N : ℕ, sigmaMap f (m 0) ∈ BN N := fun N ↦
    mem_biUnion (Finset.mem_Icc.mpr (by omega : -(N : ℤ) ≤ 0 ∧ 0 ≤ (N : ℤ))) (hEn 0)
  have hB_conn : IsConnected B := ⟨⟨sigmaMap f (m 0), mem_iUnion.mpr ⟨0, hm0_BN 0⟩⟩,
    isPreconnected_iUnion ⟨sigmaMap f (m 0), mem_iInter.mpr hm0_BN⟩
      fun N ↦ (hBN_conn N).isPreconnected⟩
  have hB_sub : B ⊆ sigmaMap f '' suspensionK f δ :=
    iUnion_subset fun _ ↦ iUnion₂_subset fun k _ ↦ hE_sub k
  let base : C × C → CantorSuspension f × CantorSuspension f :=
    fun pq ↦ sigmaMap f ((pq.1, 0), (pq.2, ⟨1 / 2, by norm_num, by norm_num⟩))
  have hM_cl : sigmaMap f '' suspensionM C ⊆ closure B := by
    rintro _ ⟨⟨⟨p, s⟩, ⟨q, t⟩⟩, hzM, rfl⟩
    obtain ⟨hs0, ht_half⟩ := mem_suspensionM_iff.mp hzM
    dsimp only at hs0 ht_half; subst hs0; subst ht_half
    have hbase_cont : Continuous base := (continuous_sigmaMap f).comp
      ((continuous_fst.prodMk continuous_const).prodMk (continuous_snd.prodMk continuous_const))
    refine closure_mono ?_ (image_closure_subset_closure_image hbase_cont
      (mem_image_of_mem base (hp₀.closure_eq ▸ mem_univ (p, q))))
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact mem_iUnion.mpr ⟨n.natAbs, mem_biUnion (Finset.mem_Icc.mpr (by omega)) (hEn n)⟩
  let S0 : Set (CantorSuspension f × CantorSuspension f) := B ∪ sigmaMap f '' suspensionM C
  have hS0_conn : IsConnected S0 :=
    hB_conn.subset_closure subset_union_left (union_subset subset_closure hM_cl)
  have hstep3 : ∀ w ∈ sigmaMap f '' suspensionK f δ,
      ∃ Bw : Set (CantorSuspension f × CantorSuspension f), IsContinuum Bw ∧ w ∈ Bw ∧
        Bw ⊆ sigmaMap f '' suspensionK f δ ∧ (Bw ∩ sigmaMap f '' suspensionM C).Nonempty := by
    rintro _ ⟨z, hzK, rfl⟩; exact claim_three f hδ0 hδ1 hzK
  choose Bw hBw_cont hwBw hBw_sub hBw_inter using hstep3
  let idx := {w : CantorSuspension f × CantorSuspension f // w ∈ sigmaMap f '' suspensionK f δ}
  have hK_eq : sigmaMap f '' suspensionK f δ = ⋃ w : idx, (S0 ∪ Bw w.1 w.2) :=
    Subset.antisymm (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Or.inr (hwBw y hy)⟩)
      (iUnion_subset fun w ↦ union_subset
        (union_subset hB_sub (image_mono (suspensionM_subset_suspensionK f hδ1)))
        (hBw_sub w.1 w.2))
  have hK_pre : IsPreconnected (sigmaMap f '' suspensionK f δ) := by
    rw [hK_eq]
    exact isPreconnected_iUnion
      ⟨sigmaMap f (m 0), mem_iInter.mpr fun _ ↦ Or.inl (Or.inl (mem_iUnion.mpr ⟨0, hm0_BN 0⟩))⟩
      fun w ↦ let ⟨y, hyB, hyM⟩ := hBw_inter w.1 w.2
        (hS0_conn.union ⟨y, Or.inr hyM, hyB⟩ (hBw_cont w.1 w.2).isConnected).isPreconnected
  exact ⟨hB_conn.nonempty.mono hB_sub,
    (isCompact_suspensionK f δ).image (continuous_sigmaMap f),
    ⟨hB_conn.nonempty.mono hB_sub, hK_pre⟩⟩

/-- For `0 < δ`, the diagonal `Set.diagonal (CantorSuspension f)` is disjoint from `σ(K)`. -/
theorem diagonal_subset_compl_sigmaMap_suspensionK (f : C ≃ₜ C) {δ : ℝ} (hδ0 : 0 < δ) :
    Set.diagonal (CantorSuspension f) ⊆ (sigmaMap f '' suspensionK f δ)ᶜ := by
  rintro ⟨x, y⟩ hdiag ⟨⟨⟨p, s⟩, ⟨q, t⟩⟩, hzK, hsig⟩
  rw [mem_diagonal_iff] at hdiag; dsimp only at hdiag; subst hdiag
  rw [sigmaMap_apply, Prod.ext_iff] at hsig
  have hphi : phi f (p, s) = phi f (q, t) := hsig.1.trans hsig.2.symm
  rw [mem_suspensionK_iff] at hzK
  rcases (phi_eq_iff f).mp hphi with heq | ⟨hs1, ht0, hqfp⟩ | ⟨hs0, ht1, hpfq⟩
  · have hpq : p = q := congrArg Prod.fst heq; have hst : s = t := congrArg Prod.snd heq
    exact hzK.1 (mem_suspensionV1_iff.mpr ⟨by simpa [hpq] using hδ0, by simpa [hst] using hδ0⟩)
  · have hs_val : (s : ℝ) = 1 := congrArg Subtype.val hs1
    have ht_val : (t : ℝ) = 0 := congrArg Subtype.val ht0
    exact hzK.2.2 (mem_suspensionV3_iff.mpr
      ⟨by rw [hqfp, dist_self]; exact hδ0, by simpa [ht_val] using hδ0, by linarith⟩)
  · have hs_val : (s : ℝ) = 0 := congrArg Subtype.val hs0
    have ht_val : (t : ℝ) = 1 := congrArg Subtype.val ht1
    exact hzK.2.1 (mem_suspensionV2_iff.mpr
      ⟨by rw [hpfq, dist_self]; exact hδ0, by simpa [hs_val] using hδ0, by linarith⟩)

/-- For any open neighborhood `U` of the diagonal in `(CantorSuspension f)²` (when `C` is a compact
metric space), there exists `0 < δ < 1 / 10` such that `(σ(K))ᶜ ⊆ U`. -/
theorem compl_sigmaMap_suspensionK_subset_of_metric [CompactSpace C]
    (f : C ≃ₜ C) {U : Set (CantorSuspension f × CantorSuspension f)}
    (hU_open : IsOpen U) (hU_diag : Set.diagonal (CantorSuspension f) ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 10 ∧ (sigmaMap f '' suspensionK f δ)ᶜ ⊆ U := by
  have : MetrizableSpace (CantorSuspension f) := metrizableSpace_cantorSuspension f
  let _ : MetricSpace (CantorSuspension f) := metrizableSpaceMetric (CantorSuspension f)
  obtain ⟨ε, hε_pos, hε_mem⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ∀ x y : CantorSuspension f, dist x y < ε → (x, y) ∈ U := by
    by_cases hne : Uᶜ.Nonempty
    · obtain ⟨w₀, hw₀, hw₀_min⟩ := hU_open.isClosed_compl.isCompact.exists_isMinOn hne
        (continuous_fst.dist continuous_snd).continuousOn
      exact ⟨dist w₀.1 w₀.2, dist_pos.mpr fun heq ↦ hw₀ (hU_diag (mem_diagonal_iff.mpr heq)),
        fun x y hlt ↦ by_contra fun hnot ↦ hlt.not_ge (hw₀_min hnot)⟩
    · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
      exact ⟨1, zero_lt_one, fun x y _ ↦ hne.symm ▸ mem_univ (x, y)⟩
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (continuous_phi f)) (ε / 3) (by positivity)
  let δ : ℝ := min (η / 2) (1 / 20)
  have hδ0 : 0 < δ := lt_min (half_pos hη_pos) (by norm_num)
  have hδ1 : δ < 1 / 10 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hphi_lt : ∀ z₁ z₂ : C × unitInterval,
      dist z₁.1 z₂.1 + dist z₁.2 z₂.2 < 2 * δ → dist (phi f z₁) (phi f z₂) < ε / 3 :=
    fun z₁ z₂ hsum ↦ hη_uc (lt_of_le_of_lt (by
      rw [Prod.dist_eq]
      exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg))
      (lt_of_lt_of_le hsum (by linarith [min_le_left (η / 2) (1 / 20)])))
  refine ⟨δ, hδ0, hδ1, fun w hw ↦ ?_⟩
  obtain ⟨⟨⟨p, s⟩, ⟨q, t⟩⟩, rfl⟩ := sigmaMap_surjective f w
  have hz_notK : ((p, s), (q, t)) ∉ suspensionK f δ := fun hzK ↦ hw (mem_image_of_mem _ hzK)
  rw [mem_suspensionK_iff, not_and_or, not_and_or] at hz_notK
  have hV2_dist : ∀ {a b : C} {u v : unitInterval}, dist a (f b) < δ → (u : ℝ) < δ →
      1 - δ < (v : ℝ) → dist (phi f (a, u)) (phi f (b, v)) < ε := by
    intro a b u v had hu hv
    have h1 : dist (phi f (a, u)) (phi f (a, 0)) < ε / 3 := hphi_lt (a, u) (a, 0) (by
      rw [dist_self, zero_add, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
        abs_of_nonneg (unitInterval.nonneg u)]; linarith)
    have h2 : dist (phi f (a, 0)) (phi f (f b, 0)) < ε / 3 :=
      hphi_lt (a, 0) (f b, 0) (by rw [dist_self, add_zero]; linarith)
    have h3 : dist (phi f (b, 1)) (phi f (b, v)) < ε / 3 := hphi_lt (b, 1) (b, v) (by
      rw [dist_self, zero_add, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_one,
        abs_of_nonneg (sub_nonneg.mpr (unitInterval.le_one v))]; linarith)
    rw [phi_one_eq_phi_zero f b] at h3
    linarith [dist_triangle (phi f (a, u)) (phi f (a, 0)) (phi f (b, v)),
      dist_triangle (phi f (a, 0)) (phi f (f b, 0)) (phi f (b, v))]
  have hdist_lt : dist (phi f (p, s)) (phi f (q, t)) < ε := by
    rcases hz_notK with hV1 | hV2 | hV3
    · rw [not_not, mem_suspensionV1_iff] at hV1
      have hsum : dist p q + dist s t < 2 * δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]; linarith [hV1.1, hV1.2]
      linarith [hphi_lt (p, s) (q, t) hsum]
    · rw [not_not, mem_suspensionV2_iff] at hV2; exact hV2_dist hV2.1 hV2.2.1 hV2.2.2
    · rw [not_not, mem_suspensionV3_iff] at hV3; rw [dist_comm]
      exact hV2_dist (by rw [dist_comm]; exact hV3.1) hV3.2.1 hV3.2.2
  simpa only [sigmaMap_apply] using hε_mem (phi f (p, s)) (phi f (q, t)) hdist_lt

end Claims

section Section3Theorem

open Set

private lemma prodCongr_pow_apply {C : Type*} [TopologicalSpace C] (f : C ≃ₜ C) (n : ℕ)
    (p : C × C) : ((f.prodCongr f) ^ n) p = ((f ^ n) p.1, (f ^ n) p.2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Homeomorph.mul_apply, ih, pow_succ', Homeomorph.mul_apply]; rfl

private lemma prodCongr_zpow_apply {C : Type*} [TopologicalSpace C] (f : C ≃ₜ C) (n : ℤ)
    (p : C × C) : ((f.prodCongr f) ^ n) p = ((f ^ n) p.1, (f ^ n) p.2) := by
  cases n with
  | ofNat k => exact prodCongr_pow_apply f k p
  | negSucc k =>
    have hinv : (f.prodCongr f)⁻¹ = f⁻¹.prodCongr f⁻¹ := by ext ⟨a, b⟩ <;> rfl
    have hk : (Int.negSucc k : ℤ) = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hk, zpow_neg, zpow_natCast, ← inv_pow, zpow_neg, zpow_natCast, ← inv_pow, hinv]
    exact prodCongr_pow_apply f⁻¹ (k + 1) p

private lemma homeomorph_zpow_nat_apply {C : Type*} [TopologicalSpace C] (g : C ≃ₜ C) (n : ℕ)
    (x : C) : (g ^ (n : ℤ)) x = g^[n] x := by
  rw [zpow_natCast]
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ', Homeomorph.mul_apply, ih, Function.iterate_succ_apply']

/-- If `C` is a nonempty compact metric space and `f : C ≃ₜ C` admits a point
whose `ℤ`-orbit under `f × f` is dense in `C × C`, then the diagonal of `CantorSuspension f` is
colocally connected in `(CantorSuspension f)²`. -/
theorem isColocallyConnectedIn_diagonal_cantorSuspension {C : Type*} [MetricSpace C]
    [CompactSpace C] [Nonempty C] (f : C ≃ₜ C)
    (hprod : ∃ p₀ : C × C, Dense (Set.range fun n : ℤ ↦ ((f.prodCongr f) ^ n) p₀)) :
    IsColocallyConnectedIn (Set.diagonal (CantorSuspension f)) := by
  have hfst_dense : ∃ p₀ : C, Dense (Set.range fun n : ℤ ↦ (f ^ n) p₀) := by
    obtain ⟨p₀, hp₀⟩ := hprod
    refine ⟨p₀.1, dense_iff_closure_eq.mpr (eq_univ_of_univ_subset ?_)⟩
    have himg : Prod.fst '' Set.range (fun n : ℤ ↦ ((f.prodCongr f) ^ n) p₀) =
        Set.range (fun n : ℤ ↦ (f ^ n) p₀.1) := by
      ext y; simp only [mem_image, mem_range, exists_exists_eq_and, prodCongr_zpow_apply]
    calc (univ : Set C) = Prod.fst '' univ := (image_univ.trans Prod.fst_surjective.range_eq).symm
      _ = Prod.fst '' closure (Set.range fun n : ℤ ↦ ((f.prodCongr f) ^ n) p₀) := by
        rw [hp₀.closure_eq]
      _ ⊆ closure (Prod.fst '' Set.range fun n : ℤ ↦ ((f.prodCongr f) ^ n) p₀) :=
        image_closure_subset_closure_image continuous_fst
      _ = closure (Set.range fun n : ℤ ↦ (f ^ n) p₀.1) := by rw [himg]
  have : ConnectedSpace (CantorSuspension f) := connectedSpace_cantorSuspension f hfst_dense
  rw [isColocallyConnectedIn_iff]
  refine ⟨isContinuum_diagonal, interior_diagonal_eq_empty, fun U hU_open hU_diag ↦ ?_⟩
  obtain ⟨δ, hδ0, hδ1, hsub⟩ := compl_sigmaMap_suspensionK_subset_of_metric f hU_open hU_diag
  refine ⟨(sigmaMap f '' suspensionK f δ)ᶜ,
    ((isCompact_suspensionK f δ).image (continuous_sigmaMap f)).isClosed.isOpen_compl,
    diagonal_subset_compl_sigmaMap_suspensionK f hδ0, hsub, ?_⟩
  rw [compl_compl]
  exact (isContinuum_sigmaMap_suspensionK f hδ0 hδ1 hprod).isConnected

private lemma cantorSet_invariants :
    CompactSpace cantorSet ∧ TotallyDisconnectedSpace cantorSet ∧
      PerfectSpace cantorSet ∧ Nonempty cantorSet := by
  have hperf : Perfect (univ : Set cantorSet) := by
    rw [← cantorSetHomeomorphNatToBool.symm.surjective.range_eq, ← image_univ]
    exact cantorSetHomeomorphNatToBool.symm.perfect_image.mpr (PerfectSpace.univ_perfect (ℕ → Bool))
  exact ⟨isCompact_iff_compactSpace.mp isCompact_cantorSet,
    cantorSetHomeomorphNatToBool.symm.totallyDisconnectedSpace,
    ⟨hperf.acc⟩, ⟨⟨0, zero_mem_cantorSet⟩⟩⟩

/-- For a homeomorphism `f : cantorSet ≃ₜ cantorSet` with every two-sided `ℤ`-orbit dense and
with `f × f` admitting a dense `ℤ`-orbit, `CantorSuspension f` is an indecomposable continuum
whose diagonal is colocally connected in `(CantorSuspension f)²`. -/
theorem section3_theorem {f : cantorSet ≃ₜ cantorSet}
    (horb : ∀ p : cantorSet, Dense (Set.range fun n : ℤ ↦ (f ^ n) p))
    (hprod : ∃ p₀ : cantorSet × cantorSet,
      Dense (Set.range fun n : ℤ ↦ ((f.prodCongr f) ^ n) p₀)) :
    IsIndecomposable (CantorSuspension f) ∧
      IsColocallyConnectedIn (Set.diagonal (CantorSuspension f)) := by
  obtain ⟨hcomp, htd, hperf, hne⟩ := cantorSet_invariants
  exact ⟨isIndecomposable_cantorSuspension f horb,
    isColocallyConnectedIn_diagonal_cantorSuspension f hprod⟩

/-- Forward-orbit variant on `cantorSet`: assuming every forward `ℕ`-orbit of `f` is dense and
`f × f` admits a dense forward `ℕ`-orbit, `CantorSuspension f` is an indecomposable continuum
whose diagonal is colocally connected in `(CantorSuspension f)²`. -/
theorem section3_theorem_of_forwardOrbit {f : cantorSet ≃ₜ cantorSet}
    (horb : ∀ p : cantorSet, Dense (Set.range fun n : ℕ ↦ f^[n] p))
    (hprod : ∃ p₀ : cantorSet × cantorSet,
      Dense (Set.range fun n : ℕ ↦ (Prod.map f f)^[n] p₀)) :
    IsIndecomposable (CantorSuspension f) ∧
      IsColocallyConnectedIn (Set.diagonal (CantorSuspension f)) := by
  obtain ⟨hcomp, htd, hperf, hne⟩ := cantorSet_invariants
  have hprod_z : ∃ p₀ : cantorSet × cantorSet,
      Dense (Set.range fun n : ℤ ↦ ((f.prodCongr f) ^ n) p₀) := by
    obtain ⟨p₀, hp₀⟩ := hprod
    refine ⟨p₀, hp₀.mono ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨(n : ℤ), homeomorph_zpow_nat_apply (f.prodCongr f) n p₀⟩
  exact ⟨isIndecomposable_cantorSuspension_of_dense_forwardOrbit f horb,
    isColocallyConnectedIn_diagonal_cantorSuspension f hprod_z⟩

/-- Negative witness on `cantorSet`: for the identity homeomorphism `Homeomorph.refl cantorSet`,
the suspension `CantorSuspension (Homeomorph.refl cantorSet)` is disconnected, so its diagonal is
not a continuum and in particular is not colocally connected in its square. -/
theorem not_isColocallyConnectedIn_diagonal_cantorSuspension_refl_cantorSet :
    ¬ IsColocallyConnectedIn (Set.diagonal (CantorSuspension (Homeomorph.refl cantorSet))) := by
  intro hcol
  let f : cantorSet ≃ₜ cantorSet := Homeomorph.refl cantorSet
  obtain ⟨hcomp, _, _, hne⟩ := cantorSet_invariants
  have huniv_conn : IsConnected (univ : Set (CantorSuspension f)) := by
    have himg : Prod.fst '' Set.diagonal (CantorSuspension f) = univ := by
      ext x; exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨(x, x), rfl, rfl⟩⟩
    exact himg ▸ hcol.1.isConnected.image Prod.fst continuous_fst.continuousOn
  have : ConnectedSpace (CantorSuspension f) :=
    { toPreconnectedSpace := ⟨huniv_conn.isPreconnected⟩, toNonempty := inferInstance }
  let U : Set cantorSet := {p : cantorSet | (p : ℝ) < 1 / 2}
  have hU_eq : U = {p : cantorSet | (p : ℝ) ≤ 1 / 2} := by
    ext ⟨p, hp⟩
    have hp1 : p ∈ preCantorSet 1 := (mem_iInter.mp hp) 1
    simp only [preCantorSet_succ, preCantorSet_zero, mem_union, mem_image, mem_Icc] at hp1
    simp only [U, mem_ofPred_eq]
    rcases hp1 with ⟨y, ⟨_, hy1⟩, rfl⟩ | ⟨y, ⟨hy0, _⟩, rfl⟩ <;> constructor <;> intro h <;> linarith
  have hU_open : IsOpen U := isOpen_Iio.preimage continuous_subtype_val
  have hU_closed : IsClosed U := hU_eq ▸ isClosed_Iic.preimage continuous_subtype_val
  let A : Set (CantorSuspension f) := phi f '' (U ×ˢ univ)
  have hpre : phi f ⁻¹' A = U ×ˢ univ := by
    ext ⟨p, s⟩
    simp only [A, mem_preimage, mem_image, mem_prod, mem_univ, and_true]
    refine ⟨fun ⟨⟨p', s'⟩, hp', h⟩ ↦ ?_, fun hp ↦ ⟨(p, s), hp, rfl⟩⟩
    rcases (phi_eq_iff f).mp h with heq | ⟨_, _, hp_eq⟩ | ⟨_, _, hp_eq⟩
    · have hpp' : p' = p := congrArg Prod.fst heq; exact hpp' ▸ hp'
    · have hpp' : p = p' := hp_eq; exact hpp'.symm ▸ hp'
    · have hpp' : p' = p := hp_eq; exact hpp' ▸ hp'
  have hA_open : IsOpen A :=
    (isQuotientMap_phi f).isOpen_preimage.mp (hpre ▸ hU_open.prod isOpen_univ)
  have hA_closed : IsClosed A := isClosedMap_phi f _ (hU_closed.prod isClosed_univ)
  have hA_univ : A = univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩
    ⟨phi f (⟨0, zero_mem_cantorSet⟩, 0),
      ⟨(⟨0, zero_mem_cantorSet⟩, 0), ⟨by norm_num [U], mem_univ _⟩, rfl⟩⟩
  have hmem : phi f (⟨3 / 4, mem_iInter.mpr fun n ↦ (quarters_mem_preCantorSet n).2⟩, 0) ∈ A :=
    hA_univ.symm ▸ mem_univ _
  rw [← mem_preimage, hpre] at hmem
  have hlt : (3 / 4 : ℝ) < 1 / 2 := hmem.1
  norm_num at hlt

end Section3Theorem

end Papers.arxiv_2212_09893
