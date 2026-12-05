module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Neely, "Random Variables with
   Measurability Constraints with Application to Opportunistic Scheduling", arXiv:2207.02345,
   https://arxiv.org/abs/2207.02345. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2207_02345.Kallenberg

import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.UnitIntervalMap

/-!
# Opportunistic Scheduling Network Rate Region and Geometry

This module defines the opportunistic scheduling **network rate region** $\Gamma(C, \lambda)$ and
proves its randomization-law invariance, geometric properties, and product-space extension lemma
for Michael J. Neely, *Random Variables with Measurability Constraints with Application to
Opportunistic Scheduling* (`arXiv:2207.02345`, Section IV-B), under standard Lean axioms.

Given a channel state space `(Ω_S, mS)`, a channel distribution `lam : Measure Ω_S`, a number of
links `m : ℕ`, and a bounded nonempty constraint correspondence
`C : Ω_S → Set (EuclideanSpace ℝ (Fin m))`:
1. The **rate region** `rateRegion C lam ⊆ EuclideanSpace ℝ (Fin m)` collects all expectation
   vectors `∫ ω, v (S ω, W ω) ∂P` achievable on any probability space `(Ω, P)` carrying
   independent `S` (with law `lam`) and `W` (uniform on `[0, 1]`), for a Bochner-integrable
   measurable policy `v : Ω_S × unitInterval → EuclideanSpace ℝ (Fin m)` satisfying
   `v (s, w) ∈ C s` everywhere (automatically integrable under `IsBoundedNonemptyConstraint C`).
2. We prove **law-invariance** of `rateRegion C lam` when allowing any independent randomization
   `W'` in an arbitrary standard Borel space (or measurable space) and prove that `rateRegion C lam`
   is **nonempty, bounded, and convex**, while `closure (rateRegion C lam)` is **nonempty,
   compact, and convex** (and admits a countable half-space intersection representation
   `⋂ n, {x | ⟪a n, x⟫ ≤ b n} = closure (rateRegion C lam)`).
3. We prove `exists_prod_unitInterval_extension` for adjoining an independent `U[0, 1]` variable
   to an arbitrary probability space `(Ω, P)` carrying `(S, X)`.

## Main declarations

- **Rate region and its invariance and geometry**:
  `integrable_of_bounded_mem`,
  `rateRegion`, `rateRegion_def`, `mem_rateRegion_iff`, `mem_rateRegion_of_bounded`,
  `mem_rateRegion_iff_exists_indepFun`, `mem_rateRegion_iff_exists_real_policy`,
  `mem_rateRegion_of_indepFun`, `mem_rateRegion_of_indepFun_of_bounded`,
  `mem_rateRegion_of_indepFun_general`, `mem_rateRegion_of_indepFun_general_of_bounded`,
  `mem_rateRegion_iff_exists_indepFun_general`,
  `rateRegion_nonempty`, `rateRegion_isBounded`, `rateRegion_convex`,
  `closure_rateRegion_nonempty`, `closure_rateRegion_isCompact`, `closure_rateRegion_convex`,
  `exists_countable_halfSpaces_eq_closure_rateRegion`.
- **Probability-space extension helper**:
  `exists_prod_unitInterval_extension`.

## Source correspondence

- `random-variable-representation17.tex`:
  - Section IV-B (`\subsection{Opportunistic scheduling}`, lines 739–897):
    - Definition of rate region $\Gamma$ (lines 763–765):
      `rateRegion`, `rateRegion_def`, `mem_rateRegion_iff`, `mem_rateRegion_of_bounded`,
      `mem_rateRegion_iff_exists_indepFun`, `mem_rateRegion_iff_exists_real_policy`,
      `mem_rateRegion_of_indepFun`, `mem_rateRegion_of_indepFun_of_bounded`.
    - Invariance of $\Gamma$ under arbitrary independent $U$ (lines 771–772):
      `mem_rateRegion_of_indepFun_general`, `mem_rateRegion_of_indepFun_general_of_bounded`,
      `mem_rateRegion_iff_exists_indepFun_general`.
    - Geometric properties of $\Gamma$ and $\overline{\Gamma}$ (lines 770–771, 874–896):
      `rateRegion_nonempty`, `rateRegion_isBounded`, `rateRegion_convex`,
      `closure_rateRegion_nonempty`, `closure_rateRegion_isCompact`, `closure_rateRegion_convex`,
      `exists_countable_halfSpaces_eq_closure_rateRegion`.
    - Product-space extension helper for Proposition 3(a)–(b) (lines 778–830):
      `exists_prod_unitInterval_extension`.
-/

@[expose] public section

open scoped MeasureTheory ProbabilityTheory ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2207_02345

/-! ### Helpers on `unitInterval`, Bounded Integrals, and Convexity -/

/-- Any measurable `X` taking values in a bounded nonempty constraint `C (S ω)` is Bochner
integrable with respect to any finite measure `P`. -/
theorem integrable_of_bounded_mem {Ω Ω_S : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure P]
    {m : ℕ} {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} (hC : IsBoundedNonemptyConstraint C)
    {S : Ω → Ω_S} {X : Ω → EuclideanSpace ℝ (Fin m)} (hX : Measurable X)
    (hXC : ∀ ω, X ω ∈ C (S ω)) :
    MeasureTheory.Integrable X P := by
  obtain ⟨M, -, hM⟩ := hC.exists_norm_le
  exact MeasureTheory.Integrable.of_bound hX.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ω ↦ hM (S ω) (X ω) (hXC ω))

private noncomputable def affineSplitLeft (p : ℝ) (w : unitInterval) : unitInterval :=
  ⟨min (max ((w : ℝ) / p) 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩

private noncomputable def affineSplitRight (p : ℝ) (w : unitInterval) : unitInterval :=
  ⟨min (max (((w : ℝ) - p) / (1 - p)) 0) 1,
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩

private theorem measurable_affineSplitLeft (p : ℝ) :
    Measurable (affineSplitLeft p) :=
  (((measurable_subtype_coe.div_const p).max measurable_const).min measurable_const).subtype_mk

private theorem measurable_affineSplitRight (p : ℝ) :
    Measurable (affineSplitRight p) :=
  ((((measurable_subtype_coe.sub_const p).div_const (1 - p)).max measurable_const).min
    measurable_const).subtype_mk

private theorem affineSplitLeft_val_of_le {p : ℝ} (hp0 : 0 < p)
    {w : unitInterval} (hwp : (w : ℝ) ≤ p) :
    (affineSplitLeft p w : ℝ) = (w : ℝ) / p := by
  dsimp only [affineSplitLeft]
  have h0 : 0 ≤ (w : ℝ) / p := div_nonneg w.2.1 hp0.le
  have h1 : (w : ℝ) / p ≤ 1 := (div_le_one hp0).mpr hwp
  rw [max_eq_left h0, min_eq_left h1]

private theorem affineSplitRight_val_of_le {p : ℝ} (hp1 : p < 1)
    {w : unitInterval} (hwp : p ≤ (w : ℝ)) :
    (affineSplitRight p w : ℝ) = ((w : ℝ) - p) / (1 - p) := by
  dsimp only [affineSplitRight]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h0 : 0 ≤ ((w : ℝ) - p) / (1 - p) := div_nonneg (sub_nonneg.mpr hwp) h1p.le
  have h1 : ((w : ℝ) - p) / (1 - p) ≤ 1 := (div_le_one h1p).mpr (by linarith [w.2.2])
  rw [max_eq_left h0, min_eq_left h1]

private theorem restrict_Iic_map_affineSplitLeft {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ((MeasureTheory.volume : MeasureTheory.Measure unitInterval).restrict
      {w : unitInterval | (w : ℝ) ≤ p}).map (affineSplitLeft p) =
      ENNReal.ofReal p • (MeasureTheory.volume : MeasureTheory.Measure unitInterval) := by
  let A : Set unitInterval := {w : unitInterval | (w : ℝ) ≤ p}
  refine MeasureTheory.Measure.ext fun E hE ↦ ?_
  rw [MeasureTheory.Measure.map_apply (measurable_affineSplitLeft p) hE,
    MeasureTheory.Measure.restrict_apply (measurable_affineSplitLeft p hE),
    smul_apply, smul_eq_mul]
  let fR : ℝ → ℝ := fun t ↦ p * t
  have h_eq_pre : (affineSplitLeft p ⁻¹' E) ∩ A =
      (Subtype.val : unitInterval → ℝ) ⁻¹' (fR '' ((Subtype.val : unitInterval → ℝ) '' E)) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, A, Set.mem_ofPred_eq,
      Subtype.exists]
    constructor
    · rintro ⟨hwE, hwp⟩
      refine ⟨(affineSplitLeft p w : ℝ),
        ⟨(affineSplitLeft p w : ℝ), (affineSplitLeft p w).2, hwE, rfl⟩, ?_⟩
      rw [affineSplitLeft_val_of_le hp0 hwp]
      dsimp only [fR]
      field_simp [hp0.ne']
    · rintro ⟨t, ⟨u, huI, huE, rfl⟩, hft⟩
      dsimp only [fR] at hft
      have hwp : (w : ℝ) ≤ p := by
        rw [← hft]
        exact mul_le_of_le_one_right hp0.le huI.2
      have hsplit : affineSplitLeft p w = ⟨u, huI⟩ := by
        apply Subtype.ext
        rw [affineSplitLeft_val_of_le hp0 hwp, ← hft]
        field_simp [hp0.ne']
      rw [← hsplit] at huE
      exact ⟨huE, hwp⟩
  rw [h_eq_pre, unitInterval.volume_apply, unitInterval.volume_apply]
  have himg_coe : (Subtype.val : unitInterval → ℝ) ''
      ((Subtype.val : unitInterval → ℝ) ⁻¹' (fR '' ((Subtype.val : unitInterval → ℝ) '' E))) =
      fR '' ((Subtype.val : unitInterval → ℝ) '' E) := by
    ext r
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨x, hx, ⟨t, ⟨u, huI, huE, rfl⟩, rfl⟩, rfl⟩
      exact ⟨u, ⟨u, huI, huE, rfl⟩, rfl⟩
    · rintro ⟨t, ⟨u, huI, huE, rfl⟩, rfl⟩
      have hmemI : fR u ∈ unitInterval :=
        ⟨mul_nonneg hp0.le huI.1, (mul_le_of_le_one_right hp0.le huI.2).trans hp1.le⟩
      exact ⟨fR u, hmemI, ⟨u, ⟨u, huI, huE, rfl⟩, rfl⟩, rfl⟩
  rw [himg_coe]
  have hhom : fR '' ((Subtype.val : unitInterval → ℝ) '' E) =
      AffineMap.homothety (0 : ℝ) p '' ((Subtype.val : unitInterval → ℝ) '' E) := by
    ext r
    simp [fR, AffineMap.homothety_apply]
  rw [hhom, MeasureTheory.Measure.addHaar_image_homothety]
  simp [abs_of_pos hp0]

private theorem restrict_Ioi_map_affineSplitRight {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ((MeasureTheory.volume : MeasureTheory.Measure unitInterval).restrict
      {w : unitInterval | p < (w : ℝ)}).map (affineSplitRight p) =
      (ENNReal.ofReal (1 - p)) • (MeasureTheory.volume : MeasureTheory.Measure unitInterval) := by
  let B : Set unitInterval := {w | p < (w : ℝ)}
  let B0 : Set unitInterval := {w | p ≤ (w : ℝ)}
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hpI : p ∈ unitInterval := ⟨hp0.le, hp1.le⟩
  have hdiff_null : (MeasureTheory.volume : MeasureTheory.Measure unitInterval) (B0 \ B) = 0 := by
    have hsub : B0 \ B ⊆ ({⟨p, hpI⟩} : Set unitInterval) := by
      intro w ⟨h1, h2⟩
      apply Subtype.ext
      exact le_antisymm (not_lt.mp h2) h1
    exact MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_singleton _)
  have hrestrict_eq : (MeasureTheory.volume : MeasureTheory.Measure unitInterval).restrict B =
      (MeasureTheory.volume : MeasureTheory.Measure unitInterval).restrict B0 := by
    refine MeasureTheory.Measure.restrict_congr_set (MeasureTheory.ae_eq_set.mpr ⟨?_, hdiff_null⟩)
    have hsub : B \ B0 = ∅ := by
      ext w
      simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not,
        B, B0, Set.mem_ofPred_eq]
      exact le_of_lt
    rw [hsub, MeasureTheory.measure_empty]
  rw [hrestrict_eq]
  refine MeasureTheory.Measure.ext fun E hE ↦ ?_
  rw [MeasureTheory.Measure.map_apply (measurable_affineSplitRight p) hE,
    MeasureTheory.Measure.restrict_apply (measurable_affineSplitRight p hE),
    smul_apply, smul_eq_mul]
  let fR : ℝ → ℝ := fun t ↦ p + (1 - p) * t
  have h_eq_pre : (affineSplitRight p ⁻¹' E) ∩ B0 =
      (Subtype.val : unitInterval → ℝ) ⁻¹' (fR '' ((Subtype.val : unitInterval → ℝ) '' E)) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, B0, Set.mem_ofPred_eq,
      Subtype.exists]
    constructor
    · rintro ⟨hwE, hwp⟩
      refine ⟨(affineSplitRight p w : ℝ),
        ⟨(affineSplitRight p w : ℝ), (affineSplitRight p w).2, hwE, rfl⟩, ?_⟩
      rw [affineSplitRight_val_of_le hp1 hwp]
      dsimp only [fR]
      field_simp [h1p.ne']
      ring
    · rintro ⟨t, ⟨u, huI, huE, rfl⟩, hft⟩
      dsimp only [fR] at hft
      have hwp : p ≤ (w : ℝ) := by
        rw [← hft]
        linarith [mul_nonneg h1p.le huI.1]
      have hsplit : affineSplitRight p w = ⟨u, huI⟩ := by
        apply Subtype.ext
        rw [affineSplitRight_val_of_le hp1 hwp, ← hft]
        field_simp [h1p.ne']
        ring
      rw [← hsplit] at huE
      exact ⟨huE, hwp⟩
  rw [h_eq_pre, unitInterval.volume_apply, unitInterval.volume_apply]
  have himg_coe : (Subtype.val : unitInterval → ℝ) ''
      ((Subtype.val : unitInterval → ℝ) ⁻¹' (fR '' ((Subtype.val : unitInterval → ℝ) '' E))) =
      fR '' ((Subtype.val : unitInterval → ℝ) '' E) := by
    ext r
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨x, hx, ⟨t, ⟨u, huI, huE, rfl⟩, rfl⟩, rfl⟩
      exact ⟨u, ⟨u, huI, huE, rfl⟩, rfl⟩
    · rintro ⟨t, ⟨u, huI, huE, rfl⟩, rfl⟩
      have hmemI : fR u ∈ unitInterval := by
        refine ⟨by dsimp only [fR]; linarith [mul_nonneg h1p.le huI.1], ?_⟩
        dsimp only [fR]
        linarith [mul_le_of_le_one_right h1p.le huI.2]
      exact ⟨fR u, hmemI, ⟨u, ⟨u, huI, huE, rfl⟩, rfl⟩, rfl⟩
  rw [himg_coe]
  have hhom : fR '' ((Subtype.val : unitInterval → ℝ) '' E) =
      AffineMap.homothety (1 : ℝ) (1 - p) '' ((Subtype.val : unitInterval → ℝ) '' E) := by
    ext r
    simp only [Set.mem_image, fR, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨t, ht, ?_⟩ <;> ring
  rw [hhom, MeasureTheory.Measure.addHaar_image_homothety]
  simp [abs_of_pos h1p]

/-! ### Rate Region `rateRegion C lam` and General-Noise Law Invariance -/

/-- The opportunistic scheduling **network rate region** $\Gamma(C, \lambda)$ in $\mathbb{R}^m$:
the set of all expected decision vectors `∫ p, v p ∂(lam.prod volume)` achievable by
Bochner-integrable measurable policies `v : Ω_S × unitInterval → EuclideanSpace ℝ (Fin m)`
satisfying `v (s, w) ∈ C s` for all `(s, w) : Ω_S × unitInterval`, equivalently
`∫ ω, v (S ω, W ω) ∂P` on any probability space `(Ω, P)` carrying independent `S` (with
distribution `lam`) and `W` (uniform on `[0, 1]`). Written on the canonical product space
`(Ω_S × unitInterval, lam.prod volume)` when `lam` is a probability measure (and empty otherwise),
`mem_rateRegion_iff_exists_indepFun` establishes full equivalence with the
arbitrary-probability-space formulation across all universes. -/
def rateRegion {Ω_S : Type*} [MeasurableSpace Ω_S] {m : ℕ}
    (C : Ω_S → Set (EuclideanSpace ℝ (Fin m))) (lam : MeasureTheory.Measure Ω_S) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {y | MeasureTheory.IsProbabilityMeasure lam ∧
    ∃ v : Ω_S × unitInterval → EuclideanSpace ℝ (Fin m),
      Measurable v ∧ (∀ s w, v (s, w) ∈ C s) ∧
      MeasureTheory.Integrable v
        (lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) ∧
      y = ∫ p, v p ∂(lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval))}

/-- Definitional unfolding of `rateRegion`. -/
theorem rateRegion_def {Ω_S : Type*} [MeasurableSpace Ω_S] {m : ℕ}
    (C : Ω_S → Set (EuclideanSpace ℝ (Fin m))) (lam : MeasureTheory.Measure Ω_S) :
    rateRegion C lam =
      {y | MeasureTheory.IsProbabilityMeasure lam ∧
        ∃ v : Ω_S × unitInterval → EuclideanSpace ℝ (Fin m),
          Measurable v ∧ (∀ s w, v (s, w) ∈ C s) ∧
          MeasureTheory.Integrable v
            (lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) ∧
          y = ∫ p, v p ∂(lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval))} :=
  rfl

/-- Membership characterization for `rateRegion` on the canonical product space
`(Ω_S × unitInterval, lam.prod volume)`. -/
@[simp, grind =]
theorem mem_rateRegion_iff {Ω_S : Type*} [MeasurableSpace Ω_S] {m : ℕ}
    {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} {lam : MeasureTheory.Measure Ω_S}
    {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ rateRegion C lam ↔
      MeasureTheory.IsProbabilityMeasure lam ∧
        ∃ v : Ω_S × unitInterval → EuclideanSpace ℝ (Fin m),
          Measurable v ∧ (∀ s w, v (s, w) ∈ C s) ∧
          MeasureTheory.Integrable v
            (lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) ∧
          y = ∫ p, v p ∂(lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) :=
  Iff.rfl

/-- Under a bounded nonempty constraint `C`, any measurable policy `v` with `v (s, w) ∈ C s` is
automatically Bochner integrable and its expectation belongs to `rateRegion C lam`. -/
theorem mem_rateRegion_of_bounded {Ω_S : Type*} [MeasurableSpace Ω_S] {m : ℕ}
    {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} {lam : MeasureTheory.Measure Ω_S}
    [MeasureTheory.IsProbabilityMeasure lam] (hC_bdd : IsBoundedNonemptyConstraint C)
    {v : Ω_S × unitInterval → EuclideanSpace ℝ (Fin m)}
    (hv : Measurable v) (hvC : ∀ s w, v (s, w) ∈ C s) :
    (∫ p, v p ∂(lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval))) ∈
      rateRegion C lam :=
  ⟨inferInstance, v, hv, hvC, integrable_of_bounded_mem hC_bdd hv fun p ↦ hvC p.1 p.2, rfl⟩

/-- Characterization of `rateRegion C lam` in terms of any probability space `(Ω, P)` carrying
independent `S : Ω → Ω_S` (with distribution `lam`) and `W : Ω → unitInterval` (uniform on
`[0, 1]`). -/
theorem mem_rateRegion_iff_exists_indepFun.{u} {Ω_S : Type u} [MeasurableSpace Ω_S] {m : ℕ}
    {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} {lam : MeasureTheory.Measure Ω_S}
    {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ rateRegion C lam ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω),
        MeasureTheory.IsProbabilityMeasure P ∧
        ∃ (S : Ω → Ω_S) (W : Ω → unitInterval)
          (v : Ω_S × unitInterval → EuclideanSpace ℝ (Fin m)),
          Measurable S ∧ P.map S = lam ∧
          IsUniformUnitInterval W P ∧
          ProbabilityTheory.IndepFun S W P ∧
          Measurable v ∧ (∀ s w, v (s, w) ∈ C s) ∧
          MeasureTheory.Integrable (fun ω ↦ v (S ω, W ω)) P ∧
          y = ∫ ω, v (S ω, W ω) ∂P := by
  constructor
  · rintro ⟨hlam, v, hv, hvC, hv_int, rfl⟩
    let P : MeasureTheory.Measure (Ω_S × unitInterval) :=
      lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval)
    refine ⟨Ω_S × unitInterval, inferInstance, P, inferInstance, Prod.fst, Prod.snd, v,
      measurable_fst, ?_, ?_, ?_, hv, hvC, hv_int, rfl⟩
    · simp [P, MeasureTheory.Measure.map_fst_prod]
    · exact isUniformUnitInterval_iff.mpr
        ⟨measurable_snd, by simp [P, MeasureTheory.Measure.map_snd_prod]⟩
    · exact ProbabilityTheory.indepFun_prod (μ := lam)
        (ν := (MeasureTheory.volume : MeasureTheory.Measure unitInterval))
        measurable_id measurable_id
  · rintro ⟨Ω, _, P, hP, S, W, v, hS, hS_law, hW_unif, hSW_indep, hv, hvC, hv_int, rfl⟩
    have hlam : MeasureTheory.IsProbabilityMeasure lam := by
      rw [← hS_law]
      exact (MeasureTheory.Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr hP
    have hprod_law : P.map (fun ω ↦ (S ω, W ω)) =
        lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval) := by
      rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        hS.aemeasurable hW_unif.aemeasurable).mp hSW_indep, hS_law, hW_unif.map_eq]
    have hv_prod_int : MeasureTheory.Integrable v
        (lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) := by
      rw [← hprod_law]
      exact (MeasureTheory.integrable_map_measure hv.aestronglyMeasurable
        (hS.prodMk hW_unif.measurable).aemeasurable).mpr hv_int
    refine ⟨hlam, v, hv, hvC, hv_prod_int, ?_⟩
    exact (MeasureTheory.integral_map (hS.prodMk hW_unif.measurable).aemeasurable
      hv.aestronglyMeasurable).symm.trans (by rw [hprod_law])

/-- Equivalence of `rateRegion C lam` with the literal `Ω_S × ℝ` policy formulation:
`y ∈ rateRegion C lam` iff on some probability space `(Ω, P)` with independent `S` (law `lam`)
and `W` (uniform on `[0, 1]`), `y = ∫ ω, v (S ω, (W ω : ℝ)) ∂P` for a Bochner-integrable measurable
`v : Ω_S × ℝ → EuclideanSpace ℝ (Fin m)` satisfying `v (s, r) ∈ C s` for all `s` and `r : ℝ`. -/
theorem mem_rateRegion_iff_exists_real_policy.{u} {Ω_S : Type u} [MeasurableSpace Ω_S] {m : ℕ}
    {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} {lam : MeasureTheory.Measure Ω_S}
    {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ rateRegion C lam ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω),
        MeasureTheory.IsProbabilityMeasure P ∧
        ∃ (S : Ω → Ω_S) (W : Ω → unitInterval)
          (v : Ω_S × ℝ → EuclideanSpace ℝ (Fin m)),
          Measurable S ∧ P.map S = lam ∧
          IsUniformUnitInterval W P ∧
          ProbabilityTheory.IndepFun S W P ∧
          Measurable v ∧ (∀ s (r : ℝ), v (s, r) ∈ C s) ∧
          MeasureTheory.Integrable (fun ω ↦ v (S ω, (W ω : ℝ))) P ∧
          y = ∫ ω, v (S ω, (W ω : ℝ)) ∂P := by
  rw [mem_rateRegion_iff_exists_indepFun]
  constructor
  · rintro ⟨Ω, mΩ, P, hP, S, W, v, hS, hS_law, hW_unif, hSW, hv, hvC, hv_int, rfl⟩
    let clamp : ℝ → unitInterval := fun r ↦
      ⟨min (max r 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩
    have hclamp : Measurable clamp :=
      ((measurable_id.max measurable_const).min measurable_const).subtype_mk
    have hclamp_coe : ∀ w : unitInterval, clamp (w : ℝ) = w := fun w ↦ by
      apply Subtype.ext
      dsimp only [clamp]
      rw [max_eq_left w.2.1, min_eq_left w.2.2]
    refine ⟨Ω, mΩ, P, hP, S, W, fun p ↦ v (p.1, clamp p.2), hS, hS_law, hW_unif, hSW,
      hv.comp (measurable_fst.prodMk (hclamp.comp measurable_snd)),
      fun s r ↦ hvC s (clamp r), ?_, ?_⟩
    · simpa only [hclamp_coe] using hv_int
    · simp only [hclamp_coe]
  · rintro ⟨Ω, mΩ, P, hP, S, W, v, hS, hS_law, hW_unif, hSW, hv, hvC, hv_int, rfl⟩
    exact ⟨Ω, mΩ, P, hP, S, W, fun p ↦ v (p.1, (p.2 : ℝ)), hS, hS_law, hW_unif, hSW,
      hv.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)),
      fun s w ↦ hvC s (w : ℝ), hv_int, rfl⟩

/-- Universe-polymorphic membership witness into `rateRegion C lam` from any probability space
`(Ω, P)` carrying independent `S` (with law `lam`) and `W` (uniform on `[0, 1]`). -/
theorem mem_rateRegion_of_indepFun {Ω Ω_S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_S]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {m : ℕ}
    {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} {lam : MeasureTheory.Measure Ω_S}
    {S : Ω → Ω_S} {W : Ω → unitInterval}
    {v : Ω_S × unitInterval → EuclideanSpace ℝ (Fin m)}
    (hS : Measurable S) (hS_law : P.map S = lam)
    (hW : IsUniformUnitInterval W P) (hSW : ProbabilityTheory.IndepFun S W P)
    (hv : Measurable v) (hvC : ∀ s w, v (s, w) ∈ C s)
    (hv_int : MeasureTheory.Integrable (fun ω ↦ v (S ω, W ω)) P) :
    (∫ ω, v (S ω, W ω) ∂P) ∈ rateRegion C lam := by
  have hlam : MeasureTheory.IsProbabilityMeasure lam := by
    rw [← hS_law]
    exact (MeasureTheory.Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have hprod_law : P.map (fun ω ↦ (S ω, W ω)) =
      lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval) := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hS.aemeasurable hW.aemeasurable).mp hSW, hS_law, hW.map_eq]
  have hv_prod_int : MeasureTheory.Integrable v
      (lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) := by
    rw [← hprod_law]
    exact (MeasureTheory.integrable_map_measure hv.aestronglyMeasurable
      (hS.prodMk hW.measurable).aemeasurable).mpr hv_int
  refine ⟨hlam, v, hv, hvC, hv_prod_int, ?_⟩
  exact (MeasureTheory.integral_map (hS.prodMk hW.measurable).aemeasurable
    hv.aestronglyMeasurable).symm.trans (by rw [hprod_law])

/-- Universe-polymorphic membership witness into `rateRegion C lam` from any probability space
`(Ω, P)` carrying independent `S` (with law `lam`) and `W` (uniform on `[0, 1]`) under a bounded
nonempty constraint `C`. -/
theorem mem_rateRegion_of_indepFun_of_bounded {Ω Ω_S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω_S]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {m : ℕ}
    {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} {lam : MeasureTheory.Measure Ω_S}
    {S : Ω → Ω_S} {W : Ω → unitInterval}
    {v : Ω_S × unitInterval → EuclideanSpace ℝ (Fin m)}
    (hC_bdd : IsBoundedNonemptyConstraint C)
    (hS : Measurable S) (hS_law : P.map S = lam)
    (hW : IsUniformUnitInterval W P) (hSW : ProbabilityTheory.IndepFun S W P)
    (hv : Measurable v) (hvC : ∀ s w, v (s, w) ∈ C s) :
    (∫ ω, v (S ω, W ω) ∂P) ∈ rateRegion C lam :=
  mem_rateRegion_of_indepFun hS hS_law hW hSW hv hvC
    (integrable_of_bounded_mem hC_bdd (hv.comp (hS.prodMk hW.measurable)) fun ω ↦ hvC (S ω) (W ω))

/-- Law-invariance of `rateRegion C lam` under **arbitrary** independent randomizations: if
`U` takes values in any standard Borel space `Ω_U` and is independent of `S` (`P.map S = lam`),
and `v : Ω_S × Ω_U → EuclideanSpace ℝ (Fin m)` is measurable with `v (s, u) ∈ C s` and
`(fun ω ↦ v (S ω, U ω))` is `P`-integrable, then `∫ ω, v (S ω, U ω) ∂P ∈ rateRegion C lam`. -/
theorem mem_rateRegion_of_indepFun_general {Ω Ω_S Ω_U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω_S] [MeasurableSpace Ω_U] [StandardBorelSpace Ω_U]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {m : ℕ}
    {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} {lam : MeasureTheory.Measure Ω_S}
    {S : Ω → Ω_S} {U : Ω → Ω_U}
    {v : Ω_S × Ω_U → EuclideanSpace ℝ (Fin m)}
    (hS : Measurable S) (hS_law : P.map S = lam)
    (hU : Measurable U) (hSU : ProbabilityTheory.IndepFun S U P)
    (hv : Measurable v) (hvC : ∀ s u, v (s, u) ∈ C s)
    (hv_int : MeasureTheory.Integrable (fun ω ↦ v (S ω, U ω)) P) :
    (∫ ω, v (S ω, U ω) ∂P) ∈ rateRegion C lam := by
  let νU : MeasureTheory.Measure Ω_U := P.map U
  have _ : MeasureTheory.IsProbabilityMeasure νU :=
    (MeasureTheory.Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  obtain ⟨fU, hfU⟩ := MeasureTheory.Measure.exists_measurePreserving_from_unitInterval νU
  let v' : Ω_S × unitInterval → EuclideanSpace ℝ (Fin m) := fun p ↦ v (p.1, fU p.2)
  have hv' : Measurable v' := hv.comp (measurable_fst.prodMk (hfU.measurable.comp measurable_snd))
  have hv'C : ∀ s w, v' (s, w) ∈ C s := fun s w ↦ hvC s (fU w)
  have hlam : MeasureTheory.IsProbabilityMeasure lam := by
    rw [← hS_law]
    exact (MeasureTheory.Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  let μI : MeasureTheory.Measure unitInterval := MeasureTheory.volume
  have hprod_map : (lam.prod μI).map (Prod.map id fU) = lam.prod νU := by
    rw [← MeasureTheory.Measure.map_prod_map lam μI measurable_id hfU.measurable,
      MeasureTheory.Measure.map_id, hfU.map_eq]
  have hSU_prod : P.map (fun ω ↦ (S ω, U ω)) = lam.prod νU := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hS.aemeasurable hU.aemeasurable).mp hSU, hS_law]
  have hv_map_int : MeasureTheory.Integrable v ((lam.prod μI).map (Prod.map id fU)) := by
    rw [hprod_map, ← hSU_prod]
    exact (MeasureTheory.integrable_map_measure hv.aestronglyMeasurable
      (hS.prodMk hU).aemeasurable).mpr hv_int
  have hv'_int : MeasureTheory.Integrable v' (lam.prod μI) :=
    (MeasureTheory.integrable_map_measure hv.aestronglyMeasurable
      (measurable_id.prodMap hfU.measurable).aemeasurable).mp hv_map_int
  refine ⟨hlam, v', hv', hv'C, hv'_int, ?_⟩
  calc ∫ ω, v (S ω, U ω) ∂P
      = ∫ z, v z ∂(P.map fun ω ↦ (S ω, U ω)) :=
        (MeasureTheory.integral_map (hS.prodMk hU).aemeasurable hv.aestronglyMeasurable).symm
    _ = ∫ z, v z ∂(lam.prod νU) := by rw [hSU_prod]
    _ = ∫ z, v z ∂((lam.prod μI).map (Prod.map id fU)) := by rw [hprod_map]
    _ = ∫ p, v' p ∂(lam.prod μI) :=
        MeasureTheory.integral_map (measurable_id.prodMap hfU.measurable).aemeasurable
          hv.aestronglyMeasurable

/-- Law-invariance of `rateRegion C lam` under arbitrary independent standard-Borel randomizations
when `C` is a bounded nonempty constraint. -/
theorem mem_rateRegion_of_indepFun_general_of_bounded {Ω Ω_S Ω_U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω_S] [MeasurableSpace Ω_U] [StandardBorelSpace Ω_U]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {m : ℕ}
    {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} {lam : MeasureTheory.Measure Ω_S}
    {S : Ω → Ω_S} {U : Ω → Ω_U}
    {v : Ω_S × Ω_U → EuclideanSpace ℝ (Fin m)}
    (hC_bdd : IsBoundedNonemptyConstraint C)
    (hS : Measurable S) (hS_law : P.map S = lam)
    (hU : Measurable U) (hSU : ProbabilityTheory.IndepFun S U P)
    (hv : Measurable v) (hvC : ∀ s u, v (s, u) ∈ C s) :
    (∫ ω, v (S ω, U ω) ∂P) ∈ rateRegion C lam :=
  mem_rateRegion_of_indepFun_general hS hS_law hU hSU hv hvC
    (integrable_of_bounded_mem hC_bdd (hv.comp (hS.prodMk hU)) fun ω ↦ hvC (S ω) (U ω))

/-- Full equivalence of `rateRegion C lam` with the general-randomization definition allowing `U` in
any standard Borel space `Ω_U`. -/
theorem mem_rateRegion_iff_exists_indepFun_general.{u} {Ω_S : Type u} [MeasurableSpace Ω_S]
    {m : ℕ} {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} {lam : MeasureTheory.Measure Ω_S}
    {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ rateRegion C lam ↔
      ∃ (Ω Ω_U : Type u) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω_U)
        (_ : StandardBorelSpace Ω_U) (P : MeasureTheory.Measure Ω),
        MeasureTheory.IsProbabilityMeasure P ∧
        ∃ (S : Ω → Ω_S) (U : Ω → Ω_U)
          (v : Ω_S × Ω_U → EuclideanSpace ℝ (Fin m)),
          Measurable S ∧ P.map S = lam ∧
          Measurable U ∧ ProbabilityTheory.IndepFun S U P ∧
          Measurable v ∧ (∀ s u, v (s, u) ∈ C s) ∧
          MeasureTheory.Integrable (fun ω ↦ v (S ω, U ω)) P ∧
          y = ∫ ω, v (S ω, U ω) ∂P := by
  constructor
  · intro hy
    obtain ⟨Ω, mΩ, P, hP, S, W, v, hS, hS_law, hW_unif, hSW, hv, hvC, hv_int, rfl⟩ :=
      mem_rateRegion_iff_exists_indepFun.mp hy
    exact ⟨Ω, ULift unitInterval, mΩ, inferInstance, inferInstance, P, hP, S,
      fun ω ↦ ULift.up (W ω), fun p ↦ v (p.1, p.2.down), hS, hS_law,
      measurable_up.comp hW_unif.measurable, hSW.comp measurable_id measurable_up,
      hv.comp (measurable_fst.prodMk (measurable_down.comp measurable_snd)),
      fun s u ↦ hvC s u.down, hv_int, rfl⟩
  · rintro ⟨Ω, Ω_U, _, _, _, P, _, S, U, v, hS, hS_law, hU, hSU, hv, hvC, hv_int, rfl⟩
    exact mem_rateRegion_of_indepFun_general hS hS_law hU hSU hv hvC hv_int

/-! ### Geometry of `rateRegion` and `closure (rateRegion)` -/

/-- Nonemptiness of `rateRegion C lam` when `HasMeasurableChoice C`,
`IsBoundedNonemptyConstraint C`, and `lam` is a probability measure. -/
theorem rateRegion_nonempty {Ω_S : Type*} [MeasurableSpace Ω_S] {m : ℕ}
    {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} {lam : MeasureTheory.Measure Ω_S}
    [MeasureTheory.IsProbabilityMeasure lam] (hC_choice : HasMeasurableChoice C)
    (hC_bdd : IsBoundedNonemptyConstraint C) :
    (rateRegion C lam).Nonempty := by
  obtain ⟨v₀, hv₀_meas, hv₀_mem⟩ := hasMeasurableChoice_iff.mp hC_choice
  exact ⟨_, mem_rateRegion_of_bounded hC_bdd (hv₀_meas.comp measurable_fst) fun s _ ↦ hv₀_mem s⟩

/-- Boundedness of `rateRegion C lam` when `C` is uniformly bounded. -/
theorem rateRegion_isBounded {Ω_S : Type*} [MeasurableSpace Ω_S] {m : ℕ}
    {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} (hC : IsBoundedNonemptyConstraint C)
    (lam : MeasureTheory.Measure Ω_S) :
    Bornology.IsBounded (rateRegion C lam) := by
  obtain ⟨M, -, hM⟩ := hC.exists_norm_le
  refine Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m)) |>.mpr ⟨M, ?_⟩
  rintro y ⟨hlam, v, -, hvC, -, rfl⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  let P : MeasureTheory.Measure (Ω_S × unitInterval) :=
    lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval)
  have _ : MeasureTheory.IsProbabilityMeasure P := inferInstance
  have hnorm : ∀ p : Ω_S × unitInterval, ‖v p‖ ≤ M := fun p ↦ hM p.1 (v p) (hvC p.1 p.2)
  calc ‖∫ p, v p ∂P‖
      ≤ ∫ p, ‖v p‖ ∂P := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Ω_S × unitInterval, M ∂P := by
        refine MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (MeasureTheory.integrable_const M) (Filter.Eventually.of_forall hnorm)
    _ = M := by simp [MeasureTheory.integral_const]

private theorem integral_indicator_affineSplitLeft {Ω_S : Type*} [MeasurableSpace Ω_S] {m : ℕ}
    {lam : MeasureTheory.Measure Ω_S}
    {v₁ : Ω_S × unitInterval → EuclideanSpace ℝ (Fin m)} (hv₁ : Measurable v₁)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∫ p, ((Prod.snd ⁻¹' {w : unitInterval | (w : ℝ) ≤ a}).indicator
      (fun p : Ω_S × unitInterval ↦ v₁ (p.1, affineSplitLeft a p.2))) p
        ∂(lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) =
      a • ∫ p, v₁ p ∂(lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) := by
  let μI : MeasureTheory.Measure unitInterval := MeasureTheory.volume
  let P : MeasureTheory.Measure (Ω_S × unitInterval) := lam.prod μI
  let A : Set unitInterval := {w : unitInterval | (w : ℝ) ≤ a}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_subtype_coe measurable_const
  have hmap₁ : (P.restrict (Prod.snd ⁻¹' A)).map
      (fun p : Ω_S × unitInterval ↦ (p.1, affineSplitLeft a p.2)) = ENNReal.ofReal a • P := by
    have hres : P.restrict (Prod.snd ⁻¹' A) = lam.prod (μI.restrict A) := by
      ext E hE
      rw [MeasureTheory.Measure.restrict_apply hE,
        MeasureTheory.Measure.prod_apply (hE.inter (hA_meas.preimage measurable_snd)),
        MeasureTheory.Measure.prod_apply hE]
      congr 1
      ext s
      rw [MeasureTheory.Measure.restrict_apply (measurable_prodMk_left hE)]
      rfl
    have hpmap : (lam.prod (μI.restrict A)).map (Prod.map id (affineSplitLeft a)) =
        lam.prod ((μI.restrict A).map (affineSplitLeft a)) := by
      rw [← MeasureTheory.Measure.map_prod_map lam (μI.restrict A) measurable_id
        (measurable_affineSplitLeft a), MeasureTheory.Measure.map_id]
    rw [hres]
    change ((lam.prod (μI.restrict A)).map (Prod.map id (affineSplitLeft a))) =
      ENNReal.ofReal a • (lam.prod μI)
    rw [hpmap, restrict_Iic_map_affineSplitLeft ha0 ha1, MeasureTheory.Measure.prod_smul_right]
  calc ∫ p, ((Prod.snd ⁻¹' A).indicator
        (fun p : Ω_S × unitInterval ↦ v₁ (p.1, affineSplitLeft a p.2))) p ∂P
      = ∫ p in Prod.snd ⁻¹' A, v₁ (p.1, affineSplitLeft a p.2) ∂P :=
        MeasureTheory.integral_indicator (hA_meas.preimage measurable_snd)
    _ = ∫ p, v₁ p ∂((P.restrict (Prod.snd ⁻¹' A)).map
          (fun p : Ω_S × unitInterval ↦ (p.1, affineSplitLeft a p.2))) := by
        refine (MeasureTheory.integral_map ?_ hv₁.aestronglyMeasurable).symm
        exact (measurable_fst.prodMk
          ((measurable_affineSplitLeft a).comp measurable_snd)).aemeasurable
    _ = ∫ p, v₁ p ∂(ENNReal.ofReal a • P) := by rw [hmap₁]
    _ = a • ∫ p, v₁ p ∂P := by
        rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal ha0.le]

private theorem integral_indicator_affineSplitRight {Ω_S : Type*} [MeasurableSpace Ω_S] {m : ℕ}
    {lam : MeasureTheory.Measure Ω_S}
    {v₂ : Ω_S × unitInterval → EuclideanSpace ℝ (Fin m)} (hv₂ : Measurable v₂)
    {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hab : a + b = 1) :
    ∫ p, ((Prod.snd ⁻¹' {w : unitInterval | (w : ℝ) ≤ a} : Set (Ω_S × unitInterval))ᶜ.indicator
      (fun p : Ω_S × unitInterval ↦ v₂ (p.1, affineSplitRight a p.2))) p
        ∂(lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) =
      b • ∫ p, v₂ p ∂(lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) := by
  have ha1 : a < 1 := by linarith
  have h1a : 1 - a = b := by linarith
  let μI : MeasureTheory.Measure unitInterval := MeasureTheory.volume
  let P : MeasureTheory.Measure (Ω_S × unitInterval) := lam.prod μI
  let A : Set unitInterval := {w : unitInterval | (w : ℝ) ≤ a}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_subtype_coe measurable_const
  have hcompl : (Prod.snd ⁻¹' A : Set (Ω_S × unitInterval))ᶜ =
      Prod.snd ⁻¹' {w : unitInterval | a < (w : ℝ)} := by
    ext p
    simp [A]
  have hmap₂ : (P.restrict (Prod.snd ⁻¹' A : Set (Ω_S × unitInterval))ᶜ).map
      (fun p : Ω_S × unitInterval ↦ (p.1, affineSplitRight a p.2)) =
      ENNReal.ofReal (1 - a) • P := by
    let B : Set unitInterval := {w : unitInterval | a < (w : ℝ)}
    have hB_meas : MeasurableSet B := measurableSet_lt measurable_const measurable_subtype_coe
    have hres : P.restrict (Prod.snd ⁻¹' A : Set (Ω_S × unitInterval))ᶜ =
        lam.prod (μI.restrict B) := by
      rw [hcompl]
      ext E hE
      rw [MeasureTheory.Measure.restrict_apply hE,
        MeasureTheory.Measure.prod_apply (hE.inter (hB_meas.preimage measurable_snd)),
        MeasureTheory.Measure.prod_apply hE]
      congr 1
      ext s
      rw [MeasureTheory.Measure.restrict_apply (measurable_prodMk_left hE)]
      rfl
    have hpmap : (lam.prod (μI.restrict B)).map (Prod.map id (affineSplitRight a)) =
        lam.prod ((μI.restrict B).map (affineSplitRight a)) := by
      rw [← MeasureTheory.Measure.map_prod_map lam (μI.restrict B) measurable_id
        (measurable_affineSplitRight a), MeasureTheory.Measure.map_id]
    rw [hres]
    change ((lam.prod (μI.restrict B)).map (Prod.map id (affineSplitRight a))) =
      ENNReal.ofReal (1 - a) • (lam.prod μI)
    rw [hpmap, restrict_Ioi_map_affineSplitRight ha0 ha1, MeasureTheory.Measure.prod_smul_right]
  calc ∫ p, ((Prod.snd ⁻¹' A : Set (Ω_S × unitInterval))ᶜ.indicator
        (fun p : Ω_S × unitInterval ↦ v₂ (p.1, affineSplitRight a p.2))) p ∂P
      = ∫ p in (Prod.snd ⁻¹' A : Set (Ω_S × unitInterval))ᶜ,
          v₂ (p.1, affineSplitRight a p.2) ∂P :=
        MeasureTheory.integral_indicator (hA_meas.preimage measurable_snd).compl
    _ = ∫ p, v₂ p ∂((P.restrict (Prod.snd ⁻¹' A : Set (Ω_S × unitInterval))ᶜ).map
          (fun p : Ω_S × unitInterval ↦ (p.1, affineSplitRight a p.2))) := by
        refine (MeasureTheory.integral_map ?_ hv₂.aestronglyMeasurable).symm
        exact (measurable_fst.prodMk
          ((measurable_affineSplitRight a).comp measurable_snd)).aemeasurable
    _ = ∫ p, v₂ p ∂(ENNReal.ofReal (1 - a) • P) := by rw [hmap₂]
    _ = b • ∫ p, v₂ p ∂P := by
        rw [MeasureTheory.integral_smul_measure, h1a, ENNReal.toReal_ofReal hb0.le]

/-- Convexity of `rateRegion C lam`: given `x₁, x₂ ∈ rateRegion C lam` and `p ∈ [0, 1]`, the
convex combination `p • x₁ + (1 - p) • x₂` belongs to `rateRegion C lam`, realized by partitioning
the uniform variable `W` on `[0, p]` vs `(p, 1]`. -/
theorem rateRegion_convex {Ω_S : Type*} [MeasurableSpace Ω_S] {m : ℕ}
    {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} (hC : IsBoundedNonemptyConstraint C)
    (lam : MeasureTheory.Measure Ω_S) :
    Convex ℝ (rateRegion C lam) := by
  classical
  rw [convex_iff_forall_pos]
  rintro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have ha1 : a < 1 := by linarith
  rcases hx₁ with ⟨hlam, v₁, hv₁, hv₁C, -, rfl⟩
  rcases hx₂ with ⟨-, v₂, hv₂, hv₂C, -, rfl⟩
  let μI : MeasureTheory.Measure unitInterval := MeasureTheory.volume
  let P : MeasureTheory.Measure (Ω_S × unitInterval) := lam.prod μI
  have _ : MeasureTheory.IsProbabilityMeasure P := inferInstance
  let A : Set unitInterval := {w : unitInterval | (w : ℝ) ≤ a}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_subtype_coe measurable_const
  let v : Ω_S × unitInterval → EuclideanSpace ℝ (Fin m) := fun p ↦
    if p.2 ∈ A then v₁ (p.1, affineSplitLeft a p.2)
    else v₂ (p.1, affineSplitRight a p.2)
  have hv_meas : Measurable v := by
    change Measurable ((Prod.snd ⁻¹' A).piecewise
      (fun p : Ω_S × unitInterval ↦ v₁ (p.1, affineSplitLeft a p.2))
      (fun p : Ω_S × unitInterval ↦ v₂ (p.1, affineSplitRight a p.2)))
    exact Measurable.piecewise (hA_meas.preimage measurable_snd)
      (hv₁.comp (measurable_fst.prodMk ((measurable_affineSplitLeft a).comp measurable_snd)))
      (hv₂.comp (measurable_fst.prodMk ((measurable_affineSplitRight a).comp measurable_snd)))
  have hvC : ∀ s w, v (s, w) ∈ C s := fun s w ↦ by
    dsimp only [v]
    split_ifs
    · exact hv₁C s _
    · exact hv₂C s _
  have hv_int : MeasureTheory.Integrable v P :=
    integrable_of_bounded_mem hC hv_meas fun p ↦ hvC p.1 p.2
  let f₁ : Ω_S × unitInterval → EuclideanSpace ℝ (Fin m) :=
    (Prod.snd ⁻¹' A).indicator (fun p ↦ v₁ (p.1, affineSplitLeft a p.2))
  let f₂ : Ω_S × unitInterval → EuclideanSpace ℝ (Fin m) :=
    (Prod.snd ⁻¹' A)ᶜ.indicator (fun p ↦ v₂ (p.1, affineSplitRight a p.2))
  have hf₁_eq : f₁ = (Prod.snd ⁻¹' A).indicator v := by
    ext p i
    by_cases hp : p.2 ∈ A
    · have hp' : p ∈ Prod.snd ⁻¹' A := hp
      simp [f₁, v, hp, hp']
    · have hp' : p ∉ Prod.snd ⁻¹' A := hp
      simp [f₁, v, hp']
  have hf₂_eq : f₂ = (Prod.snd ⁻¹' A)ᶜ.indicator v := by
    ext p i
    by_cases hp : p.2 ∈ A
    · have hp' : p ∈ Prod.snd ⁻¹' A := hp
      simp [f₂, v, hp']
    · have hp' : p ∉ Prod.snd ⁻¹' A := hp
      simp [f₂, v, hp, hp']
  have hv_split : v = fun p ↦ f₁ p + f₂ p := by
    ext p i
    by_cases hp : p.2 ∈ A
    · have hp' : p ∈ Prod.snd ⁻¹' A := hp
      simp [v, f₁, f₂, hp, hp']
    · have hp' : p ∉ Prod.snd ⁻¹' A := hp
      simp [v, f₁, f₂, hp, hp']
  have hf₁_int : MeasureTheory.Integrable f₁ P :=
    hf₁_eq ▸ hv_int.indicator (hA_meas.preimage measurable_snd)
  have hf₂_int : MeasureTheory.Integrable f₂ P :=
    hf₂_eq ▸ hv_int.indicator (hA_meas.preimage measurable_snd).compl
  refine ⟨hlam, v, hv_meas, hvC, hv_int, ?_⟩
  rw [hv_split, MeasureTheory.integral_add hf₁_int hf₂_int,
    integral_indicator_affineSplitLeft hv₁ ha ha1,
    integral_indicator_affineSplitRight hv₂ ha hb hab]

/-- Nonemptiness of `closure (rateRegion C lam)` when `HasMeasurableChoice C`,
`IsBoundedNonemptyConstraint C`, and `lam` is a probability measure. -/
theorem closure_rateRegion_nonempty {Ω_S : Type*} [MeasurableSpace Ω_S] {m : ℕ}
    {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} {lam : MeasureTheory.Measure Ω_S}
    [MeasureTheory.IsProbabilityMeasure lam] (hC_choice : HasMeasurableChoice C)
    (hC_bdd : IsBoundedNonemptyConstraint C) :
    (closure (rateRegion C lam)).Nonempty :=
  (rateRegion_nonempty hC_choice hC_bdd).closure

/-- Compactness of `closure (rateRegion C lam)` in `EuclideanSpace ℝ (Fin m)`. -/
theorem closure_rateRegion_isCompact {Ω_S : Type*} [MeasurableSpace Ω_S] {m : ℕ}
    {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} (hC : IsBoundedNonemptyConstraint C)
    (lam : MeasureTheory.Measure Ω_S) :
    IsCompact (closure (rateRegion C lam)) :=
  (rateRegion_isBounded hC lam).isCompact_closure

/-- Convexity of `closure (rateRegion C lam)`. -/
theorem closure_rateRegion_convex {Ω_S : Type*} [MeasurableSpace Ω_S] {m : ℕ}
    {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} (hC : IsBoundedNonemptyConstraint C)
    (lam : MeasureTheory.Measure Ω_S) :
    Convex ℝ (closure (rateRegion C lam)) :=
  (rateRegion_convex hC lam).closure

/-- Constructibility of the closed convex compact set `closure (rateRegion C lam)` in
`EuclideanSpace ℝ (Fin m)`: there exist sequences `a : ℕ → EuclideanSpace ℝ (Fin m)` and
`b : ℕ → ℝ` such that `⋂ n, {x | ⟪a n, x⟫_ℝ ≤ b n} = closure (rateRegion C lam)`. -/
theorem exists_countable_halfSpaces_eq_closure_rateRegion
    {Ω_S : Type*} [MeasurableSpace Ω_S] {m : ℕ}
    {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))} (hC : IsBoundedNonemptyConstraint C)
    (lam : MeasureTheory.Measure Ω_S) :
    ∃ (a : ℕ → EuclideanSpace ℝ (Fin m)) (b : ℕ → ℝ),
      (⋂ n : ℕ, {x : EuclideanSpace ℝ (Fin m) | ⟪a n, x⟫_ℝ ≤ b n}) =
        closure (rateRegion C lam) := by
  obtain ⟨l, b, hl⟩ :=
    RCLike.iInter_countable_halfSpaces_eq (𝕜 := ℝ)
      (closure_rateRegion_convex hC lam) isClosed_closure
  refine ⟨fun n ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (l n), b, ?_⟩
  simpa only [RCLike.re_to_real, InnerProductSpace.toDual_symm_apply] using hl

/-! ### Probability-Space Product Extension with an Independent Uniform Variable -/

/-- Product-space extension adjoining an independent uniform random variable: given any probability
space `(Ω, P)`, on the extended product space `(Ω × unitInterval, P.prod volume)`, the lifted maps
`S' (ω, t) = S ω` and `X' (ω, t) = X ω` preserve joint and marginal laws while `U (ω, t) = t` is
`U[0, 1]` and independent of `(S', X')`. -/
theorem exists_prod_unitInterval_extension {Ω Ω_S Ω_X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    {S : ℕ → Ω → Ω_S} {X : ℕ → Ω → Ω_X}
    (hS : ∀ k, Measurable (S k)) (hX : ∀ k, Measurable (X k)) :
    let P' : MeasureTheory.Measure (Ω × unitInterval) := P.prod MeasureTheory.volume
    let S' : ℕ → Ω × unitInterval → Ω_S := fun k p ↦ S k p.1
    let X' : ℕ → Ω × unitInterval → Ω_X := fun k p ↦ X k p.1
    let U : Ω × unitInterval → unitInterval := Prod.snd
    MeasureTheory.IsProbabilityMeasure P' ∧
    (∀ k, Measurable (S' k)) ∧
    (∀ k, Measurable (X' k)) ∧
    IsUniformUnitInterval U P' ∧
    ProbabilityTheory.IndepFun U (fun p k ↦ (S' k p, X' k p)) P' ∧
    (P'.map (fun p k ↦ (S' k p, X' k p)) = P.map (fun ω k ↦ (S k ω, X k ω))) ∧
    (∀ k, P'.map (S' k) = P.map (S k)) := by
  let μI : MeasureTheory.Measure unitInterval := MeasureTheory.volume
  let P' : MeasureTheory.Measure (Ω × unitInterval) := P.prod μI
  let S' : ℕ → Ω × unitInterval → Ω_S := fun k p ↦ S k p.1
  let X' : ℕ → Ω × unitInterval → Ω_X := fun k p ↦ X k p.1
  let U : Ω × unitInterval → unitInterval := Prod.snd
  have hS' : ∀ k, Measurable (S' k) := fun k ↦ (hS k).comp measurable_fst
  have hX' : ∀ k, Measurable (X' k) := fun k ↦ (hX k).comp measurable_fst
  have hU : IsUniformUnitInterval U P' :=
    isUniformUnitInterval_iff.mpr ⟨measurable_snd, by simp [P', U, μI]⟩
  have hpair_prod : ProbabilityTheory.IndepFun Prod.snd Prod.fst P' :=
    (ProbabilityTheory.indepFun_prod (μ := P) (ν := μI) measurable_id measurable_id).symm
  let φ : Ω → (ℕ → Ω_S × Ω_X) := fun ω k ↦ (S k ω, X k ω)
  have hφ : Measurable φ := Measurable.of_eval fun k ↦ (hS k).prodMk (hX k)
  have hU_indep : ProbabilityTheory.IndepFun U (fun p k ↦ (S' k p, X' k p)) P' :=
    hpair_prod.comp measurable_id hφ
  have hmap_joint : P'.map (fun p k ↦ (S' k p, X' k p)) = P.map (fun ω k ↦ (S k ω, X k ω)) := by
    have hcomp : (fun p : Ω × unitInterval ↦ fun k ↦ (S' k p, X' k p)) = φ ∘ Prod.fst := rfl
    rw [hcomp, ← MeasureTheory.Measure.map_map hφ measurable_fst,
      MeasureTheory.Measure.map_fst_prod]
    simp [μI, φ]
  have hmap_S : ∀ k, P'.map (S' k) = P.map (S k) := fun k ↦ by
    have hcomp : S' k = S k ∘ Prod.fst := rfl
    rw [hcomp, ← MeasureTheory.Measure.map_map (hS k) measurable_fst,
      MeasureTheory.Measure.map_fst_prod]
    simp [μI]
  exact ⟨inferInstance, hS', hX', hU, hU_indep, hmap_joint, hmap_S⟩

end Papers.arxiv_2207_02345
