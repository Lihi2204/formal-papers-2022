module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Skala, "Algorithm for Finding an
   Exact Maximum Distance in E2 with Oexp(N) Complexity: Analysis and Experimental Results",
   arXiv:2209.01543, https://arxiv.org/abs/2209.01543, DOI: https://doi.org/10.1063/1.4826047.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2209_01543.Algorithm
public import Papers.arxiv_2209_01543.Defs

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Uniform Product Measure and Measurability of Algorithm 2

This module defines the uniform probability measure on an axis-aligned rectangle
`[0, a] × [0, b] ⊂ ℝ²` (`a, b > 0`), its `N`-fold i.i.d. product measure on
`Fin N → EuclideanSpace ℝ (Fin 2)`, and proves Borel measurability and Bochner integrability of
Algorithm 2's surviving point sets and distance-evaluation counts (`arXiv:2209.01543`,
Sections 4 and 5).

## Main definitions

- `Papers.arxiv_2209_01543.rectBox`: the closed rectangle `[0, a] × [0, b] ⊂ ℝ²`.
- `Papers.arxiv_2209_01543.rectUniformMeasure`: normalized uniform probability measure on
  `rectBox a b`.
- `Papers.arxiv_2209_01543.rectUniformPi`: `N`-fold i.i.d. product measure on
  `Fin N → EuclideanSpace ℝ (Fin 2)`.

## Main results

- `Papers.arxiv_2209_01543.volume_rectBox`,
  `Papers.arxiv_2209_01543.isProbabilityMeasure_rectUniformMeasure`, and
  `Papers.arxiv_2209_01543.isProbabilityMeasure_rectUniformPi`.
- `Papers.arxiv_2209_01543.rectUniformPi_apply_eq_lintegral_split`: Tonelli disintegration of
  `rectUniformPi` across an index bipartition (via `TauCeti.MeasureTheory.Constructions.Pi`).
- `Papers.arxiv_2209_01543.measurable_fastMaxDistComparisons` and
  `Papers.arxiv_2209_01543.integrable_fastMaxDistComparisons`.
-/

namespace Papers.arxiv_2209_01543

public section

open scoped ENNReal

/-! ### Uniform Probability Measure on `[0, a] × [0, b]` and `N`-Fold Product Measure -/

/-- The closed rectangle `[0, a] × [0, b]` in `EuclideanSpace ℝ (Fin 2)`. -/
public def rectBox (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc 0 a ∧ p 1 ∈ Set.Icc 0 b}

public lemma mem_rectBox_iff {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rectBox a b ↔ (0 ≤ p 0 ∧ p 0 ≤ a) ∧ (0 ≤ p 1 ∧ p 1 ≤ b) := by
  rfl

public lemma measurableSet_rectBox (a b : ℝ) : MeasurableSet (rectBox a b) := by
  have h0 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  exact (measurableSet_Icc.preimage h0).inter (measurableSet_Icc.preimage h1)

/-- Normalized uniform probability measure on `[0, a] × [0, b] ⊂ ℝ²`. -/
public noncomputable def rectUniformMeasure (a b : ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)) :=
  (ENNReal.ofReal (a * b))⁻¹ • MeasureTheory.volume.restrict (rectBox a b)

/-- `N`-fold i.i.d. uniform product measure on `Fin N → EuclideanSpace ℝ (Fin 2)`. -/
public noncomputable def rectUniformPi (a b : ℝ) (N : ℕ) :
    MeasureTheory.Measure (Fin N → EuclideanSpace ℝ (Fin 2)) :=
  MeasureTheory.Measure.pi fun _ : Fin N ↦ rectUniformMeasure a b

private def e2ToProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_e2ToProd :
    MeasureTheory.MeasurePreserving e2ToProd MeasureTheory.volume
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- Lebesgue measure of a closed axis-aligned rectangle `[x₁, x₂] × [y₁, y₂]` in `ℝ²`. -/
public lemma volume_axisBox {x₁ x₂ y₁ y₂ : ℝ} :
    MeasureTheory.volume
      ({p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc x₁ x₂ ∧ p 1 ∈ Set.Icc y₁ y₂}) =
      ENNReal.ofReal (x₂ - x₁) * ENNReal.ofReal (y₂ - y₁) := by
  have hpre :
      ({p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc x₁ x₂ ∧ p 1 ∈ Set.Icc y₁ y₂}) =
        e2ToProd ⁻¹' (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) := by
    ext p
    rfl
  rw [hpre,
    measurePreserving_e2ToProd.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

public lemma volume_rectBox {a b : ℝ} (ha : 0 ≤ a) :
    MeasureTheory.volume (rectBox a b) = ENNReal.ofReal (a * b) := by
  change MeasureTheory.volume
    ({p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc 0 a ∧ p 1 ∈ Set.Icc 0 b}) = _
  rw [volume_axisBox, sub_zero, sub_zero, ENNReal.ofReal_mul ha]

/-- For `a > 0, b > 0`, `rectUniformMeasure a b` is a probability measure on `ℝ²`. -/
public theorem isProbabilityMeasure_rectUniformMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MeasureTheory.IsProbabilityMeasure (rectUniformMeasure a b) := by
  refine ⟨?_⟩
  unfold rectUniformMeasure
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    MeasureTheory.Measure.restrict_apply_univ, volume_rectBox (le_of_lt ha)]
  have hpos : ENNReal.ofReal (a * b) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith [mul_pos ha hb]
  exact ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top

/-- For `a > 0, b > 0`, `rectUniformPi a b N` is a probability measure. -/
public theorem isProbabilityMeasure_rectUniformPi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    MeasureTheory.IsProbabilityMeasure (rectUniformPi a b N) := by
  have : MeasureTheory.IsProbabilityMeasure (rectUniformMeasure a b) :=
    isProbabilityMeasure_rectUniformMeasure ha hb
  unfold rectUniformPi
  infer_instance

public lemma rectUniformMeasure_apply {a b : ℝ} {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : MeasurableSet s) :
    rectUniformMeasure a b s =
      (ENNReal.ofReal (a * b))⁻¹ * MeasureTheory.volume (s ∩ rectBox a b) := by
  unfold rectUniformMeasure
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    MeasureTheory.Measure.restrict_apply hs]

public lemma rectUniformMeasure_apply_le {a b : ℝ} {s : Set (EuclideanSpace ℝ (Fin 2))} :
    rectUniformMeasure a b s ≤ (ENNReal.ofReal (a * b))⁻¹ * MeasureTheory.volume s := by
  unfold rectUniformMeasure
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_right (MeasureTheory.Measure.restrict_apply_le _ _) _

public lemma ae_mem_rectBox {a b : ℝ} :
    ∀ᵐ p ∂(rectUniformMeasure a b), p ∈ rectBox a b := by
  rw [MeasureTheory.ae_iff]
  change rectUniformMeasure a b (rectBox a b)ᶜ = 0
  rw [rectUniformMeasure_apply (measurableSet_rectBox a b).compl, Set.compl_inter_self,
    MeasureTheory.measure_empty, mul_zero]

public lemma ae_forall_mem_rectBox {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ι : Type*) [Fintype ι] :
    ∀ᵐ pts ∂(MeasureTheory.Measure.pi fun _ : ι ↦ rectUniformMeasure a b),
      ∀ k : ι, pts k ∈ rectBox a b := by
  have : MeasureTheory.IsProbabilityMeasure (rectUniformMeasure a b) :=
    isProbabilityMeasure_rectUniformMeasure ha hb
  rw [MeasureTheory.ae_all_iff]
  intro k
  have hmp : MeasureTheory.MeasurePreserving (fun pts : ι → EuclideanSpace ℝ (Fin 2) ↦ pts k)
      (MeasureTheory.Measure.pi fun _ : ι ↦ rectUniformMeasure a b) (rectUniformMeasure a b) :=
    MeasureTheory.measurePreserving_eval (fun _ : ι ↦ rectUniformMeasure a b) k
  exact hmp.quasiMeasurePreserving.ae ae_mem_rectBox

public lemma ae_forall_mem_rectBox_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ∀ᵐ pts ∂(rectUniformPi a b N), ∀ k : Fin N, pts k ∈ rectBox a b := by
  unfold rectUniformPi
  exact ae_forall_mem_rectBox ha hb (Fin N)

/-- Tonelli disintegration of `rectUniformPi` across an index bipartition `p : Fin N → Prop`. -/
public theorem rectUniformPi_apply_eq_lintegral_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {N : ℕ} (p : Fin N → Prop) [DecidablePred p]
    {E : Set (Fin N → EuclideanSpace ℝ (Fin 2))} (hE : MeasurableSet E) :
    rectUniformPi a b N E =
      ∫⁻ z, MeasureTheory.Measure.pi (fun _ : {k : Fin N // p k} ↦ rectUniformMeasure a b)
        {y | (MeasurableEquiv.piEquivPiSubtypeProd _ p).symm (y, z) ∈ E}
        ∂MeasureTheory.Measure.pi fun _ : {k : Fin N // ¬ p k} ↦ rectUniformMeasure a b := by
  have : MeasureTheory.IsProbabilityMeasure (rectUniformMeasure a b) :=
    isProbabilityMeasure_rectUniformMeasure ha hb
  unfold rectUniformPi
  exact MeasureTheory.Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm
    (fun _ : Fin N ↦ rectUniformMeasure a b) p hE

/-! ### Measurability and Integrability of Algorithm 2 Comparison Counts -/

private lemma measurable_coord {N : ℕ} (j : Fin N) (i : Fin 2) :
    Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ pts j i) :=
  (EuclideanSpace.proj i).continuous.measurable.comp (measurable_pi_apply j)

public lemma measurable_finset_inf' {Ω α : Type*} [MeasurableSpace Ω]
    {s : Finset α} (hs : s.Nonempty) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable (fun ω ↦ s.inf' hs (fun a ↦ f a ω)) := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun ω ↦ (insert a t).inf' hs (fun x ↦ f x ω)) =
          fun ω ↦ min (f a ω) (t.inf' ht (fun x ↦ f x ω)) := by
        ext ω
        exact Finset.inf'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      have heq : (fun ω ↦ Finset.inf' (insert a (∅ : Finset α)) hs (fun x ↦ f x ω)) = f a := by
        ext ω
        exact Finset.inf'_singleton (b := a) (f := fun x ↦ f x ω)
      rw [heq]
      exact hf a (Finset.mem_singleton_self a)

private lemma measurable_finset_sup' {Ω α : Type*} [MeasurableSpace Ω]
    {s : Finset α} (hs : s.Nonempty) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable (fun ω ↦ s.sup' hs (fun a ↦ f a ω)) := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun ω ↦ (insert a t).sup' hs (fun x ↦ f x ω)) =
          fun ω ↦ max (f a ω) (t.sup' ht (fun x ↦ f x ω)) := by
        ext ω
        exact Finset.sup'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      have heq : (fun ω ↦ Finset.sup' (insert a (∅ : Finset α)) hs (fun x ↦ f x ω)) = f a := by
        ext ω
        exact Finset.sup'_singleton (b := a) (f := fun x ↦ f x ω)
      rw [heq]
      exact hf a (Finset.mem_singleton_self a)

private lemma measurable_distSq_pair {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → EuclideanSpace ℝ (Fin 2)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ distSq (f ω) (g ω)) := by
  have heq : (fun ω ↦ distSq (f ω) (g ω)) =
      fun ω ↦ ((f ω) 0 - (g ω) 0) ^ 2 + ((f ω) 1 - (g ω) 1) ^ 2 := by
    ext ω; exact distSq_fin2 (f ω) (g ω)
  rw [heq]
  have hf0 : Measurable (fun ω ↦ f ω 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp hf
  have hf1 : Measurable (fun ω ↦ f ω 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp hf
  have hg0 : Measurable (fun ω ↦ g ω 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp hg
  have hg1 : Measurable (fun ω ↦ g ω 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp hg
  exact ((hf0.sub hg0).pow_const 2).add ((hf1.sub hg1).pow_const 2)

private lemma measurable_ofPts_lo {N : ℕ} (hN : 0 < N) (i : Fin 2) :
    Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ (AABB.ofPts hN pts).lo i) := by
  have heq : (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ (AABB.ofPts hN pts).lo i) =
      fun pts ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun j ↦ pts j i) := by
    ext pts; exact AABB.ofPts_lo_eq_inf' hN pts i
  rw [heq]
  exact measurable_finset_inf' _ fun j _ ↦ measurable_coord j i

private lemma measurable_ofPts_hi {N : ℕ} (hN : 0 < N) (i : Fin 2) :
    Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ (AABB.ofPts hN pts).hi i) := by
  have heq : (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ (AABB.ofPts hN pts).hi i) =
      fun pts ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun j ↦ pts j i) := by
    ext pts; exact AABB.ofPts_hi_eq_sup' hN pts i
  rw [heq]
  exact measurable_finset_sup' _ fun j _ ↦ measurable_coord j i

private lemma measurable_ofPts_corner {N : ℕ} (hN : 0 < N) (s : Fin 2 → Bool) :
    Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ (AABB.ofPts hN pts).corner s) := by
  have hcomp :
      (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ (AABB.ofPts hN pts).corner s) =
        e2ToProd.symm ∘ fun pts ↦
          ((if s 0 then (AABB.ofPts hN pts).hi 0 else (AABB.ofPts hN pts).lo 0),
           (if s 1 then (AABB.ofPts hN pts).hi 1 else (AABB.ofPts hN pts).lo 1)) := by
    ext pts i
    fin_cases i
    · change (AABB.ofPts hN pts).corner s 0 = _
      rw [AABB.corner_apply]; rfl
    · change (AABB.ofPts hN pts).corner s 1 = _
      rw [AABB.corner_apply]; rfl
  rw [hcomp]
  refine e2ToProd.symm.measurable.comp (Measurable.prodMk ?_ ?_)
  · cases s 0 <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact measurable_ofPts_lo hN 0
    · exact measurable_ofPts_hi hN 0
  · cases s 1 <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact measurable_ofPts_lo hN 1
    · exact measurable_ofPts_hi hN 1

private lemma measurable_ofPts_quadrantCorner {N : ℕ} (hN : 0 < N) (q : Quadrant) :
    Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
      (AABB.ofPts hN pts).quadrantCorner q) := by
  simpa only [AABB.quadrantCorner_eq_corner] using measurable_ofPts_corner hN q.toSign

private lemma measurable_ofPts_quadrantOppositeCorner {N : ℕ} (hN : 0 < N) (q : Quadrant) :
    Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
      (AABB.ofPts hN pts).quadrantOppositeCorner q) := by
  simpa only [AABB.quadrantOppositeCorner_eq_oppositeCorner, AABB.oppositeCorner_eq_corner] using
    measurable_ofPts_corner hN (fun i ↦ !(q.toSign i))

private lemma measurable_ofPts_center {N : ℕ} (hN : 0 < N) (i : Fin 2) :
    Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ (AABB.ofPts hN pts).center i) := by
  have heq : (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ (AABB.ofPts hN pts).center i) =
      fun pts ↦ ((AABB.ofPts hN pts).lo i + (AABB.ofPts hN pts).hi i) / 2 := by
    ext pts; exact AABB.center_apply _ i
  rw [heq]
  exact ((measurable_ofPts_lo hN i).add (measurable_ofPts_hi hN i)).div_const 2

private lemma measurable_ofPts_neighborThresholdSq {N : ℕ} (hN : 0 < N) :
    Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
      (AABB.ofPts hN pts).neighborThresholdSq) := by
  have hs0 : Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
      (AABB.ofPts hN pts).side 0) := by
    have heq0 : (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ (AABB.ofPts hN pts).side 0) =
        fun pts ↦ (AABB.ofPts hN pts).hi 0 - (AABB.ofPts hN pts).lo 0 := by
      ext pts; exact AABB.side_eq_sub _ 0
    rw [heq0]
    exact (measurable_ofPts_hi hN 0).sub (measurable_ofPts_lo hN 0)
  have hs1 : Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
      (AABB.ofPts hN pts).side 1) := by
    have heq1 : (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ (AABB.ofPts hN pts).side 1) =
        fun pts ↦ (AABB.ofPts hN pts).hi 1 - (AABB.ofPts hN pts).lo 1 := by
      ext pts; exact AABB.side_eq_sub _ 1
    rw [heq1]
    exact (measurable_ofPts_hi hN 1).sub (measurable_ofPts_lo hN 1)
  have heq : (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
        (AABB.ofPts hN pts).neighborThresholdSq) =
      fun pts ↦ max ((AABB.ofPts hN pts).side 0) ((AABB.ofPts hN pts).side 1) ^ 2 +
        (min ((AABB.ofPts hN pts).side 0) ((AABB.ofPts hN pts).side 1) / 2) ^ 2 := by
    ext pts; exact AABB.neighborThresholdSq_eq _
  rw [heq]
  exact ((hs0.max hs1).pow_const 2).add (((hs0.min hs1).div_const 2).pow_const 2)

private lemma measurableSet_argminFin_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {f : Ω → Fin N → ℝ} (hf : ∀ j : Fin N, Measurable (fun ω ↦ f ω j)) (k : Fin N) :
    MeasurableSet {ω | argminFin hN (f ω) = k} := by
  have hset : {ω | argminFin hN (f ω) = k} =
      (⋂ j : Fin N, {ω | f ω k ≤ f ω j}) ∩
        (⋂ j ∈ ({j : Fin N | j < k} : Set (Fin N)), {ω | f ω k < f ω j}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, argminFin_eq_iff]
  rw [hset]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j ↦ measurableSet_le (hf k) (hf j)) ?_
  exact MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ measurableSet_lt (hf k) (hf j)

private lemma measurableSet_argmaxFin_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {f : Ω → Fin N → ℝ} (hf : ∀ j : Fin N, Measurable (fun ω ↦ f ω j)) (k : Fin N) :
    MeasurableSet {ω | argmaxFin hN (f ω) = k} := by
  have hset : {ω | argmaxFin hN (f ω) = k} =
      (⋂ j : Fin N, {ω | f ω j ≤ f ω k}) ∩
        (⋂ j ∈ ({j : Fin N | j < k} : Set (Fin N)), {ω | f ω j < f ω k}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, argmaxFin_eq_iff]
  rw [hset]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j ↦ measurableSet_le (hf j) (hf k)) ?_
  exact MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ measurableSet_lt (hf j) (hf k)

private lemma measurableSet_argmaxIn_eq_some {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {R : Ω → Finset (Fin N)} (hR : ∀ j : Fin N, MeasurableSet {ω | j ∈ R ω})
    {f : Ω → Fin N → ℝ} (hf : ∀ j : Fin N, Measurable (fun ω ↦ f ω j)) (k : Fin N) :
    MeasurableSet {ω | argmaxIn (R ω) (f ω) = some k} := by
  have hset : {ω | argmaxIn (R ω) (f ω) = some k} =
      {ω | k ∈ R ω} ∩
        ((⋂ j : Fin N, {ω | j ∉ R ω} ∪ {ω | f ω j ≤ f ω k}) ∩
          (⋂ j ∈ ({j : Fin N | j < k} : Set (Fin N)),
            {ω | j ∉ R ω} ∪ {ω | f ω j < f ω k})) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
      argmaxIn_eq_some_iff, imp_iff_not_or]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ by tauto
  rw [hset]
  refine (hR k).inter (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.iInter fun j ↦ (hR j).compl.union (measurableSet_le (hf j) (hf k))
  · exact MeasurableSet.biInter (Set.to_countable _) fun j _ ↦
      (hR j).compl.union (measurableSet_lt (hf j) (hf k))

public lemma measurable_finset_card_of_mem {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {R : Ω → Finset (Fin N)} (hR : ∀ j : Fin N, MeasurableSet {ω | j ∈ R ω}) :
    Measurable (fun ω ↦ ((R ω).card : ℝ)) := by
  have heq : (fun ω ↦ ((R ω).card : ℝ)) =
      fun ω ↦ ∑ j : Fin N, Set.indicator {ω' | j ∈ R ω'} (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    have hcard : (R ω).card = ∑ j : Fin N, if j ∈ R ω then 1 else 0 := by simp
    rw [hcard, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ R ω <;> simp [Set.indicator, hj]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.indicator (hR j)

private lemma measurableSet_finset_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {R : Ω → Finset (Fin N)} (hR : ∀ j : Fin N, MeasurableSet {ω | j ∈ R ω})
    (S : Finset (Fin N)) :
    MeasurableSet {ω | R ω = S} := by
  have hset : {ω | R ω = S} =
      (⋂ j ∈ S, {ω | j ∈ R ω}) ∩ (⋂ j ∈ (Finset.univ \ S), {ω | j ∉ R ω}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.ext_iff]
    constructor
    · intro h
      exact ⟨fun j hj ↦ (h j).mpr hj, fun j hj ↦ fun hmem ↦ hj ((h j).mp hmem)⟩
    · rintro ⟨h1, h2⟩ j
      constructor
      · intro hjR
        by_contra hjS
        exact h2 j hjS hjR
      · exact h1 j
  rw [hset]
  exact (MeasurableSet.biInter (Finset.countable_toSet S) fun j _ ↦ hR j).inter
    (MeasurableSet.biInter (Finset.countable_toSet _) fun j _ ↦ (hR j).compl)

private lemma measurable_sDistSqPts_of_mem {N : ℕ}
    {A B : (Fin N → EuclideanSpace ℝ (Fin 2)) → Finset (Fin N)}
    (hA : ∀ j : Fin N, MeasurableSet {pts | j ∈ A pts})
    (hB : ∀ j : Fin N, MeasurableSet {pts | j ∈ B pts}) :
    Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
      sDistSqPts pts (A pts) (B pts)) := by
  have heq :
      (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ sDistSqPts pts (A pts) (B pts)) =
        fun pts ↦ ∑ p : Finset (Fin N) × Finset (Fin N),
          Set.indicator ({pts' | A pts' = p.1} ∩ {pts' | B pts' = p.2})
            (fun pts' ↦ sDistSqPts pts' p.1 p.2) pts := by
    ext pts
    rw [Finset.sum_eq_single (A pts, B pts)]
    · simp [Set.indicator]
    · intro p _ hp
      rw [Set.indicator_of_notMem]
      intro hmem
      exact hp (Prod.ext hmem.1.symm hmem.2.symm)
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun p _ ↦ ?_
  refine Measurable.indicator ?_ ((measurableSet_finset_eq hA p.1).inter
    (measurableSet_finset_eq hB p.2))
  by_cases hne : (p.1 ×ˢ p.2).Nonempty
  · have hsup : (fun pts' : Fin N → EuclideanSpace ℝ (Fin 2) ↦ sDistSqPts pts' p.1 p.2) =
        fun pts' ↦ (p.1 ×ˢ p.2).sup' hne (fun q ↦ distSq (pts' q.1) (pts' q.2)) := by
      ext pts'
      apply le_antisymm
      · refine (sDistSqPts_le_iff ?_).mpr fun i hi j hj ↦
          Finset.le_sup' (f := fun q : Fin N × Fin N ↦ distSq (pts' q.1) (pts' q.2))
            (b := (i, j)) (Finset.mem_product.mpr ⟨hi, hj⟩)
        obtain ⟨q, hq⟩ := hne
        exact le_trans (distSq_nonneg _ _)
          (Finset.le_sup' (fun q : Fin N × Fin N ↦ distSq (pts' q.1) (pts' q.2)) hq)
      · exact Finset.sup'_le _ _ fun q hq ↦ by
          obtain ⟨hi, hj⟩ := Finset.mem_product.mp hq
          exact distSq_le_sDistSqPts hi hj
    rw [hsup]
    exact measurable_finset_sup' hne fun q _ ↦
      measurable_distSq_pair (measurable_pi_apply q.1) (measurable_pi_apply q.2)
  · have hzero : (fun pts' : Fin N → EuclideanSpace ℝ (Fin 2) ↦ sDistSqPts pts' p.1 p.2) =
        fun _ ↦ 0 := by
      ext pts'
      apply le_antisymm
      · exact (sDistSqPts_le_iff le_rfl).mpr fun i hi j hj ↦
          False.elim (hne ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩⟩)
      · exact sDistSqPts_nonneg _ _ _
    rw [hzero]
    exact measurable_const

private lemma measurableSet_quadrantOf_eq {N : ℕ} (hN : 0 < N) (i : Fin N) (q : Quadrant) :
    MeasurableSet {pts : Fin N → EuclideanSpace ℝ (Fin 2) |
      (AABB.ofPts hN pts).quadrantOf (pts i) = q} := by
  have hset :
      {pts : Fin N → EuclideanSpace ℝ (Fin 2) | (AABB.ofPts hN pts).quadrantOf (pts i) = q} =
        {pts | if q.toSign 0 then (AABB.ofPts hN pts).center 0 ≤ pts i 0
               else pts i 0 < (AABB.ofPts hN pts).center 0} ∩
        {pts | if q.toSign 1 then (AABB.ofPts hN pts).center 1 ≤ pts i 1
               else pts i 1 < (AABB.ofPts hN pts).center 1} := by
    ext pts
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, AABB.quadrantOf_eq_iff]
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · cases q.toSign 0 <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact measurableSet_lt (measurable_coord i 0) (measurable_ofPts_center hN 0)
    · exact measurableSet_le (measurable_ofPts_center hN 0) (measurable_coord i 0)
  · cases q.toSign 1 <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact measurableSet_lt (measurable_coord i 1) (measurable_ofPts_center hN 1)
    · exact measurableSet_le (measurable_ofPts_center hN 1) (measurable_coord i 1)

private lemma measurableSet_mem_extremeIndices {N : ℕ} (hN : 0 < N) (idx : Fin N) :
    MeasurableSet {pts : Fin N → EuclideanSpace ℝ (Fin 2) | idx ∈ extremeIndices hN pts} := by
  have hset :
      {pts : Fin N → EuclideanSpace ℝ (Fin 2) | idx ∈ extremeIndices hN pts} =
        {pts | argminFin hN (fun i ↦ pts i 0) = idx} ∪
        {pts | argmaxFin hN (fun i ↦ pts i 0) = idx} ∪
        {pts | argminFin hN (fun i ↦ pts i 1) = idx} ∪
        {pts | argmaxFin hN (fun i ↦ pts i 1) = idx} ∪
        (⋃ q : Quadrant, {pts | argmaxFin hN
            (fun i ↦ distSq (pts i) ((AABB.ofPts hN pts).quadrantCorner q)) = idx}) ∪
        (⋃ q : Quadrant, {pts | argminFin hN
            (fun i ↦ distSq (pts i) ((AABB.ofPts hN pts).quadrantCorner q)) = idx}) := by
    ext pts
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, mem_extremeIndices_iff,
      eq_comm (a := idx)]
    tauto
  rw [hset]
  refine (((((measurableSet_argminFin_eq hN (fun j ↦ measurable_coord j 0) idx).union
      (measurableSet_argmaxFin_eq hN (fun j ↦ measurable_coord j 0) idx)).union
      (measurableSet_argminFin_eq hN (fun j ↦ measurable_coord j 1) idx)).union
      (measurableSet_argmaxFin_eq hN (fun j ↦ measurable_coord j 1) idx)).union
      (MeasurableSet.iUnion fun q ↦
        measurableSet_argmaxFin_eq hN (fun j ↦ measurable_distSq_pair (measurable_pi_apply j)
          (measurable_ofPts_quadrantCorner hN q)) idx)).union
      (MeasurableSet.iUnion fun q ↦
        measurableSet_argminFin_eq hN (fun j ↦ measurable_distSq_pair (measurable_pi_apply j)
          (measurable_ofPts_quadrantCorner hN q)) idx)

private lemma measurable_initialDistSq {N : ℕ} (hN : 0 < N) :
    Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ initialDistSq hN pts) := by
  have heq : (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ initialDistSq hN pts) =
      fun pts ↦ sDistSqPts pts (extremeIndices hN pts) (extremeIndices hN pts) := by
    ext pts; exact initialDistSq_eq hN pts
  rw [heq]
  exact measurable_sDistSqPts_of_mem (measurableSet_mem_extremeIndices hN)
    (measurableSet_mem_extremeIndices hN)

private lemma measurableSet_mem_reduceRegion {N : ℕ} (hN : 0 < N) (q : Quadrant)
    {d : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ} (hd : Measurable d)
    {R : (Fin N → EuclideanSpace ℝ (Fin 2)) → Finset (Fin N)}
    (hR : ∀ j : Fin N, MeasurableSet {pts | j ∈ R pts}) (i : Fin N) :
    MeasurableSet {pts : Fin N → EuclideanSpace ℝ (Fin 2) |
      i ∈ reduceRegion pts (AABB.ofPts hN pts) q (d pts) (R pts)} := by
  have hset :
      {pts : Fin N → EuclideanSpace ℝ (Fin 2) |
        i ∈ reduceRegion pts (AABB.ofPts hN pts) q (d pts) (R pts)} =
        {pts | i ∈ R pts} ∩
          {pts | d pts ≤ distSq (pts i) ((AABB.ofPts hN pts).quadrantOppositeCorner q)} := by
    ext pts
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_reduceRegion_iff]
  rw [hset]
  exact (hR i).inter (measurableSet_le hd
    (measurable_distSq_pair (measurable_pi_apply i)
      (measurable_ofPts_quadrantOppositeCorner hN q)))

private lemma measurableSet_mem_initialRegion {N : ℕ} (hN : 0 < N) (q : Quadrant) (i : Fin N) :
    MeasurableSet {pts : Fin N → EuclideanSpace ℝ (Fin 2) | i ∈ initialRegion hN pts q} := by
  have hset :
      {pts : Fin N → EuclideanSpace ℝ (Fin 2) | i ∈ initialRegion hN pts q} =
        {pts | (AABB.ofPts hN pts).quadrantOf (pts i) = q} ∩
          {pts | initialDistSq hN pts ≤
            distSq (pts i) ((AABB.ofPts hN pts).quadrantOppositeCorner q)} := by
    ext pts
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_initialRegion_iff]
  rw [hset]
  exact (measurableSet_quadrantOf_eq hN i q).inter
    (measurableSet_le (measurable_initialDistSq hN)
      (measurable_distSq_pair (measurable_pi_apply i)
        (measurable_ofPts_quadrantOppositeCorner hN q)))

public lemma measurableSet_mem_initialSurvivors {N : ℕ} (hN : 0 < N) (i : Fin N) :
    MeasurableSet {pts : Fin N → EuclideanSpace ℝ (Fin 2) | i ∈ initialSurvivors hN pts} := by
  have hset :
      {pts : Fin N → EuclideanSpace ℝ (Fin 2) | i ∈ initialSurvivors hN pts} =
        ⋃ q : Quadrant, {pts | i ∈ initialRegion hN pts q} := by
    ext pts
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_initialSurvivors_iff, mem_initialRegion_iff]
    constructor
    · intro h
      refine ⟨(AABB.ofPts hN pts).quadrantOf (pts i), rfl, ?_⟩
      rwa [AABB.quadrantOf_oppositeCorner]
    · rintro ⟨q, hq, h⟩
      rwa [← AABB.quadrantOf_oppositeCorner, hq]
  rw [hset]
  exact MeasurableSet.iUnion fun q ↦ measurableSet_mem_initialRegion hN q i

private lemma measurableSet_mem_regionExtremes {N : ℕ} (hN : 0 < N) (idx : Fin N) :
    MeasurableSet {pts : Fin N → EuclideanSpace ℝ (Fin 2) | idx ∈ regionExtremes hN pts} := by
  have hset :
      {pts : Fin N → EuclideanSpace ℝ (Fin 2) | idx ∈ regionExtremes hN pts} =
        ⋃ q : Quadrant, {pts | argmaxIn (initialRegion hN pts q)
          (fun i ↦ distSq (pts i) ((AABB.ofPts hN pts).quadrantOppositeCorner q)) = some idx} := by
    ext pts
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_regionExtremes_iff]
  rw [hset]
  exact MeasurableSet.iUnion fun q ↦
    measurableSet_argmaxIn_eq_some (measurableSet_mem_initialRegion hN q)
      (fun j ↦ measurable_distSq_pair (measurable_pi_apply j)
        (measurable_ofPts_quadrantOppositeCorner hN q)) idx

public lemma measurable_nat_div2_of_card {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {R : Ω → Finset (Fin N)} (hR : ∀ j : Fin N, MeasurableSet {ω | j ∈ R ω}) :
    Measurable (fun ω ↦ (((R ω).card * ((R ω).card - 1) / 2 : ℕ) : ℝ)) := by
  have heq : (fun ω ↦ (((R ω).card * ((R ω).card - 1) / 2 : ℕ) : ℝ)) =
      fun ω ↦ ∑ S : Finset (Fin N),
        Set.indicator {ω' | R ω' = S} (fun _ ↦ ((S.card * (S.card - 1) / 2 : ℕ) : ℝ)) ω := by
    ext ω
    rw [Finset.sum_eq_single (R ω)]
    · simp [Set.indicator]
    · intro S _ hS
      rw [Set.indicator_of_notMem]
      intro hmem
      exact hS hmem.symm
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun S _ ↦
    measurable_const.indicator (measurableSet_finset_eq hR S)

/-- The exact distance-evaluation count of Algorithm 2 is Borel measurable on
`Fin N → EuclideanSpace ℝ (Fin 2)`. -/
public theorem measurable_fastMaxDistComparisons (N : ℕ) :
    Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
      (fastMaxDistComparisons pts : ℝ)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have heq : (fun pts : Fin 0 → EuclideanSpace ℝ (Fin 2) ↦
        (fastMaxDistComparisons pts : ℝ)) = fun _ ↦ 0 := by
      ext pts; simp [fastMaxDistComparisons_zero]
    rw [heq]
    exact measurable_const
  · have hd1 : Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
        afterStep4DistSq hN pts) := by
      have heq : (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ afterStep4DistSq hN pts) =
          fun pts ↦ max (initialDistSq hN pts)
            (sDistSqPts pts (regionExtremes hN pts) (regionExtremes hN pts)) := by
        ext pts; exact afterStep4DistSq_eq hN pts
      rw [heq]
      exact (measurable_initialDistSq hN).max
        (measurable_sDistSqPts_of_mem (measurableSet_mem_regionExtremes hN)
          (measurableSet_mem_regionExtremes hN))
    have hω1 : ∀ j, MeasurableSet {pts : Fin N → EuclideanSpace ℝ (Fin 2) |
        j ∈ (runStep5 hN pts).omega1} := by
      intro j
      simpa only [runStep5_omega1_eq] using
        measurableSet_mem_reduceRegion hN .q1 hd1 (measurableSet_mem_initialRegion hN .q1) j
    have hω3 : ∀ j, MeasurableSet {pts : Fin N → EuclideanSpace ℝ (Fin 2) |
        j ∈ (runStep5 hN pts).omega3} := by
      intro j
      simpa only [runStep5_omega3_eq] using
        measurableSet_mem_reduceRegion hN .q3 hd1 (measurableSet_mem_initialRegion hN .q3) j
    have hd2 : Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
        (runStep5 hN pts).distSqAfter13) := by
      have heq : (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ (runStep5 hN pts).distSqAfter13) =
          fun pts ↦ max (afterStep4DistSq hN pts)
            (sDistSqPts pts (runStep5 hN pts).omega1 (runStep5 hN pts).omega3) := by
        ext pts; exact runStep5_distSqAfter13_eq hN pts
      rw [heq]
      exact hd1.max (measurable_sDistSqPts_of_mem hω1 hω3)
    have hω2 : ∀ j, MeasurableSet {pts : Fin N → EuclideanSpace ℝ (Fin 2) |
        j ∈ (runStep5 hN pts).omega2} := by
      intro j
      simpa only [runStep5_omega2_eq] using
        measurableSet_mem_reduceRegion hN .q2 hd2 (measurableSet_mem_initialRegion hN .q2) j
    have hω4 : ∀ j, MeasurableSet {pts : Fin N → EuclideanSpace ℝ (Fin 2) |
        j ∈ (runStep5 hN pts).omega4} := by
      intro j
      simpa only [runStep5_omega4_eq] using
        measurableSet_mem_reduceRegion hN .q4 hd2 (measurableSet_mem_initialRegion hN .q4) j
    have hd3 : Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
        (runStep5 hN pts).distSqAfter24) := by
      have heq : (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ (runStep5 hN pts).distSqAfter24) =
          fun pts ↦ max (runStep5 hN pts).distSqAfter13
            (sDistSqPts pts (runStep5 hN pts).omega2 (runStep5 hN pts).omega4) := by
        ext pts; exact runStep5_distSqAfter24_eq hN pts
      rw [heq]
      exact hd2.max (measurable_sDistSqPts_of_mem hω2 hω4)
    have hpre : Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
        (fastMaxDistPreprocComparisons pts : ℝ)) := by
      have heq : (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
            (fastMaxDistPreprocComparisons pts : ℝ)) =
          fun pts ↦ (8 * N : ℝ) +
            (((extremeIndices hN pts).card * ((extremeIndices hN pts).card - 1) / 2 : ℕ) : ℝ) +
            (N : ℝ) +
            (((regionExtremes hN pts).card * ((regionExtremes hN pts).card - 1) / 2 : ℕ) : ℝ) := by
        ext pts
        rw [fastMaxDistPreprocComparisons_eq_of_pos hN pts]
        push_cast
        rfl
      rw [heq]
      exact ((measurable_const.add (measurable_nat_div2_of_card
          (measurableSet_mem_extremeIndices hN))).add measurable_const).add
        (measurable_nat_div2_of_card (measurableSet_mem_regionExtremes hN))
    have hc1 := measurable_finset_card_of_mem (measurableSet_mem_initialRegion hN .q1)
    have hc2 := measurable_finset_card_of_mem (measurableSet_mem_initialRegion hN .q2)
    have hc3 := measurable_finset_card_of_mem (measurableSet_mem_initialRegion hN .q3)
    have hc4 := measurable_finset_card_of_mem (measurableSet_mem_initialRegion hN .q4)
    have h1 := measurable_finset_card_of_mem hω1
    have h2 := measurable_finset_card_of_mem hω2
    have h3 := measurable_finset_card_of_mem hω3
    have h4 := measurable_finset_card_of_mem hω4
    have hr1 := measurable_finset_card_of_mem (measurableSet_mem_reduceRegion hN .q1 hd3 hω1)
    have hr2 := measurable_finset_card_of_mem (measurableSet_mem_reduceRegion hN .q2 hd3 hω2)
    have hr3 := measurable_finset_card_of_mem (measurableSet_mem_reduceRegion hN .q3 hd3 hω3)
    have hr4 := measurable_finset_card_of_mem (measurableSet_mem_reduceRegion hN .q4 hd3 hω4)
    have hcond : MeasurableSet {pts : Fin N → EuclideanSpace ℝ (Fin 2) |
        (runStep5 hN pts).distSqAfter24 ≤ (AABB.ofPts hN pts).neighborThresholdSq} :=
      measurableSet_le hd3 (measurable_ofPts_neighborThresholdSq hN)
    have hstep6 : Measurable (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
        if (runStep5 hN pts).distSqAfter24 ≤ (AABB.ofPts hN pts).neighborThresholdSq then
          (((runStep5 hN pts).omega1.card : ℝ) + ((runStep5 hN pts).omega2.card : ℝ) +
            ((runStep5 hN pts).omega3.card : ℝ) + ((runStep5 hN pts).omega4.card : ℝ)) +
            (((reduceRegion pts (AABB.ofPts hN pts) .q1 (runStep5 hN pts).distSqAfter24
                (runStep5 hN pts).omega1).card : ℝ) *
              ((reduceRegion pts (AABB.ofPts hN pts) .q2 (runStep5 hN pts).distSqAfter24
                (runStep5 hN pts).omega2).card : ℝ) +
             ((reduceRegion pts (AABB.ofPts hN pts) .q2 (runStep5 hN pts).distSqAfter24
                (runStep5 hN pts).omega2).card : ℝ) *
              ((reduceRegion pts (AABB.ofPts hN pts) .q3 (runStep5 hN pts).distSqAfter24
                (runStep5 hN pts).omega3).card : ℝ) +
             ((reduceRegion pts (AABB.ofPts hN pts) .q3 (runStep5 hN pts).distSqAfter24
                (runStep5 hN pts).omega3).card : ℝ) *
              ((reduceRegion pts (AABB.ofPts hN pts) .q4 (runStep5 hN pts).distSqAfter24
                (runStep5 hN pts).omega4).card : ℝ) +
             ((reduceRegion pts (AABB.ofPts hN pts) .q4 (runStep5 hN pts).distSqAfter24
                (runStep5 hN pts).omega4).card : ℝ) *
              ((reduceRegion pts (AABB.ofPts hN pts) .q1 (runStep5 hN pts).distSqAfter24
                (runStep5 hN pts).omega1).card : ℝ))
        else 0) :=
      Measurable.ite hcond
        ((((h1.add h2).add h3).add h4).add
          ((((hr1.mul hr2).add (hr2.mul hr3)).add (hr3.mul hr4)).add (hr4.mul hr1)))
        measurable_const
    have hmain := ((hpre.add (((hc1.add hc3).add hc2).add hc4)).add
      ((h1.mul h3).add (h2.mul h4))).add hstep6
    have heq_all :
        (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ (fastMaxDistComparisons pts : ℝ)) =
          ((fun pts ↦ (fastMaxDistPreprocComparisons pts : ℝ)) +
              ((((fun ω ↦ ((initialRegion hN ω .q1).card : ℝ)) +
                  fun ω ↦ ((initialRegion hN ω .q3).card : ℝ)) +
                  fun ω ↦ ((initialRegion hN ω .q2).card : ℝ)) +
                  fun ω ↦ ((initialRegion hN ω .q4).card : ℝ)) +
            (((fun ω ↦ ((runStep5 hN ω).omega1.card : ℝ)) *
                fun ω ↦ ((runStep5 hN ω).omega3.card : ℝ)) +
              (fun ω ↦ ((runStep5 hN ω).omega2.card : ℝ)) *
                fun ω ↦ ((runStep5 hN ω).omega4.card : ℝ)) +
          fun pts ↦
          if (runStep5 hN pts).distSqAfter24 ≤ (AABB.ofPts hN pts).neighborThresholdSq then
            (((runStep5 hN pts).omega1.card : ℝ) + ((runStep5 hN pts).omega2.card : ℝ) +
              ((runStep5 hN pts).omega3.card : ℝ) + ((runStep5 hN pts).omega4.card : ℝ)) +
              (((reduceRegion pts (AABB.ofPts hN pts) .q1 (runStep5 hN pts).distSqAfter24
                  (runStep5 hN pts).omega1).card : ℝ) *
                ((reduceRegion pts (AABB.ofPts hN pts) .q2 (runStep5 hN pts).distSqAfter24
                  (runStep5 hN pts).omega2).card : ℝ) +
               ((reduceRegion pts (AABB.ofPts hN pts) .q2 (runStep5 hN pts).distSqAfter24
                  (runStep5 hN pts).omega2).card : ℝ) *
                ((reduceRegion pts (AABB.ofPts hN pts) .q3 (runStep5 hN pts).distSqAfter24
                  (runStep5 hN pts).omega3).card : ℝ) +
               ((reduceRegion pts (AABB.ofPts hN pts) .q3 (runStep5 hN pts).distSqAfter24
                  (runStep5 hN pts).omega3).card : ℝ) *
                ((reduceRegion pts (AABB.ofPts hN pts) .q4 (runStep5 hN pts).distSqAfter24
                  (runStep5 hN pts).omega4).card : ℝ) +
               ((reduceRegion pts (AABB.ofPts hN pts) .q4 (runStep5 hN pts).distSqAfter24
                  (runStep5 hN pts).omega4).card : ℝ) *
                ((reduceRegion pts (AABB.ofPts hN pts) .q1 (runStep5 hN pts).distSqAfter24
                  (runStep5 hN pts).omega1).card : ℝ))
          else 0) := by
      ext pts
      rw [fastMaxDistComparisons_eq_of_pos hN pts]
      simp only [Pi.add_apply, Pi.mul_apply]
      split_ifs <;> push_cast <;> rfl
    rw [heq_all]
    exact hmain

/-- `fastMaxDistComparisons` is Bochner-integrable with respect to `rectUniformPi a b N`. -/
public theorem integrable_fastMaxDistComparisons {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    MeasureTheory.Integrable
      (fun pts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ (fastMaxDistComparisons pts : ℝ))
      (rectUniformPi a b N) := by
  have : MeasureTheory.IsProbabilityMeasure (rectUniformPi a b N) :=
    isProbabilityMeasure_rectUniformPi ha hb N
  refine MeasureTheory.Integrable.of_bound
    (measurable_fastMaxDistComparisons N).aestronglyMeasurable
    ((11 * N + 72 + N * (N - 1) / 2 : ℕ) : ℝ) (Filter.Eventually.of_forall fun pts ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast fastMaxDistComparisons_le_worstCase pts

/-! ### Arbitrary Axis-Aligned Rectangles `[x₀, x₀ + a] × [y₀, y₀ + b]` via Translation -/

/-- Closed translated axis-aligned rectangle `[x₀, x₀ + a] × [y₀, y₀ + b] ⊂ ℝ²`. -/
public def shiftedRectBox (x₀ y₀ a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc x₀ (x₀ + a) ∧ p 1 ∈ Set.Icc y₀ (y₀ + b)}

public lemma measurableSet_shiftedRectBox (x₀ y₀ a b : ℝ) :
    MeasurableSet (shiftedRectBox x₀ y₀ a b) := by
  have h0 : Measurable fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have h1 : Measurable fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  exact (h0 measurableSet_Icc).inter (h1 measurableSet_Icc)

/-- Normalized uniform probability measure on `[x₀, x₀ + a] × [y₀, y₀ + b] ⊂ ℝ²`. -/
public noncomputable def shiftedRectUniformMeasure (x₀ y₀ a b : ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)) :=
  (ENNReal.ofReal (a * b))⁻¹ • MeasureTheory.volume.restrict (shiftedRectBox x₀ y₀ a b)

/-- `N`-fold i.i.d. uniform product measure on `[x₀, x₀ + a] × [y₀, y₀ + b] ⊂ ℝ²`. -/
public noncomputable def shiftedRectUniformPi (x₀ y₀ a b : ℝ) (N : ℕ) :
    MeasureTheory.Measure (Fin N → EuclideanSpace ℝ (Fin 2)) :=
  MeasureTheory.Measure.pi fun _ : Fin N ↦ shiftedRectUniformMeasure x₀ y₀ a b

private lemma preimage_add_mkE2_shiftedRectBox (x₀ y₀ a b : ℝ) :
    (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + mkE2 x₀ y₀) ⁻¹' shiftedRectBox x₀ y₀ a b =
      rectBox a b := by
  ext p
  have h0 : (p + mkE2 x₀ y₀) 0 = p 0 + x₀ := by simp
  have h1 : (p + mkE2 x₀ y₀) 1 = p 1 + y₀ := by simp
  change ((x₀ ≤ (p + mkE2 x₀ y₀) 0 ∧ (p + mkE2 x₀ y₀) 0 ≤ x₀ + a) ∧
      (y₀ ≤ (p + mkE2 x₀ y₀) 1 ∧ (p + mkE2 x₀ y₀) 1 ≤ y₀ + b)) ↔
    ((0 ≤ p 0 ∧ p 0 ≤ a) ∧ (0 ≤ p 1 ∧ p 1 ≤ b))
  rw [h0, h1]
  constructor
  · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

public lemma shiftedRectUniformMeasure_eq_map (x₀ y₀ a b : ℝ) :
    shiftedRectUniformMeasure x₀ y₀ a b =
      (rectUniformMeasure a b).map (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + mkE2 x₀ y₀) := by
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + mkE2 x₀ y₀) :=
    (continuous_id.add continuous_const).measurable
  have hmp : MeasureTheory.MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + mkE2 x₀ y₀)
      MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_add_right MeasureTheory.volume (mkE2 x₀ y₀)
  ext s hs
  rw [MeasureTheory.Measure.map_apply hmeas hs, shiftedRectUniformMeasure,
    rectUniformMeasure, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, MeasureTheory.Measure.restrict_apply hs,
    MeasureTheory.Measure.restrict_apply (hmeas hs), smul_eq_mul, smul_eq_mul]
  congr 1
  rw [← hmp.measure_preimage (hs.inter (measurableSet_shiftedRectBox x₀ y₀ a b)).nullMeasurableSet]
  rw [Set.preimage_inter, preimage_add_mkE2_shiftedRectBox]

/-- For `a > 0, b > 0`, `shiftedRectUniformMeasure x₀ y₀ a b` is a probability measure. -/
public theorem isProbabilityMeasure_shiftedRectUniformMeasure {x₀ y₀ a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    MeasureTheory.IsProbabilityMeasure (shiftedRectUniformMeasure x₀ y₀ a b) := by
  have : MeasureTheory.IsProbabilityMeasure (rectUniformMeasure a b) :=
    isProbabilityMeasure_rectUniformMeasure ha hb
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + mkE2 x₀ y₀) :=
    (continuous_id.add continuous_const).measurable
  rw [shiftedRectUniformMeasure_eq_map]
  exact ⟨by rw [MeasureTheory.Measure.map_apply hmeas MeasurableSet.univ,
    Set.preimage_univ, MeasureTheory.measure_univ]⟩

/-- For `a > 0, b > 0`, `shiftedRectUniformPi x₀ y₀ a b N` is a probability measure. -/
public theorem isProbabilityMeasure_shiftedRectUniformPi {x₀ y₀ a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    MeasureTheory.IsProbabilityMeasure (shiftedRectUniformPi x₀ y₀ a b N) := by
  have : MeasureTheory.IsProbabilityMeasure (shiftedRectUniformMeasure x₀ y₀ a b) :=
    isProbabilityMeasure_shiftedRectUniformMeasure ha hb
  unfold shiftedRectUniformPi
  infer_instance

public theorem shiftedRectUniformPi_eq_map_translate {x₀ y₀ a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    shiftedRectUniformPi x₀ y₀ a b N =
      (rectUniformPi a b N).map
        (fun (pts : Fin N → EuclideanSpace ℝ (Fin 2)) i ↦ pts i + mkE2 x₀ y₀) := by
  have : MeasureTheory.IsProbabilityMeasure (rectUniformMeasure a b) :=
    isProbabilityMeasure_rectUniformMeasure ha hb
  have : MeasureTheory.IsProbabilityMeasure (shiftedRectUniformMeasure x₀ y₀ a b) :=
    isProbabilityMeasure_shiftedRectUniformMeasure ha hb
  have hmeas : ∀ i : Fin N,
      AEMeasurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + mkE2 x₀ y₀)
        (rectUniformMeasure a b) :=
    fun _ ↦ (continuous_id.add continuous_const).measurable.aemeasurable
  have hpi :
      MeasureTheory.Measure.pi (fun _ : Fin N ↦
        (rectUniformMeasure a b).map (fun p ↦ p + mkE2 x₀ y₀)) =
      (MeasureTheory.Measure.pi (fun _ : Fin N ↦ rectUniformMeasure a b)).map
        (fun pts i ↦ pts i + mkE2 x₀ y₀) :=
    (MeasureTheory.Measure.pi_map_pi hmeas).symm
  unfold shiftedRectUniformPi rectUniformPi
  simp_rw [shiftedRectUniformMeasure_eq_map]
  exact hpi

private lemma argminFin_add_const {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (d : ℝ) :
    argminFin hN (fun j ↦ f j + d) = argminFin hN f := by
  rw [argminFin_eq_iff]
  refine ⟨fun j ↦ by linarith [argminFin_le hN f j], fun j hj ↦ ?_⟩
  linarith [argminFin_lt_of_lt hN f hj]

private lemma argmaxFin_add_const {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (d : ℝ) :
    argmaxFin hN (fun j ↦ f j + d) = argmaxFin hN f := by
  rw [argmaxFin_eq_iff]
  refine ⟨fun j ↦ by linarith [le_argmaxFin hN f j], fun j hj ↦ ?_⟩
  linarith [lt_argmaxFin_of_lt hN f hj]

private lemma distSq_add_const {k : ℕ} (p q c : EuclideanSpace ℝ (Fin k)) :
    distSq (p + c) (q + c) = distSq p q := by
  rw [distSq_eq_dist_sq, distSq_eq_dist_sq, dist_add_right]

private lemma aabb_ofPts_translate {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) (c : EuclideanSpace ℝ (Fin k)) :
    let B := AABB.ofPts hN pts
    let B' := AABB.ofPts hN (fun i ↦ pts i + c)
    (∀ i, B'.lo i = B.lo i + c i) ∧
    (∀ i, B'.hi i = B.hi i + c i) ∧
    (∀ i, B'.side i = B.side i) ∧
    (∀ i, B'.center i = B.center i + c i) ∧
    (∀ s, B'.corner s = B.corner s + c) ∧
    (∀ s, B'.oppositeCorner s = B.oppositeCorner s + c) := by
  intro B B'
  have hlo : ∀ i, B'.lo i = B.lo i + c i := fun i ↦ by
    apply le_antisymm
    · rw [← AABB.ofPts_lo_eq_argmin hN pts i]
      exact AABB.ofPts_lo_le hN (fun j ↦ pts j + c) (argminFin hN (fun j ↦ pts j i)) i
    · rw [← AABB.ofPts_lo_eq_argmin hN (fun j ↦ pts j + c) i]
      have hle := AABB.ofPts_lo_le hN pts
        (argminFin hN (fun j ↦ (pts j + c) i)) i
      simp only [PiLp.add_apply] at hle ⊢
      linarith
  have hhi : ∀ i, B'.hi i = B.hi i + c i := fun i ↦ by
    apply le_antisymm
    · rw [← AABB.ofPts_hi_eq_argmax hN (fun j ↦ pts j + c) i]
      have hle := AABB.le_ofPts_hi hN pts
        (argmaxFin hN (fun j ↦ (pts j + c) i)) i
      simp only [PiLp.add_apply] at hle ⊢
      linarith
    · rw [← AABB.ofPts_hi_eq_argmax hN pts i]
      exact AABB.le_ofPts_hi hN (fun j ↦ pts j + c) (argmaxFin hN (fun j ↦ pts j i)) i
  have hside : ∀ i, B'.side i = B.side i := fun i ↦ by
    rw [AABB.side_eq_sub, AABB.side_eq_sub, hlo i, hhi i]; ring
  have hcenter : ∀ i, B'.center i = B.center i + c i := fun i ↦ by
    rw [AABB.center_apply, AABB.center_apply, hlo i, hhi i]; ring
  have hcorner : ∀ s, B'.corner s = B.corner s + c := fun s ↦ by
    ext i
    simp only [AABB.corner_apply, PiLp.add_apply, hlo i, hhi i]
    split_ifs <;> rfl
  have hopp : ∀ s, B'.oppositeCorner s = B.oppositeCorner s + c := fun s ↦ by
    rw [AABB.oppositeCorner_eq_corner, AABB.oppositeCorner_eq_corner, hcorner]
  exact ⟨hlo, hhi, hside, hcenter, hcorner, hopp⟩

/-- `fastMaxDistComparisons` is strictly invariant under shifting all input points by a constant
vector `c : ℝ²`. -/
public theorem fastMaxDistComparisons_translate {N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) :
    fastMaxDistComparisons (fun i ↦ pts i + c) = fastMaxDistComparisons pts := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [fastMaxDistComparisons_zero, fastMaxDistComparisons_zero]
  set pts' : Fin N → EuclideanSpace ℝ (Fin 2) := fun i ↦ pts i + c
  set B := AABB.ofPts hN pts
  set B' := AABB.ofPts hN pts'
  obtain ⟨_, _, hside, hcenter, hcorner, _⟩ := aabb_ofPts_translate hN pts c
  have hquad : ∀ i : Fin N, B'.quadrantOf (pts' i) = B.quadrantOf (pts i) := fun i ↦ by
    rw [AABB.quadrantOf_eq_iff]
    have hq := (B.quadrantOf_eq_iff (pts i) (B.quadrantOf (pts i))).mp rfl
    have hc0 : B'.center 0 = B.center 0 + c 0 := hcenter 0
    have hc1 : B'.center 1 = B.center 1 + c 1 := hcenter 1
    refine ⟨?_, ?_⟩
    · cases hs0 : (B.quadrantOf (pts i)).toSign 0 <;>
        simp only [hs0, ↓reduceIte, Bool.false_eq_true] at hq ⊢ <;>
        simp only [pts', PiLp.add_apply] <;> linarith [hq.1, hc0]
    · cases hs1 : (B.quadrantOf (pts i)).toSign 1 <;>
        simp only [hs1, ↓reduceIte, Bool.false_eq_true] at hq ⊢ <;>
        simp only [pts', PiLp.add_apply] <;> linarith [hq.2, hc1]
  have hqCorner : ∀ q : Quadrant, B'.quadrantCorner q = B.quadrantCorner q + c := fun q ↦ by
    rw [AABB.quadrantCorner_eq_corner, AABB.quadrantCorner_eq_corner, hcorner]
  have hqOpp : ∀ q : Quadrant, B'.quadrantOppositeCorner q = B.quadrantOppositeCorner q + c :=
    fun q ↦ by
      rw [AABB.quadrantOppositeCorner_eq_oppositeCorner,
        AABB.quadrantOppositeCorner_eq_oppositeCorner,
        AABB.oppositeCorner_eq_corner, AABB.oppositeCorner_eq_corner, hcorner]
  have hthresh : B'.neighborThresholdSq = B.neighborThresholdSq := by
    rw [AABB.neighborThresholdSq_eq, AABB.neighborThresholdSq_eq, hside 0, hside 1]
  have hext : extremeIndices hN pts' = extremeIndices hN pts := by
    ext idx
    rw [mem_extremeIndices_iff, mem_extremeIndices_iff]
    have h0min : argminFin hN (fun i ↦ pts' i 0) = argminFin hN (fun i ↦ pts i 0) := by
      simpa [pts'] using argminFin_add_const hN (fun i ↦ pts i 0) (c 0)
    have h0max : argmaxFin hN (fun i ↦ pts' i 0) = argmaxFin hN (fun i ↦ pts i 0) := by
      simpa [pts'] using argmaxFin_add_const hN (fun i ↦ pts i 0) (c 0)
    have h1min : argminFin hN (fun i ↦ pts' i 1) = argminFin hN (fun i ↦ pts i 1) := by
      simpa [pts'] using argminFin_add_const hN (fun i ↦ pts i 1) (c 1)
    have h1max : argmaxFin hN (fun i ↦ pts' i 1) = argmaxFin hN (fun i ↦ pts i 1) := by
      simpa [pts'] using argmaxFin_add_const hN (fun i ↦ pts i 1) (c 1)
    have hcmax : ∀ q : Quadrant,
        argmaxFin hN (fun i ↦ distSq (pts' i) (B'.quadrantCorner q)) =
          argmaxFin hN (fun i ↦ distSq (pts i) (B.quadrantCorner q)) := fun q ↦ by
      congr 1; ext i; exact (hqCorner q ▸ distSq_add_const (pts i) (B.quadrantCorner q) c)
    have hcmin : ∀ q : Quadrant,
        argminFin hN (fun i ↦ distSq (pts' i) (B'.quadrantCorner q)) =
          argminFin hN (fun i ↦ distSq (pts i) (B.quadrantCorner q)) := fun q ↦ by
      congr 1; ext i; exact (hqCorner q ▸ distSq_add_const (pts i) (B.quadrantCorner q) c)
    simp only [show AABB.ofPts hN pts' = B' from rfl, show AABB.ofPts hN pts = B from rfl,
      h0min, h0max, h1min, h1max, hcmax, hcmin]
  have hsDist : ∀ R₁ R₂ : Finset (Fin N), sDistSqPts pts' R₁ R₂ = sDistSqPts pts R₁ R₂ := by
    intro R₁ R₂
    apply le_antisymm
    · rw [sDistSqPts_le_iff (sDistSqPts_nonneg pts R₁ R₂)]
      intro i hi j hj
      rw [show pts' i = pts i + c from rfl, show pts' j = pts j + c from rfl, distSq_add_const]
      exact distSq_le_sDistSqPts hi hj
    · rw [sDistSqPts_le_iff (sDistSqPts_nonneg pts' R₁ R₂)]
      intro i hi j hj
      rw [← distSq_add_const (pts i) (pts j) c]
      change distSq (pts' i) (pts' j) ≤ sDistSqPts pts' R₁ R₂
      exact distSq_le_sDistSqPts hi hj
  have hd0 : initialDistSq hN pts' = initialDistSq hN pts := by
    rw [initialDistSq_eq, initialDistSq_eq, hext, hsDist]
  have hred : ∀ q d R, reduceRegion pts' B' q d R = reduceRegion pts B q d R := by
    intro q d R
    ext i
    simp only [mem_reduceRegion_iff, pts', hqOpp q, distSq_add_const]
  have hinit : ∀ q, initialRegion hN pts' q = initialRegion hN pts q := fun q ↦ by
    ext i
    simp only [mem_initialRegion_iff]
    change (B'.quadrantOf (pts' i) = q ∧ initialDistSq hN pts' ≤
        distSq (pts' i) (B'.quadrantOppositeCorner q)) ↔
      (B.quadrantOf (pts i) = q ∧ initialDistSq hN pts ≤
        distSq (pts i) (B.quadrantOppositeCorner q))
    rw [hquad i, hd0, show pts' i = pts i + c from rfl, hqOpp q, distSq_add_const]
  have hXX : regionExtremes hN pts' = regionExtremes hN pts := by
    ext idx
    rw [mem_regionExtremes_iff, mem_regionExtremes_iff]
    refine exists_congr fun q ↦ ?_
    have hfun : (fun i ↦ distSq (pts' i) (B'.quadrantOppositeCorner q)) =
        fun i ↦ distSq (pts i) (B.quadrantOppositeCorner q) := by
      ext i; exact (hqOpp q ▸ distSq_add_const (pts i) (B.quadrantOppositeCorner q) c)
    change argmaxIn (initialRegion hN pts' q)
        (fun i ↦ distSq (pts' i) (B'.quadrantOppositeCorner q)) = some idx ↔
      argmaxIn (initialRegion hN pts q)
        (fun i ↦ distSq (pts i) (B.quadrantOppositeCorner q)) = some idx
    rw [hinit q, hfun]
  have hd1 : afterStep4DistSq hN pts' = afterStep4DistSq hN pts := by
    rw [afterStep4DistSq_eq, afterStep4DistSq_eq, hd0, hXX, hsDist]
  have hω1 : (runStep5 hN pts').omega1 = (runStep5 hN pts).omega1 := by
    rw [runStep5_omega1_eq, runStep5_omega1_eq]
    change reduceRegion pts' B' .q1 (afterStep4DistSq hN pts') (initialRegion hN pts' .q1) =
      reduceRegion pts B .q1 (afterStep4DistSq hN pts) (initialRegion hN pts .q1)
    rw [hred, hd1, hinit]
  have hω3 : (runStep5 hN pts').omega3 = (runStep5 hN pts).omega3 := by
    rw [runStep5_omega3_eq, runStep5_omega3_eq]
    change reduceRegion pts' B' .q3 (afterStep4DistSq hN pts') (initialRegion hN pts' .q3) =
      reduceRegion pts B .q3 (afterStep4DistSq hN pts) (initialRegion hN pts .q3)
    rw [hred, hd1, hinit]
  have hd2 : (runStep5 hN pts').distSqAfter13 = (runStep5 hN pts).distSqAfter13 := by
    rw [runStep5_distSqAfter13_eq, runStep5_distSqAfter13_eq, hd1, hω1, hω3, hsDist]
  have hω2 : (runStep5 hN pts').omega2 = (runStep5 hN pts).omega2 := by
    rw [runStep5_omega2_eq, runStep5_omega2_eq]
    change reduceRegion pts' B' .q2 (runStep5 hN pts').distSqAfter13 (initialRegion hN pts' .q2) =
      reduceRegion pts B .q2 (runStep5 hN pts).distSqAfter13 (initialRegion hN pts .q2)
    rw [hred, hd2, hinit]
  have hω4 : (runStep5 hN pts').omega4 = (runStep5 hN pts).omega4 := by
    rw [runStep5_omega4_eq, runStep5_omega4_eq]
    change reduceRegion pts' B' .q4 (runStep5 hN pts').distSqAfter13 (initialRegion hN pts' .q4) =
      reduceRegion pts B .q4 (runStep5 hN pts).distSqAfter13 (initialRegion hN pts .q4)
    rw [hred, hd2, hinit]
  have hd3 : (runStep5 hN pts').distSqAfter24 = (runStep5 hN pts).distSqAfter24 := by
    rw [runStep5_distSqAfter24_eq, runStep5_distSqAfter24_eq, hd2, hω2, hω4, hsDist]
  have hpre : fastMaxDistPreprocComparisons pts' = fastMaxDistPreprocComparisons pts := by
    rw [fastMaxDistPreprocComparisons_eq_of_pos hN pts',
      fastMaxDistPreprocComparisons_eq_of_pos hN pts, hext, hXX]
  rw [fastMaxDistComparisons_eq_of_pos hN pts', fastMaxDistComparisons_eq_of_pos hN pts,
    hpre, hω1, hω2, hω3, hω4, hd3]
  simp only [show AABB.ofPts hN pts' = B' from rfl, show AABB.ofPts hN pts = B from rfl,
    hinit, hthresh, hred]

end

end Papers.arxiv_2209_01543
