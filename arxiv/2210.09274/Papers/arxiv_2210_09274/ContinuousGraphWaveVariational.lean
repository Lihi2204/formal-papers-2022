module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei A. Avdonin, Aleksander S. Mikhaylov,
   Victor S. Mikhaylov, Abdon E. Choque-Rivero, "Discretization of the wave equation on a metric
   graph", arXiv:2210.09274, https://arxiv.org/abs/2210.09274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09274.ContinuousGraphWave

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Variational Derivation of the Continuous Metric Graph Wave Problem

Formalization of Hamilton's principle and the Dubois--Reymond variational derivation for the
continuous metric graph wave equation (including Remark 2.1 with vertex point masses) from
Section 2 of Avdonin, Mikhaylov, Mikhaylov, and Choque-Rivero (*Discretization of the wave
equation on a metric graph*, arXiv:2210.09274):

1. **Regularity and admissible variations**: `IsRegularWaveFieldOn`, `IsAdmissibleVariationOn`.
2. **Integration by parts for the first variation**: `sum_vertex_sum_outgoingSpatialDeriv_mul`
   and `continuousFirstVariation_eq`.
3. **Hamilton's variational principle**: `isContinuousWaveSolutionWithMass_of_stationaryAction`
   and `isContinuousWaveSolution_of_stationaryAction`.

## Main declarations

- `Papers.arxiv_2210_09274.IsRegularWaveFieldOn`,
  `Papers.arxiv_2210_09274.IsAdmissibleVariationOn`
- `Papers.arxiv_2210_09274.sum_vertex_sum_outgoingSpatialDeriv_mul`,
  `Papers.arxiv_2210_09274.continuousFirstVariation_eq`
- `Papers.arxiv_2210_09274.isContinuousWaveSolutionWithMass_of_stationaryAction`,
  `Papers.arxiv_2210_09274.isContinuousWaveSolution_of_stationaryAction`

## Source correspondence

- `wileyNJD-AMA.tex` (Section 2, `arXiv:2210.09274`):
  - Integration by parts and Dubois--Reymond variational derivation:
    `continuousFirstVariation_eq`, `isContinuousWaveSolution_of_stationaryAction`.
  - Remark 2.1 (point masses at internal nodes):
    `isContinuousWaveSolutionWithMass_of_stationaryAction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09274

open Filter MeasureTheory Set
open scoped Interval

/-! ### 1. Regularity, Integration by Parts, and Hamilton's Variational Derivation -/

section VariationalDerivation

variable {V BEdge : Type*}

attribute [local instance] instFintypeIncidHalfEdge

/-- Joint $C^2$ space-time regularity of `u` on `[0, ℓ_e] × [t₁, t₂]` and $C^2$ time regularity at
vertices on `[t₁, t₂]`. -/
def IsRegularWaveFieldOn (G : MetricGraph V BEdge Empty)
    (u : ContinuousGraphWaveField G) (t₁ t₂ : ℝ) : Prop :=
  (∀ e : BEdge,
    ContinuousOn (fun p : ℝ × ℝ ↦ u.uEdge e p.1 p.2) (Icc 0 (G.edgeLen e) ×ˢ Icc t₁ t₂) ∧
    (∀ x ∈ Icc 0 (G.edgeLen e), ∀ t ∈ Icc t₁ t₂,
      DifferentiableAt ℝ (fun y ↦ u.uEdge e y t) x ∧
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x ∧
      DifferentiableAt ℝ (u.uEdge e x) t ∧
      DifferentiableAt ℝ (fun s ↦ deriv (u.uEdge e x) s) t) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u.uEdge e y p.2) p.1)
      (Icc 0 (G.edgeLen e) ×ˢ Icc t₁ t₂) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z p.2) y) p.1)
      (Icc 0 (G.edgeLen e) ×ˢ Icc t₁ t₂) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u.uEdge e p.1) p.2)
      (Icc 0 (G.edgeLen e) ×ˢ Icc t₁ t₂) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ deriv (u.uEdge e p.1) s) p.2)
      (Icc 0 (G.edgeLen e) ×ˢ Icc t₁ t₂)) ∧
  (∀ v : V,
    ContinuousOn (u.uVert v) (Icc t₁ t₂) ∧
    (∀ t ∈ Icc t₁ t₂,
      DifferentiableAt ℝ (u.uVert v) t ∧
      DifferentiableAt ℝ (fun s ↦ deriv (u.uVert v) s) t) ∧
    ContinuousOn (fun t ↦ deriv (u.uVert v) t) (Icc t₁ t₂) ∧
    ContinuousOn (fun t ↦ deriv (fun s ↦ deriv (u.uVert v) s) t) (Icc t₁ t₂))

/-- Admissible variation `h` on `[t₁, t₂]`: regular, vertex-continuous, vanishing at `t = t₁` and
`t = t₂`, and vanishing on the boundary `Γ`. -/
def IsAdmissibleVariationOn (G : MetricGraph V BEdge Empty) (Γ : Set V)
    (h : ContinuousGraphWaveField G) (t₁ t₂ : ℝ) : Prop :=
  IsRegularWaveFieldOn G h t₁ t₂ ∧
  IsVertexContinuous G h ∧
  (∀ (e : BEdge) (x : ℝ), x ∈ Icc 0 (G.edgeLen e) →
    h.uEdge e x t₁ = 0 ∧ h.uEdge e x t₂ = 0) ∧
  (∀ v : V, h.uVert v t₁ = 0 ∧ h.uVert v t₂ = 0) ∧
  (∀ v : V, v ∈ Γ → ∀ t ∈ Icc t₁ t₂, h.uVert v t = 0)

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hsum : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext x; simp
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma continuousOn_intervalIntegral_of_continuousOn {f : ℝ → ℝ → ℝ}
    {a b c d : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun t ↦ ∫ x in a..b, f x t) (Icc c d) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hf.norm
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ max M 0) ?_ ?_ ?_ ?_
  · intro t ht
    exact ((hf.comp (Continuous.prodMk continuous_id continuous_const).continuousOn
      fun x hx ↦ ⟨hx, ht⟩).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  · intro t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]
    exact (hM ⟨(x, t), ⟨Ioc_subset_Icc_self hx, ht⟩, rfl⟩).trans (le_max_left _ _)
  · exact integrableOn_const (by simp)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hf.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
      fun t ht ↦ ⟨Ioc_subset_Icc_self hx, ht⟩

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_left {f : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) {t : ℝ} (ht : t ∈ Icc c d) :
    ContinuousOn (fun x ↦ f (x, t)) (Icc a b) :=
  hf.comp (Continuous.prodMk continuous_id continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

private lemma continuousOn_right {f : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) {x : ℝ} (hx : x ∈ Icc a b) :
    ContinuousOn (fun t ↦ f (x, t)) (Icc c d) :=
  hf.comp (Continuous.prodMk continuous_const continuous_id).continuousOn fun _ ht ↦ ⟨hx, ht⟩

/-- Fiber-reindexing identity expressing the sum over vertices of outgoing spatial derivatives
weighted by `h.uVert v t` as the sum over edges of boundary endpoint differences. -/
theorem sum_vertex_sum_outgoingSpatialDeriv_mul (G : MetricGraph V BEdge Empty)
    [Fintype V] [DecidableEq V] [Fintype BEdge]
    (u h : ContinuousGraphWaveField G) (t : ℝ) :
    ∑ v : V, (∑ hd : G.IncidHalfEdge v, outgoingSpatialDeriv G u hd t) * h.uVert v t =
      ∑ e : BEdge, (deriv (fun x ↦ u.uEdge e x t) 0 * h.uVert (G.src e) t -
        deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e) * h.uVert (G.tgt e) t) := by
  have hv : ∀ v : V,
      ∑ hd : G.IncidHalfEdge v, outgoingSpatialDeriv G u hd t =
        (∑ e : BEdge with G.src e = v, deriv (fun x ↦ u.uEdge e x t) 0) +
          ∑ e : BEdge with G.tgt e = v, (-deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e)) := by
    intro v; rw [← Equiv.sum_comp (G.incidHalfEdgeEquivSum v).symm]
    simp only [Fintype.sum_sum_type, G.incidHalfEdgeEquivSum_symm_inl,
      G.incidHalfEdgeEquivSum_symm_inr_inl, G.incidHalfEdgeEquivSum_symm_inr_inr,
      outgoingSpatialDeriv_outEdge, outgoingSpatialDeriv_inEdge]
    have : IsEmpty {r : Empty // G.rayOrigin r = v} := ⟨fun ⟨r, _⟩ ↦ r.elim⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun e ↦ G.src e = v))
          (fun _ ↦ by simp) (fun e ↦ deriv (fun x ↦ u.uEdge e x t) 0),
        ← Finset.sum_subtype (Finset.univ.filter (fun e ↦ G.tgt e = v))
          (fun _ ↦ by simp) (fun e ↦ -deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e))]
  simp_rw [hv, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  have hs1 : ∑ v : V, ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v),
      deriv (fun x ↦ u.uEdge e x t) 0 * h.uVert v t =
    ∑ e : BEdge, deriv (fun x ↦ u.uEdge e x t) 0 * h.uVert (G.src e) t := by
    have hcongr : ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v),
        deriv (fun x ↦ u.uEdge e x t) 0 * h.uVert v t =
      ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v),
        deriv (fun x ↦ u.uEdge e x t) 0 * h.uVert (G.src e) t := fun v ↦
      Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
    simp_rw [hcongr]; exact Finset.sum_fiberwise Finset.univ G.src _
  have hs2 : ∑ v : V, ∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v),
      -deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e) * h.uVert v t =
    ∑ e : BEdge, -deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e) * h.uVert (G.tgt e) t := by
    have hcongr : ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v),
        -deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e) * h.uVert v t =
      ∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v),
        -deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e) * h.uVert (G.tgt e) t := fun v ↦
      Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
    simp_rw [hcongr]; exact Finset.sum_fiberwise Finset.univ G.tgt _
  rw [hs1, hs2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma intervalIntegral_swap_of_continuousOn {f : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d)) :
    (∫ t in c..d, ∫ x in a..b, f x t) = ∫ x in a..b, ∫ t in c..d, f x t := by
  rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hpr : ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioc a b ×ˢ Ioc c d) =
      (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)) :=
    (Measure.prod_restrict (Ioc a b) (Ioc c d)).symm
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [← hpr, ← Measure.volume_eq_prod]
    exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint.swap

/-- Integration-by-parts formula for the first variation $\delta S[u, h]$ along a regular field `u`
and an admissible variation `h` vanishing at `t = t₁`, `t = t₂`, and on the boundary `Γ`. -/
theorem continuousFirstVariation_eq (G : MetricGraph V BEdge Empty)
    [Fintype V] [DecidableEq V] [Fintype BEdge]
    (Γ : Set V) [DecidablePred (· ∈ Γ)] (mass : V → ℝ)
    {u h : ContinuousGraphWaveField G} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hu : IsRegularWaveFieldOn G u t₁ t₂) (hh : IsAdmissibleVariationOn G Γ h t₁ t₂) :
    continuousFirstVariation G mass u h t₁ t₂ =
      -(∫ t in t₁..t₂, ∑ e : BEdge, ∫ x in (0 : ℝ)..G.edgeLen e,
          (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
            deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t) +
        ∫ t in t₁..t₂, ∑ v ∈ Finset.univ.filter (· ∉ Γ),
          ((∑ hd : G.IncidHalfEdge v, outgoingSpatialDeriv G u hd t) -
            mass v * deriv (fun s ↦ deriv (u.uVert v) s) t) * h.uVert v t := by
  obtain ⟨hh_reg, hh_cont, hh_t_edge, hh_t_vert, hh_bdry⟩ := hh
  have h_time_edge : ∀ e : BEdge,
      (∫ t in t₁..t₂, ∫ x in (0 : ℝ)..G.edgeLen e,
        deriv (u.uEdge e x) t * deriv (h.uEdge e x) t) =
      -(∫ t in t₁..t₂, ∫ x in (0 : ℝ)..G.edgeLen e,
        deriv (fun s ↦ deriv (u.uEdge e x) s) t * h.uEdge e x t) := by
    intro e; have hlen := G.edgeLen_nonneg e
    have hc1 : ContinuousOn (Function.uncurry fun x t ↦
        deriv (u.uEdge e x) t * deriv (h.uEdge e x) t) (Icc 0 (G.edgeLen e) ×ˢ Icc t₁ t₂) :=
      (hu.1 e).2.2.2.2.1.mul (hh_reg.1 e).2.2.2.2.1
    have hc2 : ContinuousOn (Function.uncurry fun x t ↦
        deriv (fun s ↦ deriv (u.uEdge e x) s) t * h.uEdge e x t)
        (Icc 0 (G.edgeLen e) ×ˢ Icc t₁ t₂) :=
      (hu.1 e).2.2.2.2.2.mul (hh_reg.1 e).1
    rw [intervalIntegral_swap_of_continuousOn hlen ht hc1,
      intervalIntegral_swap_of_continuousOn hlen ht hc2,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hlen] at hx
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := t₁) (b := t₂)
      (u := fun t ↦ deriv (u.uEdge e x) t)
      (u' := fun t ↦ deriv (fun s ↦ deriv (u.uEdge e x) s) t)
      (v := fun t ↦ h.uEdge e x t) (v' := fun t ↦ deriv (h.uEdge e x) t)
      (fun t hm ↦ (((hu.1 e).2.1 x hx t (Set.uIcc_of_le ht ▸ hm)).2.2.2).hasDerivAt)
      (fun t hm ↦ (((hh_reg.1 e).2.1 x hx t (Set.uIcc_of_le ht ▸ hm)).2.2.1).hasDerivAt)
      ((continuousOn_right (hu.1 e).2.2.2.2.2 hx).intervalIntegrable_of_Icc ht)
      ((continuousOn_right (hh_reg.1 e).2.2.2.2.1 hx).intervalIntegrable_of_Icc ht)
    obtain ⟨ht1, ht2⟩ := hh_t_edge e x hx; rw [hibp, ht1, ht2]; ring
  have h_space_edge : ∀ (e : BEdge) (t : ℝ), t ∈ Icc t₁ t₂ →
      -(∫ x in (0 : ℝ)..G.edgeLen e,
        deriv (fun y ↦ u.uEdge e y t) x * deriv (fun y ↦ h.uEdge e y t) x) =
      (∫ x in (0 : ℝ)..G.edgeLen e,
        deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x * h.uEdge e x t) +
        (deriv (fun x ↦ u.uEdge e x t) 0 * h.uVert (G.src e) t -
          deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e) * h.uVert (G.tgt e) t) := by
    intro e t hm; have hlen := G.edgeLen_nonneg e
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := G.edgeLen e)
      (u := fun x ↦ deriv (fun y ↦ u.uEdge e y t) x)
      (u' := fun x ↦ deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x)
      (v := fun x ↦ h.uEdge e x t) (v' := fun x ↦ deriv (fun y ↦ h.uEdge e y t) x)
      (fun x hx ↦ (((hu.1 e).2.1 x (Set.uIcc_of_le hlen ▸ hx) t hm).2.1).hasDerivAt)
      (fun x hx ↦ (((hh_reg.1 e).2.1 x (Set.uIcc_of_le hlen ▸ hx) t hm).1).hasDerivAt)
      ((continuousOn_left (hu.1 e).2.2.2.1 hm).intervalIntegrable_of_Icc hlen)
      ((continuousOn_left (hh_reg.1 e).2.2.1 hm).intervalIntegrable_of_Icc hlen)
    rw [hibp, (hh_cont t).outEdge e, (hh_cont t).inEdge e]; ring
  have h_time_vert : ∀ v : V,
      (∫ t in t₁..t₂, mass v * deriv (u.uVert v) t * deriv (h.uVert v) t) =
      -(∫ t in t₁..t₂, mass v * deriv (fun s ↦ deriv (u.uVert v) s) t * h.uVert v t) := by
    intro v
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := t₁) (b := t₂)
      (u := fun t ↦ mass v * deriv (u.uVert v) t)
      (u' := fun t ↦ mass v * deriv (fun s ↦ deriv (u.uVert v) s) t)
      (v := h.uVert v) (v' := fun t ↦ deriv (h.uVert v) t)
      (fun t hm ↦ (((hu.2 v).2.1 t (Set.uIcc_of_le ht ▸ hm)).2.hasDerivAt).const_mul (mass v))
      (fun t hm ↦ (((hh_reg.2 v).2.1 t (Set.uIcc_of_le ht ▸ hm)).1.hasDerivAt))
      (((hu.2 v).2.2.2.const_mul (mass v)).intervalIntegrable_of_Icc ht)
      ((hh_reg.2 v).2.2.1.intervalIntegrable_of_Icc ht)
    obtain ⟨ht1, ht2⟩ := hh_t_vert v; rw [hibp, ht1, ht2]; ring
  have hc_et1 : ∀ e : BEdge, ContinuousOn (fun t ↦
      ∫ x in (0 : ℝ)..G.edgeLen e, deriv (u.uEdge e x) t * deriv (h.uEdge e x) t) (Icc t₁ t₂) :=
    fun e ↦ continuousOn_intervalIntegral_of_continuousOn (G.edgeLen_nonneg e)
      ((hu.1 e).2.2.2.2.1.mul (hh_reg.1 e).2.2.2.2.1)
  have hc_ex1 : ∀ e : BEdge, ContinuousOn (fun t ↦
      ∫ x in (0 : ℝ)..G.edgeLen e,
        deriv (fun y ↦ u.uEdge e y t) x * deriv (fun y ↦ h.uEdge e y t) x) (Icc t₁ t₂) :=
    fun e ↦ continuousOn_intervalIntegral_of_continuousOn (G.edgeLen_nonneg e)
      ((hu.1 e).2.2.1.mul (hh_reg.1 e).2.2.1)
  have hc_ett : ∀ e : BEdge, ContinuousOn (fun t ↦
      ∫ x in (0 : ℝ)..G.edgeLen e,
        deriv (fun s ↦ deriv (u.uEdge e x) s) t * h.uEdge e x t) (Icc t₁ t₂) :=
    fun e ↦ continuousOn_intervalIntegral_of_continuousOn (G.edgeLen_nonneg e)
      ((hu.1 e).2.2.2.2.2.mul (hh_reg.1 e).1)
  have hc_exx : ∀ e : BEdge, ContinuousOn (fun t ↦
      ∫ x in (0 : ℝ)..G.edgeLen e,
        deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x * h.uEdge e x t) (Icc t₁ t₂) :=
    fun e ↦ continuousOn_intervalIntegral_of_continuousOn (G.edgeLen_nonneg e)
      ((hu.1 e).2.2.2.1.mul (hh_reg.1 e).1)
  have hc_v1 : ∀ v : V, ContinuousOn (fun t ↦
      mass v * deriv (u.uVert v) t * deriv (h.uVert v) t) (Icc t₁ t₂) :=
    fun v ↦ (continuousOn_const.mul (hu.2 v).2.2.1).mul (hh_reg.2 v).2.2.1
  have hc_v2 : ∀ v : V, ContinuousOn (fun t ↦
      mass v * deriv (fun s ↦ deriv (u.uVert v) s) t * h.uVert v t) (Icc t₁ t₂) :=
    fun v ↦ (continuousOn_const.mul (hu.2 v).2.2.2).mul (hh_reg.2 v).1
  have hc_bdry_e : ∀ e : BEdge, ContinuousOn (fun t ↦
      deriv (fun x ↦ u.uEdge e x t) 0 * h.uVert (G.src e) t -
        deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e) * h.uVert (G.tgt e) t) (Icc t₁ t₂) :=
    fun e ↦
      ((continuousOn_right (hu.1 e).2.2.1 ⟨le_rfl, G.edgeLen_nonneg e⟩).mul
        (hh_reg.2 (G.src e)).1).sub
      ((continuousOn_right (hu.1 e).2.2.1 ⟨G.edgeLen_nonneg e, le_rfl⟩).mul
        (hh_reg.2 (G.tgt e)).1)
  have hc_sub : ∀ e : BEdge, ContinuousOn (fun t ↦
      (∫ x in (0 : ℝ)..G.edgeLen e, deriv (u.uEdge e x) t * deriv (h.uEdge e x) t) -
        ∫ x in (0 : ℝ)..G.edgeLen e,
          deriv (fun y ↦ u.uEdge e y t) x * deriv (fun y ↦ h.uEdge e y t) x) (Icc t₁ t₂) :=
    fun e ↦ (hc_et1 e).sub (hc_ex1 e)
  have hsub_e : ∀ (e : BEdge) (t : ℝ), t ∈ Set.uIcc t₁ t₂ →
      (∫ x in (0 : ℝ)..G.edgeLen e,
        deriv (u.uEdge e x) t * deriv (h.uEdge e x) t -
          deriv (fun y ↦ u.uEdge e y t) x * deriv (fun y ↦ h.uEdge e y t) x) =
      (∫ x in (0 : ℝ)..G.edgeLen e, deriv (u.uEdge e x) t * deriv (h.uEdge e x) t) -
        ∫ x in (0 : ℝ)..G.edgeLen e,
          deriv (fun y ↦ u.uEdge e y t) x * deriv (fun y ↦ h.uEdge e y t) x := by
    intro e t hm; rw [Set.uIcc_of_le ht] at hm; have hlen := G.edgeLen_nonneg e
    exact intervalIntegral.integral_sub
      (((continuousOn_left (hu.1 e).2.2.2.2.1 hm).mul
        (continuousOn_left (hh_reg.1 e).2.2.2.2.1 hm)).intervalIntegrable_of_Icc hlen)
      (((continuousOn_left (hu.1 e).2.2.1 hm).mul
        (continuousOn_left (hh_reg.1 e).2.2.1 hm)).intervalIntegrable_of_Icc hlen)
  have hcongr0 :
      (∫ t in t₁..t₂,
        (∑ e : BEdge, ∫ x in (0 : ℝ)..G.edgeLen e,
          deriv (u.uEdge e x) t * deriv (h.uEdge e x) t -
            deriv (fun y ↦ u.uEdge e y t) x * deriv (fun y ↦ h.uEdge e y t) x) +
        ∑ v : V, mass v * deriv (u.uVert v) t * deriv (h.uVert v) t) =
      ∫ t in t₁..t₂,
        (∑ e : BEdge,
          ((∫ x in (0 : ℝ)..G.edgeLen e, deriv (u.uEdge e x) t * deriv (h.uEdge e x) t) -
            ∫ x in (0 : ℝ)..G.edgeLen e,
              deriv (fun y ↦ u.uEdge e y t) x * deriv (fun y ↦ h.uEdge e y t) x)) +
        ∑ v : V, mass v * deriv (u.uVert v) t * deriv (h.uVert v) t :=
    intervalIntegral.integral_congr fun t hm ↦ by simp_rw [hsub_e _ t hm]
  rw [continuousFirstVariation_def, hcongr0,
    intervalIntegral.integral_add
      ((continuousOn_sum _ fun e _ ↦ hc_sub e).intervalIntegrable_of_Icc ht)
      ((continuousOn_sum _ fun v _ ↦ hc_v1 v).intervalIntegrable_of_Icc ht),
    intervalIntegral_finset_sum _ fun e _ ↦ (hc_sub e).intervalIntegrable_of_Icc ht,
    intervalIntegral_finset_sum _ fun v _ ↦ (hc_v1 v).intervalIntegrable_of_Icc ht]
  have hedge_split : ∀ e : BEdge,
      (∫ t in t₁..t₂, ((∫ x in (0 : ℝ)..G.edgeLen e,
          deriv (u.uEdge e x) t * deriv (h.uEdge e x) t) -
        (∫ x in (0 : ℝ)..G.edgeLen e,
          deriv (fun y ↦ u.uEdge e y t) x * deriv (fun y ↦ h.uEdge e y t) x))) =
      -(∫ t in t₁..t₂, ∫ x in (0 : ℝ)..G.edgeLen e,
          (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
            deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t) +
        ∫ t in t₁..t₂, (deriv (fun x ↦ u.uEdge e x t) 0 * h.uVert (G.src e) t -
          deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e) * h.uVert (G.tgt e) t) := by
    intro e
    rw [intervalIntegral.integral_sub ((hc_et1 e).intervalIntegrable_of_Icc ht)
      ((hc_ex1 e).intervalIntegrable_of_Icc ht), h_time_edge e, sub_eq_add_neg]
    have hneg_ex : -(∫ t in t₁..t₂, ∫ x in (0 : ℝ)..G.edgeLen e,
          deriv (fun y ↦ u.uEdge e y t) x * deriv (fun y ↦ h.uEdge e y t) x) =
        ∫ t in t₁..t₂, ((∫ x in (0 : ℝ)..G.edgeLen e,
            deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x * h.uEdge e x t) +
          (deriv (fun x ↦ u.uEdge e x t) 0 * h.uVert (G.src e) t -
            deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e) * h.uVert (G.tgt e) t)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t hm ↦ h_space_edge e t (Set.uIcc_of_le ht ▸ hm)
    rw [hneg_ex, intervalIntegral.integral_add ((hc_exx e).intervalIntegrable_of_Icc ht)
      ((hc_bdry_e e).intervalIntegrable_of_Icc ht)]
    have h_int_sub :
        (∫ t in t₁..t₂, ∫ x in (0 : ℝ)..G.edgeLen e,
          (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
            deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t) =
        (∫ t in t₁..t₂, ∫ x in (0 : ℝ)..G.edgeLen e,
          deriv (fun s ↦ deriv (u.uEdge e x) s) t * h.uEdge e x t) -
        (∫ t in t₁..t₂, ∫ x in (0 : ℝ)..G.edgeLen e,
          deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x * h.uEdge e x t) := by
      have hc_eq :
          (∫ t in t₁..t₂, ∫ x in (0 : ℝ)..G.edgeLen e,
            (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
              deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t) =
          ∫ t in t₁..t₂,
            ((∫ x in (0 : ℝ)..G.edgeLen e,
                deriv (fun s ↦ deriv (u.uEdge e x) s) t * h.uEdge e x t) -
              (∫ x in (0 : ℝ)..G.edgeLen e,
                deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x * h.uEdge e x t)) := by
        refine intervalIntegral.integral_congr fun t hm ↦ ?_
        rw [Set.uIcc_of_le ht] at hm
        have hlen := G.edgeLen_nonneg e
        have hc_a : ContinuousOn (fun x ↦ deriv (fun s ↦ deriv (u.uEdge e x) s) t * h.uEdge e x t)
            (Icc 0 (G.edgeLen e)) :=
          (continuousOn_left (hu.1 e).2.2.2.2.2 hm).mul (continuousOn_left (hh_reg.1 e).1 hm)
        have hc_b : ContinuousOn
            (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x * h.uEdge e x t)
            (Icc 0 (G.edgeLen e)) :=
          (continuousOn_left (hu.1 e).2.2.2.1 hm).mul (continuousOn_left (hh_reg.1 e).1 hm)
        have hcongr_in :
            (∫ x in (0 : ℝ)..G.edgeLen e,
              (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
                deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t) =
            ∫ x in (0 : ℝ)..G.edgeLen e,
              deriv (fun s ↦ deriv (u.uEdge e x) s) t * h.uEdge e x t -
                deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x * h.uEdge e x t :=
          intervalIntegral.integral_congr fun _ _ ↦ by ring
        rw [hcongr_in,
          intervalIntegral.integral_sub (hc_a.intervalIntegrable_of_Icc hlen)
            (hc_b.intervalIntegrable_of_Icc hlen)]
      rw [hc_eq, intervalIntegral.integral_sub ((hc_ett e).intervalIntegrable_of_Icc ht)
        ((hc_exx e).intervalIntegrable_of_Icc ht)]
    rw [h_int_sub]; ring
  have hc_sub_int : ∀ e : BEdge, ContinuousOn (fun t ↦
      ∫ x in (0 : ℝ)..G.edgeLen e,
        (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
          deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t) (Icc t₁ t₂) :=
    fun e ↦ continuousOn_intervalIntegral_of_continuousOn (G.edgeLen_nonneg e)
      (((hu.1 e).2.2.2.2.2.sub (hu.1 e).2.2.2.1).mul (hh_reg.1 e).1)
  simp_rw [hedge_split, h_time_vert, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [← intervalIntegral_finset_sum _ fun e _ ↦ (hc_sub_int e).intervalIntegrable_of_Icc ht,
    ← intervalIntegral_finset_sum _ fun e _ ↦ (hc_bdry_e e).intervalIntegrable_of_Icc ht,
    ← intervalIntegral_finset_sum _ fun v _ ↦ (hc_v2 v).intervalIntegrable_of_Icc ht]
  have hsum_v :
      (∫ t in t₁..t₂, ∑ e : BEdge,
        (deriv (fun x ↦ u.uEdge e x t) 0 * h.uVert (G.src e) t -
          deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e) * h.uVert (G.tgt e) t)) +
      -(∫ t in t₁..t₂, ∑ v : V,
        mass v * deriv (fun s ↦ deriv (u.uVert v) s) t * h.uVert v t) =
      ∫ t in t₁..t₂, ∑ v ∈ Finset.univ.filter (· ∉ Γ),
        ((∑ hd : G.IncidHalfEdge v, outgoingSpatialDeriv G u hd t) -
          mass v * deriv (fun s ↦ deriv (u.uVert v) s) t) * h.uVert v t := by
    have hc_out : ContinuousOn (fun t ↦
        ∑ v : V, (∑ hd : G.IncidHalfEdge v, outgoingSpatialDeriv G u hd t) * h.uVert v t)
        (Icc t₁ t₂) := by
      rw [show (fun t ↦ ∑ v : V,
          (∑ hd : G.IncidHalfEdge v, outgoingSpatialDeriv G u hd t) * h.uVert v t) =
          fun t ↦ ∑ e : BEdge,
            (deriv (fun x ↦ u.uEdge e x t) 0 * h.uVert (G.src e) t -
              deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e) * h.uVert (G.tgt e) t) from
        funext fun t ↦ sum_vertex_sum_outgoingSpatialDeriv_mul G u h t]
      exact continuousOn_sum _ fun e _ ↦ hc_bdry_e e
    have h_eq1 :
        (∫ t in t₁..t₂, ∑ e : BEdge,
          (deriv (fun x ↦ u.uEdge e x t) 0 * h.uVert (G.src e) t -
            deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e) * h.uVert (G.tgt e) t)) =
        ∫ t in t₁..t₂, ∑ v : V,
          (∑ hd : G.IncidHalfEdge v, outgoingSpatialDeriv G u hd t) * h.uVert v t :=
      intervalIntegral.integral_congr fun t _ ↦
        (sum_vertex_sum_outgoingSpatialDeriv_mul G u h t).symm
    rw [h_eq1, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub (hc_out.intervalIntegrable_of_Icc ht)
        ((continuousOn_sum _ fun v _ ↦ hc_v2 v).intervalIntegrable_of_Icc ht)]
    refine intervalIntegral.integral_congr fun t hm ↦ ?_
    rw [Set.uIcc_of_le ht] at hm
    rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∉ Γ)]
    have h_zero_bdry : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬v ∉ Γ),
        ((∑ hd : G.IncidHalfEdge v, outgoingSpatialDeriv G u hd t) * h.uVert v t -
          mass v * deriv (fun s ↦ deriv (u.uVert v) s) t * h.uVert v t) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hv
      rw [hh_bdry v hv t hm]; ring
    rw [h_zero_bdry, add_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [add_assoc, hsum_v]

private noncomputable def piecewiseIccZero (a b : ℝ) (P : ℝ → ℝ) (x : ℝ) : ℝ :=
  if a ≤ x ∧ x ≤ b then P x else 0

private lemma hasDerivAt_piecewiseIccZero {a b : ℝ} {P P' : ℝ → ℝ} (hab : a < b)
    (hP : ∀ x, HasDerivAt P (P' x) x) (ha : P a = 0) (hb : P b = 0)
    (ha' : P' a = 0) (hb' : P' b = 0) (x : ℝ) :
    HasDerivAt (piecewiseIccZero a b P) (piecewiseIccZero a b P' x) x := by
  rcases lt_trichotomy x a with hxa | rfl | hax
  · rw [show piecewiseIccZero a b P' x = 0 from ite_eq_right fun h ↦ not_lt_of_ge h.1 hxa]
    exact (hasDerivAt_const x 0).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hxa) fun _ hy ↦
        ite_eq_right fun h ↦ not_lt_of_ge h.1 hy)
  · rw [show piecewiseIccZero x b P' x = 0 by simp [piecewiseIccZero, ha'],
      hasDerivAt_iff_tendsto_slope_zero]
    have hPa_lim := hasDerivAt_iff_tendsto_slope_zero.mp (ha' ▸ hP x)
    rw [Metric.tendsto_nhds] at hPa_lim ⊢
    intro ε hε
    filter_upwards [hPa_lim ε hε,
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hab))] with t ht1 ht2
    simp only [mem_Iio] at ht2
    simp only [sub_zero, smul_eq_mul,
      piecewiseIccZero, le_rfl, hab.le, and_self, ↓reduceIte, ha, dist_zero_right,
      Real.norm_eq_abs] at ht1 ⊢
    by_cases hta : x ≤ x + t
    · rw [ite_eq_left ⟨hta, by linarith⟩]; exact ht1
    · rw [ite_eq_right fun h ↦ hta h.1]; simpa using hε
  · rcases lt_trichotomy x b with hxb | rfl | hbx
    · rw [show piecewiseIccZero a b P' x = P' x from ite_eq_left ⟨hax.le, hxb.le⟩]
      exact (hP x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hax hxb) fun y hy ↦ ite_eq_left ⟨hy.1.le, hy.2.le⟩)
    · rw [show piecewiseIccZero a x P' x = 0 by simp [piecewiseIccZero, hb'],
        hasDerivAt_iff_tendsto_slope_zero]
      have hPb_lim := hasDerivAt_iff_tendsto_slope_zero.mp (hb' ▸ hP x)
      rw [Metric.tendsto_nhds] at hPb_lim ⊢
      intro ε hε
      filter_upwards [hPb_lim ε hε,
        nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr (sub_pos.mpr hab)))] with t ht1 ht2
      simp only [mem_Ioi] at ht2
      simp only [sub_zero, smul_eq_mul,
        piecewiseIccZero, hab.le, le_rfl, and_self, ↓reduceIte, hb, dist_zero_right,
        Real.norm_eq_abs] at ht1 ⊢
      by_cases htb : x + t ≤ x
      · rw [ite_eq_left ⟨by linarith, htb⟩]; exact ht1
      · rw [ite_eq_right fun h ↦ htb h.2]; simpa using hε
    · rw [show piecewiseIccZero a b P' x = 0 from ite_eq_right fun h ↦ not_lt_of_ge h.2 hbx]
      exact (hasDerivAt_const x 0).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hbx) fun _ hy ↦
          ite_eq_right fun h ↦ not_lt_of_ge h.2 hy)

private noncomputable def bumpPoly (a b : ℝ) : ℝ → ℝ :=
  piecewiseIccZero a b fun x ↦ (x - a) ^ 3 * (b - x) ^ 3

private noncomputable def bumpPolyD1 (a b : ℝ) : ℝ → ℝ :=
  piecewiseIccZero a b fun x ↦ 3 * (x - a) ^ 2 * (b - x) ^ 3 - 3 * (x - a) ^ 3 * (b - x) ^ 2

private noncomputable def bumpPolyD2 (a b : ℝ) : ℝ → ℝ :=
  piecewiseIccZero a b fun x ↦
    6 * (x - a) * (b - x) ^ 3 - 18 * (x - a) ^ 2 * (b - x) ^ 2 + 6 * (x - a) ^ 3 * (b - x)

private lemma hasDerivAt_bumpPoly {a b : ℝ} (hab : a < b) (x : ℝ) :
    HasDerivAt (bumpPoly a b) (bumpPolyD1 a b x) x := by
  refine hasDerivAt_piecewiseIccZero hab (fun y ↦ ?_) (by simp) (by simp) (by simp) (by simp) x
  convert (((hasDerivAt_id y).sub_const a).pow 3).mul
    (((hasDerivAt_const y b).sub (hasDerivAt_id y)).pow 3) using 1
  · rfl
  · simp only [Pi.sub_apply, Pi.pow_apply, id_eq, Nat.reduceSub, Nat.cast_ofNat]; ring

private lemma hasDerivAt_bumpPolyD1 {a b : ℝ} (hab : a < b) (x : ℝ) :
    HasDerivAt (bumpPolyD1 a b) (bumpPolyD2 a b x) x := by
  refine hasDerivAt_piecewiseIccZero hab (fun y ↦ ?_) (by simp) (by simp) (by simp) (by simp) x
  convert (((((hasDerivAt_id y).sub_const a).pow 2).const_mul 3).mul
      (((hasDerivAt_const y b).sub (hasDerivAt_id y)).pow 3)).sub
    (((((hasDerivAt_id y).sub_const a).pow 3).const_mul 3).mul
      (((hasDerivAt_const y b).sub (hasDerivAt_id y)).pow 2)) using 1
  · rfl
  · simp only [Pi.sub_apply, Pi.pow_apply, id_eq, Nat.reduceSub, Nat.cast_ofNat]; ring

private lemma continuous_bumpPoly {a b : ℝ} (hab : a < b) : Continuous (bumpPoly a b) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_bumpPoly hab x).continuousAt

private lemma continuous_bumpPolyD1 {a b : ℝ} (hab : a < b) : Continuous (bumpPolyD1 a b) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_bumpPolyD1 hab x).continuousAt

private lemma continuous_piecewiseIccZero {a b : ℝ} {P : ℝ → ℝ} (hab : a ≤ b)
    (hP : Continuous P) (ha : P a = 0) (hb : P b = 0) :
    Continuous (piecewiseIccZero a b P) := by
  have h1 : ContinuousOn (piecewiseIccZero a b P) (Iic a ∪ Icc a b) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Icc
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simp [piecewiseIccZero, hab, ha]
      · unfold piecewiseIccZero; exact ite_eq_right fun h ↦ not_lt_of_ge h.1 hlt
    · exact hP.continuousOn.congr fun x hx ↦ by unfold piecewiseIccZero; exact ite_eq_left hx
  have h2 : ContinuousOn (piecewiseIccZero a b P) ((Iic a ∪ Icc a b) ∪ Ici b) := by
    refine ContinuousOn.union_of_isClosed h1 ?_ (isClosed_Iic.union isClosed_Icc) isClosed_Ici
    refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx with rfl | hgt
    · simp [piecewiseIccZero, hab, hb]
    · unfold piecewiseIccZero; exact ite_eq_right fun h ↦ not_lt_of_ge h.2 hgt
  rw [show ((Iic a ∪ Icc a b) ∪ Ici b) = univ by
    ext x; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    rcases le_total x a with hxa | hax
    · exact Or.inl (Or.inl hxa)
    · rcases le_total x b with hxb | hbx
      · exact Or.inl (Or.inr ⟨hax, hxb⟩)
      · exact Or.inr hbx] at h2
  exact continuousOn_univ.mp h2

private lemma continuous_bumpPolyD2 {a b : ℝ} (hab : a < b) : Continuous (bumpPolyD2 a b) :=
  continuous_piecewiseIccZero hab.le (by fun_prop) (by simp) (by simp)

private lemma bumpPoly_of_le_left {a b x : ℝ} (hx : x ≤ a) : bumpPoly a b x = 0 := by
  unfold bumpPoly piecewiseIccZero; split_ifs with h
  · have : x = a := le_antisymm hx h.1; subst this; simp
  · rfl

private lemma bumpPoly_of_ge_right {a b x : ℝ} (hx : b ≤ x) : bumpPoly a b x = 0 := by
  unfold bumpPoly piecewiseIccZero; split_ifs with h
  · have : x = b := le_antisymm h.2 hx; subst this; simp
  · rfl

private lemma integral_pos_of_continuousOn_bump {a b c d : ℝ} {g : ℝ → ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hg : ContinuousOn g (Icc a b))
    (hpos : ∀ x ∈ Icc c d, 0 < g x) :
    0 < ∫ x in a..b, g x * bumpPoly c d x := by
  refine intervalIntegral.integral_pos (hac.trans_lt (hcd.trans_le hdb))
    (hg.mul (continuous_bumpPoly hcd).continuousOn) ?_ ?_
  · intro x _
    by_cases hm : x ∈ Icc c d
    · refine mul_nonneg (hpos x hm).le ?_
      simp only [bumpPoly, piecewiseIccZero, hm.1, hm.2, and_self, ↓reduceIte]
      exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hm.1) 3) (pow_nonneg (sub_nonneg.mpr hm.2) 3)
    · have hb0 : bumpPoly c d x = 0 := by unfold bumpPoly piecewiseIccZero; exact ite_eq_right hm
      rw [hb0, mul_zero]
  · refine ⟨(c + d) / 2, ⟨by linarith, by linarith⟩, mul_pos (hpos _ ⟨by linarith, by linarith⟩) ?_⟩
    simp only [bumpPoly, piecewiseIccZero, show c ≤ (c + d) / 2 by linarith,
      show (c + d) / 2 ≤ d by linarith, and_self, ↓reduceIte]
    exact mul_pos (pow_pos (by linarith) 3) (pow_pos (by linarith) 3)

private noncomputable def smoothCutoff (δ x : ℝ) : ℝ :=
  if x ≤ 0 then 1 else
    piecewiseIccZero 0 δ (fun y ↦ 1 - (y / δ) ^ 3 * (6 * (y / δ) ^ 2 - 15 * (y / δ) + 10)) x

private noncomputable def smoothCutoffD1 (δ x : ℝ) : ℝ :=
  piecewiseIccZero 0 δ (fun y ↦ -30 * (y / δ) ^ 2 * (1 - y / δ) ^ 2 / δ) x

private noncomputable def smoothCutoffD2 (δ x : ℝ) : ℝ :=
  piecewiseIccZero 0 δ (fun y ↦ (-60 * (y / δ) * (1 - y / δ) * (1 - 2 * (y / δ))) / δ ^ 2) x

private lemma hasDerivAt_smoothCutoff {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (smoothCutoff δ) (smoothCutoffD1 δ x) x := by
  let P : ℝ → ℝ := fun z ↦ 1 - (z / δ) ^ 3 * (6 * (z / δ) ^ 2 - 15 * (z / δ) + 10)
  let P' : ℝ → ℝ := fun y ↦ -30 * (y / δ) ^ 2 * (1 - y / δ) ^ 2 / δ
  have hp : ∀ y : ℝ, HasDerivAt P (P' y) y := fun y ↦ by
    have hq : HasDerivAt (fun z ↦ z / δ) (1 / δ) y := (hasDerivAt_id y).div_const δ
    convert (hasDerivAt_const y 1).sub
      ((hq.pow 3).mul ((((hq.pow 2).const_mul 6).sub (hq.const_mul 15)).add_const 10)) using 1
    dsimp [P']; field_simp [hδ.ne']; ring
  have hP0 : P 0 = 1 := by simp [P]
  have hPδ : P δ = 0 := by dsimp [P]; field_simp [hδ.ne']; ring
  have hP'0 : P' 0 = 0 := by simp [P']
  have hP'δ : P' δ = 0 := by simp [P', div_self hδ.ne']
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have hd0 : smoothCutoffD1 δ x = 0 := by
      unfold smoothCutoffD1 piecewiseIccZero
      exact ite_eq_right fun h : 0 ≤ x ∧ x ≤ δ ↦ not_lt_of_ge h.1 hx0
    rw [hd0]
    exact (hasDerivAt_const x 1).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx0) fun y hy ↦ ite_eq_left (le_of_lt hy))
  · have hd0 : smoothCutoffD1 δ 0 = 0 := by simp [smoothCutoffD1, piecewiseIccZero]
    rw [hd0, hasDerivAt_iff_tendsto_slope_zero]
    have hP0_lim := hasDerivAt_iff_tendsto_slope_zero.mp (hP'0 ▸ hp 0)
    rw [Metric.tendsto_nhds] at hP0_lim ⊢
    intro ε hε
    filter_upwards [hP0_lim ε hε,
      nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t ht1 ht2
    simp only [mem_Iio] at ht2
    rw [zero_add, smul_eq_mul, dist_zero_right, Real.norm_eq_abs] at ht1 ⊢
    rcases le_or_gt t 0 with ht0 | htp
    · have hc1 : smoothCutoff δ t = 1 := by unfold smoothCutoff; exact ite_eq_left ht0
      have hc0 : smoothCutoff δ 0 = 1 := by unfold smoothCutoff; exact ite_eq_left le_rfl
      rw [hc1, hc0, sub_self, mul_zero, abs_zero]; exact hε
    · have hct : smoothCutoff δ t = P t := by
        unfold smoothCutoff piecewiseIccZero
        rw [ite_eq_right (not_le_of_gt htp), ite_eq_left ⟨htp.le, ht2.le⟩]
      have hc0 : smoothCutoff δ 0 = P 0 := by
        unfold smoothCutoff; rw [ite_eq_left le_rfl, hP0]
      rwa [hct, hc0]
  · rcases lt_trichotomy x δ with hxδ | rfl | hxδ
    · have hd : smoothCutoffD1 δ x = P' x := by
        unfold smoothCutoffD1 piecewiseIccZero; exact ite_eq_left ⟨hx0.le, hxδ.le⟩
      rw [hd]
      exact (hp x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hx0 hxδ) fun y hy ↦ by
          unfold smoothCutoff piecewiseIccZero
          rw [ite_eq_right (not_le_of_gt hy.1), ite_eq_left ⟨hy.1.le, hy.2.le⟩])
    · have hd0 : smoothCutoffD1 x x = 0 := by
        unfold smoothCutoffD1 piecewiseIccZero; simp [hδ.le, div_self hδ.ne']
      rw [hd0, hasDerivAt_iff_tendsto_slope_zero]
      have hPx_lim := hasDerivAt_iff_tendsto_slope_zero.mp (hP'δ ▸ hp x)
      rw [Metric.tendsto_nhds] at hPx_lim ⊢
      intro ε hε
      filter_upwards [hPx_lim ε hε,
        nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hδ))] with t ht1 ht2
      simp only [mem_Ioi] at ht2
      rw [smul_eq_mul, dist_zero_right, Real.norm_eq_abs] at ht1 ⊢
      have hcx : smoothCutoff x x = 0 := by
        unfold smoothCutoff piecewiseIccZero
        rw [ite_eq_right (not_le_of_gt hδ), ite_eq_left ⟨hδ.le, le_rfl⟩]; exact hPδ
      rcases le_or_gt (x + t) x with htx | htx
      · have hct : smoothCutoff x (x + t) = P (x + t) := by
          unfold smoothCutoff piecewiseIccZero
          rw [ite_eq_right (not_le_of_gt (by linarith)), ite_eq_left ⟨by linarith, htx⟩]
        rw [hct, hcx, ← hPδ]; exact ht1
      · have hct : smoothCutoff x (x + t) = 0 := by
          unfold smoothCutoff piecewiseIccZero
          rw [ite_eq_right (not_le_of_gt (hδ.trans htx)),
            ite_eq_right fun h : 0 ≤ x + t ∧ x + t ≤ x ↦ not_lt_of_ge h.2 htx]
        rw [hct, hcx, sub_self, mul_zero, abs_zero]; exact hε
    · have hd0 : smoothCutoffD1 δ x = 0 := by
        unfold smoothCutoffD1 piecewiseIccZero
        exact ite_eq_right fun h : 0 ≤ x ∧ x ≤ δ ↦ not_lt_of_ge h.2 hxδ
      rw [hd0]
      exact (hasDerivAt_const x 0).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hxδ) fun y hy ↦ by
          unfold smoothCutoff piecewiseIccZero
          rw [ite_eq_right (not_le_of_gt (hδ.trans hy)),
            ite_eq_right fun h : 0 ≤ y ∧ y ≤ δ ↦ not_lt_of_ge h.2 hy])

private lemma hasDerivAt_smoothCutoffD1 {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (smoothCutoffD1 δ) (smoothCutoffD2 δ x) x := by
  refine hasDerivAt_piecewiseIccZero hδ (fun y ↦ ?_) (by simp) (by simp [div_self hδ.ne'])
    (by simp) (by simp [div_self hδ.ne']) x
  have hq : HasDerivAt (fun z ↦ z / δ) (1 / δ) y := (hasDerivAt_id y).div_const δ
  convert (((hq.pow 2).const_mul (-30)).mul (((hasDerivAt_const y 1).sub hq).pow 2)).div_const δ
    using 1
  simp only [Pi.sub_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat]
  field_simp [hδ.ne']; ring

private lemma continuous_smoothCutoff {δ : ℝ} (hδ : 0 < δ) : Continuous (smoothCutoff δ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_smoothCutoff hδ x).continuousAt

private lemma continuous_smoothCutoffD1 {δ : ℝ} (hδ : 0 < δ) : Continuous (smoothCutoffD1 δ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_smoothCutoffD1 hδ x).continuousAt

private lemma continuous_smoothCutoffD2 {δ : ℝ} (hδ : 0 < δ) : Continuous (smoothCutoffD2 δ) :=
  continuous_piecewiseIccZero hδ.le (by fun_prop) (by simp) (by simp [div_self hδ.ne'])

private lemma smoothCutoff_zero (δ : ℝ) : smoothCutoff δ 0 = 1 := by
  unfold smoothCutoff; exact ite_eq_left le_rfl

private lemma smoothCutoff_of_ge {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) : smoothCutoff δ x = 0 := by
  unfold smoothCutoff piecewiseIccZero
  rw [ite_eq_right (not_le_of_gt (hδ.trans_le hx))]
  split_ifs with h
  · have : x = δ := le_antisymm h.2 hx; subst this; simp [div_self hδ.ne']; ring
  · rfl

private lemma smoothCutoff_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ smoothCutoff δ x := by
  unfold smoothCutoff piecewiseIccZero
  split_ifs with h1 h2
  · exact zero_le_one
  · have hq0 : 0 ≤ x / δ := div_nonneg h2.1 hδ.le
    have hq1 : x / δ ≤ 1 := (div_le_one hδ).mpr h2.2
    have hpoly : 1 - (x / δ) ^ 3 * (6 * (x / δ) ^ 2 - 15 * (x / δ) + 10) =
        (1 - x / δ) ^ 3 * (6 * (x / δ) ^ 2 + 3 * (x / δ) + 1) := by ring
    nlinarith [pow_nonneg (sub_nonneg.mpr hq1) 3, sq_nonneg (x / δ)]
  · exact le_rfl

private lemma smoothCutoff_le_one {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : smoothCutoff δ x ≤ 1 := by
  unfold smoothCutoff piecewiseIccZero
  split_ifs with h1 h2
  · exact le_rfl
  · have hq0 : 0 ≤ x / δ := div_nonneg h2.1 hδ.le
    have hq1 : x / δ ≤ 1 := (div_le_one hδ).mpr h2.2
    nlinarith [pow_nonneg hq0 3, sq_nonneg (x / δ - 5 / 4)]
  · exact zero_le_one

private lemma integral_smoothCutoff_le {δ L : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) :
    (∫ x in (0 : ℝ)..L, smoothCutoff δ x) ≤ δ := by
  have hc1 : ContinuousOn (smoothCutoff δ) (Icc 0 δ) := (continuous_smoothCutoff hδ).continuousOn
  have hc2 : ContinuousOn (smoothCutoff δ) (Icc δ L) := (continuous_smoothCutoff hδ).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc1.intervalIntegrable_of_Icc hδ.le)
    (hc2.intervalIntegrable_of_Icc hδL)]
  have h1 : (∫ x in (0 : ℝ)..δ, smoothCutoff δ x) ≤ ∫ _ in (0 : ℝ)..δ, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hδ.le (hc1.intervalIntegrable_of_Icc hδ.le)
      (continuousOn_const.intervalIntegrable_of_Icc hδ.le) fun x _ ↦ smoothCutoff_le_one hδ x
  have h2 : (∫ x in δ..L, smoothCutoff δ x) = 0 := by
    rw [intervalIntegral.integral_congr fun x hx ↦
      smoothCutoff_of_ge hδ (Set.uIcc_of_le hδL ▸ hx).1,
      intervalIntegral.integral_zero]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1
  linarith

private lemma isRegularWaveFieldOn_of_sep {G : MetricGraph V BEdge Empty}
    (f f1 f2 : BEdge → ℝ → ℝ) (g g1 g2 : ℝ → ℝ) (vfun v1 v2 : V → ℝ → ℝ) (t₁ t₂ : ℝ)
    (hf1 : ∀ e x, HasDerivAt (f e) (f1 e x) x) (hf2 : ∀ e x, HasDerivAt (f1 e) (f2 e x) x)
    (hfc : ∀ e, Continuous (f e)) (hfc1 : ∀ e, Continuous (f1 e)) (hfc2 : ∀ e, Continuous (f2 e))
    (hg1 : ∀ t, HasDerivAt g (g1 t) t) (hg2 : ∀ t, HasDerivAt g1 (g2 t) t)
    (hgc : Continuous g) (hgc1 : Continuous g1) (hgc2 : Continuous g2)
    (hv1 : ∀ v t, HasDerivAt (vfun v) (v1 v t) t) (hv2 : ∀ v t, HasDerivAt (v1 v) (v2 v t) t)
    (hvc : ∀ v, Continuous (vfun v)) (hvc1 : ∀ v, Continuous (v1 v))
    (hvc2 : ∀ v, Continuous (v2 v)) :
    IsRegularWaveFieldOn G ⟨fun e x t ↦ f e x * g t, vfun⟩ t₁ t₂ := by
  refine ⟨fun e ↦ ?_, fun v ↦ ⟨(hvc v).continuousOn, fun t _ ↦
    ⟨(hv1 v t).differentiableAt,
      by rw [show (fun s ↦ deriv (vfun v) s) = v1 v from funext fun s ↦ (hv1 v s).deriv]
         exact (hv2 v t).differentiableAt⟩,
    by simp_rw [fun s ↦ (hv1 v s).deriv]; exact (hvc1 v).continuousOn,
    by simp_rw [show (fun s ↦ deriv (vfun v) s) = v1 v from funext fun s ↦ (hv1 v s).deriv,
         fun s ↦ (hv2 v s).deriv]; exact (hvc2 v).continuousOn⟩⟩
  have hbx1 : ∀ x t, deriv (fun y ↦ f e y * g t) x = f1 e x * g t :=
    fun x t ↦ ((hf1 e x).mul_const (g t)).deriv
  have hbt1 : ∀ x t, deriv (fun s ↦ f e x * g s) t = f e x * g1 t :=
    fun x t ↦ ((hg1 t).const_mul (f e x)).deriv
  refine ⟨((hfc e).comp continuous_fst |>.mul (hgc.comp continuous_snd)).continuousOn,
    fun x _ t _ ↦ ⟨((hf1 e x).mul_const (g t)).differentiableAt,
      by rw [show (fun y ↦ deriv (fun z ↦ f e z * g t) y) = fun y ↦ f1 e y * g t from
          funext (hbx1 · t)]
         exact ((hf2 e x).mul_const (g t)).differentiableAt,
      ((hg1 t).const_mul (f e x)).differentiableAt,
      by rw [show (fun s ↦ deriv (fun r ↦ f e x * g r) s) = fun s ↦ f e x * g1 s from
          funext (hbt1 x)]
         exact ((hg2 t).const_mul (f e x)).differentiableAt⟩,
    ?_, ?_, ?_, ?_⟩
  · simp_rw [hbx1]
    exact ((hfc1 e).comp continuous_fst |>.mul (hgc.comp continuous_snd)).continuousOn
  · simp_rw [show ∀ t, (fun y ↦ deriv (fun z ↦ f e z * g t) y) = fun y ↦ f1 e y * g t from
        fun t ↦ funext (hbx1 · t), fun x t ↦ ((hf2 e x).mul_const (g t)).deriv]
    exact ((hfc2 e).comp continuous_fst |>.mul (hgc.comp continuous_snd)).continuousOn
  · simp_rw [hbt1]
    exact ((hfc e).comp continuous_fst |>.mul (hgc1.comp continuous_snd)).continuousOn
  · simp_rw [show ∀ x, (fun s ↦ deriv (fun r ↦ f e x * g r) s) = fun s ↦ f e x * g1 s from
        fun x ↦ funext (hbt1 x), fun x t ↦ ((hg2 t).const_mul (f e x)).deriv]
    exact ((hfc e).comp continuous_fst |>.mul (hgc2.comp continuous_snd)).continuousOn

/-- **Hamilton's variational derivation (including Remark 2.1)**: if `u` is a regular,
vertex-continuous field matching boundary data `f` on `Γ` and initial rest conditions at `t = 0`,
and if the first variation `continuousFirstVariation G mass u h t₁ t₂` vanishes for all admissible
variations `h` on every `[t₁, t₂] ⊂ (0, ∞)`, then `u` satisfies the wave equation on every edge
interior and Newton's nodal balance
`mass v * u_{tt}(v, t) = ∑ h : G.IncidHalfEdge v, outgoingSpatialDeriv G u h t`
at every internal vertex `v ∉ Γ`. -/
theorem isContinuousWaveSolutionWithMass_of_stationaryAction
    (G : MetricGraph V BEdge Empty) [Fintype V] [DecidableEq V] [Fintype BEdge]
    (Γ : Set V) (mass : V → ℝ) (f : V → ℝ → ℝ)
    (u : ContinuousGraphWaveField G)
    (hreg : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → IsRegularWaveFieldOn G u t₁ t₂)
    (hcont : IsVertexContinuous G u)
    (hbdry : ∀ v ∈ Γ, ∀ t : ℝ, 0 < t → u.uVert v t = f v t)
    (hinit : ∀ (e : BEdge) (x : ℝ), x ∈ Icc 0 (G.edgeLen e) →
      u.uEdge e x 0 = 0 ∧ deriv (u.uEdge e x) 0 = 0)
    (hstat : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ →
      ∀ h : ContinuousGraphWaveField G, IsAdmissibleVariationOn G Γ h t₁ t₂ →
        continuousFirstVariation G mass u h t₁ t₂ = 0) :
    IsContinuousWaveSolutionWithMass G Γ mass f u := by
  classical
  refine ⟨?_, hcont, ?_, hbdry, hinit⟩
  · intro e₀ x₀ hx₀ t₀ ht₀
    by_contra hne
    let t₁ := t₀ / 2; let t₂ := t₀ + 1
    have ht₁ : 0 < t₁ := by dsimp [t₁]; linarith
    have ht₁₂ : t₁ < t₂ := by dsimp [t₁, t₂]; linarith
    have ht₀_mem : t₀ ∈ Ioo t₁ t₂ := ⟨by dsimp [t₁]; linarith, by dsimp [t₂]; linarith⟩
    let R : ℝ → ℝ → ℝ := fun x t ↦
      deriv (fun s ↦ deriv (u.uEdge e₀ x) s) t -
        deriv (fun y ↦ deriv (fun z ↦ u.uEdge e₀ z t) y) x
    have hu_reg := hreg t₁ t₂ ht₁ ht₁₂.le
    have hR_cont : ContinuousOn (fun p : ℝ × ℝ ↦ R p.1 p.2)
        (Icc 0 (G.edgeLen e₀) ×ˢ Icc t₁ t₂) :=
      (hu_reg.1 e₀).2.2.2.2.2.sub (hu_reg.1 e₀).2.2.2.1
    have hR_ca : ContinuousAt (fun p : ℝ × ℝ ↦ R p.1 p.2) (x₀, t₀) :=
      hR_cont.continuousAt (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨hx₀, ht₀_mem⟩) fun p hp ↦ ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hR_ca (|R x₀ t₀| / 2)
      (div_pos (abs_pos.mpr hne) zero_lt_two)
    let M := min (δ / 2) (min (min x₀ (G.edgeLen e₀ - x₀)) (min (t₀ - t₁) (t₂ - t₀)))
    have hM : 0 < M := lt_min (half_pos hδ)
      (lt_min (lt_min hx₀.1 (sub_pos.mpr hx₀.2))
        (lt_min (sub_pos.mpr ht₀_mem.1) (sub_pos.mpr ht₀_mem.2)))
    let r := M / 2
    have hr : 0 < r := half_pos hM
    have hr_le : r ≤ M := half_le_self hM.le
    have hM_δ : M ≤ δ / 2 := min_le_left _ _
    have hM_x1 : M ≤ x₀ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hM_x2 : M ≤ G.edgeLen e₀ - x₀ :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hM_t1 : M ≤ t₀ - t₁ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hM_t2 : M ≤ t₂ - t₀ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    let a := x₀ - r; let b := x₀ + r; let τ₁ := t₀ - r; let τ₂ := t₀ + r
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have hbL : b ≤ G.edgeLen e₀ := by dsimp [b]; linarith
    have hτ₁ : t₁ ≤ τ₁ := by dsimp [τ₁]; linarith
    have hτ₂ : τ₂ ≤ t₂ := by dsimp [τ₂]; linarith
    have hab : a < b := by dsimp [a, b]; linarith
    have hτ₁₂ : τ₁ < τ₂ := by dsimp [τ₁, τ₂]; linarith
    have hR_box : ∀ x ∈ Icc a b, ∀ t ∈ Icc τ₁ τ₂, |R x t - R x₀ t₀| < |R x₀ t₀| / 2 := by
      intro x hx t ht
      rw [← Real.dist_eq]
      exact @hδ_ball (x, t) (by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2],
          by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]⟩)
    let h : ContinuousGraphWaveField G :=
      ⟨fun e x t ↦ (if e = e₀ then bumpPoly a b x else 0) * bumpPoly τ₁ τ₂ t, fun _ _ ↦ 0⟩
    have hh_adm : IsAdmissibleVariationOn G Γ h t₁ t₂ := by
      refine ⟨isRegularWaveFieldOn_of_sep (G := G)
          (fun e x ↦ if e = e₀ then bumpPoly a b x else 0)
          (fun e x ↦ if e = e₀ then bumpPolyD1 a b x else 0)
          (fun e x ↦ if e = e₀ then bumpPolyD2 a b x else 0)
          (bumpPoly τ₁ τ₂) (bumpPolyD1 τ₁ τ₂) (bumpPolyD2 τ₁ τ₂)
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) t₁ t₂
          (fun e x ↦ by
            split_ifs
            · exact hasDerivAt_bumpPoly hab x
            · exact hasDerivAt_const x 0)
          (fun e x ↦ by
            split_ifs
            · exact hasDerivAt_bumpPolyD1 hab x
            · exact hasDerivAt_const x 0)
          (fun e ↦ by
            split_ifs
            · exact continuous_bumpPoly hab
            · exact continuous_const)
          (fun e ↦ by
            split_ifs
            · exact continuous_bumpPolyD1 hab
            · exact continuous_const)
          (fun e ↦ by
            split_ifs
            · exact continuous_bumpPolyD2 hab
            · exact continuous_const)
          (hasDerivAt_bumpPoly hτ₁₂) (hasDerivAt_bumpPolyD1 hτ₁₂)
          (continuous_bumpPoly hτ₁₂) (continuous_bumpPolyD1 hτ₁₂) (continuous_bumpPolyD2 hτ₁₂)
          (fun _ t ↦ hasDerivAt_const t 0) (fun _ t ↦ hasDerivAt_const t 0)
          (fun _ ↦ continuous_const) (fun _ ↦ continuous_const) (fun _ ↦ continuous_const),
        ?_, ?_, fun _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ ↦ rfl⟩
      · intro t v hd; cases hd with
        | outEdge e _ =>
          dsimp [h]; split_ifs
          · simp [bumpPoly_of_le_left ha0]
          · exact zero_mul (bumpPoly τ₁ τ₂ t)
        | inEdge e _ =>
          dsimp [h]; split_ifs with he
          · subst he; simp [bumpPoly_of_ge_right hbL]
          · exact zero_mul (bumpPoly τ₁ τ₂ t)
        | ray r _ => exact r.elim
      · intro e x _; dsimp [h]; simp [bumpPoly_of_le_left hτ₁, bumpPoly_of_ge_right hτ₂]
    have hibp := continuousFirstVariation_eq G Γ mass ht₁₂.le hu_reg hh_adm
    rw [hstat t₁ t₂ ht₁ ht₁₂ h hh_adm] at hibp
    have hvert0 :
        (∫ t in t₁..t₂, ∑ v ∈ Finset.univ.filter (· ∉ Γ),
          ((∑ hd : G.IncidHalfEdge v, outgoingSpatialDeriv G u hd t) -
            mass v * deriv (fun s ↦ deriv (u.uVert v) s) t) * h.uVert v t) = 0 := by simp [h]
    rw [hvert0, add_zero, eq_comm, neg_eq_zero] at hibp
    have honly_e0 :
        (∫ t in t₁..t₂, ∑ e : BEdge, ∫ x in (0 : ℝ)..G.edgeLen e,
          (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
            deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t) =
        ∫ t in t₁..t₂, ∫ x in (0 : ℝ)..G.edgeLen e₀,
          (R x t * bumpPoly a b x) * bumpPoly τ₁ τ₂ t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Finset.sum_eq_single e₀]
      · refine intervalIntegral.integral_congr fun x _ ↦ ?_; dsimp [R, h]; simp [mul_assoc]
      · intro e _ hee
        have hzero_e : ∀ x ∈ Set.uIcc (0 : ℝ) (G.edgeLen e),
            (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
              deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t = 0 := by
          intro x _; dsimp [h]; rw [ite_eq_right hee, zero_mul, mul_zero]
        rw [intervalIntegral.integral_congr hzero_e, intervalIntegral.integral_zero]
      · intro hmem; exact (hmem (Finset.mem_univ e₀)).elim
    rw [honly_e0] at hibp
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hneg_prod : ContinuousOn (Function.uncurry fun x t ↦ (-R x t) * bumpPoly a b x)
          (Icc 0 (G.edgeLen e₀) ×ˢ Icc t₁ t₂) :=
        hR_cont.neg.mul ((continuous_bumpPoly hab).comp continuous_fst).continuousOn
      have hpos_int0 : 0 < ∫ t in t₁..t₂,
          (∫ x in (0 : ℝ)..G.edgeLen e₀, (-R x t) * bumpPoly a b x) * bumpPoly τ₁ τ₂ t := by
        refine integral_pos_of_continuousOn_bump hτ₁ hτ₁₂ hτ₂
          (continuousOn_intervalIntegral_of_continuousOn (G.edgeLen_nonneg e₀) hneg_prod)
          fun t ht ↦ integral_pos_of_continuousOn_bump ha0 hab hbL
            (continuousOn_left hR_cont.neg ⟨hτ₁.trans ht.1, ht.2.trans hτ₂⟩) fun x hx ↦ ?_
        have hdiff := hR_box x hx t ht; rw [abs_of_neg hneg, abs_lt] at hdiff; linarith
      have hpos_int : 0 < ∫ t in t₁..t₂, ∫ x in (0 : ℝ)..G.edgeLen e₀,
          ((-R x t) * bumpPoly a b x) * bumpPoly τ₁ τ₂ t := by
        simpa only [intervalIntegral.integral_mul_const] using hpos_int0
      have hneg_eq : (∫ t in t₁..t₂, ∫ x in (0 : ℝ)..G.edgeLen e₀,
          ((-R x t) * bumpPoly a b x) * bumpPoly τ₁ τ₂ t) = 0 := by
        have : ∀ t, (∫ x in (0 : ℝ)..G.edgeLen e₀,
            ((-R x t) * bumpPoly a b x) * bumpPoly τ₁ τ₂ t) =
            -(∫ x in (0 : ℝ)..G.edgeLen e₀,
              (R x t * bumpPoly a b x) * bumpPoly τ₁ τ₂ t) := fun t ↦ by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
        simp_rw [this, intervalIntegral.integral_neg, hibp, neg_zero]
      linarith
    · have hpos_prod : ContinuousOn (Function.uncurry fun x t ↦ R x t * bumpPoly a b x)
          (Icc 0 (G.edgeLen e₀) ×ˢ Icc t₁ t₂) :=
        hR_cont.mul ((continuous_bumpPoly hab).comp continuous_fst).continuousOn
      have hpos_int0 : 0 < ∫ t in t₁..t₂,
          (∫ x in (0 : ℝ)..G.edgeLen e₀, R x t * bumpPoly a b x) * bumpPoly τ₁ τ₂ t := by
        refine integral_pos_of_continuousOn_bump hτ₁ hτ₁₂ hτ₂
          (continuousOn_intervalIntegral_of_continuousOn (G.edgeLen_nonneg e₀) hpos_prod)
          fun t ht ↦ integral_pos_of_continuousOn_bump ha0 hab hbL
            (continuousOn_left hR_cont ⟨hτ₁.trans ht.1, ht.2.trans hτ₂⟩) fun x hx ↦ ?_
        have hdiff := hR_box x hx t ht; rw [abs_of_pos hpos, abs_lt] at hdiff; linarith
      have hpos_int : 0 < ∫ t in t₁..t₂, ∫ x in (0 : ℝ)..G.edgeLen e₀,
          (R x t * bumpPoly a b x) * bumpPoly τ₁ τ₂ t := by
        simpa only [intervalIntegral.integral_mul_const] using hpos_int0
      linarith
  · intro v₀ hv₀ t₀ ht₀
    by_contra hne
    let B : ℝ → ℝ := fun t ↦
      (∑ hd : G.IncidHalfEdge v₀, outgoingSpatialDeriv G u hd t) -
        mass v₀ * deriv (fun s ↦ deriv (u.uVert v₀) s) t
    have hB_ne : B t₀ ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0).symm
    let t₁ := t₀ / 2; let t₂ := t₀ + 1
    have ht₁ : 0 < t₁ := by dsimp [t₁]; linarith
    have ht₁₂ : t₁ < t₂ := by dsimp [t₁, t₂]; linarith
    have ht₀_mem : t₀ ∈ Ioo t₁ t₂ := ⟨by dsimp [t₁]; linarith, by dsimp [t₂]; linarith⟩
    have hu_reg := hreg t₁ t₂ ht₁ ht₁₂.le
    have hB_cont : ContinuousOn B (Icc t₁ t₂) := by
      refine (continuousOn_sum _ fun hd _ ↦ ?_).sub (continuousOn_const.mul (hu_reg.2 v₀).2.2.2)
      cases hd with
      | outEdge e _ => exact continuousOn_right (hu_reg.1 e).2.2.1 ⟨le_rfl, G.edgeLen_nonneg e⟩
      | inEdge e _ => exact (continuousOn_right (hu_reg.1 e).2.2.1 ⟨G.edgeLen_nonneg e, le_rfl⟩).neg
      | ray r _ => exact r.elim
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp
      (hB_cont.continuousAt (Icc_mem_nhds ht₀_mem.1 ht₀_mem.2)) (|B t₀| / 2)
      (div_pos (abs_pos.mpr hB_ne) zero_lt_two)
    let M := min (η / 2) (min (t₀ - t₁) (t₂ - t₀))
    have hM : 0 < M := lt_min (half_pos hη) (lt_min (sub_pos.mpr ht₀_mem.1) (sub_pos.mpr ht₀_mem.2))
    let r := M / 2
    have hr : 0 < r := half_pos hM
    have hr_le : r ≤ M := half_le_self hM.le
    have hM_η : M ≤ η / 2 := min_le_left _ _
    have hM_t1 : M ≤ t₀ - t₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hM_t2 : M ≤ t₂ - t₀ := (min_le_right _ _).trans (min_le_right _ _)
    let τ₁ := t₀ - r; let τ₂ := t₀ + r
    have hτ₁ : t₁ ≤ τ₁ := by dsimp [τ₁]; linarith
    have hτ₂ : τ₂ ≤ t₂ := by dsimp [τ₂]; linarith
    have hτ₁₂ : τ₁ < τ₂ := by dsimp [τ₁, τ₂]; linarith
    have hB_box : ∀ t ∈ Icc τ₁ τ₂, |B t - B t₀| < |B t₀| / 2 := fun t ht ↦ by
      refine hη_ball ?_; rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    let I_B : ℝ := ∫ t in t₁..t₂, B t * bumpPoly τ₁ τ₂ t
    have hIB_ne : I_B ≠ 0 := by
      rcases lt_or_gt_of_ne hB_ne with hneg | hpos
      · have hp : 0 < ∫ t in t₁..t₂, (-B t) * bumpPoly τ₁ τ₂ t :=
          integral_pos_of_continuousOn_bump hτ₁ hτ₁₂ hτ₂ hB_cont.neg fun t ht ↦ by
            have hdiff := hB_box t ht; rw [abs_of_neg hneg, abs_lt] at hdiff; linarith
        have heq : (∫ t in t₁..t₂, (-B t) * bumpPoly τ₁ τ₂ t) = -I_B := by
          dsimp [I_B]; rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
        linarith
      · have hp : 0 < I_B := integral_pos_of_continuousOn_bump hτ₁ hτ₁₂ hτ₂ hB_cont fun t ht ↦ by
          have hdiff := hB_box t ht; rw [abs_of_pos hpos, abs_lt] at hdiff; linarith
        linarith
    have hM_edge : ∀ e : BEdge, ∃ M_e : ℝ, 0 ≤ M_e ∧
        ∀ x ∈ Icc 0 (G.edgeLen e), ∀ t ∈ Icc t₁ t₂,
          |(deriv (fun s ↦ deriv (u.uEdge e x) s) t -
              deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) *
            bumpPoly τ₁ τ₂ t| ≤ M_e := by
      intro e
      have hc : ContinuousOn (fun p : ℝ × ℝ ↦
          (deriv (fun s ↦ deriv (u.uEdge e p.1) s) p.2 -
            deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z p.2) y) p.1) *
            bumpPoly τ₁ τ₂ p.2) (Icc 0 (G.edgeLen e) ×ˢ Icc t₁ t₂) :=
        ((hu_reg.1 e).2.2.2.2.2.sub (hu_reg.1 e).2.2.2.1).mul
          ((continuous_bumpPoly hτ₁₂).comp continuous_snd).continuousOn
      obtain ⟨M_e, hMe⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hc.norm
      refine ⟨max M_e 0, le_max_right _ _, fun x hx t ht ↦ ?_⟩
      rw [← Real.norm_eq_abs]; exact (hMe ⟨(x, t), ⟨hx, ht⟩, rfl⟩).trans (le_max_left _ _)
    choose M_e hMe_nonneg hMe_bound using hM_edge
    let M_tot : ℝ := (t₂ - t₁) * (2 * ∑ e : BEdge, M_e e) + 1
    have hM_tot : 0 < M_tot := by
      have : 0 ≤ ∑ e : BEdge, M_e e := Finset.sum_nonneg fun e _ ↦ hMe_nonneg e
      dsimp [M_tot]; positivity
    obtain ⟨ℓ₀, hℓ₀, hℓ_ge⟩ := G.hasPosInfEdgeLen_of_finite
    let δ : ℝ := min (ℓ₀ / 2) (|I_B| / (2 * M_tot))
    have hδ : 0 < δ := lt_min (by positivity) (div_pos (abs_pos.mpr hIB_ne) (by positivity))
    have hδ_le : ∀ e : BEdge, δ ≤ G.edgeLen e := fun e ↦
      (min_le_left _ _).trans (by linarith [hℓ_ge e])
    let ψ : BEdge → ℝ → ℝ := fun e x ↦
      (if G.src e = v₀ then smoothCutoff δ x else 0) +
        if G.tgt e = v₀ then smoothCutoff δ (G.edgeLen e - x) else 0
    let ψD1 : BEdge → ℝ → ℝ := fun e x ↦
      (if G.src e = v₀ then smoothCutoffD1 δ x else 0) +
        if G.tgt e = v₀ then -smoothCutoffD1 δ (G.edgeLen e - x) else 0
    let ψD2 : BEdge → ℝ → ℝ := fun e x ↦
      (if G.src e = v₀ then smoothCutoffD2 δ x else 0) +
        if G.tgt e = v₀ then smoothCutoffD2 δ (G.edgeLen e - x) else 0
    have hψ_d1 : ∀ e x, HasDerivAt (ψ e) (ψD1 e x) x := fun e x ↦ by
      refine HasDerivAt.add ?_ ?_
      · split_ifs
        · exact hasDerivAt_smoothCutoff hδ x
        · exact hasDerivAt_const x 0
      · split_ifs
        · convert (hasDerivAt_smoothCutoff hδ (G.edgeLen e - x)).scomp x
            ((hasDerivAt_const x (G.edgeLen e)).sub (hasDerivAt_id x)) using 1
          · rfl
          · ring
        · exact hasDerivAt_const x 0
    have hψ_d2 : ∀ e x, HasDerivAt (ψD1 e) (ψD2 e x) x := fun e x ↦ by
      refine HasDerivAt.add ?_ ?_
      · split_ifs
        · exact hasDerivAt_smoothCutoffD1 hδ x
        · exact hasDerivAt_const x 0
      · split_ifs
        · convert ((hasDerivAt_smoothCutoffD1 hδ (G.edgeLen e - x)).scomp x
            ((hasDerivAt_const x (G.edgeLen e)).sub (hasDerivAt_id x))).neg using 1
          · rfl
          · ring
        · exact hasDerivAt_const x 0
    have hψ_c : ∀ e, Continuous (ψ e) := fun e ↦
      continuous_iff_continuousAt.mpr fun x ↦ (hψ_d1 e x).continuousAt
    let h : ContinuousGraphWaveField G :=
      ⟨fun e x t ↦ ψ e x * bumpPoly τ₁ τ₂ t, fun v t ↦ if v = v₀ then bumpPoly τ₁ τ₂ t else 0⟩
    have hh_reg : IsRegularWaveFieldOn G h t₁ t₂ :=
      isRegularWaveFieldOn_of_sep (G := G) ψ ψD1 ψD2
        (bumpPoly τ₁ τ₂) (bumpPolyD1 τ₁ τ₂) (bumpPolyD2 τ₁ τ₂)
        (fun v t ↦ if v = v₀ then bumpPoly τ₁ τ₂ t else 0)
        (fun v t ↦ if v = v₀ then bumpPolyD1 τ₁ τ₂ t else 0)
        (fun v t ↦ if v = v₀ then bumpPolyD2 τ₁ τ₂ t else 0) t₁ t₂
        hψ_d1 hψ_d2 hψ_c
        (fun e ↦ continuous_iff_continuousAt.mpr fun x ↦ (hψ_d2 e x).continuousAt)
        (fun e ↦ show Continuous (ψD2 e) from by
          dsimp [ψD2]
          refine Continuous.add ?_ ?_
          · split_ifs
            · exact continuous_smoothCutoffD2 hδ
            · exact continuous_const
          · split_ifs
            · exact (continuous_smoothCutoffD2 hδ).comp (continuous_const.sub continuous_id)
            · exact continuous_const)
        (hasDerivAt_bumpPoly hτ₁₂) (hasDerivAt_bumpPolyD1 hτ₁₂)
        (continuous_bumpPoly hτ₁₂) (continuous_bumpPolyD1 hτ₁₂) (continuous_bumpPolyD2 hτ₁₂)
        (fun v t ↦ by
          split_ifs
          · exact hasDerivAt_bumpPoly hτ₁₂ t
          · exact hasDerivAt_const t 0)
        (fun v t ↦ by
          split_ifs
          · exact hasDerivAt_bumpPolyD1 hτ₁₂ t
          · exact hasDerivAt_const t 0)
        (fun v ↦ show Continuous (fun t ↦ if v = v₀ then bumpPoly τ₁ τ₂ t else 0) from by
          split_ifs
          · exact continuous_bumpPoly hτ₁₂
          · exact continuous_const)
        (fun v ↦ show Continuous (fun t ↦ if v = v₀ then bumpPolyD1 τ₁ τ₂ t else 0) from by
          split_ifs
          · exact continuous_bumpPolyD1 hτ₁₂
          · exact continuous_const)
        (fun v ↦ show Continuous (fun t ↦ if v = v₀ then bumpPolyD2 τ₁ τ₂ t else 0) from by
          split_ifs
          · exact continuous_bumpPolyD2 hτ₁₂
          · exact continuous_const)
    have hh_adm : IsAdmissibleVariationOn G Γ h t₁ t₂ := by
      refine ⟨hh_reg, ?_, ?_, ?_, ?_⟩
      · intro t v hd; cases hd with
        | outEdge e he =>
          simp only [h, ψ]; subst he
          rw [smoothCutoff_zero δ, sub_zero, smoothCutoff_of_ge hδ (hδ_le e)]
          split_ifs <;> ring
        | inEdge e he =>
          simp only [h, ψ]; subst he
          rw [sub_self, smoothCutoff_zero δ, smoothCutoff_of_ge hδ (hδ_le e)]
          split_ifs <;> ring
        | ray r _ => exact r.elim
      · intro e x _; dsimp [h]; simp [bumpPoly_of_le_left hτ₁, bumpPoly_of_ge_right hτ₂]
      · intro v; dsimp [h]; split_ifs
        · exact ⟨bumpPoly_of_le_left hτ₁, bumpPoly_of_ge_right hτ₂⟩
        · exact ⟨rfl, rfl⟩
      · intro v hv t _; dsimp [h]; rw [ite_eq_right fun hvv : v = v₀ ↦ hv₀ (hvv ▸ hv)]
    have hibp := continuousFirstVariation_eq G Γ mass ht₁₂.le hu_reg hh_adm
    rw [hstat t₁ t₂ ht₁ ht₁₂ h hh_adm] at hibp
    have hvert_only :
        (∫ t in t₁..t₂, ∑ v ∈ Finset.univ.filter (· ∉ Γ),
          ((∑ hd : G.IncidHalfEdge v, outgoingSpatialDeriv G u hd t) -
            mass v * deriv (fun s ↦ deriv (u.uVert v) s) t) * h.uVert v t) = I_B := by
      dsimp [I_B, B]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Finset.sum_eq_single v₀]
      · simp [h]
      · intro v _ hvv; simp [h, hvv]
      · intro hmem; exact (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩)).elim
    have hibp_IB : I_B =
        ∫ t in t₁..t₂, ∑ e : BEdge, ∫ x in (0 : ℝ)..G.edgeLen e,
          (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
            deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t := by
      linarith
    have hrhs_bound :
        |∫ t in t₁..t₂, ∑ e : BEdge, ∫ x in (0 : ℝ)..G.edgeLen e,
          (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
            deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t| ≤
        δ * M_tot := by
      have hc_outer : ContinuousOn (fun t ↦ ∑ e : BEdge, ∫ x in (0 : ℝ)..G.edgeLen e,
          (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
            deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t) (Icc t₁ t₂) :=
        continuousOn_sum _ fun e _ ↦ continuousOn_intervalIntegral_of_continuousOn
          (G.edgeLen_nonneg e)
          (((hu_reg.1 e).2.2.2.2.2.sub (hu_reg.1 e).2.2.2.1).mul
            (((hψ_c e).comp continuous_fst).mul
              ((continuous_bumpPoly hτ₁₂).comp continuous_snd)).continuousOn)
      calc |∫ t in t₁..t₂, ∑ e : BEdge, ∫ x in (0 : ℝ)..G.edgeLen e,
              (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
                deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t|
          ≤ ∫ t in t₁..t₂, |∑ e : BEdge, ∫ x in (0 : ℝ)..G.edgeLen e,
              (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
                deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t| :=
            intervalIntegral.abs_integral_le_integral_abs ht₁₂.le
        _ ≤ ∫ _ in t₁..t₂, (2 * ∑ e : BEdge, M_e e) * δ := by
            refine intervalIntegral.integral_mono_on ht₁₂.le
              (hc_outer.abs.intervalIntegrable_of_Icc ht₁₂.le)
              (continuousOn_const.intervalIntegrable_of_Icc ht₁₂.le) fun t hm ↦ ?_
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ e : BEdge, |∫ x in (0 : ℝ)..G.edgeLen e,
                    (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
                      deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t|
                ≤ ∑ e : BEdge, 2 * M_e e * δ := by
                  refine Finset.sum_le_sum fun e _ ↦ ?_
                  have hlen := G.edgeLen_nonneg e
                  have hc_in := continuousOn_left
                    (((hu_reg.1 e).2.2.2.2.2.sub (hu_reg.1 e).2.2.2.1).mul
                      (((hψ_c e).comp continuous_fst).mul
                        ((continuous_bumpPoly hτ₁₂).comp continuous_snd)).continuousOn) hm
                  have hψ_nonneg : ∀ x, 0 ≤ ψ e x := fun x ↦ by
                    dsimp [ψ]; split_ifs <;> positivity [smoothCutoff_nonneg hδ x,
                      smoothCutoff_nonneg hδ (G.edgeLen e - x)]
                  calc |∫ x in (0 : ℝ)..G.edgeLen e,
                          (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
                            deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t|
                      ≤ ∫ x in (0 : ℝ)..G.edgeLen e,
                          |(deriv (fun s ↦ deriv (u.uEdge e x) s) t -
                            deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t| :=
                        intervalIntegral.abs_integral_le_integral_abs hlen
                    _ ≤ ∫ x in (0 : ℝ)..G.edgeLen e, M_e e * ψ e x := by
                        refine intervalIntegral.integral_mono_on hlen
                          (hc_in.abs.intervalIntegrable_of_Icc hlen)
                          ((continuousOn_const.mul (hψ_c e).continuousOn).intervalIntegrable_of_Icc
                            hlen) fun x hx ↦ ?_
                        have hmul : (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
                            deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t =
                            ((deriv (fun s ↦ deriv (u.uEdge e x) s) t -
                              deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) *
                              bumpPoly τ₁ τ₂ t) * ψ e x := by dsimp [h]; ring
                        rw [hmul, abs_mul, abs_of_nonneg (hψ_nonneg x)]
                        exact mul_le_mul_of_nonneg_right (hMe_bound e x hx t hm) (hψ_nonneg x)
                    _ = M_e e * ∫ x in (0 : ℝ)..G.edgeLen e, ψ e x :=
                        intervalIntegral.integral_const_mul _ _
                    _ ≤ M_e e * (2 * δ) := by
                        refine mul_le_mul_of_nonneg_left ?_ (hMe_nonneg e)
                        dsimp [ψ]
                        rw [intervalIntegral.integral_add
                          (by split_ifs
                              · have hc1 : ContinuousOn (smoothCutoff δ)
                                    (Icc 0 (G.edgeLen e)) :=
                                  (continuous_smoothCutoff hδ).continuousOn
                                exact hc1.intervalIntegrable_of_Icc hlen
                              · exact continuousOn_const.intervalIntegrable_of_Icc hlen)
                          (by split_ifs
                              · have hc_sub : ContinuousOn
                                    (fun x ↦ smoothCutoff δ (G.edgeLen e - x))
                                    (Icc 0 (G.edgeLen e)) :=
                                  ((continuous_smoothCutoff hδ).comp
                                    (continuous_const.sub continuous_id)).continuousOn
                                exact hc_sub.intervalIntegrable_of_Icc hlen
                              · exact continuousOn_const.intervalIntegrable_of_Icc hlen)]
                        have ht1 : (∫ x in (0 : ℝ)..G.edgeLen e,
                            if G.src e = v₀ then smoothCutoff δ x else 0) ≤ δ := by
                          split_ifs
                          · exact integral_smoothCutoff_le hδ (hδ_le e)
                          · simp [hδ.le]
                        have ht2 : (∫ x in (0 : ℝ)..G.edgeLen e,
                            if G.tgt e = v₀ then smoothCutoff δ (G.edgeLen e - x) else 0) ≤ δ := by
                          split_ifs
                          · rw [intervalIntegral.integral_comp_sub_left
                                (smoothCutoff δ) (G.edgeLen e)]
                            simpa using integral_smoothCutoff_le hδ (hδ_le e)
                          · simp [hδ.le]
                        linarith
                    _ = 2 * M_e e * δ := by ring
              _ = (2 * ∑ e : BEdge, M_e e) * δ := by
                  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = (t₂ - t₁) * ((2 * ∑ e : BEdge, M_e e) * δ) := by
            simp [intervalIntegral.integral_const, mul_comm]; ring
        _ ≤ δ * M_tot := by
            have : (t₂ - t₁) * (2 * ∑ e : BEdge, M_e e) ≤ M_tot := by dsimp [M_tot]; linarith
            nlinarith [hδ.le]
    have hδ_bound : δ * M_tot ≤ |I_B| / 2 := by
      calc δ * M_tot ≤ (|I_B| / (2 * M_tot)) * M_tot :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hM_tot.le
        _ = |I_B| / 2 := by field_simp [hM_tot.ne']
    have hIB_pos : 0 < |I_B| := abs_pos.mpr hIB_ne
    have hIB_abs : |I_B| =
        |∫ t in t₁..t₂, ∑ e : BEdge, ∫ x in (0 : ℝ)..G.edgeLen e,
          (deriv (fun s ↦ deriv (u.uEdge e x) s) t -
            deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x) * h.uEdge e x t| :=
      congrArg abs hibp_IB
    linarith

/-- **Hamilton's principle for the massless metric graph wave equation**: when `mass = 0`, any
regular vertex-continuous trajectory satisfying the boundary and initial conditions whose action
has zero first variation along all admissible variations satisfies the direct wave system
`IsContinuousWaveSolution G Γ f u`. -/
theorem isContinuousWaveSolution_of_stationaryAction
    (G : MetricGraph V BEdge Empty) [Fintype V] [DecidableEq V] [Fintype BEdge]
    (Γ : Set V) (f : V → ℝ → ℝ) (u : ContinuousGraphWaveField G)
    (hreg : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → IsRegularWaveFieldOn G u t₁ t₂)
    (hcont : IsVertexContinuous G u)
    (hbdry : ∀ v ∈ Γ, ∀ t : ℝ, 0 < t → u.uVert v t = f v t)
    (hinit : ∀ (e : BEdge) (x : ℝ), x ∈ Icc 0 (G.edgeLen e) →
      u.uEdge e x 0 = 0 ∧ deriv (u.uEdge e x) 0 = 0)
    (hstat : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ →
      ∀ h : ContinuousGraphWaveField G, IsAdmissibleVariationOn G Γ h t₁ t₂ →
        continuousFirstVariation G 0 u h t₁ t₂ = 0) :
    IsContinuousWaveSolution G Γ f u := by
  classical
  exact (isContinuousWaveSolutionWithMass_zero_iff G Γ f u).mp
    (isContinuousWaveSolutionWithMass_of_stationaryAction G Γ 0 f u hreg hcont hbdry hinit hstat)

end VariationalDerivation

end Papers.arxiv_2210_09274
