module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Heerten, Julia Krecklenberg, Christoph
   Thäle, "The proportion of triangles in a class of anisotropic Poisson line tessellations",
   arXiv:2209.14121v1, https://arxiv.org/abs/2209.14121v1, DOI: https://doi.org/10.1017/jpr.2023.45.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14121.TessellationMeasure

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import PaperLib.Probability.PointProcess.PoissonConfigMeasure

/-!
# Palm Triangle-Numerator Mecke Evaluation and `z₁` Integration

This module evaluates `palmCellNumerator P X {c | IsTriangle c}` for any stationary Poisson line
process `X(γ, G)` (`0 < γ`, `NonDegenerateDirectionalMeasure G`) via the three-fold Slivnyak–Mecke
formula on `PointConfig (ℝ × ℝ)` and `d₂ → z₁` integration:

1. `lineIntensityMeasure_triangleAllSidesHittingLines`: perimeter-weighted line intensity
   `Λ (triangleAllSidesHittingLines v₁ v₂ v₃) = (γ / 2)(t₁ λ(θ₁) + t₂ λ(θ₂) + t₃ λ(θ₃))`.
2. `triEdge_vectors_of_admissible`: exact side vectors and lengths of an admissible triangle
   triple `(q₀, q₁, q₂)`.
3. `palmCellNumerator_triangle_eq_integral`: evaluates `palmCellNumerator P X {c | IsTriangle c}` as
   an explicit `(θ₀, θ₁, θ₂)` Bochner integral over `[0, π)³` with `θ₀ < θ₁` and `θ₂ ∉ [θ₀, θ₁]`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2209_14121

/-! ### All-sides triangle hitting intensity -/

private lemma inner_dirVec_normalVec_tri (θ θ' : ℝ) :
    ⟪dirVec θ, normalVec θ'⟫_ℝ = Real.sin (θ - θ') := by
  rw [dirVec_def, normalVec_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp [Real.sin_sub]
  ring

private lemma inner_diff_dirVec_tri {a b : Plane2} {t θ θ' : ℝ}
    (hab : b - a = t • dirVec θ) :
    ⟪b, normalVec θ'⟫_ℝ - ⟪a, normalVec θ'⟫_ℝ = t * Real.sin (θ - θ') := by
  rw [← inner_sub_left, hab, inner_smul_left, starRingEnd_apply, star_trivial,
    inner_dirVec_normalVec_tri]

private lemma volume_uIcc_union_ordered {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    volume (uIcc a b ∪ uIcc b c ∪ uIcc c a) =
      ENNReal.ofReal ((|b - a| + |c - b| + |a - c|) / 2) := by
  have hset : uIcc a b ∪ uIcc b c ∪ uIcc c a = Icc a c := by
    rw [uIcc_of_le hab, uIcc_of_le hbc, uIcc_comm c a, uIcc_of_le (hab.trans hbc)]
    ext y
    simp only [mem_union, mem_Icc]
    exact ⟨by rintro ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> exact ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2⟩⟩
  rw [hset, Real.volume_Icc, abs_of_nonneg (sub_nonneg.mpr hab),
    abs_of_nonneg (sub_nonneg.mpr hbc), abs_of_nonpos (sub_nonpos.mpr (hab.trans hbc))]
  congr 1
  ring

private lemma volume_uIcc_union_uIcc_union_uIcc (x₁ x₂ x₃ : ℝ) :
    volume (uIcc x₁ x₂ ∪ uIcc x₂ x₃ ∪ uIcc x₃ x₁) =
      ENNReal.ofReal ((|x₂ - x₁| + |x₃ - x₂| + |x₁ - x₃|) / 2) := by
  rcases le_total x₁ x₂ with h12 | h21 <;> rcases le_total x₂ x₃ with h23 | h32 <;>
    rcases le_total x₁ x₃ with h13 | h31
  · exact volume_uIcc_union_ordered h12 h23
  · exact volume_uIcc_union_ordered h12 h23
  · have heq : uIcc x₁ x₂ ∪ uIcc x₂ x₃ ∪ uIcc x₃ x₁ = uIcc x₁ x₃ ∪ uIcc x₃ x₂ ∪ uIcc x₂ x₁ := by
      rw [uIcc_comm x₁ x₃, uIcc_comm x₃ x₂, uIcc_comm x₂ x₁]; ac_rfl
    rw [heq, volume_uIcc_union_ordered h13 h32, abs_sub_comm x₂ x₁, abs_sub_comm x₃ x₂,
      abs_sub_comm x₁ x₃]; congr 1; ring
  · have heq : uIcc x₁ x₂ ∪ uIcc x₂ x₃ ∪ uIcc x₃ x₁ = uIcc x₃ x₁ ∪ uIcc x₁ x₂ ∪ uIcc x₂ x₃ := by
      ac_rfl
    rw [heq, volume_uIcc_union_ordered h31 h12]; congr 1; ring
  · have heq : uIcc x₁ x₂ ∪ uIcc x₂ x₃ ∪ uIcc x₃ x₁ = uIcc x₂ x₁ ∪ uIcc x₁ x₃ ∪ uIcc x₃ x₂ := by
      rw [uIcc_comm x₁ x₂, uIcc_comm x₂ x₃, uIcc_comm x₃ x₁]; ac_rfl
    rw [heq, volume_uIcc_union_ordered h21 h13, abs_sub_comm x₁ x₂, abs_sub_comm x₃ x₂,
      abs_sub_comm x₁ x₃]; congr 1; ring
  · have heq : uIcc x₁ x₂ ∪ uIcc x₂ x₃ ∪ uIcc x₃ x₁ = uIcc x₂ x₃ ∪ uIcc x₃ x₁ ∪ uIcc x₁ x₂ := by
      ac_rfl
    rw [heq, volume_uIcc_union_ordered h23 h31]; congr 1; ring
  · exact volume_uIcc_union_ordered (by linarith) (by linarith)
  · have heq : uIcc x₁ x₂ ∪ uIcc x₂ x₃ ∪ uIcc x₃ x₁ = uIcc x₃ x₂ ∪ uIcc x₂ x₁ ∪ uIcc x₁ x₃ := by
      rw [uIcc_comm x₃ x₂, uIcc_comm x₂ x₁, uIcc_comm x₁ x₃]; ac_rfl
    rw [heq, volume_uIcc_union_ordered h32 h21, abs_sub_comm x₂ x₁, abs_sub_comm x₃ x₂,
      abs_sub_comm x₁ x₃]; congr 1; ring

/-- Intensity measure of lines hitting at least one side of a triangle equals
`(γ / 2) * (t₁ λ(θ₁) + t₂ λ(θ₂) + t₃ λ(θ₃))`. -/
theorem lineIntensityMeasure_triangleAllSidesHittingLines
    {γ : ℝ} (hγ : 0 ≤ γ) (G : Measure ℝ) [IsFiniteMeasure G]
    {v₁ v₂ v₃ : Plane2} {t₁ t₂ t₃ θ₁ θ₂ θ₃ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃)
    (h₁ : v₂ - v₁ = t₁ • dirVec θ₁) (h₂ : v₃ - v₂ = t₂ • dirVec θ₂)
    (h₃ : v₁ - v₃ = t₃ • dirVec θ₃) :
    lineIntensityMeasure γ G (triangleAllSidesHittingLines v₁ v₂ v₃) =
      ENNReal.ofReal ((γ / 2) *
        (t₁ * directionalIntensity G θ₁ + t₂ * directionalIntensity G θ₂ +
          t₃ * directionalIntensity G θ₃)) := by
  have hS_meas : MeasurableSet (triangleAllSidesHittingLines v₁ v₂ v₃) :=
    measurableSet_triangleAllSidesHittingLines v₁ v₂ v₃
  rw [lineIntensityMeasure_def, smul_apply, smul_eq_mul, Measure.prod_apply hS_meas]
  have hfiber : ∀ θ : ℝ,
      volume (Prod.mk θ ⁻¹' triangleAllSidesHittingLines v₁ v₂ v₃) =
        if θ ∈ Ico 0 Real.pi then
          ENNReal.ofReal ((t₁ * |Real.sin (θ₁ - θ)| + t₂ * |Real.sin (θ₂ - θ)| +
            t₃ * |Real.sin (θ₃ - θ)|) / 2)
        else 0 := by
    intro θ
    by_cases hθ : θ ∈ Ico 0 Real.pi
    · simp only [hθ, ↓reduceIte]
      have hpre : Prod.mk θ ⁻¹' triangleAllSidesHittingLines v₁ v₂ v₃ =
          uIcc ⟪v₁, normalVec θ⟫_ℝ ⟪v₂, normalVec θ⟫_ℝ ∪
            uIcc ⟪v₂, normalVec θ⟫_ℝ ⟪v₃, normalVec θ⟫_ℝ ∪
            uIcc ⟪v₃, normalVec θ⟫_ℝ ⟪v₁, normalVec θ⟫_ℝ := by
        ext d
        simp [mem_preimage, mem_triangleAllSidesHittingLines_iff, mem_segmentHittingLines_iff, hθ,
          or_assoc]
      rw [hpre, volume_uIcc_union_uIcc_union_uIcc,
        inner_diff_dirVec_tri h₁, inner_diff_dirVec_tri h₂, inner_diff_dirVec_tri h₃,
        abs_mul, abs_mul, abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂, abs_of_nonneg ht₃]
    · simp only [hθ, ↓reduceIte]
      have hpre : Prod.mk θ ⁻¹' triangleAllSidesHittingLines v₁ v₂ v₃ = ∅ := by
        ext d
        simp [mem_preimage, mem_triangleAllSidesHittingLines_iff, mem_segmentHittingLines_iff, hθ]
      rw [hpre, measure_empty]
  simp_rw [hfiber]
  have hrew :
      (∫⁻ θ in Ico 0 Real.pi,
        if θ ∈ Ico 0 Real.pi then
          ENNReal.ofReal ((t₁ * |Real.sin (θ₁ - θ)| + t₂ * |Real.sin (θ₂ - θ)| +
            t₃ * |Real.sin (θ₃ - θ)|) / 2)
        else 0 ∂G) =
      ∫⁻ θ in Ico 0 Real.pi,
        ENNReal.ofReal ((t₁ * |Real.sin (θ₁ - θ)| + t₂ * |Real.sin (θ₂ - θ)| +
          t₃ * |Real.sin (θ₃ - θ)|) / 2) ∂G :=
    setLIntegral_congr_fun measurableSet_Ico fun θ hθ ↦ by simp only [hθ, ↓reduceIte]
  rw [hrew]
  have hint12 :
      IntegrableOn (fun θ ↦ t₁ * |Real.sin (θ₁ - θ)| + t₂ * |Real.sin (θ₂ - θ)|)
        (Ico 0 Real.pi) G :=
    ((integrableOn_abs_sin_sub G θ₁).const_mul t₁).add
      ((integrableOn_abs_sin_sub G θ₂).const_mul t₂)
  have hint3 : IntegrableOn (fun θ ↦ t₃ * |Real.sin (θ₃ - θ)|) (Ico 0 Real.pi) G :=
    (integrableOn_abs_sin_sub G θ₃).const_mul t₃
  have hint :
      IntegrableOn (fun θ ↦
        (t₁ * |Real.sin (θ₁ - θ)| + t₂ * |Real.sin (θ₂ - θ)| +
          t₃ * |Real.sin (θ₃ - θ)|) / 2) (Ico 0 Real.pi) G :=
    (hint12.add hint3).div_const 2
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ by positivity)]
  rw [← ENNReal.ofReal_mul hγ, integral_div, integral_add hint12 hint3,
    integral_add ((integrableOn_abs_sin_sub G θ₁).const_mul t₁)
      ((integrableOn_abs_sin_sub G θ₂).const_mul t₂),
    integral_const_mul, integral_const_mul, integral_const_mul,
    ← directionalIntensity_def G θ₁, ← directionalIntensity_def G θ₂,
    ← directionalIntensity_def G θ₃]
  congr 1; ring

private lemma directionalIntensity_sub_pi (G : Measure ℝ) (θ : ℝ) :
    directionalIntensity G (θ - Real.pi) = directionalIntensity G θ := by
  simpa using (directionalIntensity_add_pi G (θ - Real.pi)).symm

private lemma directionalIntensity_triAngle₂ (G : Measure ℝ) (q₀ q₂ : ℝ × ℝ) :
    directionalIntensity G (triAngle₂ q₀ q₂) = directionalIntensity G q₂.1 := by
  rw [triAngle₂_def]; split_ifs
  · rfl
  · exact directionalIntensity_sub_pi G q₂.1

/-- Side vectors and positive lengths of an admissible triangle triple `(q₀, q₁, q₂)`. -/
lemma triEdge_vectors_of_admissible {q₀ q₁ q₂ : ℝ × ℝ} (h : admissibleTriTriple q₀ q₁ q₂) :
    0 < triSideLen₁ q₀ q₁ q₂ ∧
    0 < triSideLen₁ q₀ q₁ q₂ * Real.sin (q₁.1 - q₀.1) / Real.sin (q₀.1 - triAngle₂ q₀ q₂) ∧
    0 < triSideLen₃ q₀ q₁ q₂ ∧
    triVertex₂ q₀ q₁ q₂ - lineInter q₀ q₁ = triSideLen₁ q₀ q₁ q₂ • dirVec q₁.1 ∧
    triVertex₃ q₀ q₁ q₂ - triVertex₂ q₀ q₁ q₂ =
      (triSideLen₁ q₀ q₁ q₂ * Real.sin (q₁.1 - q₀.1) / Real.sin (q₀.1 - triAngle₂ q₀ q₂)) •
        dirVec (triAngle₂ q₀ q₂) ∧
    lineInter q₀ q₁ - triVertex₃ q₀ q₁ q₂ = triSideLen₃ q₀ q₁ q₂ • dirVec (q₀.1 - Real.pi) := by
  have hz₁ : 0 < triSideLen₁ q₀ q₁ q₂ := h.2.2.2.2.2.2
  have hθ₂ := triAngle₂_mem_Ioo h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  have hsin10 : 0 < Real.sin (q₁.1 - q₀.1) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [h.2.2.2.1])
      (by linarith [h.1.1, h.2.1.2])
  have hsin02 : 0 < Real.sin (q₀.1 - triAngle₂ q₀ q₂) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₂.2])
      (by linarith [hθ₂.1, h.2.1.2, h.2.2.2.1])
  have hz₂ : 0 < triSideLen₁ q₀ q₁ q₂ * Real.sin (q₁.1 - q₀.1) /
      Real.sin (q₀.1 - triAngle₂ q₀ q₂) :=
    div_pos (mul_pos hz₁ hsin10) hsin02
  have hz₃ : 0 < triSideLen₃ q₀ q₁ q₂ := triSideLen₃_pos h
  have hv₁₂ : triVertex₂ q₀ q₁ q₂ - lineInter q₀ q₁ = triSideLen₁ q₀ q₁ q₂ • dirVec q₁.1 := by
    rw [triVertex₂_def]; abel
  have hv₃₁ : lineInter q₀ q₁ - triVertex₃ q₀ q₁ q₂ =
      triSideLen₃ q₀ q₁ q₂ • dirVec (q₀.1 - Real.pi) := by
    rw [triVertex₃_def, show dirVec (q₀.1 - Real.pi) = -dirVec q₀.1 by
      ext i; fin_cases i <;> simp [dirVec_def, Real.cos_sub_pi, Real.sin_sub_pi]]
    simp [smul_neg]
  have hv₂₃ : triVertex₃ q₀ q₁ q₂ - triVertex₂ q₀ q₁ q₂ =
      (triSideLen₁ q₀ q₁ q₂ * Real.sin (q₁.1 - q₀.1) / Real.sin (q₀.1 - triAngle₂ q₀ q₂)) •
        dirVec (triAngle₂ q₀ q₂) := by
    rw [triVertex₃_def, triVertex₂_def, triSideLen₃_def]
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dirVec_def,
        Matrix.cons_val_zero]
      have htrig :
          Real.sin (q₁.1 - triAngle₂ q₀ q₂) * Real.cos q₀.1 -
            Real.sin (q₀.1 - triAngle₂ q₀ q₂) * Real.cos q₁.1 =
          Real.sin (q₁.1 - q₀.1) * Real.cos (triAngle₂ q₀ q₂) := by
        rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
      field_simp [hsin02.ne']; linear_combination triSideLen₁ q₀ q₁ q₂ * htrig
    · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dirVec_def,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have htrig :
          Real.sin (q₁.1 - triAngle₂ q₀ q₂) * Real.sin q₀.1 -
            Real.sin (q₀.1 - triAngle₂ q₀ q₂) * Real.sin q₁.1 =
          Real.sin (q₁.1 - q₀.1) * Real.sin (triAngle₂ q₀ q₂) := by
        rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
      field_simp [hsin02.ne']; linear_combination triSideLen₁ q₀ q₁ q₂ * htrig
  exact ⟨hz₁, hz₂, hz₃, hv₁₂, hv₂₃, hv₃₁⟩

/-- All-sides hitting intensity for an admissible triangle triple `(q₀, q₁, q₂)`. -/
theorem lineIntensityMeasure_triangleAllSidesHittingLines_tri
    {γ : ℝ} (hγ : 0 ≤ γ) (G : Measure ℝ) [IsFiniteMeasure G]
    {q₀ q₁ q₂ : ℝ × ℝ} (h : admissibleTriTriple q₀ q₁ q₂) :
    lineIntensityMeasure γ G
      (triangleAllSidesHittingLines (lineInter q₀ q₁) (triVertex₂ q₀ q₁ q₂)
        (triVertex₃ q₀ q₁ q₂)) =
      ENNReal.ofReal ((γ / 2) *
        (triSideLen₁ q₀ q₁ q₂ * directionalIntensity G q₁.1 +
          (triSideLen₁ q₀ q₁ q₂ * Real.sin (q₁.1 - q₀.1) / Real.sin (q₀.1 - triAngle₂ q₀ q₂)) *
            directionalIntensity G q₂.1 +
          triSideLen₃ q₀ q₁ q₂ * directionalIntensity G q₀.1)) := by
  obtain ⟨hz₁, hz₂, hz₃, hv₁₂, hv₂₃, hv₃₁⟩ := triEdge_vectors_of_admissible h
  have hres := lineIntensityMeasure_triangleAllSidesHittingLines hγ G
    hz₁.le hz₂.le hz₃.le hv₁₂ hv₂₃ hv₃₁
  rwa [directionalIntensity_triAngle₂, directionalIntensity_sub_pi] at hres

/-! ### Joint measurability and three-fold Mecke reduction via `PointConfig` -/

private def triB (n : ℕ) : Set (ℝ × ℝ) :=
  disjointed (fun k : ℕ ↦ Metric.closedBall (0 : ℝ × ℝ) k) n

private lemma measurableSet_triB (n : ℕ) : MeasurableSet (triB n) :=
  MeasurableSet.disjointed (fun _ ↦ measurableSet_closedBall) n

private lemma isBounded_triB (n : ℕ) : Bornology.IsBounded (triB n) :=
  Metric.isBounded_closedBall.subset (disjointed_subset _ n)

private lemma iUnion_triB : (⋃ n, triB n) = univ := by
  simp [triB, iUnion_disjointed]

private lemma pairwise_disjoint_triB : Pairwise fun i j ↦ Disjoint (triB i) (triB j) :=
  disjoint_disjointed _

private def triSOf (q₀ q₁ q₂ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  triangleAllSidesHittingLines (lineInter q₀ q₁) (triVertex₂ q₀ q₁ q₂) (triVertex₃ q₀ q₁ q₂) \
    {q₀, q₁, q₂}

private lemma real_inner_normalVec_tri (v : Plane2) (θ : ℝ) :
    ⟪v, normalVec θ⟫_ℝ = -(v 0) * Real.sin θ + (v 1) * Real.cos θ := by
  rw [normalVec_def, PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

private lemma measurableSet_uIcc_mem_comp {α : Type*} [MeasurableSpace α]
    {a b c : α → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    MeasurableSet {r : α | c r ∈ uIcc (a r) (b r)} := by
  have heq : {r : α | c r ∈ uIcc (a r) (b r)} =
      ({r : α | a r ≤ c r} ∩ {r : α | c r ≤ b r}) ∪
        ({r : α | b r ≤ c r} ∩ {r : α | c r ≤ a r}) := by
    ext r; simp [mem_uIcc]
  rw [heq]
  exact ((measurableSet_le ha hc).inter (measurableSet_le hc hb)).union
    ((measurableSet_le hb hc).inter (measurableSet_le hc ha))

private lemma measurableSet_segmentHittingLines_comp {α : Type*} [MeasurableSpace α]
    {u v : α → Plane2} {q : α → ℝ × ℝ}
    (hu : Measurable u) (hv : Measurable v) (hq : Measurable q) :
    MeasurableSet {r : α | q r ∈ segmentHittingLines (u r) (v r)} := by
  have heq : {r : α | q r ∈ segmentHittingLines (u r) (v r)} =
      {r : α | (q r).1 ∈ Ico 0 Real.pi} ∩
        {r : α | (q r).2 ∈ uIcc ⟪u r, normalVec (q r).1⟫_ℝ ⟪v r, normalVec (q r).1⟫_ℝ} := by
    ext r
    simp [mem_segmentHittingLines_iff]
  rw [heq]
  have hθ : Measurable fun r : α ↦ (q r).1 := measurable_fst.comp hq
  have hd : Measurable fun r : α ↦ (q r).2 := measurable_snd.comp hq
  have hiu : Measurable fun r : α ↦ ⟪u r, normalVec (q r).1⟫_ℝ := by
    simp_rw [real_inner_normalVec_tri]
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp hu).neg.mul
      (Real.measurable_sin.comp hθ)).add
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp hu).mul
      (Real.measurable_cos.comp hθ))
  have hiv : Measurable fun r : α ↦ ⟪v r, normalVec (q r).1⟫_ℝ := by
    simp_rw [real_inner_normalVec_tri]
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp hv).neg.mul
      (Real.measurable_sin.comp hθ)).add
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp hv).mul
      (Real.measurable_cos.comp hθ))
  exact (measurableSet_Ico.preimage hθ).inter (measurableSet_uIcc_mem_comp hiu hiv hd)

private lemma measurable_triAngle₂_of {α : Type*} [MeasurableSpace α]
    {q₀ q₂ : α → ℝ × ℝ} (h0 : Measurable q₀) (h2 : Measurable q₂) :
    Measurable fun r ↦ triAngle₂ (q₀ r) (q₂ r) := by
  simp_rw [triAngle₂_def]
  exact Measurable.ite (measurableSet_lt (measurable_fst.comp h2) (measurable_fst.comp h0))
    (measurable_fst.comp h2) ((measurable_fst.comp h2).sub measurable_const)

private lemma measurable_triDist₂_of {α : Type*} [MeasurableSpace α]
    {q₀ q₂ : α → ℝ × ℝ} (h0 : Measurable q₀) (h2 : Measurable q₂) :
    Measurable fun r ↦ triDist₂ (q₀ r) (q₂ r) := by
  simp_rw [triDist₂_def]
  exact Measurable.ite (measurableSet_lt (measurable_fst.comp h2) (measurable_fst.comp h0))
    (measurable_snd.comp h2) (measurable_snd.comp h2).neg

private lemma measurable_triSideLen₁_of {α : Type*} [MeasurableSpace α]
    {q₀ q₁ q₂ : α → ℝ × ℝ} (h0 : Measurable q₀) (h1 : Measurable q₁) (h2 : Measurable q₂) :
    Measurable fun r ↦ triSideLen₁ (q₀ r) (q₁ r) (q₂ r) := by
  simp_rw [triSideLen₁_def]
  have h1d := measurable_triDist₂_of h0 h2
  have ha := measurable_triAngle₂_of h0 h2
  have hv := measurable_lineInter_of h0 h1
  have hinner : Measurable fun r ↦
      ⟪lineInter (q₀ r) (q₁ r), normalVec (triAngle₂ (q₀ r) (q₂ r))⟫_ℝ := by
    simp_rw [real_inner_normalVec_tri]
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp hv).neg.mul
      (Real.measurable_sin.comp ha)).add
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp hv).mul
      (Real.measurable_cos.comp ha))
  exact (h1d.sub hinner).div (Real.measurable_sin.comp ((measurable_fst.comp h1).sub ha))

private lemma measurable_triVertex₂_of {α : Type*} [MeasurableSpace α]
    {q₀ q₁ q₂ : α → ℝ × ℝ} (h0 : Measurable q₀) (h1 : Measurable q₁) (h2 : Measurable q₂) :
    Measurable fun r ↦ triVertex₂ (q₀ r) (q₁ r) (q₂ r) := by
  simp_rw [triVertex₂_def]
  exact (measurable_lineInter_of h0 h1).add
    ((measurable_triSideLen₁_of h0 h1 h2).smul
      (continuous_dirVec.measurable.comp (measurable_fst.comp h1)))

private lemma measurable_triSideLen₃_of {α : Type*} [MeasurableSpace α]
    {q₀ q₁ q₂ : α → ℝ × ℝ} (h0 : Measurable q₀) (h1 : Measurable q₁) (h2 : Measurable q₂) :
    Measurable fun r ↦ triSideLen₃ (q₀ r) (q₁ r) (q₂ r) := by
  simp_rw [triSideLen₃_def]
  have ha := measurable_triAngle₂_of h0 h2
  exact ((measurable_triSideLen₁_of h0 h1 h2).mul
    (Real.measurable_sin.comp ((measurable_fst.comp h1).sub ha))).div
    (Real.measurable_sin.comp ((measurable_fst.comp h0).sub ha))

private lemma measurable_triVertex₃_of {α : Type*} [MeasurableSpace α]
    {q₀ q₁ q₂ : α → ℝ × ℝ} (h0 : Measurable q₀) (h1 : Measurable q₁) (h2 : Measurable q₂) :
    Measurable fun r ↦ triVertex₃ (q₀ r) (q₁ r) (q₂ r) := by
  simp_rw [triVertex₃_def]
  exact (measurable_lineInter_of h0 h1).add
    ((measurable_triSideLen₃_of h0 h1 h2).smul
      (continuous_dirVec.measurable.comp (measurable_fst.comp h0)))

private lemma measurableSet_triSOf_pair {α : Type*} [MeasurableSpace α]
    {q₀ q₁ q₂ x : α → ℝ × ℝ}
    (h0 : Measurable q₀) (h1 : Measurable q₁) (h2 : Measurable q₂) (hx : Measurable x) :
    MeasurableSet {r : α | x r ∈ triSOf (q₀ r) (q₁ r) (q₂ r)} := by
  have hs12 := measurableSet_segmentHittingLines_comp (measurable_lineInter_of h0 h1)
    (measurable_triVertex₂_of h0 h1 h2) hx
  have hs23 := measurableSet_segmentHittingLines_comp (measurable_triVertex₂_of h0 h1 h2)
    (measurable_triVertex₃_of h0 h1 h2) hx
  have hs31 := measurableSet_segmentHittingLines_comp (measurable_triVertex₃_of h0 h1 h2)
    (measurable_lineInter_of h0 h1) hx
  have hc0 : MeasurableSet {r : α | x r ≠ q₀ r} := (measurableSet_eq_fun hx h0).compl
  have hc1 : MeasurableSet {r : α | x r ≠ q₁ r} := (measurableSet_eq_fun hx h1).compl
  have hc2 : MeasurableSet {r : α | x r ≠ q₂ r} := (measurableSet_eq_fun hx h2).compl
  have hm := ((hs12.union hs23).union hs31).inter ((hc0.inter hc1).inter hc2)
  convert hm using 1
  ext r
  simp only [mem_inter_iff, mem_union, mem_ofPred_eq, triSOf, mem_sdiff,
    mem_triangleAllSidesHittingLines_iff, mem_insert_iff, mem_singleton_iff, not_or]
  tauto

private def triIndPC (p : (Fin 3 → ℝ × ℝ) × PointConfig (ℝ × ℝ)) : ℝ≥0∞ :=
  {r : (Fin 3 → ℝ × ℝ) × PointConfig (ℝ × ℝ) |
    admissibleTriTriple (r.1 0) (r.1 1) (r.1 2) ∧
      (∑' n : ℕ, ∑' y : ↑(r.2.pts ∩ triB n),
        (triSOf (r.1 0) (r.1 1) (r.1 2)).indicator (1 : ℝ × ℝ → ℝ≥0∞) y.1) = 0}.indicator
    (1 : (Fin 3 → ℝ × ℝ) × PointConfig (ℝ × ℝ) → ℝ≥0∞) p

private lemma measurable_triIndPC : Measurable triIndPC := by
  unfold triIndPC
  have hsum : Measurable fun p : (Fin 3 → ℝ × ℝ) × PointConfig (ℝ × ℝ) ↦
      ∑' n : ℕ, ∑' y : ↑(p.2.pts ∩ triB n),
        (triSOf (p.1 0) (p.1 1) (p.1 2)).indicator (1 : ℝ × ℝ → ℝ≥0∞) y.1 := by
    refine Measurable.tsum fun n ↦ ?_
    have hg : Measurable fun p : (Fin 3 → ℝ × ℝ) × (ℝ × ℝ) ↦
        (triSOf (p.1 0) (p.1 1) (p.1 2)).indicator (1 : ℝ × ℝ → ℝ≥0∞) p.2 :=
      Measurable.indicator measurable_const
        (measurableSet_triSOf_pair
          ((measurable_pi_apply 0).comp measurable_fst)
          ((measurable_pi_apply 1).comp measurable_fst)
          ((measurable_pi_apply 2).comp measurable_fst)
          measurable_snd)
    exact measurable_tsum_window_prod (isBounded_triB n) (measurableSet_triB n) hg
  have hm_f : Measurable fun p : (Fin 3 → ℝ × ℝ) × PointConfig (ℝ × ℝ) ↦
      (p.1 0, p.1 1, p.1 2) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk
      (((measurable_pi_apply 1).comp measurable_fst).prodMk
        ((measurable_pi_apply 2).comp measurable_fst))
  have hadm : MeasurableSet {p : (Fin 3 → ℝ × ℝ) × PointConfig (ℝ × ℝ) |
      admissibleTriTriple (p.1 0) (p.1 1) (p.1 2)} :=
    hm_f measurableSet_admissibleTriTriple
  exact Measurable.indicator measurable_const
    (hadm.inter (measurableSet_eq_fun hsum measurable_const))

private lemma tsum_triB_eq_zero_iff (x : Fin 3 → ℝ × ℝ) (η : PointConfig (ℝ × ℝ)) :
    (∑' n : ℕ, ∑' y : ↑(η.pts ∩ triB n),
      (triSOf (x 0) (x 1) (x 2)).indicator (1 : ℝ × ℝ → ℝ≥0∞) y.1) = 0 ↔
    η.pts ∩ triSOf (x 0) (x 1) (x 2) = ∅ := by
  rw [tsum_eq_zero_iff]
  simp_rw [tsum_eq_zero_iff]
  constructor
  · intro h
    rw [eq_empty_iff_forall_notMem]
    intro y ⟨hyη, hyS⟩
    have hyU : y ∈ ⋃ n, triB n := by rw [iUnion_triB]; exact mem_univ y
    obtain ⟨n, hyn⟩ := mem_iUnion.mp hyU
    have h1 := h n ⟨y, hyη, hyn⟩
    simp only [hyS, indicator_of_mem, Pi.one_apply, one_ne_zero] at h1
  · intro h n ⟨y, hyη, _⟩
    have hnot : y ∉ triSOf (x 0) (x 1) (x 2) := fun hyS ↦
      eq_empty_iff_forall_notMem.mp h y ⟨hyη, hyS⟩
    simp only [hnot, indicator_of_notMem, not_false_eq_true]

private lemma triIndPC_eq_iff (x : Fin 3 → ℝ × ℝ) (η : PointConfig (ℝ × ℝ)) :
    triIndPC (x, η) =
      {r : (Fin 3 → ℝ × ℝ) × PointConfig (ℝ × ℝ) |
        admissibleTriTriple (r.1 0) (r.1 1) (r.1 2) ∧
          r.2.pts ∩ triSOf (r.1 0) (r.1 1) (r.1 2) = ∅}.indicator
        (1 : (Fin 3 → ℝ × ℝ) × PointConfig (ℝ × ℝ) → ℝ≥0∞) (x, η) := by
  classical
  have hiff :
      (admissibleTriTriple (x 0) (x 1) (x 2) ∧
        (∑' n : ℕ, ∑' y : ↑(η.pts ∩ triB n),
          (triSOf (x 0) (x 1) (x 2)).indicator (1 : ℝ × ℝ → ℝ≥0∞) y.1) = 0) ↔
      (admissibleTriTriple (x 0) (x 1) (x 2) ∧ η.pts ∩ triSOf (x 0) (x 1) (x 2) = ∅) := by
    rw [tsum_triB_eq_zero_iff]
  dsimp only [triIndPC]
  rw [indicator_apply, indicator_apply]
  simp only [mem_ofPred_eq, Pi.one_apply]
  by_cases h : admissibleTriTriple (x 0) (x 1) (x 2) ∧ η.pts ∩ triSOf (x 0) (x 1) (x 2) = ∅
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp h)),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

private def triTruncMeas (n : ℕ)
    (q : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) × Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  {r : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) × Measure (ℝ × ℝ) | r.2 (triB n) < ∞}.indicator
    (fun r ↦ ∫⁻ x in triB n,
      (triSOf r.1.1.1 r.1.1.2 r.1.2).indicator (1 : ℝ × ℝ → ℝ≥0∞) x ∂r.2) q

private lemma measurable_triTruncMeas (n : ℕ) : Measurable (triTruncMeas n) := by
  have hg : Measurable fun p :
      (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) × (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      (triSOf p.1.1.1 p.1.1.2 p.1.2).indicator (1 : ℝ × ℝ → ℝ≥0∞) p.2.1 :=
    Measurable.indicator measurable_const
      (measurableSet_triSOf_pair measurable_fst.fst.fst measurable_fst.fst.snd
        measurable_fst.snd measurable_snd.fst)
  exact Measure.measurable_indicator_lt_top_setLIntegral_param (measurableSet_triB n) hg

private def triCore (q : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) × Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  {r : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) × Measure (ℝ × ℝ) |
    admissibleTriTriple r.1.1.1 r.1.1.2 r.1.2 ∧ (∑' n : ℕ, triTruncMeas n r) = 0}.indicator
    (1 : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) × Measure (ℝ × ℝ) → ℝ≥0∞) q

private lemma measurable_triCore : Measurable triCore := by
  unfold triCore
  have hsum : Measurable fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) × Measure (ℝ × ℝ) ↦
      ∑' n : ℕ, triTruncMeas n q := Measurable.tsum measurable_triTruncMeas
  have hm_f : Measurable fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) × Measure (ℝ × ℝ) ↦
      (q.1.1.1, q.1.1.2, q.1.2) :=
    measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk measurable_fst.snd)
  have hadm : MeasurableSet {q : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) × Measure (ℝ × ℝ) |
      admissibleTriTriple q.1.1.1 q.1.1.2 q.1.2} :=
    hm_f measurableSet_admissibleTriTriple
  exact Measurable.indicator measurable_const
    (hadm.inter (measurableSet_eq_fun hsum measurable_const))

private def triStep2 (q : ((ℝ × ℝ) × (ℝ × ℝ)) × Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  ∑' n : ℕ, {r : ((ℝ × ℝ) × (ℝ × ℝ)) × Measure (ℝ × ℝ) | r.2 (triB n) < ∞}.indicator
    (fun r ↦ ∫⁻ q₂ in triB n, triCore ((r.1, q₂), r.2) ∂r.2) q

private lemma measurable_triStep2 : Measurable triStep2 := by
  have hterm : ∀ n : ℕ, Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × Measure (ℝ × ℝ) ↦
      {r : ((ℝ × ℝ) × (ℝ × ℝ)) × Measure (ℝ × ℝ) | r.2 (triB n) < ∞}.indicator
        (fun r ↦ ∫⁻ q₂ in triB n, triCore ((r.1, q₂), r.2) ∂r.2) q := fun n ↦
    Measure.measurable_indicator_lt_top_setLIntegral_param (measurableSet_triB n)
      (measurable_triCore.comp
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))
  exact Measurable.tsum hterm

private def triStep1 (q : (ℝ × ℝ) × Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  ∑' n : ℕ, {r : (ℝ × ℝ) × Measure (ℝ × ℝ) | r.2 (triB n) < ∞}.indicator
    (fun r ↦ ∫⁻ q₁ in triB n, triStep2 ((r.1, q₁), r.2) ∂r.2) q

private lemma measurable_triStep1 : Measurable triStep1 := by
  have hterm : ∀ n : ℕ, Measurable fun q : (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      {r : (ℝ × ℝ) × Measure (ℝ × ℝ) | r.2 (triB n) < ∞}.indicator
        (fun r ↦ ∫⁻ q₁ in triB n, triStep2 ((r.1, q₁), r.2) ∂r.2) q := fun n ↦
    Measure.measurable_indicator_lt_top_setLIntegral_param (measurableSet_triB n)
      (measurable_triStep2.comp
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))
  exact Measurable.tsum hterm

private def triStep0 (μ : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  ∑' n : ℕ, {ν : Measure (ℝ × ℝ) | ν (triB n) < ∞}.indicator
    (fun ν ↦ ∫⁻ q₀ in triB n, triStep1 (q₀, ν) ∂ν) μ

private lemma measurable_triStep0 : Measurable triStep0 := by
  have hterm : ∀ n : ℕ, Measurable fun μ : Measure (ℝ × ℝ) ↦
      {ν : Measure (ℝ × ℝ) | ν (triB n) < ∞}.indicator
        (fun ν ↦ ∫⁻ q₀ in triB n, triStep1 (q₀, ν) ∂ν) μ := fun n ↦
    Measure.measurable_indicator_lt_top_setLIntegral (measurableSet_triB n)
      (measurable_triStep1.comp (measurable_fst.prodMk measurable_snd))
  exact Measurable.tsum hterm

private lemma tsum_setLIntegral_triB (μ : Measure (ℝ × ℝ)) (g : ℝ × ℝ → ℝ≥0∞) :
    (∑' n : ℕ, ∫⁻ x in triB n, g x ∂μ) = ∫⁻ x, g x ∂μ := by
  rw [← lintegral_iUnion (fun n ↦ measurableSet_triB n) pairwise_disjoint_triB g, iUnion_triB,
    Measure.restrict_univ]

private lemma triSetMeas_eq_of_isLocallyFinite (μ : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure μ]
    (q₀ q₁ q₂ : ℝ × ℝ) :
    (∑' n : ℕ, triTruncMeas n (((q₀, q₁), q₂), μ)) = μ (triSOf q₀ q₁ q₂) := by
  have hfin : ∀ n, μ (triB n) < ∞ := fun n ↦ (isBounded_triB n).measure_lt_top
  have hterm : ∀ n, triTruncMeas n (((q₀, q₁), q₂), μ) =
      ∫⁻ x in triB n, (triSOf q₀ q₁ q₂).indicator (1 : ℝ × ℝ → ℝ≥0∞) x ∂μ := fun n ↦ by
    dsimp only [triTruncMeas]
    rw [indicator_of_mem (show (((q₀, q₁), q₂), μ) ∈ {r | r.2 (triB n) < ∞} from hfin n)]
  simp_rw [hterm, tsum_setLIntegral_triB]
  have hS : MeasurableSet (triSOf q₀ q₁ q₂) :=
    measurableSet_triSOf_pair measurable_const measurable_const measurable_const measurable_id
  exact lintegral_indicator_one hS

private lemma triStep0_eq_of_isLocallyFinite (μ : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure μ] :
    triStep0 μ = ∫⁻ q₀, ∫⁻ q₁, ∫⁻ q₂, admissibleTriIndicator μ q₀ q₁ q₂ ∂μ ∂μ ∂μ := by
  classical
  have hfin : ∀ n, μ (triB n) < ∞ := fun n ↦ (isBounded_triB n).measure_lt_top
  have hcore : ∀ q₀ q₁ q₂, triCore (((q₀, q₁), q₂), μ) = admissibleTriIndicator μ q₀ q₁ q₂ := by
    intro q₀ q₁ q₂
    simp only [triCore, triSetMeas_eq_of_isLocallyFinite, admissibleTriIndicator_def, triSOf,
      indicator_apply, mem_ofPred_eq, Pi.one_apply]
  have hstep2 : ∀ q₀ q₁, triStep2 ((q₀, q₁), μ) =
      ∫⁻ q₂, admissibleTriIndicator μ q₀ q₁ q₂ ∂μ := fun q₀ q₁ ↦ by
    dsimp only [triStep2]
    have hterm : ∀ n,
        {r : ((ℝ × ℝ) × (ℝ × ℝ)) × Measure (ℝ × ℝ) | r.2 (triB n) < ∞}.indicator
          (fun r ↦ ∫⁻ q₂ in triB n, triCore ((r.1, q₂), r.2) ∂r.2) ((q₀, q₁), μ) =
        ∫⁻ q₂ in triB n, triCore (((q₀, q₁), q₂), μ) ∂μ := fun n ↦
      indicator_of_mem (show ((q₀, q₁), μ) ∈ {r | r.2 (triB n) < ∞} from hfin n) _
    simp_rw [hterm, tsum_setLIntegral_triB, hcore]
  have hstep1 : ∀ q₀, triStep1 (q₀, μ) =
      ∫⁻ q₁, ∫⁻ q₂, admissibleTriIndicator μ q₀ q₁ q₂ ∂μ ∂μ := fun q₀ ↦ by
    dsimp only [triStep1]
    have hterm : ∀ n,
        {r : (ℝ × ℝ) × Measure (ℝ × ℝ) | r.2 (triB n) < ∞}.indicator
          (fun r ↦ ∫⁻ q₁ in triB n, triStep2 ((r.1, q₁), r.2) ∂r.2) (q₀, μ) =
        ∫⁻ q₁ in triB n, triStep2 ((q₀, q₁), μ) ∂μ := fun n ↦
      indicator_of_mem (show (q₀, μ) ∈ {r | r.2 (triB n) < ∞} from hfin n) _
    simp_rw [hterm, tsum_setLIntegral_triB, hstep2]
  dsimp only [triStep0]
  have hterm0 : ∀ n,
      {ν : Measure (ℝ × ℝ) | ν (triB n) < ∞}.indicator
        (fun ν ↦ ∫⁻ q₀ in triB n, triStep1 (q₀, ν) ∂ν) μ =
      ∫⁻ q₀ in triB n, triStep1 (q₀, μ) ∂μ := fun n ↦
    indicator_of_mem (show μ ∈ {ν : Measure (ℝ × ℝ) | ν (triB n) < ∞} from hfin n) _
  simp_rw [hterm0, tsum_setLIntegral_triB, hstep1]

private lemma triStep0_toMeasure_eq_tsum (η : PointConfig (ℝ × ℝ)) :
    triStep0 η.toMeasure = ∑' x : distinctTuples 3 η.pts, triIndPC (x.1, η) := by
  classical
  have hfin : ∀ n, η.toMeasure (triB n) < ∞ := fun n ↦ (isBounded_triB n).measure_lt_top
  have hm_core : ∀ q₀ q₁, Measurable fun q₂ ↦ triCore (((q₀, q₁), q₂), η.toMeasure) :=
    fun q₀ q₁ ↦ measurable_triCore.comp
      (((measurable_const.prodMk measurable_const).prodMk measurable_id).prodMk measurable_const)
  have hm_step2 : ∀ q₀, Measurable fun q₁ ↦ triStep2 ((q₀, q₁), η.toMeasure) := fun q₀ ↦
    measurable_triStep2.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hm_step1 : Measurable fun q₀ ↦ triStep1 (q₀, η.toMeasure) :=
    measurable_triStep1.comp (measurable_id.prodMk measurable_const)
  have h0 : triStep0 η.toMeasure = ∑' y₀ : η.pts, triStep1 (y₀.1, η.toMeasure) := by
    dsimp only [triStep0]
    have hterm : ∀ n,
        {ν : Measure (ℝ × ℝ) | ν (triB n) < ∞}.indicator
          (fun ν ↦ ∫⁻ q₀ in triB n, triStep1 (q₀, ν) ∂ν) η.toMeasure =
        ∫⁻ q₀ in triB n, triStep1 (q₀, η.toMeasure) ∂η.toMeasure := fun n ↦
      indicator_of_mem (show η.toMeasure ∈ {ν : Measure (ℝ × ℝ) | ν (triB n) < ∞} from hfin n) _
    simp_rw [hterm, tsum_setLIntegral_triB, η.lintegral_toMeasure hm_step1]
  have h1 : ∀ q₀, triStep1 (q₀, η.toMeasure) =
      ∑' y₁ : η.pts, triStep2 ((q₀, y₁.1), η.toMeasure) := fun q₀ ↦ by
    dsimp only [triStep1]
    have hterm : ∀ n,
        {r : (ℝ × ℝ) × Measure (ℝ × ℝ) | r.2 (triB n) < ∞}.indicator
          (fun r ↦ ∫⁻ q₁ in triB n, triStep2 ((r.1, q₁), r.2) ∂r.2) (q₀, η.toMeasure) =
        ∫⁻ q₁ in triB n, triStep2 ((q₀, q₁), η.toMeasure) ∂η.toMeasure := fun n ↦
      indicator_of_mem (show (q₀, η.toMeasure) ∈ {r | r.2 (triB n) < ∞} from hfin n) _
    simp_rw [hterm, tsum_setLIntegral_triB, η.lintegral_toMeasure (hm_step2 q₀)]
  have h2 : ∀ q₀ q₁, triStep2 ((q₀, q₁), η.toMeasure) =
      ∑' y₂ : η.pts, triCore (((q₀, q₁), y₂.1), η.toMeasure) := fun q₀ q₁ ↦ by
    dsimp only [triStep2]
    have hterm : ∀ n,
        {r : ((ℝ × ℝ) × (ℝ × ℝ)) × Measure (ℝ × ℝ) | r.2 (triB n) < ∞}.indicator
          (fun r ↦ ∫⁻ q₂ in triB n, triCore ((r.1, q₂), r.2) ∂r.2) ((q₀, q₁), η.toMeasure) =
        ∫⁻ q₂ in triB n, triCore (((q₀, q₁), q₂), η.toMeasure) ∂η.toMeasure := fun n ↦
      indicator_of_mem (show ((q₀, q₁), η.toMeasure) ∈ {r | r.2 (triB n) < ∞} from hfin n) _
    simp_rw [hterm, tsum_setLIntegral_triB, η.lintegral_toMeasure (hm_core q₀ q₁)]
  have hcore : ∀ q₀ q₁ q₂,
      triCore (((q₀, q₁), q₂), η.toMeasure) = triIndPC (![q₀, q₁, q₂], η) := by
    intro q₀ q₁ q₂
    have hS : MeasurableSet (triSOf q₀ q₁ q₂) :=
      measurableSet_triSOf_pair measurable_const measurable_const measurable_const measurable_id
    rw [triCore, triIndPC_eq_iff, indicator_apply, indicator_apply]
    simp only [mem_ofPred_eq, Pi.one_apply, triSetMeas_eq_of_isLocallyFinite, η.toMeasure_apply hS,
      ENat.toENNReal_eq_zero, encard_eq_zero]
    split_ifs <;> simp_all
  rw [h0]
  simp_rw [h1, h2, hcore]
  rw [show (∑' y₀ : η.pts, ∑' y₁ : η.pts, ∑' y₂ : η.pts, triIndPC (![y₀.1, y₁.1, y₂.1], η)) =
      ∑' p : η.pts × η.pts × η.pts, triIndPC (![p.1.1, p.2.1.1, p.2.2.1], η) by
    rw [tsum_prod']
    refine tsum_congr fun y₀ ↦ ?_
    rw [tsum_prod']]
  let inj : distinctTuples 3 η.pts → η.pts × η.pts × η.pts := fun x ↦
    (⟨x.1 0, (mem_distinctTuples_iff.mp x.2).2 ⟨0, rfl⟩⟩,
     ⟨x.1 1, (mem_distinctTuples_iff.mp x.2).2 ⟨1, rfl⟩⟩,
     ⟨x.1 2, (mem_distinctTuples_iff.mp x.2).2 ⟨2, rfl⟩⟩)
  have hinj : Function.Injective inj := by
    intro x y hxy
    apply Subtype.ext
    funext i
    fin_cases i
    · exact congrArg (fun p : η.pts × η.pts × η.pts ↦ p.1.1) hxy
    · exact congrArg (fun p : η.pts × η.pts × η.pts ↦ p.2.1.1) hxy
    · exact congrArg (fun p : η.pts × η.pts × η.pts ↦ p.2.2.1) hxy
  have hzero : ∀ p : η.pts × η.pts × η.pts, p ∉ range inj →
      triIndPC (![p.1.1, p.2.1.1, p.2.2.1], η) = 0 := by
    intro ⟨y₀, y₁, y₂⟩ hnot
    rw [triIndPC_eq_iff]
    refine indicator_of_notMem ?_ _
    rintro ⟨hadm, _⟩
    exfalso
    apply hnot
    have h01 : y₀.1 ≠ y₁.1 := fun heq ↦
      ne_of_lt hadm.2.2.2.1 (congrArg Prod.fst heq)
    have h02 : y₀.1 ≠ y₂.1 := fun heq ↦
      hadm.2.2.2.2.1 (by rw [← heq]; exact ⟨le_rfl, hadm.2.2.2.1.le⟩)
    have h12 : y₁.1 ≠ y₂.1 := fun heq ↦
      hadm.2.2.2.2.1 (by rw [← heq]; exact ⟨hadm.2.2.2.1.le, le_rfl⟩)
    have hmem : ![y₀.1, y₁.1, y₂.1] ∈ distinctTuples 3 η.pts := by
      rw [mem_distinctTuples_iff]
      refine ⟨fun i j hij ↦ ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp_all
      · rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp [y₀.2, y₁.2, y₂.2]
    exact ⟨⟨![y₀.1, y₁.1, y₂.1], hmem⟩, rfl⟩
  rw [← hinj.tsum_eq (Function.support_subset_iff'.mpr hzero)]
  refine tsum_congr fun x ↦ ?_
  have hx : ![x.1 0, x.1 1, x.1 2] = x.1 := by
    funext i; fin_cases i <;> rfl
  rw [hx]

private lemma expNeg_ofReal_eq {t : ℝ} (ht : 0 ≤ t) :
    (ENNReal.expNeg (ENNReal.ofReal t) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-t)) := by
  have ht_eq : ENNReal.ofReal t = (Real.toNNReal t : ℝ≥0∞) := rfl
  rw [ht_eq, ENNReal.expNeg_coe]
  simp only [Real.coe_toNNReal t ht]
  rfl

/-- Weighted perimeter factor `λ(θ₁) + (sin(θ₁ - θ₀) / sin(θ₀ - θ₂')) λ(θ₂) +
(sin(θ₁ - θ₂') / sin(θ₀ - θ₂')) λ(θ₀)` appearing in the Palm triangle density. -/
@[expose] def triWeightedPerim (G : Measure ℝ) (θ₀ θ₁ θ₂ : ℝ) : ℝ :=
  directionalIntensity G θ₁ +
    (Real.sin (θ₁ - θ₀) / Real.sin (θ₀ - triAngle₂ (θ₀, 0) (θ₂, 0))) *
      directionalIntensity G θ₂ +
    (Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) /
      Real.sin (θ₀ - triAngle₂ (θ₀, 0) (θ₂, 0))) *
      directionalIntensity G θ₀

lemma triWeightedPerim_def (G : Measure ℝ) (θ₀ θ₁ θ₂ : ℝ) :
    triWeightedPerim G θ₀ θ₁ θ₂ =
      directionalIntensity G θ₁ +
        (Real.sin (θ₁ - θ₀) / Real.sin (θ₀ - triAngle₂ (θ₀, 0) (θ₂, 0))) *
          directionalIntensity G θ₂ +
        (Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) /
          Real.sin (θ₀ - triAngle₂ (θ₀, 0) (θ₂, 0))) *
          directionalIntensity G θ₀ := rfl

private lemma triWeightedPerim_eq {G : Measure ℝ} (q₀ q₁ q₂ : ℝ × ℝ) :
    triSideLen₁ q₀ q₁ q₂ * directionalIntensity G q₁.1 +
      (triSideLen₁ q₀ q₁ q₂ * Real.sin (q₁.1 - q₀.1) / Real.sin (q₀.1 - triAngle₂ q₀ q₂)) *
        directionalIntensity G q₂.1 +
      triSideLen₃ q₀ q₁ q₂ * directionalIntensity G q₀.1 =
      triSideLen₁ q₀ q₁ q₂ * triWeightedPerim G q₀.1 q₁.1 q₂.1 := by
  have htri : triAngle₂ q₀ q₂ = triAngle₂ (q₀.1, 0) (q₂.1, 0) := rfl
  rw [triWeightedPerim, triSideLen₃_def, ← htri]
  ring

private lemma triWeightedPerim_pos {G : Measure ℝ} (hG : NonDegenerateDirectionalMeasure G)
    {θ₀ θ₁ θ₂ : ℝ} (hθ₀ : θ₀ ∈ Ico 0 Real.pi) (hθ₁ : θ₁ ∈ Ico 0 Real.pi)
    (hθ₂ : θ₂ ∈ Ico 0 Real.pi) (h01 : θ₀ < θ₁) (h2 : θ₂ ∉ Icc θ₀ θ₁) :
    directionalIntensity G θ₁ ≤ triWeightedPerim G θ₀ θ₁ θ₂ ∧
    0 < triWeightedPerim G θ₀ θ₁ θ₂ := by
  have := hG.isProbability
  have hθ₂' := @triAngle₂_mem_Ioo (θ₀, 0) (θ₁, 0) (θ₂, 0) hθ₀ hθ₁ hθ₂ h01 h2
  change triAngle₂ (θ₀, 0) (θ₂, 0) ∈ Ioo (θ₁ - Real.pi) θ₀ at hθ₂'
  have hsin10 : 0 < Real.sin (θ₁ - θ₀) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ₀.1, hθ₁.2])
  have hsin02 : 0 < Real.sin (θ₀ - triAngle₂ (θ₀, 0) (θ₂, 0)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₂'.2]) (by linarith [hθ₂'.1, hθ₁.2])
  have hsin12 : 0 < Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₂'.2]) (by linarith [hθ₂'.1])
  have hd0 := directionalIntensity_nonneg G θ₀
  have hd2 := directionalIntensity_nonneg G θ₂
  have hd1 := directionalIntensity_pos hG hθ₁
  have hterm1 : 0 ≤ (Real.sin (θ₁ - θ₀) / Real.sin (θ₀ - triAngle₂ (θ₀, 0) (θ₂, 0))) *
      directionalIntensity G θ₂ :=
    mul_nonneg (div_pos hsin10 hsin02).le hd2
  have hterm2 : 0 ≤ (Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) /
      Real.sin (θ₀ - triAngle₂ (θ₀, 0) (θ₂, 0))) * directionalIntensity G θ₀ :=
    mul_nonneg (div_pos hsin12 hsin02).le hd0
  rw [triWeightedPerim]
  exact ⟨by linarith, by linarith⟩

private def triExpIntegrand (γ : ℝ) (G : Measure ℝ)
    (q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (admissibleTriTriple q.1 q.2.1 q.2.2) (Classical.propDecidable _)
    (ENNReal.ofReal (Real.exp (-((γ / 2) * triSideLen₁ q.1 q.2.1 q.2.2 *
      triWeightedPerim G q.1.1 q.2.1.1 q.2.2.1))))
    0

private lemma measurable_triWeightedPerim_of {α : Type*} [MeasurableSpace α]
    (G : Measure ℝ) [IsFiniteMeasure G]
    {f₀ f₁ f₂ : α → ℝ} (h₀ : Measurable f₀) (h₁ : Measurable f₁) (h₂ : Measurable f₂) :
    Measurable fun r ↦ triWeightedPerim G (f₀ r) (f₁ r) (f₂ r) := by
  unfold triWeightedPerim
  have hcont := (continuous_directionalIntensity G).measurable
  have hta := measurable_triAngle₂_of (h₀.prodMk (measurable_const (a := (0 : ℝ))))
    (h₂.prodMk (measurable_const (a := (0 : ℝ))))
  refine ((hcont.comp h₁).add
    (((Real.measurable_sin.comp (h₁.sub h₀)).div
      (Real.measurable_sin.comp (h₀.sub hta))).mul (hcont.comp h₂))).add
    (((Real.measurable_sin.comp (h₁.sub hta)).div
      (Real.measurable_sin.comp (h₀.sub hta))).mul (hcont.comp h₀))

private lemma measurable_triExpIntegrand (γ : ℝ) (G : Measure ℝ) [IsFiniteMeasure G] :
    Measurable (triExpIntegrand γ G) := by
  classical
  unfold triExpIntegrand
  refine Measurable.ite measurableSet_admissibleTriTriple ?_ measurable_const
  exact (((measurable_const.mul measurable_triSideLen₁).mul
    (measurable_triWeightedPerim_of G measurable_fst.fst measurable_snd.fst.fst
      measurable_snd.snd.fst)).neg).exp.ennreal_ofReal

private lemma palmCellNumerator_mecke_eval
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Measure (ℝ × ℝ)}
    {γ : ℝ} (hγ : 0 ≤ γ) {G : Measure ℝ} [IsFiniteMeasure G]
    (hX : IsStationaryPoissonLineProcess P X γ G) :
    (∫⁻ ω, ({c ∈ tessellationCells (X ω) |
        IsTriangle c ∧ ∃ v, IsLexMin c v ∧ v ∈ unitSquare}.encard : ℝ≥0∞) ∂P) =
      ∫⁻ q₀, ∫⁻ q₁, ∫⁻ q₂, triExpIntegrand γ G (q₀, q₁, q₂)
        ∂(lineIntensityMeasure γ G) ∂(lineIntensityMeasure γ G) ∂(lineIntensityMeasure γ G) := by
  classical
  let Λ := lineIntensityMeasure γ G
  have hcongr :
      (∫⁻ ω, ({c ∈ tessellationCells (X ω) |
          IsTriangle c ∧ ∃ v, IsLexMin c v ∧ v ∈ unitSquare}.encard : ℝ≥0∞) ∂P) =
        ∫⁻ ω, triStep0 (X ω) ∂P :=
    lintegral_congr_ae ((ae_goodLineConfig hX).mono fun ω hω ↦ by
      have := hω.isLocallyFinite
      dsimp only
      rw [hω.encard_triangles_with_lexMin_eq, triStep0_eq_of_isLocallyFinite (X ω)])
  have hmap1 : (∫⁻ ω, triStep0 (X ω) ∂P) = ∫⁻ μ, triStep0 μ ∂Λ.poissonLaw := by
    rw [← hX.map_eq_poissonLaw, lintegral_map measurable_triStep0 hX.measurable]
  have hmap2 :
      (∫⁻ μ, triStep0 μ ∂Λ.poissonLaw) =
        ∫⁻ η : PointConfig (ℝ × ℝ), triStep0 η.toMeasure ∂poissonConfigMeasure 1 Λ := by
    have hmp := map_toMeasure_poissonConfigMeasure (S := ℝ × ℝ) 1 Λ
    have hlaw : Λ.poissonLaw = ((1 : ℝ≥0) • Λ).poissonLaw := by simp
    rw [hlaw, ← hmp, lintegral_map measurable_triStep0 PointConfig.measurable_toMeasure]
  rw [hcongr, hmap1, hmap2]
  simp_rw [triStep0_toMeasure_eq_tsum]
  rw [lintegral_tsum_distinctTuples_unreduced_poissonConfigMeasure 1 Λ 3 measurable_triIndPC]
  simp only [ENNReal.coe_one, one_pow, one_mul]
  have hvoid : ∀ x : Fin 3 → ℝ × ℝ,
      (∫⁻ η : PointConfig (ℝ × ℝ),
        triIndPC (x, η.union ⟨range x, IsLocallyFiniteSet.of_finite
          (Set.finite_range x)⟩) ∂poissonConfigMeasure 1 Λ) =
      triExpIntegrand γ G (x 0, x 1, x 2) := by
    intro x
    have hpts : ∀ η : PointConfig (ℝ × ℝ),
        (η.union ⟨range x, IsLocallyFiniteSet.of_finite
          (Set.finite_range x)⟩).pts ∩ triSOf (x 0) (x 1) (x 2) =
        η.pts ∩ triSOf (x 0) (x 1) (x 2) := by
      intro η
      ext y
      simp only [PointConfig.pts_union, mem_inter_iff, mem_union]
      constructor
      · rintro ⟨hy | hyr, hyS⟩
        · exact ⟨hy, hyS⟩
        · exfalso
          rcases hyr with ⟨i, rfl⟩
          fin_cases i <;> exact hyS.2 (by simp)
      · rintro ⟨hy, hyS⟩
        exact ⟨Or.inl hy, hyS⟩
    have hrew : (fun η : PointConfig (ℝ × ℝ) ↦
        triIndPC (x, η.union ⟨range x, IsLocallyFiniteSet.of_finite
          (Set.finite_range x)⟩)) =
        fun η : PointConfig (ℝ × ℝ) ↦
          if admissibleTriTriple (x 0) (x 1) (x 2) ∧ η.pts ∩ triSOf (x 0) (x 1) (x 2) = ∅
          then (1 : ℝ≥0∞) else 0 := by
      ext η
      rw [triIndPC_eq_iff, indicator_apply]
      simp only [mem_ofPred_eq, Pi.one_apply]
      have hiff :
          (admissibleTriTriple (x 0) (x 1) (x 2) ∧
            (η.union ⟨range x, IsLocallyFiniteSet.of_finite
              (Set.finite_range x)⟩).pts ∩ triSOf (x 0) (x 1) (x 2) = ∅) ↔
          (admissibleTriTriple (x 0) (x 1) (x 2) ∧ η.pts ∩ triSOf (x 0) (x 1) (x 2) = ∅) := by
        rw [hpts η]
      by_cases h : admissibleTriTriple (x 0) (x 1) (x 2) ∧ η.pts ∩ triSOf (x 0) (x 1) (x 2) = ∅
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
          ite_eq_left_of_eq_true _ _ (eq_true h)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp h)),
          ite_eq_right_of_eq_false _ _ (eq_false h)]
    rw [hrew, triExpIntegrand]
    by_cases hadm : admissibleTriTriple (x 0) (x 1) (x 2)
    · simp only [hadm, true_and, ↓reduceIte]
      have hS_meas : MeasurableSet (triSOf (x 0) (x 1) (x 2)) :=
        measurableSet_triSOf_pair measurable_const measurable_const measurable_const measurable_id
      rw [show (fun η : PointConfig (ℝ × ℝ) ↦
            if η.pts ∩ triSOf (x 0) (x 1) (x 2) = ∅ then (1 : ℝ≥0∞) else 0) =
          {η : PointConfig (ℝ × ℝ) | η.pts ∩ triSOf (x 0) (x 1) (x 2) = ∅}.indicator 1 by
        ext η; simp [indicator_apply],
        lintegral_indicator_one (measurableSet_pts_inter_eq_empty hS_meas),
        poissonConfigMeasure_inter_eq_empty 1 Λ hS_meas, ENNReal.coe_one, one_mul]
      have hdiff_null : Λ (triSOf (x 0) (x 1) (x 2)) =
          Λ (triangleAllSidesHittingLines (lineInter (x 0) (x 1))
            (triVertex₂ (x 0) (x 1) (x 2)) (triVertex₃ (x 0) (x 1) (x 2))) := by
        rw [triSOf, measure_sdiff_null]
        have hfin3 : ({x 0, x 1, x 2} : Set (ℝ × ℝ)).Finite := by simp
        exact hfin3.measure_zero Λ
      rw [hdiff_null, lineIntensityMeasure_triangleAllSidesHittingLines_tri hγ G hadm,
        triWeightedPerim_eq, expNeg_ofReal_eq]
      · simp only [mul_assoc]
      · obtain ⟨hz₁, hz₂, hz₃, _⟩ := triEdge_vectors_of_admissible hadm
        rw [← triWeightedPerim_eq]
        have hd0 := directionalIntensity_nonneg G (x 0).1
        have hd1 := directionalIntensity_nonneg G (x 1).1
        have hd2 := directionalIntensity_nonneg G (x 2).1
        positivity
    · simp only [hadm, false_and, ↓reduceIte, lintegral_zero]
  simp_rw [hvoid]
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ × ℝ) 2
  have hmp2 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ Λ) 2
  rw [← hmp2.symm.lintegral_comp_emb e2.symm.measurableEmbedding]
  have hm_e2 : Measurable fun x : Fin 3 → ℝ × ℝ ↦ triExpIntegrand γ G (x 0, x 1, x 2) :=
    (measurable_triExpIntegrand γ G).comp
      ((measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)))
  rw [lintegral_prod_symm
      (fun a : (ℝ × ℝ) × (Fin 2 → ℝ × ℝ) ↦
        triExpIntegrand γ G (e2.symm a 0, e2.symm a 1, e2.symm a 2))
      (hm_e2.comp e2.symm.measurable).aemeasurable]
  have he2_val : ∀ (y' : Fin 2 → ℝ × ℝ) (q₂ : ℝ × ℝ),
      e2.symm (q₂, y') 0 = y' 0 ∧ e2.symm (q₂, y') 1 = y' 1 ∧ e2.symm (q₂, y') 2 = q₂ := by
    intro y' q₂
    dsimp only [e2, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth]
    exact ⟨rfl, rfl, rfl⟩
  simp_rw [show ∀ (y' : Fin 2 → ℝ × ℝ),
      (∫⁻ q₂ : ℝ × ℝ,
        triExpIntegrand γ G (e2.symm (q₂, y') 0, e2.symm (q₂, y') 1, e2.symm (q₂, y') 2) ∂Λ) =
      ∫⁻ q₂ : ℝ × ℝ, triExpIntegrand γ G (y' 0, y' 1, q₂) ∂Λ from fun y' ↦
    lintegral_congr fun q₂ ↦ by
      obtain ⟨h0, h1, h2⟩ := he2_val y' q₂
      rw [h0, h1, h2]]
  let e1 := MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ × ℝ
  have hmp1 : MeasurePreserving e1 (Measure.pi fun _ : Fin 2 ↦ Λ) (Λ.prod Λ) := by
    refine ⟨e1.measurable, ?_⟩
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply e1.measurable (hs.prod ht)]
    have hpre : e1 ⁻¹' (s ×ˢ t) = Set.pi univ ![s, t] := by
      ext x; simp [e1, Fin.forall_fin_two]
    rw [hpre, Measure.pi_pi, Fin.prod_univ_two]
    rfl
  rw [← hmp1.symm.lintegral_comp_emb e1.symm.measurableEmbedding]
  have hm_e1 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ∫⁻ q₂ : ℝ × ℝ, triExpIntegrand γ G (p.1, p.2, q₂) ∂Λ :=
    Measurable.lintegral_prod_right'
      ((measurable_triExpIntegrand γ G).comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have he1_val : ∀ a : (ℝ × ℝ) × (ℝ × ℝ), e1.symm a 0 = a.1 ∧ e1.symm a 1 = a.2 := by
    intro a
    dsimp only [e1, MeasurableEquiv.piFinTwo_symm_apply]
    exact ⟨rfl, rfl⟩
  rw [show (fun a : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ∫⁻ q₂ : ℝ × ℝ, triExpIntegrand γ G (e1.symm a 0, e1.symm a 1, q₂) ∂Λ) =
      fun a : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ∫⁻ q₂ : ℝ × ℝ, triExpIntegrand γ G (a.1, a.2, q₂) ∂Λ from
    funext fun a ↦ lintegral_congr fun q₂ ↦ by
      obtain ⟨h0, h1⟩ := he1_val a
      rw [h0, h1],
    lintegral_prod _ hm_e1.aemeasurable]

/-! ### `d₂ → z₁` integration and `palmCellNumerator_triangle_eq_integral` -/

private lemma lintegral_triExpIntegrand_d2
    {γ : ℝ} (hγ : 0 < γ) {G : Measure ℝ} (hG : NonDegenerateDirectionalMeasure G)
    {θ₀ θ₁ θ₂ d₀ d₁ : ℝ} (hθ₀ : θ₀ ∈ Ico 0 Real.pi) (hθ₁ : θ₁ ∈ Ico 0 Real.pi)
    (hθ₂ : θ₂ ∈ Ico 0 Real.pi) (h01 : θ₀ < θ₁) (h2 : θ₂ ∉ Icc θ₀ θ₁)
    (hsq : lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare) :
    (∫⁻ d₂ : ℝ, triExpIntegrand γ G ((θ₀, d₀), (θ₁, d₁), (θ₂, d₂)) ∂volume) =
      ENNReal.ofReal (2 * Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) /
        (γ * triWeightedPerim G θ₀ θ₁ θ₂)) := by
  classical
  have := hG.isProbability
  let θ₂' := triAngle₂ (θ₀, 0) (θ₂, 0)
  have hθ₂' : θ₂' ∈ Ioo (θ₁ - Real.pi) θ₀ :=
    @triAngle₂_mem_Ioo (θ₀, 0) (θ₁, 0) (θ₂, 0) hθ₀ hθ₁ hθ₂ h01 h2
  have hs12 : 0 < Real.sin (θ₁ - θ₂') :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₂'.2]) (by linarith [hθ₂'.1])
  have hw_pos : 0 < triWeightedPerim G θ₀ θ₁ θ₂ :=
    (triWeightedPerim_pos hG hθ₀ hθ₁ hθ₂ h01 h2).2
  let c : ℝ := (γ / 2) * triWeightedPerim G θ₀ θ₁ θ₂
  have hc_pos : 0 < c := mul_pos (by positivity) hw_pos
  let a₂ : ℝ := if θ₂ < θ₀ then (Real.sin (θ₁ - θ₂'))⁻¹ else -(Real.sin (θ₁ - θ₂'))⁻¹
  let b₂ : ℝ := -⟪lineInter (θ₀, d₀) (θ₁, d₁), normalVec θ₂'⟫_ℝ / Real.sin (θ₁ - θ₂')
  have ha₂ : a₂ ≠ 0 := by
    dsimp [a₂]; split_ifs <;> simp [hs12.ne']
  have ha₂_inv : |a₂|⁻¹ = Real.sin (θ₁ - θ₂') := by
    dsimp [a₂]
    split_ifs
    · rw [abs_inv, abs_of_pos hs12, inv_inv]
    · rw [abs_neg, abs_inv, abs_of_pos hs12, inv_inv]
  have hlen_eq : ∀ d₂ : ℝ, triSideLen₁ (θ₀, d₀) (θ₁, d₁) (θ₂, d₂) = a₂ * d₂ + b₂ := by
    intro d₂
    rw [triSideLen₁_def]
    have htri_ang : triAngle₂ (θ₀, d₀) (θ₂, d₂) = θ₂' := rfl
    rw [htri_ang, triDist₂_def]
    dsimp only [a₂, b₂]
    split_ifs with hlt <;> ring
  have hadm_iff : ∀ d₂ : ℝ,
      admissibleTriTriple (θ₀, d₀) (θ₁, d₁) (θ₂, d₂) ↔ 0 < a₂ * d₂ + b₂ := by
    intro d₂
    rw [← hlen_eq d₂]
    simp only [admissibleTriTriple_def, hθ₀, hθ₁, hθ₂, h01, h2, hsq, true_and, not_false_eq_true]
  have hf_eq : ∀ d₂ : ℝ,
      triExpIntegrand γ G ((θ₀, d₀), (θ₁, d₁), (θ₂, d₂)) =
        (fun z₁ : ℝ ↦ if 0 < z₁ then ENNReal.ofReal (Real.exp (-(c * z₁))) else 0)
          (a₂ * d₂ + b₂) := by
    intro d₂
    dsimp only [triExpIntegrand]
    by_cases hadm : admissibleTriTriple (θ₀, d₀) (θ₁, d₁) (θ₂, d₂)
    · have hz1 : 0 < a₂ * d₂ + b₂ := (hadm_iff d₂).mp hadm
      simp only [hadm, hz1, ↓reduceIte, hlen_eq d₂]
      congr 2
      dsimp only [c]
      ring
    · have hz1 : ¬ (0 < a₂ * d₂ + b₂) := fun h ↦ hadm ((hadm_iff d₂).mpr h)
      simp only [hadm, hz1, ↓reduceIte]
  simp_rw [hf_eq]
  have hm_z1 : Measurable fun z₁ : ℝ ↦
      if 0 < z₁ then ENNReal.ofReal (Real.exp (-(c * z₁))) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      ((measurable_const.mul measurable_id).neg.exp.ennreal_ofReal) measurable_const
  rw [lintegral_comp_affine_volume ha₂ hm_z1, ha₂_inv]
  have hIoi : (∫⁻ z₁ : ℝ, if 0 < z₁ then ENNReal.ofReal (Real.exp (-(c * z₁))) else 0 ∂volume) =
      ENNReal.ofReal c⁻¹ := by
    rw [show (fun z₁ : ℝ ↦ if 0 < z₁ then ENNReal.ofReal (Real.exp (-(c * z₁))) else 0) =
        (Ioi (0 : ℝ)).indicator (fun z₁ ↦ ENNReal.ofReal (Real.exp (-c * z₁))) by
      ext z₁
      by_cases hz : (0 : ℝ) < z₁ <;> simp [hz, neg_mul],
      lintegral_indicator measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc_pos) 0)
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      integral_exp_mul_Ioi (neg_lt_zero.mpr hc_pos) 0]
    simp only [mul_zero, Real.exp_zero]
    congr 1; field_simp [hc_pos.ne']
  rw [hIoi, ← ENNReal.ofReal_mul hs12.le]
  congr 1; dsimp only [c]; field_simp [hγ.ne', hw_pos.ne']; ring

private lemma measurableSet_triAngleRegion :
    MeasurableSet {p : ℝ × (ℝ × ℝ) |
      p.1 ∈ Ico 0 Real.pi ∧ p.2.1 ∈ Ico 0 Real.pi ∧ p.2.2 ∈ Ico 0 Real.pi ∧
        p.1 < p.2.1 ∧ p.2.2 ∉ Icc p.1 p.2.1} := by
  simp only [Set.ofPred_and]
  exact (measurableSet_Ico.preimage measurable_fst).inter
    ((measurableSet_Ico.preimage measurable_snd.fst).inter
    ((measurableSet_Ico.preimage measurable_snd.snd).inter
    ((measurableSet_lt measurable_fst measurable_snd.fst).inter
    ((measurableSet_le measurable_fst measurable_snd.snd).inter
      (measurableSet_le measurable_snd.snd measurable_snd.fst)).compl)))

private lemma palmCellNumerator_factor_lt
    {G : Measure ℝ} (hG : NonDegenerateDirectionalMeasure G) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ θ₀ ∈ Ico 0 Real.pi, ∀ θ₁ ∈ Ico 0 Real.pi, ∀ θ₂ ∈ Ico 0 Real.pi,
        θ₀ < θ₁ → θ₂ ∉ Icc θ₀ θ₁ →
        Real.sin (θ₁ - θ₀) * Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) /
          triWeightedPerim G θ₀ θ₁ θ₂ ≤ C := by
  have := hG.isProbability
  obtain ⟨θ_min, hθ_min, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr Real.pi_pos.le) (continuous_directionalIntensity G).continuousOn
  have hm_pos : 0 < directionalIntensity G θ_min := by
    rcases lt_or_eq_of_le hθ_min.2 with hlt | heq
    · exact directionalIntensity_pos hG ⟨hθ_min.1, hlt⟩
    · rw [heq, show Real.pi = 0 + Real.pi by ring, directionalIntensity_add_pi]
      exact directionalIntensity_pos hG ⟨le_rfl, Real.pi_pos⟩
  refine ⟨(directionalIntensity G θ_min)⁻¹, inv_nonneg.mpr hm_pos.le,
    fun θ₀ hθ₀ θ₁ hθ₁ θ₂ hθ₂ h01 h2 ↦ ?_⟩
  have ⟨hw_ge, hw_pos⟩ := triWeightedPerim_pos hG hθ₀ hθ₁ hθ₂ h01 h2
  have hle_m : directionalIntensity G θ_min ≤ directionalIntensity G θ₁ :=
    hmin ⟨hθ₁.1, hθ₁.2.le⟩
  have hnum_le : Real.sin (θ₁ - θ₀) * Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) ≤ 1 := by
    calc
      Real.sin (θ₁ - θ₀) * Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0))
        ≤ |Real.sin (θ₁ - θ₀) * Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0))| := le_abs_self _
      _ = |Real.sin (θ₁ - θ₀)| * |Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0))| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc
    Real.sin (θ₁ - θ₀) * Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) /
        triWeightedPerim G θ₀ θ₁ θ₂
      ≤ 1 / directionalIntensity G θ₁ :=
        div_le_div₀ zero_le_one hnum_le (directionalIntensity_pos hG hθ₁) hw_ge
    _ ≤ 1 / directionalIntensity G θ_min := by gcongr
    _ = (directionalIntensity G θ_min)⁻¹ := one_div _

/-- Evaluates `palmCellNumerator P X {c | IsTriangle c}` as an explicit Bochner integral over
`(θ₀, θ₁, θ₂) ∈ [0, π)³` with `θ₀ < θ₁` and `θ₂ ∉ [θ₀, θ₁]`. -/
theorem palmCellNumerator_triangle_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Measure (ℝ × ℝ)}
    {γ : ℝ} (hγ : 0 < γ) {G : Measure ℝ} (hG : NonDegenerateDirectionalMeasure G)
    (hX : IsStationaryPoissonLineProcess P X γ G) :
    palmCellNumerator P X {c | IsTriangle c} =
      (2 * γ ^ 2) *
        ∫ θ₀ in Ico 0 Real.pi, ∫ θ₁ in Ico 0 Real.pi, ∫ θ₂ in Ico 0 Real.pi,
          if θ₀ < θ₁ ∧ θ₂ ∉ Icc θ₀ θ₁ then
            Real.sin (θ₁ - θ₀) * Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) /
              triWeightedPerim G θ₀ θ₁ θ₂
          else 0 ∂G ∂G ∂G := by
  classical
  have := hG.isProbability
  let Λ := lineIntensityMeasure γ G
  let K : ℝ → ℝ → ℝ≥0∞ := fun θ₀ θ₁ ↦
    ∫⁻ θ₂ in Ico 0 Real.pi,
      if θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧ θ₂ ∉ Icc θ₀ θ₁ then
        ENNReal.ofReal (2 * Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) /
          (γ * triWeightedPerim G θ₀ θ₁ θ₂))
      else 0 ∂G
  have hm_K_in : Measurable fun p : ℝ × ℝ × ℝ ↦
      if p.1 ∈ Ico 0 Real.pi ∧ p.2.1 ∈ Ico 0 Real.pi ∧ p.2.2 ∈ Ico 0 Real.pi ∧
          p.1 < p.2.1 ∧ p.2.2 ∉ Icc p.1 p.2.1 then
        ENNReal.ofReal (2 * Real.sin (p.2.1 - triAngle₂ (p.1, 0) (p.2.2, 0)) /
          (γ * triWeightedPerim G p.1 p.2.1 p.2.2))
      else 0 := by
    refine Measurable.ite measurableSet_triAngleRegion ?_ measurable_const
    have hta : Measurable fun p : ℝ × ℝ × ℝ ↦ triAngle₂ (p.1, 0) (p.2.2, 0) :=
      measurable_triAngle₂_of (measurable_fst.prodMk (measurable_const (a := (0 : ℝ))))
        (measurable_snd.snd.prodMk (measurable_const (a := (0 : ℝ))))
    have hw : Measurable fun p : ℝ × ℝ × ℝ ↦ triWeightedPerim G p.1 p.2.1 p.2.2 :=
      measurable_triWeightedPerim_of G measurable_fst measurable_snd.fst measurable_snd.snd
    exact ((measurable_const.mul (Real.measurable_sin.comp (measurable_snd.fst.sub hta))).div
      (measurable_const.mul hw)).ennreal_ofReal
  have hm_K : Measurable (Function.uncurry K) := by
    have hK_eq : Function.uncurry K = fun p : ℝ × ℝ ↦
        ∫⁻ θ₂ in Ico 0 Real.pi,
          if p.1 ∈ Ico 0 Real.pi ∧ p.2 ∈ Ico 0 Real.pi ∧ θ₂ ∈ Ico 0 Real.pi ∧
              p.1 < p.2 ∧ θ₂ ∉ Icc p.1 p.2 then
            ENNReal.ofReal (2 * Real.sin (p.2 - triAngle₂ (p.1, 0) (θ₂, 0)) /
              (γ * triWeightedPerim G p.1 p.2 θ₂))
          else 0 ∂G := by
      ext ⟨θ₀, θ₁⟩
      refine setLIntegral_congr_fun measurableSet_Ico fun θ₂ hθ₂ ↦ ?_
      simp [hθ₂]
    have hm_K_prod : Measurable fun p : (ℝ × ℝ) × ℝ ↦
        if p.1.1 ∈ Ico 0 Real.pi ∧ p.1.2 ∈ Ico 0 Real.pi ∧ p.2 ∈ Ico 0 Real.pi ∧
            p.1.1 < p.1.2 ∧ p.2 ∉ Icc p.1.1 p.1.2 then
          ENNReal.ofReal (2 * Real.sin (p.1.2 - triAngle₂ (p.1.1, 0) (p.2, 0)) /
            (γ * triWeightedPerim G p.1.1 p.1.2 p.2))
        else 0 :=
      hm_K_in.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    rw [hK_eq]
    exact @Measurable.lintegral_prod_right' (ℝ × ℝ) ℝ _ _ (G.restrict (Ico 0 Real.pi)) _ _
      hm_K_prod
  have hinner_q2 : ∀ θ₀ θ₁ d₀ d₁ : ℝ,
      (∫⁻ q₂ : ℝ × ℝ, triExpIntegrand γ G ((θ₀, d₀), (θ₁, d₁), q₂) ∂Λ) =
        ENNReal.ofReal γ * K θ₀ θ₁ *
          (if θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧
              lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0) := by
    intro θ₀ θ₁ d₀ d₁
    dsimp only [Λ]
    rw [lineIntensityMeasure_def, lintegral_smul_measure, smul_eq_mul,
      lintegral_prod (fun q₂ : ℝ × ℝ ↦ triExpIntegrand γ G ((θ₀, d₀), (θ₁, d₁), q₂))
        ((measurable_triExpIntegrand γ G).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aemeasurable]
    by_cases hcond : θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧
        lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), mul_one]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ico fun θ₂ hθ₂ ↦ ?_
      by_cases h2 : θ₂ ∉ Icc θ₀ θ₁
      · simp only [hcond, h2]
        exact lintegral_triExpIntegrand_d2 hγ hG hcond.1 hcond.2.1 hθ₂ hcond.2.2.1 h2 hcond.2.2.2
      · have hnot_c : ¬(θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧ θ₂ ∉ Icc θ₀ θ₁) :=
          fun h ↦ h2 h.2.2.2
        simp only [hnot_c, ↓reduceIte]
        refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun d₂ ↦ ?_)
        have hnot_adm : ¬ admissibleTriTriple (θ₀, d₀) (θ₁, d₁) (θ₂, d₂) :=
          fun hadm ↦ h2 hadm.2.2.2.2.1
        simp [triExpIntegrand, hnot_adm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), mul_zero, mul_eq_zero]
      right
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun θ₂ ↦ ?_)
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun d₂ ↦ ?_)
      have hnot : ¬ admissibleTriTriple (θ₀, d₀) (θ₁, d₁) (θ₂, d₂) := fun hadm ↦
        hcond ⟨hadm.1, hadm.2.1, hadm.2.2.2.1, hadm.2.2.2.2.2.1⟩
      simp [triExpIntegrand, hnot]
  have hm_pair : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) |
      p.1.1 ∈ Ico 0 Real.pi ∧ p.2.1 ∈ Ico 0 Real.pi ∧ p.1.1 < p.2.1 ∧
        lineInter p.1 p.2 ∈ unitSquare} := by
    simp only [Set.ofPred_and]
    exact (measurableSet_Ico.preimage measurable_fst.fst).inter
      ((measurableSet_Ico.preimage measurable_snd.fst).inter
      ((measurableSet_lt measurable_fst.fst measurable_snd.fst).inter
      ((measurable_lineInter_of measurable_fst measurable_snd) measurableSet_unitSquare)))
  have hnum_eval :
      (∫⁻ ω, ({c ∈ tessellationCells (X ω) |
          IsTriangle c ∧ ∃ v, IsLexMin c v ∧ v ∈ unitSquare}.encard : ℝ≥0∞) ∂P) =
        ENNReal.ofReal (γ ^ 3) *
          ∫⁻ θ₀ in Ico 0 Real.pi, ∫⁻ θ₁ in Ico 0 Real.pi,
            (if θ₀ < θ₁ then ENNReal.ofReal (Real.sin (θ₁ - θ₀)) * K θ₀ θ₁ else 0) ∂G ∂G := by
    rw [palmCellNumerator_mecke_eval hγ.le hX]
    change (∫⁻ q₀, ∫⁻ q₁, ∫⁻ q₂, triExpIntegrand γ G (q₀, q₁, q₂) ∂Λ ∂Λ ∂Λ) = _
    have hΛ_outer : ∀ {f : ℝ × ℝ → ℝ≥0∞}, Measurable f →
        (∫⁻ q, f q ∂Λ) =
          ENNReal.ofReal γ * ∫⁻ θ in Ico 0 Real.pi, ∫⁻ d : ℝ, f (θ, d) ∂volume ∂G := by
      intro f hf
      change (∫⁻ q, f q ∂(lineIntensityMeasure γ G)) = _
      rw [lineIntensityMeasure_def, lintegral_smul_measure, smul_eq_mul,
        lintegral_prod f hf.aemeasurable]
    have hq1_eq : ∀ q₀ : ℝ × ℝ,
        (∫⁻ q₁ : ℝ × ℝ, ∫⁻ q₂ : ℝ × ℝ, triExpIntegrand γ G (q₀, q₁, q₂) ∂Λ ∂Λ) =
        ENNReal.ofReal γ * ∫⁻ θ₁ in Ico 0 Real.pi, ∫⁻ d₁ : ℝ, ENNReal.ofReal γ * K q₀.1 θ₁ *
          (if q₀.1 ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ q₀.1 < θ₁ ∧
              lineInter q₀ (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0) ∂volume ∂G := by
      intro q₀
      have hm_q1 : Measurable fun q₁ : ℝ × ℝ ↦
          ∫⁻ q₂ : ℝ × ℝ, triExpIntegrand γ G (q₀, q₁, q₂) ∂Λ :=
        Measurable.lintegral_prod_right'
          ((measurable_triExpIntegrand γ G).comp
            (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
      rw [hΛ_outer hm_q1]
      congr 1
      exact setLIntegral_congr_fun measurableSet_Ico fun θ₁ _ ↦
        lintegral_congr fun d₁ ↦ hinner_q2 q₀.1 θ₁ q₀.2 d₁
    simp_rw [hq1_eq]
    have hm_d1_all : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦
        ENNReal.ofReal γ * K p.1.1.1 p.1.2 *
          (if p.1.1.1 ∈ Ico 0 Real.pi ∧ p.1.2 ∈ Ico 0 Real.pi ∧ p.1.1.1 < p.1.2 ∧
              lineInter p.1.1 (p.1.2, p.2) ∈ unitSquare then (1 : ℝ≥0∞) else 0) :=
      (measurable_const.mul (hm_K.comp (measurable_fst.fst.fst.prodMk measurable_fst.snd))).mul
        (Measurable.ite
          (hm_pair.preimage
            (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
          measurable_const measurable_const)
    have hm_d1 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ ∫⁻ d₁ : ℝ,
        ENNReal.ofReal γ * K p.1.1 p.2 *
          (if p.1.1 ∈ Ico 0 Real.pi ∧ p.2 ∈ Ico 0 Real.pi ∧ p.1.1 < p.2 ∧
              lineInter p.1 (p.2, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0) ∂volume :=
      Measurable.lintegral_prod_right' hm_d1_all
    have hm_d1_out : Measurable fun q₀ : ℝ × ℝ ↦ ∫⁻ θ₁ in Ico 0 Real.pi, ∫⁻ d₁ : ℝ,
        ENNReal.ofReal γ * K q₀.1 θ₁ *
          (if q₀.1 ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ q₀.1 < θ₁ ∧
              lineInter q₀ (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0) ∂volume ∂G :=
      Measurable.lintegral_prod_right' hm_d1
    rw [lintegral_const_mul _ hm_d1_out, hΛ_outer hm_d1_out]
    dsimp only
    have hswap_d0 : ∀ θ₀ : ℝ,
        (∫⁻ d₀ : ℝ, ∫⁻ θ₁ in Ico 0 Real.pi, ∫⁻ d₁ : ℝ,
          ENNReal.ofReal γ * K θ₀ θ₁ *
            (if θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧
                lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0) ∂volume ∂G
          ∂volume) =
        ∫⁻ θ₁ in Ico 0 Real.pi, ∫⁻ d₀ : ℝ, ∫⁻ d₁ : ℝ,
          ENNReal.ofReal γ * K θ₀ θ₁ *
            (if θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧
                lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0) ∂volume ∂volume
          ∂G := by
      intro θ₀
      have hm_d0 : Measurable (Function.uncurry fun d₀ θ₁ : ℝ ↦ ∫⁻ d₁ : ℝ,
          ENNReal.ofReal γ * K θ₀ θ₁ *
            (if θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧
                lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0) ∂volume) :=
        Measurable.lintegral_prod_right'
          ((measurable_const.mul (hm_K.comp (measurable_const.prodMk measurable_fst.snd))).mul
            (Measurable.ite
              (hm_pair.preimage
                ((measurable_const.prodMk measurable_fst.fst).prodMk
                  (measurable_fst.snd.prodMk measurable_snd)))
              measurable_const measurable_const))
      exact lintegral_lintegral_swap hm_d0.aemeasurable
    simp_rw [hswap_d0]
    have hinner_d01 : ∀ θ₀ ∈ Ico 0 Real.pi, ∀ θ₁ ∈ Ico 0 Real.pi,
        (∫⁻ d₀ : ℝ, ∫⁻ d₁ : ℝ,
          ENNReal.ofReal γ * K θ₀ θ₁ *
            (if θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧
                lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0) ∂volume ∂volume) =
        ENNReal.ofReal γ *
          (if θ₀ < θ₁ then ENNReal.ofReal (Real.sin (θ₁ - θ₀)) * K θ₀ θ₁ else 0) := by
      intro θ₀ hθ₀ θ₁ hθ₁
      by_cases hlt : θ₀ < θ₁
      · rw [show (if θ₀ < θ₁ then ENNReal.ofReal (Real.sin (θ₁ - θ₀)) * K θ₀ θ₁ else 0) =
            ENNReal.ofReal (Real.sin (θ₁ - θ₀)) * K θ₀ θ₁ from by simp [hlt]]
        have hm_sq1 : ∀ d₀ : ℝ, Measurable fun d₁ : ℝ ↦
            if lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0 := fun d₀ ↦
          Measurable.ite
            ((measurable_lineInter_of measurable_const
              (measurable_const.prodMk measurable_id)) measurableSet_unitSquare)
            measurable_const measurable_const
        have hm_sq0 : Measurable fun d₀ : ℝ ↦ ∫⁻ d₁ : ℝ,
            if lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0 ∂volume :=
          Measurable.lintegral_prod_right'
            (Measurable.ite
              ((measurable_lineInter_of (measurable_const.prodMk measurable_fst)
                (measurable_const.prodMk measurable_snd)) measurableSet_unitSquare)
              measurable_const measurable_const)
        have hstep_d1 : ∀ d₀ : ℝ,
            (∫⁻ d₁ : ℝ, ENNReal.ofReal γ * K θ₀ θ₁ *
              (if θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧
                  lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0) ∂volume) =
            (ENNReal.ofReal γ * K θ₀ θ₁) *
              ∫⁻ d₁ : ℝ, (if lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0)
                ∂volume := fun d₀ ↦ by
          simp only [hθ₀, hθ₁, hlt, true_and]
          exact lintegral_const_mul _ (hm_sq1 d₀)
        rw [lintegral_congr hstep_d1, lintegral_const_mul _ hm_sq0,
          show (∫⁻ d₀ : ℝ, ∫⁻ d₁ : ℝ,
            (if lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0)
              ∂volume ∂volume) =
            ∫⁻ d₀ : ℝ, ∫⁻ d₁ : ℝ,
              unitSquare.indicator (1 : Plane2 → ℝ≥0∞) (lineInter (θ₀, d₀) (θ₁, d₁))
                ∂volume ∂volume from by simp only [indicator_apply, Pi.one_apply],
          lintegral_lineInter_unitSquare (sin_sub_ne_zero_of_Ico hθ₀ hθ₁ hlt.ne),
          abs_of_pos (sin_sub_pos_of_Ico hθ₀.1 hlt hθ₁.2), mul_comm (ENNReal.ofReal γ * K θ₀ θ₁),
          mul_left_comm]
      · simp [hlt]
    rw [setLIntegral_congr_fun measurableSet_Ico fun θ₀ hθ₀ ↦
      setLIntegral_congr_fun measurableSet_Ico fun θ₁ hθ₁ ↦ hinner_d01 θ₀ hθ₀ θ₁ hθ₁]
    have hm_outer : Measurable fun p : ℝ × ℝ ↦
        if p.1 < p.2 then ENNReal.ofReal (Real.sin (p.2 - p.1)) * K p.1 p.2 else 0 :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        ((Real.continuous_sin.comp
          (continuous_snd.sub continuous_fst)).measurable.ennreal_ofReal.mul
          hm_K) measurable_const
    have hpull_in : ∀ θ₀ : ℝ,
        (∫⁻ θ₁ in Ico 0 Real.pi, ENNReal.ofReal γ *
          (if θ₀ < θ₁ then ENNReal.ofReal (Real.sin (θ₁ - θ₀)) * K θ₀ θ₁ else 0) ∂G) =
        ENNReal.ofReal γ * ∫⁻ θ₁ in Ico 0 Real.pi,
          (if θ₀ < θ₁ then ENNReal.ofReal (Real.sin (θ₁ - θ₀)) * K θ₀ θ₁ else 0) ∂G :=
      fun θ₀ ↦ lintegral_const_mul _ (hm_outer.comp (measurable_const.prodMk measurable_id))
    rw [setLIntegral_congr_fun measurableSet_Ico fun θ₀ _ ↦ hpull_in θ₀,
      lintegral_const_mul _ (Measurable.lintegral_prod_right' hm_outer),
      ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hγ.le,
      ← ENNReal.ofReal_mul (mul_nonneg hγ.le hγ.le)]
    congr 2; ring
  have hpalm_eq : palmCellNumerator P X {c | IsTriangle c} =
      (∫⁻ ω, ({c ∈ tessellationCells (X ω) |
        IsTriangle c ∧ ∃ v, IsLexMin c v ∧ v ∈ unitSquare}.encard : ℝ≥0∞) ∂P).toReal := by
    rw [palmCellNumerator_def]
    congr 1
    refine lintegral_congr fun ω ↦ ?_
    congr 2; ext c
    simp only [mem_ofPred_eq]
    exact ⟨fun ⟨hc, v, hv, hsq, htri⟩ ↦ ⟨hc, (isTriangle_translate_iff v c).mp htri, v, hv, hsq⟩,
      fun ⟨hc, htri, v, hv, hsq⟩ ↦ ⟨hc, v, hv, hsq, (isTriangle_translate_iff v c).mpr htri⟩⟩
  rw [hpalm_eq, hnum_eval]
  let F_real : ℝ → ℝ → ℝ → ℝ := fun θ₀ θ₁ θ₂ ↦
    if θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₂ ∈ Ico 0 Real.pi ∧
        θ₀ < θ₁ ∧ θ₂ ∉ Icc θ₀ θ₁ then
      Real.sin (θ₁ - θ₀) * Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) /
        triWeightedPerim G θ₀ θ₁ θ₂
    else 0
  have hm_F_real : Measurable fun p : (ℝ × ℝ) × ℝ ↦ F_real p.1.1 p.1.2 p.2 := by
    refine Measurable.ite ?_ ?_ measurable_const
    · simp only [Set.ofPred_and]
      exact (measurableSet_Ico.preimage measurable_fst.fst).inter
        ((measurableSet_Ico.preimage measurable_fst.snd).inter
        ((measurableSet_Ico.preimage measurable_snd).inter
        ((measurableSet_lt measurable_fst.fst measurable_fst.snd).inter
          ((measurableSet_le measurable_fst.fst measurable_snd).inter
            (measurableSet_le measurable_snd measurable_fst.snd)).compl)))
    · have hta : Measurable fun p : (ℝ × ℝ) × ℝ ↦ triAngle₂ (p.1.1, 0) (p.2, 0) :=
        measurable_triAngle₂_of (measurable_fst.fst.prodMk (measurable_const (a := (0 : ℝ))))
          (measurable_snd.prodMk (measurable_const (a := (0 : ℝ))))
      have hw := measurable_triWeightedPerim_of G
        measurable_fst.fst measurable_fst.snd measurable_snd
      exact ((Real.measurable_sin.comp (measurable_fst.snd.sub measurable_fst.fst)).mul
        (Real.measurable_sin.comp (measurable_fst.snd.sub hta))).div hw
  have hfactor : ∀ θ₀ ∈ Ico 0 Real.pi, ∀ θ₁ ∈ Ico 0 Real.pi,
      (if θ₀ < θ₁ then ENNReal.ofReal (Real.sin (θ₁ - θ₀)) * K θ₀ θ₁ else 0) =
        ENNReal.ofReal (2 / γ) *
          ∫⁻ θ₂ in Ico 0 Real.pi, ENNReal.ofReal (F_real θ₀ θ₁ θ₂) ∂G := by
    intro θ₀ hθ₀ θ₁ hθ₁
    have hm_F2 : Measurable fun θ₂ : ℝ ↦ ENNReal.ofReal (F_real θ₀ θ₁ θ₂) :=
      (hm_F_real.comp
        (((measurable_const (a := θ₀)).prodMk (measurable_const (a := θ₁))).prodMk
          measurable_id)).ennreal_ofReal
    by_cases hlt : θ₀ < θ₁
    · simp only [hlt, ↓reduceIte]
      have hm_K2 : Measurable fun θ₂ : ℝ ↦
          if θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧ θ₂ ∉ Icc θ₀ θ₁ then
            ENNReal.ofReal (2 * Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) /
              (γ * triWeightedPerim G θ₀ θ₁ θ₂))
          else 0 := by
        refine Measurable.ite ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
            ((MeasurableSet.const _).inter ((measurableSet_le measurable_const measurable_id).inter
              (measurableSet_le measurable_id measurable_const)).compl))) ?_ measurable_const
        have hta : Measurable fun θ₂ : ℝ ↦ triAngle₂ (θ₀, 0) (θ₂, 0) :=
          measurable_triAngle₂_of measurable_const
            (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
        have hw : Measurable fun θ₂ : ℝ ↦ triWeightedPerim G θ₀ θ₁ θ₂ :=
          measurable_triWeightedPerim_of G measurable_const measurable_const measurable_id
        exact ((measurable_const.mul (Real.measurable_sin.comp (measurable_const.sub hta))).div
          (measurable_const.mul hw)).ennreal_ofReal
      dsimp only [K]
      rw [← lintegral_const_mul _ hm_F2, ← lintegral_const_mul _ hm_K2]
      refine setLIntegral_congr_fun measurableSet_Ico fun θ₂ hθ₂ ↦ ?_
      dsimp only [F_real]
      by_cases h2 : θ₂ ∉ Icc θ₀ θ₁
      · have hlhs : (if θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧ θ₂ ∉ Icc θ₀ θ₁ then
            ENNReal.ofReal (2 * Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) /
              (γ * triWeightedPerim G θ₀ θ₁ θ₂)) else 0) =
            ENNReal.ofReal (2 * Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) /
              (γ * triWeightedPerim G θ₀ θ₁ θ₂)) :=
          ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hθ₀, hθ₁, hlt, h2⟩ hc
        have hrhs : (if θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₂ ∈ Ico 0 Real.pi ∧
            θ₀ < θ₁ ∧ θ₂ ∉ Icc θ₀ θ₁ then Real.sin (θ₁ - θ₀) *
              Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) / triWeightedPerim G θ₀ θ₁ θ₂ else 0) =
            Real.sin (θ₁ - θ₀) * Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) /
              triWeightedPerim G θ₀ θ₁ θ₂ :=
          ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hθ₀, hθ₁, hθ₂, hlt, h2⟩ hc
        rw [hlhs, hrhs, ← ENNReal.ofReal_mul (sin_sub_pos_of_Ico hθ₀.1 hlt hθ₁.2).le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      · have hnot1 : ¬(θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧ θ₂ ∉ Icc θ₀ θ₁) :=
          fun h ↦ h2 h.2.2.2
        have hnot2 : ¬(θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₂ ∈ Ico 0 Real.pi ∧
            θ₀ < θ₁ ∧ θ₂ ∉ Icc θ₀ θ₁) := fun h ↦ h2 h.2.2.2.2
        simp only [hnot1, hnot2, ↓reduceIte, mul_zero, ENNReal.ofReal_zero]
    · simp only [hlt, ↓reduceIte]
      have hzero : (∫⁻ θ₂ in Ico 0 Real.pi, ENNReal.ofReal (F_real θ₀ θ₁ θ₂) ∂G) = 0 :=
        lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun θ₂ ↦ by simp [F_real, hlt])
      rw [hzero, mul_zero]
  have hm_F1 : Measurable fun p : ℝ × ℝ ↦
      ∫⁻ θ₂ in Ico 0 Real.pi, ENNReal.ofReal (F_real p.1 p.2 θ₂) ∂G :=
    Measurable.lintegral_prod_right' hm_F_real.ennreal_ofReal
  have hm_F0 : Measurable fun θ₀ : ℝ ↦ ∫⁻ θ₁ in Ico 0 Real.pi,
      ∫⁻ θ₂ in Ico 0 Real.pi, ENNReal.ofReal (F_real θ₀ θ₁ θ₂) ∂G ∂G :=
    Measurable.lintegral_prod_right' hm_F1
  have houter_rew :
      (∫⁻ θ₀ in Ico 0 Real.pi, ∫⁻ θ₁ in Ico 0 Real.pi,
        (if θ₀ < θ₁ then ENNReal.ofReal (Real.sin (θ₁ - θ₀)) * K θ₀ θ₁ else 0) ∂G ∂G) =
      ENNReal.ofReal (2 / γ) *
        ∫⁻ θ₀ in Ico 0 Real.pi, ∫⁻ θ₁ in Ico 0 Real.pi, ∫⁻ θ₂ in Ico 0 Real.pi,
          ENNReal.ofReal (F_real θ₀ θ₁ θ₂) ∂G ∂G ∂G := by
    have hstep1 :
        (∫⁻ θ₀ in Ico 0 Real.pi, ∫⁻ θ₁ in Ico 0 Real.pi,
          (if θ₀ < θ₁ then ENNReal.ofReal (Real.sin (θ₁ - θ₀)) * K θ₀ θ₁ else 0) ∂G ∂G) =
        ∫⁻ θ₀ in Ico 0 Real.pi, ENNReal.ofReal (2 / γ) *
          ∫⁻ θ₁ in Ico 0 Real.pi, ∫⁻ θ₂ in Ico 0 Real.pi,
            ENNReal.ofReal (F_real θ₀ θ₁ θ₂) ∂G ∂G ∂G := by
      refine setLIntegral_congr_fun measurableSet_Ico fun θ₀ hθ₀ ↦ ?_
      have hm_F1_fix : Measurable fun θ₁ : ℝ ↦
          ∫⁻ θ₂ in Ico 0 Real.pi, ENNReal.ofReal (F_real θ₀ θ₁ θ₂) ∂G :=
        hm_F1.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul (μ := G.restrict (Ico 0 Real.pi)) _ hm_F1_fix]
      exact setLIntegral_congr_fun measurableSet_Ico fun θ₁ hθ₁ ↦ hfactor θ₀ hθ₀ θ₁ hθ₁
    exact hstep1.trans
      (lintegral_const_mul (μ := G.restrict (Ico 0 Real.pi)) _ hm_F0)
  rw [houter_rew, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show γ ^ 3 * (2 / γ) = 2 * γ ^ 2 by field_simp [hγ.ne']]
  obtain ⟨C, hC0, hC⟩ := palmCellNumerator_factor_lt hG
  have hF_nonneg : ∀ θ₀ θ₁ θ₂ : ℝ, 0 ≤ F_real θ₀ θ₁ θ₂ := fun θ₀ θ₁ θ₂ ↦ by
    dsimp only [F_real]
    split_ifs with hc
    · have hθ₂' := @triAngle₂_mem_Ioo (θ₀, 0) (θ₁, 0) (θ₂, 0)
        hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
      change triAngle₂ (θ₀, 0) (θ₂, 0) ∈ Ioo (θ₁ - Real.pi) θ₀ at hθ₂'
      have hs10 : 0 ≤ Real.sin (θ₁ - θ₀) := (sin_sub_pos_of_Ico hc.1.1 hc.2.2.2.1 hc.2.1.2).le
      have hs12 : 0 ≤ Real.sin (θ₁ - triAngle₂ (θ₀, 0) (θ₂, 0)) :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₂'.2]) (by linarith [hθ₂'.1])).le
      exact div_nonneg (mul_nonneg hs10 hs12)
        (triWeightedPerim_pos hG hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2).2.le
    · exact le_rfl
  have hF_le : ∀ θ₀ θ₁ θ₂ : ℝ, F_real θ₀ θ₁ θ₂ ≤ C := fun θ₀ θ₁ θ₂ ↦ by
    dsimp only [F_real]; split_ifs with hc
    · exact hC θ₀ hc.1 θ₁ hc.2.1 θ₂ hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
    · exact hC0
  have hint_2 : ∀ θ₀ θ₁ : ℝ, IntegrableOn (fun θ₂ ↦ F_real θ₀ θ₁ θ₂) (Ico 0 Real.pi) G :=
    fun θ₀ θ₁ ↦ Integrable.mono' (integrableOn_const (hs := (measure_lt_top _ _).ne) (C := C))
      (hm_F_real.comp ((measurable_const.prodMk measurable_const).prodMk
        measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ₂ ↦ by
        rw [Real.norm_of_nonneg (hF_nonneg θ₀ θ₁ θ₂)]; exact hF_le θ₀ θ₁ θ₂)
  have hbound1 : ∀ θ₀ θ₁ : ℝ,
      ∫ θ₂ in Ico 0 Real.pi, F_real θ₀ θ₁ θ₂ ∂G ≤ C * (G (Ico 0 Real.pi)).toReal :=
    fun θ₀ θ₁ ↦ (setIntegral_mono_on (hint_2 θ₀ θ₁)
      (integrableOn_const (hs := (measure_lt_top _ _).ne)) measurableSet_Ico
      fun θ₂ _ ↦ hF_le θ₀ θ₁ θ₂).trans (by simp [Measure.real, mul_comm])
  have hlin_2 : ∀ θ₀ θ₁ : ℝ,
      (∫⁻ θ₂ in Ico 0 Real.pi, ENNReal.ofReal (F_real θ₀ θ₁ θ₂) ∂G) =
        ENNReal.ofReal (∫ θ₂ in Ico 0 Real.pi, F_real θ₀ θ₁ θ₂ ∂G) := fun θ₀ θ₁ ↦
    (ofReal_integral_eq_lintegral_ofReal (hint_2 θ₀ θ₁)
      (Filter.Eventually.of_forall fun θ₂ ↦ hF_nonneg θ₀ θ₁ θ₂)).symm
  have hint_1 : ∀ θ₀ : ℝ,
      IntegrableOn (fun θ₁ ↦ ∫ θ₂ in Ico 0 Real.pi, F_real θ₀ θ₁ θ₂ ∂G) (Ico 0 Real.pi) G := by
    intro θ₀
    have hm1 : Measurable fun θ₁ : ℝ ↦ ∫ θ₂ in Ico 0 Real.pi, F_real θ₀ θ₁ θ₂ ∂G := by
      rw [show (fun θ₁ : ℝ ↦ ∫ θ₂ in Ico 0 Real.pi, F_real θ₀ θ₁ θ₂ ∂G) = fun θ₁ : ℝ ↦
          (∫⁻ θ₂ in Ico 0 Real.pi, ENNReal.ofReal (F_real θ₀ θ₁ θ₂) ∂G).toReal from
        funext fun θ₁ ↦ by rw [hlin_2 θ₀ θ₁, ENNReal.toReal_ofReal
          (setIntegral_nonneg measurableSet_Ico fun θ₂ _ ↦ hF_nonneg θ₀ θ₁ θ₂)]]
      exact (hm_F1.comp (measurable_const.prodMk measurable_id)).ennreal_toReal
    exact Integrable.mono'
      (integrableOn_const (hs := (measure_lt_top _ _).ne) (C := C * (G (Ico 0 Real.pi)).toReal))
      hm1.aestronglyMeasurable (Filter.Eventually.of_forall fun θ₁ ↦ by
        rw [Real.norm_of_nonneg
          (setIntegral_nonneg measurableSet_Ico fun θ₂ _ ↦ hF_nonneg θ₀ θ₁ θ₂)]
        exact hbound1 θ₀ θ₁)
  have hlin_1 : ∀ θ₀ : ℝ,
      (∫⁻ θ₁ in Ico 0 Real.pi, ENNReal.ofReal (∫ θ₂ in Ico 0 Real.pi, F_real θ₀ θ₁ θ₂ ∂G) ∂G) =
        ENNReal.ofReal (∫ θ₁ in Ico 0 Real.pi, ∫ θ₂ in Ico 0 Real.pi, F_real θ₀ θ₁ θ₂ ∂G ∂G) :=
    fun θ₀ ↦ (ofReal_integral_eq_lintegral_ofReal (hint_1 θ₀)
      (Filter.Eventually.of_forall fun θ₁ ↦
        setIntegral_nonneg measurableSet_Ico fun θ₂ _ ↦ hF_nonneg θ₀ θ₁ θ₂)).symm
  have hint_0 :
      IntegrableOn (fun θ₀ ↦ ∫ θ₁ in Ico 0 Real.pi, ∫ θ₂ in Ico 0 Real.pi,
        F_real θ₀ θ₁ θ₂ ∂G ∂G) (Ico 0 Real.pi) G := by
    have hm0 : Measurable fun θ₀ : ℝ ↦
        ∫ θ₁ in Ico 0 Real.pi, ∫ θ₂ in Ico 0 Real.pi, F_real θ₀ θ₁ θ₂ ∂G ∂G := by
      rw [show (fun θ₀ : ℝ ↦ ∫ θ₁ in Ico 0 Real.pi, ∫ θ₂ in Ico 0 Real.pi,
            F_real θ₀ θ₁ θ₂ ∂G ∂G) = fun θ₀ : ℝ ↦ (∫⁻ θ₁ in Ico 0 Real.pi,
              ∫⁻ θ₂ in Ico 0 Real.pi, ENNReal.ofReal (F_real θ₀ θ₁ θ₂) ∂G ∂G).toReal from
        funext fun θ₀ ↦ by
          simp_rw [hlin_2 θ₀]
          rw [hlin_1 θ₀, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico fun θ₁ _ ↦
            setIntegral_nonneg measurableSet_Ico fun θ₂ _ ↦ hF_nonneg θ₀ θ₁ θ₂)]]
      exact hm_F0.ennreal_toReal
    exact Integrable.mono'
      (integrableOn_const (hs := (measure_lt_top _ _).ne)
        (C := C * (G (Ico 0 Real.pi)).toReal ^ 2))
      hm0.aestronglyMeasurable (Filter.Eventually.of_forall fun θ₀ ↦ by
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ico fun θ₁ _ ↦
          setIntegral_nonneg measurableSet_Ico fun θ₂ _ ↦ hF_nonneg θ₀ θ₁ θ₂)]
        exact (setIntegral_mono_on (hint_1 θ₀)
          (integrableOn_const (hs := (measure_lt_top _ _).ne)) measurableSet_Ico
          fun θ₁ _ ↦ hbound1 θ₀ θ₁).trans (le_of_eq (by simp [Measure.real]; ring)))
  have hlin_0 :
      (∫⁻ θ₀ in Ico 0 Real.pi, ∫⁻ θ₁ in Ico 0 Real.pi, ∫⁻ θ₂ in Ico 0 Real.pi,
        ENNReal.ofReal (F_real θ₀ θ₁ θ₂) ∂G ∂G ∂G) =
      ENNReal.ofReal (∫ θ₀ in Ico 0 Real.pi, ∫ θ₁ in Ico 0 Real.pi,
        ∫ θ₂ in Ico 0 Real.pi, F_real θ₀ θ₁ θ₂ ∂G ∂G ∂G) := by
    simp_rw [hlin_2, hlin_1]
    exact (ofReal_integral_eq_lintegral_ofReal hint_0
      (Filter.Eventually.of_forall fun θ₀ ↦
        setIntegral_nonneg measurableSet_Ico fun θ₁ _ ↦
          setIntegral_nonneg measurableSet_Ico fun θ₂ _ ↦ hF_nonneg θ₀ θ₁ θ₂)).symm
  rw [hlin_0, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ico fun θ₀ _ ↦
      setIntegral_nonneg measurableSet_Ico fun θ₁ _ ↦
        setIntegral_nonneg measurableSet_Ico fun θ₂ _ ↦ hF_nonneg θ₀ θ₁ θ₂))]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ico fun θ₀ hθ₀ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ico fun θ₁ hθ₁ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ico fun θ₂ hθ₂ ↦ ?_
  dsimp only [F_real]
  simp [hθ₀, hθ₁, hθ₂]

end Papers.arxiv_2209_14121
