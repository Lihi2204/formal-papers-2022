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

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.FactorialMoment
public import Papers.arxiv_2209_14121.Tessellation

import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Deterministic Cell–Pair and Triangle–Triple Bijections

Under `GoodLineConfig ω`, this module establishes the two exact cardinality identities:
1. `GoodLineConfig.encard_cells_with_lexMin_eq`: tessellation cells of `ω` whose
   `(y, x)`-lexicographic minimum lies in `[0, 1]²` are in bijection with ordered pairs
   `(L₀, L₁)` of lines of `ω` (`L₀.angle < L₁.angle`) intersecting in `[0, 1]²`.
2. `GoodLineConfig.encard_triangles_with_lexMin_eq`: triangle cells of `ω` whose
   `(y, x)`-lexicographic minimum lies in `[0, 1]²` are in bijection with admissible triples
   `(L₀, L₁, L₂)` of lines of `ω` such that no other line of `ω` hits any side of the triangle.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2209_14121

/-! ### Joint measurability and cone order helpers -/

private lemma real_inner_normalVec' (v : Plane2) (θ : ℝ) :
    ⟪v, normalVec θ⟫_ℝ = -(v 0) * Real.sin θ + (v 1) * Real.cos θ := by
  rw [normalVec_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

lemma measurableSet_mem_segmentHittingLines_joint :
    MeasurableSet {z : (ℝ × ℝ) × (Plane2 × Plane2) |
      z.1 ∈ segmentHittingLines z.2.1 z.2.2} := by
  have heq : {z : (ℝ × ℝ) × (Plane2 × Plane2) | z.1 ∈ segmentHittingLines z.2.1 z.2.2} =
      {z : (ℝ × ℝ) × (Plane2 × Plane2) | z.1.1 ∈ Ico 0 Real.pi ∧
        ((⟪z.2.1, normalVec z.1.1⟫_ℝ ≤ z.1.2 ∧ z.1.2 ≤ ⟪z.2.2, normalVec z.1.1⟫_ℝ) ∨
         (⟪z.2.2, normalVec z.1.1⟫_ℝ ≤ z.1.2 ∧ z.1.2 ≤ ⟪z.2.1, normalVec z.1.1⟫_ℝ))} := by
    ext ⟨p, a, b⟩
    simp only [mem_ofPred_eq, mem_segmentHittingLines_iff, mem_uIcc]
  rw [heq]
  have h1 : Measurable fun z : (ℝ × ℝ) × (Plane2 × Plane2) ↦ ⟪z.2.1, normalVec z.1.1⟫_ℝ := by
    simp_rw [real_inner_normalVec']
    exact ((((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp
      measurable_snd.fst).neg.mul
      (Real.measurable_sin.comp measurable_fst.fst)).add
      ((((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp
        measurable_snd.fst).mul
      (Real.measurable_cos.comp measurable_fst.fst))))
  have h2 : Measurable fun z : (ℝ × ℝ) × (Plane2 × Plane2) ↦ ⟪z.2.2, normalVec z.1.1⟫_ℝ := by
    simp_rw [real_inner_normalVec']
    exact ((((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp
      measurable_snd.snd).neg.mul
      (Real.measurable_sin.comp measurable_fst.fst)).add
      ((((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp
        measurable_snd.snd).mul
      (Real.measurable_cos.comp measurable_fst.fst))))
  have hd : Measurable fun z : (ℝ × ℝ) × (Plane2 × Plane2) ↦ z.1.2 := measurable_fst.snd
  simp only [Set.ofPred_and, Set.ofPred_or]
  exact ((measurableSet_Ico (a := (0 : ℝ)) (b := Real.pi)).preimage measurable_fst.fst).inter
    (((measurableSet_le h1 hd).inter (measurableSet_le hd h2)).union
      ((measurableSet_le h2 hd).inter (measurableSet_le hd h1)))

lemma measurableSet_mem_triangleAllSidesHittingLines_joint :
    MeasurableSet {z : (ℝ × ℝ) × (Plane2 × Plane2 × Plane2) |
      z.1 ∈ triangleAllSidesHittingLines z.2.1 z.2.2.1 z.2.2.2} := by
  have heq : {z : (ℝ × ℝ) × (Plane2 × Plane2 × Plane2) |
        z.1 ∈ triangleAllSidesHittingLines z.2.1 z.2.2.1 z.2.2.2} =
      {z | z.1 ∈ segmentHittingLines z.2.1 z.2.2.1} ∪
      {z | z.1 ∈ segmentHittingLines z.2.2.1 z.2.2.2} ∪
      {z | z.1 ∈ segmentHittingLines z.2.2.2 z.2.1} := by
    ext ⟨p, v₁, v₂, v₃⟩
    simp [mem_triangleAllSidesHittingLines_iff, or_assoc]
  rw [heq]
  have m12 : Measurable fun z : (ℝ × ℝ) × (Plane2 × Plane2 × Plane2) ↦
      (z.1, (z.2.1, z.2.2.1)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)
  have m23 : Measurable fun z : (ℝ × ℝ) × (Plane2 × Plane2 × Plane2) ↦
      (z.1, (z.2.2.1, z.2.2.2)) :=
    measurable_fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd)
  have m31 : Measurable fun z : (ℝ × ℝ) × (Plane2 × Plane2 × Plane2) ↦
      (z.1, (z.2.2.2, z.2.1)) :=
    measurable_fst.prodMk (measurable_snd.snd.snd.prodMk measurable_snd.fst)
  exact ((m12 measurableSet_mem_segmentHittingLines_joint).union
    (m23 measurableSet_mem_segmentHittingLines_joint)).union
    (m31 measurableSet_mem_segmentHittingLines_joint)

lemma dirVec_norm_one (θ : ℝ) : ‖dirVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [dirVec_def, Real.cos_sq_add_sin_sq]

lemma inner_dirVec_normalVec'' (θ θ' : ℝ) :
    ⟪dirVec θ, normalVec θ'⟫_ℝ = Real.sin (θ - θ') := by
  rw [dirVec_def, normalVec_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp [Real.sin_sub]
  ring

lemma cone_lexLE_of_dirVec {θ₀ θ₁ c₀ c₁ : ℝ} (hθ₀ : 0 ≤ θ₀) (h01 : θ₀ < θ₁)
    (hθ₁ : θ₁ < Real.pi) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) :
    lexLE 0 (c₀ • dirVec θ₀ + c₁ • dirVec θ₁) := by
  have hθ₁_pos : 0 < θ₁ := lt_of_le_of_lt hθ₀ h01
  have hsin₁ : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ₁_pos hθ₁
  have hsin₀ : 0 ≤ Real.sin θ₀ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₀ (h01.trans hθ₁).le
  have hy : (c₀ • dirVec θ₀ + c₁ • dirVec θ₁) 1 = c₀ * Real.sin θ₀ + c₁ * Real.sin θ₁ := by
    simp [dirVec_def]
  have hy_nn : 0 ≤ (c₀ • dirVec θ₀ + c₁ • dirVec θ₁) 1 := by
    rw [hy]; positivity
  rcases eq_or_lt_of_le hy_nn with hy0 | hypos
  · right
    refine ⟨by simp [hy0], ?_⟩
    have hc₁0 : c₁ = 0 := by
      have hle : c₁ * Real.sin θ₁ ≤ 0 := by
        have : c₀ * Real.sin θ₀ + c₁ * Real.sin θ₁ = 0 := hy ▸ hy0.symm
        nlinarith [mul_nonneg hc₀ hsin₀]
      have hge : 0 ≤ c₁ * Real.sin θ₁ := mul_nonneg hc₁ hsin₁.le
      exact (mul_eq_zero.mp (le_antisymm hle hge)).resolve_right hsin₁.ne'
    subst hc₁0
    have hx : (c₀ • dirVec θ₀ + (0 : ℝ) • dirVec θ₁) 0 = c₀ * Real.cos θ₀ := by
      simp [dirVec_def]
    rw [hx]
    rcases eq_or_lt_of_le hθ₀ with rfl | hθ₀_pos
    · simpa using hc₀
    · have hsin₀_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (h01.trans hθ₁)
      have hc₀0 : c₀ = 0 := by
        have : c₀ * Real.sin θ₀ + 0 * Real.sin θ₁ = 0 := hy ▸ hy0.symm
        rw [zero_mul, add_zero] at this
        exact (mul_eq_zero.mp this).resolve_right hsin₀_pos.ne'
      simp [hc₀0]
  · exact Or.inl (by simpa using hypos)

lemma cone_lexLT_of_dirVec {θ₀ θ₁ c₀ c₁ : ℝ} (hθ₀ : 0 ≤ θ₀) (h01 : θ₀ < θ₁)
    (hθ₁ : θ₁ < Real.pi) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hpos : 0 < c₀ ∨ 0 < c₁) :
    lexLT 0 (c₀ • dirVec θ₀ + c₁ • dirVec θ₁) := by
  have hθ₁_pos : 0 < θ₁ := lt_of_le_of_lt hθ₀ h01
  have hsin₁ : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ₁_pos hθ₁
  have hsin₀ : 0 ≤ Real.sin θ₀ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₀ (h01.trans hθ₁).le
  have hy : (c₀ • dirVec θ₀ + c₁ • dirVec θ₁) 1 = c₀ * Real.sin θ₀ + c₁ * Real.sin θ₁ := by
    simp [dirVec_def]
  rcases hpos with hc₀_pos | hc₁_pos
  · rcases eq_or_lt_of_le hθ₀ with rfl | hθ₀_pos
    · rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
      · right
        refine ⟨by simp [dirVec_def], ?_⟩
        simpa [dirVec_def] using hc₀_pos
      · left
        have : 0 < c₀ * Real.sin 0 + c₁ * Real.sin θ₁ := by
          simp [mul_pos hc₁_pos hsin₁]
        simpa [hy] using this
    · have hsin₀_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (h01.trans hθ₁)
      left
      have : 0 < c₀ * Real.sin θ₀ + c₁ * Real.sin θ₁ := by
        nlinarith [mul_pos hc₀_pos hsin₀_pos, mul_nonneg hc₁ hsin₁.le]
      simpa [hy] using this
  · left
    have : 0 < c₀ * Real.sin θ₀ + c₁ * Real.sin θ₁ := by
      nlinarith [mul_nonneg hc₀ hsin₀, mul_pos hc₁_pos hsin₁]
    simpa [hy] using this

lemma cone_decomp_of_nonneg_nonpos {θ₀ θ₁ : ℝ} {u : Plane2}
    (hθ₀ : 0 ≤ θ₀) (h01 : θ₀ < θ₁) (hθ₁ : θ₁ < Real.pi)
    (hu₀ : 0 ≤ ⟪u, normalVec θ₀⟫_ℝ) (hu₁ : ⟪u, normalVec θ₁⟫_ℝ ≤ 0) :
    ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ u = c₀ • dirVec θ₀ + c₁ • dirVec θ₁ := by
  have hsin : 0 < Real.sin (θ₁ - θ₀) := sin_sub_pos_of_Ico hθ₀ h01 hθ₁
  let c₀ : ℝ := (-⟪u, normalVec θ₁⟫_ℝ) / Real.sin (θ₁ - θ₀)
  let c₁ : ℝ := ⟪u, normalVec θ₀⟫_ℝ / Real.sin (θ₁ - θ₀)
  refine ⟨c₀, c₁, div_nonneg (neg_nonneg.mpr hu₁) hsin.le, div_nonneg hu₀ hsin.le, ?_⟩
  refine lineInter_eq_of_inner (q₀ := (θ₀, ⟪u, normalVec θ₀⟫_ℝ))
    (q₁ := (θ₁, ⟪u, normalVec θ₁⟫_ℝ)) hsin.ne' rfl rfl |>.trans ?_
  symm
  refine lineInter_eq_of_inner (q₀ := (θ₀, ⟪u, normalVec θ₀⟫_ℝ))
    (q₁ := (θ₁, ⟪u, normalVec θ₁⟫_ℝ)) hsin.ne' ?_ ?_
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_dirVec_normalVec'',
      inner_dirVec_normalVec'', sub_self, Real.sin_zero, mul_zero, zero_add]
    exact div_mul_cancel₀ _ hsin.ne'
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_dirVec_normalVec'',
      inner_dirVec_normalVec'', sub_self, Real.sin_zero, mul_zero, add_zero,
      show θ₀ - θ₁ = -(θ₁ - θ₀) by ring, Real.sin_neg]
    dsimp [c₀]
    field_simp [hsin.ne']

lemma lexLE_add_iff {u v w : Plane2} : lexLE (u + w) (v + w) ↔ lexLE u v := by
  simp only [lexLE_def, PiLp.add_apply]
  constructor <;> rintro (h | ⟨e, h0⟩)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, by linarith⟩

lemma lexLT_sub_of_lexLT_zero {v u : Plane2} (hu : lexLT 0 u) : lexLT (v - u) v := by
  rw [← not_lexLE_iff_lexLT] at hu ⊢
  intro hle
  apply hu
  have h1 := lexLE_add_iff (w := u - v) |>.mpr hle
  convert h1 using 1 <;> ext i <;> simp

lemma lexLE_sub_of_lexLE_zero {v y : Plane2} (hy : lexLE 0 (y - v)) : lexLE v y := by
  have h1 := lexLE_add_iff (w := v) |>.mpr hy
  convert h1 using 1 <;> ext i <;> simp

lemma halfPlaneOf_iff_nonneg {L : PlanarLine} {x : Plane2}
    (hx : L.dist < ⟪x, normalVec L.angle⟫_ℝ) (y : Plane2) :
    y ∈ halfPlaneOf L x ↔ L.dist ≤ ⟪y, normalVec L.angle⟫_ℝ := by
  simp only [halfPlaneOf_def, not_le_of_gt hx, ↓reduceIte]
  rfl

lemma halfPlaneOf_iff_le {L : PlanarLine} {x : Plane2}
    (hx : ⟪x, normalVec L.angle⟫_ℝ < L.dist) (y : Plane2) :
    y ∈ halfPlaneOf L x ↔ ⟪y, normalVec L.angle⟫_ℝ ≤ L.dist := by
  simp only [halfPlaneOf_def, hx.le, ↓reduceIte]
  rfl

/-! ### Cell–pair bijection -/

/-- Canonical cell determined by two intersecting lines `L₀, L₁` (`L₀.angle < L₁.angle`) in `ω`
with `(y, x)`-lexicographic minimum at `lineInter (L₀.angle, L₀.dist) (L₁.angle, L₁.dist)`. -/
def pairCell (ω : Measure (ℝ × ℝ)) (L₀ L₁ : PlanarLine) : Set Plane2 :=
  {y | L₀.dist ≤ ⟪y, normalVec L₀.angle⟫_ℝ} ∩
    {y | ⟪y, normalVec L₁.angle⟫_ℝ ≤ L₁.dist} ∩
    ⋂ L ∈ {L ∈ linesOf ω | L ≠ L₀ ∧ L ≠ L₁},
      halfPlaneOf L (lineInter (L₀.angle, L₀.dist) (L₁.angle, L₁.dist))

lemma mem_pairCell_iff {ω : Measure (ℝ × ℝ)} {L₀ L₁ : PlanarLine} {y : Plane2} :
    y ∈ pairCell ω L₀ L₁ ↔
      (L₀.dist ≤ ⟪y, normalVec L₀.angle⟫_ℝ ∧ ⟪y, normalVec L₁.angle⟫_ℝ ≤ L₁.dist) ∧
      ∀ L ∈ linesOf ω, L ≠ L₀ → L ≠ L₁ →
        y ∈ halfPlaneOf L (lineInter (L₀.angle, L₀.dist) (L₁.angle, L₁.dist)) := by
  simp only [pairCell, mem_inter_iff, mem_ofPred_eq, mem_iInter]
  exact ⟨fun ⟨h, hr⟩ ↦ ⟨h, fun L hL h0 h1 ↦ hr L ⟨hL, h0, h1⟩⟩,
    fun ⟨h, hr⟩ ↦ ⟨h, fun L ⟨hL, h0, h1⟩ ↦ hr L hL h0 h1⟩⟩

private lemma GoodLineConfig.pairCell_spec {ω : Measure (ℝ × ℝ)} (hω : GoodLineConfig ω)
    {L₀ L₁ : PlanarLine} (hL₀ : L₀ ∈ linesOf ω) (hL₁ : L₁ ∈ linesOf ω)
    (h01 : L₀.angle < L₁.angle) :
    pairCell ω L₀ L₁ ∈ tessellationCells ω ∧
      IsLexMin (pairCell ω L₀ L₁) (lineInter (L₀.angle, L₀.dist) (L₁.angle, L₁.dist)) := by
  classical
  let v := lineInter (L₀.angle, L₀.dist) (L₁.angle, L₁.dist)
  have hne : L₀ ≠ L₁ := fun heq ↦ by rw [heq] at h01; exact lt_irrefl _ h01
  have hS : ∀ L ∈ linesOf ω, v ∈ lineSet L → L ∈ ({L₀, L₁} : Finset PlanarLine) := by
    intro L hL hvL
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hv0 : v ∈ lineSet L₀ := lineInter_mem_left h01.ne
    have hv1 : v ∈ lineSet L₁ := lineInter_mem_right h01.ne
    have hempty := hω.no_three_concurrent L₀ hL₀ L₁ hL₁ L hL hne (Ne.symm hnot.1) (Ne.symm hnot.2)
    have hmem : v ∈ lineSet L₀ ∩ lineSet L₁ ∩ lineSet L := ⟨⟨hv0, hv1⟩, hvL⟩
    rw [hempty] at hmem
    exact hmem
  obtain ⟨r, hr_pos, _, hr_disj⟩ := hω.exists_ball_disjoint_other_lines v {L₀, L₁} hS
  let ε : ℝ := r / 4
  have hε_pos : 0 < ε := by positivity
  let x : Plane2 := v + ε • (dirVec L₀.angle + dirVec L₁.angle)
  have hnorm_sum : ‖dirVec L₀.angle + dirVec L₁.angle‖ ≤ 2 := by
    calc
      ‖dirVec L₀.angle + dirVec L₁.angle‖ ≤ ‖dirVec L₀.angle‖ + ‖dirVec L₁.angle‖ :=
        norm_add_le _ _
      _ = 2 := by rw [dirVec_norm_one, dirVec_norm_one]; norm_num
  have hx_ball : x ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm, show x - v = ε • (dirVec L₀.angle + dirVec L₁.angle) by
      dsimp [x]; abel, norm_smul, Real.norm_of_nonneg hε_pos.le]
    calc
      ε * ‖dirVec L₀.angle + dirVec L₁.angle‖ ≤ ε * 2 :=
        mul_le_mul_of_nonneg_left hnorm_sum hε_pos.le
      _ < r := by dsimp [ε]; linarith
  have hsin : 0 < Real.sin (L₁.angle - L₀.angle) :=
    sin_sub_pos_of_Ico L₀.angle_nonneg h01 L₁.angle_lt_pi
  have hx0 : L₀.dist < ⟪x, normalVec L₀.angle⟫_ℝ := by
    have hv0 : ⟪v, normalVec L₀.angle⟫_ℝ = L₀.dist := inner_lineInter_left hsin.ne'
    dsimp [x]
    rw [inner_add_left, real_inner_smul_left, inner_add_left, inner_dirVec_normalVec'',
      inner_dirVec_normalVec'', sub_self, Real.sin_zero, zero_add, hv0]
    linarith [mul_pos hε_pos hsin]
  have hx1 : ⟪x, normalVec L₁.angle⟫_ℝ < L₁.dist := by
    have hv1 : ⟪v, normalVec L₁.angle⟫_ℝ = L₁.dist := inner_lineInter_right hsin.ne'
    dsimp [x]
    rw [inner_add_left, real_inner_smul_left, inner_add_left, inner_dirVec_normalVec'',
      inner_dirVec_normalVec'', sub_self, Real.sin_zero, add_zero, hv1,
      show L₀.angle - L₁.angle = -(L₁.angle - L₀.angle) by ring, Real.sin_neg]
    linarith [mul_pos hε_pos hsin]
  have hx_not : ∀ L ∈ linesOf ω, x ∉ lineSet L := by
    intro L hL hxL
    by_cases h0 : L = L₀
    · subst L; rw [mem_lineSet_iff] at hxL; linarith
    · by_cases h1 : L = L₁
      · subst L; rw [mem_lineSet_iff] at hxL; linarith
      · have hnotS : L ∉ ({L₀, L₁} : Finset PlanarLine) := by simp [h0, h1]
        exact Set.disjoint_left.mp (hr_disj L hL hnotS) hx_ball hxL
  have hcell_eq : cellAt ω x = pairCell ω L₀ L₁ := by
    ext y
    simp only [cellAt_def, pairCell, mem_iInter, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hy
      refine ⟨⟨(halfPlaneOf_iff_nonneg hx0 y).mp (hy L₀ hL₀),
        (halfPlaneOf_iff_le hx1 y).mp (hy L₁ hL₁)⟩, fun L ⟨hL, h0, h1⟩ ↦ ?_⟩
      have hnotS : L ∉ ({L₀, L₁} : Finset PlanarLine) := by simp [h0, h1]
      rw [← halfPlaneOf_eq_of_ball_disjoint hx_ball (hr_disj L hL hnotS)]
      exact hy L hL
    · rintro ⟨⟨hy0, hy1⟩, hy_rest⟩ L hL
      by_cases h0 : L = L₀
      · subst L; exact (halfPlaneOf_iff_nonneg hx0 y).mpr hy0
      · by_cases h1 : L = L₁
        · subst L; exact (halfPlaneOf_iff_le hx1 y).mpr hy1
        · have hnotS : L ∉ ({L₀, L₁} : Finset PlanarLine) := by simp [h0, h1]
          rw [halfPlaneOf_eq_of_ball_disjoint hx_ball (hr_disj L hL hnotS)]
          exact hy_rest L ⟨hL, h0, h1⟩
  refine ⟨⟨x, hx_not, hcell_eq.symm⟩, ?_, ?_⟩
  · rw [← hcell_eq]
    refine mem_iInter₂.mpr fun L hL ↦ ?_
    by_cases h0 : L = L₀
    · rw [h0]
      exact (halfPlaneOf_iff_nonneg hx0 v).mpr
        (by rw [inner_lineInter_left (q₀ := (L₀.angle, L₀.dist)) (q₁ := (L₁.angle, L₁.dist))
          hsin.ne'])
    · by_cases h1 : L = L₁
      · rw [h1]
        exact (halfPlaneOf_iff_le hx1 v).mpr
          (by rw [inner_lineInter_right (q₀ := (L₀.angle, L₀.dist)) (q₁ := (L₁.angle, L₁.dist))
            hsin.ne'])
      · have hnotS : L ∉ ({L₀, L₁} : Finset PlanarLine) := by simp [h0, h1]
        rw [halfPlaneOf_eq_of_ball_disjoint hx_ball (hr_disj L hL hnotS)]
        exact mem_halfPlaneOf_self L v
  · intro y hy
    simp only [pairCell, mem_inter_iff, mem_ofPred_eq] at hy
    have hv0 : ⟪v, normalVec L₀.angle⟫_ℝ = L₀.dist := inner_lineInter_left hsin.ne'
    have hv1 : ⟪v, normalVec L₁.angle⟫_ℝ = L₁.dist := inner_lineInter_right hsin.ne'
    have hu0 : 0 ≤ ⟪y - v, normalVec L₀.angle⟫_ℝ := by
      rw [inner_sub_left, hv0]; linarith [hy.1.1]
    have hu1 : ⟪y - v, normalVec L₁.angle⟫_ℝ ≤ 0 := by
      rw [inner_sub_left, hv1]; linarith [hy.1.2]
    obtain ⟨c₀, c₁, hc₀, hc₁, hdec⟩ :=
      cone_decomp_of_nonneg_nonpos L₀.angle_nonneg h01 L₁.angle_lt_pi hu0 hu1
    exact lexLE_sub_of_lexLE_zero (hdec ▸ cone_lexLE_of_dirVec L₀.angle_nonneg h01 L₁.angle_lt_pi
      hc₀ hc₁)

lemma GoodLineConfig.exists_pair_of_cell_lexMin {ω : Measure (ℝ × ℝ)} (hω : GoodLineConfig ω)
    {c : Set Plane2} (hc : c ∈ tessellationCells ω) {v : Plane2} (hmin : IsLexMin c v) :
    ∃ L₀ ∈ linesOf ω, ∃ L₁ ∈ linesOf ω, L₀.angle < L₁.angle ∧
      v = lineInter (L₀.angle, L₀.dist) (L₁.angle, L₁.dist) ∧
      c = pairCell ω L₀ L₁ ∧
      (∀ L ∈ linesOf ω, v ∈ lineSet L → L = L₀ ∨ L = L₁) := by
  classical
  rcases hc with ⟨x, hx_not, rfl⟩
  let S_set : Set PlanarLine := {L ∈ linesOf ω | v ∈ lineSet L}
  have hS_fin : S_set.Finite := (hω.finite_hitting_closedBall v 0).subset fun L hL ↦
    ⟨hL.1, v, hL.2, Metric.mem_closedBall_self le_rfl⟩
  let S : Finset PlanarLine := hS_fin.toFinset
  have hS_mem : ∀ L, L ∈ S ↔ L ∈ linesOf ω ∧ v ∈ lineSet L := fun L ↦ by
    simp [S, S_set]
  have hv_mem : ∀ L ∈ linesOf ω, v ∈ halfPlaneOf L x := fun L hL ↦ mem_iInter₂.mp hmin.1 L hL
  have hcard_ge : 2 ≤ S.card := by
    by_contra hlt
    have hle1 : S.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hS_empty : ∀ L ∈ linesOf ω, L ∉ (∅ : Finset PlanarLine) → v ∉ lineSet L := by
        intro L hL _ hvL
        have : L ∈ S := (hS_mem L).mpr ⟨hL, hvL⟩
        rw [Finset.card_eq_zero.mp h0] at this
        exact absurd this (Finset.notMem_empty L)
      obtain ⟨r, hr_pos, _, hr_disj⟩ :=
        hω.exists_ball_disjoint_other_lines v ∅ fun L hL hvL ↦
          False.elim (hS_empty L hL (Finset.notMem_empty _) hvL)
      let t : ℝ := r / 2
      have ht_pos : 0 < t := by positivity
      let v' : Plane2 := v - t • dirVec 0
      have hv'_ball : v' ∈ Metric.ball v r := by
        rw [Metric.mem_ball, dist_eq_norm,
          show v' - v = (-t) • dirVec 0 by dsimp [v']; module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, dirVec_norm_one, mul_one]
        dsimp [t]; linarith
      have hv'_cell : v' ∈ cellAt ω x := by
        refine mem_iInter₂.mpr fun L hL ↦ ?_
        have hv_not : v ∉ lineSet L := fun hvL ↦ by
          have : L ∈ S := (hS_mem L).mpr ⟨hL, hvL⟩
          rw [Finset.card_eq_zero.mp h0] at this
          exact absurd this (Finset.notMem_empty L)
        rw [← halfPlaneOf_eq_of_mem_same_side hv_not (mem_halfPlaneOf_self L v) (hv_mem L hL),
          ← halfPlaneOf_eq_of_ball_disjoint hv'_ball (hr_disj L hL (Finset.notMem_empty _))]
        exact mem_halfPlaneOf_self L v'
      have hlt_lex : lexLT v' v := lexLT_sub_dirVec ⟨le_rfl, Real.pi_pos⟩ ht_pos
      exact (not_lexLE_iff_lexLT.mpr hlt_lex) (hmin.2 v' hv'_cell)
    · obtain ⟨L, hSL⟩ := Finset.card_eq_one.mp h1
      have hL : L ∈ linesOf ω := ((hS_mem L).mp (hSL ▸ Finset.mem_singleton_self L)).1
      have hvL : v ∈ lineSet L := ((hS_mem L).mp (hSL ▸ Finset.mem_singleton_self L)).2
      obtain ⟨r, hr_pos, _, hr_disj⟩ :=
        hω.exists_ball_disjoint_other_lines v {L} fun L' hL' hvL' ↦ by
          have : L' ∈ S := (hS_mem L').mpr ⟨hL', hvL'⟩
          rwa [hSL] at this
      let t : ℝ := r / 2
      have ht_pos : 0 < t := by positivity
      let v' : Plane2 := v - t • dirVec L.angle
      have hv'_ball : v' ∈ Metric.ball v r := by
        rw [Metric.mem_ball, dist_eq_norm,
          show v' - v = (-t) • dirVec L.angle by dsimp [v']; module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, dirVec_norm_one, mul_one]
        dsimp [t]; linarith
      have hv'_cell : v' ∈ cellAt ω x := by
        refine mem_iInter₂.mpr fun L' hL' ↦ ?_
        by_cases hLL' : L' = L
        · subst L'
          have hv'L : v' ∈ lineSet L := by
            rw [mem_lineSet_iff] at hvL ⊢
            dsimp [v']
            rw [inner_sub_left, real_inner_smul_left, inner_dirVec_normalVec'', sub_self,
              Real.sin_zero, mul_zero, sub_zero, hvL]
          rw [halfPlaneOf_def]
          split_ifs
          · exact hv'L.le
          · exact hv'L.ge
        · have hnotS : L' ∉ ({L} : Finset PlanarLine) := by simpa using hLL'
          have hv_not : v ∉ lineSet L' := fun hvL' ↦ by
            have : L' ∈ S := (hS_mem L').mpr ⟨hL', hvL'⟩
            rw [hSL, Finset.mem_singleton] at this
            exact hLL' this
          rw [← halfPlaneOf_eq_of_mem_same_side hv_not (mem_halfPlaneOf_self L' v) (hv_mem L' hL'),
            ← halfPlaneOf_eq_of_ball_disjoint hv'_ball (hr_disj L' hL' hnotS)]
          exact mem_halfPlaneOf_self L' v'
      have hlt_lex : lexLT v' v := lexLT_sub_dirVec ⟨L.angle_nonneg, L.angle_lt_pi⟩ ht_pos
      exact (not_lexLE_iff_lexLT.mpr hlt_lex) (hmin.2 v' hv'_cell)
  have hcard_le : S.card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ S.card := by omega
    obtain ⟨L₀, L₁, L₂, hL₀S, hL₁S, hL₂S, h01, h02, h12⟩ :=
      Finset.two_lt_card_iff.mp (lt_of_lt_of_le (by omega) h3)
    obtain ⟨hL₀, hv0⟩ := (hS_mem L₀).mp hL₀S
    obtain ⟨hL₁, hv1⟩ := (hS_mem L₁).mp hL₁S
    obtain ⟨hL₂, hv2⟩ := (hS_mem L₂).mp hL₂S
    have hempty := hω.no_three_concurrent L₀ hL₀ L₁ hL₁ L₂ hL₂ h01 h02 h12
    have hmem : v ∈ lineSet L₀ ∩ lineSet L₁ ∩ lineSet L₂ := ⟨⟨hv0, hv1⟩, hv2⟩
    rw [hempty] at hmem
    exact hmem
  have hcard_eq : S.card = 2 := le_antisymm hcard_le hcard_ge
  obtain ⟨La, Lb, hab, hSab⟩ := Finset.card_eq_two.mp hcard_eq
  obtain ⟨hLa, hva⟩ := (hS_mem La).mp (hSab ▸ Finset.mem_insert_self La {Lb})
  obtain ⟨hLb, hvb⟩ :=
    (hS_mem Lb).mp (hSab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self Lb))
  have hang_ne : La.angle ≠ Lb.angle := fun heq ↦ by
    apply hab
    ext
    · exact heq
    · rw [mem_lineSet_iff] at hva hvb
      rw [← hva, ← hvb, heq]
  have ⟨L₀, hL₀, hv0, L₁, hL₁, hv1, h01, hS_eq⟩ :
      ∃ L₀ ∈ linesOf ω, v ∈ lineSet L₀ ∧ ∃ L₁ ∈ linesOf ω, v ∈ lineSet L₁ ∧
        L₀.angle < L₁.angle ∧ S = {L₀, L₁} := by
    rcases lt_or_gt_of_ne hang_ne with h | h
    · exact ⟨La, hLa, hva, Lb, hLb, hvb, h, hSab⟩
    · exact ⟨Lb, hLb, hvb, La, hLa, hva, h, by rw [hSab, Finset.pair_comm]⟩
  have hv_inter : v = lineInter (L₀.angle, L₀.dist) (L₁.angle, L₁.dist) :=
    lineInter_eq_of_mem h01.ne hv0 hv1
  have hS_only : ∀ L ∈ linesOf ω, v ∈ lineSet L → L = L₀ ∨ L = L₁ := by
    intro L hL hvL
    have : L ∈ S := (hS_mem L).mpr ⟨hL, hvL⟩
    rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  obtain ⟨r, hr_pos, _, hr_disj⟩ := hω.exists_ball_disjoint_other_lines v {L₀, L₁} fun L hL hvL ↦ by
    rcases hS_only L hL hvL with rfl | rfl <;> simp
  have hsin : 0 < Real.sin (L₁.angle - L₀.angle) :=
    sin_sub_pos_of_Ico L₀.angle_nonneg h01 L₁.angle_lt_pi
  have hx0_side : L₀.dist < ⟪x, normalVec L₀.angle⟫_ℝ := by
    by_contra hnot
    have hx0_lt : ⟪x, normalVec L₀.angle⟫_ℝ < L₀.dist :=
      lt_of_le_of_ne (not_lt.mp hnot) (hx_not L₀ hL₀)
    have hL₀_hp : halfPlaneOf L₀ x = {y | ⟪y, normalVec L₀.angle⟫_ℝ ≤ L₀.dist} := by
      simp [halfPlaneOf_def, hx0_lt.le]
    rcases lt_or_gt_of_ne (hx_not L₁ hL₁) with hx1_lt | hx1_gt
    · let ε : ℝ := r / 2
      have hε : 0 < ε := by positivity
      let y := v - ε • dirVec L₁.angle
      have hy_ball : y ∈ Metric.ball v r := by
        rw [Metric.mem_ball, dist_eq_norm,
          show y - v = (-ε) • dirVec L₁.angle by dsimp [y]; module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε, dirVec_norm_one, mul_one]
        dsimp [ε]; linarith
      have hy_cell : y ∈ cellAt ω x := by
        refine mem_iInter₂.mpr fun L hL ↦ ?_
        by_cases h0 : L = L₀
        · subst L
          rw [hL₀_hp]
          change ⟪y, normalVec L₀.angle⟫_ℝ ≤ L₀.dist
          dsimp [y]
          rw [inner_sub_left, real_inner_smul_left, inner_dirVec_normalVec'', hv0]
          linarith [mul_pos hε hsin]
        · by_cases h1 : L = L₁
          · subst L
            simp only [halfPlaneOf_def, hx1_lt.le, ↓reduceIte]
            change ⟪y, normalVec L₁.angle⟫_ℝ ≤ L₁.dist
            dsimp [y]
            rw [inner_sub_left, real_inner_smul_left, inner_dirVec_normalVec'', sub_self,
              Real.sin_zero, mul_zero, sub_zero, hv1]
          · have hnotS : L ∉ ({L₀, L₁} : Finset PlanarLine) := by simp [h0, h1]
            have hv_not : v ∉ lineSet L := fun hvL ↦ by
              rcases hS_only L hL hvL with rfl | rfl <;> contradiction
            rw [← halfPlaneOf_eq_of_mem_same_side hv_not (mem_halfPlaneOf_self L v) (hv_mem L hL),
              ← halfPlaneOf_eq_of_ball_disjoint hy_ball (hr_disj L hL hnotS)]
            exact mem_halfPlaneOf_self L y
      have hy_lt : lexLT y v := lexLT_sub_dirVec ⟨L₁.angle_nonneg, L₁.angle_lt_pi⟩ hε
      exact (not_lexLE_iff_lexLT.mpr hy_lt) (hmin.2 y hy_cell)
    · let ε : ℝ := r / 4
      have hε : 0 < ε := by positivity
      let y := v - ε • (dirVec L₀.angle + dirVec L₁.angle)
      have hnorm_sum : ‖dirVec L₀.angle + dirVec L₁.angle‖ ≤ 2 := by
        calc
          ‖dirVec L₀.angle + dirVec L₁.angle‖ ≤ ‖dirVec L₀.angle‖ + ‖dirVec L₁.angle‖ :=
            norm_add_le _ _
          _ = 2 := by rw [dirVec_norm_one, dirVec_norm_one]; norm_num
      have hy_ball : y ∈ Metric.ball v r := by
        rw [Metric.mem_ball, dist_eq_norm,
          show y - v = (-ε) • (dirVec L₀.angle + dirVec L₁.angle) by dsimp [y]; module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε]
        calc
          ε * ‖dirVec L₀.angle + dirVec L₁.angle‖ ≤ ε * 2 :=
            mul_le_mul_of_nonneg_left hnorm_sum hε.le
          _ < r := by dsimp [ε]; linarith
      have hy_cell : y ∈ cellAt ω x := by
        refine mem_iInter₂.mpr fun L hL ↦ ?_
        by_cases h0 : L = L₀
        · subst L
          rw [hL₀_hp]
          change ⟪y, normalVec L₀.angle⟫_ℝ ≤ L₀.dist
          dsimp [y]
          rw [inner_sub_left, real_inner_smul_left, inner_add_left, inner_dirVec_normalVec'',
            inner_dirVec_normalVec'', sub_self, Real.sin_zero, zero_add, hv0]
          linarith [mul_pos hε hsin]
        · by_cases h1 : L = L₁
          · subst L
            simp only [halfPlaneOf_def, not_le_of_gt hx1_gt, ↓reduceIte]
            change L₁.dist ≤ ⟪y, normalVec L₁.angle⟫_ℝ
            dsimp [y]
            rw [inner_sub_left, real_inner_smul_left, inner_add_left, inner_dirVec_normalVec'',
              inner_dirVec_normalVec'', sub_self, Real.sin_zero, add_zero, hv1,
              show L₀.angle - L₁.angle = -(L₁.angle - L₀.angle) by ring, Real.sin_neg]
            linarith [mul_pos hε hsin]
          · have hnotS : L ∉ ({L₀, L₁} : Finset PlanarLine) := by simp [h0, h1]
            have hv_not : v ∉ lineSet L := fun hvL ↦ by
              rcases hS_only L hL hvL with rfl | rfl <;> contradiction
            rw [← halfPlaneOf_eq_of_mem_same_side hv_not (mem_halfPlaneOf_self L v) (hv_mem L hL),
              ← halfPlaneOf_eq_of_ball_disjoint hy_ball (hr_disj L hL hnotS)]
            exact mem_halfPlaneOf_self L y
      have hy_lt : lexLT y v := by
        have hpos : lexLT 0 (ε • dirVec L₀.angle + ε • dirVec L₁.angle) :=
          cone_lexLT_of_dirVec L₀.angle_nonneg h01 L₁.angle_lt_pi hε.le hε.le (Or.inl hε)
        have : y = v - (ε • dirVec L₀.angle + ε • dirVec L₁.angle) := by
          dsimp [y]; rw [smul_add]
        rw [this]
        exact lexLT_sub_of_lexLT_zero hpos
      exact (not_lexLE_iff_lexLT.mpr hy_lt) (hmin.2 y hy_cell)
  have hx1_side : ⟪x, normalVec L₁.angle⟫_ℝ < L₁.dist := by
    by_contra hnot
    have hx1_gt : L₁.dist < ⟪x, normalVec L₁.angle⟫_ℝ :=
      lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm (hx_not L₁ hL₁))
    let ε : ℝ := r / 2
    have hε : 0 < ε := by positivity
    let y := v - ε • dirVec L₀.angle
    have hy_ball : y ∈ Metric.ball v r := by
      rw [Metric.mem_ball, dist_eq_norm,
        show y - v = (-ε) • dirVec L₀.angle by dsimp [y]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε, dirVec_norm_one, mul_one]
      dsimp [ε]; linarith
    have hy_cell : y ∈ cellAt ω x := by
      refine mem_iInter₂.mpr fun L hL ↦ ?_
      by_cases h0 : L = L₀
      · subst L
        simp only [halfPlaneOf_def, not_le_of_gt hx0_side, ↓reduceIte]
        change L₀.dist ≤ ⟪y, normalVec L₀.angle⟫_ℝ
        dsimp [y]
        rw [inner_sub_left, real_inner_smul_left, inner_dirVec_normalVec'', sub_self,
          Real.sin_zero, mul_zero, sub_zero, hv0]
      · by_cases h1 : L = L₁
        · subst L
          simp only [halfPlaneOf_def, not_le_of_gt hx1_gt, ↓reduceIte]
          change L₁.dist ≤ ⟪y, normalVec L₁.angle⟫_ℝ
          dsimp [y]
          rw [inner_sub_left, real_inner_smul_left, inner_dirVec_normalVec'', hv1,
            show L₀.angle - L₁.angle = -(L₁.angle - L₀.angle) by ring, Real.sin_neg]
          linarith [mul_pos hε hsin]
        · have hnotS : L ∉ ({L₀, L₁} : Finset PlanarLine) := by simp [h0, h1]
          have hv_not : v ∉ lineSet L := fun hvL ↦ by
            rcases hS_only L hL hvL with rfl | rfl <;> contradiction
          rw [← halfPlaneOf_eq_of_mem_same_side hv_not (mem_halfPlaneOf_self L v) (hv_mem L hL),
            ← halfPlaneOf_eq_of_ball_disjoint hy_ball (hr_disj L hL hnotS)]
          exact mem_halfPlaneOf_self L y
    have hy_lt : lexLT y v := lexLT_sub_dirVec ⟨L₀.angle_nonneg, L₀.angle_lt_pi⟩ hε
    exact (not_lexLE_iff_lexLT.mpr hy_lt) (hmin.2 y hy_cell)
  refine ⟨L₀, hL₀, L₁, hL₁, h01, hv_inter, ?_, hS_only⟩
  ext y
  simp only [cellAt_def, pairCell, mem_iInter, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro hy
    refine ⟨⟨(halfPlaneOf_iff_nonneg hx0_side y).mp (hy L₀ hL₀),
      (halfPlaneOf_iff_le hx1_side y).mp (hy L₁ hL₁)⟩, fun L ⟨hL, h0, h1⟩ ↦ ?_⟩
    have hv_not : v ∉ lineSet L := fun hvL ↦ by
      rcases hS_only L hL hvL with rfl | rfl <;> [exact h0 rfl; exact h1 rfl]
    rw [← hv_inter,
      halfPlaneOf_eq_of_mem_same_side hv_not (mem_halfPlaneOf_self L v) (hv_mem L hL)]
    exact hy L hL
  · rintro ⟨⟨hy0, hy1⟩, hy_rest⟩ L hL
    by_cases h0 : L = L₀
    · subst L; exact (halfPlaneOf_iff_nonneg hx0_side y).mpr hy0
    · by_cases h1 : L = L₁
      · subst L; exact (halfPlaneOf_iff_le hx1_side y).mpr hy1
      · have hv_not : v ∉ lineSet L := fun hvL ↦ by
          rcases hS_only L hL hvL with rfl | rfl <;> [exact h0 rfl; exact h1 rfl]
        rw [← halfPlaneOf_eq_of_mem_same_side hv_not (mem_halfPlaneOf_self L v) (hv_mem L hL),
          hv_inter]
        exact hy_rest L ⟨hL, h0, h1⟩

lemma GoodLineConfig.encard_cells_with_lexMin_eq {ω : Measure (ℝ × ℝ)}
    (hω : GoodLineConfig ω) :
    {c ∈ tessellationCells ω | ∃ v, IsLexMin c v ∧ v ∈ unitSquare}.encard =
      factorialLIntegral 2 ω ({q : Fin 2 → ℝ × ℝ |
        (q 0).1 ∈ Ico 0 Real.pi ∧ (q 1).1 ∈ Ico 0 Real.pi ∧ (q 0).1 < (q 1).1 ∧
          lineInter (q 0) (q 1) ∈ unitSquare}.indicator (1 : (Fin 2 → ℝ × ℝ) → ℝ≥0∞)) := by
  classical
  let P_pair : PlanarLine × PlanarLine → Prop := fun p ↦
    p.1 ∈ linesOf ω ∧ p.2 ∈ linesOf ω ∧ p.1.angle < p.2.angle ∧
      lineInter (p.1.angle, p.1.dist) (p.2.angle, p.2.dist) ∈ unitSquare
  have hbij : Set.BijOn (fun p : PlanarLine × PlanarLine ↦ pairCell ω p.1 p.2)
      {p : PlanarLine × PlanarLine | P_pair p}
      {c ∈ tessellationCells ω | ∃ v, IsLexMin c v ∧ v ∈ unitSquare} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨L₀, L₁⟩ ⟨hL₀, hL₁, h01, hv_sq⟩
      obtain ⟨hc, hmin⟩ := hω.pairCell_spec hL₀ hL₁ h01
      exact ⟨hc, _, hmin, hv_sq⟩
    · rintro ⟨L₀, L₁⟩ ⟨hL₀, hL₁, h01, _⟩ ⟨L₀', L₁'⟩ ⟨hL₀', hL₁', h01', _⟩ heq
      obtain ⟨_, hmin⟩ := hω.pairCell_spec hL₀ hL₁ h01
      obtain ⟨_, hmin'⟩ := hω.pairCell_spec hL₀' hL₁' h01'
      dsimp only at heq
      rw [heq] at hmin
      have hv_eq := hmin.eq hmin'
      have hne' : L₀' ≠ L₁' := fun h ↦ by rw [h] at h01'; exact lt_irrefl _ h01'
      have h0_mem : lineInter (L₀'.angle, L₀'.dist) (L₁'.angle, L₁'.dist) ∈ lineSet L₀ := by
        rw [← hv_eq]; exact lineInter_mem_left h01.ne
      have h1_mem : lineInter (L₀'.angle, L₀'.dist) (L₁'.angle, L₁'.dist) ∈ lineSet L₁ := by
        rw [← hv_eq]; exact lineInter_mem_right h01.ne
      have h0'_mem : lineInter (L₀'.angle, L₀'.dist) (L₁'.angle, L₁'.dist) ∈ lineSet L₀' :=
        lineInter_mem_left h01'.ne
      have h1'_mem : lineInter (L₀'.angle, L₀'.dist) (L₁'.angle, L₁'.dist) ∈ lineSet L₁' :=
        lineInter_mem_right h01'.ne
      have hin0 : L₀' = L₀ ∨ L₀' = L₁ := by
        by_contra hnot
        push Not at hnot
        have hne : L₀ ≠ L₁ := fun h ↦ by rw [h] at h01; exact lt_irrefl _ h01
        have hempty :=
          hω.no_three_concurrent L₀ hL₀ L₁ hL₁ L₀' hL₀' hne (Ne.symm hnot.1) (Ne.symm hnot.2)
        have hmem : lineInter (L₀'.angle, L₀'.dist) (L₁'.angle, L₁'.dist) ∈
            lineSet L₀ ∩ lineSet L₁ ∩ lineSet L₀' := ⟨⟨h0_mem, h1_mem⟩, h0'_mem⟩
        rw [hempty] at hmem
        exact hmem
      have hin1 : L₁' = L₀ ∨ L₁' = L₁ := by
        by_contra hnot
        push Not at hnot
        have hne : L₀ ≠ L₁ := fun h ↦ by rw [h] at h01; exact lt_irrefl _ h01
        have hempty :=
          hω.no_three_concurrent L₀ hL₀ L₁ hL₁ L₁' hL₁' hne (Ne.symm hnot.1) (Ne.symm hnot.2)
        have hmem : lineInter (L₀'.angle, L₀'.dist) (L₁'.angle, L₁'.dist) ∈
            lineSet L₀ ∩ lineSet L₁ ∩ lineSet L₁' := ⟨⟨h0_mem, h1_mem⟩, h1'_mem⟩
        rw [hempty] at hmem
        exact hmem
      rcases hin0 with rfl | rfl <;> rcases hin1 with h1 | h1
      · exact absurd h1.symm hne'
      · subst h1; rfl
      · subst h1; linarith
      · exact absurd h1.symm hne'
    · rintro c ⟨hc, v, hmin, hv_sq⟩
      obtain ⟨L₀, hL₀, L₁, hL₁, h01, hv_inter, hc_eq, _⟩ :=
        hω.exists_pair_of_cell_lexMin hc hmin
      exact ⟨(L₀, L₁), ⟨hL₀, hL₁, h01, hv_inter ▸ hv_sq⟩, hc_eq.symm⟩
  have hind_rw : ({q : Fin 2 → ℝ × ℝ |
        (q 0).1 ∈ Ico 0 Real.pi ∧ (q 1).1 ∈ Ico 0 Real.pi ∧ (q 0).1 < (q 1).1 ∧
          lineInter (q 0) (q 1) ∈ unitSquare}.indicator (1 : (Fin 2 → ℝ × ℝ) → ℝ≥0∞)) =
      fun q ↦ if (q 0).1 ∈ Ico 0 Real.pi ∧ (q 1).1 ∈ Ico 0 Real.pi ∧ (q 0).1 < (q 1).1 ∧
          lineInter (q 0) (q 1) ∈ unitSquare then (1 : ℝ≥0∞) else 0 := by
    ext q; simp [indicator_apply]
  have hfact :
      factorialLIntegral 2 ω ({q : Fin 2 → ℝ × ℝ |
        (q 0).1 ∈ Ico 0 Real.pi ∧ (q 1).1 ∈ Ico 0 Real.pi ∧ (q 0).1 < (q 1).1 ∧
          lineInter (q 0) (q 1) ∈ unitSquare}.indicator (1 : (Fin 2 → ℝ × ℝ) → ℝ≥0∞)) =
      ({p : PlanarLine × PlanarLine | P_pair p}.encard : ℝ≥0∞) := by
    rw [hind_rw, factorialLIntegral_two]
    have hlin0 : ∀ q₀ : ℝ × ℝ,
        (∫⁻ q₁ in ({q₀} : Set (ℝ × ℝ))ᶜ,
          (if (![q₀, q₁] 0).1 ∈ Ico 0 Real.pi ∧ (![q₀, q₁] 1).1 ∈ Ico 0 Real.pi ∧
              (![q₀, q₁] 0).1 < (![q₀, q₁] 1).1 ∧
              lineInter (![q₀, q₁] 0) (![q₀, q₁] 1) ∈ unitSquare then (1 : ℝ≥0∞) else 0) ∂ω) =
        ∑' L₁ : linesOf ω,
          if q₀.1 ∈ Ico 0 Real.pi ∧ q₀.1 < L₁.1.angle ∧
              lineInter q₀ (L₁.1.angle, L₁.1.dist) ∈ unitSquare then 1 else 0 := by
      intro q₀
      have hcongr :
          (∫⁻ q₁ in ({q₀} : Set (ℝ × ℝ))ᶜ,
            (if (![q₀, q₁] 0).1 ∈ Ico 0 Real.pi ∧ (![q₀, q₁] 1).1 ∈ Ico 0 Real.pi ∧
                (![q₀, q₁] 0).1 < (![q₀, q₁] 1).1 ∧
                lineInter (![q₀, q₁] 0) (![q₀, q₁] 1) ∈ unitSquare
              then (1 : ℝ≥0∞) else 0) ∂ω) =
          (∫⁻ q₁ in ({q₀} : Set (ℝ × ℝ))ᶜ,
            (if q₀.1 ∈ Ico 0 Real.pi ∧ q₁.1 ∈ Ico 0 Real.pi ∧ q₀.1 < q₁.1 ∧
                lineInter q₀ q₁ ∈ unitSquare then (1 : ℝ≥0∞) else 0) ∂ω) := by
        refine setLIntegral_congr_fun (measurableSet_singleton q₀).compl fun q₁ _ ↦ ?_
        rfl
      rw [hcongr, ← lintegral_indicator (measurableSet_singleton q₀).compl]
      have hm : Measurable fun q₁ : ℝ × ℝ ↦ ({q₀} : Set (ℝ × ℝ))ᶜ.indicator
          (fun q₁ ↦ if q₀.1 ∈ Ico 0 Real.pi ∧ q₁.1 ∈ Ico 0 Real.pi ∧ q₀.1 < q₁.1 ∧
              lineInter q₀ q₁ ∈ unitSquare then (1 : ℝ≥0∞) else 0) q₁ := by
        refine Measurable.indicator ?_ (measurableSet_singleton q₀).compl
        refine Measurable.ite ?_ measurable_const measurable_const
        by_cases hq₀ : q₀.1 ∈ Ico 0 Real.pi
        · simp only [hq₀, true_and, Set.ofPred_and]
          exact ((measurableSet_Ico (a := (0 : ℝ)) (b := Real.pi)).preimage measurable_fst).inter
            ((measurableSet_lt measurable_const measurable_fst).inter
            ((measurable_lineInter_of measurable_const measurable_id)
              measurableSet_unitSquare))
        · simp [hq₀]
      rw [hω.lintegral_eq_tsum hm]
      congr 1; ext L₁
      have hL₁_mem : L₁.1.angle ∈ Ico 0 Real.pi := ⟨L₁.1.angle_nonneg, L₁.1.angle_lt_pi⟩
      by_cases hlt : q₀.1 < L₁.1.angle
      · have hne : (L₁.1.angle, L₁.1.dist) ≠ q₀ := fun heq ↦ by
          have : L₁.1.angle = q₀.1 := congrArg Prod.fst heq
          linarith
        simp only [Set.indicator_of_mem (mem_compl_singleton_iff.mpr hne), hL₁_mem, hlt, true_and]
      · simp [Set.indicator, hlt]
    simp_rw [hlin0]
    have _ := hω.countable_linesOf
    have hm_outer : Measurable fun q₀ : ℝ × ℝ ↦
        ∑' L₁ : linesOf ω,
          if q₀.1 ∈ Ico 0 Real.pi ∧ q₀.1 < L₁.1.angle ∧
              lineInter q₀ (L₁.1.angle, L₁.1.dist) ∈ unitSquare then (1 : ℝ≥0∞) else 0 := by
      simp_rw [tsum_eq_iSup_sum]
      refine Measurable.iSup fun s ↦ Finset.measurable_sum s fun L₁ _ ↦ ?_
      refine Measurable.ite ?_ measurable_const measurable_const
      simp only [Set.ofPred_and]
      exact ((measurableSet_Ico (a := (0 : ℝ)) (b := Real.pi)).preimage measurable_fst).inter
        ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurable_lineInter_of measurable_id measurable_const)
          measurableSet_unitSquare))
    rw [hω.lintegral_eq_tsum hm_outer]
    have htsum :
        (∑' L₀ : linesOf ω, ∑' L₁ : linesOf ω,
          if (L₀.1.angle ∈ Ico 0 Real.pi ∧ L₀.1.angle < L₁.1.angle ∧
              lineInter (L₀.1.angle, L₀.1.dist) (L₁.1.angle, L₁.1.dist) ∈ unitSquare)
          then (1 : ℝ≥0∞) else 0) =
        ∑' p : PlanarLine × PlanarLine, if p ∈ {p | P_pair p} then (1 : ℝ≥0∞) else 0 := by
      rw [← tsum_prod' (f := fun p : linesOf ω × linesOf ω ↦
        if p.1.1.angle ∈ Ico 0 Real.pi ∧ p.1.1.angle < p.2.1.angle ∧
            lineInter (p.1.1.angle, p.1.1.dist) (p.2.1.angle, p.2.1.dist) ∈ unitSquare
        then (1 : ℝ≥0∞) else 0)]
      refine tsum_eq_tsum_of_ne_zero_bij
        (fun p ↦
          have hp : P_pair p.1 := by
            simpa only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
              not_not, mem_ofPred_eq] using p.2
          (⟨p.1.1, hp.1⟩, ⟨p.1.2, hp.2.1⟩)) ?_ ?_ ?_
      · intro a b hab
        ext1
        exact Prod.ext (congrArg (fun z ↦ z.1.1) hab) (congrArg (fun z ↦ z.2.1) hab)
      · intro x hx
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
          not_not] at hx
        refine ⟨⟨(x.1.1, x.2.1), ?_⟩, ?_⟩
        · simp [Function.mem_support, P_pair, x.1.2, x.2.2, hx.2.1, hx.2.2]
        · ext <;> rfl
      · intro p
        have hp : P_pair p.1 := by
          simpa only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
            not_not, mem_ofPred_eq] using p.2
        have h1 : p.1.1.angle ∈ Ico 0 Real.pi ∧ p.1.1.angle < p.1.2.angle ∧
            lineInter (p.1.1.angle, p.1.1.dist) (p.1.2.angle, p.1.2.dist) ∈ unitSquare :=
          ⟨⟨p.1.1.angle_nonneg, p.1.1.angle_lt_pi⟩, hp.2.2.1, hp.2.2.2⟩
        have h2 : p.1 ∈ {p | P_pair p} := mem_ofPred_eq.mpr hp
        simp only [h1.1, h1.2.1, h1.2.2, h2, and_self, ↓reduceIte]
    rw [htsum, tsum_ite_one_eq_encard]
  rw [← hbij.injOn.encard_image, hbij.image_eq] at hfact
  exact hfact.symm

end Papers.arxiv_2209_14121
