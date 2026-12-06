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

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2209_14121.LineProcess
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic

/-!
# Planar Line Tessellations, Palm Typical Cell, and Cell–Line Bijections

This module formalizes the planar tessellation induced by a line configuration `ω : Measure (ℝ × ℝ)`
on `[0, π) × ℝ`, the `(y, x)`-lexicographic minimum vertex `m(c)`, the Palm typical-cell
distribution `P_Z` (`Eq. (6)`, `Triangles_Final.tex:560-563`), and the deterministic bijections
identifying tessellation cells (and triangle cells) whose minimal vertex lies in `[0, 1]²` with
pairs (and void-conditioned triples) of lines in general-position configurations.

## Main declarations

* `Papers.arxiv_2209_14121.lineInter`, `Papers.arxiv_2209_14121.sin_sub_pos_of_Ico`:
  intersection point of two non-parallel planar lines and angle-difference positivity on `[0, π)`.
* `Papers.arxiv_2209_14121.lexLE`, `Papers.arxiv_2209_14121.lexLT`,
  `Papers.arxiv_2209_14121.IsLexMin`: `(y, x)`-lexicographic order on `Plane2` and minimal vertex.
* `Papers.arxiv_2209_14121.halfPlaneOf`, `Papers.arxiv_2209_14121.linesOf`,
  `Papers.arxiv_2209_14121.cellAt`, `Papers.arxiv_2209_14121.tessellationCells`,
  `Papers.arxiv_2209_14121.IsTriangle`, `Papers.arxiv_2209_14121.unitSquare`:
  planar line tessellation cells and triangles.
* `Papers.arxiv_2209_14121.palmCellNumerator`, `Papers.arxiv_2209_14121.palmCellDenominator`,
  `Papers.arxiv_2209_14121.palmTypicalCellProb`: Palm typical-cell distribution `P_Z`
  (`Eq. (6)`, `Triangles_Final.tex:560-563`).
* `Papers.arxiv_2209_14121.triangleAllSidesHittingLines`: set of line coordinates hitting any
  of the three sides of a triangle.
* `Papers.arxiv_2209_14121.GoodLineConfig`: general-position regularity predicate for a line
  configuration (integer-valued, locally finite, simple, supported on `[0, π) × ℝ`, no three
  concurrent lines), together with the exact cell-pair and triangle-triple bijections and
  definitional lemmas (`triAngle₂_def`, `triDist₂_def`, `triSideLen₃_def`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2209_14121

/-! ### Inner-product identities and line intersections -/

private lemma inner_dirVec_normalVec' (θ θ' : ℝ) :
    ⟪dirVec θ, normalVec θ'⟫_ℝ = Real.sin (θ - θ') := by
  rw [dirVec_def, normalVec_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp [Real.sin_sub]
  ring

private lemma inner_normalVec_normalVec' (θ θ' : ℝ) :
    ⟪normalVec θ, normalVec θ'⟫_ℝ = Real.cos (θ - θ') := by
  rw [normalVec_def, normalVec_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp [Real.cos_sub]
  ring

private lemma dirVec_sub_pi (θ : ℝ) : dirVec (θ - Real.pi) = -dirVec θ := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [dirVec_def, Real.cos_sub_pi, Real.sin_sub_pi]

private lemma normalVec_sub_pi (θ : ℝ) : normalVec (θ - Real.pi) = -normalVec θ := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [normalVec_def, Real.cos_sub_pi, Real.sin_sub_pi]

lemma sin_sub_pos_of_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < Real.pi) :
    0 < Real.sin (b - a) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

lemma sin_sub_ne_zero_of_Ico {a b : ℝ} (ha : a ∈ Ico 0 Real.pi) (hb : b ∈ Ico 0 Real.pi)
    (hne : a ≠ b) : Real.sin (b - a) ≠ 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (sin_sub_pos_of_Ico ha.1 h hb.2).ne'
  · rw [← neg_sub a b, Real.sin_neg]
    exact neg_ne_zero.mpr (sin_sub_pos_of_Ico hb.1 h ha.2).ne'

/-- Unique intersection point of two non-parallel lines parametrized by `(θ₀, d₀)` and
`(θ₁, d₁)`. -/
@[expose] def lineInter (q₀ q₁ : ℝ × ℝ) : Plane2 :=
  (1 / Real.sin (q₁.1 - q₀.1)) • (q₀.2 • dirVec q₁.1 - q₁.2 • dirVec q₀.1)

lemma lineInter_def (q₀ q₁ : ℝ × ℝ) :
    lineInter q₀ q₁ =
      (1 / Real.sin (q₁.1 - q₀.1)) • (q₀.2 • dirVec q₁.1 - q₁.2 • dirVec q₀.1) := rfl

lemma inner_normalVec_measurable (θ : ℝ) :
    Measurable fun x : Plane2 ↦ ⟪x, normalVec θ⟫_ℝ :=
  (continuous_id.inner continuous_const).measurable

lemma continuous_dirVec : Continuous dirVec := by
  rw [show dirVec = fun θ : ℝ ↦ WithLp.toLp 2 ![Real.cos θ, Real.sin θ] by
    ext θ i; fin_cases i <;> rfl]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
  exact continuous_pi fun i ↦ by
    fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin]

lemma measurable_lineInter :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ lineInter p.1 p.2 := by
  have h1 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ 1 / Real.sin (p.2.1 - p.1.1) :=
    (measurable_const (a := (1 : ℝ))).div
      (Real.continuous_sin.comp (continuous_snd.fst.sub continuous_fst.fst)).measurable
  have h2 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      p.1.2 • dirVec p.2.1 - p.2.2 • dirVec p.1.1 :=
    (measurable_fst.snd.smul (continuous_dirVec.measurable.comp measurable_snd.fst)).sub
      (measurable_snd.snd.smul (continuous_dirVec.measurable.comp measurable_fst.fst))
  exact h1.smul h2

lemma inner_lineInter_left {q₀ q₁ : ℝ × ℝ} (hsin : Real.sin (q₁.1 - q₀.1) ≠ 0) :
    ⟪lineInter q₀ q₁, normalVec q₀.1⟫_ℝ = q₀.2 := by
  rw [lineInter_def, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, inner_dirVec_normalVec', inner_dirVec_normalVec', sub_self,
    Real.sin_zero]
  field_simp [hsin]
  ring

lemma inner_lineInter_right {q₀ q₁ : ℝ × ℝ} (hsin : Real.sin (q₁.1 - q₀.1) ≠ 0) :
    ⟪lineInter q₀ q₁, normalVec q₁.1⟫_ℝ = q₁.2 := by
  rw [lineInter_def, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, inner_dirVec_normalVec', inner_dirVec_normalVec', sub_self,
    Real.sin_zero]
  have hneg : Real.sin (q₀.1 - q₁.1) = -Real.sin (q₁.1 - q₀.1) := by
    rw [← neg_sub q₁.1 q₀.1, Real.sin_neg]
  rw [hneg]
  field_simp [hsin]
  ring

lemma lineInter_eq_of_inner {q₀ q₁ : ℝ × ℝ} {v : Plane2}
    (hsin : Real.sin (q₁.1 - q₀.1) ≠ 0)
    (h0 : ⟪v, normalVec q₀.1⟫_ℝ = q₀.2) (h1 : ⟪v, normalVec q₁.1⟫_ℝ = q₁.2) :
    v = lineInter q₀ q₁ := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ?_)
  have e0 : ⟪v, normalVec q₀.1⟫_ℝ = ⟪lineInter q₀ q₁, normalVec q₀.1⟫_ℝ :=
    h0.trans (inner_lineInter_left hsin).symm
  have e1 : ⟪v, normalVec q₁.1⟫_ℝ = ⟪lineInter q₀ q₁, normalVec q₁.1⟫_ℝ :=
    h1.trans (inner_lineInter_right hsin).symm
  simp only [normalVec_def, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial] at e0 e1
  set dv0 := v 0 - lineInter q₀ q₁ 0
  set dv1 := v 1 - lineInter q₀ q₁ 1
  have hd0 : -Real.sin q₀.1 * dv0 + Real.cos q₀.1 * dv1 = 0 := by linarith
  have hd1 : -Real.sin q₁.1 * dv0 + Real.cos q₁.1 * dv1 = 0 := by linarith
  have hdv0 : Real.sin (q₁.1 - q₀.1) * dv0 = 0 := by
    have hA : Real.sin q₁.1 * dv0 - Real.cos q₁.1 * dv1 =
        -(-Real.sin q₁.1 * dv0 + Real.cos q₁.1 * dv1) := by ring
    have hB : Real.sin q₀.1 * dv0 - Real.cos q₀.1 * dv1 =
        -(-Real.sin q₀.1 * dv0 + Real.cos q₀.1 * dv1) := by ring
    calc
      Real.sin (q₁.1 - q₀.1) * dv0
        = (Real.sin q₁.1 * Real.cos q₀.1 - Real.cos q₁.1 * Real.sin q₀.1) * dv0 := by
          rw [Real.sin_sub]
      _ = Real.cos q₀.1 * (Real.sin q₁.1 * dv0 - Real.cos q₁.1 * dv1) -
            Real.cos q₁.1 * (Real.sin q₀.1 * dv0 - Real.cos q₀.1 * dv1) := by ring
      _ = 0 := by rw [hA, hB, hd0, hd1]; ring
  have hdv0_zero : dv0 = 0 := (mul_eq_zero.mp hdv0).resolve_left hsin
  have hdv1 : Real.sin (q₁.1 - q₀.1) * dv1 = 0 := by
    calc
      Real.sin (q₁.1 - q₀.1) * dv1
        = (Real.sin q₁.1 * Real.cos q₀.1 - Real.cos q₁.1 * Real.sin q₀.1) * dv1 := by
          rw [Real.sin_sub]
      _ = Real.sin q₁.1 * (-Real.sin q₀.1 * dv0 + Real.cos q₀.1 * dv1) -
            Real.sin q₀.1 * (-Real.sin q₁.1 * dv0 + Real.cos q₁.1 * dv1) := by ring
      _ = 0 := by rw [hd0, hd1]; ring
  have hdv1_zero : dv1 = 0 := (mul_eq_zero.mp hdv1).resolve_left hsin
  exact ⟨sub_eq_zero.mp hdv0_zero, sub_eq_zero.mp hdv1_zero⟩

lemma lineInter_mem_left {L₀ L₁ : PlanarLine} (hne : L₀.angle ≠ L₁.angle) :
    lineInter (L₀.angle, L₀.dist) (L₁.angle, L₁.dist) ∈ lineSet L₀ := by
  rw [mem_lineSet_iff]
  exact inner_lineInter_left (sin_sub_ne_zero_of_Ico ⟨L₀.angle_nonneg, L₀.angle_lt_pi⟩
    ⟨L₁.angle_nonneg, L₁.angle_lt_pi⟩ hne)

lemma lineInter_mem_right {L₀ L₁ : PlanarLine} (hne : L₀.angle ≠ L₁.angle) :
    lineInter (L₀.angle, L₀.dist) (L₁.angle, L₁.dist) ∈ lineSet L₁ := by
  rw [mem_lineSet_iff]
  exact inner_lineInter_right (sin_sub_ne_zero_of_Ico ⟨L₀.angle_nonneg, L₀.angle_lt_pi⟩
    ⟨L₁.angle_nonneg, L₁.angle_lt_pi⟩ hne)

lemma lineInter_eq_of_mem {L₀ L₁ : PlanarLine} (hne : L₀.angle ≠ L₁.angle) {v : Plane2}
    (h0 : v ∈ lineSet L₀) (h1 : v ∈ lineSet L₁) :
    v = lineInter (L₀.angle, L₀.dist) (L₁.angle, L₁.dist) :=
  lineInter_eq_of_inner (sin_sub_ne_zero_of_Ico ⟨L₀.angle_nonneg, L₀.angle_lt_pi⟩
    ⟨L₁.angle_nonneg, L₁.angle_lt_pi⟩ hne) h0 h1

lemma eq_of_two_points_mem_lineSet {L₀ L₁ : PlanarLine} {u v : Plane2} (huv : u ≠ v)
    (hu0 : u ∈ lineSet L₀) (hv0 : v ∈ lineSet L₀)
    (hu1 : u ∈ lineSet L₁) (hv1 : v ∈ lineSet L₁) : L₀ = L₁ := by
  by_cases hne : L₀.angle = L₁.angle
  · ext
    · exact hne
    · rw [← hu0, ← hu1, hne]
  · exfalso
    have hu := lineInter_eq_of_mem hne hu0 hu1
    have hv := lineInter_eq_of_mem hne hv0 hv1
    exact huv (hu.trans hv.symm)

/-! ### `(y, x)`-lexicographic order and convex triangles -/

/-- `(y, x)`-lexicographic order on `Plane2`: `u ≤_lex v` iff `u₁ < v₁` or `(u₁ = v₁ ∧ u₀ ≤ v₀)`.
This matches the orientation convention in `Triangles_Final.tex:559-565, 641, 852`. -/
@[expose] def lexLE (u v : Plane2) : Prop :=
  u 1 < v 1 ∨ (u 1 = v 1 ∧ u 0 ≤ v 0)

/-- Strict `(y, x)`-lexicographic order on `Plane2`. -/
@[expose] def lexLT (u v : Plane2) : Prop :=
  u 1 < v 1 ∨ (u 1 = v 1 ∧ u 0 < v 0)

lemma lexLE_def (u v : Plane2) : lexLE u v ↔ u 1 < v 1 ∨ (u 1 = v 1 ∧ u 0 ≤ v 0) := Iff.rfl

lemma lexLE_refl (u : Plane2) : lexLE u u := Or.inr ⟨rfl, le_rfl⟩

lemma lexLE_trans {u v w : Plane2} (huv : lexLE u v) (hvw : lexLE v w) : lexLE u w := by
  rcases huv with h1 | ⟨e1, h0⟩ <;> rcases hvw with h2 | ⟨e2, h0'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, h0.trans h0'⟩

lemma lexLE_antisymm {u v : Plane2} (huv : lexLE u v) (hvu : lexLE v u) : u = v := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rcases huv with h1 | ⟨e1, h0⟩ <;> rcases hvu with h2 | ⟨e2, h0'⟩
    · linarith
    · linarith
    · linarith
    · exact le_antisymm h0 h0'
  · rcases huv with h1 | ⟨e1, _⟩ <;> rcases hvu with h2 | ⟨e2, _⟩
    · linarith
    · linarith
    · linarith
    · exact e1

lemma lexLE_total (u v : Plane2) : lexLE u v ∨ lexLE v u := by
  rcases lt_trichotomy (u 1) (v 1) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total (u 0) (v 0) with h0 | h0
    · exact Or.inl (Or.inr ⟨h, h0⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h0⟩)
  · exact Or.inr (Or.inl h)

lemma not_lexLE_iff_lexLT {u v : Plane2} : ¬ lexLE u v ↔ lexLT v u := by
  unfold lexLE lexLT
  constructor
  · intro h
    push Not at h
    rcases lt_or_eq_of_le h.1 with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, h.2 heq.symm⟩
  · intro h
    push Not
    rcases h with hlt | ⟨heq, h0⟩
    · exact ⟨hlt.le, fun heq' ↦ by linarith⟩
    · exact ⟨heq.le, fun _ ↦ h0⟩

lemma lexLT_of_add_dirVec {v : Plane2} {θ z : ℝ} (hθ : θ ∈ Ico 0 Real.pi) (hz : 0 < z) :
    lexLT v (v + z • dirVec θ) := by
  by_cases hθ0 : θ = 0
  · subst hθ0
    right
    simp [dirVec_def, hz]
  · left
    have hθpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hθ.2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dirVec_def, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith [mul_pos hz hsin]

lemma lexLT_sub_dirVec {v : Plane2} {θ z : ℝ} (hθ : θ ∈ Ico 0 Real.pi) (hz : 0 < z) :
    lexLT (v - z • dirVec θ) v := by
  have h := lexLT_of_add_dirVec (v := v - z • dirVec θ) hθ hz
  rwa [sub_add_cancel] at h

/-- `v` is the `(y, x)`-lexicographically smallest point of `S ⊆ Plane2` (`m(S)` in
`Triangles_Final.tex:559-563`). -/
@[expose] def IsLexMin (S : Set Plane2) (v : Plane2) : Prop :=
  v ∈ S ∧ ∀ y ∈ S, lexLE v y

lemma IsLexMin.eq {S : Set Plane2} {v₁ v₂ : Plane2} (h₁ : IsLexMin S v₁)
    (h₂ : IsLexMin S v₂) : v₁ = v₂ :=
  lexLE_antisymm (h₁.2 v₂ h₂.1) (h₂.2 v₁ h₁.1)

lemma IsLexMin.vadd_neg {S : Set Plane2} {v : Plane2} :
    IsLexMin ((fun y ↦ y - v) '' S) 0 ↔ IsLexMin S v := by
  constructor
  · rintro ⟨⟨y, hy, hy0⟩, hmin⟩
    have hyv : y = v := sub_eq_zero.mp hy0
    subst hyv
    refine ⟨hy, fun w hw ↦ ?_⟩
    have h := hmin (w - y) ⟨w, hw, rfl⟩
    rcases h with h1 | ⟨e1, h0⟩
    · left; simp only [PiLp.zero_apply, PiLp.sub_apply] at h1; linarith
    · right; simp only [PiLp.zero_apply, PiLp.sub_apply] at e1 h0; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hv, hmin⟩
    refine ⟨⟨v, hv, sub_self v⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rcases hmin y hy with h1 | ⟨e1, h0⟩
    · left; simp only [PiLp.zero_apply, PiLp.sub_apply]; linarith
    · right; simp only [PiLp.zero_apply, PiLp.sub_apply]; exact ⟨by linarith, by linarith⟩

lemma mem_convexHull_triple_iff {v₁ v₂ v₃ x : Plane2} :
    x ∈ convexHull ℝ ({v₁, v₂, v₃} : Set Plane2) ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        a • v₁ + b • v₂ + c • v₃ = x := by
  let S : Set Plane2 := {y | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
    a • v₁ + b • v₂ + c • v₃ = y}
  have hS_conv : Convex ℝ S := by
    intro x₁ hx₁ x₂ hx₂ t₁ t₂ ht₁ ht₂ ht12
    rcases hx₁ with ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hsum₁, rfl⟩
    rcases hx₂ with ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hsum₂, rfl⟩
    refine ⟨t₁ * a₁ + t₂ * a₂, t₁ * b₁ + t₂ * b₂, t₁ * c₁ + t₂ * c₂,
      by positivity, by positivity, by positivity, ?_, ?_⟩
    · linear_combination t₁ * hsum₁ + t₂ * hsum₂ + ht12
    · simp only [smul_add, smul_smul]; module
  have hv1 : v₁ ∈ S := ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
  have hv2 : v₂ ∈ S := ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
  have hv3 : v₃ ∈ S := ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
  constructor
  · intro hx
    have hsub : convexHull ℝ ({v₁, v₂, v₃} : Set Plane2) ⊆ S := by
      refine convexHull_min ?_ hS_conv
      rintro y (rfl | rfl | rfl) <;> assumption
    exact hsub hx
  · rintro ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
    have hv1' : v₁ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set Plane2) := subset_convexHull _ _ (by simp)
    have hv2' : v₂ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set Plane2) := subset_convexHull _ _ (by simp)
    have hv3' : v₃ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set Plane2) := subset_convexHull _ _ (by simp)
    have hc_hull : Convex ℝ (convexHull ℝ ({v₁, v₂, v₃} : Set Plane2)) := convex_convexHull _ _
    by_cases h1c : 1 - c = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      have hc1 : c = 1 := by linarith
      subst ha0 hb0 hc1
      simpa using hv3'
    · have h1c_pos : 0 < 1 - c := lt_of_le_of_ne (by linarith) (Ne.symm h1c)
      have hab_mem : (a / (1 - c)) • v₁ + (b / (1 - c)) • v₂ ∈
          convexHull ℝ ({v₁, v₂, v₃} : Set Plane2) :=
        hc_hull hv1' hv2' (div_nonneg ha h1c_pos.le) (div_nonneg hb h1c_pos.le)
          (by field_simp; linarith)
      have hfull := hc_hull hab_mem hv3' h1c_pos.le hc (by linarith)
      convert hfull using 1
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1c_pos.ne',
        mul_div_cancel₀ _ h1c_pos.ne']

lemma IsLexMin.mem_triple_of_convexHull {v₁ v₂ v₃ v : Plane2}
    (h : IsLexMin (convexHull ℝ ({v₁, v₂, v₃} : Set Plane2)) v) :
    v = v₁ ∨ v = v₂ ∨ v = v₃ := by
  rcases mem_convexHull_triple_iff.mp h.1 with ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
  have hmin1 := h.2 v₁ (subset_convexHull _ _ (by simp))
  have hmin2 := h.2 v₂ (subset_convexHull _ _ (by simp))
  have hmin3 := h.2 v₃ (subset_convexHull _ _ (by simp))
  have h1_le : a * v₁ 1 + b * v₂ 1 + c * v₃ 1 ≤ v₁ 1 := by
    rcases hmin1 with hlt | ⟨heq, _⟩
    · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hlt.le
    · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using heq.le
  have h2_le : a * v₁ 1 + b * v₂ 1 + c * v₃ 1 ≤ v₂ 1 := by
    rcases hmin2 with hlt | ⟨heq, _⟩
    · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hlt.le
    · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using heq.le
  have h3_le : a * v₁ 1 + b * v₂ 1 + c * v₃ 1 ≤ v₃ 1 := by
    rcases hmin3 with hlt | ⟨heq, _⟩
    · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hlt.le
    · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using heq.le
  have ha1 : a * (v₁ 1 - (a * v₁ 1 + b * v₂ 1 + c * v₃ 1)) = 0 ∧
      b * (v₂ 1 - (a * v₁ 1 + b * v₂ 1 + c * v₃ 1)) = 0 ∧
      c * (v₃ 1 - (a * v₁ 1 + b * v₂ 1 + c * v₃ 1)) = 0 := by
    have hcomb : a * (v₁ 1 - (a * v₁ 1 + b * v₂ 1 + c * v₃ 1)) +
        b * (v₂ 1 - (a * v₁ 1 + b * v₂ 1 + c * v₃ 1)) +
        c * (v₃ 1 - (a * v₁ 1 + b * v₂ 1 + c * v₃ 1)) = 0 := by
      calc
        _ = (a * v₁ 1 + b * v₂ 1 + c * v₃ 1) * (1 - (a + b + c)) := by ring
        _ = 0 := by rw [hsum]; ring
    have ha_nn : 0 ≤ a * (v₁ 1 - (a * v₁ 1 + b * v₂ 1 + c * v₃ 1)) :=
      mul_nonneg ha (sub_nonneg.mpr h1_le)
    have hb_nn : 0 ≤ b * (v₂ 1 - (a * v₁ 1 + b * v₂ 1 + c * v₃ 1)) :=
      mul_nonneg hb (sub_nonneg.mpr h2_le)
    have hc_nn : 0 ≤ c * (v₃ 1 - (a * v₁ 1 + b * v₂ 1 + c * v₃ 1)) :=
      mul_nonneg hc (sub_nonneg.mpr h3_le)
    exact ⟨by linarith, by linarith, by linarith⟩
  have h_le0 : ∀ (t : ℝ) (vt : Plane2), 0 ≤ t →
      t * (vt 1 - (a * v₁ 1 + b * v₂ 1 + c * v₃ 1)) = 0 →
      lexLE (a • v₁ + b • v₂ + c • v₃) vt →
      t * (vt 0 - (a * v₁ 0 + b * v₂ 0 + c * v₃ 0)) ≥ 0 := by
    intro t vt ht h1 hmin
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simp
    · have hy : vt 1 = a * v₁ 1 + b * v₂ 1 + c * v₃ 1 := by
        linarith [(mul_eq_zero.mp h1).resolve_left htpos.ne']
      rcases hmin with hlt | ⟨_, h0⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hlt
        linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
        exact mul_nonneg htpos.le (sub_nonneg.mpr h0)
  have ha0_nn := h_le0 a v₁ ha ha1.1 hmin1
  have hb0_nn := h_le0 b v₂ hb ha1.2.1 hmin2
  have hc0_nn := h_le0 c v₃ hc ha1.2.2 hmin3
  have hcomb0 : a * (v₁ 0 - (a * v₁ 0 + b * v₂ 0 + c * v₃ 0)) +
      b * (v₂ 0 - (a * v₁ 0 + b * v₂ 0 + c * v₃ 0)) +
      c * (v₃ 0 - (a * v₁ 0 + b * v₂ 0 + c * v₃ 0)) = 0 := by
    calc
      _ = (a * v₁ 0 + b * v₂ 0 + c * v₃ 0) * (1 - (a + b + c)) := by ring
      _ = 0 := by rw [hsum]; ring
  have ha0_eq : a * (v₁ 0 - (a * v₁ 0 + b * v₂ 0 + c * v₃ 0)) = 0 := by linarith
  have hb0_eq : b * (v₂ 0 - (a * v₁ 0 + b * v₂ 0 + c * v₃ 0)) = 0 := by linarith
  have hc0_eq : c * (v₃ 0 - (a * v₁ 0 + b * v₂ 0 + c * v₃ 0)) = 0 := by linarith
  have hpt : ∀ (t : ℝ) (vt : Plane2), 0 < t →
      t * (vt 1 - (a * v₁ 1 + b * v₂ 1 + c * v₃ 1)) = 0 →
      t * (vt 0 - (a * v₁ 0 + b * v₂ 0 + c * v₃ 0)) = 0 →
      a • v₁ + b • v₂ + c • v₃ = vt := by
    intro t vt ht h1 h0
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [(mul_eq_zero.mp h0).resolve_left ht.ne']
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [(mul_eq_zero.mp h1).resolve_left ht.ne']
  rcases lt_or_eq_of_le ha with hapos | rfl
  · exact Or.inl (hpt a v₁ hapos ha1.1 ha0_eq)
  · rcases lt_or_eq_of_le hb with hbpos | rfl
    · exact Or.inr (Or.inl (hpt b v₂ hbpos ha1.2.1 hb0_eq))
    · have hcpos : 0 < c := by linarith
      exact Or.inr (Or.inr (hpt c v₃ hcpos ha1.2.2 hc0_eq))

lemma nonCollinear_of_dirVec_basis {v₁ v₂ v₃ : Plane2} {z₁ z₃ ϕ₀ ϕ₁ : ℝ}
    (hz₁ : 0 < z₁) (hz₃ : 0 < z₃) (hϕ₀ : 0 ≤ ϕ₀) (h01 : ϕ₀ < ϕ₁) (hϕ₁ : ϕ₁ < Real.pi)
    (h2 : v₂ - v₁ = z₁ • dirVec ϕ₁) (h3 : v₃ - v₁ = z₃ • dirVec ϕ₀) :
    ¬ Collinear ℝ ({v₁, v₂, v₃} : Set Plane2) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨p₀, w, hw⟩
  obtain ⟨r₁, hr1⟩ := hw v₁ (by simp)
  obtain ⟨r₂, hr2⟩ := hw v₂ (by simp)
  obtain ⟨r₃, hr3⟩ := hw v₃ (by simp)
  have hd2 : v₂ - v₁ = (r₂ - r₁) • w := by
    rw [hr2, hr1, vadd_eq_add, vadd_eq_add]
    module
  have hd3 : v₃ - v₁ = (r₃ - r₁) • w := by
    rw [hr3, hr1, vadd_eq_add, vadd_eq_add]
    module
  have hlin : (r₃ - r₁) • (v₂ - v₁) - (r₂ - r₁) • (v₃ - v₁) = 0 := by
    rw [hd2, hd3]
    module
  have hsin : Real.sin (ϕ₁ - ϕ₀) ≠ 0 := (sin_sub_pos_of_Ico hϕ₀ h01 hϕ₁).ne'
  have h0 : ⟪(r₃ - r₁) • (v₂ - v₁) - (r₂ - r₁) • (v₃ - v₁), normalVec ϕ₀⟫_ℝ = 0 := by
    rw [hlin, inner_zero_left]
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, h2, h3, real_inner_smul_left,
    real_inner_smul_left, inner_dirVec_normalVec', inner_dirVec_normalVec', sub_self,
    Real.sin_zero, mul_zero, mul_zero, sub_zero] at h0
  have hr31 : r₃ - r₁ = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · exfalso
      rcases mul_eq_zero.mp h with h' | h'
      · exact hz₁.ne' h'
      · exact hsin h'
  have h1 : ⟪(r₃ - r₁) • (v₂ - v₁) - (r₂ - r₁) • (v₃ - v₁), normalVec ϕ₁⟫_ℝ = 0 := by
    rw [hlin, inner_zero_left]
  rw [hr31, zero_smul, zero_sub, inner_neg_left, real_inner_smul_left, h3, real_inner_smul_left,
    inner_dirVec_normalVec', neg_eq_zero] at h1
  have hsin' : Real.sin (ϕ₀ - ϕ₁) ≠ 0 := by
    rw [← neg_sub ϕ₁ ϕ₀, Real.sin_neg]
    exact neg_ne_zero.mpr hsin
  have hr21 : r₂ - r₁ = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exfalso
      rcases mul_eq_zero.mp h with h' | h'
      · exact hz₃.ne' h'
      · exact hsin' h'
  have hv21 : v₂ - v₁ = 0 := by rw [hd2, hr21, zero_smul]
  rw [h2] at hv21
  have hnorm : ‖z₁ • dirVec ϕ₁‖ = 0 := by rw [hv21, norm_zero]
  have hdir_norm : ‖dirVec ϕ₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [dirVec_def, Real.cos_sq_add_sin_sq]
  rw [norm_smul, Real.norm_of_nonneg hz₁.le, hdir_norm, mul_one] at hnorm
  linarith

/-! ### Tessellation cells, triangles, and Palm typical-cell distribution -/

/-- Closed half-plane bounded by `L` containing `x`. Note that at `x = 0`, `halfPlaneOf L 0`
equals `originHalfPlane L`. -/
@[expose] def halfPlaneOf (L : PlanarLine) (x : Plane2) : Set Plane2 :=
  if ⟪x, normalVec L.angle⟫_ℝ ≤ L.dist
  then {y : Plane2 | ⟪y, normalVec L.angle⟫_ℝ ≤ L.dist}
  else {y : Plane2 | L.dist ≤ ⟪y, normalVec L.angle⟫_ℝ}

lemma halfPlaneOf_def (L : PlanarLine) (x : Plane2) :
    halfPlaneOf L x =
      if ⟪x, normalVec L.angle⟫_ℝ ≤ L.dist
      then {y : Plane2 | ⟪y, normalVec L.angle⟫_ℝ ≤ L.dist}
      else {y : Plane2 | L.dist ≤ ⟪y, normalVec L.angle⟫_ℝ} := rfl

lemma halfPlaneOf_zero (L : PlanarLine) : halfPlaneOf L 0 = originHalfPlane L := by
  rw [halfPlaneOf_def L 0, originHalfPlane_def L]; simp

lemma mem_halfPlaneOf_self (L : PlanarLine) (x : Plane2) : x ∈ halfPlaneOf L x := by
  rw [halfPlaneOf_def L x]
  split_ifs with h
  · exact h
  · exact le_of_not_ge h

lemma convex_halfPlaneOf (L : PlanarLine) (x : Plane2) : Convex ℝ (halfPlaneOf L x) := by
  rw [halfPlaneOf_def]
  split_ifs with h
  · intro u hu v hv a b ha hb hab
    change ⟪a • u + b • v, normalVec L.angle⟫_ℝ ≤ L.dist
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hu' : ⟪u, normalVec L.angle⟫_ℝ ≤ L.dist := hu
    have hv' : ⟪v, normalVec L.angle⟫_ℝ ≤ L.dist := hv
    have hsum : a * ⟪u, normalVec L.angle⟫_ℝ + b * ⟪v, normalVec L.angle⟫_ℝ ≤
        a * L.dist + b * L.dist :=
      add_le_add (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hv' hb)
    linarith [show a * L.dist + b * L.dist = L.dist by linear_combination L.dist * hab]
  · intro u hu v hv a b ha hb hab
    change L.dist ≤ ⟪a • u + b • v, normalVec L.angle⟫_ℝ
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hu' : L.dist ≤ ⟪u, normalVec L.angle⟫_ℝ := hu
    have hv' : L.dist ≤ ⟪v, normalVec L.angle⟫_ℝ := hv
    have hsum : a * L.dist + b * L.dist ≤
        a * ⟪u, normalVec L.angle⟫_ℝ + b * ⟪v, normalVec L.angle⟫_ℝ :=
      add_le_add (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hv' hb)
    linarith [show a * L.dist + b * L.dist = L.dist by linear_combination L.dist * hab]

lemma halfPlaneOf_eq_of_ball_disjoint {L : PlanarLine} {x y : Plane2} {r : ℝ}
    (hx : x ∈ Metric.ball y r) (hdisj : Disjoint (Metric.ball y r) (lineSet L)) :
    halfPlaneOf L x = halfPlaneOf L y := by
  have hxy_same : (⟪x, normalVec L.angle⟫_ℝ ≤ L.dist) ↔ (⟪y, normalVec L.angle⟫_ℝ ≤ L.dist) := by
    have hno : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • y + t • x) ∉ lineSet L := fun t ht hmem ↦ by
      have hmem_ball : (1 - t) • y + t • x ∈ Metric.ball y r :=
        (convex_ball y r) (Metric.mem_ball_self (Metric.pos_of_mem_ball hx)) hx
          (sub_nonneg.mpr ht.2) ht.1 (by ring)
      exact Set.disjoint_left.mp hdisj hmem_ball hmem
    let f : ℝ → ℝ := fun t ↦ ⟪(1 - t) • y + t • x, normalVec L.angle⟫_ℝ - L.dist
    have hf_cont : Continuous f :=
      ((Continuous.add ((continuous_const.sub continuous_id).smul continuous_const)
        (continuous_id.smul continuous_const)).inner continuous_const).sub continuous_const
    have hf_ne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := fun t ht h0 ↦ hno t ht (sub_eq_zero.mp h0)
    have hf0 : f 0 = ⟪y, normalVec L.angle⟫_ℝ - L.dist := by simp [f]
    have hf1 : f 1 = ⟪x, normalVec L.angle⟫_ℝ - L.dist := by simp [f]
    have hsign : (f 0 < 0 ∧ f 1 < 0) ∨ (0 < f 0 ∧ 0 < f 1) := by
      rcases lt_or_gt_of_ne (hf_ne 0 ⟨le_rfl, zero_le_one⟩) with h0 | h0
      · left
        refine ⟨h0, ?_⟩
        by_contra! h1ge
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn ⟨h0.le, h1ge⟩
        exact hf_ne t ht hft
      · right
        refine ⟨h0, ?_⟩
        by_contra! h1le
        obtain ⟨t, ht, hft⟩ :=
          intermediate_value_Icc' zero_le_one hf_cont.continuousOn ⟨h1le, h0.le⟩
        exact hf_ne t ht hft
    rcases hsign with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp only [hf0, hf1, sub_lt_zero] at h0 h1
      exact ⟨fun _ ↦ h0.le, fun _ ↦ h1.le⟩
    · simp only [hf0, hf1, sub_pos] at h0 h1
      exact ⟨fun h ↦ absurd h (not_le_of_gt h1), fun h ↦ absurd h (not_le_of_gt h0)⟩
  simp only [halfPlaneOf_def, hxy_same]

lemma halfPlaneOf_eq_of_mem_same_side {L : PlanarLine} {x x' v : Plane2}
    (hv_not : v ∉ lineSet L) (hv1 : v ∈ halfPlaneOf L x) (hv2 : v ∈ halfPlaneOf L x') :
    halfPlaneOf L x = halfPlaneOf L x' := by
  have h1 : (⟪x, normalVec L.angle⟫_ℝ ≤ L.dist) ↔ (⟪v, normalVec L.angle⟫_ℝ ≤ L.dist) := by
    rw [halfPlaneOf_def] at hv1
    split_ifs at hv1 with hx
    · exact ⟨fun _ ↦ hv1, fun _ ↦ hx⟩
    · have hne : ⟪v, normalVec L.angle⟫_ℝ ≠ L.dist := hv_not
      have hgt : L.dist < ⟪v, normalVec L.angle⟫_ℝ := lt_of_le_of_ne hv1 hne.symm
      exact ⟨fun h ↦ absurd h hx, fun h ↦ absurd h (not_le_of_gt hgt)⟩
  have h2 : (⟪x', normalVec L.angle⟫_ℝ ≤ L.dist) ↔ (⟪v, normalVec L.angle⟫_ℝ ≤ L.dist) := by
    rw [halfPlaneOf_def] at hv2
    split_ifs at hv2 with hx'
    · exact ⟨fun _ ↦ hv2, fun _ ↦ hx'⟩
    · have hne : ⟪v, normalVec L.angle⟫_ℝ ≠ L.dist := hv_not
      have hgt : L.dist < ⟪v, normalVec L.angle⟫_ℝ := lt_of_le_of_ne hv2 hne.symm
      exact ⟨fun h ↦ absurd h hx', fun h ↦ absurd h (not_le_of_gt hgt)⟩
  simp only [halfPlaneOf_def, h1.trans h2.symm]

/-- Collection of planar lines belonging to a line-process configuration `ω : Measure (ℝ × ℝ)`. -/
@[expose] def linesOf (ω : Measure (ℝ × ℝ)) : Set PlanarLine :=
  {L : PlanarLine | ω {(L.angle, L.dist)} ≠ 0}

lemma mem_linesOf_iff {ω : Measure (ℝ × ℝ)} {L : PlanarLine} :
    L ∈ linesOf ω ↔ ω {(L.angle, L.dist)} ≠ 0 := Iff.rfl

/-- Closed tessellation cell of `ω` containing the point `x ∈ Plane2`. -/
@[expose] def cellAt (ω : Measure (ℝ × ℝ)) (x : Plane2) : Set Plane2 :=
  ⋂ L ∈ linesOf ω, halfPlaneOf L x

lemma cellAt_def (ω : Measure (ℝ × ℝ)) (x : Plane2) :
    cellAt ω x = ⋂ L ∈ linesOf ω, halfPlaneOf L x := rfl

lemma mem_cellAt_self (ω : Measure (ℝ × ℝ)) (x : Plane2) : x ∈ cellAt ω x :=
  mem_iInter₂.mpr fun L _ ↦ mem_halfPlaneOf_self L x

lemma convex_cellAt (ω : Measure (ℝ × ℝ)) (x : Plane2) : Convex ℝ (cellAt ω x) :=
  convex_iInter₂ fun L _ ↦ convex_halfPlaneOf L x

/-- Collection of full-dimensional closed cells of the tessellation induced by `ω`. -/
@[expose] def tessellationCells (ω : Measure (ℝ × ℝ)) : Set (Set Plane2) :=
  {c : Set Plane2 | ∃ x : Plane2, (∀ L ∈ linesOf ω, x ∉ lineSet L) ∧ c = cellAt ω x}

lemma mem_tessellationCells_iff {ω : Measure (ℝ × ℝ)} {c : Set Plane2} :
    c ∈ tessellationCells ω ↔
      ∃ x : Plane2, (∀ L ∈ linesOf ω, x ∉ lineSet L) ∧ c = cellAt ω x := Iff.rfl

/-- Predicate asserting that `c ⊆ Plane2` is a non-degenerate closed triangle. -/
@[expose] def IsTriangle (c : Set Plane2) : Prop :=
  ∃ v₁ v₂ v₃ : Plane2, ¬ Collinear ℝ ({v₁, v₂, v₃} : Set Plane2) ∧
    c = convexHull ℝ ({v₁, v₂, v₃} : Set Plane2)

lemma isTriangle_translate_iff (v : Plane2) (c : Set Plane2) :
    IsTriangle ((fun y ↦ y - v) '' c) ↔ IsTriangle c := by
  let Tsub : Plane2 →ᵃ[ℝ] Plane2 :=
    { toFun := fun y ↦ y - v
      linear := LinearMap.id
      map_vadd' := fun p w ↦ by simp [vadd_eq_add]; abel }
  let Tadd : Plane2 →ᵃ[ℝ] Plane2 :=
    { toFun := fun y ↦ y + v
      linear := LinearMap.id
      map_vadd' := fun p w ↦ by simp [vadd_eq_add]; abel }
  have hcol_add : ∀ {w : Plane2} {a b c : Plane2},
      Collinear ℝ ({a + w, b + w, c + w} : Set Plane2) → Collinear ℝ ({a, b, c} : Set Plane2) := by
    intro w a b c h
    rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
    rcases h with ⟨p₀, u, hu⟩
    refine ⟨p₀ - w, u, fun p hp ↦ ?_⟩
    have hp' : p + w ∈ ({a + w, b + w, c + w} : Set Plane2) := by
      rcases hp with rfl | rfl | rfl <;> simp
    rcases hu (p + w) hp' with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [vadd_eq_add] at hr ⊢
    rw [← add_sub_assoc, ← hr]
    abel
  constructor
  · rintro ⟨u₁, u₂, u₃, hnc, hce⟩
    refine ⟨u₁ + v, u₂ + v, u₃ + v, fun hcol ↦ hnc (hcol_add hcol), ?_⟩
    have hc' : c = Tadd '' ((fun y ↦ y - v) '' c) := by
      ext x; dsimp [Tadd]
      constructor
      · intro hx; exact ⟨x - v, ⟨x, hx, rfl⟩, by simp [sub_add_cancel]⟩
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa [sub_add_cancel] using hz
    rw [hc', hce, Tadd.image_convexHull]
    congr 1
    ext x; dsimp [Tadd]; simp
  · rintro ⟨v₁, v₂, v₃, hnc, rfl⟩
    refine ⟨v₁ - v, v₂ - v, v₃ - v, fun hcol ↦ hnc ?_, ?_⟩
    · have heq : ({v₁, v₂, v₃} : Set Plane2) = {(v₁ - v) + v, (v₂ - v) + v, (v₃ - v) + v} := by
        simp [sub_add_cancel]
      rw [heq]
      exact hcol_add (w := -v) (by simpa [sub_eq_add_neg, add_assoc] using hcol)
    · change Tsub '' convexHull ℝ ({v₁, v₂, v₃} : Set Plane2) = _
      rw [Tsub.image_convexHull]
      congr 1
      ext x; dsimp [Tsub]; simp

/-- Unit observation square `[0, 1]² ⊆ Plane2` (`Triangles_Final.tex:561`). -/
@[expose] def unitSquare : Set Plane2 :=
  {x : Plane2 | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1}

lemma mem_unitSquare_iff (x : Plane2) :
    x ∈ unitSquare ↔ x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1 := Iff.rfl

lemma measurableSet_unitSquare : MeasurableSet unitSquare := by
  unfold unitSquare
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurableSet_Icc).inter
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable measurableSet_Icc)

/-- Numerator `𝔼 ∑_{c : m(c) ∈ [0, 1]²} 1{c - m(c) ∈ A}` in the Palm typical-cell distribution
(`Eq. (6)`, `Triangles_Final.tex:561`). -/
@[expose] def palmCellNumerator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Measure (ℝ × ℝ)) (A : Set (Set Plane2)) : ℝ :=
  (∫⁻ ω, {c ∈ tessellationCells (X ω) |
    ∃ v, IsLexMin c v ∧ v ∈ unitSquare ∧ (fun y ↦ y - v) '' c ∈ A}.encard ∂P).toReal

/-- Denominator `𝔼 ∑_{c : m(c) ∈ [0, 1]²} 1` in the Palm typical-cell distribution
(`Eq. (6)`, `Triangles_Final.tex:561`). -/
@[expose] def palmCellDenominator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Measure (ℝ × ℝ)) : ℝ :=
  (∫⁻ ω, {c ∈ tessellationCells (X ω) |
    ∃ v, IsLexMin c v ∧ v ∈ unitSquare}.encard ∂P).toReal

lemma palmCellNumerator_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Measure (ℝ × ℝ)) (A : Set (Set Plane2)) :
    palmCellNumerator P X A =
      (∫⁻ ω, {c ∈ tessellationCells (X ω) |
        ∃ v, IsLexMin c v ∧ v ∈ unitSquare ∧ (fun y ↦ y - v) '' c ∈ A}.encard ∂P).toReal :=
  rfl

lemma palmCellDenominator_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Measure (ℝ × ℝ)) :
    palmCellDenominator P X =
      (∫⁻ ω, {c ∈ tessellationCells (X ω) |
        ∃ v, IsLexMin c v ∧ v ∈ unitSquare}.encard ∂P).toReal :=
  rfl

/-- Palm typical-cell probability `P_Z(A)` of a stationary Poisson line tessellation
(`Eq. (6)`, `Triangles_Final.tex:560-563`). -/
@[expose] def palmTypicalCellProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Measure (ℝ × ℝ)) (A : Set (Set Plane2)) : ℝ :=
  palmCellNumerator P X A / palmCellDenominator P X

lemma palmTypicalCellProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Measure (ℝ × ℝ)) (A : Set (Set Plane2)) :
    palmTypicalCellProb P X A = palmCellNumerator P X A / palmCellDenominator P X := rfl

/-! ### All-sides hitting lines of a triangle -/

/-- Line coordinates `(θ, d) ∈ [0, π) × ℝ` meeting at least one of the three sides of the triangle
with vertices `v₁, v₂, v₃`. -/
@[expose] def triangleAllSidesHittingLines (v₁ v₂ v₃ : Plane2) : Set (ℝ × ℝ) :=
  segmentHittingLines v₁ v₂ ∪ segmentHittingLines v₂ v₃ ∪ segmentHittingLines v₃ v₁

lemma mem_triangleAllSidesHittingLines_iff {v₁ v₂ v₃ : Plane2} {p : ℝ × ℝ} :
    p ∈ triangleAllSidesHittingLines v₁ v₂ v₃ ↔
      p ∈ segmentHittingLines v₁ v₂ ∨ p ∈ segmentHittingLines v₂ v₃ ∨
        p ∈ segmentHittingLines v₃ v₁ := by
  simp only [triangleAllSidesHittingLines, mem_union, or_assoc]

lemma measurableSet_triangleAllSidesHittingLines (v₁ v₂ v₃ : Plane2) :
    MeasurableSet (triangleAllSidesHittingLines v₁ v₂ v₃) :=
  ((measurableSet_segmentHittingLines v₁ v₂).union (measurableSet_segmentHittingLines v₂ v₃)).union
    (measurableSet_segmentHittingLines v₃ v₁)

lemma convexHull_disjoint_lineSet_of_not_mem_allSides {v₁ v₂ v₃ : Plane2} {L : PlanarLine}
    (hnot : (L.angle, L.dist) ∉ triangleAllSidesHittingLines v₁ v₂ v₃) :
    Disjoint (convexHull ℝ ({v₁, v₂, v₃} : Set Plane2)) (lineSet L) := by
  have h12 : (L.angle, L.dist) ∉ segmentHittingLines v₁ v₂ :=
    fun h ↦ hnot (mem_triangleAllSidesHittingLines_iff.mpr (Or.inl h))
  have h23 : (L.angle, L.dist) ∉ segmentHittingLines v₂ v₃ :=
    fun h ↦ hnot (mem_triangleAllSidesHittingLines_iff.mpr (Or.inr (Or.inl h)))
  have h31 : (L.angle, L.dist) ∉ segmentHittingLines v₃ v₁ :=
    fun h ↦ hnot (mem_triangleAllSidesHittingLines_iff.mpr (Or.inr (Or.inr h)))
  have hmem : L.angle ∈ Ico 0 Real.pi := ⟨L.angle_nonneg, L.angle_lt_pi⟩
  rw [mem_segmentHittingLines_iff] at h12 h23 h31
  have hnu12 : L.dist ∉ uIcc ⟪v₁, normalVec L.angle⟫_ℝ ⟪v₂, normalVec L.angle⟫_ℝ :=
    fun h ↦ h12 ⟨hmem, h⟩
  have hnu23 : L.dist ∉ uIcc ⟪v₂, normalVec L.angle⟫_ℝ ⟪v₃, normalVec L.angle⟫_ℝ :=
    fun h ↦ h23 ⟨hmem, h⟩
  have hnu31 : L.dist ∉ uIcc ⟪v₃, normalVec L.angle⟫_ℝ ⟪v₁, normalVec L.angle⟫_ℝ :=
    fun h ↦ h31 ⟨hmem, h⟩
  have hsame : (⟪v₁, normalVec L.angle⟫_ℝ < L.dist ∧ ⟪v₂, normalVec L.angle⟫_ℝ < L.dist ∧
      ⟪v₃, normalVec L.angle⟫_ℝ < L.dist) ∨
      (L.dist < ⟪v₁, normalVec L.angle⟫_ℝ ∧ L.dist < ⟪v₂, normalVec L.angle⟫_ℝ ∧
      L.dist < ⟪v₃, normalVec L.angle⟫_ℝ) := by
    have hv1 : ⟪v₁, normalVec L.angle⟫_ℝ ≠ L.dist := fun h ↦
      hnu12 (by rw [h]; exact left_mem_uIcc)
    rcases lt_or_gt_of_ne hv1 with h1 | h1
    · left
      have h2 : ⟪v₂, normalVec L.angle⟫_ℝ < L.dist := by
        by_contra! h2ge
        exact hnu12 (uIcc_of_le (h1.le.trans h2ge) ▸ ⟨h1.le, h2ge⟩)
      have h3 : ⟪v₃, normalVec L.angle⟫_ℝ < L.dist := by
        by_contra! h3ge
        exact hnu31 (uIcc_of_ge (h1.le.trans h3ge) ▸ ⟨h1.le, h3ge⟩)
      exact ⟨h1, h2, h3⟩
    · right
      have h2 : L.dist < ⟪v₂, normalVec L.angle⟫_ℝ := by
        by_contra! h2le
        exact hnu12 (uIcc_of_ge (h2le.trans h1.le) ▸ ⟨h2le, h1.le⟩)
      have h3 : L.dist < ⟪v₃, normalVec L.angle⟫_ℝ := by
        by_contra! h3le
        exact hnu31 (uIcc_of_le (h3le.trans h1.le) ▸ ⟨h3le, h1.le⟩)
      exact ⟨h1, h2, h3⟩
  rw [Set.disjoint_left]
  intro y hy hyL
  rcases mem_convexHull_triple_iff.mp hy with ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
  rw [mem_lineSet_iff, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left] at hyL
  rcases hsame with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · let M := max ⟪v₁, normalVec L.angle⟫_ℝ (max ⟪v₂, normalVec L.angle⟫_ℝ ⟪v₃, normalVec L.angle⟫_ℝ)
    have hM : M < L.dist := max_lt h1 (max_lt h2 h3)
    have hsum_le : a * ⟪v₁, normalVec L.angle⟫_ℝ + b * ⟪v₂, normalVec L.angle⟫_ℝ +
        c * ⟪v₃, normalVec L.angle⟫_ℝ ≤ (a + b + c) * M := by
      have ha' := mul_le_mul_of_nonneg_left
        (le_max_left ⟪v₁, normalVec L.angle⟫_ℝ
          (max ⟪v₂, normalVec L.angle⟫_ℝ ⟪v₃, normalVec L.angle⟫_ℝ))
        ha
      have hb' := mul_le_mul_of_nonneg_left
        ((le_max_left ⟪v₂, normalVec L.angle⟫_ℝ ⟪v₃, normalVec L.angle⟫_ℝ).trans
          (le_max_right ⟪v₁, normalVec L.angle⟫_ℝ _))
        hb
      have hc' := mul_le_mul_of_nonneg_left
        ((le_max_right ⟪v₂, normalVec L.angle⟫_ℝ ⟪v₃, normalVec L.angle⟫_ℝ).trans
          (le_max_right ⟪v₁, normalVec L.angle⟫_ℝ _))
        hc
      linarith
    rw [hsum, one_mul] at hsum_le
    linarith
  · let m := min ⟪v₁, normalVec L.angle⟫_ℝ (min ⟪v₂, normalVec L.angle⟫_ℝ ⟪v₃, normalVec L.angle⟫_ℝ)
    have hm : L.dist < m := lt_min h1 (lt_min h2 h3)
    have hm_le : (a + b + c) * m ≤ a * ⟪v₁, normalVec L.angle⟫_ℝ +
        b * ⟪v₂, normalVec L.angle⟫_ℝ + c * ⟪v₃, normalVec L.angle⟫_ℝ := by
      have ha' := mul_le_mul_of_nonneg_left
        (min_le_left ⟪v₁, normalVec L.angle⟫_ℝ
          (min ⟪v₂, normalVec L.angle⟫_ℝ ⟪v₃, normalVec L.angle⟫_ℝ))
        ha
      have hb' := mul_le_mul_of_nonneg_left
        ((min_le_right ⟪v₁, normalVec L.angle⟫_ℝ
          (min ⟪v₂, normalVec L.angle⟫_ℝ ⟪v₃, normalVec L.angle⟫_ℝ)).trans
          (min_le_left ⟪v₂, normalVec L.angle⟫_ℝ ⟪v₃, normalVec L.angle⟫_ℝ))
        hb
      have hc' := mul_le_mul_of_nonneg_left
        ((min_le_right ⟪v₁, normalVec L.angle⟫_ℝ
          (min ⟪v₂, normalVec L.angle⟫_ℝ ⟪v₃, normalVec L.angle⟫_ℝ)).trans
          (min_le_right ⟪v₂, normalVec L.angle⟫_ℝ ⟪v₃, normalVec L.angle⟫_ℝ))
        hc
      linarith
    rw [hsum, one_mul] at hm_le
    linarith

/-! ### General-position line configurations and atomic decomposition -/

/-- General-position regularity predicate for a line-process realization `ω`:
integer-valued, locally finite, simple (`ω {q} ≤ 1`), concentrated on `[0, π) × ℝ`, and with no
three concurrent lines. -/
structure GoodLineConfig (ω : Measure (ℝ × ℝ)) : Prop where
  /-- `ω` takes natural-number values on finite-mass Borel sets. -/
  isIntegerValued : ω.IsIntegerValued
  /-- `ω` is locally finite on `ℝ × ℝ`. -/
  isLocallyFinite : IsLocallyFiniteMeasure ω
  /-- `ω` has no multiple lines (`ω {q} ≤ 1`). -/
  isSimple : ∀ q : ℝ × ℝ, ω {q} ≤ 1
  /-- `ω` is concentrated on `[0, π) × ℝ`. -/
  support_Ico : ω (Ico 0 Real.pi ×ˢ (univ : Set ℝ))ᶜ = 0
  /-- No three distinct lines of `ω` meet at a common point. -/
  no_three_concurrent : ∀ L₀ ∈ linesOf ω, ∀ L₁ ∈ linesOf ω, ∀ L₂ ∈ linesOf ω,
    L₀ ≠ L₁ → L₀ ≠ L₂ → L₁ ≠ L₂ → (lineSet L₀ ∩ lineSet L₁ ∩ lineSet L₂) = ∅

lemma GoodLineConfig.eq_sum_dirac {ω : Measure (ℝ × ℝ)} (hω : GoodLineConfig ω) :
    ω = Measure.sum fun L : linesOf ω ↦ Measure.dirac (L.1.angle, L.1.dist) := by
  have _ := hω.isLocallyFinite
  have hdec := hω.isIntegerValued.eq_sum_smul_dirac (X := ℝ × ℝ)
  have hpt : ∀ x : ω.positiveSingletons, ω {(x : ℝ × ℝ)} = 1 := fun x ↦ by
    have hx_ne : ω {(x : ℝ × ℝ)} ≠ 0 := (Measure.mem_positiveSingletons_iff ω x.1).mp x.2
    have hpos : 0 < ω {(x : ℝ × ℝ)} := pos_iff_ne_zero.mpr hx_ne
    have hle : ω {(x : ℝ × ℝ)} ≤ 1 := hω.isSimple x.1
    obtain ⟨n, hn⟩ := hω.isIntegerValued.exists_eq_natCast (measurableSet_singleton (x : ℝ × ℝ))
      (lt_of_le_of_lt hle ENNReal.one_lt_top)
    rw [hn] at hpos hle
    have hn_eq : n = 1 := by
      have h1 : 0 < n := by exact_mod_cast hpos
      have h2 : n ≤ 1 := by exact_mod_cast hle
      omega
    rw [hn, hn_eq, Nat.cast_one]
  have hmem_Ico : ∀ x : ω.positiveSingletons, (x : ℝ × ℝ).1 ∈ Ico 0 Real.pi := fun x ↦ by
    have hx_ne : ω {(x : ℝ × ℝ)} ≠ 0 := (Measure.mem_positiveSingletons_iff ω x.1).mp x.2
    by_contra hnot
    have hsub : {(x : ℝ × ℝ)} ⊆ (Ico 0 Real.pi ×ˢ (univ : Set ℝ))ᶜ := by
      rintro y rfl
      simp [hnot]
    have h0 := measure_mono_null hsub hω.support_Ico
    exact hx_ne h0
  let e : ω.positiveSingletons ≃ linesOf ω :=
    { toFun := fun x ↦ ⟨⟨x.1.1, (hmem_Ico x).1, (hmem_Ico x).2, x.1.2⟩,
        (Measure.mem_positiveSingletons_iff ω x.1).mp x.2⟩
      invFun := fun L ↦ ⟨(L.1.angle, L.1.dist), (Measure.mem_positiveSingletons_iff ω _).mpr L.2⟩
      left_inv := fun x ↦ by ext <;> rfl
      right_inv := fun L ↦ by ext <;> rfl }
  have hsum1 :
      (Measure.sum fun x : ω.positiveSingletons ↦ ω {(x : ℝ × ℝ)} • Measure.dirac (x : ℝ × ℝ)) =
        Measure.sum fun x : ω.positiveSingletons ↦ Measure.dirac (x : ℝ × ℝ) := by
    congr 1
    ext x
    rw [hpt x, one_smul]
  conv_lhs => rw [hdec, hsum1]
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  refine (tsum_congr fun x ↦ ?_).trans
    (e.tsum_eq fun L : linesOf ω ↦ Measure.dirac (L.1.angle, L.1.dist) s)
  rfl

lemma GoodLineConfig.lintegral_eq_tsum {ω : Measure (ℝ × ℝ)} (hω : GoodLineConfig ω)
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂ω = ∑' L : linesOf ω, f (L.1.angle, L.1.dist) := by
  conv_lhs => rw [hω.eq_sum_dirac]
  rw [lintegral_sum_measure]
  congr 1
  ext L
  rw [lintegral_dirac' _ hf]

lemma GoodLineConfig.apply_eq_tsum_indicator {ω : Measure (ℝ × ℝ)} (hω : GoodLineConfig ω)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    ω s = ∑' L : linesOf ω, s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (L.1.angle, L.1.dist) := by
  rw [← lintegral_indicator_one hs]
  exact hω.lintegral_eq_tsum (measurable_one.indicator hs)

lemma GoodLineConfig.apply_eq_zero_iff {ω : Measure (ℝ × ℝ)} (hω : GoodLineConfig ω)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    ω s = 0 ↔ ∀ L ∈ linesOf ω, (L.angle, L.dist) ∉ s := by
  rw [hω.apply_eq_tsum_indicator hs, tsum_eq_zero_iff]
  simp [Set.indicator]

lemma GoodLineConfig.finite_hitting_closedBall {ω : Measure (ℝ × ℝ)} (hω : GoodLineConfig ω)
    (x : Plane2) (r : ℝ) :
    {L ∈ linesOf ω | (lineSet L ∩ Metric.closedBall x r).Nonempty}.Finite := by
  have _ := hω.isLocallyFinite
  let R : ℝ := ‖x‖ + max r 0
  let B : Set (ℝ × ℝ) := Ico 0 Real.pi ×ˢ Icc (-R) R
  have hB_compact : IsCompact (Icc (0 : ℝ) Real.pi ×ˢ Icc (-R) R) :=
    isCompact_Icc.prod isCompact_Icc
  have hB_lt : ω B < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.prod_mono Ico_subset_Icc_self Subset.rfl))
      hB_compact.measure_lt_top
  have hB_meas : MeasurableSet B := measurableSet_Ico.prod measurableSet_Icc
  have hB_eq := hω.apply_eq_tsum_indicator hB_meas
  have hsub : ∀ L ∈ {L ∈ linesOf ω | (lineSet L ∩ Metric.closedBall x r).Nonempty},
      (L.angle, L.dist) ∈ B := by
    rintro L ⟨_, y, hyL, hyB⟩
    refine ⟨⟨L.angle_nonneg, L.angle_lt_pi⟩, ?_⟩
    have hnorm_y : ‖y‖ ≤ R := by
      have h1 : ‖y - x‖ ≤ r := mem_closedBall_iff_norm.mp hyB
      calc
        ‖y‖ = ‖x + (y - x)‖ := by abel_nf
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ ‖x‖ + max r 0 := add_le_add le_rfl (h1.trans (le_max_left _ _))
    have hnorm_n : ‖normalVec L.angle‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [normalVec_def]
    have hdist : |L.dist| ≤ R := by
      rw [mem_lineSet_iff] at hyL
      rw [← hyL]
      calc
        |⟪y, normalVec L.angle⟫_ℝ| ≤ ‖y‖ * ‖normalVec L.angle‖ := abs_real_inner_le_norm _ _
        _ = ‖y‖ := by rw [hnorm_n, mul_one]
        _ ≤ R := hnorm_y
    exact abs_le.mp hdist
  have hsum_lt : (∑' L : linesOf ω, B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (L.1.angle, L.1.dist)) < ⊤ := by
    rwa [← hB_eq]
  have hfin_supp :
      {L : linesOf ω | B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (L.1.angle, L.1.dist) ≠ 0}.Finite := by
    by_contra hinf
    have hle : ∀ n : ℕ, (n : ℝ≥0∞) ≤
        ∑' L : linesOf ω, B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (L.1.angle, L.1.dist) := by
      intro n
      obtain ⟨s, hs⟩ := @Infinite.exists_subset_card_eq _ (Set.infinite_coe_iff.mpr hinf) n
      let t : Finset (linesOf ω) := s.map ⟨Subtype.val, Subtype.val_injective⟩
      have ht_card : t.card = n := by simp [t, hs]
      have ht_val : ∀ L ∈ t, B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (L.1.angle, L.1.dist) = 1 := by
        intro L hL
        simp only [t, Finset.mem_map, Function.Embedding.coeFn_mk] at hL
        rcases hL with ⟨⟨L', hL'⟩, _, rfl⟩
        simp only [mem_ofPred_eq, indicator_apply, Pi.one_apply, ne_eq, ite_eq_right_iff,
          one_ne_zero, imp_false, not_not] at hL'
        simp [hL']
      calc
        (n : ℝ≥0∞) = ∑ L ∈ t, (1 : ℝ≥0∞) := by simp [ht_card]
        _ = ∑ L ∈ t, B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (L.1.angle, L.1.dist) := by
            refine Finset.sum_congr rfl fun L hL ↦ (ht_val L hL).symm
        _ ≤ ∑' L : linesOf ω, B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (L.1.angle, L.1.dist) :=
            sum_le_tsum t
    have htop : ∑' L : linesOf ω, B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (L.1.angle, L.1.dist) = ⊤ :=
      top_unique (iSup_le hle |>.trans_eq' (by simp [ENNReal.iSup_natCast]))
    rw [htop] at hsum_lt
    exact lt_irrefl _ hsum_lt
  have hsub2 : {L ∈ linesOf ω | (lineSet L ∩ Metric.closedBall x r).Nonempty} ⊆
      Subtype.val ''
        {L : linesOf ω | B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (L.1.angle, L.1.dist) ≠ 0} := by
    intro L hL
    refine ⟨⟨L, hL.1⟩, ?_, rfl⟩
    simp [hsub L hL]
  exact (hfin_supp.image Subtype.val).subset hsub2

lemma GoodLineConfig.exists_ball_disjoint_other_lines {ω : Measure (ℝ × ℝ)} (hω : GoodLineConfig ω)
    (v : Plane2) (S : Finset PlanarLine) (hS : ∀ L ∈ linesOf ω, v ∈ lineSet L → L ∈ S) :
    ∃ r > 0, r ≤ 1 ∧ ∀ L ∈ linesOf ω, L ∉ S → Disjoint (Metric.ball v r) (lineSet L) := by
  have hfin : {L ∈ linesOf ω | L ∉ S ∧ (lineSet L ∩ Metric.closedBall v 1).Nonempty}.Finite :=
    (hω.finite_hitting_closedBall v 1).subset fun L hL ↦ ⟨hL.1, hL.2.2⟩
  let U : Set Plane2 := Metric.ball v 1 ∩
    ⋂ L ∈ hfin.toFinset, (lineSet L)ᶜ
  have hU_open : IsOpen U := by
    refine Metric.isOpen_ball.inter (isOpen_biInter_finset fun L _ ↦ ?_)
    rw [isOpen_compl_iff]
    exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hvU : v ∈ U := by
    refine ⟨Metric.mem_ball_self zero_lt_one, mem_iInter₂.mpr fun L hL ↦ ?_⟩
    rw [Finite.mem_toFinset] at hL
    intro hvL
    exact hL.2.1 (hS L hL.1 hvL)
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open v hvU
  refine ⟨min r 1, lt_min hr_pos zero_lt_one, min_le_right _ _, fun L hL hnotS ↦ ?_⟩
  rw [Set.disjoint_left]
  intro y hy hyL
  have hy_ball : y ∈ Metric.ball v r := Metric.ball_subset_ball (min_le_left _ _) hy
  have hy_one : y ∈ Metric.ball v 1 := (hball hy_ball).1
  have hL_fin : L ∈ hfin.toFinset := by
    rw [Finite.mem_toFinset]
    exact ⟨hL, hnotS, y, hyL, Metric.ball_subset_closedBall hy_one⟩
  exact ((mem_iInter₂.mp (hball hy_ball).2 L hL_fin)) hyL

/-! ### Auxiliary triangle parameterization under `GoodLineConfig` -/

/-- Auxiliary oriented angle of the third edge from line coordinates `(q₀, q₂)`. -/
@[expose] def triAngle₂ (q₀ q₂ : ℝ × ℝ) : ℝ :=
  if q₂.1 < q₀.1 then q₂.1 else q₂.1 - Real.pi

/-- Auxiliary signed distance of the third edge from line coordinates `(q₀, q₂)`. -/
@[expose] def triDist₂ (q₀ q₂ : ℝ × ℝ) : ℝ :=
  if q₂.1 < q₀.1 then q₂.2 else -q₂.2

/-- Auxiliary length of the first triangle side determined by `(q₀, q₁, q₂)`. -/
@[expose] def triSideLen₁ (q₀ q₁ q₂ : ℝ × ℝ) : ℝ :=
  (triDist₂ q₀ q₂ - ⟪lineInter q₀ q₁, normalVec (triAngle₂ q₀ q₂)⟫_ℝ) /
    Real.sin (q₁.1 - triAngle₂ q₀ q₂)

/-- Auxiliary second vertex of the triangle determined by `(q₀, q₁, q₂)`. -/
@[expose] def triVertex₂ (q₀ q₁ q₂ : ℝ × ℝ) : Plane2 :=
  lineInter q₀ q₁ + triSideLen₁ q₀ q₁ q₂ • dirVec q₁.1

/-- Auxiliary length of the third triangle side determined by `(q₀, q₁, q₂)`. -/
@[expose] def triSideLen₃ (q₀ q₁ q₂ : ℝ × ℝ) : ℝ :=
  triSideLen₁ q₀ q₁ q₂ * Real.sin (q₁.1 - triAngle₂ q₀ q₂) /
    Real.sin (q₀.1 - triAngle₂ q₀ q₂)

/-- Auxiliary third vertex of the triangle determined by `(q₀, q₁, q₂)`. -/
@[expose] def triVertex₃ (q₀ q₁ q₂ : ℝ × ℝ) : Plane2 :=
  lineInter q₀ q₁ + triSideLen₃ q₀ q₁ q₂ • dirVec q₀.1

/-- Admissibility predicate for a triangle-forming line triple `(q₀, q₁, q₂)` with
`q₀.1 < q₁.1`, `q₂.1 ∉ [q₀.1, q₁.1]`, minimal vertex in `[0, 1]²`, and `triSideLen₁ > 0`. -/
@[expose] def admissibleTriTriple (q₀ q₁ q₂ : ℝ × ℝ) : Prop :=
  q₀.1 ∈ Ico 0 Real.pi ∧ q₁.1 ∈ Ico 0 Real.pi ∧ q₂.1 ∈ Ico 0 Real.pi ∧
    q₀.1 < q₁.1 ∧ q₂.1 ∉ Icc q₀.1 q₁.1 ∧ lineInter q₀ q₁ ∈ unitSquare ∧
    0 < triSideLen₁ q₀ q₁ q₂

lemma triAngle₂_def (q₀ q₂ : ℝ × ℝ) :
    triAngle₂ q₀ q₂ = if q₂.1 < q₀.1 then q₂.1 else q₂.1 - Real.pi := rfl

lemma triDist₂_def (q₀ q₂ : ℝ × ℝ) :
    triDist₂ q₀ q₂ = if q₂.1 < q₀.1 then q₂.2 else -q₂.2 := rfl

lemma triSideLen₁_def (q₀ q₁ q₂ : ℝ × ℝ) :
    triSideLen₁ q₀ q₁ q₂ =
      (triDist₂ q₀ q₂ - ⟪lineInter q₀ q₁, normalVec (triAngle₂ q₀ q₂)⟫_ℝ) /
        Real.sin (q₁.1 - triAngle₂ q₀ q₂) := rfl

lemma triVertex₂_def (q₀ q₁ q₂ : ℝ × ℝ) :
    triVertex₂ q₀ q₁ q₂ = lineInter q₀ q₁ + triSideLen₁ q₀ q₁ q₂ • dirVec q₁.1 := rfl

lemma triSideLen₃_def (q₀ q₁ q₂ : ℝ × ℝ) :
    triSideLen₃ q₀ q₁ q₂ =
      triSideLen₁ q₀ q₁ q₂ * Real.sin (q₁.1 - triAngle₂ q₀ q₂) /
        Real.sin (q₀.1 - triAngle₂ q₀ q₂) := rfl

lemma triVertex₃_def (q₀ q₁ q₂ : ℝ × ℝ) :
    triVertex₃ q₀ q₁ q₂ = lineInter q₀ q₁ + triSideLen₃ q₀ q₁ q₂ • dirVec q₀.1 := rfl

lemma admissibleTriTriple_def (q₀ q₁ q₂ : ℝ × ℝ) :
    admissibleTriTriple q₀ q₁ q₂ ↔
      q₀.1 ∈ Ico 0 Real.pi ∧ q₁.1 ∈ Ico 0 Real.pi ∧ q₂.1 ∈ Ico 0 Real.pi ∧
        q₀.1 < q₁.1 ∧ q₂.1 ∉ Icc q₀.1 q₁.1 ∧ lineInter q₀ q₁ ∈ unitSquare ∧
        0 < triSideLen₁ q₀ q₁ q₂ := Iff.rfl

private lemma real_inner_normalVec (v : Plane2) (θ : ℝ) :
    ⟪v, normalVec θ⟫_ℝ = -(v 0) * Real.sin θ + (v 1) * Real.cos θ := by
  rw [normalVec_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

lemma measurable_triAngle₂ :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ triAngle₂ p.1 p.2 := by
  unfold triAngle₂
  exact Measurable.ite (measurableSet_lt measurable_snd.fst measurable_fst.fst)
    measurable_snd.fst (measurable_snd.fst.sub measurable_const)

lemma measurable_triDist₂ :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ triDist₂ p.1 p.2 := by
  unfold triDist₂
  exact Measurable.ite (measurableSet_lt measurable_snd.fst measurable_fst.fst)
    measurable_snd.snd measurable_snd.snd.neg

lemma measurable_lineInter_of {α : Type*} [MeasurableSpace α] {f g : α → ℝ × ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ lineInter (f x) (g x) :=
  @Measurable.comp _ _ _ _ _ _ (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ lineInter p.1 p.2)
    (fun x ↦ (f x, g x)) measurable_lineInter (hf.prodMk hg)

lemma measurable_triSideLen₁ :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦ triSideLen₁ p.1 p.2.1 p.2.2 := by
  unfold triSideLen₁
  have h1 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦
      triDist₂ p.1 p.2.2 := measurable_triDist₂.comp (measurable_fst.prodMk measurable_snd.snd)
  have h2 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦
      ⟪lineInter p.1 p.2.1, normalVec (triAngle₂ p.1 p.2.2)⟫_ℝ := by
    have hv : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦ lineInter p.1 p.2.1 :=
      measurable_lineInter_of measurable_fst measurable_snd.fst
    have ha : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦ triAngle₂ p.1 p.2.2 :=
      measurable_triAngle₂.comp (measurable_fst.prodMk measurable_snd.snd)
    have hp0 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦ (lineInter p.1 p.2.1) 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp hv
    have hp1 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦ (lineInter p.1 p.2.1) 1 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp hv
    simp_rw [real_inner_normalVec]
    exact (hp0.neg.mul (Real.measurable_sin.comp ha)).add
      (hp1.mul (Real.measurable_cos.comp ha))
  have h3 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦
      Real.sin (p.2.1.1 - triAngle₂ p.1 p.2.2) :=
    Real.measurable_sin.comp (measurable_snd.fst.fst.sub
      (measurable_triAngle₂.comp (measurable_fst.prodMk measurable_snd.snd)))
  exact (h1.sub h2).div h3

lemma measurable_triVertex₂ :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦ triVertex₂ p.1 p.2.1 p.2.2 := by
  unfold triVertex₂
  exact (measurable_lineInter_of measurable_fst measurable_snd.fst).add
    (measurable_triSideLen₁.smul (continuous_dirVec.measurable.comp measurable_snd.fst.fst))

lemma measurable_triSideLen₃ :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦ triSideLen₃ p.1 p.2.1 p.2.2 := by
  unfold triSideLen₃
  have ha : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦ triAngle₂ p.1 p.2.2 :=
    measurable_triAngle₂.comp (measurable_fst.prodMk measurable_snd.snd)
  exact (measurable_triSideLen₁.mul
    (Real.measurable_sin.comp (measurable_snd.fst.fst.sub ha))).div
    (Real.measurable_sin.comp (measurable_fst.fst.sub ha))

lemma measurable_triVertex₃ :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦ triVertex₃ p.1 p.2.1 p.2.2 := by
  unfold triVertex₃
  exact (measurable_lineInter_of measurable_fst measurable_snd.fst).add
    (measurable_triSideLen₃.smul (continuous_dirVec.measurable.comp measurable_fst.fst))

lemma measurableSet_admissibleTriTriple :
    MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
      admissibleTriTriple p.1 p.2.1 p.2.2} := by
  unfold admissibleTriTriple
  have m0 : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 ∈ Ico 0 Real.pi} :=
    measurableSet_Ico.preimage measurable_fst.fst
  have m1 : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | p.2.1.1 ∈ Ico 0 Real.pi} :=
    measurableSet_Ico.preimage measurable_snd.fst.fst
  have m2 : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | p.2.2.1 ∈ Ico 0 Real.pi} :=
    measurableSet_Ico.preimage measurable_snd.snd.fst
  have m01 : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 < p.2.1.1} :=
    measurableSet_lt measurable_fst.fst measurable_snd.fst.fst
  have hnotIcc : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
      p.2.2.1 ∉ Icc p.1.1 p.2.1.1} := by
    rw [show {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | p.2.2.1 ∉ Icc p.1.1 p.2.1.1} =
        ({p | p.1.1 ≤ p.2.2.1} ∩ {p | p.2.2.1 ≤ p.2.1.1})ᶜ by
      ext p; simp only [mem_compl_iff, mem_inter_iff, mem_ofPred_eq, mem_Icc]]
    exact ((measurableSet_le measurable_fst.fst measurable_snd.snd.fst).inter
      (measurableSet_le measurable_snd.snd.fst measurable_snd.fst.fst)).compl
  have msq : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
      lineInter p.1 p.2.1 ∈ unitSquare} :=
    measurableSet_unitSquare.preimage (measurable_lineInter_of measurable_fst measurable_snd.fst)
  have mz : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
      0 < triSideLen₁ p.1 p.2.1 p.2.2} :=
    measurableSet_lt measurable_const measurable_triSideLen₁
  exact m0.inter (m1.inter (m2.inter (m01.inter (hnotIcc.inter (msq.inter mz)))))

lemma triAngle₂_mem_Ioo {q₀ q₁ q₂ : ℝ × ℝ} (hq₀ : q₀.1 ∈ Ico 0 Real.pi)
    (hq₁ : q₁.1 ∈ Ico 0 Real.pi) (hq₂ : q₂.1 ∈ Ico 0 Real.pi)
    (_h01 : q₀.1 < q₁.1) (h2 : q₂.1 ∉ Icc q₀.1 q₁.1) :
    triAngle₂ q₀ q₂ ∈ Ioo (q₁.1 - Real.pi) q₀.1 := by
  unfold triAngle₂
  rw [mem_Icc, not_and_or, not_le, not_le] at h2
  split_ifs with hlt
  · exact ⟨by linarith [hq₂.1, hq₁.2], hlt⟩
  · have hgt : q₁.1 < q₂.1 := h2.resolve_left (not_lt.mpr (not_lt.mp hlt))
    exact ⟨by linarith, by linarith [hq₀.1, hq₂.2]⟩

lemma mkPlanarLine_triAngle₂_triDist₂ {q₀ q₂ : ℝ × ℝ} (hq₂ : q₂.1 ∈ Ico 0 Real.pi) :
    mkPlanarLine (triAngle₂ q₀ q₂) (triDist₂ q₀ q₂) =
      ⟨q₂.1, hq₂.1, hq₂.2, q₂.2⟩ := by
  unfold triAngle₂ triDist₂
  ext
  · simp only [mkPlanarLine_angle]
    split_ifs with hlt
    · exact wrapAngle_eq_self hq₂.1 hq₂.2
    · rw [show q₂.1 - Real.pi = q₂.1 + (-1 : ℤ) • Real.pi by simp; ring]
      rw [wrapAngle_def]
      have hfl : ⌊(q₂.1 - Real.pi) / Real.pi⌋ = -1 := by
        rw [Int.floor_eq_iff]
        refine ⟨?_, ?_⟩
        · simp only [Int.cast_neg, Int.cast_one]
          rw [le_div_iff₀ Real.pi_pos]
          linarith [hq₂.1]
        · simp only [Int.cast_neg, Int.cast_one, neg_add_cancel]
          rw [div_lt_iff₀ Real.pi_pos]
          linarith [hq₂.2]
      simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      rw [show (q₂.1 + -Real.pi) / Real.pi = (q₂.1 - Real.pi) / Real.pi by ring, hfl]
      ring
  · simp only [mkPlanarLine_dist]
    split_ifs with hlt
    · have hfl : ⌊q₂.1 / Real.pi⌋ = 0 := by
        rw [Int.floor_eq_iff]
        exact ⟨by simpa using div_nonneg hq₂.1 Real.pi_pos.le,
          by simpa using (div_lt_one Real.pi_pos).mpr hq₂.2⟩
      rw [hfl]
      simp
    · have hfl : ⌊(q₂.1 - Real.pi) / Real.pi⌋ = -1 := by
        rw [Int.floor_eq_iff]
        refine ⟨?_, ?_⟩
        · simp only [Int.cast_neg, Int.cast_one]
          rw [le_div_iff₀ Real.pi_pos]
          linarith [hq₂.1]
        · simp only [Int.cast_neg, Int.cast_one, neg_add_cancel]
          rw [div_lt_iff₀ Real.pi_pos]
          linarith [hq₂.2]
      rw [hfl]
      simp

lemma mem_lineSet_tri_iff {q₀ q₂ : ℝ × ℝ} (hq₂ : q₂.1 ∈ Ico 0 Real.pi) (y : Plane2) :
    y ∈ lineSet ⟨q₂.1, hq₂.1, hq₂.2, q₂.2⟩ ↔
      ⟪y, normalVec (triAngle₂ q₀ q₂)⟫_ℝ = triDist₂ q₀ q₂ := by
  rw [mem_lineSet_iff]
  unfold triAngle₂ triDist₂
  split_ifs
  · rfl
  · rw [normalVec_sub_pi, inner_neg_right, neg_eq_iff_eq_neg, eq_comm]
    constructor <;> intro h <;> linarith

lemma triSideLen₃_pos {q₀ q₁ q₂ : ℝ × ℝ} (h : admissibleTriTriple q₀ q₁ q₂) :
    0 < triSideLen₃ q₀ q₁ q₂ := by
  rcases h with ⟨hq₀, hq₁, hq₂, h01, h2, _, hz₁⟩
  have hϕ₂ := triAngle₂_mem_Ioo hq₀ hq₁ hq₂ h01 h2
  have hsin12 : 0 < Real.sin (q₁.1 - triAngle₂ q₀ q₂) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hϕ₂.2]) (by linarith [hϕ₂.1])
  have hsin02 : 0 < Real.sin (q₀.1 - triAngle₂ q₀ q₂) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hϕ₂.2]) (by linarith [hϕ₂.1])
  unfold triSideLen₃
  exact div_pos (mul_pos hz₁ hsin12) hsin02

lemma triVertex₂_mem_L₁_and_L₂ {q₀ q₁ q₂ : ℝ × ℝ} (h : admissibleTriTriple q₀ q₁ q₂) :
    triVertex₂ q₀ q₁ q₂ ∈ lineSet ⟨q₁.1, h.2.1.1, h.2.1.2, q₁.2⟩ ∧
      triVertex₂ q₀ q₁ q₂ ∈ lineSet ⟨q₂.1, h.2.2.1.1, h.2.2.1.2, q₂.2⟩ := by
  rcases h with ⟨hq₀, hq₁, hq₂, h01, h2, _, hz₁⟩
  have hϕ₂ := triAngle₂_mem_Ioo hq₀ hq₁ hq₂ h01 h2
  have hsin12 : Real.sin (q₁.1 - triAngle₂ q₀ q₂) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hϕ₂.2]) (by linarith [hϕ₂.1])).ne'
  have hsin01 : Real.sin (q₁.1 - q₀.1) ≠ 0 := (sin_sub_pos_of_Ico hq₀.1 h01 hq₁.2).ne'
  constructor
  · rw [mem_lineSet_iff, triVertex₂, inner_add_left, real_inner_smul_left,
      inner_dirVec_normalVec', sub_self, Real.sin_zero, mul_zero, add_zero]
    exact inner_lineInter_right hsin01
  · rw [mem_lineSet_tri_iff (q₀ := q₀) hq₂, triVertex₂, inner_add_left, real_inner_smul_left,
      inner_dirVec_normalVec', triSideLen₁, div_mul_cancel₀ _ hsin12]
    ring

lemma triVertex₃_mem_L₀_and_L₂ {q₀ q₁ q₂ : ℝ × ℝ} (h : admissibleTriTriple q₀ q₁ q₂) :
    triVertex₃ q₀ q₁ q₂ ∈ lineSet ⟨q₀.1, h.1.1, h.1.2, q₀.2⟩ ∧
      triVertex₃ q₀ q₁ q₂ ∈ lineSet ⟨q₂.1, h.2.2.1.1, h.2.2.1.2, q₂.2⟩ := by
  rcases h with ⟨hq₀, hq₁, hq₂, h01, h2, hsq, hz₁⟩
  have hϕ₂ := triAngle₂_mem_Ioo hq₀ hq₁ hq₂ h01 h2
  have hsin02 : Real.sin (q₀.1 - triAngle₂ q₀ q₂) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hϕ₂.2]) (by linarith [hϕ₂.1])).ne'
  have hsin01 : Real.sin (q₁.1 - q₀.1) ≠ 0 := (sin_sub_pos_of_Ico hq₀.1 h01 hq₁.2).ne'
  constructor
  · rw [mem_lineSet_iff, triVertex₃, inner_add_left, real_inner_smul_left,
      inner_dirVec_normalVec', sub_self, Real.sin_zero, mul_zero, add_zero]
    exact inner_lineInter_left hsin01
  · rw [mem_lineSet_tri_iff (q₀ := q₀) hq₂, triVertex₃, inner_add_left, real_inner_smul_left,
      inner_dirVec_normalVec', triSideLen₃, div_mul_cancel₀ _ hsin02]
    have h2' := (mem_lineSet_tri_iff (q₀ := q₀) hq₂ (triVertex₂ q₀ q₁ q₂)).mp
      (triVertex₂_mem_L₁_and_L₂ ⟨hq₀, hq₁, hq₂, h01, h2, hsq, hz₁⟩).2
    rw [triVertex₂, inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'] at h2'
    linarith

lemma GoodLineConfig.countable_linesOf {ω : Measure (ℝ × ℝ)} (hω : GoodLineConfig ω) :
    Countable (linesOf ω) := by
  have hsub : linesOf ω ⊆
      ⋃ n : ℕ, {L ∈ linesOf ω | (lineSet L ∩ Metric.closedBall 0 n).Nonempty} := by
    intro L hL
    have hnorm : ‖normalVec L.angle‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [normalVec_def]
    refine mem_iUnion.mpr ⟨⌈|L.dist|⌉₊, hL, L.dist • normalVec L.angle, ?_, ?_⟩
    · rw [mem_lineSet_iff, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow,
        mul_one]
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, hnorm, mul_one]
      exact Nat.le_ceil _
  have hc :
      (⋃ n : ℕ, {L ∈ linesOf ω | (lineSet L ∩ Metric.closedBall 0 n).Nonempty}).Countable :=
    Set.countable_iUnion fun n ↦ (hω.finite_hitting_closedBall 0 n).countable
  exact (hc.mono hsub).to_subtype

lemma tsum_ite_one_eq_encard {α : Type*} (s : Set α) [DecidablePred (· ∈ s)] :
    (∑' x : α, if x ∈ s then (1 : ℝ≥0∞) else 0) = (s.encard : ℝ≥0∞) := by
  let m : MeasurableSpace α := ⊤
  have hs : @MeasurableSet α m s := trivial
  rw [← @Measure.count_apply α m s hs]
  simp only [Measure.count, Measure.sum_apply _ hs, Measure.dirac_apply' _ hs]
  congr 1
  ext x
  by_cases hx : x ∈ s <;> simp [hx]

end Papers.arxiv_2209_14121
