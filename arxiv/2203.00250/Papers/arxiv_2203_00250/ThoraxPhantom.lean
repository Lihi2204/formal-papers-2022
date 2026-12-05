module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhuang Song, Yanying Wang, Dong Liu, "A
   nonlinear weighted anisotropic total variation regularization for electrical impedance
   tomography", arXiv:2203.00250 (v1), https://arxiv.org/abs/2203.00250. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic

/-!
# Two-Dimensional Thorax Disk and Ten Orthogonal-Ellipse Lung Phantoms

This module formalizes the concrete two-dimensional thorax disk domain and the ten two-lung
orthogonal-ellipse phantom conductivity distributions of Section V-B from Yizhuang Song, Yanying
Wang, and Dong Liu, *"A nonlinear weighted anisotropic total variation regularization for electrical
impedance tomography"*, `arXiv:2203.00250v1`, together with their isometric transport to the product
plane `WithLp 2 (ℝ × ℝ)`, proved under standard Lean axioms:

1. **Two-dimensional thorax disk and ten orthogonal-ellipse lung phantoms (Section V-B)**:
   the radius-`0.1` m open thorax disk `Papers.«arxiv-2203.00250».thoraxDisk2D` proved to be a
   smooth connected domain (`TauCeti.PDE.IsSmoothConnectedDomain`), left and right lung centers and
   orthogonal semi-axis vectors for models `k = 1, …, 10`, filled closed lung ellipses
   `Papers.«arxiv-2203.00250».leftLungEllipse` and `Papers.«arxiv-2203.00250».rightLungEllipse`
   proved nonempty, compact, closed, measurable, convex, of nonempty interior and positive 2D
   Lebesgue measure, strictly separated across the vertical axis, and compactly contained in
   `Metric.closedBall 0 0.092 ⊆ thoraxDisk2D`, with conductivity
   `Papers.«arxiv-2203.00250».lungPhantomConductivity` and compactly supported perturbation
   `Papers.«arxiv-2203.00250».lungPhantomPerturbation`.
2. **Isometric `Fin 2 ↔ ℝ × ℝ` product-plane bridge**:
   `Papers.«arxiv-2203.00250».finTwoEquivProdLp`, `Papers.«arxiv-2203.00250».thoraxDiskOpens`
   (bounded connected Lipschitz domain with constant `1`), and the transported distributions
   `Papers.«arxiv-2203.00250».lungPhantomConductivityProd` and
   `Papers.«arxiv-2203.00250».lungPhantomPerturbationProd`.

## Main declarations

- `Papers.«arxiv-2203.00250».thoraxDisk2D`,
  `Papers.«arxiv-2203.00250».isSmoothConnectedDomain_thoraxDisk2D`,
  `Papers.«arxiv-2203.00250».leftLungEllipse`, `Papers.«arxiv-2203.00250».rightLungEllipse`,
  `Papers.«arxiv-2203.00250».disjoint_leftLungEllipse_rightLungEllipse`,
  `Papers.«arxiv-2203.00250».lungEllipses_subset_closedBall`,
  `Papers.«arxiv-2203.00250».lungPhantomPerturbation`,
  `Papers.«arxiv-2203.00250».lungPhantomConductivity`,
  `Papers.«arxiv-2203.00250».tsupport_lungPhantomPerturbation_subset_thoraxDisk2D`,
  `Papers.«arxiv-2203.00250».lungPhantomConductivity_bounds`,
  `Papers.«arxiv-2203.00250».aestronglyMeasurable_lungPhantomConductivity`.
- `Papers.«arxiv-2203.00250».finTwoEquivProdLp`, `Papers.«arxiv-2203.00250».thoraxDiskOpens`,
  `Papers.«arxiv-2203.00250».image_finTwoEquivProdLp_thoraxDisk2D`,
  `Papers.«arxiv-2203.00250».isLipschitzDomainWith_thoraxDiskOpens`,
  `Papers.«arxiv-2203.00250».isBounded_thoraxDiskOpens`,
  `Papers.«arxiv-2203.00250».isConnected_thoraxDiskOpens`,
  `Papers.«arxiv-2203.00250».lungPhantomPerturbationProd`,
  `Papers.«arxiv-2203.00250».lungPhantomConductivityProd`,
  `Papers.«arxiv-2203.00250».lungPhantomConductivityProd_bounds`,
  `Papers.«arxiv-2203.00250».aestronglyMeasurable_lungPhantomConductivityProd`,
  `Papers.«arxiv-2203.00250».hasCompactSupport_lungPhantomPerturbationProd`,
  `Papers.«arxiv-2203.00250».tsupport_lungPhantomPerturbationProd_subset_thoraxDiskOpens`.

## Source correspondence

- Section V-B, 2D thorax disk and 10 lung-ellipse models (lines 360–363, `\label{experiments}`):
  `Papers.«arxiv-2203.00250».thoraxDisk2D`,
  `Papers.«arxiv-2203.00250».isSmoothConnectedDomain_thoraxDisk2D`,
  `Papers.«arxiv-2203.00250».leftLungEllipse`, `Papers.«arxiv-2203.00250».rightLungEllipse`,
  `Papers.«arxiv-2203.00250».lungPhantomPerturbation`,
  `Papers.«arxiv-2203.00250».lungPhantomConductivity`,
  `Papers.«arxiv-2203.00250».thoraxDiskOpens`,
  `Papers.«arxiv-2203.00250».lungPhantomConductivityProd`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2203_00250

/-! ### Section V-B: 2D Thorax Disk and Ten Two-Lung Orthogonal-Ellipse Phantoms -/

section ThoraxPhantom2D

/-- Open two-dimensional thorax disk `B(0, 0.1) ⊂ ℝ²` of radius `0.1` m centered at `(0, 0)`. -/
noncomputable def thoraxDisk2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 (1 / 10 : ℝ)

/-- Definitional formula for `Papers.«arxiv-2203.00250».thoraxDisk2D`. -/
theorem thoraxDisk2D_def : thoraxDisk2D = Metric.ball 0 (1 / 10 : ℝ) := by rfl

@[simp, grind =]
theorem mem_thoraxDisk2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ thoraxDisk2D ↔ ‖x‖ < 1 / 10 := by
  rw [thoraxDisk2D_def, Metric.mem_ball, dist_zero_right]

/-- The 2D thorax disk `thoraxDisk2D` is a smooth connected Euclidean domain. -/
theorem isSmoothConnectedDomain_thoraxDisk2D :
    TauCeti.PDE.IsSmoothConnectedDomain thoraxDisk2D :=
  TauCeti.PDE.isSmoothConnectedDomain_ball 0 (by norm_num)

/-- Center `(0.04, -0.01)` of the left lung ellipse in `ℝ²`. -/
noncomputable def leftLungCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![4 / 100, -(1 / 100)]

/-- Definitional formula for `Papers.«arxiv-2203.00250».leftLungCenter`. -/
theorem leftLungCenter_def : leftLungCenter = WithLp.toLp 2 ![4 / 100, -(1 / 100)] := by rfl

/-- Center `(-0.04, -0.01)` of the right lung ellipse in `ℝ²`. -/
noncomputable def rightLungCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(4 / 100), -(1 / 100)]

/-- Definitional formula for `Papers.«arxiv-2203.00250».rightLungCenter`. -/
theorem rightLungCenter_def : rightLungCenter = WithLp.toLp 2 ![-(4 / 100), -(1 / 100)] := by rfl

/-- Major semi-axis vector `a_l(k) = ((12 + k)/1000, (24 + 2k)/1000)` of the left lung ellipse for
model `k`. -/
noncomputable def leftSemiAxisA (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(12 + k : ℝ) / 1000, (24 + 2 * k : ℝ) / 1000]

/-- Definitional formula for `Papers.«arxiv-2203.00250».leftSemiAxisA`. -/
theorem leftSemiAxisA_def (k : ℕ) :
    leftSemiAxisA k = WithLp.toLp 2 ![(12 + k : ℝ) / 1000, (24 + 2 * k : ℝ) / 1000] := by rfl

/-- Minor semi-axis vector `b_l(k) = (-(12 + k)/1000, (6 + k/2)/1000)` of the left lung ellipse for
model `k`. -/
noncomputable def leftSemiAxisB (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(12 + k : ℝ) / 1000, (6 + (k : ℝ) / 2) / 1000]

/-- Definitional formula for `Papers.«arxiv-2203.00250».leftSemiAxisB`. -/
theorem leftSemiAxisB_def (k : ℕ) :
    leftSemiAxisB k = WithLp.toLp 2 ![-(12 + k : ℝ) / 1000, (6 + (k : ℝ) / 2) / 1000] := by rfl

/-- Major semi-axis vector `a_r(k) = (-(12 + k)/1000, (24 + 2k)/1000)` of the right lung ellipse
for model `k`. -/
noncomputable def rightSemiAxisA (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(12 + k : ℝ) / 1000, (24 + 2 * k : ℝ) / 1000]

/-- Definitional formula for `Papers.«arxiv-2203.00250».rightSemiAxisA`. -/
theorem rightSemiAxisA_def (k : ℕ) :
    rightSemiAxisA k = WithLp.toLp 2 ![-(12 + k : ℝ) / 1000, (24 + 2 * k : ℝ) / 1000] := by rfl

/-- Minor semi-axis vector `b_r(k) = ((12 + k)/1000, (6 + k/2)/1000)` of the right lung ellipse for
model `k`. -/
noncomputable def rightSemiAxisB (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(12 + k : ℝ) / 1000, (6 + (k : ℝ) / 2) / 1000]

/-- Definitional formula for `Papers.«arxiv-2203.00250».rightSemiAxisB`. -/
theorem rightSemiAxisB_def (k : ℕ) :
    rightSemiAxisB k = WithLp.toLp 2 ![(12 + k : ℝ) / 1000, (6 + (k : ℝ) / 2) / 1000] := by rfl

/-- **Exact orthogonality of left semi-axes.** For every `k : ℕ`, `leftSemiAxisA k` and
`leftSemiAxisB k` are perpendicular in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem inner_leftSemiAxisA_leftSemiAxisB (k : ℕ) :
    ⟪leftSemiAxisA k, leftSemiAxisB k⟫_ℝ = 0 := by
  simp only [leftSemiAxisA, leftSemiAxisB, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- **Exact orthogonality of right semi-axes.** For every `k : ℕ`, `rightSemiAxisA k` and
`rightSemiAxisB k` are perpendicular in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem inner_rightSemiAxisA_rightSemiAxisB (k : ℕ) :
    ⟪rightSemiAxisA k, rightSemiAxisB k⟫_ℝ = 0 := by
  simp only [rightSemiAxisA, rightSemiAxisB, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Filled closed left lung ellipse `{c_l + u • a_l(k) + v • b_l(k) | u² + v² ≤ 1}` for model
`k`. -/
def leftLungEllipse (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { x : EuclideanSpace ℝ (Fin 2) |
    ∃ u v : ℝ, u ^ 2 + v ^ 2 ≤ 1 ∧ x = leftLungCenter + u • leftSemiAxisA k + v • leftSemiAxisB k }

/-- Definitional formula for `Papers.«arxiv-2203.00250».leftLungEllipse`. -/
theorem leftLungEllipse_def (k : ℕ) :
    leftLungEllipse k =
      { x : EuclideanSpace ℝ (Fin 2) |
        ∃ u v : ℝ, u ^ 2 + v ^ 2 ≤ 1 ∧
          x = leftLungCenter + u • leftSemiAxisA k + v • leftSemiAxisB k } := by rfl

@[simp, grind =]
theorem mem_leftLungEllipse_iff {k : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ leftLungEllipse k ↔
      ∃ u v : ℝ, u ^ 2 + v ^ 2 ≤ 1 ∧
        x = leftLungCenter + u • leftSemiAxisA k + v • leftSemiAxisB k := by rfl

/-- Filled closed right lung ellipse `{c_r + u • a_r(k) + v • b_r(k) | u² + v² ≤ 1}` for model
`k`. -/
def rightLungEllipse (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { x : EuclideanSpace ℝ (Fin 2) |
    ∃ u v : ℝ, u ^ 2 + v ^ 2 ≤ 1 ∧
      x = rightLungCenter + u • rightSemiAxisA k + v • rightSemiAxisB k }

/-- Definitional formula for `Papers.«arxiv-2203.00250».rightLungEllipse`. -/
theorem rightLungEllipse_def (k : ℕ) :
    rightLungEllipse k =
      { x : EuclideanSpace ℝ (Fin 2) |
        ∃ u v : ℝ, u ^ 2 + v ^ 2 ≤ 1 ∧
          x = rightLungCenter + u • rightSemiAxisA k + v • rightSemiAxisB k } := by rfl

@[simp, grind =]
theorem mem_rightLungEllipse_iff {k : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rightLungEllipse k ↔
      ∃ u v : ℝ, u ^ 2 + v ^ 2 ≤ 1 ∧
        x = rightLungCenter + u • rightSemiAxisA k + v • rightSemiAxisB k := by rfl

private def paramEllipse (c a b : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { x : EuclideanSpace ℝ (Fin 2) | ∃ u v : ℝ, u ^ 2 + v ^ 2 ≤ 1 ∧ x = c + u • a + v • b }

private lemma paramEllipse_eq_image_closedBall (c a b : EuclideanSpace ℝ (Fin 2)) :
    paramEllipse c a b =
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ c + w 0 • a + w 1 • b) '' Metric.closedBall 0 1 := by
  ext x
  simp only [paramEllipse, Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨WithLp.toLp 2 ![u, v], ?_, rfl⟩
    have hsq : ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 1 ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w 0, w 1, ?_, rfl⟩
    have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq

private lemma paramEllipse_nonempty (c a b : EuclideanSpace ℝ (Fin 2)) :
    (paramEllipse c a b).Nonempty :=
  ⟨c, 0, 0, by norm_num, by simp⟩

private lemma isCompact_paramEllipse (c a b : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (paramEllipse c a b) := by
  rw [paramEllipse_eq_image_closedBall]
  have hcont : Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦ c + w 0 • a + w 1 • b :=
    (continuous_const.add ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).smul continuous_const)).add
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).smul continuous_const)
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image hcont

private lemma convex_paramEllipse (c a b : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ (paramEllipse c a b) := by
  rintro x ⟨u₁, v₁, h₁, rfl⟩ y ⟨u₂, v₂, h₂, rfl⟩ α β hα hβ hαβ
  refine ⟨α * u₁ + β * u₂, α * v₁ + β * v₂, ?_, ?_⟩
  · have hdiff : (α * u₁ + β * u₂) ^ 2 + (α * v₁ + β * v₂) ^ 2 =
        (α + β) * (α * (u₁ ^ 2 + v₁ ^ 2) + β * (u₂ ^ 2 + v₂ ^ 2)) -
          α * β * ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) := by ring
    have hpen : 0 ≤ α * β * ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) := by positivity
    rw [hdiff, hαβ, one_mul]
    nlinarith
  · calc α • (c + u₁ • a + v₁ • b) + β • (c + u₂ • a + v₂ • b)
        = (α + β) • c + (α * u₁ + β * u₂) • a + (α * v₁ + β * v₂) • b := by
            simp only [smul_add, add_smul, mul_smul]
            abel
      _ = c + (α * u₁ + β * u₂) • a + (α * v₁ + β * v₂) • b := by rw [hαβ, one_smul]

private lemma ball_subset_signedEllipse (c a b : EuclideanSpace ℝ (Fin 2)) {s σ : ℝ} (hs : 0 < s)
    (hσ : σ ^ 2 = 1) (ha0 : a 0 = σ * s) (ha1 : a 1 = 2 * s) (hb0 : b 0 = -σ * s)
    (hb1 : b 1 = s / 2) :
    Metric.ball c s ⊆ paramEllipse c a b := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  set y : EuclideanSpace ℝ (Fin 2) := x - c
  let u : ℝ := (σ * y 0 + 2 * y 1) / (5 * s)
  let v : ℝ := (-4 * σ * y 0 + 2 * y 1) / (5 * s)
  have hnorm_y : (y 0) ^ 2 + (y 1) ^ 2 < s ^ 2 := by
    have hsq : ‖y‖ ^ 2 < s ^ 2 := by nlinarith [norm_nonneg y]
    simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
  refine ⟨u, v, ?_, ?_⟩
  · have hid : (5 * s) ^ 2 * (u ^ 2 + v ^ 2) =
        17 * σ ^ 2 * (y 0) ^ 2 - 12 * σ * y 0 * y 1 + 8 * (y 1) ^ 2 := by
      dsimp only [u, v]; field_simp [hs.ne']; ring
    rw [hσ, mul_one] at hid
    have hquad : 17 * (y 0) ^ 2 - 12 * σ * y 0 * y 1 + 8 * (y 1) ^ 2 ≤
        20 * ((y 0) ^ 2 + (y 1) ^ 2) := by
      have hnonneg : 0 ≤ (σ * y 0 + 2 * y 1) ^ 2 := sq_nonneg _
      have hexp : (σ * y 0 + 2 * y 1) ^ 2 = (y 0) ^ 2 + 4 * σ * y 0 * y 1 + 4 * (y 1) ^ 2 := by
        calc (σ * y 0 + 2 * y 1) ^ 2
            = σ ^ 2 * (y 0) ^ 2 + 4 * σ * y 0 * y 1 + 4 * (y 1) ^ 2 := by ring
          _ = (y 0) ^ 2 + 4 * σ * y 0 * y 1 + 4 * (y 1) ^ 2 := by rw [hσ, one_mul]
      linarith
    nlinarith [sq_pos_of_pos hs]
  · ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha0, hb0]
      have hy0 : y 0 = x 0 - c 0 := rfl
      have hcomb : u * (σ * s) + v * (-σ * s) = σ ^ 2 * y 0 * ((5 * s) / (5 * s)) := by
        dsimp only [u, v]; ring
      rw [add_assoc, hcomb, div_self (by positivity), hσ, one_mul, mul_one, hy0, add_sub_cancel]
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha1, hb1]
      have hy1 : y 1 = x 1 - c 1 := rfl
      dsimp only [u, v]
      field_simp [hs.ne']
      rw [hy1]
      ring

private lemma ball_subset_leftLungEllipse (k : ℕ) :
    Metric.ball leftLungCenter ((12 + k : ℝ) / 1000) ⊆ leftLungEllipse k := by
  refine ball_subset_signedEllipse leftLungCenter (leftSemiAxisA k) (leftSemiAxisB k)
    (s := (12 + k : ℝ) / 1000) (σ := 1) (by positivity) (by norm_num) ?_ ?_ ?_ ?_
  · simp [leftSemiAxisA]
  · simp [leftSemiAxisA]; ring
  · simp [leftSemiAxisB]; ring
  · simp [leftSemiAxisB]; ring

private lemma ball_subset_rightLungEllipse (k : ℕ) :
    Metric.ball rightLungCenter ((12 + k : ℝ) / 1000) ⊆ rightLungEllipse k := by
  refine ball_subset_signedEllipse rightLungCenter (rightSemiAxisA k) (rightSemiAxisB k)
    (s := (12 + k : ℝ) / 1000) (σ := -1) (by positivity) (by norm_num) ?_ ?_ ?_ ?_
  · simp [rightSemiAxisA]; ring
  · simp [rightSemiAxisA]; ring
  · simp [rightSemiAxisB]
  · simp [rightSemiAxisB]; ring

/-- `leftLungEllipse k` is nonempty (containing `leftLungCenter`). -/
theorem leftLungEllipse_nonempty (k : ℕ) : (leftLungEllipse k).Nonempty :=
  paramEllipse_nonempty leftLungCenter (leftSemiAxisA k) (leftSemiAxisB k)

/-- `rightLungEllipse k` is nonempty (containing `rightLungCenter`). -/
theorem rightLungEllipse_nonempty (k : ℕ) : (rightLungEllipse k).Nonempty :=
  paramEllipse_nonempty rightLungCenter (rightSemiAxisA k) (rightSemiAxisB k)

/-- `leftLungEllipse k` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_leftLungEllipse (k : ℕ) : IsCompact (leftLungEllipse k) :=
  isCompact_paramEllipse leftLungCenter (leftSemiAxisA k) (leftSemiAxisB k)

/-- `rightLungEllipse k` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_rightLungEllipse (k : ℕ) : IsCompact (rightLungEllipse k) :=
  isCompact_paramEllipse rightLungCenter (rightSemiAxisA k) (rightSemiAxisB k)

/-- `leftLungEllipse k` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_leftLungEllipse (k : ℕ) : IsClosed (leftLungEllipse k) :=
  (isCompact_leftLungEllipse k).isClosed

/-- `rightLungEllipse k` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_rightLungEllipse (k : ℕ) : IsClosed (rightLungEllipse k) :=
  (isCompact_rightLungEllipse k).isClosed

/-- `leftLungEllipse k` is Borel measurable. -/
theorem measurableSet_leftLungEllipse (k : ℕ) : MeasurableSet (leftLungEllipse k) :=
  (isClosed_leftLungEllipse k).measurableSet

/-- `rightLungEllipse k` is Borel measurable. -/
theorem measurableSet_rightLungEllipse (k : ℕ) : MeasurableSet (rightLungEllipse k) :=
  (isClosed_rightLungEllipse k).measurableSet

/-- `leftLungEllipse k` is convex over `ℝ`. -/
theorem convex_leftLungEllipse (k : ℕ) : Convex ℝ (leftLungEllipse k) :=
  convex_paramEllipse leftLungCenter (leftSemiAxisA k) (leftSemiAxisB k)

/-- `rightLungEllipse k` is convex over `ℝ`. -/
theorem convex_rightLungEllipse (k : ℕ) : Convex ℝ (rightLungEllipse k) :=
  convex_paramEllipse rightLungCenter (rightSemiAxisA k) (rightSemiAxisB k)

/-- `leftLungEllipse k` has nonempty topological interior. -/
theorem interior_leftLungEllipse_nonempty (k : ℕ) : (interior (leftLungEllipse k)).Nonempty := by
  have hs : 0 < (12 + k : ℝ) / 1000 := by positivity
  exact ⟨leftLungCenter, mem_interior.mpr ⟨Metric.ball leftLungCenter ((12 + k : ℝ) / 1000),
    ball_subset_leftLungEllipse k, Metric.isOpen_ball, Metric.mem_ball_self hs⟩⟩

/-- `rightLungEllipse k` has nonempty topological interior. -/
theorem interior_rightLungEllipse_nonempty (k : ℕ) : (interior (rightLungEllipse k)).Nonempty := by
  have hs : 0 < (12 + k : ℝ) / 1000 := by positivity
  exact ⟨rightLungCenter, mem_interior.mpr ⟨Metric.ball rightLungCenter ((12 + k : ℝ) / 1000),
    ball_subset_rightLungEllipse k, Metric.isOpen_ball, Metric.mem_ball_self hs⟩⟩

/-- `leftLungEllipse k` has strictly positive 2D Lebesgue measure. -/
theorem volume_leftLungEllipse_pos (k : ℕ) : 0 < volume (leftLungEllipse k) := by
  have hs : 0 < (12 + k : ℝ) / 1000 := by positivity
  exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hs)).trans_le
    (measure_mono (ball_subset_leftLungEllipse k))

/-- `rightLungEllipse k` has strictly positive 2D Lebesgue measure. -/
theorem volume_rightLungEllipse_pos (k : ℕ) : 0 < volume (rightLungEllipse k) := by
  have hs : 0 < (12 + k : ℝ) / 1000 := by positivity
  exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hs)).trans_le
    (measure_mono (ball_subset_rightLungEllipse k))

/-- For `1 ≤ k`, `leftLungEllipse k` uniformly contains the open ball of radius `0.013` m around
`leftLungCenter`. -/
theorem ball_13_subset_leftLungEllipse {k : ℕ} (hk : 1 ≤ k) :
    Metric.ball leftLungCenter (13 / 1000 : ℝ) ⊆ leftLungEllipse k := by
  have hle : (13 / 1000 : ℝ) ≤ (12 + k : ℝ) / 1000 := by
    have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    linarith
  exact (Metric.ball_subset_ball hle).trans (ball_subset_leftLungEllipse k)

/-- **Strict right-half-plane separation of the left lung (`k ≤ 10`).** Every point
`x ∈ leftLungEllipse k` satisfies `8 / 1000 ≤ x 0` (`x₀ ≥ 0.008 > 0`). -/
theorem eight_div_1000_le_leftLungEllipse_coord0 {k : ℕ} (hk : k ≤ 10)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ leftLungEllipse k) :
    8 / 1000 ≤ x 0 := by
  obtain ⟨u, v, huv, rfl⟩ := hx
  set s : ℝ := (12 + k : ℝ) / 1000
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ 22 / 1000 := by
    have hk' : (k : ℝ) ≤ 10 := Nat.cast_le.mpr hk
    dsimp [s]; linarith
  have hx0 : (leftLungCenter + u • leftSemiAxisA k + v • leftSemiAxisB k) 0 =
      40 / 1000 + (u - v) * s := by
    simp only [leftLungCenter, leftSemiAxisA, leftSemiAxisB, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, s]
    ring
  have huv_sq : (u - v) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (u + v)]
  have hprod_sq : ((u - v) * s) ^ 2 ≤ (32 / 1000 : ℝ) ^ 2 := by
    have hs2 : s ^ 2 ≤ (22 / 1000 : ℝ) ^ 2 := by nlinarith
    have hmul : (u - v) ^ 2 * s ^ 2 ≤ 2 * (22 / 1000 : ℝ) ^ 2 :=
      mul_le_mul huv_sq hs2 (sq_nonneg s) (by norm_num)
    nlinarith
  rw [hx0]
  nlinarith [sq_nonneg ((u - v) * s + 32 / 1000)]

/-- **Strict left-half-plane separation of the right lung (`k ≤ 10`).** Every point
`x ∈ rightLungEllipse k` satisfies `x 0 ≤ -(8 / 1000)` (`x₀ ≤ -0.008 < 0`). -/
theorem rightLungEllipse_coord0_le_neg_eight_div_1000 {k : ℕ} (hk : k ≤ 10)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ rightLungEllipse k) :
    x 0 ≤ -(8 / 1000) := by
  obtain ⟨u, v, huv, rfl⟩ := hx
  set s : ℝ := (12 + k : ℝ) / 1000
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ 22 / 1000 := by
    have hk' : (k : ℝ) ≤ 10 := Nat.cast_le.mpr hk
    dsimp [s]; linarith
  have hx0 : (rightLungCenter + u • rightSemiAxisA k + v • rightSemiAxisB k) 0 =
      -(40 / 1000) + (v - u) * s := by
    simp only [rightLungCenter, rightSemiAxisA, rightSemiAxisB, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, s]
    ring
  have huv_sq : (v - u) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (u + v)]
  have hprod_sq : ((v - u) * s) ^ 2 ≤ (32 / 1000 : ℝ) ^ 2 := by
    have hs2 : s ^ 2 ≤ (22 / 1000 : ℝ) ^ 2 := by nlinarith
    have hmul : (v - u) ^ 2 * s ^ 2 ≤ 2 * (22 / 1000 : ℝ) ^ 2 :=
      mul_le_mul huv_sq hs2 (sq_nonneg s) (by norm_num)
    nlinarith
  rw [hx0]
  nlinarith [sq_nonneg (32 / 1000 - (v - u) * s)]

/-- **Disjointness of the two lung ellipses (`k ≤ 10`).** -/
theorem disjoint_leftLungEllipse_rightLungEllipse {k : ℕ} (hk : k ≤ 10) :
    Disjoint (leftLungEllipse k) (rightLungEllipse k) := by
  rw [Set.disjoint_left]
  intro x hL hR
  linarith [eight_div_1000_le_leftLungEllipse_coord0 hk hL,
    rightLungEllipse_coord0_le_neg_eight_div_1000 hk hR]

private lemma signedEllipse_subset_closedBall_92 {c a b : EuclideanSpace ℝ (Fin 2)} {s σ : ℝ}
    (hs_pos : 0 < s) (hs_le : s ≤ 22 / 1000) (hσ : σ ^ 2 = 1) (hc : ‖c‖ ^ 2 ≤ (42 / 1000 : ℝ) ^ 2)
    (ha0 : a 0 = σ * s) (ha1 : a 1 = 2 * s) (hb0 : b 0 = -σ * s) (hb1 : b 1 = s / 2) :
    paramEllipse c a b ⊆ Metric.closedBall 0 (92 / 1000 : ℝ) := by
  rintro x ⟨u, v, huv, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, add_assoc]
  have hc_norm : ‖c‖ ≤ 42 / 1000 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hc
  have hy_norm : ‖u • a + v • b‖ ≤ 50 / 1000 := by
    have hsq : ‖u • a + v • b‖ ^ 2 ≤ (50 / 1000 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha0, ha1, hb0, hb1]
      have hexp : (u * (σ * s) + v * (-σ * s)) ^ 2 + (u * (2 * s) + v * (s / 2)) ^ 2 =
          (σ ^ 2 * (u - v) ^ 2 + (2 * u + v / 2) ^ 2) * s ^ 2 := by ring
      rw [hexp, hσ, one_mul]
      have h5 : (u - v) ^ 2 + (2 * u + v / 2) ^ 2 ≤ 5 := by
        have hsum : (u - v) ^ 2 + (2 * u + v / 2) ^ 2 = 5 * u ^ 2 + (5 / 4) * v ^ 2 := by ring
        nlinarith [sq_nonneg v]
      have hs2 : s ^ 2 ≤ (22 / 1000 : ℝ) ^ 2 := by nlinarith
      have hprod : ((u - v) ^ 2 + (2 * u + v / 2) ^ 2) * s ^ 2 ≤ 5 * (22 / 1000 : ℝ) ^ 2 :=
        mul_le_mul h5 hs2 (sq_nonneg s) (by norm_num)
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  linarith [norm_add_le c (u • a + v • b)]

/-- **Strict compact containment in `Metric.closedBall 0 (92 / 1000)` (`k ≤ 10`).** Both filled
lung ellipses lie inside the closed disk of radius `0.092` m around `(0, 0)`. -/
theorem lungEllipses_subset_closedBall {k : ℕ} (hk : k ≤ 10) :
    leftLungEllipse k ∪ rightLungEllipse k ⊆ Metric.closedBall 0 (92 / 1000 : ℝ) := by
  have hs_pos : 0 < (12 + k : ℝ) / 1000 := by positivity
  have hs_le : (12 + k : ℝ) / 1000 ≤ 22 / 1000 := by
    have hk' : (k : ℝ) ≤ 10 := Nat.cast_le.mpr hk
    linarith
  refine Set.union_subset ?_ ?_
  · refine signedEllipse_subset_closedBall_92 hs_pos hs_le (σ := 1) (by norm_num) ?_ ?_ ?_ ?_ ?_
    · simp only [leftLungCenter, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
        sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    · simp [leftSemiAxisA]
    · simp [leftSemiAxisA]; ring
    · simp [leftSemiAxisB]; ring
    · simp [leftSemiAxisB]; ring
  · refine signedEllipse_subset_closedBall_92 hs_pos hs_le (σ := -1) (by norm_num) ?_ ?_ ?_ ?_ ?_
    · simp only [rightLungCenter, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
        sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    · simp [rightSemiAxisA]; ring
    · simp [rightSemiAxisA]; ring
    · simp [rightSemiAxisB]
    · simp [rightSemiAxisB]; ring

/-- The closed disk of radius `0.092` m is strictly contained in the open thorax disk
`thoraxDisk2D` of radius `0.1` m. -/
theorem closedBall_92_subset_thoraxDisk2D :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (92 / 1000 : ℝ) ⊆ thoraxDisk2D := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [mem_thoraxDisk2D_iff]
  linarith

/-- Two-lung conductivity perturbation `δσ_k = 0.1 χ_{E_l(k) ∪ E_r(k)}` (`0.1` S/m contrast above
the `1.0` S/m background). -/
noncomputable def lungPhantomPerturbation (k : ℕ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  Set.indicator (leftLungEllipse k ∪ rightLungEllipse k) (fun _ ↦ (1 / 10 : ℝ))

/-- Definitional formula for `Papers.«arxiv-2203.00250».lungPhantomPerturbation`. -/
theorem lungPhantomPerturbation_def (k : ℕ) :
    lungPhantomPerturbation k =
      Set.indicator (leftLungEllipse k ∪ rightLungEllipse k) (fun _ ↦ (1 / 10 : ℝ)) := by rfl

@[simp, grind =]
theorem lungPhantomPerturbation_of_mem {k : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ leftLungEllipse k ∪ rightLungEllipse k) :
    lungPhantomPerturbation k x = 1 / 10 :=
  Set.indicator_of_mem hx _

@[simp, grind =]
theorem lungPhantomPerturbation_of_notMem {k : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ leftLungEllipse k ∪ rightLungEllipse k) :
    lungPhantomPerturbation k x = 0 :=
  Set.indicator_of_notMem hx _

/-- Two-lung phantom conductivity distribution `σ_k(x) = 1 + 0.1 χ_{E_l(k) ∪ E_r(k)}(x)` (`1.0` S/m
background, `1.1` S/m in the two lung inclusions). -/
noncomputable def lungPhantomConductivity (k : ℕ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun x ↦ (1 : ℝ) +
    Set.indicator (leftLungEllipse k ∪ rightLungEllipse k) (fun _ ↦ (1 / 10 : ℝ)) x

/-- Definitional formula for `Papers.«arxiv-2203.00250».lungPhantomConductivity`. -/
theorem lungPhantomConductivity_def (k : ℕ) :
    lungPhantomConductivity k =
      fun x ↦ (1 : ℝ) +
        Set.indicator (leftLungEllipse k ∪ rightLungEllipse k) (fun _ ↦ (1 / 10 : ℝ)) x := by rfl

/-- Decomposition `σ_k(x) = 1 + δσ_k(x)` into reference conductivity `σ₀ = 1` and lung
perturbation. -/
theorem lungPhantomConductivity_eq_one_add_perturbation (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    lungPhantomConductivity k x = 1 + lungPhantomPerturbation k x := by rfl

@[simp, grind =]
theorem lungPhantomConductivity_of_mem {k : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ leftLungEllipse k ∪ rightLungEllipse k) :
    lungPhantomConductivity k x = 11 / 10 := by
  rw [lungPhantomConductivity_def]
  simp only [Set.indicator_of_mem hx]
  norm_num

@[simp, grind =]
theorem lungPhantomConductivity_of_notMem {k : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ leftLungEllipse k ∪ rightLungEllipse k) :
    lungPhantomConductivity k x = 1 := by
  rw [lungPhantomConductivity_def]
  simp [Set.indicator_of_notMem hx]

/-- Exact topological support of `lungPhantomPerturbation k`. -/
theorem tsupport_lungPhantomPerturbation (k : ℕ) :
    tsupport (lungPhantomPerturbation k) = leftLungEllipse k ∪ rightLungEllipse k := by
  have hsupp : Function.support (lungPhantomPerturbation k) =
      leftLungEllipse k ∪ rightLungEllipse k := by
    ext x
    by_cases hx : x ∈ leftLungEllipse k ∪ rightLungEllipse k <;>
      simp [lungPhantomPerturbation, hx]
  rw [tsupport, hsupp,
    ((isClosed_leftLungEllipse k).union (isClosed_rightLungEllipse k)).closure_eq]

/-- `lungPhantomPerturbation k` has compact support in `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasCompactSupport_lungPhantomPerturbation (k : ℕ) :
    HasCompactSupport (lungPhantomPerturbation k) := by
  rw [HasCompactSupport, tsupport_lungPhantomPerturbation]
  exact (isCompact_leftLungEllipse k).union (isCompact_rightLungEllipse k)

/-- **Compact-support inclusion in `thoraxDisk2D` (`k ≤ 10`).** The topological support of the lung
perturbation `lungPhantomPerturbation k` lies strictly inside the open thorax disk
`thoraxDisk2D`. -/
theorem tsupport_lungPhantomPerturbation_subset_thoraxDisk2D {k : ℕ} (hk : k ≤ 10) :
    tsupport (lungPhantomPerturbation k) ⊆ thoraxDisk2D := by
  rw [tsupport_lungPhantomPerturbation]
  exact (lungEllipses_subset_closedBall hk).trans closedBall_92_subset_thoraxDisk2D

/-- Uniform ellipticity and conductivity bounds `1 ≤ lungPhantomConductivity k x ≤ 11 / 10` for all
`x ∈ ℝ²`. -/
theorem lungPhantomConductivity_bounds (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ lungPhantomConductivity k x ∧ lungPhantomConductivity k x ≤ 11 / 10 := by
  by_cases hx : x ∈ leftLungEllipse k ∪ rightLungEllipse k
  · rw [lungPhantomConductivity_of_mem hx]
    constructor <;> norm_num
  · rw [lungPhantomConductivity_of_notMem hx]
    constructor <;> norm_num

private lemma measurable_lungPhantomConductivity (k : ℕ) :
    Measurable (lungPhantomConductivity k) := by
  have hmeas_set : MeasurableSet (leftLungEllipse k ∪ rightLungEllipse k) :=
    (measurableSet_leftLungEllipse k).union (measurableSet_rightLungEllipse k)
  exact measurable_const.add (measurable_const.indicator hmeas_set)

/-- `lungPhantomConductivity k` is `AEStronglyMeasurable` with respect to Lebesgue measure
restricted to `thoraxDisk2D`. -/
theorem aestronglyMeasurable_lungPhantomConductivity (k : ℕ) :
    AEStronglyMeasurable (lungPhantomConductivity k) (volume.restrict thoraxDisk2D) :=
  (measurable_lungPhantomConductivity k).aestronglyMeasurable

end ThoraxPhantom2D

/-! ### Isometric Bridge to `WithLp 2 (ℝ × ℝ)` -/

section ProductPlaneBridge

/-- Linear isometry equivalence identifying `EuclideanSpace ℝ (Fin 2)` with the Euclidean product
plane `WithLp 2 (ℝ × ℝ)` via `x ↦ (x 0, x 1)`. -/
noncomputable def finTwoEquivProdLp :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x ↦ WithLp.toLp 2 (x 0, x 1)
      invFun := fun p ↦ WithLp.toLp 2 ![p.fst, p.snd]
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
      left_inv := fun x ↦ by
        ext i
        fin_cases i <;> rfl
      right_inv := fun _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl rfl) }
    (fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      exact le_rfl)
    (fun p ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      exact le_rfl)

/-- Forward evaluation formula for `Papers.«arxiv-2203.00250».finTwoEquivProdLp`. -/
theorem finTwoEquivProdLp_apply (x : EuclideanSpace ℝ (Fin 2)) :
    finTwoEquivProdLp x = WithLp.toLp 2 (x 0, x 1) := by rfl

@[simp, grind =]
theorem finTwoEquivProdLp_fst (x : EuclideanSpace ℝ (Fin 2)) :
    (finTwoEquivProdLp x).fst = x 0 := by rfl

@[simp, grind =]
theorem finTwoEquivProdLp_snd (x : EuclideanSpace ℝ (Fin 2)) :
    (finTwoEquivProdLp x).snd = x 1 := by rfl

/-- Inverse evaluation formula for `Papers.«arxiv-2203.00250».finTwoEquivProdLp`. -/
theorem finTwoEquivProdLp_symm_apply (p : WithLp 2 (ℝ × ℝ)) :
    finTwoEquivProdLp.symm p = WithLp.toLp 2 ![p.fst, p.snd] := by rfl

@[simp, grind =]
theorem finTwoEquivProdLp_symm_apply_zero (p : WithLp 2 (ℝ × ℝ)) :
    finTwoEquivProdLp.symm p 0 = p.fst := by rfl

@[simp, grind =]
theorem finTwoEquivProdLp_symm_apply_one (p : WithLp 2 (ℝ × ℝ)) :
    finTwoEquivProdLp.symm p 1 = p.snd := by rfl

/-- `finTwoEquivProdLp` preserves 2D Lebesgue measure. -/
theorem measurePreserving_finTwoEquivProdLp :
    MeasurePreserving finTwoEquivProdLp volume volume :=
  finTwoEquivProdLp.measurePreserving

/-- Open thorax disk of radius `0.1` m in `WithLp 2 (ℝ × ℝ)` as a `TopologicalSpace.Opens`
carrier. -/
noncomputable def thoraxDiskOpens : TopologicalSpace.Opens (WithLp 2 (ℝ × ℝ)) :=
  ⟨Metric.ball 0 (1 / 10 : ℝ), Metric.isOpen_ball⟩

/-- Definitional formula for `Papers.«arxiv-2203.00250».thoraxDiskOpens`. -/
theorem thoraxDiskOpens_def :
    thoraxDiskOpens = ⟨Metric.ball 0 (1 / 10 : ℝ), Metric.isOpen_ball⟩ := by rfl

@[simp, grind =]
theorem coe_thoraxDiskOpens :
    (thoraxDiskOpens : Set (WithLp 2 (ℝ × ℝ))) = Metric.ball 0 (1 / 10 : ℝ) := by rfl

@[simp, grind =]
theorem mem_thoraxDiskOpens_iff {p : WithLp 2 (ℝ × ℝ)} :
    p ∈ thoraxDiskOpens ↔ ‖p‖ < 1 / 10 := by
  rw [← SetLike.mem_coe, coe_thoraxDiskOpens, Metric.mem_ball, dist_zero_right]

/-- `finTwoEquivProdLp` maps `thoraxDisk2D` bijectively onto `thoraxDiskOpens`. -/
theorem image_finTwoEquivProdLp_thoraxDisk2D :
    finTwoEquivProdLp '' thoraxDisk2D = (thoraxDiskOpens : Set (WithLp 2 (ℝ × ℝ))) := by
  ext p
  rw [SetLike.mem_coe, mem_thoraxDiskOpens_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [finTwoEquivProdLp.norm_map, ← mem_thoraxDisk2D_iff]
  · intro hp
    refine ⟨finTwoEquivProdLp.symm p, ?_, finTwoEquivProdLp.apply_symm_apply p⟩
    rwa [mem_thoraxDisk2D_iff, finTwoEquivProdLp.symm.norm_map]

/-- `thoraxDiskOpens` is a Lipschitz domain in `WithLp 2 (ℝ × ℝ)` with Lipschitz constant `1`. -/
theorem isLipschitzDomainWith_thoraxDiskOpens :
    (thoraxDiskOpens : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith 1 :=
  TauCeti.isLipschitzDomainWith_ball 0 (by norm_num) one_pos

/-- `thoraxDiskOpens` is metrically bounded in `WithLp 2 (ℝ × ℝ)`. -/
theorem isBounded_thoraxDiskOpens :
    Bornology.IsBounded (thoraxDiskOpens : Set (WithLp 2 (ℝ × ℝ))) :=
  Metric.isBounded_ball

/-- `thoraxDiskOpens` is connected in `WithLp 2 (ℝ × ℝ)`. -/
theorem isConnected_thoraxDiskOpens :
    IsConnected (thoraxDiskOpens : Set (WithLp 2 (ℝ × ℝ))) :=
  (convex_ball (0 : WithLp 2 (ℝ × ℝ)) (1 / 10 : ℝ)).isConnected
    (Metric.nonempty_ball.mpr (by norm_num))

/-- Two-lung conductivity perturbation transported to `WithLp 2 (ℝ × ℝ)`. -/
noncomputable def lungPhantomPerturbationProd (k : ℕ) : WithLp 2 (ℝ × ℝ) → ℝ :=
  fun p ↦ lungPhantomPerturbation k (finTwoEquivProdLp.symm p)

/-- Definitional formula for `Papers.«arxiv-2203.00250».lungPhantomPerturbationProd`. -/
theorem lungPhantomPerturbationProd_def (k : ℕ) :
    lungPhantomPerturbationProd k =
      fun p ↦ lungPhantomPerturbation k (finTwoEquivProdLp.symm p) := by rfl

@[simp, grind =]
theorem lungPhantomPerturbationProd_apply (k : ℕ) (p : WithLp 2 (ℝ × ℝ)) :
    lungPhantomPerturbationProd k p =
      lungPhantomPerturbation k (finTwoEquivProdLp.symm p) := by rfl

/-- Two-lung phantom conductivity distribution transported to `WithLp 2 (ℝ × ℝ)`. -/
noncomputable def lungPhantomConductivityProd (k : ℕ) : WithLp 2 (ℝ × ℝ) → ℝ :=
  fun p ↦ lungPhantomConductivity k (finTwoEquivProdLp.symm p)

/-- Definitional formula for `Papers.«arxiv-2203.00250».lungPhantomConductivityProd`. -/
theorem lungPhantomConductivityProd_def (k : ℕ) :
    lungPhantomConductivityProd k =
      fun p ↦ lungPhantomConductivity k (finTwoEquivProdLp.symm p) := by rfl

@[simp, grind =]
theorem lungPhantomConductivityProd_apply (k : ℕ) (p : WithLp 2 (ℝ × ℝ)) :
    lungPhantomConductivityProd k p =
      lungPhantomConductivity k (finTwoEquivProdLp.symm p) := by rfl

/-- Decomposition of `lungPhantomConductivityProd` into unit background plus perturbation. -/
theorem lungPhantomConductivityProd_eq_one_add_perturbation (k : ℕ) (p : WithLp 2 (ℝ × ℝ)) :
    lungPhantomConductivityProd k p = 1 + lungPhantomPerturbationProd k p := by rfl

/-- Uniform ellipticity and conductivity bounds `1 ≤ lungPhantomConductivityProd k p ≤ 11 / 10`. -/
theorem lungPhantomConductivityProd_bounds (k : ℕ) (p : WithLp 2 (ℝ × ℝ)) :
    1 ≤ lungPhantomConductivityProd k p ∧ lungPhantomConductivityProd k p ≤ 11 / 10 :=
  lungPhantomConductivity_bounds k (finTwoEquivProdLp.symm p)

/-- `lungPhantomConductivityProd k` is `AEStronglyMeasurable` on `thoraxDiskOpens`. -/
theorem aestronglyMeasurable_lungPhantomConductivityProd (k : ℕ) :
    AEStronglyMeasurable (lungPhantomConductivityProd k)
      (volume.restrict (thoraxDiskOpens : Set (WithLp 2 (ℝ × ℝ)))) :=
  ((measurable_lungPhantomConductivity k).comp
    finTwoEquivProdLp.symm.continuous.measurable).aestronglyMeasurable

/-- Topological support of `lungPhantomPerturbationProd k` equals the isometric image of
`tsupport (lungPhantomPerturbation k)`. -/
theorem tsupport_lungPhantomPerturbationProd (k : ℕ) :
    tsupport (lungPhantomPerturbationProd k) =
      finTwoEquivProdLp '' tsupport (lungPhantomPerturbation k) := by
  have hsupp : Function.support (lungPhantomPerturbationProd k) =
      finTwoEquivProdLp '' Function.support (lungPhantomPerturbation k) := by
    ext p
    rw [Function.mem_support, lungPhantomPerturbationProd_apply]
    constructor
    · intro hp
      exact ⟨finTwoEquivProdLp.symm p, hp, finTwoEquivProdLp.apply_symm_apply p⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [finTwoEquivProdLp.symm_apply_apply]
  rw [tsupport, tsupport, hsupp]
  exact (finTwoEquivProdLp.toHomeomorph.image_closure _).symm

/-- `lungPhantomPerturbationProd k` has compact support in `WithLp 2 (ℝ × ℝ)`. -/
theorem hasCompactSupport_lungPhantomPerturbationProd (k : ℕ) :
    HasCompactSupport (lungPhantomPerturbationProd k) := by
  rw [HasCompactSupport, tsupport_lungPhantomPerturbationProd]
  exact (hasCompactSupport_lungPhantomPerturbation k).image finTwoEquivProdLp.continuous

/-- For `k ≤ 10`, the compact topological support of `lungPhantomPerturbationProd k` lies strictly
inside `thoraxDiskOpens`. -/
theorem tsupport_lungPhantomPerturbationProd_subset_thoraxDiskOpens {k : ℕ} (hk : k ≤ 10) :
    tsupport (lungPhantomPerturbationProd k) ⊆ (thoraxDiskOpens : Set (WithLp 2 (ℝ × ℝ))) := by
  rw [tsupport_lungPhantomPerturbationProd, ← image_finTwoEquivProdLp_thoraxDisk2D]
  exact Set.image_mono (tsupport_lungPhantomPerturbation_subset_thoraxDisk2D hk)

end ProductPlaneBridge

end Papers.arxiv_2203_00250
