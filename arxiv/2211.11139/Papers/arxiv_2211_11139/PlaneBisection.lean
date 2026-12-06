module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Heydari, Kazuo Muroi, "Bisection of
   Trapezoids in Elamite Mathematics", arXiv:2211.11139 (v1), https://arxiv.org/abs/2211.11139.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Topology.Order.IntermediateValue

/-!
# Bisection of Plane Figures

This module formalizes the geometric bisection results for general planar regions in
`EuclideanSpace ℝ (Fin 2)` using 2-dimensional Lebesgue measure (`MeasureTheory.volume`) and the
intermediate value theorem (`intermediate_value_Icc`), working strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Area bisection of bounded planar figures in an arbitrary direction**:
   For any measurable bounded region `Λ` of positive area, any unit normal `u`, and any
   interval `[c₀, c₁]` enclosing `{⟪x, u⟫ | x ∈ Λ}`, the swept sub-area
   `parallelSweepArea Λ u c₀ c₁ t` vanishes at `t = 0`, equals the full area at `t = 1`,
   is Lipschitz continuous on `ℝ` (hence continuous on `[0, 1]`), and attains half the
   area of `Λ` at some `t₀ ∈ (0, 1)`.
2. **Hypothesis-free two-half area bisection**:
   Every bounded measurable planar region `Λ` admits an enclosing projection interval in any unit
   direction `u`, every hyperplane intersects `Λ` in Lebesgue measure zero, and for any nonzero
   direction `v` there exists a line parallel to `v` splitting `Λ` into two closed half-plane
   pieces each of 2-dimensional Lebesgue area `(1 / 2) * Λ.area`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_11139

open MeasureTheory Set

/-! ### Orthogonal Frame and Strip Measure Bounds in the Euclidean Plane -/

/-- The quarter-turn counterclockwise orthogonal vector `(-u₁, u₀)` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def orthoVec (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-u 1, u 0]

@[simp]
theorem orthoVec_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    orthoVec u 0 = -u 1 := rfl

@[simp]
theorem orthoVec_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    orthoVec u 1 = u 0 := rfl

theorem norm_orthoVec_sq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖orthoVec u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, orthoVec_apply_zero,
    orthoVec_apply_one, Real.norm_eq_abs, sq_abs]
  ring

theorem norm_orthoVec {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ‖orthoVec u‖ = 1 := by
  have hsq : ‖orthoVec u‖ ^ 2 = 1 := by rw [norm_orthoVec_sq, hu, one_pow]
  nlinarith [norm_nonneg (orthoVec u)]

theorem inner_self_orthoVec (u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u (orthoVec u) = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, orthoVec_apply_zero, orthoVec_apply_one,
    RCLike.inner_apply, conj_trivial]
  ring

theorem inner_orthoVec_self (u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (orthoVec u) u = 0 := by
  rw [real_inner_comm, inner_self_orthoVec]

theorem inner_ortho_expansion {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (x z : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x z =
      inner ℝ x u * inner ℝ z u + inner ℝ x (orthoVec u) * inner ℝ z (orthoVec u) := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
  simp only [PiLp.inner_apply, Fin.sum_univ_two, orthoVec_apply_zero, orthoVec_apply_one,
    RCLike.inner_apply, conj_trivial]
  linear_combination -(x 0 * z 0 + x 1 * z 1) * hu2

/-- The orthogonal linear isometry on `EuclideanSpace ℝ (Fin 2)` sending `x` to its coordinates
`(⟪x, u⟫, ⟪x, orthoVec u⟫)` in the orthonormal frame `(u, orthoVec u)`. -/
@[expose] def orthoFrameEquiv {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![inner ℝ x u, inner ℝ x (orthoVec u)]
      invFun := fun y => y 0 • u + y 1 • orthoVec u
      map_add' := fun x z => by
        ext i
        fin_cases i <;> simp [inner_add_left]
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp [inner_smul_left]
      left_inv := fun x => by
        ext i
        have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
          have h1 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
          simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
        fin_cases i
        · simp only [Fin.zero_eta, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, orthoVec_apply_zero,
            orthoVec_apply_one, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
            conj_trivial]
          linear_combination x 0 * hu2
        · simp only [Fin.mk_one, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, orthoVec_apply_zero,
            orthoVec_apply_one, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
            conj_trivial]
          linear_combination x 1 * hu2
      right_inv := fun y => by
        ext i
        fin_cases i <;>
          simp [inner_add_left, inner_smul_left, hu, norm_orthoVec hu,
            inner_self_orthoVec, inner_orthoVec_self] }
  LinearEquiv.isometryOfInner L (fun x z => by
    have hL : ∀ w : EuclideanSpace ℝ (Fin 2),
        L w = WithLp.toLp 2 ![inner ℝ w u, inner ℝ w (orthoVec u)] := fun _ => rfl
    rw [hL x, hL z]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    convert (inner_ortho_expansion hu z x).symm using 1
    · simp [PiLp.inner_apply, Fin.sum_univ_two]
    · simp [PiLp.inner_apply, Fin.sum_univ_two]
      ring)

@[simp]
theorem orthoFrameEquiv_apply_zero {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    orthoFrameEquiv hu x 0 = inner ℝ x u := rfl

@[simp]
theorem orthoFrameEquiv_apply_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    orthoFrameEquiv hu x 1 = inner ℝ x (orthoVec u) := rfl

theorem volume_closedBall_inter_strip_le {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {R y y' : ℝ} (hR : 0 ≤ R) (hy : y ≤ y') :
    (MeasureTheory.volume
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩
        {x | y ≤ inner ℝ x u ∧ inner ℝ x u ≤ y'})).toReal ≤
      2 * R * (y' - y) := by
  let e := orthoFrameEquiv hu
  let φ : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) := fun x => WithLp.ofLp (e x)
  have hmp : MeasurePreserving φ volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 2)).comp e.measurePreserving
  have hsub :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩
        {x | y ≤ inner ℝ x u ∧ inner ℝ x u ≤ y'} ⊆
      φ ⁻¹' Set.Icc ![y, -R] ![y', R] := by
    intro x ⟨hxB, hxy₀, hxy₁⟩
    rw [Set.mem_preimage, Set.mem_Icc]
    have hnorm : ‖e x‖ ≤ R := by
      rw [e.norm_map]
      simpa [dist_zero_right] using hxB
    have h1 : |e x 1| ≤ R :=
      (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le (e x) 1).trans hnorm)
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact hxy₀
      · exact (abs_le.mp h1).1
    · intro i
      fin_cases i
      · exact hxy₁
      · exact (abs_le.mp h1).2
  have hvol_le :
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩
        {x | y ≤ inner ℝ x u ∧ inner ℝ x u ≤ y'}) ≤
      ENNReal.ofReal (2 * R * (y' - y)) := by
    calc
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩
          {x | y ≤ inner ℝ x u ∧ inner ℝ x u ≤ y'})
        ≤ volume (φ ⁻¹' Set.Icc ![y, -R] ![y', R]) := measure_mono hsub
      _ = volume (Set.Icc (![y, -R] : Fin 2 → ℝ) ![y', R]) :=
        hmp.measure_preimage measurableSet_Icc.nullMeasurableSet
      _ = ENNReal.ofReal (y' - y) * ENNReal.ofReal (R - -R) := by
        simp [Real.volume_Icc_pi, Fin.prod_univ_two]
      _ = ENNReal.ofReal (2 * R * (y' - y)) := by
        rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hy)]
        congr 1
        ring
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
  rwa [ENNReal.toReal_ofReal (by positivity)] at hle

/-! ### Area Bisection of Bounded Planar Figures in an Arbitrary Direction -/

/-- A measurable, bounded planar region of positive 2-dimensional Lebesgue area. -/
@[ext]
structure PlaneFigure where
  /-- The underlying point set in the Euclidean plane. -/
  carrier : Set (EuclideanSpace ℝ (Fin 2))
  /-- Measurability of the planar region. -/
  measurableSet : MeasurableSet carrier
  /-- Boundedness of the planar region. -/
  bounded : Bornology.IsBounded carrier
  /-- Positivity of the 2-dimensional Lebesgue area. -/
  pos_area : 0 < (MeasureTheory.volume carrier).toReal

/-- The 2-dimensional Lebesgue area of a planar figure. -/
@[expose] def PlaneFigure.area (Λ : PlaneFigure) : ℝ :=
  (MeasureTheory.volume Λ.carrier).toReal

@[simp]
theorem PlaneFigure.area_def (Λ : PlaneFigure) :
    Λ.area = (MeasureTheory.volume Λ.carrier).toReal := rfl

theorem PlaneFigure.volume_ne_top (Λ : PlaneFigure) :
    MeasureTheory.volume Λ.carrier ≠ ⊤ :=
  (ENNReal.toReal_pos_iff.mp Λ.pos_area).2.ne

/-- The sub-region of `Λ` swept between the parallel lines `⟪x, u⟫ = c₀` and
`⟪x, u⟫ = c₀ + t * (c₁ - c₀)`. -/
@[expose] def parallelSweepSet (Λ : PlaneFigure) (u : EuclideanSpace ℝ (Fin 2)) (c₀ c₁ t : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Λ.carrier ∩ {x | c₀ ≤ inner ℝ x u ∧ inner ℝ x u ≤ c₀ + t * (c₁ - c₀)}

/-- The 2-dimensional Lebesgue area `S_t` of `parallelSweepSet Λ u c₀ c₁ t`. -/
@[expose] def parallelSweepArea (Λ : PlaneFigure) (u : EuclideanSpace ℝ (Fin 2)) (c₀ c₁ t : ℝ) :
    ℝ :=
  (MeasureTheory.volume (parallelSweepSet Λ u c₀ c₁ t)).toReal

theorem measurableSet_parallelSweepSet (Λ : PlaneFigure) (u : EuclideanSpace ℝ (Fin 2))
    (c₀ c₁ t : ℝ) :
    MeasurableSet (parallelSweepSet Λ u c₀ c₁ t) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) => inner ℝ x u :=
    continuous_id.inner continuous_const
  exact Λ.measurableSet.inter
    ((isClosed_le continuous_const hcont).measurableSet.inter
      (isClosed_le hcont continuous_const).measurableSet)

theorem parallelSweepSet_mono (Λ : PlaneFigure) (u : EuclideanSpace ℝ (Fin 2))
    {c₀ c₁ t₁ t₂ : ℝ} (hc : c₀ ≤ c₁) (ht : t₁ ≤ t₂) :
    parallelSweepSet Λ u c₀ c₁ t₁ ⊆ parallelSweepSet Λ u c₀ c₁ t₂ := by
  intro x ⟨hxΛ, hx₀, hx₁⟩
  refine ⟨hxΛ, hx₀, hx₁.trans ?_⟩
  have hmul : t₁ * (c₁ - c₀) ≤ t₂ * (c₁ - c₀) :=
    mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hc)
  linarith

/-- At parameter `t = 0`, the swept strip collapses to a single line of zero planar area. -/
theorem parallelSweepArea_zero (Λ : PlaneFigure) {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (c₀ c₁ : ℝ) :
    parallelSweepArea Λ u c₀ c₁ 0 = 0 := by
  obtain ⟨R, hR, hsubR⟩ := Λ.bounded.subset_closedBall_lt 0 (0 : EuclideanSpace ℝ (Fin 2))
  have hsub :
      parallelSweepSet Λ u c₀ c₁ 0 ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩
          {x | c₀ ≤ inner ℝ x u ∧ inner ℝ x u ≤ c₀} := by
    intro x ⟨hxΛ, hx₀, hx₁⟩
    refine ⟨hsubR hxΛ, hx₀, ?_⟩
    simpa using hx₁
  have hstrip :
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩
        {x | c₀ ≤ inner ℝ x u ∧ inner ℝ x u ≤ c₀}) ≤
      ENNReal.ofReal (2 * R * (c₀ - c₀)) := by
    have hfin :
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩
          {x | c₀ ≤ inner ℝ x u ∧ inner ℝ x u ≤ c₀}) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt
        (ProperSpace.isCompact_closedBall 0 R).measure_lt_top).ne
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (volume_closedBall_inter_strip_le hu hR.le le_rfl)
  have hle : parallelSweepArea Λ u c₀ c₁ 0 ≤ 2 * R * (c₀ - c₀) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hstrip)
    rwa [ENNReal.toReal_ofReal (by linarith)] at h
  have hnonneg : 0 ≤ parallelSweepArea Λ u c₀ c₁ 0 := ENNReal.toReal_nonneg
  linarith

/-- At parameter `t = 1`, the swept region covers all of `Λ` and has area equal to `Λ.area`. -/
theorem parallelSweepArea_one (Λ : PlaneFigure) (u : EuclideanSpace ℝ (Fin 2))
    {c₀ c₁ : ℝ} (hsub : ∀ x ∈ Λ.carrier, inner ℝ x u ∈ Set.Icc c₀ c₁) :
    parallelSweepArea Λ u c₀ c₁ 1 = (MeasureTheory.volume Λ.carrier).toReal := by
  have heq : parallelSweepSet Λ u c₀ c₁ 1 = Λ.carrier := by
    ext x
    simp only [parallelSweepSet, one_mul, add_sub_cancel, Set.mem_inter_iff, Set.mem_ofPred_eq,
      and_iff_left_iff_imp]
    intro hx
    exact hsub x hx
  simp [parallelSweepArea, heq]

/-- The swept area function `t ↦ parallelSweepArea Λ u c₀ c₁ t` is globally Lipschitz on `ℝ`. -/
theorem lipschitz_parallelSweepArea (Λ : PlaneFigure) {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {c₀ c₁ : ℝ} (hc : c₀ ≤ c₁) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t₁ t₂ : ℝ,
      |parallelSweepArea Λ u c₀ c₁ t₂ - parallelSweepArea Λ u c₀ c₁ t₁| ≤ L * |t₂ - t₁| := by
  obtain ⟨R, hR, hsubR⟩ := Λ.bounded.subset_closedBall_lt 0 (0 : EuclideanSpace ℝ (Fin 2))
  refine ⟨2 * R * (c₁ - c₀), by positivity, ?_⟩
  have hmono_bound : ∀ {a b : ℝ}, a ≤ b →
      0 ≤ parallelSweepArea Λ u c₀ c₁ b - parallelSweepArea Λ u c₀ c₁ a ∧
      parallelSweepArea Λ u c₀ c₁ b - parallelSweepArea Λ u c₀ c₁ a ≤
        2 * R * (c₁ - c₀) * (b - a) := by
    intro a b hab
    have hsub_ab : parallelSweepSet Λ u c₀ c₁ a ⊆ parallelSweepSet Λ u c₀ c₁ b :=
      parallelSweepSet_mono Λ u hc hab
    have hfin_a : volume (parallelSweepSet Λ u c₀ c₁ a) ≠ ⊤ :=
      ne_top_of_le_ne_top Λ.volume_ne_top (measure_mono Set.inter_subset_left)
    have hfin_b : volume (parallelSweepSet Λ u c₀ c₁ b) ≠ ⊤ :=
      ne_top_of_le_ne_top Λ.volume_ne_top (measure_mono Set.inter_subset_left)
    have hvol_le : volume (parallelSweepSet Λ u c₀ c₁ a) ≤ volume (parallelSweepSet Λ u c₀ c₁ b) :=
      measure_mono hsub_ab
    have harea_le : parallelSweepArea Λ u c₀ c₁ a ≤ parallelSweepArea Λ u c₀ c₁ b :=
      ENNReal.toReal_mono hfin_b hvol_le
    refine ⟨sub_nonneg.mpr harea_le, ?_⟩
    have hdiff_sub :
        parallelSweepSet Λ u c₀ c₁ b \ parallelSweepSet Λ u c₀ c₁ a ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩
            {x | c₀ + a * (c₁ - c₀) ≤ inner ℝ x u ∧
              inner ℝ x u ≤ c₀ + b * (c₁ - c₀)} := by
      intro x ⟨⟨hxΛ, _, hxb⟩, hna⟩
      refine ⟨hsubR hxΛ, ?_, hxb⟩
      by_contra hlt
      push Not at hlt
      apply hna
      refine ⟨hxΛ, ?_, hlt.le⟩
      have hmul : a * (c₁ - c₀) ≤ b * (c₁ - c₀) :=
        mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr hc)
      by_contra hlt₀
      push Not at hlt₀
      exact hna ⟨hxΛ, by linarith, by linarith⟩
    have hy_le : c₀ + a * (c₁ - c₀) ≤ c₀ + b * (c₁ - c₀) := by
      nlinarith [sub_nonneg.mpr hc]
    have hstrip := volume_closedBall_inter_strip_le hu hR.le hy_le
    have hdiff_vol :
        (volume (parallelSweepSet Λ u c₀ c₁ b \ parallelSweepSet Λ u c₀ c₁ a)).toReal ≤
          2 * R * ((c₀ + b * (c₁ - c₀)) - (c₀ + a * (c₁ - c₀))) := by
      have hmeas :
          volume (parallelSweepSet Λ u c₀ c₁ b \ parallelSweepSet Λ u c₀ c₁ a) ≤
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩
              {x | c₀ + a * (c₁ - c₀) ≤ inner ℝ x u ∧
                inner ℝ x u ≤ c₀ + b * (c₁ - c₀)}) :=
        measure_mono hdiff_sub
      have hfin_strip :
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩
            {x | c₀ + a * (c₁ - c₀) ≤ inner ℝ x u ∧
              inner ℝ x u ≤ c₀ + b * (c₁ - c₀)}) ≠ ⊤ :=
        ((measure_mono Set.inter_subset_left).trans_lt
          (ProperSpace.isCompact_closedBall 0 R).measure_lt_top).ne
      exact (ENNReal.toReal_mono hfin_strip hmeas).trans hstrip
    have hdiff_eq :
        parallelSweepArea Λ u c₀ c₁ b - parallelSweepArea Λ u c₀ c₁ a =
          (volume (parallelSweepSet Λ u c₀ c₁ b \ parallelSweepSet Λ u c₀ c₁ a)).toReal := by
      rw [parallelSweepArea, parallelSweepArea,
        measure_sdiff hsub_ab (measurableSet_parallelSweepSet Λ u c₀ c₁ a).nullMeasurableSet hfin_a,
        ENNReal.toReal_sub_of_le hvol_le hfin_b]
    rw [hdiff_eq]
    calc
      (volume (parallelSweepSet Λ u c₀ c₁ b \ parallelSweepSet Λ u c₀ c₁ a)).toReal
        ≤ 2 * R * ((c₀ + b * (c₁ - c₀)) - (c₀ + a * (c₁ - c₀))) := hdiff_vol
      _ = 2 * R * (c₁ - c₀) * (b - a) := by ring
  intro t₁ t₂
  rcases le_total t₁ t₂ with h12 | h21
  · obtain ⟨h0, h1⟩ := hmono_bound h12
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact h1
  · obtain ⟨h0, h1⟩ := hmono_bound h21
    rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21)]
    exact h1

/-- Continuity of `t ↦ parallelSweepArea Λ u c₀ c₁ t` on `[0, 1]`. -/
theorem continuousOn_parallelSweepArea (Λ : PlaneFigure) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {c₀ c₁ : ℝ} (hc : c₀ ≤ c₁) :
    ContinuousOn (parallelSweepArea Λ u c₀ c₁) (Set.Icc 0 1) := by
  obtain ⟨L, hL, hlip⟩ := lipschitz_parallelSweepArea Λ hu hc
  rw [Metric.continuousOn_iff]
  intro t _ ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun s _ hst => ?_⟩
  rw [Real.dist_eq] at hst ⊢
  calc
    |parallelSweepArea Λ u c₀ c₁ s - parallelSweepArea Λ u c₀ c₁ t|
      ≤ L * |s - t| := hlip t s
    _ < (L + 1) * (ε / (L + 1)) := by
      have hst_nonneg : 0 ≤ |s - t| := abs_nonneg _
      nlinarith
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Existence of a parallel area-bisecting line for any bounded measurable planar figure of
positive area in any given normal direction `u`. -/
theorem exists_parallel_area_bisector (Λ : PlaneFigure) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {c₀ c₁ : ℝ} (hc : c₀ < c₁)
    (hsub : ∀ x ∈ Λ.carrier, inner ℝ x u ∈ Set.Icc c₀ c₁) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      parallelSweepArea Λ u c₀ c₁ t₀ = (1 / 2) * (MeasureTheory.volume Λ.carrier).toReal := by
  let S := (MeasureTheory.volume Λ.carrier).toReal
  have hS : 0 < S := Λ.pos_area
  have h0 : parallelSweepArea Λ u c₀ c₁ 0 = 0 := parallelSweepArea_zero Λ hu c₀ c₁
  have h1 : parallelSweepArea Λ u c₀ c₁ 1 = S := parallelSweepArea_one Λ u hsub
  have hmem : (1 / 2) * S ∈
      Set.Icc (parallelSweepArea Λ u c₀ c₁ 0) (parallelSweepArea Λ u c₀ c₁ 1) := by
    rw [h0, h1]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
    intermediate_value_Icc zero_le_one (continuousOn_parallelSweepArea Λ hu hc.le) hmem
  refine ⟨t₀, ⟨?_, ?_⟩, ht₀_eq⟩
  · refine lt_of_le_of_ne ht₀_mem.1 ?_
    intro hzero
    rw [← hzero, h0] at ht₀_eq
    linarith
  · refine lt_of_le_of_ne ht₀_mem.2 ?_
    intro hone
    rw [hone, h1] at ht₀_eq
    linarith

/-- Given any unit line direction `v` in the plane and an interval `[c₀, c₁]` enclosing the
orthogonal projections of `Λ`, there exists a line parallel to `v` that bisects the area of `Λ`. -/
theorem exists_direction_area_bisector (Λ : PlaneFigure) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ = 1) {c₀ c₁ : ℝ} (hc : c₀ < c₁)
    (hsub : ∀ x ∈ Λ.carrier, inner ℝ x (orthoVec v) ∈ Set.Icc c₀ c₁) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      inner ℝ (orthoVec v) v = 0 ∧
      parallelSweepArea Λ (orthoVec v) c₀ c₁ t₀ =
        (1 / 2) * (MeasureTheory.volume Λ.carrier).toReal := by
  obtain ⟨t₀, ht₀, heq⟩ := exists_parallel_area_bisector Λ (norm_orthoVec hv) hc hsub
  exact ⟨t₀, ht₀, inner_orthoVec_self v, heq⟩

/-- A non-degenerate axis-aligned rectangle `[x₀, x₁] × [y₀, y₁]` as a `PlaneFigure`. -/
@[expose] def PlaneFigure.rectangle (x₀ x₁ y₀ y₁ : ℝ) (hx : x₀ < x₁) (hy : y₀ < y₁) :
    PlaneFigure where
  carrier := (fun x : EuclideanSpace ℝ (Fin 2) => WithLp.ofLp x) ⁻¹' Set.Icc ![x₀, y₀] ![x₁, y₁]
  measurableSet := measurableSet_Icc.preimage (PiLp.continuous_ofLp 2 _).measurable
  bounded := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨|x₀| + |x₁| + |y₀| + |y₁|, fun x hxB => ?_⟩
    rw [Set.mem_preimage, Set.mem_Icc] at hxB
    have hx0 : |x 0| ≤ |x₀| + |x₁| := by
      have hlo : x₀ ≤ x 0 := by simpa using hxB.1 0
      have hhi : x 0 ≤ x₁ := by simpa using hxB.2 0
      rw [abs_le]
      constructor <;>
        linarith [neg_abs_le x₀, le_abs_self x₁, abs_nonneg x₀, abs_nonneg x₁]
    have hx1 : |x 1| ≤ |y₀| + |y₁| := by
      have hlo : y₀ ≤ x 1 := by simpa using hxB.1 1
      have hhi : x 1 ≤ y₁ := by simpa using hxB.2 1
      rw [abs_le]
      constructor <;>
        linarith [neg_abs_le y₀, le_abs_self y₁, abs_nonneg y₀, abs_nonneg y₁]
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (|x₀| + |x₁| + |y₀| + |y₁|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs]
      nlinarith [abs_nonneg x₀, abs_nonneg x₁, abs_nonneg y₀, abs_nonneg y₁,
        abs_nonneg (x 0), abs_nonneg (x 1)]
    nlinarith [norm_nonneg x, abs_nonneg x₀, abs_nonneg x₁, abs_nonneg y₀, abs_nonneg y₁]
  pos_area := by
    have hmp := PiLp.volume_preserving_ofLp (Fin 2)
    rw [hmp.measure_preimage measurableSet_Icc.nullMeasurableSet]
    simp only [Real.volume_Icc_pi, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hx.le), ENNReal.toReal_ofReal (by positivity)]
    exact mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)

theorem PlaneFigure.rectangle_area (x₀ x₁ y₀ y₁ : ℝ) (hx : x₀ < x₁) (hy : y₀ < y₁) :
    (PlaneFigure.rectangle x₀ x₁ y₀ y₁ hx hy).area = (x₁ - x₀) * (y₁ - y₀) := by
  simp only [PlaneFigure.area, PlaneFigure.rectangle]
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp only [Real.volume_Icc_pi, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hx.le), ENNReal.toReal_ofReal (by positivity)]

/-- The unit square `[0, 1] × [0, 1]` as a concrete `PlaneFigure` of area `1`. -/
@[expose] def PlaneFigure.unitSquare : PlaneFigure :=
  PlaneFigure.rectangle 0 1 0 1 zero_lt_one zero_lt_one

theorem PlaneFigure.unitSquare_area : PlaneFigure.unitSquare.area = 1 := by
  rw [PlaneFigure.unitSquare, PlaneFigure.rectangle_area]
  norm_num

/-- Membership characterization of the unit square `[0, 1] × [0, 1]`. -/
theorem PlaneFigure.mem_unitSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ PlaneFigure.unitSquare.carrier ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  simp only [PlaneFigure.unitSquare, PlaneFigure.rectangle, Set.mem_preimage, Set.mem_Icc]
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨by simpa using hlo 0, by simpa using hhi 0, by simpa using hlo 1,
      by simpa using hhi 1⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simpa

/-! ### Hypothesis-Free Two-Half Area Bisection -/

/-- The intersection of a bounded measurable planar figure with any line has zero
2-dimensional Lebesgue measure. -/
theorem volume_inter_hyperplane_eq_zero (Λ : PlaneFigure) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (c : ℝ) :
    MeasureTheory.volume (Λ.carrier ∩ {x | inner ℝ x u = c}) = 0 := by
  have heq : Λ.carrier ∩ {x | inner ℝ x u = c} = parallelSweepSet Λ u c c 0 := by
    ext x
    simp only [parallelSweepSet, Set.mem_inter_iff, Set.mem_ofPred_eq, sub_self, mul_zero,
      add_zero]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, h.ge, h.le⟩
    · rintro ⟨hx, h1, h2⟩
      exact ⟨hx, le_antisymm h2 h1⟩
  have hzero : (volume (parallelSweepSet Λ u c c 0)).toReal = 0 :=
    parallelSweepArea_zero Λ hu c c
  have hfin : volume (parallelSweepSet Λ u c c 0) ≠ ⊤ :=
    ne_top_of_le_ne_top Λ.volume_ne_top (measure_mono Set.inter_subset_left)
  rw [heq]
  exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right hfin

/-- Every bounded measurable planar figure admits a strict enclosing interval `[c₀, c₁]` for its
orthogonal projections along any unit vector `u`. -/
theorem exists_enclosing_interval (Λ : PlaneFigure) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) :
    ∃ c₀ c₁ : ℝ, c₀ < c₁ ∧ ∀ x ∈ Λ.carrier, inner ℝ x u ∈ Set.Icc c₀ c₁ := by
  obtain ⟨R, hR, hsubR⟩ := Λ.bounded.subset_closedBall_lt 0 (0 : EuclideanSpace ℝ (Fin 2))
  refine ⟨-R, R, by linarith, fun x hx => ?_⟩
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hsubR hx
  have habs : |inner ℝ x u| ≤ R := by
    calc
      |inner ℝ x u| ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
      _ = ‖x‖ := by rw [hu, mul_one]
      _ ≤ R := hxR
  exact abs_le.mp habs

/-- For any bounded measurable planar figure `Λ` of positive area and any unit normal `u`, there
exists a line `⟪x, u⟫ = c` dividing `Λ` into two closed half-plane pieces each of area
`(1 / 2) * Λ.area`. -/
theorem exists_parallel_area_bisector_halves (Λ : PlaneFigure) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) :
    ∃ c : ℝ,
      (MeasureTheory.volume (Λ.carrier ∩ {x | inner ℝ x u ≤ c})).toReal = (1 / 2) * Λ.area ∧
      (MeasureTheory.volume (Λ.carrier ∩ {x | c ≤ inner ℝ x u})).toReal = (1 / 2) * Λ.area := by
  obtain ⟨c₀, c₁, hc, hsub⟩ := exists_enclosing_interval Λ hu
  obtain ⟨t₀, _, ht₀⟩ := exists_parallel_area_bisector Λ hu hc hsub
  let c := c₀ + t₀ * (c₁ - c₀)
  let H₁ := Λ.carrier ∩ {x | inner ℝ x u ≤ c}
  let H₂ := Λ.carrier ∩ {x | c ≤ inner ℝ x u}
  have hH₁_eq : H₁ = parallelSweepSet Λ u c₀ c₁ t₀ := by
    ext x
    simp only [H₁, parallelSweepSet, c, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hle⟩
      exact ⟨hx, (hsub x hx).1, hle⟩
    · rintro ⟨hx, _, hle⟩
      exact ⟨hx, hle⟩
  have hH₁_area : (volume H₁).toReal = (1 / 2) * Λ.area := by
    rw [hH₁_eq]
    exact ht₀
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) => inner ℝ x u :=
    continuous_id.inner continuous_const
  have hH₂_meas : MeasurableSet H₂ :=
    Λ.measurableSet.inter (isClosed_le continuous_const hcont).measurableSet
  have hunion : H₁ ∪ H₂ = Λ.carrier := by
    ext x
    simp only [H₁, H₂, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases le_total (inner ℝ x u) c with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hinter : H₁ ∩ H₂ = Λ.carrier ∩ {x | inner ℝ x u = c} := by
    ext x
    simp only [H₁, H₂, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩
      exact ⟨hx, le_antisymm h1 h2⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨hx, h.le⟩, ⟨hx, h.ge⟩⟩
  have hadd : volume Λ.carrier = volume H₁ + volume H₂ := by
    have h := measure_union_add_inter H₁ hH₂_meas (μ := volume)
    rw [hunion, hinter, volume_inter_hyperplane_eq_zero Λ hu c, add_zero] at h
    exact h
  have hH₁_fin : volume H₁ ≠ ⊤ :=
    ne_top_of_le_ne_top Λ.volume_ne_top (measure_mono Set.inter_subset_left)
  have hH₂_fin : volume H₂ ≠ ⊤ :=
    ne_top_of_le_ne_top Λ.volume_ne_top (measure_mono Set.inter_subset_left)
  have hsum : Λ.area = (volume H₁).toReal + (volume H₂).toReal := by
    rw [PlaneFigure.area_def, hadd, ENNReal.toReal_add hH₁_fin hH₂_fin]
  refine ⟨c, hH₁_area, ?_⟩
  linarith

/-- For any bounded measurable planar figure `Λ` of positive area and any nonzero direction `v`,
there exists a line parallel to `v` (with unit normal `u ⊥ v`) dividing `Λ` into two closed
half-plane pieces each of area `(1 / 2) * Λ.area`. -/
theorem exists_direction_area_bisector_halves (Λ : PlaneFigure) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) :
    ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ inner ℝ u v = 0 ∧
      ∃ c : ℝ,
        (MeasureTheory.volume (Λ.carrier ∩ {x | inner ℝ x u ≤ c})).toReal = (1 / 2) * Λ.area ∧
        (MeasureTheory.volume (Λ.carrier ∩ {x | c ≤ inner ℝ x u})).toReal = (1 / 2) * Λ.area := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let v₀ : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
  have hv₀ : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  let u := orthoVec v₀
  have hu : ‖u‖ = 1 := norm_orthoVec hv₀
  have horth : inner ℝ u v = 0 := by
    have hv_eq : v = ‖v‖ • v₀ := by
      simp [v₀, smul_smul, mul_inv_cancel₀ hv_pos.ne']
    rw [hv_eq, inner_smul_right, inner_orthoVec_self, mul_zero]
  exact ⟨u, hu, horth, exists_parallel_area_bisector_halves Λ hu⟩

/-- Non-vacuity witness: the unit square `[0, 1] × [0, 1]` admits a two-half area bisector
parallel to any nonzero direction `v`, with each half having Lebesgue area `1 / 2`. -/
theorem unitSquare_exists_direction_area_bisector_halves {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) :
    ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ inner ℝ u v = 0 ∧
      ∃ c : ℝ,
        (MeasureTheory.volume
          (PlaneFigure.unitSquare.carrier ∩ {x | inner ℝ x u ≤ c})).toReal = 1 / 2 ∧
        (MeasureTheory.volume
          (PlaneFigure.unitSquare.carrier ∩ {x | c ≤ inner ℝ x u})).toReal = 1 / 2 := by
  have h := exists_direction_area_bisector_halves PlaneFigure.unitSquare hv
  rwa [PlaneFigure.unitSquare_area, mul_one] at h

end Papers.arxiv_2211_11139
