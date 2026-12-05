module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magdalena Nowak, "Pointwise attractors
   which are not strict", arXiv:2206.03244, https://arxiv.org/abs/2206.03244. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03244.ComplexSphereExamples

import Mathlib.Analysis.Complex.Tietze

/-!
# Example 4.7: Pointwise, Non-Strict Attractors on `ℂ`, `OnePoint ℂ`, and `S²`

This module completes Example 4.7 of Magdalena Nowak,
*Pointwise attractors which are not strict* (`arXiv:2206.03244v1`):

1. **Compactly supported ALR-maps on `ℂ` and extensions to `OnePoint ℂ`**:
   - `complexCompactALR`: modifies `complexRadialPullALR A` outside `Metric.closedBall c (R + 1)`
     so that it maps all of `ℂ` into `Metric.closedBall c (R + 1)` and equals `apexOfCompacts A`
     outside `Metric.closedBall c (R + 2)` while preserving `fixedPoints = A` and `IsALRMap`.
   - `onePointComplexALR`: continuous extension of `complexCompactALR A` to `OnePoint ℂ` sending
     `∞ ↦ apexOfCompacts A`, with `fixedPoints = ((↑) : ℂ → OnePoint ℂ) '' A` and `IsALRMap`.
2. **General retract-union theorems on `ℂ`, `OnePoint ℂ`, and `S²`**:
   - `exists_ifs_complex_retract_union`, `exists_ifs_onePointComplex_retract_union`, and
     `exists_ifs_sphere2_retract_union` via Theorem 4.2 (`exists_ifs_of_retract_union`) and
     stereographic projection `onePointComplexHomeoUnitSphere`.
3. **Explicit instantiation for finite unions of singletons, curves, and topological squares**:
   - `PlanarPiece` packages a singleton `{p}`, a closed curve `Icc (0 : ℝ) 1 ≃ₜ K`, or a
     topological unit square `(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ≃ₜ K` in `ℂ`.
   - Tietze extension (`ContinuousMap.exists_restrict_eq`) constructs continuous retractions of `ℂ`
     onto each piece (`PlanarPiece.exists_retraction`), and transported affine contractions show
     each piece is a pointwise attractor (`PlanarPiece.exists_pointwiseAttractor`), yielding
     `exists_ifs_complex_onePoint_sphere2_planar_union` across `ℂ`, `OnePoint ℂ`, and `S²`.

## Main declarations

- `Papers.arxiv_2206_03244.complexCompactALR`,
  `Papers.arxiv_2206_03244.fixedPoints_complexCompactALR`,
  `Papers.arxiv_2206_03244.isALRMap_complexCompactALR`
- `Papers.arxiv_2206_03244.onePointComplexALR`,
  `Papers.arxiv_2206_03244.fixedPoints_onePointComplexALR`,
  `Papers.arxiv_2206_03244.isALRMap_onePointComplexALR`
- `Papers.arxiv_2206_03244.exists_ifs_complex_retract_union`,
  `Papers.arxiv_2206_03244.exists_ifs_onePointComplex_retract_union`,
  `Papers.arxiv_2206_03244.exists_ifs_sphere2_retract_union`
- `Papers.arxiv_2206_03244.PlanarPiece`,
  `Papers.arxiv_2206_03244.exists_ifs_complex_onePoint_sphere2_planar_union`

## Source correspondence

- `arXiv:2206.03244v1`, Section 4, Example 4.7:
  `complexCompactALR`, `onePointComplexALR`, `exists_ifs_complex_retract_union`,
  `exists_ifs_onePointComplex_retract_union`, `exists_ifs_sphere2_retract_union`, `PlanarPiece`,
  `exists_ifs_complex_onePoint_sphere2_planar_union`.
-/

public section

open Filter Function Metric Set Topology TopologicalSpace
open scoped NNReal OnePoint Topology

namespace Papers.arxiv_2206_03244

section CompactAndSphereALR

private noncomputable def complexBallRadius (c : ℂ) (K : Set ℂ) (hK : IsCompact K) : ℝ :=
  max 1 (Classical.choose (hK.isBounded.subset_closedBall c))

private lemma one_le_complexBallRadius (c : ℂ) (K : Set ℂ) (hK : IsCompact K) :
    1 ≤ complexBallRadius c K hK :=
  le_max_left 1 _

private lemma subset_closedBall_complexBallRadius (c : ℂ) (K : Set ℂ) (hK : IsCompact K) :
    K ⊆ Metric.closedBall c (complexBallRadius c K hK) :=
  (Classical.choose_spec (hK.isBounded.subset_closedBall c)).trans
    (Metric.closedBall_subset_closedBall (le_max_right 1 _))

private noncomputable def complexBallRetract (c : ℂ) (R : ℝ) : C(ℂ, ℂ) where
  toFun z := c + (min 1 (R / max 1 ‖z - c‖)) • (z - c)
  continuous_toFun := by
    have hden : ∀ z : ℂ, max 1 ‖z - c‖ ≠ 0 := fun z ↦
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne'
    fun_prop (disch := assumption)

private lemma complexBallRetract_eq_self {c : ℂ} {R : ℝ} (hR : 1 ≤ R)
    {z : ℂ} (hz : z ∈ Metric.closedBall c R) :
    complexBallRetract c R z = z := by
  dsimp only [complexBallRetract, ContinuousMap.coe_mk]
  rw [mem_closedBall, dist_eq_norm] at hz
  have hmax_pos : 0 < max 1 ‖z - c‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hle : 1 ≤ R / max 1 ‖z - c‖ := (le_div_iff₀ hmax_pos).mpr (by simpa using max_le hR hz)
  rw [min_eq_left hle, one_smul, add_sub_cancel]

private lemma complexBallRetract_mem {c : ℂ} {R : ℝ} (hR : 1 ≤ R) (z : ℂ) :
    complexBallRetract c R z ∈ Metric.closedBall c R := by
  dsimp only [complexBallRetract, ContinuousMap.coe_mk]
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
  have hmax_pos : 0 < max 1 ‖z - c‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hmin_nn : 0 ≤ min 1 (R / max 1 ‖z - c‖) :=
    le_min zero_le_one (div_nonneg (by linarith) hmax_pos.le)
  rw [Real.norm_of_nonneg hmin_nn]
  rcases le_or_gt ‖z - c‖ 1 with h1 | h1
  · calc min 1 (R / max 1 ‖z - c‖) * ‖z - c‖
        ≤ 1 * 1 := mul_le_mul (min_le_left 1 _) h1 (norm_nonneg _) zero_le_one
      _ ≤ R := by linarith
  · have hmax : max 1 ‖z - c‖ = ‖z - c‖ := max_eq_right h1.le
    rw [hmax]
    calc min 1 (R / ‖z - c‖) * ‖z - c‖
        ≤ (R / ‖z - c‖) * ‖z - c‖ := mul_le_mul_of_nonneg_right (min_le_right 1 _) (norm_nonneg _)
      _ = R := div_mul_cancel₀ _ (by linarith)

private noncomputable def complexCompactClamp (R : ℝ) : C(ℂ, ℂ) where
  toFun z := (max (0 : ℝ) (min 1 (R + 1 - ‖z‖))) • complexBallRetract 0 R z
  continuous_toFun := by fun_prop

private lemma complexCompactClamp_eq_self {R : ℝ} (hR : 1 ≤ R)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    complexCompactClamp R z = z := by
  have hz' := hz
  rw [mem_closedBall, dist_zero_right] at hz'
  dsimp only [complexCompactClamp, ContinuousMap.coe_mk]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_smul,
    complexBallRetract_eq_self hR hz]

private lemma complexCompactClamp_eq_zero {R : ℝ}
    {z : ℂ} (hz : z ∉ Metric.closedBall (0 : ℂ) (R + 1)) :
    complexCompactClamp R z = 0 := by
  rw [mem_closedBall, dist_zero_right, not_le] at hz
  dsimp only [complexCompactClamp, ContinuousMap.coe_mk]
  rw [min_eq_right (by linarith), max_eq_left (by linarith), zero_smul]

private lemma complexCompactClamp_mem {R : ℝ} (hR : 1 ≤ R) (z : ℂ) :
    complexCompactClamp R z ∈ Metric.closedBall (0 : ℂ) R := by
  have hb := complexBallRetract_mem (c := (0 : ℂ)) hR z
  rw [mem_closedBall, dist_zero_right] at hb ⊢
  dsimp only [complexCompactClamp, ContinuousMap.coe_mk]
  rw [norm_smul, Real.norm_of_nonneg (le_max_left 0 _)]
  have ht1 : max (0 : ℝ) (min 1 (R + 1 - ‖z‖)) ≤ 1 := max_le zero_le_one (min_le_left 1 _)
  calc max (0 : ℝ) (min 1 (R + 1 - ‖z‖)) * ‖complexBallRetract 0 R z‖
      ≤ 1 * R := mul_le_mul ht1 hb (norm_nonneg _) zero_le_one
    _ = R := one_mul R

/-- Compactly supported ALR-map on `ℂ` agreeing with `complexRadialPullALR A` on
`Metric.closedBall (a₀ + 1 / 8) (R + 1)` and equal to `a₀ := apexOfCompacts A` outside
`Metric.closedBall (a₀ + 1 / 8) (R + 2)`. -/
noncomputable def complexCompactALR (A : NonemptyCompacts ℂ) : C(ℂ, ℂ) where
  toFun z :=
    let a₀ := apexOfCompacts A
    let c := a₀ + (1 / 8 : ℂ)
    let R := complexBallRadius c (A : Set ℂ) A.isCompact
    let t := max (0 : ℝ) (min 1 (‖z - c‖ - (R + 1)))
    (1 - t) • complexRadialPullALR A (complexBallRetract c (R + 1) z) + t • a₀
  continuous_toFun := by fun_prop

private lemma complexCompactALR_eq_of_mem_closedBall (A : NonemptyCompacts ℂ) {z : ℂ}
    (hz : z ∈ Metric.closedBall (apexOfCompacts A + (1 / 8 : ℂ))
      (complexBallRadius (apexOfCompacts A + (1 / 8 : ℂ)) (A : Set ℂ) A.isCompact + 1)) :
    complexCompactALR A z = complexRadialPullALR A z := by
  set a₀ := apexOfCompacts A
  set c := a₀ + (1 / 8 : ℂ)
  set R := complexBallRadius c (A : Set ℂ) A.isCompact
  have hR1 : 1 ≤ R + 1 := by linarith [one_le_complexBallRadius c (A : Set ℂ) A.isCompact]
  have hzn : ‖z - c‖ - (R + 1) ≤ 0 := by
    rw [mem_closedBall, dist_eq_norm] at hz; linarith
  dsimp only [complexCompactALR, ContinuousMap.coe_mk]
  rw [min_eq_right (hzn.trans zero_le_one), max_eq_left hzn, sub_zero, one_smul, zero_smul,
    add_zero, complexBallRetract_eq_self hR1 hz]

private lemma complexCompactALR_eq_apex_of_ge (A : NonemptyCompacts ℂ) {z : ℂ}
    (hz : complexBallRadius (apexOfCompacts A + (1 / 8 : ℂ)) (A : Set ℂ) A.isCompact + 2 ≤
      ‖z - (apexOfCompacts A + (1 / 8 : ℂ))‖) :
    complexCompactALR A z = apexOfCompacts A := by
  set a₀ := apexOfCompacts A
  set c := a₀ + (1 / 8 : ℂ)
  set R := complexBallRadius c (A : Set ℂ) A.isCompact
  dsimp only [complexCompactALR, ContinuousMap.coe_mk]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one, sub_self, zero_smul, zero_add, one_smul]

private lemma complexCompactALR_mapsTo_closedBall (A : NonemptyCompacts ℂ) (z : ℂ) :
    complexCompactALR A z ∈ Metric.closedBall (apexOfCompacts A + (1 / 8 : ℂ))
      (complexBallRadius (apexOfCompacts A + (1 / 8 : ℂ)) (A : Set ℂ) A.isCompact + 1) := by
  set a₀ := apexOfCompacts A
  set c := a₀ + (1 / 8 : ℂ)
  set R := complexBallRadius c (A : Set ℂ) A.isCompact
  have hR : 1 ≤ R := one_le_complexBallRadius c (A : Set ℂ) A.isCompact
  set w := complexBallRetract c (R + 1) z
  have hw_ball : w ∈ Metric.closedBall c (R + 1) := complexBallRetract_mem (by linarith) z
  rw [mem_closedBall, dist_eq_norm] at hw_ball
  have hφw_le : ‖complexRadialPullALR A w - c‖ ≤ R + 1 :=
    (complexRadialPullALR_norm_sub_le A w).trans (max_le (by linarith) hw_ball)
  set t := max (0 : ℝ) (min 1 (‖z - c‖ - (R + 1)))
  have ht_nn : 0 ≤ t := le_max_left 0 _
  have ht_le1 : t ≤ 1 := max_le zero_le_one (min_le_left 1 _)
  have ha₀_le : ‖a₀ - c‖ ≤ R + 1 := by dsimp only [c]; norm_num; linarith
  rw [mem_closedBall, dist_eq_norm]
  dsimp only [complexCompactALR, ContinuousMap.coe_mk]
  have hdiff : ((1 - t) • complexRadialPullALR A w + t • a₀) - c =
      (1 - t) • (complexRadialPullALR A w - c) + t • (a₀ - c) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, sub_add_cancel, one_smul]
  rw [hdiff]
  calc ‖(1 - t) • (complexRadialPullALR A w - c) + t • (a₀ - c)‖
      ≤ ‖(1 - t) • (complexRadialPullALR A w - c)‖ + ‖t • (a₀ - c)‖ := norm_add_le _ _
    _ = (1 - t) * ‖complexRadialPullALR A w - c‖ + t * ‖a₀ - c‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht_nn]
    _ ≤ (1 - t) * (R + 1) + t * (R + 1) := by nlinarith
    _ = R + 1 := by ring

/-- The fixed-point set of `complexCompactALR A` is `(A : Set ℂ)`. -/
theorem fixedPoints_complexCompactALR (A : NonemptyCompacts ℂ) :
    fixedPoints (⇑(complexCompactALR A)) = (A : Set ℂ) := by
  set a₀ := apexOfCompacts A
  set c := a₀ + (1 / 8 : ℂ)
  set R := complexBallRadius c (A : Set ℂ) A.isCompact
  ext z
  simp only [mem_fixedPoints_iff]
  constructor
  · intro hz
    have hz_ball : z ∈ Metric.closedBall c (R + 1) := by
      rw [← hz]; exact complexCompactALR_mapsTo_closedBall A z
    rw [complexCompactALR_eq_of_mem_closedBall A hz_ball] at hz
    rw [← mem_fixedPoints_iff, fixedPoints_complexRadialPullALR] at hz
    exact hz
  · intro hzA
    have hz_ball : z ∈ Metric.closedBall c (R + 1) :=
      Metric.closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one)
        (subset_closedBall_complexBallRadius c (A : Set ℂ) A.isCompact hzA)
    rw [complexCompactALR_eq_of_mem_closedBall A hz_ball]
    rw [← mem_fixedPoints_iff, fixedPoints_complexRadialPullALR]
    exact hzA

/-- `complexCompactALR A` is an ALR-map on `ℂ`. -/
theorem isALRMap_complexCompactALR (A : NonemptyCompacts ℂ) :
    IsALRMap (⇑(complexCompactALR A)) := by
  set φc := complexCompactALR A
  set φ := complexRadialPullALR A
  set a₀ := apexOfCompacts A
  set c := a₀ + (1 / 8 : ℂ)
  set R := complexBallRadius c (A : Set ℂ) A.isCompact
  have halr := isALRMap_complexRadialPullALR A
  have hstep_ball : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.closedBall c (R + 1) →
      (⇑φc)^[n] w = (⇑φ)^[n] w := by
    intro n
    induction n with
    | zero => intro w _; rfl
    | succ n ih =>
      intro w hw
      have hmem : (⇑φc)^[n] w ∈ Metric.closedBall c (R + 1) := by
        rcases n with _ | n
        · exact hw
        · rw [iterate_succ_apply']; exact complexCompactALR_mapsTo_closedBall A _
      rw [iterate_succ_apply', complexCompactALR_eq_of_mem_closedBall A hmem, ih w hw,
        iterate_succ_apply']
  refine ⟨⟨φc.continuous, fun z ↦ ?_⟩, ?_⟩
  · obtain ⟨g, hg_fix, hg_tend⟩ := halr.isAttractingMap.2 (φc z)
    refine ⟨g, ?_, ?_⟩
    · rw [fixedPoints_complexCompactALR]
      rwa [fixedPoints_complexRadialPullALR] at hg_fix
    · rw [← tendsto_add_atTop_iff_nat 1]
      have heq : (fun n ↦ (⇑φc)^[n + 1] z) = fun n ↦ (⇑φ)^[n] (φc z) := by
        ext1 n; rw [iterate_succ_apply]
        exact hstep_ball n (φc z) (complexCompactALR_mapsTo_closedBall A z)
      rw [heq]; exact hg_tend
  · obtain ⟨rep, x_seq, hrep_fix, hx_tend, hx0_nfix, hx_step⟩ := halr.hasLocalRepellor
    have hrep_A : rep ∈ (A : Set ℂ) := by rwa [← fixedPoints_complexRadialPullALR]
    have hopen : Metric.ball c (R + 1) ∈ 𝓝 rep := by
      have hrep_R : rep ∈ Metric.closedBall c R :=
        subset_closedBall_complexBallRadius c (A : Set ℂ) A.isCompact hrep_A
      rw [mem_closedBall, dist_eq_norm] at hrep_R
      exact isOpen_ball.mem_nhds (mem_ball.mpr (by
        rw [dist_eq_norm]
        exact lt_of_le_of_lt hrep_R (lt_add_of_pos_right R zero_lt_one)))
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hx_tend.eventually hopen)
    refine ⟨rep, fun n ↦ x_seq (n + K), ?_, ?_, ?_, ?_⟩
    · rw [fixedPoints_complexCompactALR]; exact hrep_A
    · exact hx_tend.comp (tendsto_add_atTop_nat K)
    · intro hfix
      rw [fixedPoints_complexCompactALR] at hfix
      have h0 : x_seq 0 ∈ fixedPoints (⇑φ) := by
        have hK_fix : x_seq K ∈ fixedPoints (⇑φ) := by
          rw [fixedPoints_complexRadialPullALR]
          simpa using hfix
        have hiter : ∀ m : ℕ, (⇑φ)^[m] (x_seq m) = x_seq 0 := fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ihm => rw [iterate_succ_apply, hx_step m, ihm]
        rw [← hiter K, (Function.IsFixedPt.iterate hK_fix K).eq]
        exact hK_fix
      exact hx0_nfix h0
    · intro n; dsimp only
      have hmem : x_seq (n + 1 + K) ∈ Metric.closedBall c (R + 1) :=
        Metric.ball_subset_closedBall (hK (n + 1 + K) (by omega))
      rw [complexCompactALR_eq_of_mem_closedBall A hmem, Nat.succ_add]
      exact hx_step (n + K)

/-- Continuous extension of `complexCompactALR A` to `OnePoint ℂ` mapping `∞ ↦ apexOfCompacts A`. -/
noncomputable def onePointComplexALR (A : NonemptyCompacts ℂ) : C(OnePoint ℂ, OnePoint ℂ) :=
  onePointExtendOfConstOutsideCompact (complexCompactALR A)
    (isCompact_closedBall (apexOfCompacts A + (1 / 8 : ℂ))
      (complexBallRadius (apexOfCompacts A + (1 / 8 : ℂ)) (A : Set ℂ) A.isCompact + 2))
    (apexOfCompacts A)
    fun z hz ↦ complexCompactALR_eq_apex_of_ge A (by
      rw [mem_closedBall, dist_eq_norm, not_le] at hz; exact hz.le)

/-- The fixed-point set of `onePointComplexALR A` is `((↑) : ℂ → OnePoint ℂ) '' (A : Set ℂ)`. -/
theorem fixedPoints_onePointComplexALR (A : NonemptyCompacts ℂ) :
    fixedPoints (⇑(onePointComplexALR A)) = ((↑) : ℂ → OnePoint ℂ) '' (A : Set ℂ) := by
  ext p
  simp only [mem_fixedPoints_iff, mem_image]
  cases p with
  | infty =>
    simp only [onePointComplexALR, onePointExtendOfConstOutsideCompact_infty,
      OnePoint.coe_ne_infty, and_false, exists_false]
  | coe z =>
    simp only [onePointComplexALR, onePointExtendOfConstOutsideCompact_coe,
      OnePoint.coe_injective.eq_iff, exists_eq_right]
    rw [← mem_fixedPoints_iff, fixedPoints_complexCompactALR]

/-- `onePointComplexALR A` is an ALR-map on `OnePoint ℂ`. -/
theorem isALRMap_onePointComplexALR (A : NonemptyCompacts ℂ) :
    IsALRMap (⇑(onePointComplexALR A)) := by
  set φ_hat := onePointComplexALR A
  set φc := complexCompactALR A
  have halr := isALRMap_complexCompactALR A
  have hiter_coe : ∀ (n : ℕ) (z : ℂ),
      (⇑φ_hat)^[n] (z : OnePoint ℂ) = (((⇑φc)^[n] z : ℂ) : OnePoint ℂ) := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [iterate_succ_apply', ih z, iterate_succ_apply']
      rfl
  refine ⟨⟨φ_hat.continuous, fun p ↦ ?_⟩, ?_⟩
  · cases p with
    | infty =>
      obtain ⟨g, hg_fix, hg_tend⟩ := halr.isAttractingMap.2 (apexOfCompacts A)
      refine ⟨(g : OnePoint ℂ), ?_, ?_⟩
      · rw [fixedPoints_onePointComplexALR]
        rw [fixedPoints_complexCompactALR] at hg_fix
        exact ⟨g, hg_fix, rfl⟩
      · rw [← tendsto_add_atTop_iff_nat 1]
        have heq : (fun n ↦ (⇑φ_hat)^[n + 1] (∞ : OnePoint ℂ)) =
            fun n ↦ (((⇑φc)^[n] (apexOfCompacts A) : ℂ) : OnePoint ℂ) := by
          ext1 n; rw [iterate_succ_apply]; exact hiter_coe n (apexOfCompacts A)
        rw [heq]
        exact (OnePoint.continuous_coe.tendsto g).comp hg_tend
    | coe z =>
      obtain ⟨g, hg_fix, hg_tend⟩ := halr.isAttractingMap.2 z
      refine ⟨(g : OnePoint ℂ), ?_, ?_⟩
      · rw [fixedPoints_onePointComplexALR]
        rw [fixedPoints_complexCompactALR] at hg_fix
        exact ⟨g, hg_fix, rfl⟩
      · simp_rw [hiter_coe]
        exact (OnePoint.continuous_coe.tendsto g).comp hg_tend
  · obtain ⟨rep, x_seq, hrep_fix, hx_tend, hx0_nfix, hx_step⟩ := halr.hasLocalRepellor
    refine ⟨(rep : OnePoint ℂ), fun n ↦ (x_seq n : OnePoint ℂ), ?_, ?_, ?_, ?_⟩
    · rw [fixedPoints_onePointComplexALR]
      rw [fixedPoints_complexCompactALR] at hrep_fix
      exact ⟨rep, hrep_fix, rfl⟩
    · exact (OnePoint.continuous_coe.tendsto rep).comp hx_tend
    · intro hfix
      rw [fixedPoints_onePointComplexALR] at hfix
      obtain ⟨y, hyA, hy_eq⟩ := hfix
      have hy_eq' := OnePoint.coe_injective hy_eq
      subst hy_eq'
      apply hx0_nfix
      rw [fixedPoints_complexCompactALR]; exact hyA
    · intro n; dsimp only; rw [← hx_step n]; rfl

end CompactAndSphereALR

section PlanarRetractExamples

/-- **Example 4.7 (`\label{sfera}` on `ℂ`, general retract union)**: Any finite union of nonempty
compact continuous retracts of `ℂ`, each of which is a pointwise attractor on `ℂ`, is a pointwise,
non-strict attractor of a finite IFS on `ℂ` with global basin `Set.univ`. -/
theorem exists_ifs_complex_retract_union
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (A : ι → NonemptyCompacts ℂ)
    (hr : ∀ k ∈ s, ∃ r : C(ℂ, ℂ), IsContinuousRetractionOnto r (A k : Set ℂ))
    (hW : ∀ k ∈ s, ∃ W : Finset C(ℂ, ℂ), IsPointwiseAttractor W (A k)) :
    let A_union := s.sup' hs A
    ∃ F : Finset C(ℂ, ℂ),
      complexRadialPullALR A_union ∈ F ∧
      pointwiseBasin F A_union = univ ∧
      IsPointwiseAttractor F A_union ∧
      ¬ IsStrictAttractor F A_union := by
  intro A_union
  have hfix : (⋃ k ∈ s, (A k : Set ℂ)) = fixedPoints (⇑(complexRadialPullALR A_union)) := by
    rw [fixedPoints_complexRadialPullALR, coe_finset_sup']
  exact exists_ifs_of_retract_union (complexRadialPullALR A_union)
    (isALRMap_complexRadialPullALR A_union) hs A hfix hr hW

/-- **Example 4.7 (`\label{sfera}` on `OnePoint ℂ`)**: Transporting any finite union of nonempty
compact continuous retracts and pointwise attractors on `ℂ` to `OnePoint ℂ` yields a pointwise,
non-strict attractor on `OnePoint ℂ` with global basin `Set.univ`. -/
theorem exists_ifs_onePointComplex_retract_union
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (A : ι → NonemptyCompacts ℂ)
    (hr : ∀ k ∈ s, ∃ r : C(ℂ, ℂ), IsContinuousRetractionOnto r (A k : Set ℂ))
    (hW : ∀ k ∈ s, ∃ W : Finset C(ℂ, ℂ), IsPointwiseAttractor W (A k)) :
    let A_union := s.sup' hs A
    let A_hat := A_union.map ((↑) : ℂ → OnePoint ℂ) OnePoint.continuous_coe
    ∃ F : Finset C(OnePoint ℂ, OnePoint ℂ),
      onePointComplexALR A_union ∈ F ∧
      pointwiseBasin F A_hat = univ ∧
      IsPointwiseAttractor F A_hat ∧
      ¬ IsStrictAttractor F A_hat := by
  classical
  intro A_union A_hat
  let A_hat_k : ι → NonemptyCompacts (OnePoint ℂ) := fun k ↦
    (A k).map ((↑) : ℂ → OnePoint ℂ) OnePoint.continuous_coe
  have hA_hat_eq : A_hat = s.sup' hs A_hat_k := by
    apply NonemptyCompacts.ext
    dsimp only [A_hat, A_union, A_hat_k]
    rw [NonemptyCompacts.coe_map, coe_finset_sup', coe_finset_sup', image_iUnion]
    simp only [image_iUnion, NonemptyCompacts.coe_map]
  have hr_hat : ∀ k ∈ s, ∃ r_hat : C(OnePoint ℂ, OnePoint ℂ),
      IsContinuousRetractionOnto r_hat (A_hat_k k : Set (OnePoint ℂ)) := by
    intro k hk
    obtain ⟨r, hrk⟩ := hr k hk
    let R := complexBallRadius 0 (A k : Set ℂ) (A k).isCompact
    have hR : 1 ≤ R := one_le_complexBallRadius 0 (A k : Set ℂ) (A k).isCompact
    have hAk_sub : (A k : Set ℂ) ⊆ Metric.closedBall 0 R :=
      subset_closedBall_complexBallRadius 0 (A k : Set ℂ) (A k).isCompact
    let r_comp : C(ℂ, ℂ) := r.comp (complexCompactClamp R)
    let r_hat : C(OnePoint ℂ, OnePoint ℂ) :=
      onePointExtendOfConstOutsideCompact r_comp (isCompact_closedBall (0 : ℂ) (R + 1)) (r 0)
        fun z hz ↦ by
          dsimp only [r_comp, ContinuousMap.comp_apply]
          rw [complexCompactClamp_eq_zero hz]
    refine ⟨r_hat, fun p ↦ ?_, fun p hp ↦ ?_⟩
    · cases p with
      | infty =>
        dsimp only [A_hat_k, NonemptyCompacts.coe_map]
        exact ⟨r 0, hrk.1 0, rfl⟩
      | coe z =>
        dsimp only [A_hat_k, NonemptyCompacts.coe_map]
        exact ⟨r_comp z, hrk.1 _, rfl⟩
    · dsimp only [A_hat_k, NonemptyCompacts.coe_map, mem_image] at hp
      obtain ⟨z, hz, rfl⟩ := hp
      dsimp only [r_hat, onePointExtendOfConstOutsideCompact_coe, r_comp, ContinuousMap.comp_apply]
      rw [complexCompactClamp_eq_self hR (hAk_sub hz), hrk.2 z hz]
  have hW_hat : ∀ k ∈ s, ∃ W_hat : Finset C(OnePoint ℂ, OnePoint ℂ),
      IsPointwiseAttractor W_hat (A_hat_k k) := by
    intro k hk
    obtain ⟨r, hrk⟩ := hr k hk
    obtain ⟨W, hWk⟩ := hW k hk
    let R := complexBallRadius 0 (A k : Set ℂ) (A k).isCompact
    have hR : 1 ≤ R := one_le_complexBallRadius 0 (A k : Set ℂ) (A k).isCompact
    have hAk_sub : (A k : Set ℂ) ⊆ Metric.closedBall 0 R :=
      subset_closedBall_complexBallRadius 0 (A k : Set ℂ) (A k).isCompact
    let wrap : C(ℂ, ℂ) → C(ℂ, ℂ) := fun w ↦ (w.comp r).comp (complexCompactClamp R)
    let lift : C(ℂ, ℂ) → C(OnePoint ℂ, OnePoint ℂ) := fun w ↦
      onePointExtendOfConstOutsideCompact (wrap w) (isCompact_closedBall (0 : ℂ) (R + 1))
        (wrap w 0) fun z hz ↦ by
          dsimp only [wrap, ContinuousMap.comp_apply]
          rw [complexCompactClamp_eq_zero hz,
            complexCompactClamp_eq_self hR (by simp; linarith)]
    let W_hat : Finset C(OnePoint ℂ, OnePoint ℂ) := W.image lift
    have hW_hat_ne : W_hat.Nonempty := hWk.nonempty.image _
    have hW_hat_im : ifsSetOp W_hat univ = (A_hat_k k : Set (OnePoint ℂ)) := by
      ext p
      simp only [W_hat, ifsSetOp_def, Finset.mem_image, mem_iUnion, mem_univ, true_and,
        exists_prop, mem_image, A_hat_k, NonemptyCompacts.coe_map]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, q, rfl⟩
        cases q with
        | infty =>
          refine ⟨wrap w 0, ?_, rfl⟩
          have hr0 : r 0 ∈ (A k : Set ℂ) := hrk.1 0
          have hw0 : w (r 0) ∈ ifsSetOp W (A k : Set ℂ) :=
            mem_ifsSetOp_iff.mpr ⟨w, hw, r 0, hr0, rfl⟩
          rw [hWk.ifsSetOp_eq] at hw0
          dsimp only [wrap, ContinuousMap.comp_apply]
          rw [complexCompactClamp_eq_self hR (by simp; linarith)]
          exact hw0
        | coe z =>
          refine ⟨wrap w z, ?_, rfl⟩
          have hrz : r (complexCompactClamp R z) ∈ (A k : Set ℂ) := hrk.1 _
          have hwz : w (r (complexCompactClamp R z)) ∈ ifsSetOp W (A k : Set ℂ) :=
            mem_ifsSetOp_iff.mpr ⟨w, hw, r (complexCompactClamp R z), hrz, rfl⟩
          rw [hWk.ifsSetOp_eq] at hwz
          exact hwz
      · rintro ⟨y, hy, rfl⟩
        have hy' := hy
        rw [← hWk.ifsSetOp_eq, mem_ifsSetOp_iff] at hy'
        obtain ⟨w, hw, a, ha, rfl⟩ := hy'
        refine ⟨lift w, ⟨w, hw, rfl⟩, (a : OnePoint ℂ), ?_⟩
        dsimp only [lift, onePointExtendOfConstOutsideCompact_coe, wrap, ContinuousMap.comp_apply]
        rw [complexCompactClamp_eq_self hR (hAk_sub ha), hrk.2 a ha]
    have hbasin_hat : pointwiseBasin W_hat (A_hat_k k) = univ := by
      ext p
      simp only [mem_univ, iff_true, mem_pointwiseBasin_iff_of_nonempty hW_hat_ne]
      rw [← tendsto_add_atTop_iff_nat 1]
      have horb1 : (ifsPointOrbit hW_hat_ne p 1 : Set (OnePoint ℂ)) ⊆
          (A_hat_k k : Set (OnePoint ℂ)) := by
        rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, ifsSetOp_iterate_zero, ← hW_hat_im]
        exact ifsSetOp_mono (subset_univ _)
      have horb1_ne : (ifsPointOrbit hW_hat_ne p 1 : Set (OnePoint ℂ)).Nonempty :=
        (ifsPointOrbit hW_hat_ne p 1).nonempty
      obtain ⟨q₀, hq₀⟩ := horb1_ne
      have hq₀' := horb1 hq₀
      dsimp only [A_hat_k, NonemptyCompacts.coe_map, mem_image] at hq₀'
      obtain ⟨z₀, hz₀, rfl⟩ := hq₀'
      have horb_sub_A : ∀ (m : ℕ) (b : ℂ),
          b ∈ (ifsPointOrbit hWk.nonempty z₀ m : Set ℂ) → b ∈ (A k : Set ℂ) := by
        intro m
        induction m with
        | zero =>
          intro b hb
          simp only [coe_ifsPointOrbit, ifsSetOp_iterate_zero, mem_singleton_iff] at hb
          rwa [hb]
        | succ m ihm =>
          intro b hb
          rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hb
          obtain ⟨w', hw', c, hc, rfl⟩ := hb
          have hcA := ihm c (by rw [coe_ifsPointOrbit]; exact hc)
          have hmem : w' c ∈ ifsSetOp W (A k : Set ℂ) :=
            mem_ifsSetOp_iff.mpr ⟨w', hw', c, hcA, rfl⟩
          rwa [hWk.ifsSetOp_eq] at hmem
      have hsub_lo : ∀ n : ℕ,
          (ifsPointOrbit hWk.nonempty z₀ n : Set ℂ).image ((↑) : ℂ → OnePoint ℂ) ⊆
            (ifsPointOrbit hW_hat_ne p (n + 1) : Set (OnePoint ℂ)) := by
        intro n
        induction n with
        | zero =>
          rintro _ ⟨z, hz, rfl⟩
          simp only [coe_ifsPointOrbit, ifsSetOp_iterate_zero, mem_singleton_iff] at hz
          rwa [hz]
        | succ n ih =>
          rintro _ ⟨y, hy, rfl⟩
          rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hy
          obtain ⟨w, hw, a, ha, rfl⟩ := hy
          have haA : a ∈ (A k : Set ℂ) := horb_sub_A n a (by rw [coe_ifsPointOrbit]; exact ha)
          have hmem_ih :
              (a : OnePoint ℂ) ∈ (ifsPointOrbit hW_hat_ne p (n + 1) : Set (OnePoint ℂ)) :=
            ih ⟨a, by simpa [coe_ifsPointOrbit] using ha, rfl⟩
          rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff]
          refine ⟨lift w, Finset.mem_image_of_mem _ hw, (a : OnePoint ℂ),
            by rw [← coe_ifsPointOrbit]; exact hmem_ih, ?_⟩
          dsimp only [lift, onePointExtendOfConstOutsideCompact_coe, wrap, ContinuousMap.comp_apply]
          rw [complexCompactClamp_eq_self hR (hAk_sub haA), hrk.2 a haA]
      have hsub_hi : ∀ n : ℕ,
          (ifsPointOrbit hW_hat_ne p (n + 1) : Set (OnePoint ℂ)) ⊆
            (A_hat_k k : Set (OnePoint ℂ)) := by
        intro n
        induction n with
        | zero => exact horb1
        | succ n ih =>
          rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, ← hW_hat_im]
          exact ifsSetOp_mono (subset_univ _)
      have hlo_tend : Tendsto (fun n ↦ (ifsPointOrbit hWk.nonempty z₀ n).map
          ((↑) : ℂ → OnePoint ℂ) OnePoint.continuous_coe) atTop (𝓝 (A_hat_k k)) :=
        (OnePoint.continuous_coe.nonemptyCompacts_map.tendsto (A k)).comp
          ((mem_pointwiseBasin_iff_of_nonempty hWk.nonempty).mp (hWk.subset_pointwiseBasin hz₀))
      exact tendsto_nonemptyCompacts_squeeze
        (fun n ↦ by rw [NonemptyCompacts.coe_map]; exact hsub_lo n)
        (fun n ↦ hsub_hi n) hlo_tend tendsto_const_nhds
    exact ⟨W_hat, isPointwiseAttractor_of_pointwiseBasin_eq_univ hbasin_hat⟩
  have hfix : (⋃ k ∈ s, (A_hat_k k : Set (OnePoint ℂ))) =
      fixedPoints (⇑(onePointComplexALR A_union)) := by
    rw [fixedPoints_onePointComplexALR]
    dsimp only [A_hat_k, A_union]
    rw [coe_finset_sup', image_iUnion]
    simp only [image_iUnion, NonemptyCompacts.coe_map]
  obtain ⟨F, hmem, hbasin, hpt, hnot⟩ := exists_ifs_of_retract_union (onePointComplexALR A_union)
    (isALRMap_onePointComplexALR A_union) hs A_hat_k hfix hr_hat hW_hat
  rw [← hA_hat_eq] at hbasin hpt hnot
  exact ⟨F, hmem, hbasin, hpt, hnot⟩

/-- **Example 4.7 (`\label{sfera}` on `S²`)**: Transporting any finite union of nonempty compact
continuous retracts and pointwise attractors on `ℂ` via stereographic projection to
`S² = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` yields a pointwise, non-strict attractor
with global basin `Set.univ`. -/
theorem exists_ifs_sphere2_retract_union
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (A : ι → NonemptyCompacts ℂ)
    (hr : ∀ k ∈ s, ∃ r : C(ℂ, ℂ), IsContinuousRetractionOnto r (A k : Set ℂ))
    (hW : ∀ k ∈ s, ∃ W : Finset C(ℂ, ℂ), IsPointwiseAttractor W (A k)) :
    let e := onePointComplexHomeoUnitSphere
    let A_sp := (s.sup' hs A).map (e ∘ ((↑) : ℂ → OnePoint ℂ))
      (e.continuous.comp OnePoint.continuous_coe)
    ∃ F : Finset C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      pointwiseBasin F A_sp = univ ∧
      IsPointwiseAttractor F A_sp ∧
      ¬ IsStrictAttractor F A_sp := by
  classical
  intro e A_sp
  obtain ⟨F_hat, _, hbasin_hat, hpt_hat, hnot_hat⟩ :=
    exists_ifs_onePointComplex_retract_union hs A hr hW
  let A_hat := (s.sup' hs A).map ((↑) : ℂ → OnePoint ℂ) OnePoint.continuous_coe
  have hAsp_eq : A_sp = A_hat.map e e.continuous := by
    apply NonemptyCompacts.ext
    simp only [A_sp, A_hat, NonemptyCompacts.coe_map, image_image, Function.comp_apply]
  let F : Finset C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ifsConj e F_hat
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [hAsp_eq, pointwiseBasin_ifsConj, hbasin_hat, image_univ_of_surjective e.surjective]
  · rw [hAsp_eq]; exact (isPointwiseAttractor_ifsConj_iff e).mpr hpt_hat
  · rw [hAsp_eq]; exact mt (isStrictAttractor_ifsConj_iff e).mp hnot_hat

/-- Geometric building blocks in Example 4.7: a singleton `{p}`, a closed curve
homeomorphic to `[0, 1]`, or a topological unit square homeomorphic to `[0, 1] × [0, 1]` in `ℂ`. -/
inductive PlanarPiece where
  | singleton (p : ℂ)
  | curve (K : Set ℂ) (hK : IsCompact K) (h : Icc (0 : ℝ) 1 ≃ₜ K)
  | unitSquare (K : Set ℂ) (hK : IsCompact K) (h : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ≃ₜ K)

/-- The nonempty compact subset of `ℂ` underlying a `PlanarPiece`. -/
noncomputable def PlanarPiece.toNonemptyCompacts : PlanarPiece → NonemptyCompacts ℂ
  | .singleton p => ({p} : NonemptyCompacts ℂ)
  | .curve K hK h => ⟨⟨K, hK⟩, ⟨(h ⟨0, left_mem_Icc.mpr zero_le_one⟩ : ℂ), (h _).2⟩⟩
  | .unitSquare K hK h =>
    ⟨⟨K, hK⟩, ⟨(h ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one,
      left_mem_Icc.mpr zero_le_one⟩⟩ : ℂ), (h _).2⟩⟩

/-- Every `PlanarPiece` is a continuous retract of `ℂ` (by Tietze extension on the coordinate
functions of the homeomorphism onto `[0, 1]` or `[0, 1] × [0, 1]`). -/
theorem PlanarPiece.exists_retraction (P : PlanarPiece) :
    ∃ r : C(ℂ, ℂ), IsContinuousRetractionOnto r (P.toNonemptyCompacts : Set ℂ) := by
  cases P with
  | singleton p => exact ⟨ContinuousMap.const ℂ p, isContinuousRetractionOnto_const p⟩
  | curve K hK h =>
    let f : C(K, ℝ) := ⟨fun x ↦ (h.symm x : ℝ), continuous_subtype_val.comp h.symm.continuous⟩
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK.isClosed f
    let clamp : ℝ → Icc (0 : ℝ) 1 := fun t ↦
      ⟨max 0 (min 1 t), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩⟩
    have hclamp_cont : Continuous clamp := Continuous.subtype_mk (by fun_prop) _
    refine ⟨⟨fun z ↦ (h (clamp (g z)) : ℂ),
      continuous_subtype_val.comp (h.continuous.comp (hclamp_cont.comp g.continuous))⟩,
      fun z ↦ (h _).2, fun x hx ↦ ?_⟩
    dsimp only [ContinuousMap.coe_mk]
    have hgx : g x = (h.symm ⟨x, hx⟩ : ℝ) := congrFun (congrArg DFunLike.coe hg) ⟨x, hx⟩
    have hclamp_eq : clamp (g x) = h.symm ⟨x, hx⟩ := by
      apply Subtype.ext
      dsimp only [clamp]
      rw [hgx, min_eq_right (h.symm ⟨x, hx⟩).2.2, max_eq_right (h.symm ⟨x, hx⟩).2.1]
    rw [hclamp_eq, Homeomorph.apply_symm_apply]
  | unitSquare K hK h =>
    let f₁ : C(K, ℝ) :=
      ⟨fun x ↦ (h.symm x).1.1, continuous_fst.comp (continuous_subtype_val.comp h.symm.continuous)⟩
    let f₂ : C(K, ℝ) :=
      ⟨fun x ↦ (h.symm x).1.2, continuous_snd.comp (continuous_subtype_val.comp h.symm.continuous)⟩
    obtain ⟨g₁, hg₁⟩ := ContinuousMap.exists_restrict_eq hK.isClosed f₁
    obtain ⟨g₂, hg₂⟩ := ContinuousMap.exists_restrict_eq hK.isClosed f₂
    let sqClamp : ℝ × ℝ → (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun p ↦
      ⟨(max 0 (min 1 p.1), max 0 (min 1 p.2)),
        ⟨⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 p.1)⟩,
         ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 p.2)⟩⟩⟩
    have hsq_cont : Continuous sqClamp := Continuous.subtype_mk (by fun_prop) _
    refine ⟨⟨fun z ↦ (h (sqClamp (g₁ z, g₂ z)) : ℂ),
      continuous_subtype_val.comp (h.continuous.comp
        (hsq_cont.comp (g₁.continuous.prodMk g₂.continuous)))⟩,
      fun z ↦ (h _).2, fun x hx ↦ ?_⟩
    dsimp only [ContinuousMap.coe_mk]
    have hgx₁ : g₁ x = (h.symm ⟨x, hx⟩).1.1 := congrFun (congrArg DFunLike.coe hg₁) ⟨x, hx⟩
    have hgx₂ : g₂ x = (h.symm ⟨x, hx⟩).1.2 := congrFun (congrArg DFunLike.coe hg₂) ⟨x, hx⟩
    have hsq_eq : sqClamp (g₁ x, g₂ x) = h.symm ⟨x, hx⟩ := by
      apply Subtype.ext; apply Prod.ext
      · dsimp only [sqClamp]
        rw [hgx₁, min_eq_right (h.symm ⟨x, hx⟩).2.1.2, max_eq_right (h.symm ⟨x, hx⟩).2.1.1]
      · dsimp only [sqClamp]
        rw [hgx₂, min_eq_right (h.symm ⟨x, hx⟩).2.2.2, max_eq_right (h.symm ⟨x, hx⟩).2.2.1]
    rw [hsq_eq, Homeomorph.apply_symm_apply]

/-- Every `PlanarPiece` is a pointwise attractor of a finite IFS on `ℂ`. -/
theorem PlanarPiece.exists_pointwiseAttractor (P : PlanarPiece) :
    ∃ W : Finset C(ℂ, ℂ), IsPointwiseAttractor W P.toNonemptyCompacts := by
  classical
  cases P with
  | singleton p => exact ⟨{ContinuousMap.const ℂ p}, isPointwiseAttractor_singleton_const p⟩
  | curve K hK h =>
    obtain ⟨r, hrk⟩ := (PlanarPiece.curve K hK h).exists_retraction
    let u₀ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
      ⟨fun t ↦ ⟨t.1 / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩,
        Continuous.subtype_mk (by fun_prop) _⟩
    let u₁ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
      ⟨fun t ↦ ⟨(t.1 + 1) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩,
        Continuous.subtype_mk (by fun_prop) _⟩
    let U : Finset C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) := {u₀, u₁}
    have hU_ne : U.Nonempty := Finset.insert_nonempty _ _
    have hU_contr : ∀ u ∈ U, ∃ q : NNReal, ContractingWith q u := by
      intro u hu
      rw [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · refine ⟨(1 / 2 : NNReal), ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩⟩
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
        change |a.1 / 2 - b.1 / 2| ≤ ((1 / 2 : NNReal) : ℝ) * |a.1 - b.1|
        rw [show a.1 / 2 - b.1 / 2 = (a.1 - b.1) / 2 by ring, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        linarith
      · refine ⟨(1 / 2 : NNReal), ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩⟩
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
        change |(a.1 + 1) / 2 - (b.1 + 1) / 2| ≤ ((1 / 2 : NNReal) : ℝ) * |a.1 - b.1|
        rw [show (a.1 + 1) / 2 - (b.1 + 1) / 2 = (a.1 - b.1) / 2 by ring, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        linarith
    have hU_inv : ifsSetOp U ((⊤ : NonemptyCompacts (Icc (0 : ℝ) 1)) : Set (Icc (0 : ℝ) 1)) =
        ((⊤ : NonemptyCompacts (Icc (0 : ℝ) 1)) : Set (Icc (0 : ℝ) 1)) := by
      ext t
      simp only [NonemptyCompacts.coe_top, mem_univ, iff_true, mem_ifsSetOp_iff]
      rcases le_or_gt t.1 (1 / 2) with hle | hgt
      · refine ⟨u₀, Finset.mem_insert_self _ _,
          ⟨2 * t.1, ⟨by linarith [t.2.1], by linarith⟩⟩, trivial, ?_⟩
        apply Subtype.ext; change (2 * t.1) / 2 = t.1; ring
      · refine ⟨u₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          ⟨2 * t.1 - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩, trivial, ?_⟩
        apply Subtype.ext; change (2 * t.1 - 1 + 1) / 2 = t.1; ring
    have hU_att := isStrictAttractor_of_contracting_of_ifsSetOp_eq hU_ne hU_contr hU_inv
    let liftU : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) → C(ℂ, ℂ) := fun u ↦
      ⟨fun z ↦ (h (u (h.symm ⟨r z, hrk.1 z⟩)) : ℂ),
        continuous_subtype_val.comp (h.continuous.comp (u.continuous.comp
          (h.symm.continuous.comp (r.continuous.subtype_mk hrk.1))))⟩
    let W : Finset C(ℂ, ℂ) := U.image liftU
    have hW_ne : W.Nonempty := hU_ne.image liftU
    let A := (PlanarPiece.curve K hK h).toNonemptyCompacts
    have hbasin : pointwiseBasin W A = univ := by
      ext z
      simp only [mem_univ, iff_true, mem_pointwiseBasin_iff_of_nonempty hW_ne]
      rw [← tendsto_add_atTop_iff_nat 1]
      let t₀ : Icc (0 : ℝ) 1 := h.symm ⟨r z, hrk.1 z⟩
      have horb : ∀ n : ℕ,
          (ifsPointOrbit hW_ne z (n + 1) : Set ℂ) =
            ((↑) : K → ℂ) '' (h '' (ifsPointOrbit hU_ne t₀ (n + 1) : Set (Icc (0 : ℝ) 1))) := by
        intro n
        induction n with
        | zero =>
          ext y
          rw [coe_ifsPointOrbit, zero_add, ifsSetOp_iterate_succ, ifsSetOp_iterate_zero]
          simp only [W, ifsSetOp_def, Finset.mem_image, mem_iUnion, exists_prop, mem_image,
            mem_singleton_iff, exists_eq_left, liftU, t₀,
            coe_ifsPointOrbit, ifsSetOp_iterate_succ, ifsSetOp_iterate_zero]
          constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
            exact ⟨h (u (h.symm ⟨r z, hrk.1 z⟩)), ⟨u (h.symm ⟨r z, hrk.1 z⟩),
              ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
            exact ⟨liftU u, ⟨u, hu, rfl⟩, rfl⟩
        | succ n ih =>
          ext y
          rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff]
          constructor
          · rintro ⟨f, hf, w, hw, rfl⟩
            rw [Finset.mem_image] at hf
            obtain ⟨u, hu, rfl⟩ := hf
            rw [← coe_ifsPointOrbit hW_ne, ih] at hw
            obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hw
            have hfix_r : (⟨r (h a : ℂ), hrk.1 (h a : ℂ)⟩ : K) = h a := by
              apply Subtype.ext; exact hrk.2 (h a : ℂ) (h a).2
            dsimp only [liftU, ContinuousMap.coe_mk]
            rw [hfix_r, Homeomorph.symm_apply_apply]
            refine ⟨h (u a), ⟨u a, ?_, rfl⟩, rfl⟩
            rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff]
            exact ⟨u, hu, a, by simpa [coe_ifsPointOrbit] using ha, rfl⟩
          · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
            rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hb
            obtain ⟨u, hu, a, ha, rfl⟩ := hb
            have hw_mem : (h a : ℂ) ∈ (ifsPointOrbit hW_ne z (n + 1) : Set ℂ) := by
              rw [ih]; exact ⟨h a, ⟨a, by simpa [coe_ifsPointOrbit] using ha, rfl⟩, rfl⟩
            have hfix_r : (⟨r (h a : ℂ), hrk.1 (h a : ℂ)⟩ : K) = h a := by
              apply Subtype.ext; exact hrk.2 (h a : ℂ) (h a).2
            refine ⟨liftU u, Finset.mem_image_of_mem _ hu, (h a : ℂ),
              by simpa [coe_ifsPointOrbit] using hw_mem, ?_⟩
            dsimp only [liftU, ContinuousMap.coe_mk]
            rw [hfix_r, Homeomorph.symm_apply_apply]
      have hA_eq : A = (⊤ : NonemptyCompacts (Icc (0 : ℝ) 1)).map
          (Subtype.val ∘ h) (continuous_subtype_val.comp h.continuous) := by
        apply NonemptyCompacts.ext
        rw [NonemptyCompacts.coe_map, NonemptyCompacts.coe_top, image_univ, Set.range_comp,
          Set.range_eq_univ.mpr h.surjective, image_univ, Subtype.range_coe]
        rfl
      have horb_nc : ∀ n : ℕ,
          ifsPointOrbit hW_ne z (n + 1) = (ifsPointOrbit hU_ne t₀ (n + 1)).map
            (Subtype.val ∘ h) (continuous_subtype_val.comp h.continuous) := fun n ↦ by
        apply NonemptyCompacts.ext
        rw [horb n, NonemptyCompacts.coe_map, image_comp]
      simp_rw [horb_nc]
      rw [hA_eq]
      exact ((continuous_subtype_val.comp h.continuous).nonemptyCompacts_map.tendsto ⊤).comp
        (((mem_pointwiseBasin_iff_of_nonempty hU_ne).mp
          (hU_att.2.2.2.subset_pointwiseBasin (mem_univ t₀))).comp (tendsto_add_atTop_nat 1))
    exact ⟨W, isPointwiseAttractor_of_pointwiseBasin_eq_univ hbasin⟩
  | unitSquare K hK h =>
    obtain ⟨r, hrk⟩ := (PlanarPiece.unitSquare K hK h).exists_retraction
    let eS : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ≃ₜ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (Homeomorph.Set.prod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)).symm
    let h' : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ≃ₜ K := eS.trans h
    let mkU : ∀ (a b : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :=
      fun a b ha0 ha1 hb0 hb1 ↦
        ⟨fun p ↦ (⟨(p.1.1 + a) / 2, ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩⟩,
                  ⟨(p.2.1 + b) / 2, ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩⟩),
          (Continuous.subtype_mk (by fun_prop) _).prodMk
            (Continuous.subtype_mk (by fun_prop) _)⟩
    let u₀₀ := mkU 0 0 le_rfl zero_le_one le_rfl zero_le_one
    let u₀₁ := mkU 0 1 le_rfl zero_le_one zero_le_one le_rfl
    let u₁₀ := mkU 1 0 zero_le_one le_rfl le_rfl zero_le_one
    let u₁₁ := mkU 1 1 zero_le_one le_rfl zero_le_one le_rfl
    let U : Finset C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :=
      {u₀₀, u₀₁, u₁₀, u₁₁}
    have hU_ne : U.Nonempty := Finset.insert_nonempty _ _
    have hU_contr : ∀ u ∈ U, ∃ q : NNReal, ContractingWith q u := by
      intro u hu
      have hmk_contr : ∀ (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1),
          ContractingWith (1 / 2 : NNReal) (mkU a b ha0 ha1 hb0 hb1) := by
        intro a b ha0 ha1 hb0 hb1
        refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
        rw [Prod.dist_eq, Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
          Subtype.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
        dsimp only [mkU, ContinuousMap.coe_mk]
        have h1 : |(p.1.1 + a) / 2 - (q.1.1 + a) / 2| = (1 / 2 : ℝ) * |p.1.1 - q.1.1| := by
          rw [show (p.1.1 + a) / 2 - (q.1.1 + a) / 2 = (p.1.1 - q.1.1) / 2 by ring, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
        have h2 : |(p.2.1 + b) / 2 - (q.2.1 + b) / 2| = (1 / 2 : ℝ) * |p.2.1 - q.2.1| := by
          rw [show (p.2.1 + b) / 2 - (q.2.1 + b) / 2 = (p.2.1 - q.2.1) / 2 by ring, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
        rw [h1, h2, ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        rfl
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨1 / 2, hmk_contr _ _ le_rfl zero_le_one le_rfl zero_le_one⟩
      · exact ⟨1 / 2, hmk_contr _ _ le_rfl zero_le_one zero_le_one le_rfl⟩
      · exact ⟨1 / 2, hmk_contr _ _ zero_le_one le_rfl le_rfl zero_le_one⟩
      · exact ⟨1 / 2, hmk_contr _ _ zero_le_one le_rfl zero_le_one le_rfl⟩
    have hU_inv : ifsSetOp U
        ((⊤ : NonemptyCompacts (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) :
          Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) =
        ((⊤ : NonemptyCompacts (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) :
          Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) := by
      ext p
      simp only [NonemptyCompacts.coe_top, mem_univ, iff_true, mem_ifsSetOp_iff]
      rcases le_or_gt p.1.1 (1 / 2) with hx | hx <;> rcases le_or_gt p.2.1 (1 / 2) with hy | hy
      · refine ⟨u₀₀, Finset.mem_insert_self _ _,
          (⟨2 * p.1.1, ⟨by linarith [p.1.2.1], by linarith⟩⟩,
           ⟨2 * p.2.1, ⟨by linarith [p.2.2.1], by linarith⟩⟩), trivial, ?_⟩
        apply Prod.ext <;> apply Subtype.ext <;> dsimp [u₀₀, mkU] <;> ring
      · refine ⟨u₀₁, by simp [U],
          (⟨2 * p.1.1, ⟨by linarith [p.1.2.1], by linarith⟩⟩,
           ⟨2 * p.2.1 - 1, ⟨by linarith, by linarith [p.2.2.2]⟩⟩), trivial, ?_⟩
        apply Prod.ext <;> apply Subtype.ext <;> dsimp [u₀₁, mkU] <;> ring
      · refine ⟨u₁₀, by simp [U],
          (⟨2 * p.1.1 - 1, ⟨by linarith, by linarith [p.1.2.2]⟩⟩,
           ⟨2 * p.2.1, ⟨by linarith [p.2.2.1], by linarith⟩⟩), trivial, ?_⟩
        apply Prod.ext <;> apply Subtype.ext <;> dsimp [u₁₀, mkU] <;> ring
      · refine ⟨u₁₁, by simp [U],
          (⟨2 * p.1.1 - 1, ⟨by linarith, by linarith [p.1.2.2]⟩⟩,
           ⟨2 * p.2.1 - 1, ⟨by linarith, by linarith [p.2.2.2]⟩⟩), trivial, ?_⟩
        apply Prod.ext <;> apply Subtype.ext <;> dsimp [u₁₁, mkU] <;> ring
    have hU_att := isStrictAttractor_of_contracting_of_ifsSetOp_eq hU_ne hU_contr hU_inv
    let liftU : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) → C(ℂ, ℂ) :=
      fun u ↦
        ⟨fun z ↦ (h' (u (h'.symm ⟨r z, hrk.1 z⟩)) : ℂ),
          continuous_subtype_val.comp (h'.continuous.comp (u.continuous.comp
            (h'.symm.continuous.comp (r.continuous.subtype_mk hrk.1))))⟩
    let W : Finset C(ℂ, ℂ) := U.image liftU
    have hW_ne : W.Nonempty := hU_ne.image liftU
    let A := (PlanarPiece.unitSquare K hK h).toNonemptyCompacts
    have hbasin : pointwiseBasin W A = univ := by
      ext z
      simp only [mem_univ, iff_true, mem_pointwiseBasin_iff_of_nonempty hW_ne]
      rw [← tendsto_add_atTop_iff_nat 1]
      let t₀ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 := h'.symm ⟨r z, hrk.1 z⟩
      have horb : ∀ n : ℕ,
          (ifsPointOrbit hW_ne z (n + 1) : Set ℂ) =
            ((↑) : K → ℂ) ''
              (h' '' (ifsPointOrbit hU_ne t₀ (n + 1) : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1))) := by
        intro n
        induction n with
        | zero =>
          ext y
          rw [coe_ifsPointOrbit, zero_add, ifsSetOp_iterate_succ, ifsSetOp_iterate_zero]
          simp only [W, ifsSetOp_def, Finset.mem_image, mem_iUnion, exists_prop, mem_image,
            mem_singleton_iff, exists_eq_left, liftU, t₀,
            coe_ifsPointOrbit, ifsSetOp_iterate_succ, ifsSetOp_iterate_zero]
          constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
            exact ⟨h' (u (h'.symm ⟨r z, hrk.1 z⟩)), ⟨u (h'.symm ⟨r z, hrk.1 z⟩),
              ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
            exact ⟨liftU u, ⟨u, hu, rfl⟩, rfl⟩
        | succ n ih =>
          ext y
          rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff]
          constructor
          · rintro ⟨f, hf, w, hw, rfl⟩
            rw [Finset.mem_image] at hf
            obtain ⟨u, hu, rfl⟩ := hf
            rw [← coe_ifsPointOrbit hW_ne, ih] at hw
            obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hw
            have hfix_r : (⟨r (h' a : ℂ), hrk.1 (h' a : ℂ)⟩ : K) = h' a := by
              apply Subtype.ext; exact hrk.2 (h' a : ℂ) (h' a).2
            dsimp only [liftU, ContinuousMap.coe_mk]
            rw [hfix_r, Homeomorph.symm_apply_apply]
            refine ⟨h' (u a), ⟨u a, ?_, rfl⟩, rfl⟩
            rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff]
            exact ⟨u, hu, a, by simpa [coe_ifsPointOrbit] using ha, rfl⟩
          · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
            rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hb
            obtain ⟨u, hu, a, ha, rfl⟩ := hb
            have hw_mem : (h' a : ℂ) ∈ (ifsPointOrbit hW_ne z (n + 1) : Set ℂ) := by
              rw [ih]; exact ⟨h' a, ⟨a, by simpa [coe_ifsPointOrbit] using ha, rfl⟩, rfl⟩
            have hfix_r : (⟨r (h' a : ℂ), hrk.1 (h' a : ℂ)⟩ : K) = h' a := by
              apply Subtype.ext; exact hrk.2 (h' a : ℂ) (h' a).2
            refine ⟨liftU u, Finset.mem_image_of_mem _ hu, (h' a : ℂ),
              by simpa [coe_ifsPointOrbit] using hw_mem, ?_⟩
            dsimp only [liftU, ContinuousMap.coe_mk]
            rw [hfix_r, Homeomorph.symm_apply_apply]
      have hA_eq : A = (⊤ : NonemptyCompacts (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)).map
          (Subtype.val ∘ h') (continuous_subtype_val.comp h'.continuous) := by
        apply NonemptyCompacts.ext
        rw [NonemptyCompacts.coe_map, NonemptyCompacts.coe_top, image_univ, Set.range_comp,
          Set.range_eq_univ.mpr h'.surjective, image_univ, Subtype.range_coe]
        rfl
      have horb_nc : ∀ n : ℕ,
          ifsPointOrbit hW_ne z (n + 1) = (ifsPointOrbit hU_ne t₀ (n + 1)).map
            (Subtype.val ∘ h') (continuous_subtype_val.comp h'.continuous) := fun n ↦ by
        apply NonemptyCompacts.ext
        rw [horb n, NonemptyCompacts.coe_map, image_comp]
      simp_rw [horb_nc]
      rw [hA_eq]
      exact ((continuous_subtype_val.comp h'.continuous).nonemptyCompacts_map.tendsto ⊤).comp
        (((mem_pointwiseBasin_iff_of_nonempty hU_ne).mp
          (hU_att.2.2.2.subset_pointwiseBasin (mem_univ t₀))).comp (tendsto_add_atTop_nat 1))
    exact ⟨W, isPointwiseAttractor_of_pointwiseBasin_eq_univ hbasin⟩

/-- **Example 4.7 (`\label{sfera}` on `ℂ`, `OnePoint ℂ`, and `S²`)**: Every nonempty finite union of
singletons, closed curves, and sets homeomorphic to `[0, 1] × [0, 1]` in `ℂ` (or its images in
`OnePoint ℂ` and `S²`) is a pointwise, non-strict attractor of a finite IFS with global basin
`Set.univ`. -/
theorem exists_ifs_complex_onePoint_sphere2_planar_union
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (P : ι → PlanarPiece) :
    let A := s.sup' hs (fun k ↦ (P k).toNonemptyCompacts)
    (∃ F : Finset C(ℂ, ℂ),
      pointwiseBasin F A = univ ∧ IsPointwiseAttractor F A ∧ ¬ IsStrictAttractor F A) ∧
    (let A_hat := A.map ((↑) : ℂ → OnePoint ℂ) OnePoint.continuous_coe
     ∃ F_hat : Finset C(OnePoint ℂ, OnePoint ℂ),
      pointwiseBasin F_hat A_hat = univ ∧ IsPointwiseAttractor F_hat A_hat ∧
        ¬ IsStrictAttractor F_hat A_hat) ∧
    (let e := onePointComplexHomeoUnitSphere
     let A_sp := A.map (e ∘ ((↑) : ℂ → OnePoint ℂ)) (e.continuous.comp OnePoint.continuous_coe)
     ∃ F_sp : Finset C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      pointwiseBasin F_sp A_sp = univ ∧ IsPointwiseAttractor F_sp A_sp ∧
        ¬ IsStrictAttractor F_sp A_sp) := by
  intro A
  have hr : ∀ k ∈ s, ∃ r : C(ℂ, ℂ),
      IsContinuousRetractionOnto r ((P k).toNonemptyCompacts : Set ℂ) := fun k _ ↦
    (P k).exists_retraction
  have hW : ∀ k ∈ s, ∃ W : Finset C(ℂ, ℂ), IsPointwiseAttractor W (P k).toNonemptyCompacts :=
    fun k _ ↦ (P k).exists_pointwiseAttractor
  obtain ⟨F, _, h1, h2, h3⟩ := exists_ifs_complex_retract_union hs _ hr hW
  obtain ⟨F_hat, _, hh1, hh2, hh3⟩ := exists_ifs_onePointComplex_retract_union hs _ hr hW
  obtain ⟨F_sp, hs1, hs2, hs3⟩ := exists_ifs_sphere2_retract_union hs _ hr hW
  exact ⟨⟨F, h1, h2, h3⟩, ⟨F_hat, hh1, hh2, hh3⟩, ⟨F_sp, hs1, hs2, hs3⟩⟩

end PlanarRetractExamples

end Papers.arxiv_2206_03244
