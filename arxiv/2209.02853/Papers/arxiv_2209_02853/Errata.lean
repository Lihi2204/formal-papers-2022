module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Carter, Daozhi Han, Nan Jiang, "Second
   Order, Unconditionally Stable, Linear Ensemble Algorithms for the Magnetohydrodynamics
   Equations", arXiv:2209.02853, https://arxiv.org/abs/2209.02853, DOI:
   https://doi.org/10.1007/s10915-022-02091-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02853.Witnesses

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Formal Counterexamples to Source Discrepancies

Under standard Lean axioms, this module supplies explicit, non-vacuous counterexamples on
canonical carriers for the three repairable source discrepancies documented under
`## Formalization Notes` in `Papers/arxiv_2209_02853/README.md`:

1. `erratum1_unrepaired_ibp_missing_viscous_counterexample` (`MHD_submit.tex`, lines 330–331):
   omitting `ν_j Δ u_j - ∇ p_j` and `γ_j Δ B_j - ∇ λ_j` from the LHS of the continuous IBP
   identity leaves LHS `= 0` while RHS `< 0` for `u = stabTestU0 0`, `B = 0`.
2. `erratum1_unrepaired_ibp_missing_s_counterexample` (`MHD_submit.tex`, lines 315, 319, 325,
   330, 342): omitting the coupling coefficient `s` on `B_j · ∇ B_j` produces a discrepancy of
   `(1 - s) ∫ u · (B · ∇ B) = 1 / 1800 ≠ 0` when `s = 2`, `u = stabTestU0 0`, and
   `B(x, y) = (y², x)`.
3. `erratum2_bdf2_missing_dt_counterexample` (`MHD_submit.tex`, line 630): the printed BDF2
   general-forcing formula omits `Δt` in the numerator term `|S₀|`, failing when `dt = 2` and
   `S₀ > 0`.
4. `erratum3_quadratic_gpav_strict_pos_counterexample` (`MHD_submit.tex`, line 643): for
   `F(χ) = χ²` and `R*^{1/2}_{j,h} = 0`, `\eqref{FineqBDF}`'s strict positivity `0 < F(R*)` fails
   since `(R*^{n+3/2})² = 0` at every step.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02853

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ContDiff Gradient InnerProductSpace Topology

section ContinuousIBPDiscrepancies

private lemma contDiff_stabTestU0_zero : ContDiff ℝ 2 (stabTestU0 0) := by
  have h0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have heq : stabTestU0 0 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x 0 ^ 2 * (x 0 - 1) ^ 2 * x 1 * (x 1 - 1) * (2 * x 1 - 1) * (1 + 0)) •
          EuclideanSpace.single (0 : Fin 2) 1 -
        (x 1 ^ 2 * (x 1 - 1) ^ 2 * x 0 * (x 0 - 1) * (2 * x 0 - 1) * (1 + 0)) •
          EuclideanSpace.single (1 : Fin 2) 1 := by
    ext x i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [heq]
  exact (((((((h0.pow 2).mul ((h0.sub contDiff_const).pow 2)).mul h1).mul
    (h1.sub contDiff_const)).mul ((contDiff_const.mul h1).sub contDiff_const)).mul
    contDiff_const).smul contDiff_const).sub
    (((((((h1.pow 2).mul ((h1.sub contDiff_const).pow 2)).mul h0).mul
    (h0.sub contDiff_const)).mul ((contDiff_const.mul h0).sub contDiff_const)).mul
    contDiff_const).smul contDiff_const)

private lemma stabTestU0_zero_fderiv_center_ne_zero :
    let x₀ : EuclideanSpace ℝ (Fin 2) :=
      (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
        (1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1
    fderiv ℝ (stabTestU0 0) x₀ (EuclideanSpace.single (1 : Fin 2) 1) ≠ 0 := by
  intro x₀ h0
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  let φ : ℝ → ℝ := fun τ ↦ stabTestU0 0 (x₀ + τ • e₁) 0
  have hx₀0 : x₀ 0 = 1 / 2 := by simp [x₀, EuclideanSpace.single]
  have hx₀1 : x₀ 1 = 1 / 2 := by simp [x₀, EuclideanSpace.single]
  have hφ_eq : φ = fun τ : ℝ ↦ (1 / 16 : ℝ) * (2 * τ ^ 3 - (1 / 2 : ℝ) * τ) := by
    ext τ
    have hc0 : (x₀ + τ • e₁) 0 = 1 / 2 := by simp [hx₀0, e₁, EuclideanSpace.single]
    have hc1 : (x₀ + τ • e₁) 1 = 1 / 2 + τ := by simp [hx₀1, e₁, EuclideanSpace.single]
    simp only [φ, stabTestU0_apply_zero, hc0, hc1]
    ring
  have hdiff : HasFDerivAt (stabTestU0 0) (fderiv ℝ (stabTestU0 0) x₀) x₀ :=
    (contDiff_stabTestU0_zero.differentiable (by norm_num) x₀).hasFDerivAt
  have hd_path : HasDerivAt (fun τ : ℝ ↦ stabTestU0 0 (x₀ + τ • e₁))
      (fderiv ℝ (stabTestU0 0) x₀ e₁) 0 := by
    have hline : HasDerivAt (fun τ : ℝ ↦ x₀ + τ • e₁) e₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add x₀
    have hdiff' : HasFDerivAt (stabTestU0 0) (fderiv ℝ (stabTestU0 0) x₀) (x₀ + (0 : ℝ) • e₁) := by
      simpa using hdiff
    exact hdiff'.comp_hasDerivAt 0 hline
  have hd_comp : HasDerivAt φ (fderiv ℝ (stabTestU0 0) x₀ e₁ 0) 0 := by
    change HasDerivAt (fun τ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
      (stabTestU0 0 (x₀ + τ • e₁))) _ 0
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0
      hd_path).congr_deriv rfl
  have hd_poly : HasDerivAt φ (-1 / 32 : ℝ) 0 := by
    rw [hφ_eq]
    have h1 := ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 2).sub ((hasDerivAt_id (0 : ℝ)).const_mul
      (1 / 2 : ℝ))
    exact (h1.const_mul (1 / 16 : ℝ)).congr_deriv (by norm_num)
  have hval : fderiv ℝ (stabTestU0 0) x₀ e₁ 0 = -1 / 32 := hd_comp.unique hd_poly
  rw [h0, PiLp.zero_apply] at hval
  norm_num at hval

/-- Counterexample for `MHD_submit.tex`, lines 330–331: omitting `ν_j Δ u_j - ∇ p_j` and
`γ_j Δ B_j - ∇ λ_j` from the LHS makes the printed LHS vanish (`= 0`) while the RHS equals
`-∫_{[0,1]²} |∇ u|² < 0`. -/
theorem erratum1_unrepaired_ibp_missing_viscous_counterexample :
    ∃ (s ν γ : ℝ) (u B f gCurl : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (p lam : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < s ∧ 0 < ν ∧ 0 < γ ∧
      ContDiffOn ℝ 2 u Set.univ ∧ ContDiffOn ℝ 2 B Set.univ ∧
      ContDiffOn ℝ 1 p Set.univ ∧ ContDiffOn ℝ 1 lam Set.univ ∧
      (∀ x ∈ Set.univ, pointwiseDiv u x = 0) ∧ (∀ x ∈ Set.univ, pointwiseDiv B x = 0) ∧
      (∀ x ∈ frontier (boxIcc (0 : Fin 2 → ℝ) 1), u x = 0) ∧
      (∀ x ∈ frontier (boxIcc (0 : Fin 2 → ℝ) 1), B x = 0) ∧
      IntegrableOn f (boxIcc (0 : Fin 2 → ℝ) 1) ∧
      IntegrableOn gCurl (boxIcc (0 : Fin 2 → ℝ) 1) ∧
      ((∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
          ⟪u x, directionalConvection B B x - directionalConvection u u x + f x⟫_ℝ) +
        ∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
          s * ⟪B x, directionalConvection B u x - directionalConvection u B x + gCurl x⟫_ℝ) ≠
        -(∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
            (ν * ∑ i : Fin 2, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
              s * γ * ∑ i : Fin 2, ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2)) +
          (∫ x in boxIcc (0 : Fin 2 → ℝ) 1, (⟪f x, u x⟫_ℝ + s * ⟪gCurl x, B x⟫_ℝ)) +
          boxBoundaryForcingTerm (0 : Fin 2 → ℝ) 1 s ν γ u B p lam := by
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := stabTestU0 0
  have hu_cd : ContDiff ℝ 2 u := contDiff_stabTestU0_zero
  have hu_div := isClassicalDivergenceFreeOn_stabTestU0 0 Set.univ
  have hu_bd := stabTestU0_eq_zero_on_frontier_unitSquare 0
  have hLHS : (∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
        ⟪u x, directionalConvection
          (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0 x -
          directionalConvection u u x +
          (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ) +
      (∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
        (1 : ℝ) * ⟪(0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x,
          directionalConvection 0 u x - directionalConvection u 0 x +
            (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ) = 0 := by
    have hibp := continuous_ibp_energy_identity_repaired_homogeneous
      (a := (0 : Fin 2 → ℝ)) (b := 1) (by intro i; norm_num) 1 0 0
      isOpen_univ (subset_univ _) hu_cd.contDiffOn
      (contDiffOn_const (c := (0 : EuclideanSpace ℝ (Fin 2))))
      (contDiffOn_const (c := (0 : ℝ))) (contDiffOn_const (c := (0 : ℝ)))
      (fun x _ ↦ hu_div.pointwiseDiv_eq_zero trivial)
      (fun x _ ↦ by rw [pointwiseDiv_apply]; simp)
      integrableOn_zero integrableOn_zero hu_bd (fun _ _ ↦ rfl)
    have hgrad0 : ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = 0 := funext fun x ↦ by
      rw [Pi.zero_apply, gradient_eq_zero_iff]; exact (hasFDerivAt_const (0 : ℝ) x).fderiv
    simpa [hgrad0] using hibp
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ ∑ i : Fin 2, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2
  have hg_cont : Continuous g := by
    have hg_eq : g = fun x ↦ ‖fderiv ℝ u x (EuclideanSpace.single (0 : Fin 2) 1)‖ ^ 2 +
        ‖fderiv ℝ u x (EuclideanSpace.single (1 : Fin 2) 1)‖ ^ 2 := funext fun x ↦
      Fin.sum_univ_two _
    rw [hg_eq]
    have hfd := hu_cd.continuous_fderiv (by norm_num)
    exact ((hfd.clm_apply continuous_const).norm.pow 2).add
      ((hfd.clm_apply continuous_const).norm.pow 2)
  have hg_pos : 0 < ∫ x in boxIcc (0 : Fin 2 → ℝ) 1, g x := by
    let x₀ : EuclideanSpace ℝ (Fin 2) :=
      (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
        (1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1
    have hx₀_pos : 0 < g x₀ := by
      have h1_pos : 0 < ‖fderiv ℝ u x₀ (EuclideanSpace.single (1 : Fin 2) 1)‖ ^ 2 :=
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr stabTestU0_zero_fderiv_center_ne_zero)
      have h0_nn : 0 ≤ ‖fderiv ℝ u x₀ (EuclideanSpace.single (0 : Fin 2) 1)‖ ^ 2 := sq_nonneg _
      have hg_eq : g x₀ = ‖fderiv ℝ u x₀ (EuclideanSpace.single (0 : Fin 2) 1)‖ ^ 2 +
          ‖fderiv ℝ u x₀ (EuclideanSpace.single (1 : Fin 2) 1)‖ ^ 2 := Fin.sum_univ_two _
      linarith
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
      (g x₀ / 2) (half_pos hx₀_pos)
    let δ : ℝ := min r (1 / 4)
    have hδ_pos : 0 < δ := lt_min hr_pos (by norm_num)
    have hball_sub : Metric.ball x₀ δ ⊆ boxIcc (0 : Fin 2 → ℝ) 1 := by
      intro x hx
      rw [mem_boxIcc_iff]
      intro i
      have hdist : ‖x - x₀‖ < δ := Metric.mem_ball.mp hx
      have hcoord : |x i - x₀ i| ≤ ‖x - x₀‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - x₀) i
      have hx₀i : x₀ i = 1 / 2 := by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [x₀, EuclideanSpace.single]
      have hbd : |x i - 1 / 2| ≤ 1 / 4 := by
        rw [← hx₀i]; exact hcoord.trans (hdist.le.trans (min_le_right _ _))
      rcases abs_le.mp hbd with ⟨hl, hu⟩
      simp only [Pi.zero_apply, Pi.one_apply]
      constructor <;> linarith
    have hball_lower : ∀ x ∈ Metric.ball x₀ δ, g x₀ / 2 ≤ g x := fun x hx ↦ by
      have hdr : dist x x₀ < r := (Metric.mem_ball.mp hx).trans_le (min_le_left _ _)
      have hdist := hr hdr
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    have hI1 : g x₀ / 2 * (volume (Metric.ball x₀ δ)).toReal ≤
        ∫ x in Metric.ball x₀ δ, g x := by
      have hc_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ g x₀ / 2)
          (Metric.ball x₀ δ) :=
        integrableOn_const Metric.isBounded_ball.measure_lt_top.ne
      have hg_int_b : IntegrableOn g (Metric.ball x₀ δ) :=
        (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ δ)).mono_set
          Metric.ball_subset_closedBall
      refine (le_of_eq ?_).trans
        (setIntegral_mono_on hc_int hg_int_b measurableSet_ball hball_lower)
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    have hI2 : ∫ x in Metric.ball x₀ δ, g x ≤ ∫ x in boxIcc (0 : Fin 2 → ℝ) 1, g x :=
      setIntegral_mono_set
        (hg_cont.continuousOn.integrableOn_compact (isCompact_boxIcc 0 1))
        (Eventually.of_forall fun x ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Eventually.of_forall hball_sub)
    have hvol_pos : 0 < (volume (Metric.ball x₀ δ)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hδ_pos).ne'
        Metric.isBounded_ball.measure_lt_top.ne
    exact lt_of_lt_of_le (mul_pos (half_pos hx₀_pos) hvol_pos) (hI1.trans hI2)
  have hB0 : ∀ x ∈ frontier (boxIcc (0 : Fin 2 → ℝ) 1),
      (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0 := fun _ _ ↦ rfl
  refine ⟨1, 1, 1, u, 0, 0, 0, 0, 0, zero_lt_one, zero_lt_one, zero_lt_one,
    hu_cd.contDiffOn, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    fun x _ ↦ hu_div.pointwiseDiv_eq_zero trivial,
    fun x _ ↦ by rw [pointwiseDiv_apply]; simp,
    hu_bd, hB0, integrableOn_zero, integrableOn_zero, ?_⟩
  rw [hLHS, boxBoundaryForcingTerm_eq_zero_of_zero_on_frontier (by intro i; norm_num) 1 1 1 0 0
    (u := u) hu_bd hB0]
  have hRHS_eq : -(∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
        (1 * ∑ i : Fin 2, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
          1 * 1 * ∑ i : Fin 2,
            ‖fderiv ℝ (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x
              (EuclideanSpace.single i 1)‖ ^ 2)) +
      (∫ x in boxIcc (0 : Fin 2 → ℝ) 1, (⟪(0 : EuclideanSpace ℝ (Fin 2)), u x⟫_ℝ +
        1 * ⟪(0 : EuclideanSpace ℝ (Fin 2)), 0⟫_ℝ)) + 0 =
      -(∫ x in boxIcc (0 : Fin 2 → ℝ) 1, g x) := by
    simp [g]
  simp only [Pi.zero_apply] at hRHS_eq ⊢
  rw [hRHS_eq]
  linarith

private lemma dirConv_quad_B {x : EuclideanSpace ℝ (Fin 2)} :
    let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
      (y 1 ^ 2) • EuclideanSpace.single (0 : Fin 2) 1 +
        (y 0) • EuclideanSpace.single (1 : Fin 2) 1
    directionalConvection B B x =
      (2 * x 0 * x 1) • EuclideanSpace.single (0 : Fin 2) 1 +
        (x 1 ^ 2) • EuclideanSpace.single (1 : Fin 2) 1 := by
  intro B
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hd : HasFDerivAt B (((2 * x 1) • p1).smulRight e0 + p0.smulRight e1) x := by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2) ((2 * x 1) • p1) x :=
      (p1.hasFDerivAt (x := x).pow 2).congr_fderiv (by ext v; simp [p1])
    exact (h0.smul_const e0).add (p0.hasFDerivAt (x := x).smul_const e1)
  rw [directionalConvection_apply, hd.fderiv]
  ext i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [B, p0, p1, e0, e1, EuclideanSpace.single]
  ring

private lemma integral_stabTestU0_dirConv_quad_B :
    let u := stabTestU0 0
    let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
      (y 1 ^ 2) • EuclideanSpace.single (0 : Fin 2) 1 +
        (y 0) • EuclideanSpace.single (1 : Fin 2) 1
    ∫ x in boxIcc (0 : Fin 2 → ℝ) 1, ⟪u x, directionalConvection B B x⟫_ℝ = -(1 / 1800 : ℝ) := by
  intro u B
  let eL := EuclideanSpace.equiv (Fin 2) ℝ
  have hmp1 : MeasurePreserving (⇑eL.symm) volume volume := PiLp.volume_preserving_toLp (Fin 2)
  have hemb1 : MeasurableEmbedding (⇑eL.symm) := eL.symm.toHomeomorph.measurableEmbedding
  have hpre1 : (⇑eL.symm) ⁻¹' boxIcc (0 : Fin 2 → ℝ) 1 = Set.Icc (0 : Fin 2 → ℝ) 1 := by
    ext y; simp only [Set.mem_preimage, mem_boxIcc_iff, Set.mem_Icc, eL, Pi.le_def,
      Fin.forall_fin_two, PiLp.continuousLinearEquiv_symm_apply, Pi.zero_apply, Pi.one_apply]
    tauto
  have hpt : ∫ x in boxIcc (0 : Fin 2 → ℝ) 1, ⟪u x, directionalConvection B B x⟫_ℝ =
      ∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
        (2 * (x 0 ^ 3 * (x 0 - 1) ^ 2) * (x 1 ^ 2 * (x 1 - 1) * (2 * x 1 - 1)) -
          (x 0 * (x 0 - 1) * (2 * x 0 - 1)) * (x 1 ^ 4 * (x 1 - 1) ^ 2)) := by
    refine setIntegral_congr_fun (isClosed_boxIcc 0 1).measurableSet fun x _ ↦ ?_
    rw [dirConv_quad_B]
    have hinner : ∀ a b : EuclideanSpace ℝ (Fin 2),
        ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := fun a b ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
    rw [hinner]
    simp [u, EuclideanSpace.single]
    ring
  rw [hpt, ← hmp1.setIntegral_preimage_emb hemb1 _ (boxIcc 0 1), hpre1]
  have hmp2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      volume volume := volume_preserving_finTwoArrow ℝ
  have hemb2 := (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).measurableEmbedding
  have hpre2 : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹'
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = Set.Icc (0 : Fin 2 → ℝ) 1 := by
    ext y; simp [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two]
  let g : ℝ × ℝ → ℝ := fun z ↦
    2 * (z.1 ^ 3 * (z.1 - 1) ^ 2) * (z.2 ^ 2 * (z.2 - 1) * (2 * z.2 - 1)) -
      (z.1 * (z.1 - 1) * (2 * z.1 - 1)) * (z.2 ^ 4 * (z.2 - 1) ^ 2)
  have hfun : (fun y : Fin 2 → ℝ ↦
      (2 * ((eL.symm y) 0 ^ 3 * ((eL.symm y) 0 - 1) ^ 2) *
          ((eL.symm y) 1 ^ 2 * ((eL.symm y) 1 - 1) * (2 * (eL.symm y) 1 - 1)) -
        ((eL.symm y) 0 * ((eL.symm y) 0 - 1) * (2 * (eL.symm y) 0 - 1)) *
          ((eL.symm y) 1 ^ 4 * ((eL.symm y) 1 - 1) ^ 2))) =
      fun y ↦ g (MeasurableEquiv.finTwoArrow y) := by
    ext y; simp [g, eL]
  rw [hfun, ← hpre2, hmp2.setIntegral_preimage_emb hemb2 g (Set.Icc 0 1 ×ˢ Set.Icc 0 1)]
  have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (by fun_prop : Continuous g).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod ℝ ℝ] at hg_int ⊢
  rw [setIntegral_prod g hg_int]
  have hQ : ∫ y in Set.Icc (0 : ℝ) 1, y ^ 2 * (y - 1) * (2 * y - 1) = -(1 / 60 : ℝ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ ↦ (2 / 5 : ℝ) * y ^ 5 - (3 / 4 : ℝ) * y ^ 4 + (1 / 3 : ℝ) * y ^ 3)
        (fun y _ ↦ (((((hasDerivAt_pow 5 y).const_mul (2 / 5 : ℝ)).sub
          ((hasDerivAt_pow 4 y).const_mul (3 / 4 : ℝ))).add
          ((hasDerivAt_pow 3 y).const_mul (1 / 3 : ℝ))).congr_deriv (by ring)))
        ((by fun_prop : Continuous fun y : ℝ ↦
          y ^ 2 * (y - 1) * (2 * y - 1)).intervalIntegrable 0 1)]
    norm_num
  have hP : ∫ x in Set.Icc (0 : ℝ) 1, x ^ 3 * (x - 1) ^ 2 = (1 / 60 : ℝ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ (1 / 6 : ℝ) * x ^ 6 - (2 / 5 : ℝ) * x ^ 5 + (1 / 4 : ℝ) * x ^ 4)
        (fun x _ ↦ (((((hasDerivAt_pow 6 x).const_mul (1 / 6 : ℝ)).sub
          ((hasDerivAt_pow 5 x).const_mul (2 / 5 : ℝ))).add
          ((hasDerivAt_pow 4 x).const_mul (1 / 4 : ℝ))).congr_deriv (by ring)))
        ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 3 * (x - 1) ^ 2).intervalIntegrable 0 1)]
    norm_num
  have hR : ∫ x in Set.Icc (0 : ℝ) 1, x * (x - 1) * (2 * x - 1) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 4 - x ^ 3 + (1 / 2 : ℝ) * x ^ 2)
        (fun x _ ↦ (((((hasDerivAt_pow 4 x).const_mul (1 / 2 : ℝ)).sub
          (hasDerivAt_pow 3 x)).add
          ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)))
        ((by fun_prop : Continuous fun x : ℝ ↦
          x * (x - 1) * (2 * x - 1)).intervalIntegrable 0 1)]
    norm_num
  let cS : ℝ := ∫ y in Set.Icc (0 : ℝ) 1, y ^ 4 * (y - 1) ^ 2
  have hinner_eq (x : ℝ) :
      ∫ y in Set.Icc (0 : ℝ) 1, g (x, y) =
        (2 * (-(1 / 60 : ℝ))) * (x ^ 3 * (x - 1) ^ 2) -
          cS * (x * (x - 1) * (2 * x - 1)) := by
    have h1 : IntegrableOn (fun y : ℝ ↦ 2 * (x ^ 3 * (x - 1) ^ 2) *
        (y ^ 2 * (y - 1) * (2 * y - 1))) (Set.Icc 0 1) :=
      (by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc
    have h2 : IntegrableOn (fun y : ℝ ↦ (x * (x - 1) * (2 * x - 1)) *
        (y ^ 4 * (y - 1) ^ 2)) (Set.Icc 0 1) :=
      (by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc
    have hsplit : (fun y : ℝ ↦ g (x, y)) = fun y ↦
        (2 * (x ^ 3 * (x - 1) ^ 2) * (y ^ 2 * (y - 1) * (2 * y - 1)) -
          x * (x - 1) * (2 * x - 1) * (y ^ 4 * (y - 1) ^ 2)) := rfl
    rw [hsplit, integral_sub h1 h2, integral_const_mul, integral_const_mul, hQ]
    dsimp [cS]; ring
  simp_rw [hinner_eq]
  have h1x : IntegrableOn (fun x : ℝ ↦ (2 * (-(1 / 60 : ℝ))) * (x ^ 3 * (x - 1) ^ 2))
      (Set.Icc 0 1) :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc
  have h2x : IntegrableOn (fun x : ℝ ↦ cS * (x * (x - 1) * (2 * x - 1))) (Set.Icc 0 1) :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_sub h1x h2x, integral_const_mul, integral_const_mul, hP, hR]
  norm_num

/-- Case-1 counterexample for `MHD_submit.tex`, lines 315, 319, 325, 330, 342: even after
restoring `ν Δ u - ∇ p` and `γ Δ B - ∇ λ`, omitting the coupling coefficient `s` on `B · ∇ B`
breaks the continuous IBP identity by `(1 - s) ∫ u · (B · ∇ B) = 1 / 1800 ≠ 0` for `s = 2`,
`u = stabTestU0 0`, and `B(x, y) = (y², x)`. -/
theorem erratum1_unrepaired_ibp_missing_s_counterexample :
    ∃ (s ν γ : ℝ) (u B f gCurl : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (p lam : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < s ∧ 0 < ν ∧ 0 < γ ∧
      ContDiffOn ℝ 2 u Set.univ ∧ ContDiffOn ℝ 2 B Set.univ ∧
      ContDiffOn ℝ 1 p Set.univ ∧ ContDiffOn ℝ 1 lam Set.univ ∧
      (∀ x ∈ Set.univ, pointwiseDiv u x = 0) ∧ (∀ x ∈ Set.univ, pointwiseDiv B x = 0) ∧
      IntegrableOn f (boxIcc (0 : Fin 2 → ℝ) 1) ∧
      IntegrableOn gCurl (boxIcc (0 : Fin 2 → ℝ) 1) ∧
      ((∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
          ⟪u x, ν • Δ u x - ∇ p x + directionalConvection B B x -
            directionalConvection u u x + f x⟫_ℝ) +
        ∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
          s * ⟪B x, γ • Δ B x - ∇ lam x + directionalConvection B u x -
            directionalConvection u B x + gCurl x⟫_ℝ) ≠
        -(∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
            (ν * ∑ i : Fin 2, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
              s * γ * ∑ i : Fin 2, ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2)) +
          (∫ x in boxIcc (0 : Fin 2 → ℝ) 1, (⟪f x, u x⟫_ℝ + s * ⟪gCurl x, B x⟫_ℝ)) +
          boxBoundaryForcingTerm (0 : Fin 2 → ℝ) 1 s ν γ u B p lam := by
  let u := stabTestU0 0
  let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
    (y 1 ^ 2) • EuclideanSpace.single (0 : Fin 2) 1 +
      (y 0) • EuclideanSpace.single (1 : Fin 2) 1
  have hu_cd : ContDiff ℝ 2 u := contDiff_stabTestU0_zero
  have hB_cd : ContDiff ℝ 2 B := by
    have h0 : ContDiff ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    exact ((h1.pow 2).smul contDiff_const).add (h0.smul contDiff_const)
  have hdivU : ∀ x ∈ Set.univ, pointwiseDiv u x = 0 := fun x _ ↦
    (isClassicalDivergenceFreeOn_stabTestU0 0 Set.univ).pointwiseDiv_eq_zero trivial
  have hdivB : ∀ x ∈ Set.univ, pointwiseDiv B x = 0 := fun x _ ↦ by
    let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2) ((2 * x 1) • p1) x :=
      (p1.hasFDerivAt (x := x).pow 2).congr_fderiv (by ext v; simp [p1])
    have hd : HasFDerivAt B (((2 * x 1) • p1).smulRight e0 + p0.smulRight e1) x :=
      (h0.smul_const e0).add (p0.hasFDerivAt (x := x).smul_const e1)
    rw [pointwiseDiv_apply, hd.fderiv, ContinuousLinearMap.toLinearMap_add, map_add,
      ContinuousLinearMap.coe_smulRight, ContinuousLinearMap.coe_smulRight,
      LinearMap.trace_smulRight, LinearMap.trace_smulRight]
    simp [p0, p1, e0, e1, EuclideanSpace.single]
  refine ⟨2, 1, 1, u, B, 0, 0, 0, 0, zero_lt_two, zero_lt_one, zero_lt_one,
    hu_cd.contDiffOn, hB_cd.contDiffOn, contDiffOn_const, contDiffOn_const,
    hdivU, hdivB, integrableOn_zero, integrableOn_zero, ?_⟩
  have hrep := continuous_ibp_energy_identity_repaired
    (a := (0 : Fin 2 → ℝ)) (b := 1) (by intro i; norm_num) 2 1 1
    isOpen_univ (subset_univ _) (p := 0) (lam := 0)
    hu_cd.contDiffOn hB_cd.contDiffOn
    contDiffOn_const contDiffOn_const hdivU hdivB integrableOn_zero integrableOn_zero
  intro hbad
  simp only [Pi.zero_apply] at hbad hrep
  have hu1 : ContDiffOn ℝ 1 u Set.univ := hu_cd.contDiffOn.of_le (by norm_num)
  have hB1 : ContDiffOn ℝ 1 B Set.univ := hB_cd.contDiffOn.of_le (by norm_num)
  have hDu : ContinuousOn (fderiv ℝ u) (boxIcc 0 1) :=
    (hu1.continuousOn_fderiv_of_isOpen isOpen_univ le_rfl).mono (subset_univ _)
  have hDB : ContinuousOn (fderiv ℝ B) (boxIcc 0 1) :=
    (hB1.continuousOn_fderiv_of_isOpen isOpen_univ le_rfl).mono (subset_univ _)
  have hu_box : ContinuousOn u (boxIcc 0 1) := hu_cd.continuous.continuousOn
  have hBB : ContinuousOn (fun x ↦ directionalConvection B B x) (boxIcc 0 1) := by
    simp_rw [directionalConvection_apply]; exact hDB.clm_apply hB_cd.continuous.continuousOn
  have huu : ContinuousOn (fun x ↦ directionalConvection u u x) (boxIcc 0 1) := by
    simp_rw [directionalConvection_apply]; exact hDu.clm_apply hu_box
  have hgrad0 : ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = 0 := funext fun x ↦ by
    rw [Pi.zero_apply, gradient_eq_zero_iff]; exact (hasFDerivAt_const (0 : ℝ) x).fderiv
  have hΔu : ContinuousOn (fun x ↦ (1 : ℝ) • Δ u x) (boxIcc 0 1) := by
    simpa only [one_smul] using
      ((hu_cd.contDiffOn.continuousOn_laplacian isOpen_univ).mono (subset_univ (boxIcc 0 1)))
  have hgrad0_cont : ContinuousOn (fun x ↦ ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)
      (boxIcc 0 1) := by
    rw [hgrad0]; exact continuousOn_const
  have hL_base_int : IntegrableOn (fun x ↦ ⟪u x, (1 : ℝ) • Δ u x -
      ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x -
      directionalConvection u u x + 0⟫_ℝ) (boxIcc 0 1) :=
    (hu_box.inner (((hΔu.sub hgrad0_cont).sub huu).add continuousOn_const)).integrableOn_compact
      (isCompact_boxIcc 0 1)
  have hL_BB_int : IntegrableOn (fun x ↦ ⟪u x, directionalConvection B B x⟫_ℝ) (boxIcc 0 1) :=
    (hu_box.inner hBB).integrableOn_compact (isCompact_boxIcc 0 1)
  have hsplit1 : (∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
        ⟪u x, (1 : ℝ) • Δ u x - ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x +
          (2 : ℝ) • directionalConvection B B x - directionalConvection u u x + 0⟫_ℝ) =
      (∫ x in boxIcc (0 : Fin 2 → ℝ) 1, ⟪u x, (1 : ℝ) • Δ u x -
          ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x -
          directionalConvection u u x + 0⟫_ℝ) +
        2 * ∫ x in boxIcc (0 : Fin 2 → ℝ) 1, ⟪u x, directionalConvection B B x⟫_ℝ := by
    have hpt : (fun x ↦ ⟪u x, (1 : ℝ) • Δ u x -
          ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x +
          (2 : ℝ) • directionalConvection B B x - directionalConvection u u x + 0⟫_ℝ) =
        fun x ↦ ⟪u x, (1 : ℝ) • Δ u x - ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x -
          directionalConvection u u x + 0⟫_ℝ +
          2 * ⟪u x, directionalConvection B B x⟫_ℝ := funext fun x ↦ by
      rw [show (1 : ℝ) • Δ u x - ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x +
          (2 : ℝ) • directionalConvection B B x - directionalConvection u u x + 0 =
          ((1 : ℝ) • Δ u x - ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x -
            directionalConvection u u x + 0) + (2 : ℝ) • directionalConvection B B x by abel,
        inner_add_right, real_inner_smul_right]
    rw [hpt, integral_add hL_base_int (hL_BB_int.const_mul 2), integral_const_mul]
  have hsplit2 : (∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
        ⟪u x, (1 : ℝ) • Δ u x - ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x +
          directionalConvection B B x - directionalConvection u u x + 0⟫_ℝ) =
      (∫ x in boxIcc (0 : Fin 2 → ℝ) 1, ⟪u x, (1 : ℝ) • Δ u x -
          ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x -
          directionalConvection u u x + 0⟫_ℝ) +
        ∫ x in boxIcc (0 : Fin 2 → ℝ) 1, ⟪u x, directionalConvection B B x⟫_ℝ := by
    have hpt : (fun x ↦ ⟪u x, (1 : ℝ) • Δ u x -
          ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x +
          directionalConvection B B x - directionalConvection u u x + 0⟫_ℝ) =
        fun x ↦ ⟪u x, (1 : ℝ) • Δ u x - ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x -
          directionalConvection u u x + 0⟫_ℝ +
          ⟪u x, directionalConvection B B x⟫_ℝ := funext fun x ↦ by
      rw [show (1 : ℝ) • Δ u x - ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x +
          directionalConvection B B x - directionalConvection u u x + 0 =
          ((1 : ℝ) • Δ u x - ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x -
            directionalConvection u u x + 0) + directionalConvection B B x by abel,
        inner_add_right]
    rw [hpt, integral_add hL_base_int hL_BB_int]
  have hsub : ∫ x in boxIcc (0 : Fin 2 → ℝ) 1, ⟪u x, directionalConvection B B x⟫_ℝ = 0 := by
    have hrep2 : ((∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
          ⟪u x, (1 : ℝ) • Δ u x - ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x +
            (2 : ℝ) • directionalConvection B B x - directionalConvection u u x + 0⟫_ℝ) +
          ∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
            2 * ⟪B x, (1 : ℝ) • Δ B x - ∇ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x +
              directionalConvection B u x - directionalConvection u B x + 0⟫_ℝ) =
        -(∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
            (1 * ∑ i : Fin 2, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
              2 * 1 * ∑ i : Fin 2, ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2)) +
          (∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
            (⟪(0 : EuclideanSpace ℝ (Fin 2)), u x⟫_ℝ +
              2 * ⟪(0 : EuclideanSpace ℝ (Fin 2)), B x⟫_ℝ)) +
          boxBoundaryForcingTerm (0 : Fin 2 → ℝ) 1 2 1 1 u B 0 0 := hrep
    rw [hsplit1] at hrep2
    rw [hsplit2] at hbad
    linarith [hrep2, hbad]
  rw [integral_stabTestU0_dirConv_quad_B] at hsub
  norm_num at hsub

end ContinuousIBPDiscrepancies

section DiscreteDiscrepancies

open scoped SobolevVec

private lemma err2_uBreve_eq_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    {uBreve BBreve : Xh} {pBreve lamBreve : Qh}
    (h2 : IsWeakEffAlgoBDF2Subproblem2 hb hd1 hd3 Xh Qh 1 2 1 1 0 0 uBreve BBreve pBreve lamBreve)
    (h2U : ∀ y : (Xh × Xh) × (Qh × Qh),
      IsWeakEffAlgoBDF2Subproblem2 hb hd1 hd3 Xh Qh 1 2 1 1 0 0 y.1.1 y.1.2 y.2.1 y.2.2 →
      y = ((uBreve, BBreve), (pBreve, lamBreve))) :
    uBreve = 0 := by
  have hz : IsWeakEffAlgoBDF2Subproblem2 hb hd1 hd3 Xh Qh 1 2 1 1 0 0 0 0 0 0 := by
    rw [isWeakEffAlgoBDF2Subproblem2_iff]
    refine ⟨fun vh ↦ ?_, Submodule.zero_mem _, fun χh ↦ ?_, Submodule.zero_mem _⟩
    · simp only [effBDF2VelocityBilin_apply, galerkinDivPressureBilin_apply,
        divPressureBilin_apply, ZeroMemClass.coe_zero, LinearMap.map_zero, LinearMap.zero_apply,
        inner_zero_right, neg_zero, mul_zero, add_zero, sub_zero]
    · simp only [effBDF2MagneticBilin_apply, galerkinDivPressureBilin_apply,
        divPressureBilin_apply, ZeroMemClass.coe_zero, LinearMap.map_zero, LinearMap.zero_apply,
        inner_zero_right, neg_zero, mul_zero, add_zero, sub_zero]
  have heq := h2U ((uBreve, BBreve), (pBreve, lamBreve)) h2
  have heq0 := h2U ((0, 0), (0, 0)) hz
  exact congrArg (fun z ↦ z.1.1) (heq.trans heq0.symm)

private lemma err2_uHat_ne_zero {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    {u₀ uHat : Xh} {pHat : Qh} (hu₀_ne : u₀ ≠ 0)
    (hu₀_div : u₀ ∈ discretelyDivFreeSubmodule Xh Qh)
    (hm1 : ∀ vh : Xh, effBDF2VelocityBilin Ω Xh 2 1 uHat vh +
        galerkinDivPressureBilin Ω Xh Qh vh pHat =
      ⟪sobolevH10VecValueL u₀.1, sobolevH10VecValueL vh.1⟫_ℝ +
        (2 / 2) * galerkinL2Form Xh 0 vh -
        (1 / (2 * 2)) * galerkinL2Form Xh 0 vh -
        0 * galerkinGradForm Xh 0 vh) :
    uHat ≠ 0 := by
  intro h0
  have htest := hm1 u₀
  have hdiv0 : galerkinDivPressureBilin Ω Xh Qh u₀ pHat = 0 := by
    rw [galerkinDivPressureBilin_apply]
    exact divPressureBilin_eq_zero_of_mem_discretelyDivFree hu₀_div pHat
  simp only [h0, effBDF2VelocityBilin_apply, LinearMap.map_zero, LinearMap.zero_apply,
    mul_zero, add_zero, hdiv0, sub_zero] at htest
  have hval_ne : sobolevH10VecValueL u₀.1 ≠ 0 := fun hz ↦
    hu₀_ne (Subtype.ext (sobolevH10VecValueL_injective
      (hz.trans (sobolevH10VecValueL.map_zero).symm)))
  have hpos : 0 < ⟪sobolevH10VecValueL u₀.1, sobolevH10VecValueL u₀.1⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hval_ne)
  linarith only [htest, hpos]

private lemma err2_effBDF2VelocityBilin_self_pos {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) {uHat : Xh} (huHat_ne : uHat ≠ 0) :
    0 < effBDF2VelocityBilin Ω Xh 2 1 uHat uHat := by
  rw [effBDF2VelocityBilin_apply, galerkinL2Form_apply, velocityL2Form_apply,
    real_inner_self_eq_norm_sq, galerkinGradForm_apply, velocityGradForm_apply,
    real_inner_self_eq_norm_sq]
  have hval : sobolevH10VecValueL uHat.1 ≠ 0 := fun h ↦
    huHat_ne (Subtype.ext (sobolevH10VecValueL_injective
      (h.trans sobolevH10VecValueL.map_zero.symm)))
  have hpos : 0 < ‖sobolevH10VecValueL uHat.1‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hval)
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hpos)
    (mul_nonneg zero_le_one (sq_nonneg _))

private lemma err2_S0_pos {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    {fNext : L2Vec Ω} {uHat uBreve BHat BBreve : Xh} {pHat : Qh}
    (huHat_ne : uHat ≠ 0) (huBreve_zero : uBreve = 0)
    (hu1 : uHat ∈ discretelyDivFreeSubmodule Xh Qh)
    (hm1 : ∀ vh : Xh, effBDF2VelocityBilin Ω Xh 2 1 uHat vh +
        galerkinDivPressureBilin Ω Xh Qh vh pHat =
      ⟪fNext, sobolevH10VecValueL vh.1⟫_ℝ + (2 / 2) * galerkinL2Form Xh 0 vh -
        (1 / (2 * 2)) * galerkinL2Form Xh 0 vh - 0 * galerkinGradForm Xh 0 vh) :
    0 < weakForcingPairing Ω 1 fNext 0
      (effBDF2BarNext uHat uBreve).1 (effBDF2BarNext BHat BBreve).1 0 := by
  have hbarU : effBDF2BarNext uHat uBreve = uHat := by
    rw [effBDF2BarNext_apply, huBreve_zero, add_zero]
  have h0inner : ⟪(0 : L2Vec Ω),
      sobolevH10VecValueL (effBDF2BarNext BHat BBreve).1⟫_ℝ = 0 :=
    inner_zero_left _
  rw [hbarU, weakForcingPairing_def, h0inner, mul_zero, add_zero, add_zero]
  have htest := hm1 uHat
  have hdiv0 : galerkinDivPressureBilin Ω Xh Qh uHat pHat = 0 := by
    rw [galerkinDivPressureBilin_apply]
    exact divPressureBilin_eq_zero_of_mem_discretelyDivFree hu1 pHat
  simp only [hdiv0, add_zero, LinearMap.map_zero, LinearMap.zero_apply, mul_zero,
    sub_zero] at htest
  rw [← htest]
  exact err2_effBDF2VelocityBilin_self_pos Ω Xh huHat_ne

private lemma err2_arith_contra {rNext F1 E D S₀ : ℝ}
    (hrep : rNext = (F1 + |S₀| * 2) / (1 + (2 / E) * (D + (|S₀| - S₀))))
    (hbad : rNext = (F1 + |S₀|) / (1 + (2 / E) * (D + (|S₀| - S₀))))
    (hE : 0 < E) (hD : 0 ≤ D) (hS0 : 0 < S₀) : False := by
  have hS_nn : 0 ≤ |S₀| - S₀ := sub_nonneg.mpr (le_abs_self S₀)
  have hden_pos : 0 < 1 + (2 / E) * (D + (|S₀| - S₀)) := by positivity
  have hnum := (div_left_inj₀ hden_pos.ne').mp (hrep.symm.trans hbad)
  have habs_pos : 0 < |S₀| := abs_pos.mpr hS0.ne'
  linarith only [hnum, habs_pos]

private lemma err2_step_contradiction {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    {fNext : L2Vec Ω} {uNext BNext uBarNext BBarNext uBarHalfNext BBarHalfNext : Xh}
    {pNext lamNext : Qh} {rStarNext xi : ℝ}
    (hstep : IsAlgoBDFDStep hb hd1 hd3
      Xh Qh quadraticGPAVPair 1 1 2 0 0 1 1 0 1 0 1 1 fNext 0 0
      0 0 uNext 0 0 BNext 0 0 uBarNext BBarNext uBarHalfNext BBarHalfNext
      pNext lamNext 1 rStarNext xi)
    (hS0_pos : 0 < weakForcingPairing Ω 1 fNext 0 uBarNext.1 BBarNext.1 0) :
    let D := discreteDissipation Ω 1 1 1 uBarNext.1 BBarNext.1
    let S₀ := weakForcingPairing Ω 1 fNext 0 uBarNext.1 BBarNext.1 0
    quadraticGPAVPair.F rStarNext ≠
      (quadraticGPAVPair.F 1 + |S₀|) /
        (1 + (2 / shiftedEnergy Ω 1 1 uBarHalfNext.1 BBarHalfNext.1) *
          (D + (|S₀| - S₀))) := by
  intro D S₀ hbad
  have hrep := algoBDFD_forcing_energy_eq_repaired hstep zero_lt_two zero_le_one zero_lt_one
    zero_le_one zero_le_one
  exact err2_arith_contra hrep hbad (shiftedEnergy_pos Ω zero_le_one zero_lt_one _ _)
    (discreteDissipation_nonneg Ω zero_le_one zero_le_one zero_le_one _ _) hS0_pos

private lemma erratum2_bdf2_missing_dt_generic {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    [CompleteSpace Xh] [CompleteSpace Qh] {β : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β)
    (u₀ : Xh) (hu₀_ne : u₀ ≠ 0) (hu₀_div : u₀ ∈ discretelyDivFreeSubmodule Xh Qh) :
    ∃ (s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ)
      (fNext gCurlNext : L2Vec Ω) (bs : ℝ)
      (uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
        uBarNext BBarNext uBarHalfNext BBarHalfNext : Xh)
      (pNext lamNext : Qh) (rStarCurr rStarNext xi : ℝ),
      0 < s ∧ 0 < C₀ ∧ 0 < dt ∧ 0 < νBar ∧ 0 < γBar ∧ 0 ≤ νj ∧ 0 ≤ γj ∧
      0 < rStarCurr ∧
      IsAlgoBDFDStep hb hd1 hd3
        Xh Qh quadraticGPAVPair s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
        fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
        uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi ∧
      (let D := discreteDissipation Ω s νj γj uBarNext.1 BBarNext.1
       let S₀ := weakForcingPairing Ω s fNext gCurlNext uBarNext.1 BBarNext.1 bs
       quadraticGPAVPair.F rStarNext ≠
         (quadraticGPAVPair.F rStarCurr + |S₀|) /
           (1 + (dt / shiftedEnergy Ω s C₀ uBarHalfNext.1 BBarHalfNext.1) *
             (D + (|S₀| - S₀)))) := by
  obtain ⟨sol1, h1, _⟩ :=
    existsUnique_weakEffAlgoBDF2Subproblem1 hb Xh Qh hBB
      zero_lt_two zero_lt_one zero_lt_one 0 0 (sobolevH10VecValueL u₀.1) 0 0 0 0 0 0 0
  rcases sol1 with ⟨⟨uHat, BHat⟩, ⟨pHat, lamHat⟩⟩
  dsimp only at h1
  rcases (isWeakEffAlgoBDF2Subproblem1_iff Xh Qh 2 1 0 1 0 (sobolevH10VecValueL u₀.1)
    0 0 0 0 0 0 0 uHat BHat pHat lamHat).mp h1 with ⟨hm1, hu1, _, _⟩
  obtain ⟨sol2, h2, h2U⟩ :=
    existsUnique_weakEffAlgoBDF2Subproblem2 (s := 1) hb hd1 hd3
      Xh Qh hBB zero_lt_two zero_lt_one zero_lt_one 0 0
  rcases sol2 with ⟨⟨uBreve, BBreve⟩, ⟨pBreve, lamBreve⟩⟩
  dsimp only at h2
  have huBreve_zero : uBreve = 0 := err2_uBreve_eq_zero hb hd1 hd3 Xh Qh h2 h2U
  have huHat_ne : uHat ≠ 0 := err2_uHat_ne_zero Ω Xh Qh hu₀_ne hu₀_div hm1
  have hS0_pos : 0 < weakForcingPairing Ω 1 (sobolevH10VecValueL u₀.1) 0
      (effBDF2BarNext uHat uBreve).1 (effBDF2BarNext BHat BBreve).1 0 :=
    err2_S0_pos Ω Xh Qh huHat_ne huBreve_zero hu1 hm1
  have hstep := weak_effAlgBDF2_superposition quadraticGPAVPair 1 1 2 1 1 0 1 0 1 1
    (sobolevH10VecValueL u₀.1) 0 0 0 0 0 0 0 0 uHat BHat uBreve BBreve
    pHat lamHat pBreve lamBreve 1 h1 h2
    zero_lt_two zero_le_one zero_lt_one zero_le_one zero_le_one zero_lt_one
  dsimp only at hstep
  exact ⟨1, 1, 2, 0, 0, 1, 1, 0, 1, 0, 1, 1, sobolevH10VecValueL u₀.1, 0, 0,
    0, 0, _, 0, 0, _, 0, 0, _, _, _, _, _, _, 1, _, _,
    zero_lt_one, zero_lt_one, zero_lt_two, zero_lt_one, zero_lt_one, zero_le_one, zero_le_one,
    zero_lt_one, hstep, err2_step_contradiction Ω hb hd1 hd3 Xh Qh hstep hS0_pos⟩

/-- Case-1 counterexample for `MHD_submit.tex`, line 630: the printed BDF2 general-forcing
formula omits `Δt` on `|S₀|` in the numerator, which fails when `dt = 2` and `S₀ > 0`. -/
theorem erratum2_bdf2_missing_dt_counterexample :
    ∃ (Xh : Submodule ℝ (SobolevH10Vec unitBall2))
      (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
      (s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ)
      (fNext gCurlNext : L2Vec unitBall2) (bs : ℝ)
      (uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
        uBarNext BBarNext uBarHalfNext BBarHalfNext : Xh)
      (pNext lamNext : Qh) (rStarCurr rStarNext xi : ℝ),
      0 < s ∧ 0 < C₀ ∧ 0 < dt ∧ 0 < νBar ∧ 0 < γBar ∧ 0 ≤ νj ∧ 0 ≤ γj ∧
      0 < rStarCurr ∧
      IsAlgoBDFDStep isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
        Xh Qh quadraticGPAVPair s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
        fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
        uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi ∧
      (let D := discreteDissipation unitBall2 s νj γj uBarNext.1 BBarNext.1
       let S₀ := weakForcingPairing unitBall2 s fNext gCurlNext uBarNext.1 BBarNext.1 bs
       quadraticGPAVPair.F rStarNext ≠
         (quadraticGPAVPair.F rStarCurr + |S₀|) /
           (1 + (dt / shiftedEnergy unitBall2 s C₀ uBarHalfNext.1 BBarHalfNext.1) *
             (D + (|S₀| - S₀)))) := by
  obtain ⟨Xh, Qh, β, hFX, hFQ, _, _, _, hBB, u₀, hu₀_ne, hu₀_div⟩ := witness_exists_lbb_pair
  have : FiniteDimensional ℝ Xh := hFX
  have : FiniteDimensional ℝ Qh := hFQ
  have : CompleteSpace Xh := FiniteDimensional.completeSpace ℝ Xh
  have : CompleteSpace Qh := FiniteDimensional.completeSpace ℝ Qh
  exact ⟨Xh, Qh, erratum2_bdf2_missing_dt_generic unitBall2 isBounded_unitBall2
    (by omega) (by omega) Xh Qh hBB u₀ hu₀_ne hu₀_div⟩

private noncomputable def err3Sol
    (Xh : Submodule ℝ (SobolevH10Vec unitBall2)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
    [CompleteSpace Xh] [CompleteSpace Qh] {β : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β)
    (st : (Xh × Xh) × (Xh × Xh)) : (Xh × Xh) × (Qh × Qh) :=
  Classical.choose (existsUnique_weakEffAlgoBDF2Subproblem1 isBounded_unitBall2 Xh Qh hBB
    zero_lt_one zero_lt_one zero_lt_one 0 0 0 0 st.1.1 st.1.2 st.2.1 st.2.2 0 0)

private lemma err3Sol_spec
    (Xh : Submodule ℝ (SobolevH10Vec unitBall2)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
    [CompleteSpace Xh] [CompleteSpace Qh] {β : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β)
    (st : (Xh × Xh) × (Xh × Xh)) :
    let s1 := err3Sol Xh Qh hBB st
    IsWeakEffAlgoBDF2Subproblem1 Xh Qh 1 1 0 1 0 0 0
      st.1.1 st.1.2 st.2.1 st.2.2 0 0 s1.1.1 s1.1.2 s1.2.1 s1.2.2 :=
  (Classical.choose_spec (existsUnique_weakEffAlgoBDF2Subproblem1 isBounded_unitBall2 Xh Qh hBB
    zero_lt_one zero_lt_one zero_lt_one 0 0 0 0 st.1.1 st.1.2 st.2.1 st.2.2 0 0)).1

private noncomputable def err3StepFn
    (Xh : Submodule ℝ (SobolevH10Vec unitBall2)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
    [CompleteSpace Xh] [CompleteSpace Qh] {β : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β)
    (st : (Xh × Xh) × (Xh × Xh)) : ((Xh × Xh) × (Xh × Xh)) × (Qh × Qh) :=
  let s1 := err3Sol Xh Qh hBB st
  (((st.1.2, s1.1.1), (st.2.2, s1.1.2)), s1.2)

private lemma err3Step_isAlgoBDFDStep
    (Xh : Submodule ℝ (SobolevH10Vec unitBall2)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
    (st : (Xh × Xh) × (Xh × Xh)) (s1 : (Xh × Xh) × (Qh × Qh))
    (hsol1 : IsWeakEffAlgoBDF2Subproblem1 Xh Qh 1 1 0 1 0 0 0
      st.1.1 st.1.2 st.2.1 st.2.2 0 0 s1.1.1 s1.1.2 s1.2.1 s1.2.2) :
    IsAlgoBDFDStep isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
      Xh Qh quadraticGPAVPair 1 1 1 0 0 1 1 0 1 0 1 1 0 0 0
      st.1.1 st.1.2 s1.1.1 st.2.1 st.2.2 s1.1.2
      0 0 0 0 0 0 s1.2.1 s1.2.2 0 0 0 := by
  rcases (isWeakEffAlgoBDF2Subproblem1_iff Xh Qh 1 1 0 1 0 0 0
    st.1.1 st.1.2 st.2.1 st.2.2 0 0 s1.1.1 s1.1.2 s1.2.1 s1.2.2).mp hsol1 with
      ⟨hm1, hu1, hi1, hB1⟩
  have halgp1 : ∀ vh : Xh,
      galerkinL2Form Xh (bdf2Diff 1 st.1.1 st.1.2 s1.1.1) vh =
        -0 * galerkinTemamForm isBounded_unitBall2 (by omega) (by omega) Xh 0 0 vh +
          1 * 0 * galerkinTemamForm isBounded_unitBall2 (by omega) (by omega) Xh 0 0 vh -
          1 * galerkinGradForm Xh s1.1.1 vh - 0 * galerkinGradForm Xh 0 vh -
          divPressureBilin unitBall2 vh.1 s1.2.1.1 -
          0 * 1 * galerkinGradForm Xh ((3 : ℝ) • s1.1.1 - (4 : ℝ) • st.1.2 + st.1.1) vh +
          ⟪(0 : L2Vec unitBall2), sobolevH10VecValueL vh.1⟫_ℝ := fun vh ↦ by
    have hmv := hm1 vh
    simp only [effBDF2VelocityBilin_apply, galerkinDivPressureBilin_apply,
      inner_zero_left, zero_add, zero_mul, sub_zero] at hmv
    have hL : galerkinL2Form Xh (bdf2Diff 1 st.1.1 st.1.2 s1.1.1) vh =
        (3 / (2 * (1 : ℝ))) * galerkinL2Form Xh s1.1.1 vh -
          (2 / (1 : ℝ)) * galerkinL2Form Xh st.1.2 vh +
          (1 / (2 * (1 : ℝ))) * galerkinL2Form Xh st.1.1 vh := by
      simp only [bdf2Diff_def, LinearMap.map_smul, LinearMap.map_add, LinearMap.map_sub,
        LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul]
      ring
    simp only [neg_zero, zero_mul, one_mul, mul_zero, sub_zero, inner_zero_left, add_zero, hL]
    linear_combination hmv
  have halgp2 : ∀ χh : Xh,
      galerkinL2Form Xh (bdf2Diff 1 st.2.1 st.2.2 s1.1.2) χh =
        0 * galerkinTemamForm isBounded_unitBall2 (by omega) (by omega) Xh 0 0 χh -
          0 * galerkinTemamForm isBounded_unitBall2 (by omega) (by omega) Xh 0 0 χh -
          1 * galerkinGradForm Xh s1.1.2 χh - 0 * galerkinGradForm Xh 0 χh -
          divPressureBilin unitBall2 χh.1 s1.2.2.1 -
          0 * 1 * galerkinGradForm Xh ((3 : ℝ) • s1.1.2 - (4 : ℝ) • st.2.2 + st.2.1) χh +
          ⟪(0 : L2Vec unitBall2), sobolevH10VecValueL χh.1⟫_ℝ := fun χh ↦ by
    have hiv := hi1 χh
    simp only [effBDF2MagneticBilin_apply, galerkinDivPressureBilin_apply,
      inner_zero_left, zero_add, zero_mul, sub_zero] at hiv
    have hL : galerkinL2Form Xh (bdf2Diff 1 st.2.1 st.2.2 s1.1.2) χh =
        (3 / (2 * (1 : ℝ))) * galerkinL2Form Xh s1.1.2 χh -
          (2 / (1 : ℝ)) * galerkinL2Form Xh st.2.2 χh +
          (1 / (2 * (1 : ℝ))) * galerkinL2Form Xh st.2.1 χh := by
      simp only [bdf2Diff_def, LinearMap.map_smul, LinearMap.map_add, LinearMap.map_sub,
        LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul]
      ring
    simp only [zero_mul, one_mul, sub_zero, inner_zero_left, add_zero, hL]
    linear_combination hiv
  rw [isAlgoBDFDStep_iff]
  refine ⟨halgp1, hu1, halgp2, hB1, by simp [quadraticGPAVPair_F], ?_⟩
  have hu_c := halgp1 s1.1.1
  have hB_c := halgp2 s1.1.2
  have hg1 := galerkinGradForm_self_eq_formNorm_sq Xh s1.1.1
  have hg2 := galerkinGradForm_self_eq_formNorm_sq Xh s1.1.2
  simp only [quadraticGPAVPair_F, zero_pow two_ne_zero, sub_self, zero_div,
    neg_zero, zero_mul, one_mul, zero_add, sub_zero, mul_zero,
    inner_zero_left, abs_zero, weakForcingPairing_zero,
    discreteDissipation_def] at hu_c hB_c hg1 hg2 ⊢
  linear_combination -hu_c - hB_c + hg1 + hg2

private lemma err3StepFn_isStep
    (Xh : Submodule ℝ (SobolevH10Vec unitBall2)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
    [CompleteSpace Xh] [CompleteSpace Qh] {β : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β)
    (st : (Xh × Xh) × (Xh × Xh)) :
    let out := err3StepFn Xh Qh hBB st
    IsAlgoBDFDStep isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
      Xh Qh quadraticGPAVPair 1 1 1 0 0 1 1 0 1 0 1 1 0 0 0
      st.1.1 st.1.2 out.1.1.2 st.2.1 st.2.2 out.1.2.2
      0 0 0 0 0 0 out.2.1 out.2.2 0 0 0 :=
  err3Step_isAlgoBDFDStep Xh Qh st (err3Sol Xh Qh hBB st) (err3Sol_spec Xh Qh hBB st)

/-- Case-1 counterexample for `MHD_submit.tex`, line 643: for `quadraticGPAVPair` (`F(χ) = χ²`)
and `R*^{1/2}_{j,h} = 0`, `(R*^{n+3/2})² = 0` at every timestep, falsifying the strict positivity
assertion `0 < F(R_j^{n+3/2})` in `\eqref{FineqBDF}`. -/
theorem erratum3_quadratic_gpav_strict_pos_counterexample :
    ∃ (Xh : Submodule ℝ (SobolevH10Vec unitBall2))
      (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2))
      (s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ)
      (u B uTilde BTilde uBarNext BBarNext uBarHalfNext BBarHalfNext : ℕ → Xh)
      (p lam : ℕ → Qh) (rStar xi : ℕ → ℝ),
      0 < s ∧ 0 < C₀ ∧ 0 < dt ∧ 0 < νBar ∧ 0 < γBar ∧ 0 < νj ∧ 0 < γj ∧
      u 0 ≠ 0 ∧ B 0 ≠ 0 ∧
      (∀ n : ℕ, IsAlgoBDFDStep isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
        Xh Qh quadraticGPAVPair s C₀ dt α αM h νBar νPrime γBar γPrime νj γj 0 0 0
        (u n) (u (n + 1)) (u (n + 2)) (B n) (B (n + 1)) (B (n + 2))
        (uTilde n) (BTilde n) (uBarNext n) (BBarNext n) (uBarHalfNext n) (BBarHalfNext n)
        (p n) (lam n) (rStar n) (rStar (n + 1)) (xi n)) ∧
      (∀ n : ℕ, quadraticGPAVPair.F (rStar (n + 1)) = 0 ∧
        ¬ (0 < quadraticGPAVPair.F (rStar (n + 1)))) := by
  obtain ⟨Xh, Qh, β, hFX, hFQ, _, _, _, hBB, u₀, hu₀_ne, _⟩ := witness_exists_lbb_pair
  have : FiniteDimensional ℝ Xh := hFX
  have : FiniteDimensional ℝ Qh := hFQ
  have : CompleteSpace Xh := FiniteDimensional.completeSpace ℝ Xh
  have : CompleteSpace Qh := FiniteDimensional.completeSpace ℝ Qh
  let traj : ℕ → ((Xh × Xh) × (Xh × Xh)) × (Qh × Qh) :=
    Nat.rec (((u₀, u₀), (u₀, u₀)), (0, 0)) (fun _ curr ↦ err3StepFn Xh Qh hBB curr.1)
  let u : ℕ → Xh := fun n ↦ match n with | 0 => u₀ | k + 1 => (traj k).1.1.2
  let B : ℕ → Xh := fun n ↦ match n with | 0 => u₀ | k + 1 => (traj k).1.2.2
  let p : ℕ → Qh := fun n ↦ (traj (n + 1)).2.1
  let lam : ℕ → Qh := fun n ↦ (traj (n + 1)).2.2
  have hu_prev : ∀ n : ℕ, u n = (traj n).1.1.1 := fun n ↦ by cases n <;> rfl
  have hB_prev : ∀ n : ℕ, B n = (traj n).1.2.1 := fun n ↦ by cases n <;> rfl
  have hstep : ∀ n : ℕ, IsAlgoBDFDStep isBounded_unitBall2 (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
      Xh Qh quadraticGPAVPair 1 1 1 0 0 1 1 0 1 0 1 1 0 0 0
      (u n) (u (n + 1)) (u (n + 2)) (B n) (B (n + 1)) (B (n + 2))
      0 0 0 0 0 0 (p n) (lam n) 0 0 0 := fun n ↦ by
    rw [hu_prev n, hB_prev n]
    exact err3StepFn_isStep Xh Qh hBB (traj n).1
  have hzero := bdf2_quadratic_zero_eq_zero hstep zero_lt_one zero_le_one zero_lt_one
    zero_le_one zero_le_one rfl
  refine ⟨Xh, Qh, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, u, B,
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, p, lam,
    fun _ ↦ 0, fun _ ↦ 0,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    hu₀_ne, hu₀_ne, hstep, fun n ↦ ?_⟩
  have hrn := (hzero (n + 1)).1
  rw [quadraticGPAVPair_F, hrn, zero_pow two_ne_zero]
  exact ⟨rfl, lt_irrefl 0⟩

end DiscreteDiscrepancies

end Papers.arxiv_2209_02853

end
