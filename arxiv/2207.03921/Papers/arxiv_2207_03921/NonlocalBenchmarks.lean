module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manuel Klar, Christian Vollmann, Volker Schulz, "nlfem: A flexible 2d FEM Code for Nonlocal
Convection--Diffusion and Mechanics", arXiv:2207.03921 (v1), https://arxiv.org/abs/2207.03921.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_03921.BallApproximations
public import Papers.arxiv_2207_03921.InfinityBallLimit
public import Papers.arxiv_2207_03921.ManufacturedExamples
public import Papers.arxiv_2207_03921.NonlocalOperator

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Strong- and Weak-Form Bridges for the Section 3 Manufactured-Solution Benchmarks

This module connects the Section 3 analytical manufactured-solution benchmarks
(`ManufacturedExamples`, `InfinityBallLimit`) directly to the Section 2.1 strong and weak nonlocal
operators (`NonlocalOperator.puncturedNonlocalOp`, `NonlocalOperator.nonlocalOpPV`,
`NonlocalOperator.nonlocalOp`, `NonlocalOperator.weakBilinearForm`,
`NonlocalOperator.IsWeakNonlocalDirichletSol`, `NonlocalOperator.HasWeakSingularity`) and Section
2.2 ball definitions (`BallApproximations.euclideanBall`, `BallApproximations.inftyBall`) on the
compact benchmark domain `benchmarkBaseRect δ = [-δ, 1/2 + δ]²`.

## Main declarations

- `Papers.«arxiv-2207.03921».benchmarkBaseRect`,
  `Papers.«arxiv-2207.03921».benchmarkBaseRect_def`,
  `Papers.«arxiv-2207.03921».benchmarkBaseDomain_eq_benchmarkBaseRect`: the compact benchmark
  base domain `[-δ, 1/2 + δ]²`.
- `Papers.«arxiv-2207.03921».fracMatrixKernel`,
  `Papers.«arxiv-2207.03921».hasWeakSingularity_fracMatrixKernel`,
  `Papers.«arxiv-2207.03921».puncturedNonlocalOp_fracMatrixKernel_manufacturedSol_eq`,
  `Papers.«arxiv-2207.03921».nonlocalOpPV_fracMatrixKernel_manufacturedSol_eq`,
  `Papers.«arxiv-2207.03921».weakBilinearForm_fracMatrixKernel_manufacturedSol_eq`,
  `Papers.«arxiv-2207.03921».isWeakNonlocalDirichletSol_fracMatrixKernel_manufacturedSol`:
  weak-singularity verification, strong-form PDE satisfaction `-L^s_δ u = f` on `(0, 1/2)²`,
  weak-form satisfaction on `[-δ, 1/2 + δ]²`, and full `IsWeakNonlocalDirichletSol` membership for
  the truncated fractional diffusion benchmark (Section 3.1).
- `Papers.«arxiv-2207.03921».hasWeakSingularity_peridynamicKernel`,
  `Papers.«arxiv-2207.03921».nonlocalOp_peridynamicKernel_manufacturedSol_eq`,
  `Papers.«arxiv-2207.03921».nonlocalOpPV_peridynamicKernel_manufacturedSol_eq`,
  `Papers.«arxiv-2207.03921».weakBilinearForm_peridynamicKernel_manufacturedSol_eq`,
  `Papers.«arxiv-2207.03921».isWeakNonlocalDirichletSol_peridynamicKernel_manufacturedSol`:
  weak-singularity verification, strong-form PDE satisfaction `-P_δ u = f`, weak-form satisfaction
  on `[-δ, 1/2 + δ]²`, and full `IsWeakNonlocalDirichletSol` membership for the bond-based
  peridynamics benchmark (Section 3.2).
- `Papers.«arxiv-2207.03921».inftyBox_eq_inftyBall`,
  `Papers.«arxiv-2207.03921».inftyMatrixKernel`,
  `Papers.«arxiv-2207.03921».hasWeakSingularity_inftyMatrixKernel`,
  `Papers.«arxiv-2207.03921».nonlocalOp_inftyMatrixKernel_manufacturedSol_eq`,
  `Papers.«arxiv-2207.03921».nonlocalOpPV_inftyMatrixKernel_manufacturedSol_eq`,
  `Papers.«arxiv-2207.03921».tendsto_nonlocalOp_inftyDiff_manufacturedSol`,
  `Papers.«arxiv-2207.03921».tendsto_nonlocalOpPV_inftyDiff_manufacturedSol`: weak-singularity
  verification, strong-operator identity, and vanishing-horizon local limit `δ → 0⁺` for the
  infinity-ball diffusion benchmark (Section 3.3).

## Source correspondence

Connects Sections 2.1–2.2 (`\label{assump:kernelFunction}`, `\label{eq:defiKernel}`,
`\label{def:strongL}`, `\label{def:weakL}`, `\label{prob:weakNonlocalDirichlet}`,
`\label{def:inftyBall}`) with Section 3 (`\label{sec:numerics}`, `\label{op:truncatedFractional}`,
`\label{op:peridynamics}`, `\label{op:infinity}`) of Klar, Vollmann, and Schulz
(`arXiv:2207.03921v1`).

## Formalization notes

None (all Section 3 strong-form evaluations here include the leading factor of `2` from
`\label{def:strongL}`).
-/

@[expose] public section

namespace Papers.arxiv_2207_03921

open Filter MeasureTheory Set
open scoped Topology

/-! ### Common benchmark base domain `[-δ, 1/2 + δ]²` -/

/-- The compact 2D benchmark base domain `[-δ, 1/2 + δ]²`. -/
def benchmarkBaseRect (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Set.Icc (-δ) (1 / 2 + δ) ∧ y 1 ∈ Set.Icc (-δ) (1 / 2 + δ)}

lemma benchmarkBaseRect_def (δ : ℝ) :
    benchmarkBaseRect δ =
      {y | y 0 ∈ Set.Icc (-δ) (1 / 2 + δ) ∧ y 1 ∈ Set.Icc (-δ) (1 / 2 + δ)} := rfl

/-- At horizon `δ = 1 / 10`, `benchmarkBaseRect (1 / 10)` coincides with `benchmarkBaseDomain`. -/
theorem benchmarkBaseDomain_eq_benchmarkBaseRect :
    benchmarkBaseDomain = benchmarkBaseRect (1 / 10) := by
  ext y
  simp only [benchmarkBaseDomain_def, benchmarkBaseRect_def, Set.mem_ofPred_eq]
  norm_num

private lemma measurableSet_benchmarkBaseRect (δ : ℝ) : MeasurableSet (benchmarkBaseRect δ) :=
  (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
    (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable)

private lemma isCompact_benchmarkBaseRect (δ : ℝ) : IsCompact (benchmarkBaseRect δ) := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  have himg : benchmarkBaseRect δ =
      e.symm '' Set.pi Set.univ ![Set.Icc (-δ) (1 / 2 + δ), Set.Icc (-δ) (1 / 2 + δ)] := by
    ext y
    simp only [benchmarkBaseRect_def, Set.mem_image, Set.mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_ofPred_eq]
    exact ⟨fun hy ↦ ⟨e y, hy, e.symm_apply_apply y⟩, fun ⟨z, hz, hzx⟩ ↦ hzx ▸ hz⟩
  rw [himg]
  refine (isCompact_univ_pi fun i ↦ ?_).image e.symm.continuous
  fin_cases i <;> exact isCompact_Icc

private lemma euclideanBall_subset_benchmarkBaseRect {δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareDomain) :
    euclideanBall δ x ⊆ benchmarkBaseRect δ := by
  intro y hy
  have hy_inf : y ∈ inftyBall δ x := euclideanBall_subset_inftyBall δ x hy
  rw [mem_inftyBall_iff] at hy_inf
  have h0 := abs_sub_le_iff.mp (hy_inf 0)
  have h1 := abs_sub_le_iff.mp (hy_inf 1)
  exact ⟨⟨by linarith [hx.1.1, h0.2], by linarith [hx.1.2, h0.1]⟩,
    ⟨by linarith [hx.2.1, h1.2], by linarith [hx.2.2, h1.1]⟩⟩

private lemma inftyBox_subset_benchmarkBaseRect {δ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareDomain) :
    inftyBox δ x ⊆ benchmarkBaseRect δ := by
  intro y hy
  rw [mem_inftyBox_iff] at hy
  have h0 := abs_sub_le_iff.mp hy.1
  have h1 := abs_sub_le_iff.mp hy.2
  exact ⟨⟨by linarith [hx.1.1, h0.2], by linarith [hx.1.2, h0.1]⟩,
    ⟨by linarith [hx.2.1, h1.2], by linarith [hx.2.2, h1.1]⟩⟩

private lemma measurableSet_unitSquareDomain : MeasurableSet unitSquareDomain :=
  (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
    (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 1).measurable)

private lemma unitSquareDomain_subset_benchmarkBaseRect {δ : ℝ} (hδ : 0 ≤ δ) :
    unitSquareDomain ⊆ benchmarkBaseRect δ := by
  intro x hx
  exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
    ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩

private lemma integrableOn_of_mem_nonlocalEnergySpace {n : ℕ} {δ : ℝ}
    {C : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ}
    (hv : v ∈ nonlocalEnergySpace (benchmarkBaseRect δ) C) :
    IntegrableOn v (benchmarkBaseRect δ) volume := by
  have hfin : volume (benchmarkBaseRect δ) ≠ ⊤ :=
    (isCompact_benchmarkBaseRect δ).measure_lt_top.ne
  refine Integrable.mono'
    (g := fun x ↦ (1 : ℝ) + ∑ i : Fin n, (v x i) ^ 2)
    ((integrableOn_const hfin).add hv.2.1) hv.1 (Eventually.of_forall fun x ↦ ?_)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  have hsq : |v x i| ≤ 1 + (v x i) ^ 2 := by
    have h0 : 0 ≤ (|v x i| - 1) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs] at h0
    nlinarith [abs_nonneg (v x i)]
  have hle : (v x i) ^ 2 ≤ ∑ j : Fin n, (v x j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (v x j)) (Finset.mem_univ i)
  linarith

/-! ### 1. Section 3.1 Truncated Fractional Diffusion Bridge -/

/-- Matrix-valued `1 × 1` fractional diffusion kernel `[[γ^s_δ(x, y)]]`. -/
noncomputable def fracMatrixKernel (s δ : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ fracKernel s δ x y

lemma fracMatrixKernel_def (s δ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    fracMatrixKernel s δ x y = Matrix.of fun _ _ ↦ fracKernel s δ x y := rfl

/-- The truncated fractional diffusion kernel `fracMatrixKernel s δ` satisfies `HasWeakSingularity`
(Assumption 1) on `euclideanBall δ` for every `s ∈ (0, 1)` and `δ : ℝ`. -/
theorem hasWeakSingularity_fracMatrixKernel {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (δ : ℝ) :
    HasWeakSingularity (fracMatrixKernel s δ) (euclideanBall δ) := by
  refine ⟨s, hs, |fracScalingConst s δ|, fun x y _ _ _ ↦ ?_⟩
  simp only [fracMatrixKernel_def, Matrix.of_apply, fracKernel_def, Nat.cast_ofNat]
  by_cases hxy : ‖x - y‖ = 0
  · have hexp : (2 : ℝ) + 2 * s ≠ 0 := by linarith [hs.1]
    rw [hxy, Real.zero_rpow hexp, div_zero, abs_zero, zero_mul]
    exact abs_nonneg _
  · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
    have hpow_pos : 0 < ‖x - y‖ ^ ((2 : ℝ) + 2 * s) := Real.rpow_pos_of_pos hpos _
    rw [abs_div, abs_of_pos hpow_pos, div_mul_cancel₀ _ hpow_pos.ne']

private lemma integrableOn_fracOp_annulus {s ε δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn
      (fun y ↦ (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ) x y).mulVec
          (fun _ ↦ fracDiffManufacturedSol x) -
        (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ) y x).mulVec
          (fun _ ↦ fracDiffManufacturedSol y))
      (benchmarkBaseRect δ \ Metric.closedBall x ε) volume := by
  classical
  have hfin : volume (benchmarkBaseRect δ \ Metric.closedBall x ε) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset)
      (isCompact_benchmarkBaseRect δ).measure_lt_top).ne
  have hmeas_ind : Measurable ((euclideanBall δ x).indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator (isCompact_euclideanBall δ x).measurableSet
  have hcont_u : Continuous fracDiffManufacturedSol := by
    have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) := PiLp.continuous_apply 2 _ 1
    exact ((h0.pow 2).mul h1).add (h1.pow 2)
  have hcont_ker : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ fracKernel s δ x y) :=
    measurable_const.div (((continuous_const.sub continuous_id).norm.measurable).pow_const _)
  have hrew : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ) x y).mulVec
          (fun _ ↦ fracDiffManufacturedSol x) -
        (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ) y x).mulVec
          (fun _ ↦ fracDiffManufacturedSol y)) =
      fun y _ ↦ (euclideanBall δ x).indicator (fun _ ↦ (1 : ℝ)) y *
        (fracKernel s δ x y * (fracDiffManufacturedSol x - fracDiffManufacturedSol y)) := by
    funext y i; fin_cases i
    by_cases hy : y ∈ euclideanBall δ x
    · have hx : x ∈ euclideanBall δ y := (euclideanBall_symm δ x y).mp hy
      have hksym : fracKernel s δ y x = fracKernel s δ x y := by simp [fracKernel_def, norm_sub_rev]
      rw [Pi.sub_apply, truncatedKernel_of_mem _ _ hy, truncatedKernel_of_mem _ _ hx,
        Set.indicator_of_mem hy, one_mul]
      simp [Matrix.mulVec, dotProduct, fracMatrixKernel_def, hksym]; ring
    · rw [Pi.sub_apply, truncatedKernel_of_notMem _ _ hy,
        truncatedKernel_of_notMem _ _ (mt (euclideanBall_symm δ x y).mpr hy),
        Set.indicator_of_notMem hy, zero_mul]; simp
  rw [hrew]
  let R : ℝ := |fracDiffManufacturedSol x| +
    ((|x 0| + max δ 0) ^ 2 * (|x 1| + max δ 0) + (|x 1| + max δ 0) ^ 2)
  let M : ℝ := (|fracScalingConst s δ| / ε ^ ((2 : ℝ) + 2 * s)) * R
  have hR_nonneg : 0 ≤ R := by positivity
  refine Integrable.mono' (g := fun _ ↦ M) (integrableOn_const hfin)
    (Measurable.aestronglyMeasurable (measurable_pi_iff.mpr fun _ ↦
      hmeas_ind.mul (hcont_ker.mul (measurable_const.sub hcont_u.measurable)))) ?_
  rw [ae_restrict_iff' ((measurableSet_benchmarkBaseRect δ).diff measurableSet_closedBall)]
  refine Eventually.of_forall fun y hy ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro _
  by_cases hyB : y ∈ euclideanBall δ x
  · have hy_dist : ε < ‖x - y‖ := by
      have hnot : y ∉ Metric.closedBall x ε := hy.2
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hnot; exact hnot
    have hy_le : ‖x - y‖ ≤ max δ 0 :=
      ((mem_euclideanBall_iff δ x y).mp hyB).trans (le_max_left δ 0)
    have hyi : ∀ i : Fin 2, |y i| ≤ |x i| + max δ 0 := fun i ↦ by
      have hc0 : |x i - y i| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
      have hc : |y i - x i| ≤ max δ 0 := by rw [abs_sub_comm]; exact hc0.trans hy_le
      have hab := abs_add_le (y i - x i) (x i); rw [sub_add_cancel] at hab; linarith
    have huy_le : |fracDiffManufacturedSol y| ≤
        (|x 0| + max δ 0) ^ 2 * (|x 1| + max δ 0) + (|x 1| + max δ 0) ^ 2 := by
      rw [fracDiffManufacturedSol_def]
      refine (abs_add_le _ _).trans (add_le_add ?_ (by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hyi 1) 2))
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hyi 0) 2) (hyi 1)
        (abs_nonneg _) (by positivity)
    have hpow_le : ε ^ ((2 : ℝ) + 2 * s) ≤ ‖x - y‖ ^ ((2 : ℝ) + 2 * s) :=
      Real.rpow_le_rpow hε.le hy_dist.le (by linarith [hs.1])
    have hpow_pos : 0 < ε ^ ((2 : ℝ) + 2 * s) := Real.rpow_pos_of_pos hε _
    have hker_le : |fracKernel s δ x y| ≤ |fracScalingConst s δ| / ε ^ ((2 : ℝ) + 2 * s) := by
      rw [fracKernel_def, abs_div, abs_of_pos (lt_of_lt_of_le hpow_pos hpow_le)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hpow_pos hpow_le
    rw [Set.indicator_of_mem hyB, one_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hker_le ((abs_sub _ _).trans (add_le_add le_rfl huy_le))
      (abs_nonneg _) (by positivity)
  · rw [Set.indicator_of_notMem hyB, zero_mul, Real.norm_eq_abs, abs_zero]
    exact mul_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hε.le _)) hR_nonneg

/-- For `x ∈ (0, 1/2)²` and `0 < ε`, `NonlocalOperator.puncturedNonlocalOp` on
`[-δ, 1/2 + δ]²` with `fracMatrixKernel s δ` truncated by `euclideanBall δ` agrees with
`2 ∫_{B_δ(x) \ B_ε(x)} γ^s_δ(x, y) (u(x) - u(y)) dy`. -/
theorem puncturedNonlocalOp_fracMatrixKernel_manufacturedSol_eq
    {s ε δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareDomain) :
    puncturedNonlocalOp (benchmarkBaseRect δ) (fun r z ↦ Metric.closedBall z r)
        (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ))
        (fun z _ ↦ fracDiffManufacturedSol z) x ε 0 =
      2 * ∫ y in Metric.closedBall x δ \ Metric.closedBall x ε,
        fracKernel s δ x y * (fracDiffManufacturedSol x - fracDiffManufacturedSol y) := by
  have hint := integrableOn_fracOp_annulus (δ := δ) hs hε x
  rw [puncturedNonlocalOp_def, Pi.smul_apply, smul_eq_mul,
    MeasureTheory.eval_integral (fun i ↦ hint.eval i) 0]
  have hsub : Metric.closedBall x δ \ Metric.closedBall x ε ⊆
      benchmarkBaseRect δ \ Metric.closedBall x ε := fun y hy ↦
    ⟨euclideanBall_subset_benchmarkBaseRect hx (by simpa [euclideanBall_def] using hy.1), hy.2⟩
  let f0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    ((truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ) x y).mulVec
        (fun _ ↦ fracDiffManufacturedSol x) -
      (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ) y x).mulVec
        (fun _ ↦ fracDiffManufacturedSol y)) 0
  have hres : (∫ y in benchmarkBaseRect δ \ Metric.closedBall x ε, f0 y) =
      ∫ y in Metric.closedBall x δ \ Metric.closedBall x ε, f0 y := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) (f := f0)
      ((measurableSet_benchmarkBaseRect δ).diff measurableSet_closedBall) hsub fun y hy ↦ ?_
    have hnot : y ∉ euclideanBall δ x := fun hyB ↦
      hy.2 ⟨by simpa [euclideanBall_def] using hyB, hy.1.2⟩
    simp [f0, hnot, mt (euclideanBall_symm δ x y).mpr hnot]
  change 2 * ∫ y in benchmarkBaseRect δ \ Metric.closedBall x ε, f0 y = _
  rw [hres]
  congr 1
  refine setIntegral_congr_fun
    (measurableSet_closedBall.diff measurableSet_closedBall) fun y hy ↦ ?_
  have hyB : y ∈ euclideanBall δ x := by simpa [euclideanBall_def] using hy.1
  have hksym : fracKernel s δ y x = fracKernel s δ x y := by simp [fracKernel_def, norm_sub_rev]
  simp [f0, hyB, (euclideanBall_symm δ x y).mp hyB, Matrix.mulVec, dotProduct, fracMatrixKernel_def,
    hksym]; ring

/-- Strong nonlocal PDE satisfaction on `(0, 1/2)²` via `NonlocalOperator.nonlocalOpPV`:
for `s ∈ (0, 1)`, `δ > 0`, and `x ∈ unitSquareDomain`, the Cauchy principal-value operator
applied to `fracDiffManufacturedSol` equals `fracDiffRhs x`. -/
theorem nonlocalOpPV_fracMatrixKernel_manufacturedSol_eq
    {s δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareDomain) :
    nonlocalOpPV (benchmarkBaseRect δ)
        (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ))
        (fun z _ ↦ fracDiffManufacturedSol z) x =
      fun _ ↦ fracDiffRhs x := by
  have hlim0 : Tendsto (fun ε : ℝ ↦
      puncturedNonlocalOp (benchmarkBaseRect δ) (fun r z ↦ Metric.closedBall z r)
        (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ))
        (fun z _ ↦ fracDiffManufacturedSol z) x ε 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (fracDiffRhs x)) := by
    refine (tendsto_two_mul_fracDiff_manufacturedSol hs hδ x).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    exact (puncturedNonlocalOp_fracMatrixKernel_manufacturedSol_eq hs hε.1 hx).symm
  have hlim : Tendsto
      (puncturedNonlocalOp (benchmarkBaseRect δ) (fun r z ↦ Metric.closedBall z r)
        (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ))
        (fun z _ ↦ fracDiffManufacturedSol z) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (fun _ : Fin 1 ↦ fracDiffRhs x)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    exact hlim0
  exact hlim.limUnder_eq

private lemma continuous_fracDiffManufacturedSol : Continuous fracDiffManufacturedSol := by
  have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) := PiLp.continuous_apply 2 _ 1
  exact ((h0.pow 2).mul h1).add (h1.pow 2)

private lemma fracScalingConst_pos {s δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) :
    0 < fracScalingConst s δ := by
  rw [fracScalingConst_def]
  exact div_pos (by linarith [hs.2]) (mul_pos Real.pi_pos (Real.rpow_pos_of_pos hδ _))

private lemma truncatedFracKernel_entry_nonneg {s δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ) x y 0 0 := by
  by_cases hy : y ∈ euclideanBall δ x
  · rw [truncatedKernel_of_mem _ _ hy, fracMatrixKernel_def, Matrix.of_apply, fracKernel_def]
    exact div_nonneg (fracScalingConst_pos hs hδ).le (Real.rpow_nonneg (norm_nonneg _) _)
  · simp [hy]

private lemma truncatedFracKernel_symm (s δ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ) y x =
      truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ) x y := by
  by_cases hy : y ∈ euclideanBall δ x
  · have hx : x ∈ euclideanBall δ y := (euclideanBall_symm δ x y).mp hy
    rw [truncatedKernel_of_mem _ _ hx, truncatedKernel_of_mem _ _ hy]
    ext i j; simp [fracMatrixKernel_def, fracKernel_def, norm_sub_rev]
  · rw [truncatedKernel_of_notMem _ _ (mt (euclideanBall_symm δ x y).mpr hy),
      truncatedKernel_of_notMem _ _ hy]

private lemma nonlocalIntegrand_truncatedFracKernel (s δ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    nonlocalIntegrand (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ)) u v x y =
      truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ) x y 0 0 *
        ((v x 0 - v y 0) * (u x 0 - u y 0)) := by
  rw [nonlocalIntegrand_def, truncatedFracKernel_symm]
  simp [dotProduct, Matrix.mulVec]; ring

private lemma measurable_truncatedFracKernel_entry (s δ : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ) p.1 p.2 0 0) := by
  classical
  have hball : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      p.2 ∈ euclideanBall δ p.1} := by
    simpa [euclideanBall_def, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using
      (isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
  have hfk : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      fracKernel s δ p.1 p.2) :=
    measurable_const.div (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _)
  have hrew : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ) p.1 p.2 0 0) =
      {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        p.2 ∈ euclideanBall δ p.1}.indicator (fun p ↦ fracKernel s δ p.1 p.2) := by
    funext p
    by_cases hp : p.2 ∈ euclideanBall δ p.1
    · rw [truncatedKernel_of_mem _ _ hp, fracMatrixKernel_def, Matrix.of_apply,
        Set.indicator_of_mem (show p ∈ {p | p.2 ∈ euclideanBall δ p.1} from hp)]
    · rw [truncatedKernel_of_notMem _ _ hp, Matrix.zero_apply,
        Set.indicator_of_notMem (show p ∉ {p | p.2 ∈ euclideanBall δ p.1} from hp)]
  rw [hrew]; exact hfk.indicator hball

private lemma fracDiffManufacturedSol_lipschitz_rect {δ : ℝ} (hδ : 0 < δ)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ benchmarkBaseRect δ) (hy : y ∈ benchmarkBaseRect δ) :
    |fracDiffManufacturedSol x - fracDiffManufacturedSol y| ≤
      (3 * (1 / 2 + δ) ^ 2 + 2 * (1 / 2 + δ)) * ‖x - y‖ := by
  let A : ℝ := 1 / 2 + δ
  have hA : 0 ≤ A := by dsimp only [A]; linarith
  have hx0 : |x 0| ≤ A := abs_le.mpr ⟨by dsimp only [A]; linarith [hx.1.1], hx.1.2⟩
  have hx1 : |x 1| ≤ A := abs_le.mpr ⟨by dsimp only [A]; linarith [hx.2.1], hx.2.2⟩
  have hy0 : |y 0| ≤ A := abs_le.mpr ⟨by dsimp only [A]; linarith [hy.1.1], hy.1.2⟩
  have hy1 : |y 1| ≤ A := abs_le.mpr ⟨by dsimp only [A]; linarith [hy.2.1], hy.2.2⟩
  have hd0 : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hd1 : |x 1 - y 1| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  have hid : fracDiffManufacturedSol x - fracDiffManufacturedSol y =
      (x 0 + y 0) * x 1 * (x 0 - y 0) + (y 0 ^ 2 + x 1 + y 1) * (x 1 - y 1) := by
    simp only [fracDiffManufacturedSol_def]; ring
  have hc1 : |(x 0 + y 0) * x 1| ≤ 2 * A ^ 2 := by
    rw [abs_mul]
    have hsum : |x 0 + y 0| ≤ 2 * A := (abs_add_le _ _).trans (by linarith)
    nlinarith [mul_le_mul hsum hx1 (abs_nonneg _) (by positivity)]
  have hc2 : |y 0 ^ 2 + x 1 + y 1| ≤ A ^ 2 + 2 * A := by
    have hy0_sq : |y 0 ^ 2| ≤ A ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy0 2
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) hy1).trans (by linarith))
  rw [hid]
  have h1 := mul_le_mul hc1 hd0 (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul hc2 hd1 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h1 h2
  have htri := abs_add_le ((x 0 + y 0) * x 1 * (x 0 - y 0)) ((y 0 ^ 2 + x 1 + y 1) * (x 1 - y 1))
  dsimp only [A] at h1 h2
  linarith

private lemma integrableOn_norm_sub_rpow_rect_prod {s δ : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖p.1 - p.2‖ ^ (-2 * s))
      (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ) volume := by
  let μ := volume.restrict (benchmarkBaseRect δ)
  have hfin : volume (benchmarkBaseRect δ) ≠ ⊤ := (isCompact_benchmarkBaseRect δ).measure_lt_top.ne
  have hrect_meas : MeasurableSet (benchmarkBaseRect δ) := measurableSet_benchmarkBaseRect δ
  have hdim : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < -2 * s := by
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]; linarith [hs.2]
  let R : ℝ := 2 + 4 * δ
  have hR : 0 ≤ R := by dsimp only [R]; linarith
  have hsub_ball : ∀ x ∈ benchmarkBaseRect δ, benchmarkBaseRect δ ⊆ Metric.ball x R := by
    intro x hx y hy
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    have h0 : |x 0 - y 0| ≤ 1 / 2 + 2 * δ :=
      abs_le.mpr ⟨by linarith [hx.1.1, hy.1.2], by linarith [hx.1.2, hy.1.1]⟩
    have h1 : |x 1 - y 1| ≤ 1 / 2 + 2 * δ :=
      abs_le.mpr ⟨by linarith [hx.2.1, hy.2.2], by linarith [hx.2.2, hy.2.1]⟩
    have hsq : ‖x - y‖ ^ 2 ≤ (1 + 4 * δ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0sq : (x 0 - y 0) ^ 2 ≤ (1 / 2 + 2 * δ) ^ 2 := by
        rw [← sq_abs (x 0 - y 0)]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      have h1sq : (x 1 - y 1) ^ 2 ≤ (1 / 2 + 2 * δ) ^ 2 := by
        rw [← sq_abs (x 1 - y 1)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      change (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ (1 + 4 * δ) ^ 2; nlinarith
    have hle : ‖x - y‖ ≤ 1 + 4 * δ := by nlinarith [norm_nonneg (x - y)]
    dsimp only [R]; linarith
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖p.1 - p.2‖ ^ (-2 * s)) :=
    ((continuous_fst.sub continuous_snd).norm.measurable).pow_const _
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · rw [ae_restrict_iff' hrect_meas]
    exact Eventually.of_forall fun x hx ↦
      (TauCeti.integrableOn_norm_sub_rpow_ball hdim x (R := R)).mono_set (hsub_ball x hx)
  · let C₀ : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) *
      (R ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) + -2 * s) /
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) + -2 * s))
    refine Integrable.mono' (g := fun _ ↦ C₀) (integrableOn_const hfin)
      hmeas.norm.aestronglyMeasurable.integral_prod_right' ?_
    rw [ae_restrict_iff' hrect_meas]
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hcongr : (∫ y, ‖‖x - y‖ ^ (-2 * s)‖ ∂μ) =
        ∫ y in benchmarkBaseRect δ, ‖x - y‖ ^ (-2 * s) :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
    rw [hcongr]
    calc ∫ y in benchmarkBaseRect δ, ‖x - y‖ ^ (-2 * s)
      _ ≤ ∫ y in Metric.ball x R, ‖x - y‖ ^ (-2 * s) :=
          setIntegral_mono_set (TauCeti.integrableOn_norm_sub_rpow_ball hdim x (R := R))
            (Eventually.of_forall fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (Eventually.of_forall (hsub_ball x hx))
      _ = C₀ := TauCeti.integral_norm_sub_rpow_ball hdim hR x

private lemma fracDiffManufacturedSol_mem_nonlocalEnergySpace {s δ : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) :
    (fun z _ ↦ fracDiffManufacturedSol z) ∈
      nonlocalEnergySpace (benchmarkBaseRect δ)
        (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ)) := by
  have hrect_meas : MeasurableSet (benchmarkBaseRect δ) := measurableSet_benchmarkBaseRect δ
  have hu_cont : Continuous (fun z (_ : Fin 1) ↦ fracDiffManufacturedSol z) :=
    continuous_pi fun _ ↦ continuous_fracDiffManufacturedSol
  have hu_l2 : IntegrableOn (fun x ↦ ∑ _ : Fin 1, (fracDiffManufacturedSol x) ^ 2)
      (benchmarkBaseRect δ) volume := by
    have hc : Continuous (fun x ↦ ∑ _ : Fin 1, (fracDiffManufacturedSol x) ^ 2) := by
      simp only [Fin.sum_univ_one]
      exact continuous_fracDiffManufacturedSol.pow 2
    exact hc.continuousOn.integrableOn_compact (isCompact_benchmarkBaseRect δ)
  have hu_ker : IntegrableOn
      (Function.uncurry (nonlocalIntegrand
        (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ))
        (fun z _ ↦ fracDiffManufacturedSol z) (fun z _ ↦ fracDiffManufacturedSol z)))
      (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ) volume := by
    let L : ℝ := 3 * (1 / 2 + δ) ^ 2 + 2 * (1 / 2 + δ)
    have hL : 0 ≤ L := by dsimp only [L]; positivity
    have hc_pos : 0 < fracScalingConst s δ := fracScalingConst_pos hs hδ
    have haesm : AEStronglyMeasurable
        (Function.uncurry (nonlocalIntegrand
          (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ))
          (fun z _ ↦ fracDiffManufacturedSol z) (fun z _ ↦ fracDiffManufacturedSol z)))
        (volume.restrict (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ)) := by
      have hrew : Function.uncurry (nonlocalIntegrand
            (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ))
            (fun z _ ↦ fracDiffManufacturedSol z) (fun z _ ↦ fracDiffManufacturedSol z)) =
          fun p ↦ truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ) p.1 p.2 0 0 *
            ((fracDiffManufacturedSol p.1 - fracDiffManufacturedSol p.2) *
              (fracDiffManufacturedSol p.1 - fracDiffManufacturedSol p.2)) :=
        funext fun p ↦ nonlocalIntegrand_truncatedFracKernel s δ _ _ p.1 p.2
      rw [hrew]
      have hd : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          fracDiffManufacturedSol p.1 - fracDiffManufacturedSol p.2) :=
        ((continuous_fracDiffManufacturedSol.comp continuous_fst).sub
          (continuous_fracDiffManufacturedSol.comp continuous_snd)).measurable
      exact ((measurable_truncatedFracKernel_entry s δ).mul (hd.mul hd)).aestronglyMeasurable
    refine Integrable.mono'
      ((integrableOn_norm_sub_rpow_rect_prod hs hδ).const_mul (fracScalingConst s δ * L ^ 2))
      haesm ?_
    rw [ae_restrict_iff' (hrect_meas.prod hrect_meas)]
    refine Eventually.of_forall fun p hp ↦ ?_
    rw [Function.uncurry_apply_pair, nonlocalIntegrand_truncatedFracKernel, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (truncatedFracKernel_entry_nonneg hs hδ p.1 p.2)
        (mul_self_nonneg _))]
    by_cases hxy : ‖p.1 - p.2‖ = 0
    · rw [sub_eq_zero.mp (norm_eq_zero.mp hxy), sub_self, mul_zero, mul_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
    · have hpos : 0 < ‖p.1 - p.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
      by_cases hpB : p.2 ∈ euclideanBall δ p.1
      · rw [truncatedKernel_of_mem _ _ hpB, fracMatrixKernel_def, Matrix.of_apply, fracKernel_def]
        have hsq : (fracDiffManufacturedSol p.1 - fracDiffManufacturedSol p.2) *
            (fracDiffManufacturedSol p.1 - fracDiffManufacturedSol p.2) ≤
            L ^ 2 * ‖p.1 - p.2‖ ^ 2 := by
          rw [← sq, ← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _)
            (fracDiffManufacturedSol_lipschitz_rect hδ hp.1 hp.2) 2).trans_eq (by ring)
        have hrpow : ‖p.1 - p.2‖ ^ 2 / ‖p.1 - p.2‖ ^ (2 + 2 * s) = ‖p.1 - p.2‖ ^ (-2 * s) := by
          rw [Real.rpow_add hpos, Real.rpow_two, show (-2 : ℝ) * s = -(2 * s) by ring,
            Real.rpow_neg hpos.le]
          have h2 : ‖p.1 - p.2‖ ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
          have h2s : ‖p.1 - p.2‖ ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
          field_simp
        calc fracScalingConst s δ / ‖p.1 - p.2‖ ^ (2 + 2 * s) *
              ((fracDiffManufacturedSol p.1 - fracDiffManufacturedSol p.2) *
                (fracDiffManufacturedSol p.1 - fracDiffManufacturedSol p.2))
          _ ≤ fracScalingConst s δ / ‖p.1 - p.2‖ ^ (2 + 2 * s) * (L ^ 2 * ‖p.1 - p.2‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq
                (div_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
          _ = fracScalingConst s δ * L ^ 2 * (‖p.1 - p.2‖ ^ 2 / ‖p.1 - p.2‖ ^ (2 + 2 * s)) := by
              ring
          _ = fracScalingConst s δ * L ^ 2 * ‖p.1 - p.2‖ ^ (-2 * s) := by rw [hrpow]
      · rw [truncatedKernel_of_notMem _ _ hpB, Matrix.zero_apply, zero_mul]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
  exact ⟨hu_cont.aestronglyMeasurable, hu_l2, hu_ker⟩

private lemma integrableOn_nonlocalIntegrand_fracMatrixKernel {s δ : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    {v : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ}
    (hv : v ∈ nonlocalEnergySpace (benchmarkBaseRect δ)
      (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ))) :
    IntegrableOn
      (Function.uncurry (nonlocalIntegrand
        (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ))
        (fun z _ ↦ fracDiffManufacturedSol z) v))
      (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ) volume := by
  let C := truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ)
  let u : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun z _ ↦ fracDiffManufacturedSol z
  have hu_mem := fracDiffManufacturedSol_mem_nonlocalEnergySpace hs hδ
  have hv_fst : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ v p.1)
      (volume.restrict (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hv.1.comp_fst
  have hv_snd : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ v p.2)
      (volume.restrict (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hv.1.comp_snd
  have haesm : AEStronglyMeasurable (Function.uncurry (nonlocalIntegrand C u v))
      (volume.restrict (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ)) := by
    have hrew : Function.uncurry (nonlocalIntegrand C u v) =
        fun p ↦ C p.1 p.2 0 0 * ((v p.1 0 - v p.2 0) * (u p.1 0 - u p.2 0)) :=
      funext fun p ↦ nonlocalIntegrand_truncatedFracKernel s δ u v p.1 p.2
    rw [hrew]
    exact (measurable_truncatedFracKernel_entry s δ).aestronglyMeasurable.mul
      ((((continuous_apply 0).comp_aestronglyMeasurable hv_fst).sub
          ((continuous_apply 0).comp_aestronglyMeasurable hv_snd)).mul
        ((continuous_fracDiffManufacturedSol.comp continuous_fst).sub
          (continuous_fracDiffManufacturedSol.comp continuous_snd)).aestronglyMeasurable)
  refine Integrable.mono'
    ((hu_mem.2.2.const_mul (1 / 2 : ℝ)).add (hv.2.2.const_mul (1 / 2 : ℝ))) haesm
    (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
  simp only [Pi.add_apply, Function.uncurry_apply_pair, nonlocalIntegrand_truncatedFracKernel,
    Real.norm_eq_abs]
  have hc : 0 ≤ truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ) x y 0 0 :=
    truncatedFracKernel_entry_nonneg hs hδ x y
  rw [abs_mul, abs_of_nonneg hc, abs_mul]
  have hamgm : |v x 0 - v y 0| * |fracDiffManufacturedSol x - fracDiffManufacturedSol y| ≤
      (1 / 2 : ℝ) * ((fracDiffManufacturedSol x - fracDiffManufacturedSol y) *
          (fracDiffManufacturedSol x - fracDiffManufacturedSol y)) +
        (1 / 2 : ℝ) * ((v x 0 - v y 0) * (v x 0 - v y 0)) := by
    have h0 : 0 ≤ (|fracDiffManufacturedSol x - fracDiffManufacturedSol y| -
        |v x 0 - v y 0|) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs, sq_abs] at h0; nlinarith
  linarith [mul_le_mul_of_nonneg_left hamgm hc]

private lemma integral_punctured_nonlocalIntegrand_fracMatrixKernel {s δ ε : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hε : 0 < ε) (hεδ : ε < δ)
    {v : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ}
    (hv : v ∈ nonlocalConstrainedSpace (benchmarkBaseRect δ)
      (benchmarkBaseRect δ \ unitSquareDomain)
      (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ))) :
    ∫ p in benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ,
        {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | ε < ‖p.1 - p.2‖}.indicator
          (Function.uncurry (nonlocalIntegrand
            (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ))
            (fun z _ ↦ fracDiffManufacturedSol z) v)) p =
      (1 - (ε / δ) ^ (2 - 2 * s)) *
        l2Pairing unitSquareDomain (fun z _ ↦ fracDiffRhs z) v := by
  classical
  let C := truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ)
  let Bε : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun z ↦ euclideanBall δ z \ Metric.closedBall z ε
  let Cε := truncatedKernel (fracMatrixKernel s δ) Bε
  let u : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun z _ ↦ fracDiffManufacturedSol z
  let Eε : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := {p | ε < ‖p.1 - p.2‖}
  have hEε_meas : MeasurableSet Eε :=
    (isOpen_lt continuous_const (continuous_fst.sub continuous_snd).norm).measurableSet
  have hrect_meas : MeasurableSet (benchmarkBaseRect δ) := measurableSet_benchmarkBaseRect δ
  have hΩ : MeasurableSet unitSquareDomain := measurableSet_unitSquareDomain
  have hsub : unitSquareDomain ⊆ benchmarkBaseRect δ :=
    unitSquareDomain_subset_benchmarkBaseRect hδ.le
  have hfin : volume (benchmarkBaseRect δ) ≠ ⊤ := (isCompact_benchmarkBaseRect δ).measure_lt_top.ne
  have hCε_notMem : ∀ x y, y ∉ Metric.closedBall x ε → Cε x y = C x y := by
    intro x y hy
    dsimp only [Cε, C, Bε]
    by_cases hB : y ∈ euclideanBall δ x
    · have hmem : y ∈ (fun z ↦ euclideanBall δ z \ Metric.closedBall z ε) x := ⟨hB, hy⟩
      rw [truncatedKernel_of_mem _ _ hmem, truncatedKernel_of_mem _ _ hB]
    · have hnot : y ∉ (fun z ↦ euclideanBall δ z \ Metric.closedBall z ε) x := fun h ↦ hB h.1
      rw [truncatedKernel_of_notMem _ _ hnot, truncatedKernel_of_notMem _ _ hB]
  have hCε_mem : ∀ x y, y ∈ Metric.closedBall x ε → Cε x y = 0 := fun x y hy ↦
    truncatedKernel_of_notMem _ _ (fun h ↦ h.2 hy)
  have hCε_symm : ∀ x y : EuclideanSpace ℝ (Fin 2), Cε y x = Cε x y := by
    intro x y
    by_cases hball : y ∈ Metric.closedBall x ε
    · rw [hCε_mem x y hball, hCε_mem y x (by simpa [Metric.mem_closedBall, dist_comm] using hball)]
    · rw [hCε_notMem x y hball,
        hCε_notMem y x (by simpa [Metric.mem_closedBall, dist_comm] using hball)]
      exact truncatedFracKernel_symm s δ x y
  have hCε_eq_ind : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      Eε.indicator (Function.uncurry (nonlocalIntegrand C u v)) p =
        nonlocalIntegrand Cε u v p.1 p.2 := by
    intro p
    by_cases hp : p ∈ Eε
    · have h1 : p.2 ∉ Metric.closedBall p.1 ε := by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le]; exact hp
      have h2 : p.1 ∉ Metric.closedBall p.2 ε := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le]; exact hp
      rw [Set.indicator_of_mem hp, Function.uncurry_apply_pair, nonlocalIntegrand_def,
        nonlocalIntegrand_def, hCε_notMem _ _ h1, hCε_notMem _ _ h2]
    · have h1 : p.2 ∈ Metric.closedBall p.1 ε := by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact not_lt.mp hp
      have h2 : p.1 ∈ Metric.closedBall p.2 ε := by
        rw [Metric.mem_closedBall, dist_eq_norm]; exact not_lt.mp hp
      rw [Set.indicator_of_notMem hp, nonlocalIntegrand_def, hCε_mem _ _ h1, hCε_mem _ _ h2]; simp
  have hlhs_eq : (∫ p in benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ,
      Eε.indicator (Function.uncurry (nonlocalIntegrand C u v)) p) =
      weakBilinearForm (benchmarkBaseRect δ) Cε u v := by
    have hprod : IntegrableOn (Eε.indicator (Function.uncurry (nonlocalIntegrand C u v)))
        (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ) (volume.prod volume) := by
      simpa [Measure.volume_eq_prod] using
        (integrableOn_nonlocalIntegrand_fracMatrixKernel hs hδ hv.1).indicator hEε_meas
    rw [Measure.volume_eq_prod, setIntegral_prod _ hprod, weakBilinearForm_def]
    simp_rw [hCε_eq_ind]
  rw [hlhs_eq]
  have hCε_meas : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Cε p.1 p.2 0 0) := by
    have hrew : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ Cε p.1 p.2 0 0) =
        Eε.indicator (fun q ↦ C q.1 q.2 0 0) := by
      funext p
      by_cases hp : p ∈ Eε
      · rw [Set.indicator_of_mem hp, hCε_notMem p.1 p.2 (by
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le]; exact hp)]
      · rw [Set.indicator_of_notMem hp, hCε_mem p.1 p.2 (by
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact not_lt.mp hp)]; rfl
    rw [hrew]; exact (measurable_truncatedFracKernel_entry s δ).indicator hEε_meas
  let Bu : ℝ := (1 / 2 + δ) ^ 3 + (1 / 2 + δ) ^ 2
  let Mε : ℝ := (fracScalingConst s δ / ε ^ ((2 : ℝ) + 2 * s)) * (2 * Bu)
  have hc_pos : 0 < fracScalingConst s δ := fracScalingConst_pos hs hδ
  have hMε_nonneg : 0 ≤ Mε := by dsimp only [Mε, Bu]; positivity
  have hbound_u : ∀ x ∈ benchmarkBaseRect δ, |fracDiffManufacturedSol x| ≤ Bu := by
    intro x hx
    have hx0 : |x 0| ≤ 1 / 2 + δ := abs_le.mpr ⟨by linarith [hx.1.1], hx.1.2⟩
    have hx1 : |x 1| ≤ 1 / 2 + δ := abs_le.mpr ⟨by linarith [hx.2.1], hx.2.2⟩
    rw [fracDiffManufacturedSol_def]
    refine (abs_add_le _ _).trans (add_le_add ?_ (by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx1 2))
    rw [abs_mul, abs_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx0 2) hx1 (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hbound_Cε : ∀ x y : EuclideanSpace ℝ (Fin 2),
      |Cε x y 0 0| ≤ fracScalingConst s δ / ε ^ ((2 : ℝ) + 2 * s) := by
    intro x y
    by_cases hy : y ∈ Bε x
    · have hgt : ε < ‖x - y‖ := by
        have hnot := hy.2
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hnot; exact hnot
      have hpow_pos : 0 < ε ^ ((2 : ℝ) + 2 * s) := Real.rpow_pos_of_pos hε _
      have hpow_le : ε ^ ((2 : ℝ) + 2 * s) ≤ ‖x - y‖ ^ ((2 : ℝ) + 2 * s) :=
        Real.rpow_le_rpow hε.le hgt.le (by linarith [hs.1])
      dsimp only [Cε]
      rw [truncatedKernel_of_mem _ _ hy, fracMatrixKernel_def, Matrix.of_apply, fracKernel_def,
        abs_div, abs_of_pos hc_pos, abs_of_pos (lt_of_lt_of_le hpow_pos hpow_le)]
      exact div_le_div_of_nonneg_left hc_pos.le hpow_pos hpow_le
    · dsimp only [Cε]; rw [truncatedKernel_of_notMem _ _ hy, Matrix.zero_apply, abs_zero]
      exact div_nonneg hc_pos.le (Real.rpow_nonneg hε.le _)
  have hv_int : IntegrableOn v (benchmarkBaseRect δ) volume :=
    integrableOn_of_mem_nonlocalEnergySpace hv.1
  have hint_prod_ε : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        dotProduct (v p.1) ((Cε p.1 p.2).mulVec (u p.1) - (Cε p.2 p.1).mulVec (u p.2)))
      (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ) volume := by
    have hrew : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        dotProduct (v p.1) ((Cε p.1 p.2).mulVec (u p.1) - (Cε p.2 p.1).mulVec (u p.2))) =
        fun p ↦ v p.1 0 * (Cε p.1 p.2 0 0 * (u p.1 0 - u p.2 0)) := by
      funext p; rw [hCε_symm p.1 p.2]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.sub_apply]; ring
    rw [hrew]
    have hv_fst : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ v p.1)
        (volume.restrict (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ)) := by
      rw [Measure.volume_eq_prod,
        ← Measure.prod_restrict]; exact hv_int.aestronglyMeasurable.comp_fst
    have hdu_m : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        u p.1 0 - u p.2 0) :=
      ((continuous_fracDiffManufacturedSol.comp continuous_fst).sub
        (continuous_fracDiffManufacturedSol.comp continuous_snd)).measurable
    have hdom : IntegrableOn
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ Mε * ‖v p.1‖)
        (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ) volume := by
      have hprod := (hv_int.norm.const_mul Mε).mul_prod (integrableOn_const (C := (1 : ℝ)) hfin)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      simpa [mul_one] using hprod
    refine Integrable.mono' hdom (((continuous_apply 0).comp_aestronglyMeasurable hv_fst).mul
      (hCε_meas.mul hdu_m).aestronglyMeasurable) ?_
    rw [ae_restrict_iff' (hrect_meas.prod hrect_meas)]
    refine Eventually.of_forall fun p hp ↦ ?_
    have hv0 : |v p.1 0| ≤ ‖v p.1‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v p.1) 0
    have hdu : |u p.1 0 - u p.2 0| ≤ 2 * Bu :=
      (abs_sub _ _).trans (by linarith [hbound_u p.1 hp.1, hbound_u p.2 hp.2])
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |v p.1 0| * (|Cε p.1 p.2 0 0| * |u p.1 0 - u p.2 0|)
      _ ≤ ‖v p.1‖ * ((fracScalingConst s δ / ε ^ ((2 : ℝ) + 2 * s)) * (2 * Bu)) :=
          mul_le_mul hv0 (mul_le_mul (hbound_Cε p.1 p.2) hdu (abs_nonneg _)
            (div_nonneg hc_pos.le (Real.rpow_nonneg hε.le _))) (by positivity) (norm_nonneg _)
      _ = Mε * ‖v p.1‖ := by dsimp only [Mε]; ring
  have hint_vec_ε : ∀ x ∈ unitSquareDomain,
      IntegrableOn (fun y ↦ (Cε x y).mulVec (u x) - (Cε y x).mulVec (u y))
        (benchmarkBaseRect δ) volume := by
    intro x hx
    have hrew : (fun y ↦ (Cε x y).mulVec (u x) - (Cε y x).mulVec (u y)) =
        fun y _ ↦ Cε x y 0 0 * (u x 0 - u y 0) := by
      funext y i; fin_cases i; rw [Pi.sub_apply, hCε_symm x y]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.mk_zero]; ring
    rw [hrew]
    refine Integrable.mono' (g := fun _ ↦ Mε) (integrableOn_const hfin)
      (Measurable.aestronglyMeasurable (measurable_pi_iff.mpr fun _ ↦
        (hCε_meas.comp (measurable_const.prodMk measurable_id)).mul
          (measurable_const.sub continuous_fracDiffManufacturedSol.measurable))) ?_
    rw [ae_restrict_iff' hrect_meas]
    refine Eventually.of_forall fun y hy ↦ ?_
    rw [pi_norm_le_iff_of_nonneg hMε_nonneg]
    intro _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hbound_Cε x y)
      ((abs_sub _ _).trans (by linarith [hbound_u x (hsub hx), hbound_u y hy]))
      (abs_nonneg _) (div_nonneg hc_pos.le (Real.rpow_nonneg hε.le _))
  rw [weakBilinearForm_eq_strong_pairing unitSquareDomain (benchmarkBaseRect δ) Cε u v
      hsub hΩ hrect_meas hv.2 hint_prod_ε hint_vec_ε, l2Pairing_def, ← integral_const_mul]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  have hop_eq : nonlocalOp (benchmarkBaseRect δ) Cε u x 0 =
      puncturedNonlocalOp (benchmarkBaseRect δ) (fun r z ↦ Metric.closedBall z r) C u x ε 0 := by
    rw [nonlocalOp_def, puncturedNonlocalOp_def, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    congr 1
    have h1 : (∫ y in benchmarkBaseRect δ, ((Cε x y).mulVec (u x) - (Cε y x).mulVec (u y))) =
        ∫ y in benchmarkBaseRect δ \ Metric.closedBall x ε,
          ((Cε x y).mulVec (u x) - (Cε y x).mulVec (u y)) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hrect_meas Set.sdiff_subset ?_
      intro y hy
      have hmem : y ∈ Metric.closedBall x ε := by by_contra hnot; exact hy.2 ⟨hy.1, hnot⟩
      rw [hCε_mem x y hmem, hCε_mem y x (by simpa [Metric.mem_closedBall, dist_comm] using hmem)]
      simp
    have h2 : (∫ y in benchmarkBaseRect δ \ Metric.closedBall x ε,
          ((Cε x y).mulVec (u x) - (Cε y x).mulVec (u y))) =
        ∫ y in benchmarkBaseRect δ \ Metric.closedBall x ε,
          ((C x y).mulVec (u x) - (C y x).mulVec (u y)) :=
      setIntegral_congr_fun (hrect_meas.diff measurableSet_closedBall) fun y hy ↦ by
        rw [hCε_notMem x y hy.2,
          hCε_notMem y x (by simpa [Metric.mem_closedBall, dist_comm] using hy.2)]
    exact congrFun (h1.trans h2) 0
  have heval : nonlocalOp (benchmarkBaseRect δ) Cε u x 0 =
      (1 - (ε / δ) ^ (2 - 2 * s)) * fracDiffRhs x := by
    rw [hop_eq, puncturedNonlocalOp_fracMatrixKernel_manufacturedSol_eq hs hε hx,
      integral_fracKernel_annulus_manufacturedSol hs hε hεδ x, fracDiffRhs_def]; ring
  simp [dotProduct, heval]; ring

/-- Weak-form PDE satisfaction on `[-δ, 1/2 + δ]²` for the Section 3.1 truncated fractional
diffusion manufactured solution: for any `s ∈ (0, 1)`, `δ > 0`, and constrained energy-space test
function `v ∈ nonlocalConstrainedSpace`,
`weakBilinearForm (benchmarkBaseRect δ) (truncatedKernel (fracMatrixKernel s δ) ...) u v` equals
`l2Pairing unitSquareDomain (fun z _ ↦ fracDiffRhs z) v`. -/
theorem weakBilinearForm_fracMatrixKernel_manufacturedSol_eq
    {s δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    (v : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
    (hv : v ∈ nonlocalConstrainedSpace (benchmarkBaseRect δ)
      (benchmarkBaseRect δ \ unitSquareDomain)
      (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ))) :
    weakBilinearForm (benchmarkBaseRect δ)
        (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ))
        (fun z _ ↦ fracDiffManufacturedSol z) v =
      l2Pairing unitSquareDomain (fun z _ ↦ fracDiffRhs z) v := by
  let C := truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ)
  let u : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun z _ ↦ fracDiffManufacturedSol z
  let μP : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    volume.restrict (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ)
  let Φ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    Function.uncurry (nonlocalIntegrand C u v)
  let F : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ε ↦ {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | ε < ‖p.1 - p.2‖}.indicator Φ
  have hΦ_int : Integrable Φ μP := integrableOn_nonlocalIntegrand_fracMatrixKernel hs hδ hv.1
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) μP :=
    Eventually.of_forall fun ε ↦ hΦ_int.aestronglyMeasurable.indicator
      (isOpen_lt continuous_const (continuous_fst.sub continuous_snd).norm).measurableSet
  have hF_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂μP, ‖F ε p‖ ≤ ‖Φ p‖ :=
    Eventually.of_forall fun ε ↦ Eventually.of_forall fun p ↦ norm_indicator_le_norm_self Φ p
  have hF_lim : ∀ᵐ p ∂μP, Tendsto (fun ε ↦ F ε p) (𝓝[>] (0 : ℝ)) (𝓝 (Φ p)) := by
    refine Eventually.of_forall fun p ↦ ?_
    by_cases hp : p.1 = p.2
    · have hΦ0 : Φ p = 0 := by
        dsimp only [Φ, C, u]
        rw [Function.uncurry_apply_pair, nonlocalIntegrand_truncatedFracKernel, hp, sub_self]
        ring
      have hF0 : ∀ ε : ℝ, F ε p = 0 := fun ε ↦ by simp [F, hΦ0]
      simp_rw [hF0, hΦ0]; exact tendsto_const_nhds
    · have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε p = Φ p := by
        filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
        exact Set.indicator_of_mem hε.2 Φ
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htend_lhs : Tendsto (fun ε ↦ ∫ p, F ε p ∂μP) (𝓝[>] (0 : ℝ)) (𝓝 (∫ p, Φ p ∂μP)) :=
    tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖Φ p‖)
      hF_meas hF_bound hΦ_int.norm hF_lim
  have hint_eq : ∫ p, Φ p ∂μP = weakBilinearForm (benchmarkBaseRect δ) C u v := by
    have hprod : IntegrableOn Φ (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ) (volume.prod volume)
      := by
      simpa [μP, IntegrableOn, Measure.volume_eq_prod] using hΦ_int
    simpa [μP, Measure.volume_eq_prod, weakBilinearForm_def, Φ] using setIntegral_prod Φ hprod
  rw [hint_eq] at htend_lhs
  have hfac : Tendsto (fun ε : ℝ ↦ 1 - (ε / δ) ^ (2 - 2 * s)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h2s : 0 < 2 - 2 * s := by linarith [hs.2]
    have hdiv : Tendsto (fun ε : ℝ ↦ ε / δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 / δ)) :=
      (continuous_id.div_const δ).continuousWithinAt.tendsto
    rw [zero_div] at hdiv
    have hc : Tendsto (fun y : ℝ ↦ y ^ (2 - 2 * s)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (2 - 2 * s))) :=
      (Real.continuous_rpow_const h2s.le).continuousAt.tendsto
    rw [Real.zero_rpow h2s.ne'] at hc
    simpa using tendsto_const_nhds.sub (hc.comp hdiv)
  have htend_rhs : Tendsto (fun ε ↦ ∫ p, F ε p ∂μP) (𝓝[>] (0 : ℝ))
      (𝓝 (l2Pairing unitSquareDomain (fun z _ ↦ fracDiffRhs z) v)) := by
    refine (by simpa using hfac.mul tendsto_const_nhds : Tendsto (fun ε : ℝ ↦
        (1 - (ε / δ) ^ (2 - 2 * s)) * l2Pairing unitSquareDomain (fun z _ ↦ fracDiffRhs z) v)
      (𝓝[>] (0 : ℝ)) (𝓝 (l2Pairing unitSquareDomain (fun z _ ↦ fracDiffRhs z) v))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    exact (integral_punctured_nonlocalIntegrand_fracMatrixKernel hs hδ hε.1 hε.2 hv).symm
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Full weak nonlocal Dirichlet solution membership on `[-δ, 1/2 + δ]²` for the Section 3.1
truncated fractional diffusion manufactured solution: `fracDiffManufacturedSol` lies in
`nonlocalEnergySpace` and satisfies the weak variational identity against every constrained
energy-space test function `v ∈ nonlocalConstrainedSpace` for all `s ∈ (0, 1)` and `δ > 0`. -/
theorem isWeakNonlocalDirichletSol_fracMatrixKernel_manufacturedSol
    {s δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) :
    IsWeakNonlocalDirichletSol unitSquareDomain
      (benchmarkBaseRect δ \ unitSquareDomain) (benchmarkBaseRect δ)
      (truncatedKernel (fracMatrixKernel s δ) (euclideanBall δ))
      (fun z _ ↦ fracDiffRhs z) (fun z _ ↦ fracDiffManufacturedSol z)
      (fun z _ ↦ fracDiffManufacturedSol z) :=
  ⟨fracDiffManufacturedSol_mem_nonlocalEnergySpace hs hδ, fun _ _ ↦ rfl,
    fun v hv ↦ weakBilinearForm_fracMatrixKernel_manufacturedSol_eq hs hδ v hv⟩

/-! ### 2. Section 3.2 Bond-Based Peridynamics Bridge -/

/-- The bond-based peridynamics kernel `peridynamicKernel δ` satisfies `HasWeakSingularity`
(Assumption 1) on `euclideanBall δ` whenever `0 < δ`. -/
theorem hasWeakSingularity_peridynamicKernel {δ : ℝ} (hδ : 0 < δ) :
    HasWeakSingularity (peridynamicKernel δ) (euclideanBall δ) := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, peridynamicScalingConst δ * δ ^ 2, ?_⟩
  intro x y i j hy
  have hy_norm : ‖x - y‖ ≤ δ := (mem_euclideanBall_iff δ x y).mp hy
  have hc_nonneg : 0 ≤ peridynamicScalingConst δ := by
    rw [peridynamicScalingConst_def]
    positivity
  have hcoord_i : |(x - y) i| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  have hcoord_j : |(x - y) j| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j
  have hexp : ((2 : ℕ) : ℝ) + 2 * (1 / 2 : ℝ) = 3 := by norm_num
  rw [hexp, peridynamicKernel_def, Matrix.smul_apply, smul_eq_mul, peridynamicTensor_apply]
  by_cases hxy : ‖x - y‖ = 0
  · rw [hxy, zero_pow (by decide), div_zero, mul_zero, abs_zero, zero_mul]
    positivity
  · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
    have hpow3 : 0 < ‖x - y‖ ^ 3 := pow_pos hpos 3
    have hpow_rpow : ‖x - y‖ ^ (3 : ℝ) = ‖x - y‖ ^ 3 := Real.rpow_natCast _ 3
    rw [hpow_rpow, abs_mul, abs_of_nonneg hc_nonneg, abs_div, abs_of_pos hpow3,
      mul_assoc, div_mul_cancel₀ _ hpow3.ne', abs_mul]
    have hsq : |(x - y) i| * |(x - y) j| ≤ ‖x - y‖ ^ 2 := by
      rw [sq]
      exact mul_le_mul hcoord_i hcoord_j (abs_nonneg _) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left
      (hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hy_norm 2)) hc_nonneg

private lemma continuous_peridynamicManufacturedSol : Continuous peridynamicManufacturedSol := by
  rw [continuous_pi_iff]
  intro i
  have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) := PiLp.continuous_apply 2 _ 1
  fin_cases i
  · exact h1.pow 2
  · exact (h0.pow 2).mul h1

private lemma measurable_peridynamicOp_integrand (δ : ℝ) :
    Measurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (truncatedKernel (peridynamicKernel δ) (euclideanBall δ) p.1 p.2).mulVec
            (peridynamicManufacturedSol p.1) -
          (truncatedKernel (peridynamicKernel δ) (euclideanBall δ) p.2 p.1).mulVec
            (peridynamicManufacturedSol p.2)) := by
  classical
  have hball : ∀ a b : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2), Continuous a → Continuous b →
      MeasurableSet {p | b p ∈ euclideanBall δ (a p)} := fun a b ha hb ↦ by
    simpa [euclideanBall_def, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using
      (isClosed_le (ha.sub hb).norm continuous_const).measurableSet
  have hmeas_entry : ∀ a b : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2), Continuous a → Continuous b → ∀ i j : Fin 2,
      Measurable (fun p ↦ peridynamicKernel δ (a p) (b p) i j) := fun a b ha hb i j ↦ by
    simp only [peridynamicKernel_def, Matrix.smul_apply, smul_eq_mul, peridynamicTensor_apply]
    exact measurable_const.mul
      ((((PiLp.continuous_apply 2 _ i).comp (ha.sub hb)).measurable.mul
        ((PiLp.continuous_apply 2 _ j).comp (ha.sub hb)).measurable).div
        (((ha.sub hb).norm.measurable).pow_const 3))
  rw [measurable_pi_iff]
  intro i
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, truncatedKernel_apply]
  have hterm : ∀ a b : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2), Continuous a → Continuous b → ∀ j : Fin 2,
      Measurable (fun p ↦
        (euclideanBall δ (a p)).indicator (fun z ↦ peridynamicKernel δ (a p) z i j) (b p) *
          peridynamicManufacturedSol (a p) j) := fun a b ha hb j ↦
    ((hmeas_entry a b ha hb i j).indicator (hball a b ha hb)).mul
      ((measurable_pi_apply j).comp (continuous_peridynamicManufacturedSol.comp ha).measurable)
  exact ((hterm Prod.fst Prod.snd continuous_fst continuous_snd 0).add
      (hterm Prod.fst Prod.snd continuous_fst continuous_snd 1)).sub
    ((hterm Prod.snd Prod.fst continuous_snd continuous_fst 0).add
      (hterm Prod.snd Prod.fst continuous_snd continuous_fst 1))

private lemma peridynamicOp_integrand_bound {δ R₀ R₁ : ℝ} (hδ : 0 < δ) (hR₀ : 0 ≤ R₀)
    (hR₁ : 0 ≤ R₁) {x : EuclideanSpace ℝ (Fin 2)} (hx0 : |x 0| ≤ R₀) (hx1 : |x 1| ≤ R₁)
    (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |((truncatedKernel (peridynamicKernel δ) (euclideanBall δ) x y).mulVec
        (peridynamicManufacturedSol x) -
      (truncatedKernel (peridynamicKernel δ) (euclideanBall δ) y x).mulVec
        (peridynamicManufacturedSol y)) i| ≤
      peridynamicScalingConst δ *
        ((2 * R₁ + δ) + ((2 * R₀ + δ) * R₁ + (R₀ + δ) ^ 2)) := by
  have hc_nonneg : 0 ≤ peridynamicScalingConst δ := by rw [peridynamicScalingConst_def]; positivity
  by_cases hyB : y ∈ euclideanBall δ x
  · have hxB : x ∈ euclideanBall δ y := (euclideanBall_symm δ x y).mp hyB
    have hksym : peridynamicKernel δ y x = peridynamicKernel δ x y := by
      rw [peridynamicKernel_def, peridynamicKernel_def, ← neg_sub x y, peridynamicTensor_neg]
    rw [truncatedKernel_of_mem _ _ hyB, truncatedKernel_of_mem _ _ hxB, hksym, ← Matrix.mulVec_sub]
    have hy_norm : ‖x - y‖ ≤ δ := (mem_euclideanBall_iff δ x y).mp hyB
    have hzi : ∀ k : Fin 2, |(x - y) k| ≤ ‖x - y‖ := fun k ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) k
    have hu0 : |peridynamicManufacturedSol x 0 - peridynamicManufacturedSol y 0| ≤
        (2 * R₁ + δ) * ‖x - y‖ := by
      have hid : peridynamicManufacturedSol x 0 - peridynamicManufacturedSol y 0 =
          (2 * x 1 - (x - y) 1) * (x - y) 1 := by
        simp only [peridynamicManufacturedSol_def, Matrix.cons_val_zero]
        change (x 1) ^ 2 - (y 1) ^ 2 = (2 * x 1 - (x 1 - y 1)) * (x 1 - y 1); ring
      rw [hid, abs_mul]
      have hf1 : |2 * x 1 - (x - y) 1| ≤ 2 * R₁ + δ := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos two_pos]; linarith [hx1, (hzi 1).trans hy_norm]
      exact mul_le_mul hf1 (hzi 1) (abs_nonneg _) (by positivity)
    have hu1 : |peridynamicManufacturedSol x 1 - peridynamicManufacturedSol y 1| ≤
        ((2 * R₀ + δ) * R₁ + (R₀ + δ) ^ 2) * ‖x - y‖ := by
      have hid : peridynamicManufacturedSol x 1 - peridynamicManufacturedSol y 1 =
          (2 * x 0 - (x - y) 0) * x 1 * (x - y) 0 + y 0 ^ 2 * (x - y) 1 := by
        simp only [peridynamicManufacturedSol_def, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        change (x 0) ^ 2 * x 1 - (y 0) ^ 2 * y 1 =
          (2 * x 0 - (x 0 - y 0)) * x 1 * (x 0 - y 0) + (y 0) ^ 2 * (x 1 - y 1); ring
      rw [hid]
      have hf1 : |2 * x 0 - (x - y) 0| ≤ 2 * R₀ + δ := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos two_pos]; linarith [hx0, (hzi 0).trans hy_norm]
      have hy0 : |y 0| ≤ R₀ + δ := by
        have hsub : |y 0 - x 0| ≤ δ := by rw [abs_sub_comm]; exact (hzi 0).trans hy_norm
        have hab := abs_add_le (y 0 - x 0) (x 0); rw [sub_add_cancel] at hab; linarith
      have ht1 : |(2 * x 0 - (x - y) 0) * x 1 * (x - y) 0| ≤ ((2 * R₀ + δ) * R₁) * ‖x - y‖ := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul hf1 hx1 (abs_nonneg _) (by positivity))
          (hzi 0) (abs_nonneg _) (by positivity)
      have ht2 : |y 0 ^ 2 * (x - y) 1| ≤ (R₀ + δ) ^ 2 * ‖x - y‖ := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy0 2) (hzi 1) (abs_nonneg _)
          (by positivity)
      exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    by_cases hxy0 : ‖x - y‖ = 0
    · have hzero : (peridynamicKernel δ x y).mulVec
          (peridynamicManufacturedSol x - peridynamicManufacturedSol y) = 0 := by
        ext k; simp [Matrix.mulVec, dotProduct, peridynamicKernel_def, peridynamicTensor_apply,
          hxy0]
      rw [hzero, Pi.zero_apply, abs_zero]; positivity
    · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy0)
      have hker : ∀ j : Fin 2, |peridynamicKernel δ x y i j| * ‖x - y‖ ≤
          peridynamicScalingConst δ := fun j ↦ by
        rw [peridynamicKernel_def, Matrix.smul_apply, smul_eq_mul, peridynamicTensor_apply,
          abs_mul, abs_of_nonneg hc_nonneg, abs_div, abs_of_pos (pow_pos hpos 3), mul_assoc]
        have hfac : |(x - y) i * (x - y) j| / ‖x - y‖ ^ 3 * ‖x - y‖ =
            (|(x - y) i| * |(x - y) j|) / ‖x - y‖ ^ 2 := by rw [abs_mul]; field_simp [hpos.ne']
        rw [hfac]
        have hle1 : |(x - y) i| * |(x - y) j| / ‖x - y‖ ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos hpos 2), sq]
          exact mul_le_mul (hzi i) (hzi j) (abs_nonneg _) (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_left hle1 hc_nonneg).trans_eq (mul_one _)
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, Pi.sub_apply, Pi.sub_apply]
      have ht0 := mul_le_mul_of_nonneg_left hu0 (abs_nonneg (peridynamicKernel δ x y i 0))
      have ht1 := mul_le_mul_of_nonneg_left hu1 (abs_nonneg (peridynamicKernel δ x y i 1))
      have hk0 := mul_le_mul_of_nonneg_right (hker 0) (show 0 ≤ 2 * R₁ + δ by positivity)
      have hk1 := mul_le_mul_of_nonneg_right (hker 1)
        (show 0 ≤ (2 * R₀ + δ) * R₁ + (R₀ + δ) ^ 2 by positivity)
      nlinarith
  · rw [truncatedKernel_of_notMem _ _ hyB,
      truncatedKernel_of_notMem _ _ (mt (euclideanBall_symm δ x y).mpr hyB),
      Matrix.zero_mulVec, Matrix.zero_mulVec, sub_self, Pi.zero_apply, abs_zero]; positivity

private lemma integrableOn_peridynamicOp_rect {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn
      (fun y ↦ (truncatedKernel (peridynamicKernel δ) (euclideanBall δ) x y).mulVec
          (peridynamicManufacturedSol x) -
        (truncatedKernel (peridynamicKernel δ) (euclideanBall δ) y x).mulVec
          (peridynamicManufacturedSol y))
      (benchmarkBaseRect δ) volume := by
  have hfin : volume (benchmarkBaseRect δ) ≠ ⊤ := (isCompact_benchmarkBaseRect δ).measure_lt_top.ne
  have hc_nonneg : 0 ≤ peridynamicScalingConst δ := by
    rw [peridynamicScalingConst_def]; positivity
  let M : ℝ := peridynamicScalingConst δ *
    ((2 * |x 1| + δ) + ((2 * |x 0| + δ) * |x 1| + (|x 0| + δ) ^ 2))
  have hM_nonneg : 0 ≤ M := by dsimp only [M]; positivity
  refine Integrable.mono' (g := fun _ ↦ M) (integrableOn_const hfin)
    ((measurable_peridynamicOp_integrand δ).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun y ↦ ?_
  rw [pi_norm_le_iff_of_nonneg hM_nonneg]
  intro i
  rw [Real.norm_eq_abs]
  exact peridynamicOp_integrand_bound hδ (abs_nonneg _) (abs_nonneg _) le_rfl le_rfl y i

/-- For `δ > 0` and `x ∈ (0, 1/2)²`, the Bochner strong nonlocal operator
`NonlocalOperator.nonlocalOp` on `[-δ, 1/2 + δ]²` with `peridynamicKernel δ` truncated by
`euclideanBall δ` satisfies `-P_δ u(x) = peridynamicRhs x`. -/
theorem nonlocalOp_peridynamicKernel_manufacturedSol_eq
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareDomain) :
    nonlocalOp (benchmarkBaseRect δ) (truncatedKernel (peridynamicKernel δ) (euclideanBall δ))
        peridynamicManufacturedSol x =
      peridynamicRhs x := by
  rw [nonlocalOp_def]
  have hsub : Metric.closedBall x δ ⊆ benchmarkBaseRect δ := by
    simpa [euclideanBall_def] using euclideanBall_subset_benchmarkBaseRect hx
  let f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun y ↦
    (truncatedKernel (peridynamicKernel δ) (euclideanBall δ) x y).mulVec
        (peridynamicManufacturedSol x) -
      (truncatedKernel (peridynamicKernel δ) (euclideanBall δ) y x).mulVec
        (peridynamicManufacturedSol y)
  have hres : (∫ y in benchmarkBaseRect δ, f y) = ∫ y in Metric.closedBall x δ, f y := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) (f := f)
      (measurableSet_benchmarkBaseRect δ) hsub ?_
    intro y hy
    have hnot : y ∉ euclideanBall δ x := by simpa [euclideanBall_def] using hy.2
    have hnot' : x ∉ euclideanBall δ y := mt (euclideanBall_symm δ x y).mpr hnot
    simp [f, hnot, hnot']
  have hcongr : (∫ y in Metric.closedBall x δ, f y) =
      ∫ y in Metric.closedBall x δ,
        (peridynamicKernel δ x y).mulVec
          (peridynamicManufacturedSol x - peridynamicManufacturedSol y) := by
    refine setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
    have hyB : y ∈ euclideanBall δ x := by simpa [euclideanBall_def] using hy
    have hxB : x ∈ euclideanBall δ y := (euclideanBall_symm δ x y).mp hyB
    have hksym : peridynamicKernel δ y x = peridynamicKernel δ x y := by
      rw [peridynamicKernel_def, peridynamicKernel_def, ← neg_sub x y, peridynamicTensor_neg]
    simp [f, hyB, hxB, hksym, Matrix.mulVec_sub]
  change (2 : ℝ) • ∫ y in benchmarkBaseRect δ, f y = peridynamicRhs x
  rw [hres, hcongr, two_mul_integral_peridynamic_manufacturedSol hδ x]

/-- For `δ > 0` and `x ∈ (0, 1/2)²`, the Cauchy principal-value operator
`NonlocalOperator.nonlocalOpPV` on `[-δ, 1/2 + δ]²` with `peridynamicKernel δ` truncated by
`euclideanBall δ` also equals `peridynamicRhs x`. -/
theorem nonlocalOpPV_peridynamicKernel_manufacturedSol_eq
    {δ : ℝ} (hδ : 0 < δ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareDomain) :
    nonlocalOpPV (benchmarkBaseRect δ) (truncatedKernel (peridynamicKernel δ) (euclideanBall δ))
        peridynamicManufacturedSol x =
      peridynamicRhs x := by
  rw [nonlocalOpPV_eq_nonlocalOp (by norm_num) (benchmarkBaseRect δ)
      (truncatedKernel (peridynamicKernel δ) (euclideanBall δ)) peridynamicManufacturedSol x
      (integrableOn_peridynamicOp_rect hδ x),
    nonlocalOp_peridynamicKernel_manufacturedSol_eq hδ hx]

private lemma peridynamicOp_integrand_bound_rect {δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ benchmarkBaseRect δ)
    (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |((truncatedKernel (peridynamicKernel δ) (euclideanBall δ) x y).mulVec
        (peridynamicManufacturedSol x) -
      (truncatedKernel (peridynamicKernel δ) (euclideanBall δ) y x).mulVec
        (peridynamicManufacturedSol y)) i| ≤
      peridynamicScalingConst δ *
        ((2 * (1 / 2 + δ) + δ) +
          ((2 * (1 / 2 + δ) + δ) * (1 / 2 + δ) + ((1 / 2 + δ) + δ) ^ 2)) := by
  have hx0 : |x 0| ≤ 1 / 2 + δ := abs_le.mpr ⟨by linarith [hx.1.1], hx.1.2⟩
  have hx1 : |x 1| ≤ 1 / 2 + δ := abs_le.mpr ⟨by linarith [hx.2.1], hx.2.2⟩
  exact peridynamicOp_integrand_bound hδ (by positivity) (by positivity) hx0 hx1 y i

/-- Weak-form PDE satisfaction on `[-δ, 1/2 + δ]²` for the Section 3.2 bond-based peridynamics
manufactured solution: for any `δ > 0` and integrable test function `v` vanishing on
`[-δ, 1/2 + δ]² \ (0, 1/2)²`,
`weakBilinearForm (benchmarkBaseRect δ) (truncatedKernel ...) peridynamicManufacturedSol v`
equals `l2Pairing unitSquareDomain peridynamicRhs v`. -/
theorem weakBilinearForm_peridynamicKernel_manufacturedSol_eq
    {δ : ℝ} (hδ : 0 < δ) (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (hv_int : IntegrableOn v (benchmarkBaseRect δ) volume)
    (hv_zero : ∀ x ∈ benchmarkBaseRect δ \ unitSquareDomain, v x = 0) :
    weakBilinearForm (benchmarkBaseRect δ)
        (truncatedKernel (peridynamicKernel δ) (euclideanBall δ))
        peridynamicManufacturedSol v =
      l2Pairing unitSquareDomain peridynamicRhs v := by
  have hsub : unitSquareDomain ⊆ benchmarkBaseRect δ :=
    unitSquareDomain_subset_benchmarkBaseRect hδ.le
  have hΩ : MeasurableSet unitSquareDomain := measurableSet_unitSquareDomain
  have hrect_meas : MeasurableSet (benchmarkBaseRect δ) := measurableSet_benchmarkBaseRect δ
  have hfin : volume (benchmarkBaseRect δ) ≠ ⊤ := (isCompact_benchmarkBaseRect δ).measure_lt_top.ne
  let C : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    truncatedKernel (peridynamicKernel δ) (euclideanBall δ)
  let M : ℝ := peridynamicScalingConst δ *
    ((2 * (1 / 2 + δ) + δ) +
      ((2 * (1 / 2 + δ) + δ) * (1 / 2 + δ) + ((1 / 2 + δ) + δ) ^ 2))
  have hv_aesm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ v p.1)
      (volume.restrict (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hv_int.aestronglyMeasurable.comp_fst
  have hker_meas := measurable_peridynamicOp_integrand δ
  have hint_prod : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        dotProduct (v p.1)
          ((C p.1 p.2).mulVec (peridynamicManufacturedSol p.1) -
            (C p.2 p.1).mulVec (peridynamicManufacturedSol p.2)))
      (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ) volume := by
    have haesm : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          dotProduct (v p.1)
            ((C p.1 p.2).mulVec (peridynamicManufacturedSol p.1) -
              (C p.2 p.1).mulVec (peridynamicManufacturedSol p.2)))
        (volume.restrict (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ)) := by
      simp only [dotProduct, Fin.sum_univ_two]
      exact (((continuous_apply 0).comp_aestronglyMeasurable hv_aesm).mul
          ((measurable_pi_apply 0).comp hker_meas).aestronglyMeasurable).add
        (((continuous_apply 1).comp_aestronglyMeasurable hv_aesm).mul
          ((measurable_pi_apply 1).comp hker_meas).aestronglyMeasurable)
    have hdom : IntegrableOn
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ (2 * M) * ‖v p.1‖)
        (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ) volume := by
      have hprod := (hv_int.norm.const_mul (2 * M)).mul_prod
        (integrableOn_const (C := (1 : ℝ)) hfin)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      simpa [mul_one] using hprod
    refine Integrable.mono' hdom haesm ?_
    rw [ae_restrict_iff' (hrect_meas.prod hrect_meas)]
    refine Eventually.of_forall fun p hp ↦ ?_
    have hv0 : |v p.1 0| ≤ ‖v p.1‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v p.1) 0
    have hv1 : |v p.1 1| ≤ ‖v p.1‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v p.1) 1
    have hm0 := peridynamicOp_integrand_bound_rect hδ hp.1 p.2 0
    have hm1 := peridynamicOp_integrand_bound_rect hδ hp.1 p.2 1
    rw [Real.norm_eq_abs, dotProduct, Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h0 := mul_le_mul hv0 hm0 (abs_nonneg _) (norm_nonneg _)
    have h1 := mul_le_mul hv1 hm1 (abs_nonneg _) (norm_nonneg _)
    dsimp only [C] at h0 h1 ⊢
    dsimp only [M]
    linarith
  rw [weakBilinearForm_eq_strong_pairing unitSquareDomain (benchmarkBaseRect δ) C
      peridynamicManufacturedSol v hsub hΩ hrect_meas hv_zero hint_prod
      (fun x _ ↦ integrableOn_peridynamicOp_rect hδ x),
    l2Pairing_def]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  rw [nonlocalOp_peridynamicKernel_manufacturedSol_eq hδ hx, dotProduct_comm]

/-- Full weak nonlocal Dirichlet solution membership on `[-δ, 1/2 + δ]²` for the Section 3.2
bond-based peridynamics manufactured solution: `peridynamicManufacturedSol` lies in
`nonlocalEnergySpace` and satisfies the weak variational identity against every constrained
energy-space test function `v ∈ nonlocalConstrainedSpace`. -/
theorem isWeakNonlocalDirichletSol_peridynamicKernel_manufacturedSol
    {δ : ℝ} (hδ : 0 < δ) :
    IsWeakNonlocalDirichletSol unitSquareDomain
      (benchmarkBaseRect δ \ unitSquareDomain) (benchmarkBaseRect δ)
      (truncatedKernel (peridynamicKernel δ) (euclideanBall δ))
      peridynamicRhs peridynamicManufacturedSol peridynamicManufacturedSol := by
  let C := truncatedKernel (peridynamicKernel δ) (euclideanBall δ)
  let u := peridynamicManufacturedSol
  have hcomp_rect : IsCompact (benchmarkBaseRect δ) := isCompact_benchmarkBaseRect δ
  have hrect_meas : MeasurableSet (benchmarkBaseRect δ) := measurableSet_benchmarkBaseRect δ
  have hfin_prod : volume (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hcomp_rect.measure_lt_top.ne hcomp_rect.measure_lt_top.ne
  have hu_cont : Continuous u := continuous_peridynamicManufacturedSol
  have hu_l2 : IntegrableOn (fun x ↦ ∑ i : Fin 2, (u x i) ^ 2) (benchmarkBaseRect δ) volume := by
    have hc : Continuous (fun x ↦ ∑ i : Fin 2, (u x i) ^ 2) := by
      simp only [Fin.sum_univ_two]
      exact (((continuous_apply 0).comp hu_cont).pow 2).add
        (((continuous_apply 1).comp hu_cont).pow 2)
    exact hc.continuousOn.integrableOn_compact hcomp_rect
  have hu_ker : IntegrableOn (Function.uncurry (nonlocalIntegrand C u u))
      (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ) volume := by
    obtain ⟨B, hB⟩ := hcomp_rect.exists_bound_of_continuousOn hu_cont.continuousOn
    let M : ℝ := peridynamicScalingConst δ *
      ((2 * (1 / 2 + δ) + δ) +
        ((2 * (1 / 2 + δ) + δ) * (1 / 2 + δ) + ((1 / 2 + δ) + δ) ^ 2))
    let diff : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ :=
      fun p ↦ (C p.1 p.2).mulVec (u p.1) - (C p.2 p.1).mulVec (u p.2)
    have hker_meas : Measurable diff := measurable_peridynamicOp_integrand δ
    have hdiff_cont : Continuous
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ u p.1 - u p.2) :=
      (hu_cont.comp continuous_fst).sub (hu_cont.comp continuous_snd)
    have haesm : AEStronglyMeasurable (Function.uncurry (nonlocalIntegrand C u u))
        (volume.restrict (benchmarkBaseRect δ ×ˢ benchmarkBaseRect δ)) := by
      have hrew : Function.uncurry (nonlocalIntegrand C u u) =
          fun p ↦ (u p.1 - u p.2) 0 * diff p 0 + (u p.1 - u p.2) 1 * diff p 1 := by
        funext p; simp [Function.uncurry, nonlocalIntegrand_def, dotProduct, Fin.sum_univ_two, diff]
      rw [hrew]
      exact ((((continuous_apply 0).comp hdiff_cont).measurable.mul
            ((measurable_pi_apply 0).comp hker_meas)).add
          (((continuous_apply 1).comp hdiff_cont).measurable.mul
            ((measurable_pi_apply 1).comp hker_meas))).aestronglyMeasurable
    refine Integrable.mono' (g := fun _ ↦ 4 * max B 0 * M) (integrableOn_const hfin_prod) haesm ?_
    rw [ae_restrict_iff' (hrect_meas.prod hrect_meas)]
    refine Eventually.of_forall fun p hp ↦ ?_
    have hdu : ∀ i : Fin 2, |u p.1 i - u p.2 i| ≤ 2 * max B 0 := fun i ↦ by
      have h1 : |u p.1 i| ≤ max B 0 :=
        ((norm_le_pi_norm (u p.1) i).trans (hB p.1 hp.1)).trans (le_max_left B 0)
      have h2 : |u p.2 i| ≤ max B 0 :=
        ((norm_le_pi_norm (u p.2) i).trans (hB p.2 hp.2)).trans (le_max_left B 0)
      exact (abs_sub _ _).trans (by linarith)
    have h0 := mul_le_mul (hdu 0) (peridynamicOp_integrand_bound_rect hδ hp.1 p.2 0)
      (abs_nonneg _) (by positivity)
    have h1 := mul_le_mul (hdu 1) (peridynamicOp_integrand_bound_rect hδ hp.1 p.2 1)
      (abs_nonneg _) (by positivity)
    rw [Function.uncurry_apply_pair, nonlocalIntegrand_def, Real.norm_eq_abs, dotProduct,
      Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    change |u p.1 0 - u p.2 0| * |diff p 0| + |u p.1 1 - u p.2 1| * |diff p 1| ≤ 4 * max B 0 * M
    dsimp only [diff, C, u, M] at h0 h1 ⊢
    linarith
  exact ⟨⟨hu_cont.aestronglyMeasurable, hu_l2, hu_ker⟩, fun _ _ ↦ rfl, fun v hv ↦
    weakBilinearForm_peridynamicKernel_manufacturedSol_eq hδ v
      (integrableOn_of_mem_nonlocalEnergySpace hv.1) hv.2⟩

/-! ### 3. Section 3.3 Infinity-Ball Diffusion Bridge -/

/-- `inftyBox δ x` coincides with `BallApproximations.inftyBall δ x` for `d = 2`. -/
theorem inftyBox_eq_inftyBall (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    inftyBox δ x = inftyBall δ x := by
  ext y
  simp [mem_inftyBox_iff, mem_inftyBall_iff, Fin.forall_fin_two]

/-- Matrix-valued constant kernel `[[c_δ^∞]]` for the 2D infinity-ball diffusion operator. -/
noncomputable def inftyMatrixKernel (δ : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ ↦ Matrix.of fun _ _ ↦ inftyScalingConst δ

lemma inftyMatrixKernel_def (δ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    inftyMatrixKernel δ x y = Matrix.of fun _ _ ↦ inftyScalingConst δ := rfl

/-- The constant infinity-ball kernel `inftyMatrixKernel δ` satisfies `HasWeakSingularity`
(Assumption 1) on `inftyBall δ` whenever `0 ≤ δ`. -/
theorem hasWeakSingularity_inftyMatrixKernel {δ : ℝ} (hδ : 0 ≤ δ) :
    HasWeakSingularity (inftyMatrixKernel δ) (inftyBall δ) := by
  refine hasWeakSingularity_of_bounded (inftyMatrixKernel δ) (inftyBall δ)
    (C := |inftyScalingConst δ|) (R := Real.sqrt 2 * δ) (abs_nonneg _)
    (fun _ _ _ _ _ ↦ by simp [inftyMatrixKernel_def])
    (fun x y hy ↦ by simpa using inftyBall_subset_euclideanBall_mul_sqrt hδ x y hy)

private lemma integrableOn_inftyOp_integrand (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn
      (fun y ↦ (truncatedKernel (inftyMatrixKernel δ) (inftyBall δ) x y).mulVec
          (fun _ ↦ inftyDiffManufacturedSol x) -
        (truncatedKernel (inftyMatrixKernel δ) (inftyBall δ) y x).mulVec
          (fun _ ↦ inftyDiffManufacturedSol y))
      (benchmarkBaseRect δ) volume := by
  classical
  have hfin : volume (benchmarkBaseRect δ) ≠ ⊤ := (isCompact_benchmarkBaseRect δ).measure_lt_top.ne
  have hmeas_ind : Measurable ((inftyBall δ x).indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator (isCompact_inftyBall δ x).measurableSet
  have hu_cont : Continuous inftyDiffManufacturedSol :=
    (Real.continuous_sin.comp (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).mul
      (Real.continuous_sin.comp (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))
  have hrew : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (truncatedKernel (inftyMatrixKernel δ) (inftyBall δ) x y).mulVec
          (fun _ ↦ inftyDiffManufacturedSol x) -
        (truncatedKernel (inftyMatrixKernel δ) (inftyBall δ) y x).mulVec
          (fun _ ↦ inftyDiffManufacturedSol y)) =
      fun y _ ↦ (inftyBall δ x).indicator (fun _ ↦ (1 : ℝ)) y *
        (inftyScalingConst δ * (inftyDiffManufacturedSol x - inftyDiffManufacturedSol y)) := by
    funext y i; fin_cases i
    by_cases hy : y ∈ inftyBall δ x
    · rw [Pi.sub_apply, truncatedKernel_of_mem _ _ hy,
        truncatedKernel_of_mem _ _ ((inftyBall_symm δ x y).mp hy), Set.indicator_of_mem hy, one_mul]
      simp [Matrix.mulVec, dotProduct, inftyMatrixKernel_def]; ring
    · rw [Pi.sub_apply, truncatedKernel_of_notMem _ _ hy,
        truncatedKernel_of_notMem _ _ (mt (inftyBall_symm δ x y).mpr hy),
        Set.indicator_of_notMem hy, zero_mul]; simp
  rw [hrew]
  refine Integrable.mono' (g := fun _ ↦ 2 * |inftyScalingConst δ|) (integrableOn_const hfin)
    (Measurable.aestronglyMeasurable (measurable_pi_iff.mpr fun _ ↦
      hmeas_ind.mul (measurable_const.mul (measurable_const.sub hu_cont.measurable)))) ?_
  refine Eventually.of_forall fun y ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro _
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hind_le : |(inftyBall δ x).indicator (fun _ ↦ (1 : ℝ)) y| ≤ 1 := by
    by_cases hy : y ∈ inftyBall δ x <;> simp [hy]
  have h1 : ∀ z : EuclideanSpace ℝ (Fin 2), |inftyDiffManufacturedSol z| ≤ 1 := fun z ↦ by
    rw [inftyDiffManufacturedSol_def, abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hdiff_le : |inftyDiffManufacturedSol x - inftyDiffManufacturedSol y| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [h1 x, h1 y])
  exact (mul_le_mul hind_le (mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _))
    (by positivity) zero_le_one).trans_eq (by ring)

/-- For `x ∈ (0, 1/2)²`, the Bochner strong nonlocal operator `nonlocalOp` on `[-δ, 1/2 + δ]²`
with `inftyMatrixKernel δ` truncated by `inftyBall δ` coincides with
`2 c_δ^∞ ∫_{B_δ^∞(x)} (u(x) - u(y)) dy`. -/
theorem nonlocalOp_inftyMatrixKernel_manufacturedSol_eq
    (δ : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareDomain) :
    nonlocalOp (benchmarkBaseRect δ) (truncatedKernel (inftyMatrixKernel δ) (inftyBall δ))
        (fun z _ ↦ inftyDiffManufacturedSol z) x 0 =
      2 * inftyScalingConst δ *
        ∫ y in inftyBox δ x, (inftyDiffManufacturedSol x - inftyDiffManufacturedSol y) := by
  have hint := integrableOn_inftyOp_integrand δ x
  rw [nonlocalOp_def, Pi.smul_apply, smul_eq_mul,
    MeasureTheory.eval_integral (fun i ↦ hint.eval i) 0]
  let f0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    ((truncatedKernel (inftyMatrixKernel δ) (inftyBall δ) x y).mulVec
        (fun _ ↦ inftyDiffManufacturedSol x) -
      (truncatedKernel (inftyMatrixKernel δ) (inftyBall δ) y x).mulVec
        (fun _ ↦ inftyDiffManufacturedSol y)) 0
  have hres : (∫ y in benchmarkBaseRect δ, f0 y) = ∫ y in inftyBox δ x, f0 y := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) (f := f0)
      (measurableSet_benchmarkBaseRect δ) (inftyBox_subset_benchmarkBaseRect hx) fun y hy ↦ ?_
    have hnot : y ∉ inftyBall δ x := by rw [← inftyBox_eq_inftyBall]; exact hy.2
    simp [f0, hnot, mt (inftyBall_symm δ x y).mpr hnot]
  change 2 * ∫ y in benchmarkBaseRect δ, f0 y = _
  rw [hres]
  have hcongr : (∫ y in inftyBox δ x, f0 y) =
      ∫ y in inftyBox δ x,
        inftyScalingConst δ * (inftyDiffManufacturedSol x - inftyDiffManufacturedSol y) := by
    refine setIntegral_congr_fun
      (by rw [inftyBox_eq_inftyBall]; exact (isCompact_inftyBall δ x).measurableSet) fun y hy ↦ ?_
    have hyB : y ∈ inftyBall δ x := by rwa [← inftyBox_eq_inftyBall]
    simp [f0, hyB, (inftyBall_symm δ x y).mp hyB, Matrix.mulVec, dotProduct, inftyMatrixKernel_def]
    ring
  rw [hcongr, integral_const_mul, mul_assoc]

/-- For `x ∈ (0, 1/2)²`, the Cauchy principal-value operator `nonlocalOpPV` on `[-δ, 1/2 + δ]²`
with `inftyMatrixKernel δ` truncated by `inftyBall δ` coincides with `nonlocalOp`. -/
theorem nonlocalOpPV_inftyMatrixKernel_manufacturedSol_eq
    (δ : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareDomain) :
    nonlocalOpPV (benchmarkBaseRect δ) (truncatedKernel (inftyMatrixKernel δ) (inftyBall δ))
        (fun z _ ↦ inftyDiffManufacturedSol z) x 0 =
      2 * inftyScalingConst δ *
        ∫ y in inftyBox δ x, (inftyDiffManufacturedSol x - inftyDiffManufacturedSol y) := by
  rw [nonlocalOpPV_eq_nonlocalOp (by norm_num) (benchmarkBaseRect δ)
      (truncatedKernel (inftyMatrixKernel δ) (inftyBall δ))
      (fun z _ ↦ inftyDiffManufacturedSol z) x (integrableOn_inftyOp_integrand δ x),
    nonlocalOp_inftyMatrixKernel_manufacturedSol_eq δ hx]

/-- Asymptotic local limit of `NonlocalOperator.nonlocalOp` on `[-δ, 1/2 + δ]²` for the
infinity-ball constant kernel: for every `x ∈ (0, 1/2)²`, `nonlocalOp ... x 0 → inftyDiffRhs x`
as `δ → 0⁺`. -/
theorem tendsto_nonlocalOp_inftyDiff_manufacturedSol
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareDomain) :
    Tendsto (fun δ : ℝ ↦
        nonlocalOp (benchmarkBaseRect δ) (truncatedKernel (inftyMatrixKernel δ) (inftyBall δ))
          (fun z _ ↦ inftyDiffManufacturedSol z) x 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (inftyDiffRhs x)) :=
  (tendsto_two_mul_inftyDiff_manufacturedSol x).congr fun δ ↦
    (nonlocalOp_inftyMatrixKernel_manufacturedSol_eq δ hx).symm

/-- Asymptotic local limit of `NonlocalOperator.nonlocalOpPV` on `[-δ, 1/2 + δ]²` for the
infinity-ball constant kernel as `δ → 0⁺`. -/
theorem tendsto_nonlocalOpPV_inftyDiff_manufacturedSol
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareDomain) :
    Tendsto (fun δ : ℝ ↦
        nonlocalOpPV (benchmarkBaseRect δ) (truncatedKernel (inftyMatrixKernel δ) (inftyBall δ))
          (fun z _ ↦ inftyDiffManufacturedSol z) x 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (inftyDiffRhs x)) :=
  (tendsto_two_mul_inftyDiff_manufacturedSol x).congr fun δ ↦
    (nonlocalOpPV_inftyMatrixKernel_manufacturedSol_eq δ hx).symm

end Papers.arxiv_2207_03921
