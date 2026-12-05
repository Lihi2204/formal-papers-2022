module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun-Hua Guo, Wen-Wei Lin, Ching-Sung Liu,
"A new modified Newton iteration for computing nonnegative Z-eigenpairs of nonnegative tensors",
arXiv:2207.07772 (v1), https://arxiv.org/abs/2207.07772v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2207_07772.Examples
public import Papers.arxiv_2207_07772.Iterations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Quadratic Convergence of Modified Projected Newton Iteration

Local quadratic convergence of the modified projected Newton iteration (MPNI) for computing
nonnegative `Z`-eigenpairs of nonnegative real cubic tensors (`arXiv:2207.07772v1`), together with
the local quadratic error bound for the bordered Newton step, step-by-step `ℓ₁` error improvement
of MPNI over the unprojected Newton step, and non-degenerate interior and boundary algorithmic
witnesses.

## Main declarations

* `Papers.arxiv_2207_07772.CubicTensor.exists_newtonStepZ_quadratic_bound`:
  local nonsingularity of `zJacobian A` and `pairL1Norm` quadratic step bound for the original
  bordered Newton step `newtonStepZ A` near any root `(x_*, λ_*)` of `zEigenpairMap A` with
  nonsingular bordered Jacobian.
* `Papers.arxiv_2207_07772.CubicTensor.abs_mpniStep_snd_sub_le`,
  `Papers.arxiv_2207_07772.CubicTensor.l1Norm_mpniStep_fst_sub_le`,
  `Papers.arxiv_2207_07772.CubicTensor.pairL1Norm_mpniStep_sub_le_newtonStepZ`:
  step-by-step eigenvalue, eigenvector, and joint `pairL1Norm` error improvement of `mpniStep A`
  over `newtonStepZ A` relative to any nonnegative `Z`-eigenpair of a nonnegative tensor.
* `Papers.arxiv_2207_07772.CubicTensor.mpni_local_quadratic_convergence`,
  `Papers.arxiv_2207_07772.CubicTensor.mpniInitSeq_local_quadratic_convergence`,
  `Papers.arxiv_2207_07772.CubicTensor.mpniInitSeq_local_quadratic_convergence_of_pos`:
  local quadratic convergence of `mpniSeq A` and `mpniInitSeq A` whenever some iterate enters the
  local `pairL1Norm` basin around a nonnegative `Z`-eigenpair with nonsingular bordered Jacobian,
  plus initial-step (`k₀ = 0`) entry near strictly positive `Z`-eigenvectors via
  `Papers.arxiv_2207_07772.CubicTensor.continuousAt_mpniInitLambda`.
* `Papers.arxiv_2207_07772.CubicTensor.example2InitVec`,
  `Papers.arxiv_2207_07772.CubicTensor.mpniInitLambda_example2InitVec`,
  `Papers.arxiv_2207_07772.CubicTensor.mpniInitSeq_example2InitVec_one`,
  `Papers.arxiv_2207_07772.CubicTensor.mpniInitSeq_example2_eq_target_of_two_le`,
  `Papers.arxiv_2207_07772.CubicTensor.exists_example2_mpni_quadratic_witness`:
  explicit positive simplex family on `example2Tensor` where `(x_*, λ_*) = ([1, 0, 0], 0)` has
  singular `λ_* I - T(x_*)`, exact closed-form step-`1` evaluation entering arbitrarily small
  neighborhoods of `([1, 0, 0], 0)`, exact finite-step convergence at `ε = 1 / 20` for all
  `k ≥ 2`, and joint quadratic convergence witnesses.
* `Papers.arxiv_2207_07772.CubicTensor.exists_example1_mpni_quadratic_witness`:
  interior strictly positive simplex witness on `example1Tensor` (`m = 4, n = 2`) entering the
  local basin at `k₀ = 0` and converging quadratically to `(example1Eigenvec, example1Eigenval)`.

## Source correspondence

* `main.tex` (`arXiv:2207.07772v1`):
  - Section 2 (`main.tex:402-430`) -> `exists_newtonStepZ_quadratic_bound`
  - Section 2 (`main.tex:431-437, 474`) -> `abs_mpniStep_snd_sub_le`,
    `l1Norm_mpniStep_fst_sub_le`, `pairL1Norm_mpniStep_sub_le_newtonStepZ`
  - Section 2 (`main.tex:347-360, 387-462`) ->
    `mpni_local_quadratic_convergence`, `mpniInitLambda_nonneg`,
    `mpniInitLambda_eq_of_isZ1Eigenpair`, `continuousAt_mpniInitLambda`,
    `mpniInitSeq_local_quadratic_convergence`, `mpniInitSeq_local_quadratic_convergence_of_pos`
  - Section 2 (`main.tex:299-336, 392-399`) ->
    `example2InitVec`, `example2InitVec_pos`, `l1Norm_example2InitVec`,
    `mpniInitLambda_example2InitVec`, `mpniInitSeq_example2InitVec_one`,
    `mpniInitSeq_example2InitVec_one_ne`, `pairL1Norm_mpniInitSeq_example2InitVec_one_sub`,
    `mpniInitSeq_example2_eq_target_of_two_le`, `exists_example2_mpni_quadratic_witness`,
    `exists_example1_mpni_quadratic_witness`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_07772

open _root_.CubicTensor
open scoped Matrix Matrix.Norms.Elementwise

namespace CubicTensor

/-! ### Private norm-comparison and calculus helpers -/

private lemma norm_le_pairL1Norm {n : ℕ} (w : (Fin n → ℝ) × ℝ) : ‖w‖ ≤ pairL1Norm w := by
  rw [Prod.norm_def, max_le_iff]
  have hw1 : ‖w.1‖ ≤ l1Norm w.1 := by
    refine (pi_norm_le_iff_of_nonneg (l1Norm_nonneg w.1)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, l1Norm_def]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (w.1 j)) (Finset.mem_univ i)
  rw [pairL1Norm_def, Real.norm_eq_abs]
  exact ⟨hw1.trans (le_add_of_nonneg_right (abs_nonneg w.2)),
    le_add_of_nonneg_left (l1Norm_nonneg w.1)⟩

private lemma pairL1Norm_le_mul_norm {n : ℕ} (w : (Fin n → ℝ) × ℝ) :
    pairL1Norm w ≤ (n + 1 : ℝ) * ‖w‖ := by
  have hw1 : l1Norm w.1 ≤ n * ‖w‖ := by
    calc l1Norm w.1 = ∑ i : Fin n, |w.1 i| := l1Norm_def w.1
      _ ≤ ∑ _i : Fin n, ‖w‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm w.1 i).trans (norm_fst_le w)
      _ = n * ‖w‖ := by simp
  have hw2 : |w.2| ≤ ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_snd_le w
  rw [pairL1Norm_def]
  linarith

private lemma norm_sumUnitEquiv {n : ℕ} (w : (Fin n → ℝ) × ℝ) :
    ‖sumUnitEquiv n w‖ = ‖w‖ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr ?_
    rintro (i | ⟨⟩)
    · rw [sumUnitEquiv_apply_inl]
      exact (norm_le_pi_norm w.1 i).trans (norm_fst_le w)
    · rw [sumUnitEquiv_apply_inr]
      exact norm_snd_le w
  · rw [Prod.norm_def, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_, ?_⟩
    · simpa only [sumUnitEquiv_apply_inl] using norm_le_pi_norm (sumUnitEquiv n w) (Sum.inl i)
    · simpa only [sumUnitEquiv_apply_inr] using norm_le_pi_norm (sumUnitEquiv n w) (Sum.inr ())

private lemma norm_mulVec_le_of_entry_le {n : ℕ}
    {M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ a b, |M a b| ≤ B) (u : Fin n ⊕ Unit → ℝ) :
    ‖M *ᵥ u‖ ≤ (n + 1 : ℝ) * B * ‖u‖ := by
  have hnonneg : 0 ≤ (n + 1 : ℝ) * B * ‖u‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun a ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ b : Fin n ⊕ Unit, M a b * u b|
      ≤ ∑ b : Fin n ⊕ Unit, |M a b * u b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin n ⊕ Unit, B * ‖u‖ := Finset.sum_le_sum fun b _ ↦ by
        rw [abs_mul, ← Real.norm_eq_abs (u b)]
        exact mul_le_mul (hM a b) (norm_le_pi_norm u b) (norm_nonneg _) hB
    _ = (n + 1 : ℝ) * B * ‖u‖ := by
        simp [Fintype.card_sum, mul_assoc]

private lemma norm_sub_right_le_of_mem_segment {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {x y w : E} (hw : w ∈ segment ℝ x y) :
    ‖w - y‖ ≤ ‖y - x‖ := by
  rcases hw with ⟨a, b, ha, _hb, hab, rfl⟩
  have hsub : a • x + b • y - y = a • (x - y) := by
    calc a • x + b • y - y = a • x + b • y - (a + b) • y := by rw [hab, one_smul]
      _ = a • (x - y) := by rw [add_smul, smul_sub]; abel
  rw [hsub, norm_smul, Real.norm_of_nonneg ha, norm_sub_rev x y]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

private lemma exists_zJacobian_inv_entry_bound {m n : ℕ} {A : CubicTensor m n ℝ}
    {x_star : Fin n → ℝ} {lam_star : ℝ}
    (hJ : IsUnit (zJacobian A x_star lam_star).det) :
    ∃ δ > 0, δ ≤ 1 ∧ ∃ M_inv ≥ 0, ∀ z ∈ Metric.closedBall (x_star, lam_star) δ,
      IsUnit (zJacobian A z.1 z.2).det ∧
        ∀ a b, |(zJacobian A z.1 z.2)⁻¹ a b| ≤ M_inv := by
  classical
  set z_star : (Fin n → ℝ) × ℝ := (x_star, lam_star)
  set B₁ : Set ((Fin n → ℝ) × ℝ) := Metric.closedBall z_star 1
  have hcont_J : Continuous (fun z : (Fin n → ℝ) × ℝ ↦ zJacobian A z.1 z.2) :=
    (contDiff_zJacobian A).continuous
  have hcont_det : Continuous (fun z : (Fin n → ℝ) × ℝ ↦ |(zJacobian A z.1 z.2).det|) :=
    hcont_J.matrix_det.abs
  set d₀ : ℝ := |(zJacobian A x_star lam_star).det|
  have hd₀_pos : 0 < d₀ := abs_pos.mpr (isUnit_iff_ne_zero.mp hJ)
  have hnhds : {z : (Fin n → ℝ) × ℝ | d₀ / 2 < |(zJacobian A z.1 z.2).det|} ∈ nhds z_star :=
    (isOpen_lt continuous_const hcont_det).mem_nhds (half_lt_self hd₀_pos)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
  let f_adj : ((Fin n → ℝ) × ℝ) → (Fin n ⊕ Unit) → (Fin n ⊕ Unit) → ℝ :=
    fun z a b ↦ (zJacobian A z.1 z.2).adjugate a b
  have hcont_adj : Continuous f_adj :=
    continuous_pi fun a ↦ continuous_pi fun b ↦ hcont_J.matrix_adjugate.matrix_elem a b
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall z_star 1).exists_bound_of_continuousOn hcont_adj.continuousOn
  set M_adj : ℝ := max M₀ 0
  set M_inv : ℝ := (2 / d₀) * M_adj
  have hM_inv_nonneg : 0 ≤ M_inv := by positivity
  refine ⟨min r₀ 1, lt_min hr₀_pos zero_lt_one, min_le_right r₀ 1, M_inv, hM_inv_nonneg, ?_⟩
  intro z hz
  have hz_r₀ : z ∈ Metric.closedBall z_star r₀ :=
    Metric.closedBall_subset_closedBall (min_le_left r₀ 1) hz
  have hz_B₁ : z ∈ B₁ := Metric.closedBall_subset_closedBall (min_le_right r₀ 1) hz
  have hdet_gt : d₀ / 2 < |(zJacobian A z.1 z.2).det| := hr₀_sub hz_r₀
  have hJz : IsUnit (zJacobian A z.1 z.2).det :=
    isUnit_iff_ne_zero.mpr (abs_pos.mp ((half_pos hd₀_pos).trans hdet_gt))
  refine ⟨hJz, fun a b ↦ ?_⟩
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv]
  have hadj : |(zJacobian A z.1 z.2).adjugate a b| ≤ M_adj := by
    have h1 : ‖f_adj z a b‖ ≤ ‖f_adj z‖ :=
      (norm_le_pi_norm (f_adj z a) b).trans (norm_le_pi_norm (f_adj z) a)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((hM₀ z hz_B₁).trans (le_max_left M₀ 0))
  have hinv_le : |(zJacobian A z.1 z.2).det|⁻¹ ≤ 2 / d₀ := by
    rw [← one_div, div_le_div_iff₀ ((half_pos hd₀_pos).trans hdet_gt) hd₀_pos]
    linarith
  exact mul_le_mul hinv_le hadj (abs_nonneg _) (by positivity)

private lemma exists_zEigenpairMap_taylor_bound {m n : ℕ} {A : CubicTensor m n ℝ}
    {z_star : (Fin n → ℝ) × ℝ} (hf : zEigenpairMap A z_star = 0) :
    ∃ L ≥ 0, ∀ z ∈ Metric.closedBall z_star 1,
      ‖fderiv ℝ (zEigenpairMap A) z (z - z_star) - zEigenpairMap A z‖ ≤ L * ‖z - z_star‖ ^ 2 := by
  set B₁ : Set ((Fin n → ℝ) × ℝ) := Metric.closedBall z_star 1
  have hB₁_comp : IsCompact B₁ := isCompact_closedBall z_star 1
  have hB₁_conv : Convex ℝ B₁ := convex_closedBall z_star 1
  set F' := fderiv ℝ (zEigenpairMap A)
  have hcd_F' : ContDiff ℝ 1 F' := (contDiff_zEigenpairMap A).fderiv_right (by decide)
  have hdiff_F' : ∀ w, DifferentiableAt ℝ F' w :=
    fun w ↦ (hcd_F'.differentiable one_ne_zero).differentiableAt
  have hcont_norm : Continuous (fun w ↦ ‖fderiv ℝ F' w‖) :=
    (hcd_F'.continuous_fderiv one_ne_zero).norm
  obtain ⟨L₀, hL₀⟩ := hB₁_comp.exists_bound_of_continuousOn hcont_norm.continuousOn
  set L : ℝ := max L₀ 0
  have hL_nonneg : 0 ≤ L := le_max_right L₀ 0
  have hF'_lip : ∀ {w z}, w ∈ B₁ → z ∈ B₁ → ‖F' w - F' z‖ ≤ L * ‖w - z‖ := fun hw hz ↦
    hB₁_conv.norm_image_sub_le_of_norm_fderiv_le (fun u _ ↦ hdiff_F' u)
      (fun u hu ↦ by
        have h1 := hL₀ u hu
        rw [Real.norm_eq_abs] at h1
        exact ((le_abs_self _).trans h1).trans (le_max_left L₀ 0))
      hz hw
  have hdiff_F : ∀ w, DifferentiableAt ℝ (zEigenpairMap A) w :=
    fun w ↦ ((contDiff_zEigenpairMap A).differentiable (by decide)).differentiableAt
  refine ⟨L, hL_nonneg, fun z hz_B₁ ↦ ?_⟩
  let g : ((Fin n → ℝ) × ℝ) → (Fin n → ℝ) × ℝ := fun w ↦ zEigenpairMap A w - F' z (w - z)
  have hg_fderiv : ∀ w, HasFDerivAt g (F' w - F' z) w := fun w ↦ by
    have hlin : g = fun u ↦ zEigenpairMap A u - (F' z u - F' z z) :=
      funext fun u ↦ by simp [g]
    rw [hlin]
    exact (hdiff_F w).hasFDerivAt.sub ((F' z).hasFDerivAt.sub_const (F' z z))
  have hz_star_B₁ : z_star ∈ B₁ := Metric.mem_closedBall_self zero_le_one
  have hseg_sub : segment ℝ z_star z ⊆ B₁ := hB₁_conv.segment_subset hz_star_B₁ hz_B₁
  have hmv := (convex_segment z_star z).norm_image_sub_le_of_norm_fderiv_le
    (f := g) (C := L * ‖z - z_star‖)
    (fun w _ ↦ (hg_fderiv w).differentiableAt)
    (fun w hw ↦ by
      rw [(hg_fderiv w).fderiv]
      exact (hF'_lip (hseg_sub hw) hz_B₁).trans
        (mul_le_mul_of_nonneg_left (norm_sub_right_le_of_mem_segment hw) hL_nonneg))
    (left_mem_segment ℝ z_star z) (right_mem_segment ℝ z_star z)
  have hsub_g : g z - g z_star = zEigenpairMap A z - F' z (z - z_star) := by
    simp only [g, hf, sub_self, map_zero, sub_zero, zero_sub, ← map_neg, neg_sub]
  rw [hsub_g, norm_sub_rev] at hmv
  simpa only [sq, mul_assoc] using hmv

/-! ### Section 1: Local quadratic step bound for the original bordered Newton iteration -/

section OriginalNewtonBound
variable {m n : ℕ}

/-- Local nonsingularity and quadratic error bound for the original bordered Newton step
`newtonStepZ A`: near any root `(x_star, lam_star)` of `zEigenpairMap A` with nonsingular bordered
Jacobian `zJacobian A x_star lam_star`, there exist `δ > 0` and `c > 0` such that every `z` with
`pairL1Norm (z - (x_star, lam_star)) ≤ δ` has nonsingular `zJacobian A z.1 z.2` and satisfies
`pairL1Norm (newtonStepZ A z - (x_star, lam_star)) ≤ c * pairL1Norm (z - (x_star, lam_star)) ^ 2`.
-/
theorem exists_newtonStepZ_quadratic_bound {A : CubicTensor m n ℝ}
    {x_star : Fin n → ℝ} {lam_star : ℝ}
    (hf : zEigenpairMap A (x_star, lam_star) = 0)
    (hJ : IsUnit (zJacobian A x_star lam_star).det) :
    ∃ δ > 0, ∃ c > 0, ∀ z : (Fin n → ℝ) × ℝ,
      pairL1Norm (z - (x_star, lam_star)) ≤ δ →
        IsUnit (zJacobian A z.1 z.2).det ∧
        pairL1Norm (newtonStepZ A z - (x_star, lam_star)) ≤
          c * pairL1Norm (z - (x_star, lam_star)) ^ 2 := by
  classical
  set z_star : (Fin n → ℝ) × ℝ := (x_star, lam_star)
  obtain ⟨δ, hδ_pos, hδ_le_one, M_inv, hM_inv_nonneg, hinv⟩ :=
    exists_zJacobian_inv_entry_bound hJ
  obtain ⟨L, hL_nonneg, htaylor⟩ := exists_zEigenpairMap_taylor_bound hf
  set c : ℝ := (n + 1 : ℝ) ^ 2 * M_inv * L + 1
  have hc_pos : 0 < c := by positivity
  refine ⟨δ, hδ_pos, c, hc_pos, fun z hz ↦ ?_⟩
  have hz_ball : z ∈ Metric.closedBall z_star δ :=
    Metric.mem_closedBall.mpr ((norm_le_pairL1Norm _).trans hz)
  have hz_B₁ : z ∈ Metric.closedBall z_star 1 :=
    Metric.closedBall_subset_closedBall hδ_le_one hz_ball
  obtain ⟨hJz, hinv_entry⟩ := hinv z hz_ball
  refine ⟨hJz, ?_⟩
  have hrem := htaylor z hz_B₁
  set F' := fderiv ℝ (zEigenpairMap A)
  have hlin_sys : sumUnitEquiv n (newtonStepZ A z - z_star) =
      (zJacobian A z.1 z.2)⁻¹ *ᵥ sumUnitEquiv n (F' z (z - z_star) - zEigenpairMap A z) := by
    have hstep_sub : newtonStepZ A z - z_star = (z - z_star) - newtonCorrection A z := by
      rw [newtonStepZ_def]; abel
    have hmul : zJacobian A z.1 z.2 *ᵥ sumUnitEquiv n (newtonStepZ A z - z_star) =
        sumUnitEquiv n (F' z (z - z_star) - zEigenpairMap A z) := by
      rw [hstep_sub, map_sub, Matrix.mulVec_sub]
      have h1 : zJacobian A z.1 z.2 *ᵥ sumUnitEquiv n (z - z_star) =
          sumUnitEquiv n (F' z (z - z_star)) := by
        simpa only [Prod.mk.eta] using
          zJacobian_mulVec_sumUnitEquiv A z.1 (z - z_star).1 z.2 (z - z_star).2
      have h2 : zJacobian A z.1 z.2 *ᵥ sumUnitEquiv n (newtonCorrection A z) =
          sumUnitEquiv n (zEigenpairMap A z) := by
        simpa only [Prod.mk.eta] using zJacobian_mulVec_newtonCorrection A hJz
      rw [h1, h2, ← map_sub]
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJz, Matrix.one_mulVec]
  have hstep_norm : ‖newtonStepZ A z - z_star‖ ≤
      (n + 1 : ℝ) * M_inv * L * ‖z - z_star‖ ^ 2 := by
    rw [← norm_sumUnitEquiv (newtonStepZ A z - z_star), hlin_sys]
    calc ‖(zJacobian A z.1 z.2)⁻¹ *ᵥ sumUnitEquiv n (F' z (z - z_star) - zEigenpairMap A z)‖
        ≤ (n + 1 : ℝ) * M_inv * ‖sumUnitEquiv n (F' z (z - z_star) - zEigenpairMap A z)‖ :=
          norm_mulVec_le_of_entry_le hM_inv_nonneg hinv_entry _
      _ = (n + 1 : ℝ) * M_inv * ‖F' z (z - z_star) - zEigenpairMap A z‖ := by
          rw [norm_sumUnitEquiv]
      _ ≤ (n + 1 : ℝ) * M_inv * (L * ‖z - z_star‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hrem (by positivity)
      _ = (n + 1 : ℝ) * M_inv * L * ‖z - z_star‖ ^ 2 := by ring
  calc pairL1Norm (newtonStepZ A z - z_star)
      ≤ (n + 1 : ℝ) * ‖newtonStepZ A z - z_star‖ := pairL1Norm_le_mul_norm _
    _ ≤ (n + 1 : ℝ) * ((n + 1 : ℝ) * M_inv * L * ‖z - z_star‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hstep_norm (by positivity)
    _ = ((n + 1 : ℝ) ^ 2 * M_inv * L) * ‖z - z_star‖ ^ 2 := by ring
    _ ≤ ((n + 1 : ℝ) ^ 2 * M_inv * L) * pairL1Norm (z - z_star) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pairL1Norm _) 2
    _ ≤ c * pairL1Norm (z - z_star) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end OriginalNewtonBound

/-! ### Section 2: Step-by-step `ℓ₁` improvement of MPNI over original Newton -/

section StepImprovement
variable {m n : ℕ}

/-- Clamping the scalar Newton update at `0` in `mpniStep A` never increases distance to the
eigenvalue `lam_star` of any nonnegative `Z`-eigenpair of a nonnegative tensor `A`. -/
theorem abs_mpniStep_snd_sub_le {A : CubicTensor m n ℝ} (hA : IsNonneg A)
    {x_star : Fin n → ℝ} {lam_star : ℝ} (heig : IsNonnegZEigenpair A x_star lam_star)
    (z : (Fin n → ℝ) × ℝ) :
    |(mpniStep A z).2 - lam_star| ≤ |(newtonStepZ A z).2 - lam_star| := by
  have hlam : 0 ≤ lam_star := IsNonnegZEigenpair.lam_nonneg heig hA
  rw [mpniStep_snd]
  rcases le_total 0 (newtonStepZ A z).2 with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, zero_sub, abs_neg, abs_of_nonneg hlam,
      abs_of_nonpos (by linarith : (newtonStepZ A z).2 - lam_star ≤ 0)]
    linarith

/-- Whenever `zJacobian A z.1 z.2` is nonsingular, projecting the vector Newton update onto the
nonnegative simplex in `mpniStep A` never increases `ℓ₁` distance to the eigenvector `x_star` of
any nonnegative `Z`-eigenpair. -/
theorem l1Norm_mpniStep_fst_sub_le {A : CubicTensor m n ℝ}
    {x_star : Fin n → ℝ} {lam_star : ℝ} (heig : IsNonnegZEigenpair A x_star lam_star)
    {z : (Fin n → ℝ) × ℝ} (hJ : IsUnit (zJacobian A z.1 z.2).det) :
    l1Norm ((mpniStep A z).1 - x_star) ≤ l1Norm ((newtonStepZ A z).1 - x_star) := by
  have hdot : onesVec n ⬝ᵥ (newtonStepZ A z).1 = 1 :=
    onesVec_dotProduct_newtonStepZ_fst hJ
  have hx_star : 0 ≤ x_star := ((isNonnegZEigenpair_iff A x_star lam_star).mp heig).1
  rw [mpniStep_fst]
  exact l1Norm_simplexPosProj_sub_le hdot hx_star

/-- Whenever `zJacobian A z.1 z.2` is nonsingular, one MPNI step `mpniStep A z` is at least as
close in `pairL1Norm` to any nonnegative `Z`-eigenpair `(x_star, lam_star)` of a nonnegative tensor
`A` as one original Newton step `newtonStepZ A z`. -/
theorem pairL1Norm_mpniStep_sub_le_newtonStepZ {A : CubicTensor m n ℝ} (hA : IsNonneg A)
    {x_star : Fin n → ℝ} {lam_star : ℝ} (heig : IsNonnegZEigenpair A x_star lam_star)
    {z : (Fin n → ℝ) × ℝ} (hJ : IsUnit (zJacobian A z.1 z.2).det) :
    pairL1Norm (mpniStep A z - (x_star, lam_star)) ≤
      pairL1Norm (newtonStepZ A z - (x_star, lam_star)) := by
  rw [pairL1Norm_def, pairL1Norm_def]
  exact add_le_add (l1Norm_mpniStep_fst_sub_le heig hJ) (abs_mpniStep_snd_sub_le hA heig z)

end StepImprovement

/-! ### Section 3: Local quadratic convergence of MPNI -/

section LocalQuadraticConvergence
variable {m n : ℕ}

/-- Local quadratic convergence of the modified projected Newton iteration `mpniSeq A`: for any
nonnegative `Z`-eigenpair `(x_star, lam_star)` of a nonnegative tensor `A` with nonsingular
bordered Jacobian `zJacobian A x_star lam_star`, there exist `δ > 0` and `c > 0` such that whenever
`pairL1Norm (mpniSeq A x₀ lam₀ k₀ - (x_star, lam_star)) < δ` for some `k₀ : ℕ`, all subsequent
bordered Jacobians are nonsingular, all subsequent iterates lie on the nonnegative unit-`ℓ₁`
simplex with nonnegative eigenvalues, the `pairL1Norm` error contracts quadratically at every step
`k ≥ k₀` with super-exponential rate `(c * e_{k₀}) ^ (2 ^ j)`, and `mpniSeq A x₀ lam₀` converges
to `(x_star, lam_star)`. -/
theorem mpni_local_quadratic_convergence {A : CubicTensor m n ℝ} (hA : IsNonneg A)
    {x_star : Fin n → ℝ} {lam_star : ℝ} (heig : IsNonnegZEigenpair A x_star lam_star)
    (hJ : IsUnit (zJacobian A x_star lam_star).det) :
    ∃ δ > 0, ∃ c > 0, ∀ (x₀ : Fin n → ℝ) (lam₀ : ℝ) (k₀ : ℕ),
      pairL1Norm (mpniSeq A x₀ lam₀ k₀ - (x_star, lam_star)) < δ →
        (∀ k ≥ k₀, IsUnit (zJacobian A (mpniSeq A x₀ lam₀ k).1 (mpniSeq A x₀ lam₀ k).2).det) ∧
        (∀ k ≥ k₀, 0 ≤ (mpniSeq A x₀ lam₀ (k + 1)).1 ∧
          l1Norm (mpniSeq A x₀ lam₀ (k + 1)).1 = 1 ∧
          0 ≤ (mpniSeq A x₀ lam₀ (k + 1)).2) ∧
        (∀ k ≥ k₀, pairL1Norm (mpniSeq A x₀ lam₀ (k + 1) - (x_star, lam_star)) ≤
          c * pairL1Norm (mpniSeq A x₀ lam₀ k - (x_star, lam_star)) ^ 2) ∧
        (∀ j : ℕ, c * pairL1Norm (mpniSeq A x₀ lam₀ (k₀ + j) - (x_star, lam_star)) ≤
          (c * pairL1Norm (mpniSeq A x₀ lam₀ k₀ - (x_star, lam_star))) ^ (2 ^ j)) ∧
        Filter.Tendsto (mpniSeq A x₀ lam₀) Filter.atTop (nhds (x_star, lam_star)) := by
  set z_star : (Fin n → ℝ) × ℝ := (x_star, lam_star)
  have hx_star : 0 ≤ x_star := ((isNonnegZEigenpair_iff A x_star lam_star).mp heig).1
  have hf : zEigenpairMap A z_star = 0 :=
    (zEigenpairMap_eq_zero_iff_of_nonneg hx_star lam_star).mpr heig
  obtain ⟨δ_N, hδ_N, c, hc, hnewton⟩ := exists_newtonStepZ_quadratic_bound hf hJ
  set δ : ℝ := min δ_N (1 / (2 * c))
  have hδ_pos : 0 < δ := lt_min hδ_N (div_pos zero_lt_one (by positivity))
  refine ⟨δ, hδ_pos, c, hc, fun x₀ lam₀ k₀ hinit ↦ ?_⟩
  set seq := mpniSeq A x₀ lam₀
  have hstep_mpni : ∀ z, pairL1Norm (z - z_star) ≤ δ_N →
      IsUnit (zJacobian A z.1 z.2).det ∧
        pairL1Norm (mpniStep A z - z_star) ≤ c * pairL1Norm (z - z_star) ^ 2 := by
    intro z hz
    obtain ⟨hJz, hN⟩ := hnewton z hz
    exact ⟨hJz, (pairL1Norm_mpniStep_sub_le_newtonStepZ hA heig hJz).trans hN⟩
  have hinvar : ∀ j : ℕ, pairL1Norm (seq (k₀ + j) - z_star) < δ := by
    intro j
    induction j with
    | zero => simpa using hinit
    | succ j ih =>
      have hle_N : pairL1Norm (seq (k₀ + j) - z_star) ≤ δ_N :=
        ih.le.trans (min_le_left δ_N _)
      have hle_half : c * pairL1Norm (seq (k₀ + j) - z_star) ≤ 1 / 2 := by
        have h1 : pairL1Norm (seq (k₀ + j) - z_star) ≤ 1 / (2 * c) :=
          ih.le.trans (min_le_right δ_N _)
        calc c * pairL1Norm (seq (k₀ + j) - z_star)
            ≤ c * (1 / (2 * c)) := mul_le_mul_of_nonneg_left h1 hc.le
          _ = 1 / 2 := by field_simp [hc.ne']
      have hquad := (hstep_mpni (seq (k₀ + j)) hle_N).2
      have hseq_step : seq (k₀ + (j + 1)) = mpniStep A (seq (k₀ + j)) := by
        rw [← Nat.add_assoc]; exact mpniSeq_succ A x₀ lam₀ (k₀ + j)
      rw [hseq_step]
      calc pairL1Norm (mpniStep A (seq (k₀ + j)) - z_star)
          ≤ c * pairL1Norm (seq (k₀ + j) - z_star) ^ 2 := hquad
        _ = (c * pairL1Norm (seq (k₀ + j) - z_star)) *
              pairL1Norm (seq (k₀ + j) - z_star) := by ring
        _ ≤ (1 / 2) * pairL1Norm (seq (k₀ + j) - z_star) :=
            mul_le_mul_of_nonneg_right hle_half (pairL1Norm_nonneg _)
        _ < δ := by linarith
  have hinvar_k : ∀ k ≥ k₀, pairL1Norm (seq k - z_star) < δ := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hinvar j
  have hJ_all : ∀ k ≥ k₀, IsUnit (zJacobian A (seq k).1 (seq k).2).det := fun k hk ↦
    (hstep_mpni (seq k) ((hinvar_k k hk).le.trans (min_le_left δ_N _))).1
  have hseq_succ (k : ℕ) : seq (k + 1) = mpniStep A (seq k) := mpniSeq_succ A x₀ lam₀ k
  have hsimplex : ∀ k ≥ k₀,
      0 ≤ (seq (k + 1)).1 ∧ l1Norm (seq (k + 1)).1 = 1 ∧ 0 ≤ (seq (k + 1)).2 := by
    intro k hk
    rw [hseq_succ]
    exact ⟨mpniStep_nonneg_fst A (seq k), l1Norm_mpniStep_fst (hJ_all k hk),
      mpniStep_nonneg_snd A (seq k)⟩
  have hquad_all : ∀ k ≥ k₀,
      pairL1Norm (seq (k + 1) - z_star) ≤ c * pairL1Norm (seq k - z_star) ^ 2 := by
    intro k hk
    rw [hseq_succ]
    exact (hstep_mpni (seq k) ((hinvar_k k hk).le.trans (min_le_left δ_N _))).2
  have hsuper : ∀ j : ℕ, c * pairL1Norm (seq (k₀ + j) - z_star) ≤
      (c * pairL1Norm (seq k₀ - z_star)) ^ (2 ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hq := hquad_all (k₀ + j) (Nat.le_add_right k₀ j)
      have hnn : 0 ≤ c * pairL1Norm (seq (k₀ + j) - z_star) :=
        mul_nonneg hc.le (pairL1Norm_nonneg _)
      calc c * pairL1Norm (seq (k₀ + (j + 1)) - z_star)
          = c * pairL1Norm (seq (k₀ + j + 1) - z_star) := by rw [Nat.add_assoc]
        _ ≤ c * (c * pairL1Norm (seq (k₀ + j) - z_star) ^ 2) :=
            mul_le_mul_of_nonneg_left hq hc.le
        _ = (c * pairL1Norm (seq (k₀ + j) - z_star)) ^ 2 := by ring
        _ ≤ ((c * pairL1Norm (seq k₀ - z_star)) ^ (2 ^ j)) ^ 2 :=
            pow_le_pow_left₀ hnn ih 2
        _ = (c * pairL1Norm (seq k₀ - z_star)) ^ (2 ^ (j + 1)) := by
            rw [← pow_mul, pow_succ]
  have htend : Filter.Tendsto seq Filter.atTop (nhds z_star) := by
    set q : ℝ := c * pairL1Norm (seq k₀ - z_star)
    have hq_nonneg : 0 ≤ q := mul_nonneg hc.le (pairL1Norm_nonneg _)
    have hq_lt_half : q < 1 / 2 := by
      have h1 : pairL1Norm (seq k₀ - z_star) < 1 / (2 * c) :=
        hinit.trans_le (min_le_right δ_N _)
      calc q < c * (1 / (2 * c)) := mul_lt_mul_of_pos_left h1 hc
        _ = 1 / 2 := by field_simp [hc.ne']
    have hq_lt_one : q < 1 := by linarith
    have hpow_lim : Filter.Tendsto (fun j : ℕ ↦ c⁻¹ * q ^ j) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).const_mul c⁻¹
    have hshift : Filter.Tendsto (fun j : ℕ ↦ pairL1Norm (seq (j + k₀) - z_star))
        Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_lim
        (fun j ↦ pairL1Norm_nonneg _) fun j ↦ ?_
      have hj : c * pairL1Norm (seq (j + k₀) - z_star) ≤ q ^ j := by
        rw [Nat.add_comm j k₀]
        exact (hsuper j).trans (pow_le_pow_of_le_one hq_nonneg hq_lt_one.le Nat.lt_two_pow_self.le)
      calc pairL1Norm (seq (j + k₀) - z_star)
          = c⁻¹ * (c * pairL1Norm (seq (j + k₀) - z_star)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        _ ≤ c⁻¹ * q ^ j := mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr hc.le)
    exact tendsto_iff_pairL1Norm_sub_tendsto_zero.mpr
      ((Filter.tendsto_add_atTop_iff_nat k₀).mp hshift)
  exact ⟨hJ_all, hsimplex, hquad_all, hsuper, htend⟩

/-- For a nonnegative tensor `A` and strictly positive vector `x₀ > 0`, the initial MPNI eigenvalue
`mpniInitLambda A x₀` is nonnegative. -/
theorem mpniInitLambda_nonneg [NeZero n] {A : CubicTensor m n ℝ} (hA : IsNonneg A)
    {x₀ : Fin n → ℝ} (hx₀ : ∀ i, 0 < x₀ i) :
    0 ≤ mpniInitLambda A x₀ := by
  rw [mpniInitLambda_def]
  exact (minVecRatio_nonneg (IsNonneg.vecContract_nonneg hA fun i ↦ (hx₀ i).le) hx₀).trans
    (minVecRatio_le_maxVecRatio _ _)

/-- At any strictly positive `Z₁`-eigenvector `x > 0` with eigenvalue `lam`, `mpniInitLambda A x`
recovers `lam`. -/
theorem mpniInitLambda_eq_of_isZ1Eigenpair [NeZero n] {A : CubicTensor m n ℝ}
    {x : Fin n → ℝ} {lam : ℝ} (hx : ∀ i, 0 < x i) (heig : IsZ1Eigenpair A x lam) :
    mpniInitLambda A x = lam := by
  rw [mpniInitLambda_def, maxVecRatio_def]
  have hconst : (fun i : Fin n ↦ A.vecContract x i / x i) = fun _ ↦ lam := by
    ext i
    have hi := congrFun ((isZ1Eigenpair_iff A x lam).mp heig).1 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [hi, mul_div_cancel_right₀ lam (hx i).ne']
  rw [hconst]
  simp

/-- `mpniInitLambda A` is continuous at every strictly positive vector `x > 0`. -/
theorem continuousAt_mpniInitLambda [NeZero n] (A : CubicTensor m n ℝ)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    ContinuousAt (mpniInitLambda A) x := by
  have hfn : mpniInitLambda A =
      Finset.univ.sup' Finset.univ_nonempty
        (fun (i : Fin n) (y : Fin n → ℝ) ↦ A.vecContract y i / y i) :=
    funext fun y ↦ by rw [mpniInitLambda_def, maxVecRatio_def, Finset.sup'_apply]
  rw [hfn]
  exact ContinuousAt.finset_sup' Finset.univ_nonempty fun i _ ↦
    (((continuous_apply i).comp (contDiff_vecContract A).continuous).continuousAt).div
      (continuous_apply i).continuousAt (hx i).ne'

/-- Direct local quadratic convergence of the MPNI sequence `mpniInitSeq A x₀` initialized from any
strictly positive unit-`ℓ₁` vector `x₀ > 0` with `λ₀ = mpniInitLambda A x₀`, including simplex and
nonnegativity invariance at every step `k ≥ k₀`. -/
theorem mpniInitSeq_local_quadratic_convergence [NeZero n] {A : CubicTensor m n ℝ}
    (hA : IsNonneg A) {x_star : Fin n → ℝ} {lam_star : ℝ}
    (heig : IsNonnegZEigenpair A x_star lam_star)
    (hJ : IsUnit (zJacobian A x_star lam_star).det) :
    ∃ δ > 0, ∃ c > 0, ∀ (x₀ : Fin n → ℝ), (∀ i, 0 < x₀ i) → l1Norm x₀ = 1 →
      ∀ (k₀ : ℕ), pairL1Norm (mpniInitSeq A x₀ k₀ - (x_star, lam_star)) < δ →
        (∀ k ≥ k₀, IsUnit (zJacobian A (mpniInitSeq A x₀ k).1 (mpniInitSeq A x₀ k).2).det) ∧
        (∀ k ≥ k₀, 0 ≤ (mpniInitSeq A x₀ k).1 ∧
          l1Norm (mpniInitSeq A x₀ k).1 = 1 ∧
          0 ≤ (mpniInitSeq A x₀ k).2) ∧
        (∀ k ≥ k₀, pairL1Norm (mpniInitSeq A x₀ (k + 1) - (x_star, lam_star)) ≤
          c * pairL1Norm (mpniInitSeq A x₀ k - (x_star, lam_star)) ^ 2) ∧
        (∀ j : ℕ, c * pairL1Norm (mpniInitSeq A x₀ (k₀ + j) - (x_star, lam_star)) ≤
          (c * pairL1Norm (mpniInitSeq A x₀ k₀ - (x_star, lam_star))) ^ (2 ^ j)) ∧
        Filter.Tendsto (mpniInitSeq A x₀) Filter.atTop (nhds (x_star, lam_star)) := by
  obtain ⟨δ₀, hδ₀, c, hc, hmpni⟩ := mpni_local_quadratic_convergence hA heig hJ
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, c, hc, fun x₀ hx₀_pos hx₀_norm k₀ hinit ↦ ?_⟩
  have hinit₀ : pairL1Norm (mpniSeq A x₀ (mpniInitLambda A x₀) k₀ - (x_star, lam_star)) < δ₀ := by
    rw [← mpniInitSeq_def]
    exact hinit.trans_le (min_le_left δ₀ 1)
  obtain ⟨hJ_all, hsimp_succ, hquad, hsuper, htend⟩ :=
    hmpni x₀ (mpniInitLambda A x₀) k₀ hinit₀
  simp only [← mpniInitSeq_def] at hJ_all hsimp_succ hquad hsuper htend
  refine ⟨hJ_all, fun k hk ↦ ?_, hquad, hsuper, htend⟩
  rcases eq_or_lt_of_le hk with rfl | hlt
  · cases k₀ with
    | zero =>
      rw [mpniInitSeq_zero]
      exact ⟨fun i ↦ (hx₀_pos i).le, hx₀_norm, mpniInitLambda_nonneg hA hx₀_pos⟩
    | succ m' =>
      rw [mpniInitSeq_succ]
      refine ⟨mpniStep_nonneg_fst A _, ?_, mpniStep_nonneg_snd A _⟩
      rw [mpniStep_fst]
      set u := (newtonStepZ A (mpniInitSeq A x₀ m')).1
      by_cases hpos : ∃ i : Fin n, 0 < u i
      · exact l1Norm_simplexPosProj_eq_one hpos
      · exfalso
        have hl1_zero : l1Norm (posPartVec u) = 0 :=
          le_antisymm (not_lt.mp (l1Norm_posPartVec_pos_iff.not.mpr hpos)) (l1Norm_nonneg _)
        have hproj_zero : simplexPosProj u = 0 := by
          rw [simplexPosProj_def, hl1_zero, inv_zero, zero_smul]
        have hx_star_norm : l1Norm x_star = 1 :=
          ((isNonnegZEigenpair_iff A x_star lam_star).mp heig).2.2
        have hge_one : 1 ≤ pairL1Norm (mpniInitSeq A x₀ (m' + 1) - (x_star, lam_star)) := by
          rw [mpniInitSeq_succ, pairL1Norm_def, Prod.fst_sub, mpniStep_fst,
            show (newtonStepZ A (mpniInitSeq A x₀ m')).1 = u from rfl, hproj_zero, zero_sub,
            l1Norm_neg, hx_star_norm]
          exact le_add_of_nonneg_right (abs_nonneg _)
        linarith [hinit.trans_le (min_le_right δ₀ 1)]
  · obtain ⟨m', rfl⟩ : ∃ m', k = m' + 1 := ⟨k - 1, by omega⟩
    exact hsimp_succ m' (by omega)

/-- Initial-step (`k₀ = 0`) local quadratic convergence of `mpniInitSeq A` near any strictly
positive `Z`-eigenvector `x_star > 0` with nonsingular bordered Jacobian: sufficiently small `ℓ₁`
perturbations `x₀` on the unit simplex are automatically strictly positive, satisfy
`pairL1Norm (mpniInitSeq A x₀ 0 - (x_star, lam_star)) < δ`, and converge quadratically from step
`0`. -/
theorem mpniInitSeq_local_quadratic_convergence_of_pos [NeZero n] {A : CubicTensor m n ℝ}
    (hA : IsNonneg A) {x_star : Fin n → ℝ} {lam_star : ℝ}
    (heig : IsNonnegZEigenpair A x_star lam_star) (hx_pos : ∀ i, 0 < x_star i)
    (hJ : IsUnit (zJacobian A x_star lam_star).det) :
    ∃ η > 0, ∃ δ > 0, ∃ c > 0, ∀ (x₀ : Fin n → ℝ),
      l1Norm x₀ = 1 → l1Norm (x₀ - x_star) < η →
        (∀ i, 0 < x₀ i) ∧
        pairL1Norm (mpniInitSeq A x₀ 0 - (x_star, lam_star)) < δ ∧
        c * pairL1Norm (mpniInitSeq A x₀ 0 - (x_star, lam_star)) < 1 ∧
        (∀ k, IsUnit (zJacobian A (mpniInitSeq A x₀ k).1 (mpniInitSeq A x₀ k).2).det) ∧
        (∀ k, 0 ≤ (mpniInitSeq A x₀ k).1 ∧
          l1Norm (mpniInitSeq A x₀ k).1 = 1 ∧
          0 ≤ (mpniInitSeq A x₀ k).2) ∧
        (∀ k, pairL1Norm (mpniInitSeq A x₀ (k + 1) - (x_star, lam_star)) ≤
          c * pairL1Norm (mpniInitSeq A x₀ k - (x_star, lam_star)) ^ 2) ∧
        (∀ j : ℕ, c * pairL1Norm (mpniInitSeq A x₀ j - (x_star, lam_star)) ≤
          (c * pairL1Norm (mpniInitSeq A x₀ 0 - (x_star, lam_star))) ^ (2 ^ j)) ∧
        Filter.Tendsto (mpniInitSeq A x₀) Filter.atTop (nhds (x_star, lam_star)) := by
  obtain ⟨δ₀, hδ₀, c, hc, hconv⟩ := mpniInitSeq_local_quadratic_convergence hA heig hJ
  set δ : ℝ := min δ₀ (1 / (2 * c))
  have hδ_pos : 0 < δ := lt_min hδ₀ (div_pos zero_lt_one (by positivity))
  have hlam_eq : mpniInitLambda A x_star = lam_star :=
    mpniInitLambda_eq_of_isZ1Eigenpair hx_pos
      ((isNonnegZEigenpair_iff A x_star lam_star).mp heig).2
  have hcont_lam : ContinuousAt (mpniInitLambda A) x_star :=
    continuousAt_mpniInitLambda A hx_pos
  obtain ⟨r_lam, hr_lam_pos, hr_lam⟩ := Metric.continuousAt_iff.mp hcont_lam (δ / 2)
    (half_pos hδ_pos)
  set xmin : ℝ := Finset.univ.inf' Finset.univ_nonempty x_star
  have hxmin_pos : 0 < xmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hx_pos i
  set η : ℝ := min xmin (min r_lam (δ / 2))
  have hη_pos : 0 < η := lt_min hxmin_pos (lt_min hr_lam_pos (half_pos hδ_pos))
  refine ⟨η, hη_pos, δ, hδ_pos, c, hc, fun x₀ hx₀_norm hx₀_dist ↦ ?_⟩
  have hcoord_lt : ∀ i, |x₀ i - x_star i| < η := fun i ↦
    lt_of_le_of_lt (by
      rw [l1Norm_def]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x₀ j - x_star j)) (Finset.mem_univ i))
      hx₀_dist
  have hx₀_pos : ∀ i, 0 < x₀ i := fun i ↦ by
    have h1 : |x₀ i - x_star i| < xmin := (hcoord_lt i).trans_le (min_le_left xmin _)
    have h2 : xmin ≤ x_star i := Finset.inf'_le x_star (Finset.mem_univ i)
    linarith [(abs_sub_lt_iff.mp h1).2]
  have hdist_sup : dist x₀ x_star < r_lam := by
    rw [dist_eq_norm]
    have hle : ‖x₀ - x_star‖ ≤ l1Norm (x₀ - x_star) := by
      refine (pi_norm_le_iff_of_nonneg (l1Norm_nonneg _)).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, l1Norm_def]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x₀ j - x_star j)) (Finset.mem_univ i)
    exact (hle.trans_lt hx₀_dist).trans_le
      ((min_le_right xmin _).trans (min_le_left r_lam (δ / 2)))
  have hlam_dist : |mpniInitLambda A x₀ - lam_star| < δ / 2 := by
    simpa [Real.dist_eq, hlam_eq] using hr_lam hdist_sup
  have hx_dist_half : l1Norm (x₀ - x_star) < δ / 2 :=
    hx₀_dist.trans_le ((min_le_right xmin _).trans (min_le_right r_lam (δ / 2)))
  have hpair_lt : pairL1Norm (mpniInitSeq A x₀ 0 - (x_star, lam_star)) < δ := by
    rw [mpniInitSeq_zero, pairL1Norm_def]
    dsimp only [Prod.fst_sub, Prod.snd_sub]
    linarith
  have hc_lt_one : c * pairL1Norm (mpniInitSeq A x₀ 0 - (x_star, lam_star)) < 1 := by
    have hle : δ ≤ 1 / (2 * c) := min_le_right δ₀ _
    calc c * pairL1Norm (mpniInitSeq A x₀ 0 - (x_star, lam_star))
        < c * (1 / (2 * c)) := mul_lt_mul_of_pos_left (hpair_lt.trans_le hle) hc
      _ = 1 / 2 := by field_simp [hc.ne']
      _ < 1 := by norm_num
  obtain ⟨hJ_all, hsimp, hquad, hsuper, htend⟩ :=
    hconv x₀ hx₀_pos hx₀_norm 0 (hpair_lt.trans_le (min_le_left δ₀ _))
  exact ⟨hx₀_pos, hpair_lt, hc_lt_one, fun k ↦ hJ_all k (Nat.zero_le k),
    fun k ↦ hsimp k (Nat.zero_le k), fun k ↦ hquad k (Nat.zero_le k),
    fun j ↦ by simpa using hsuper j, htend⟩

end LocalQuadraticConvergence

/-! ### Section 4: Concrete boundary and interior algorithmic witnesses -/

section ConcreteWitnesses

/-- One-parameter strictly positive simplex family `![1 - 2 * ε, ε, ε]` in `Fin 3 → ℝ`
approaching the boundary `Z₁`-eigenvector `example2Eigenvec = ![1, 0, 0]` as `ε → 0⁺`. -/
noncomputable def example2InitVec (ε : ℝ) : Fin 3 → ℝ := ![1 - 2 * ε, ε, ε]

theorem example2InitVec_def (ε : ℝ) : example2InitVec ε = ![1 - 2 * ε, ε, ε] := rfl

/-- For `0 < ε` and `ε < 1 / 2`, every coordinate of `example2InitVec ε` is strictly positive. -/
theorem example2InitVec_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (i : Fin 3) :
    0 < example2InitVec ε i := by
  rw [example2InitVec_def]
  fin_cases i <;> dsimp <;> linarith

/-- For `0 < ε` and `ε < 1 / 2`, `example2InitVec ε` has unit `ℓ₁` norm. -/
theorem l1Norm_example2InitVec {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    l1Norm (example2InitVec ε) = 1 := by
  have hnonneg : 0 ≤ example2InitVec ε := fun i ↦ (example2InitVec_pos hε0 hε1 i).le
  rw [l1Norm_eq_dotProduct_onesVec_of_nonneg hnonneg, onesVec_dotProduct, Fin.sum_univ_three,
    example2InitVec_def]
  dsimp
  ring

/-- For every `ε ∈ (0, 1 / 2)`, the initial MPNI eigenvalue on `example2Tensor` at
`example2InitVec ε` equals `2`. -/
theorem mpniInitLambda_example2InitVec {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    mpniInitLambda example2Tensor (example2InitVec ε) = 2 := by
  have h0_ne : (example2InitVec ε) 0 ≠ 0 := (example2InitVec_pos hε0 hε1 0).ne'
  have h1_ne : (example2InitVec ε) 1 ≠ 0 := (example2InitVec_pos hε0 hε1 1).ne'
  have h2_ne : (example2InitVec ε) 2 ≠ 0 := (example2InitVec_pos hε0 hε1 2).ne'
  have hr0 : example2Tensor.vecContract (example2InitVec ε) 0 / example2InitVec ε 0 = 0 := by
    rw [div_eq_iff h0_ne, vecContract_example2Tensor]; dsimp; ring
  have hr1 : example2Tensor.vecContract (example2InitVec ε) 1 / example2InitVec ε 1 = 1 := by
    rw [div_eq_iff h1_ne, vecContract_example2Tensor, example2InitVec_def]; dsimp; ring
  have hr2 : example2Tensor.vecContract (example2InitVec ε) 2 / example2InitVec ε 2 = 2 := by
    rw [div_eq_iff h2_ne, vecContract_example2Tensor, example2InitVec_def]; dsimp; ring
  rw [mpniInitLambda_def]
  refine le_antisymm ?_ ?_
  · rw [maxVecRatio_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · change example2Tensor.vecContract (example2InitVec ε) 0 / example2InitVec ε 0 ≤ 2
      rw [hr0]; norm_num
    · change example2Tensor.vecContract (example2InitVec ε) 1 / example2InitVec ε 1 ≤ 2
      rw [hr1]; norm_num
    · change example2Tensor.vecContract (example2InitVec ε) 2 / example2InitVec ε 2 ≤ 2
      rw [hr2]
  · simpa only [hr2] using
      ratio_le_maxVecRatio (example2Tensor.vecContract (example2InitVec ε)) (example2InitVec ε) 2

private lemma det_zJacobian_example2InitVec_two (ε : ℝ) :
    (zJacobian example2Tensor (example2InitVec ε) 2).det = -(1 + 8 * ε) := by
  rw [← Matrix.det_reindex_self (finSuccEquivSumUnit 3).symm]
  have h0 : finSuccEquivSumUnit 3 0 = Sum.inl 0 := finSuccEquivSumUnit_castSucc 0
  have h1 : finSuccEquivSumUnit 3 1 = Sum.inl 1 := finSuccEquivSumUnit_castSucc 1
  have h2 : finSuccEquivSumUnit 3 2 = Sum.inl 2 := finSuccEquivSumUnit_castSucc 2
  have h3 : finSuccEquivSumUnit 3 3 = Sum.inr () := finSuccEquivSumUnit_last 3
  have hmat : Matrix.reindex (finSuccEquivSumUnit 3).symm (finSuccEquivSumUnit 3).symm
      (zJacobian example2Tensor (example2InitVec ε) 2) =
      Matrix.of ![![2, 0, 0, 1 - 2 * ε],
        ![-ε, 2 - ε, -1 - ε, ε],
        ![-2 * ε, -1 - 2 * ε, 1 - 2 * ε, ε],
        ![1, 1, 1, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h0, h1, h2, h3, contractJacobian_example2Tensor, example2InitVec_def] <;> ring
  rw [hmat, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.submatrix_apply, Fin.succAbove,
    Matrix.det_fin_three]
  norm_num
  ring

/-- Exact closed-form evaluation of the first MPNI iterate on `example2Tensor` starting from
`example2InitVec ε` for `0 < ε` and `ε < 1 / 2`. -/
theorem mpniInitSeq_example2InitVec_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    mpniInitSeq example2Tensor (example2InitVec ε) 1 =
      (![(1 - 2 * ε) / (1 + 8 * ε), 4 * ε / (1 + 8 * ε), 6 * ε / (1 + 8 * ε)],
        16 * ε / (1 + 8 * ε)) := by
  have hden : 0 < 1 + 8 * ε := by linarith
  have hJ : IsUnit (zJacobian example2Tensor (example2InitVec ε) 2).det := by
    rw [isUnit_iff_ne_zero, det_zJacobian_example2InitVec_two]
    linarith
  let x₁ : Fin 3 → ℝ := ![(1 - 2 * ε) / (1 + 8 * ε), 4 * ε / (1 + 8 * ε), 6 * ε / (1 + 8 * ε)]
  let lam₁ : ℝ := 16 * ε / (1 + 8 * ε)
  have hnewton : (x₁, lam₁) = newtonStepZ example2Tensor (example2InitVec ε, 2) := by
    rw [eq_newtonStepZ_iff hJ, zJacobian_mulVec_sumUnitEquiv, fderiv_zEigenpairMap_apply]
    apply congrArg (sumUnitEquiv 3)
    ext i
    · rw [zEigenpairMap_fst, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        contractJacobian_example2Tensor, vecContract_example2Tensor]
      simp only [example2InitVec_def, x₁, lam₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
      fin_cases i
      · dsimp [Matrix.vecHead, Matrix.vecTail]; field_simp [hden.ne']; ring
      · dsimp [Matrix.vecHead, Matrix.vecTail]; field_simp [hden.ne']; ring
      · dsimp [Matrix.vecHead, Matrix.vecTail]; field_simp [hden.ne']
        dsimp [Matrix.vecHead, Matrix.vecTail]; ring
    · simp only [zEigenpairMap_snd, onesVec_dotProduct, Fin.sum_univ_three, example2InitVec_def,
        x₁, Pi.sub_apply]
      dsimp
      field_simp [hden.ne']
      ring
  have hx₁_nonneg : 0 ≤ x₁ := by
    intro i; fin_cases i <;> dsimp [x₁] <;> exact div_nonneg (by linarith) hden.le
  have hx₁_norm : l1Norm x₁ = 1 := by
    rw [l1Norm_eq_dotProduct_onesVec_of_nonneg hx₁_nonneg, onesVec_dotProduct, Fin.sum_univ_three]
    dsimp [x₁]
    field_simp [hden.ne']
    ring
  have hlam₁_nonneg : 0 ≤ lam₁ := div_nonneg (by linarith) hden.le
  rw [mpniInitSeq_succ, mpniInitSeq_zero, mpniInitLambda_example2InitVec hε0 hε1, mpniStep_def]
  dsimp only
  rw [← hnewton, simplexPosProj_eq_self hx₁_nonneg hx₁_norm, max_eq_left hlam₁_nonneg]

/-- Exact `pairL1Norm` error `36 * ε / (1 + 8 * ε)` of the first MPNI iterate on `example2Tensor`
starting from `example2InitVec ε` (`0 < ε < 1 / 2`) relative to `(example2Eigenvec, 0)`. -/
theorem pairL1Norm_mpniInitSeq_example2InitVec_one_sub {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    pairL1Norm (mpniInitSeq example2Tensor (example2InitVec ε) 1 - (example2Eigenvec, 0)) =
      36 * ε / (1 + 8 * ε) := by
  have hden : 0 < 1 + 8 * ε := by linarith
  rw [mpniInitSeq_example2InitVec_one hε0 hε1, pairL1Norm_def, l1Norm_def, Fin.sum_univ_three,
    example2Eigenvec_def]
  dsimp
  have h0 : (1 - 2 * ε) / (1 + 8 * ε) - 1 = -(10 * ε / (1 + 8 * ε)) := by
    field_simp [hden.ne']; ring
  rw [h0, abs_neg, sub_zero, sub_zero, sub_zero, abs_of_pos (div_pos (by linarith) hden),
    abs_of_pos (div_pos (by linarith) hden), abs_of_pos (div_pos (by linarith) hden),
    abs_of_pos (div_pos (by linarith) hden)]
  field_simp [hden.ne']
  ring

/-- For `0 < ε` and `ε < 1 / 2`, the first MPNI iterate on `example2Tensor` starting from
`example2InitVec ε` is strictly distinct from the target eigenpair `(example2Eigenvec, 0)`. -/
theorem mpniInitSeq_example2InitVec_one_ne {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    mpniInitSeq example2Tensor (example2InitVec ε) 1 ≠ (example2Eigenvec, 0) := by
  refine sub_ne_zero.mp (pairL1Norm_pos_iff.mp ?_)
  rw [pairL1Norm_mpniInitSeq_example2InitVec_one_sub hε0 hε1]
  exact div_pos (by linarith) (by linarith)

/-- Starting from `![9 / 10, 1 / 20, 1 / 20] = example2InitVec (1 / 20)`,
`mpniInitSeq example2Tensor` reaches the exact boundary eigenpair `(example2Eigenvec, 0)` in two
iterations and remains there for every `k ≥ 2`. -/
theorem mpniInitSeq_example2_eq_target_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    mpniInitSeq example2Tensor ![9 / 10, 1 / 20, 1 / 20] k = (example2Eigenvec, 0) := by
  have hinit_eq : (![9 / 10, 1 / 20, 1 / 20] : Fin 3 → ℝ) = example2InitVec (1 / 20) := by
    ext i; rw [example2InitVec_def]; fin_cases i <;> norm_num
  have hstep1 : mpniInitSeq example2Tensor ![9 / 10, 1 / 20, 1 / 20] 1 =
      (![9 / 14, 1 / 7, 3 / 14], 4 / 7) := by
    rw [hinit_eq, mpniInitSeq_example2InitVec_one (by norm_num) (by norm_num)]
    ext i
    · fin_cases i <;> norm_num
    · norm_num
  let x₁ : Fin 3 → ℝ := ![9 / 14, 1 / 7, 3 / 14]
  let lam₁ : ℝ := 4 / 7
  have hJ₁ : IsUnit (zJacobian example2Tensor x₁ lam₁).det := by
    rw [isUnit_iff_ne_zero, ← Matrix.det_reindex_self (finSuccEquivSumUnit 3).symm]
    have h0 : finSuccEquivSumUnit 3 0 = Sum.inl 0 := finSuccEquivSumUnit_castSucc 0
    have h1 : finSuccEquivSumUnit 3 1 = Sum.inl 1 := finSuccEquivSumUnit_castSucc 1
    have h2 : finSuccEquivSumUnit 3 2 = Sum.inl 2 := finSuccEquivSumUnit_castSucc 2
    have h3 : finSuccEquivSumUnit 3 3 = Sum.inr () := finSuccEquivSumUnit_last 3
    have hmat : Matrix.reindex (finSuccEquivSumUnit 3).symm (finSuccEquivSumUnit 3).symm
        (zJacobian example2Tensor x₁ lam₁) =
        Matrix.of ![![4 / 7, 0, 0, 9 / 14],
          ![-3 / 14, 5 / 14, -17 / 14, 1 / 7],
          ![-5 / 14, -19 / 14, -11 / 14, 3 / 14],
          ![1, 1, 1, 0]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [h0, h1, h2, h3, x₁, lam₁, contractJacobian_example2Tensor] <;> norm_num
    rw [hmat, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    norm_num [Matrix.det_fin_three, Fin.succAbove]
  let xHat₂ : Fin 3 → ℝ := ![549 / 385, -12 / 77, -104 / 385]
  let lamHat₂ : ℝ := -268 / 385
  have hnewton₂ : (xHat₂, lamHat₂) = newtonStepZ example2Tensor (x₁, lam₁) := by
    rw [eq_newtonStepZ_iff hJ₁, zJacobian_mulVec_sumUnitEquiv, fderiv_zEigenpairMap_apply]
    apply congrArg (sumUnitEquiv 3)
    ext i
    · rw [zEigenpairMap_fst, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        contractJacobian_example2Tensor, vecContract_example2Tensor]
      simp only [x₁, lam₁, xHat₂, lamHat₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
      fin_cases i <;> dsimp <;> norm_num
    · simp only [zEigenpairMap_snd, onesVec_dotProduct, Fin.sum_univ_three, x₁, xHat₂,
        Pi.sub_apply]
      dsimp
      norm_num
  have hstep2 : mpniInitSeq example2Tensor ![9 / 10, 1 / 20, 1 / 20] 2 =
      (example2Eigenvec, 0) := by
    rw [mpniInitSeq_succ, hstep1, mpniStep_def]
    dsimp only
    rw [← hnewton₂]
    have hpos : posPartVec xHat₂ = ![549 / 385, 0, 0] := by
      ext i; rw [posPartVec_apply]; fin_cases i <;> dsimp [xHat₂] <;> norm_num
    have hl1 : l1Norm (posPartVec xHat₂) = 549 / 385 := by
      rw [hpos, l1Norm_def, Fin.sum_univ_three]; norm_num
    ext i
    · rw [simplexPosProj_def, hl1, hpos, example2Eigenvec_def]
      fin_cases i <;> norm_num
    · dsimp [lamHat₂]; norm_num
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero => exact hstep2
  | succ j ih =>
    rw [Nat.add_succ, mpniInitSeq_succ, ih (Nat.le_add_right 2 j)]
    exact mpniStep_eq_self_of_isNonnegZEigenpair
      isNonneg_example2Tensor isNonnegZEigenpair_example2

/-- Joint boundary non-vacuity witness on `example2Tensor`: for every `δ > 0`, there exist a
strictly positive unit-`ℓ₁` initial vector `x₀ : Fin 3 → ℝ` and `c > 0` such that at `k₀ = 1` the
iterate `mpniInitSeq example2Tensor x₀ 1` is distinct from `(example2Eigenvec, 0)`, lies within
`pairL1Norm` distance `< δ` of `(example2Eigenvec, 0)` with strict contraction factor `< 1`, and
converges quadratically to `(example2Eigenvec, 0)` even though the leading block
`0 • 1 - contractJacobian example2Tensor example2Eigenvec` is singular. -/
theorem exists_example2_mpni_quadratic_witness {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x₀ : Fin 3 → ℝ) (c : ℝ),
      0 < c ∧
      (∀ i, 0 < x₀ i) ∧
      l1Norm x₀ = 1 ∧
      mpniInitSeq example2Tensor x₀ 1 ≠ (example2Eigenvec, 0) ∧
      pairL1Norm (mpniInitSeq example2Tensor x₀ 1 - (example2Eigenvec, 0)) < δ ∧
      c * pairL1Norm (mpniInitSeq example2Tensor x₀ 1 - (example2Eigenvec, 0)) < 1 ∧
      ¬ IsUnit ((0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        contractJacobian example2Tensor example2Eigenvec).det ∧
      (∀ k ≥ 1, IsUnit (zJacobian example2Tensor
        (mpniInitSeq example2Tensor x₀ k).1 (mpniInitSeq example2Tensor x₀ k).2).det) ∧
      (∀ k ≥ 1, 0 ≤ (mpniInitSeq example2Tensor x₀ k).1 ∧
        l1Norm (mpniInitSeq example2Tensor x₀ k).1 = 1 ∧
        0 ≤ (mpniInitSeq example2Tensor x₀ k).2) ∧
      (∀ k ≥ 1, pairL1Norm (mpniInitSeq example2Tensor x₀ (k + 1) - (example2Eigenvec, 0)) ≤
        c * pairL1Norm (mpniInitSeq example2Tensor x₀ k - (example2Eigenvec, 0)) ^ 2) ∧
      (∀ j : ℕ, c * pairL1Norm (mpniInitSeq example2Tensor x₀ (1 + j) - (example2Eigenvec, 0)) ≤
        (c * pairL1Norm (mpniInitSeq example2Tensor x₀ 1 - (example2Eigenvec, 0))) ^ (2 ^ j)) ∧
      Filter.Tendsto (mpniInitSeq example2Tensor x₀) Filter.atTop
        (nhds (example2Eigenvec, 0)) := by
  obtain ⟨δ_conv, hδ_conv, c, hc, hconv⟩ :=
    mpniInitSeq_local_quadratic_convergence isNonneg_example2Tensor
      isNonnegZEigenpair_example2 isUnit_det_zJacobian_example2
  set δ' : ℝ := min δ (min δ_conv (1 / (2 * c)))
  have hδ'_pos : 0 < δ' := lt_min hδ (lt_min hδ_conv (div_pos zero_lt_one (by positivity)))
  set ε : ℝ := min (1 / 4) (δ' / 72)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 / 2 := (min_le_left (1 / 4) (δ' / 72)).trans_lt (by norm_num)
  have hpair_lt : pairL1Norm
      (mpniInitSeq example2Tensor (example2InitVec ε) 1 - (example2Eigenvec, 0)) < δ' := by
    rw [pairL1Norm_mpniInitSeq_example2InitVec_one_sub hε0 hε1]
    have hden : 1 < 1 + 8 * ε := by linarith
    have hdiv : 36 * ε / (1 + 8 * ε) < 36 * ε :=
      div_lt_self (by linarith) hden
    have hε_le : ε ≤ δ' / 72 := min_le_right (1 / 4) (δ' / 72)
    linarith
  have hx₀_pos := example2InitVec_pos hε0 hε1
  have hx₀_norm := l1Norm_example2InitVec hε0 hε1
  have hc_lt_one : c * pairL1Norm
      (mpniInitSeq example2Tensor (example2InitVec ε) 1 - (example2Eigenvec, 0)) < 1 := by
    have hle : δ' ≤ 1 / (2 * c) := (min_le_right δ _).trans (min_le_right δ_conv _)
    calc c * pairL1Norm (mpniInitSeq example2Tensor (example2InitVec ε) 1 - (example2Eigenvec, 0))
        < c * (1 / (2 * c)) := mul_lt_mul_of_pos_left (hpair_lt.trans_le hle) hc
      _ = 1 / 2 := by field_simp [hc.ne']
      _ < 1 := by norm_num
  obtain ⟨hJ_all, hsimp, hquad, hsuper, htend⟩ := hconv (example2InitVec ε) hx₀_pos hx₀_norm 1
    (hpair_lt.trans_le ((min_le_right δ _).trans (min_le_left δ_conv _)))
  exact ⟨example2InitVec ε, c, hc, hx₀_pos, hx₀_norm, mpniInitSeq_example2InitVec_one_ne hε0 hε1,
    hpair_lt.trans_le (min_le_left δ _), hc_lt_one, not_isUnit_det_sub_contractJacobian_example2,
    hJ_all, hsimp, hquad, hsuper, htend⟩

/-- Joint interior non-vacuity witness on `example1Tensor` (`m = 4, n = 2`): there exist a strictly
positive unit-`ℓ₁` vector `x₀ ≠ example1Eigenvec`, `δ > 0`, and `c > 0` such that
`mpniInitSeq example1Tensor x₀` enters the local basin at step `k₀ = 0` with strict contraction
factor `< 1` and converges quadratically to `(example1Eigenvec, example1Eigenval)`. -/
theorem exists_example1_mpni_quadratic_witness :
    ∃ (x₀ : Fin 2 → ℝ) (δ c : ℝ),
      0 < δ ∧ 0 < c ∧
      (∀ i, 0 < x₀ i) ∧
      l1Norm x₀ = 1 ∧
      x₀ ≠ example1Eigenvec ∧
      pairL1Norm (mpniInitSeq example1Tensor x₀ 0 - (example1Eigenvec, example1Eigenval)) < δ ∧
      c * pairL1Norm (mpniInitSeq example1Tensor x₀ 0 - (example1Eigenvec, example1Eigenval)) < 1 ∧
      (∀ k, IsUnit (zJacobian example1Tensor
        (mpniInitSeq example1Tensor x₀ k).1 (mpniInitSeq example1Tensor x₀ k).2).det) ∧
      (∀ k, 0 ≤ (mpniInitSeq example1Tensor x₀ k).1 ∧
        l1Norm (mpniInitSeq example1Tensor x₀ k).1 = 1 ∧
        0 ≤ (mpniInitSeq example1Tensor x₀ k).2) ∧
      (∀ k, pairL1Norm (mpniInitSeq example1Tensor x₀ (k + 1) -
          (example1Eigenvec, example1Eigenval)) ≤
        c * pairL1Norm (mpniInitSeq example1Tensor x₀ k -
          (example1Eigenvec, example1Eigenval)) ^ 2) ∧
      (∀ j : ℕ, c * pairL1Norm (mpniInitSeq example1Tensor x₀ j -
          (example1Eigenvec, example1Eigenval)) ≤
        (c * pairL1Norm (mpniInitSeq example1Tensor x₀ 0 -
          (example1Eigenvec, example1Eigenval))) ^ (2 ^ j)) ∧
      Filter.Tendsto (mpniInitSeq example1Tensor x₀) Filter.atTop
        (nhds (example1Eigenvec, example1Eigenval)) := by
  obtain ⟨η, hη, δ, hδ, c, hc, hconv⟩ :=
    mpniInitSeq_local_quadratic_convergence_of_pos isNonneg_example1Tensor
      isNonnegZEigenpair_example1 example1Eigenvec_pos isUnit_det_zJacobian_example1
  have hv1_pos : 0 < example1Eigenvec 1 := example1Eigenvec_pos 1
  set s : ℝ := min (example1Eigenvec 1 / 2) (η / 3)
  have hs_pos : 0 < s := lt_min (half_pos hv1_pos) (by positivity)
  let x₀ : Fin 2 → ℝ := ![example1Eigenvec 0 + s, example1Eigenvec 1 - s]
  have hx₀_nonneg : 0 ≤ x₀ := by
    intro i
    fin_cases i <;> dsimp [x₀]
    · linarith [example1Eigenvec_pos 0]
    · linarith [min_le_left (example1Eigenvec 1 / 2) (η / 3)]
  have hv_sum : example1Eigenvec 0 + example1Eigenvec 1 = 1 := by
    simpa only [onesVec_dotProduct, Fin.sum_univ_two] using
      IsNonnegZEigenpair.dotProduct_onesVec_eq_one isNonnegZEigenpair_example1
  have hx₀_norm : l1Norm x₀ = 1 := by
    rw [l1Norm_eq_dotProduct_onesVec_of_nonneg hx₀_nonneg, onesVec_dotProduct, Fin.sum_univ_two]
    dsimp [x₀]
    linarith
  have hx₀_ne : x₀ ≠ example1Eigenvec := by
    intro heq
    have h0 := congrFun heq 0
    dsimp [x₀] at h0
    linarith
  have hx₀_dist : l1Norm (x₀ - example1Eigenvec) < η := by
    have hdist_eq : l1Norm (x₀ - example1Eigenvec) = 2 * s := by
      rw [l1Norm_def, Fin.sum_univ_two]
      dsimp [x₀]
      have h0 : example1Eigenvec 0 + s - example1Eigenvec 0 = s := by ring
      have h1 : example1Eigenvec 1 - s - example1Eigenvec 1 = -s := by ring
      rw [h0, h1, abs_neg, abs_of_pos hs_pos]
      ring
    rw [hdist_eq]
    linarith [min_le_right (example1Eigenvec 1 / 2) (η / 3)]
  obtain ⟨hx₀_pos, hpair_lt, hc_lt_one, hJ_all, hsimp, hquad, hsuper, htend⟩ :=
    hconv x₀ hx₀_norm hx₀_dist
  exact ⟨x₀, δ, c, hδ, hc, hx₀_pos, hx₀_norm, hx₀_ne, hpair_lt, hc_lt_one, hJ_all, hsimp, hquad,
    hsuper, htend⟩

end ConcreteWitnesses

end CubicTensor

end Papers.arxiv_2207_07772
