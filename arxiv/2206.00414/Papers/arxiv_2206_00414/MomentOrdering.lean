module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2206_00414.Scaling

import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Moment-Hierarchy Ordering Witnesses and Three-Dimensional Vorticity Norms

This module formalizes the analytical ordering and vorticity-moment properties discussed in
Sections 6.4 and 7.2 and the Supplemental Material of `arXiv:2206.00414v2`:

1. Bidirectional `m`-ordering witnesses for `P_{n,m}` (2D) and `Q_{n,m}` (3D): whereas probability
   measure `L^{2m}` norms satisfy `\|f\|_{2m} \le \|f\|_{2(m+1)}`, the strict decrease
   `\alpha_{n,m+1,d} < \alpha_{n,m,d}` implies that smooth `1`-periodic zero-mean divergence-free
   velocity fields can exhibit either `P_{n,m} < P_{n,m+1}` or `P_{n,m+1} < P_{n,m}` (and similarly
   for `Q_{n,m}` in 3D).
2. Three-dimensional weighted vorticity norms `D_m(u) = \|\omega\|_{2m}^{\alpha_{1,m,3}}`: at
   `m = 1` every smooth `1`-periodic divergence-free velocity field satisfies
   `D_1(u) = Q_{1,1}(u)`, whereas at `m = 2` the smooth `1`-periodic zero-mean divergence-free
   cellular shear field `cellularShear3D` satisfies `D_2(u) \ne Q_{1,2}(u)`.

## Main declarations

* `Papers.arxiv_2206_00414.planarNormP_zero_two_gt_three_of_const_gt_one`,
  `Papers.arxiv_2206_00414.planarNormP_zero_two_lt_three_of_const_lt_one`.
* `Papers.arxiv_2206_00414.exists_solenoidal_planarNormP_lt_and_gt`,
  `Papers.arxiv_2206_00414.exists_solenoidal_threeDimNormQ_lt_and_gt`.
* `Papers.arxiv_2206_00414.vorticityNormD`,
  `Papers.arxiv_2206_00414.vorticityNormD_one_eq_threeDimNormQ_one_one`,
  `Papers.arxiv_2206_00414.cellularShear3D`,
  `Papers.arxiv_2206_00414.vorticityNormD_two_ne_threeDimNormQ_one_two`.

## Source correspondence

* `arxiv-2.tex` (`arXiv:2206.00414v2`):
  * `\label{subsec:num2}`, and Supplemental Material discussion of `D_m`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Pointwise Real

private lemma unitLpNorm_pos_of_continuous_pos_at {d : ℕ} {p : ℝ} (hp : 0 < p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : ∀ j : Fin d, x₀ j ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : 0 < f x₀) :
    0 < unitLpNorm p f := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖f x‖ ^ p
  have hg_cont : Continuous g := hf_cont.norm.rpow_const fun _ ↦ Or.inr hp.le
  have hg0 : 0 < g x₀ := Real.rpow_pos_of_pos (lt_of_lt_of_le hpos (le_abs_self (f x₀)) |>.trans_eq
    (Real.norm_eq_abs _).symm) p
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g x₀ / 2)
    (half_pos hg0)
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ Set.Ioo (0 : ℝ) 1} := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ Set.Ioo (0 : ℝ) 1} =
        ⋂ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
      ext x
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  let r : ℝ := min (δ / 2) (r₁ / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hr₁)
  have hball_sub : Metric.closedBall x₀ r ⊆ unitPeriodicBox d := fun x hx j ↦ by
    have hlt : dist x x₀ < r₁ :=
      (Metric.mem_closedBall.mp hx).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₁))
    exact Set.Ioo_subset_Icc_self (hr₁_sub hlt j)
  have hlower : ∀ x ∈ Metric.closedBall x₀ r, g x₀ / 2 ≤ g x := fun x hx ↦ by
    have hlt : dist x x₀ < δ :=
      (Metric.mem_closedBall.mp hx).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
    have hd := Real.dist_eq (g x) (g x₀) ▸ hnear hlt
    linarith [abs_sub_comm (g x) (g x₀) ▸ le_abs_self (g x₀ - g x)]
  have hint_box : IntegrableOn g (unitPeriodicBox d) volume :=
    hg_cont.continuousOn.integrableOn_compact (isCompact_unitPeriodicBox d)
  have hfin_ball : volume (Metric.closedBall x₀ r) ≠ ⊤ :=
    ne_of_lt ((measure_mono hball_sub).trans_lt (by rw [volume_unitPeriodicBox_eq d]; simp))
  have hvol_pos : 0 < volume.real (Metric.closedBall x₀ r) :=
    ENNReal.toReal_pos
      (ne_of_gt ((Metric.measure_ball_pos volume x₀ hr).trans_le
        (measure_mono Metric.ball_subset_closedBall)))
      hfin_ball
  have hint_pos : 0 < ∫ x in unitPeriodicBox d, g x := by
    calc 0 < volume.real (Metric.closedBall x₀ r) * (g x₀ / 2) :=
          mul_pos hvol_pos (half_pos hg0)
      _ = ∫ _ in Metric.closedBall x₀ r, (g x₀ / 2) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in Metric.closedBall x₀ r, g x :=
          setIntegral_mono_on (integrableOn_const hfin_ball) (hint_box.mono_set hball_sub)
            Metric.isClosed_closedBall.measurableSet hlower
      _ ≤ ∫ x in unitPeriodicBox d, g x :=
          setIntegral_mono_set hint_box (Eventually.of_forall fun x ↦
            Real.rpow_nonneg (norm_nonneg _) p) (Eventually.of_forall hball_sub)
  rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
  exact Real.rpow_pos_of_pos hint_pos (1 / p)

private def shearPhase {d : ℕ} (φ : ℝ) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Real.cos (2 * Real.pi * x j + φ) • EuclideanSpace.single i (1 : ℝ)

private lemma contDiff_shearPhase {d : ℕ} (φ : ℝ) (i j : Fin d) :
    ContDiff ℝ ∞ (shearPhase φ i j) :=
  (Real.contDiff_cos.comp ((contDiff_const.mul
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).add contDiff_const)).smul contDiff_const

private lemma isSpatiallyPeriodic_shearPhase {d : ℕ} (φ : ℝ) (i j : Fin d) :
    IsSpatiallyPeriodic 1 (shearPhase φ i j) := by
  intro x k
  dsimp only [shearPhase]
  congr 1
  by_cases hkj : k = j
  · subst hkj
    have h1 : (x + (1 : ℝ) • EuclideanSpace.single k (1 : ℝ)) k = x k + 1 := by
      simp [PiLp.add_apply, EuclideanSpace.single]
    rw [h1,
      show 2 * Real.pi * (x k + 1) + φ = (2 * Real.pi * x k + φ) + (1 : ℤ) * (2 * Real.pi) by
        push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  · have h0 : (x + (1 : ℝ) • EuclideanSpace.single k (1 : ℝ)) j = x j := by
      simp [PiLp.add_apply, EuclideanSpace.single, Ne.symm hkj]
    rw [h0]

private lemma hasDerivAt_coordPartial_line_gen {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (j : Fin d) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single j (1 : ℝ)))
      (coordPartial j f x) 0 := by
  have harg : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    simpa using hf.hasFDerivAt
  rw [coordPartial_apply]
  exact hf0.comp_hasDerivAt (0 : ℝ) harg

private lemma coordPartial_shearPhase {d : ℕ} (φ : ℝ) (i j k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial k (shearPhase φ i j) x =
      if k = j then (2 * Real.pi) • shearPhase (φ + Real.pi / 2) i j x else 0 := by
  have hd : DifferentiableAt ℝ (shearPhase φ i j) x :=
    (contDiff_shearPhase φ i j).differentiable (by simp) x
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte]
    have hcoord : ∀ s : ℝ, (x + s • EuclideanSpace.single k (1 : ℝ)) k = x k + s := fun s ↦ by
      simp [PiLp.add_apply, EuclideanSpace.single]
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (x k + s) + φ) (2 * Real.pi) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_add (x k)).const_mul (2 * Real.pi)).add_const φ
    have hcos := ((Real.hasDerivAt_cos (2 * Real.pi * (x k + 0) + φ)).scomp (0 : ℝ) hlin).smul_const
      (EuclideanSpace.single i (1 : ℝ))
    have hline := hasDerivAt_coordPartial_line_gen hd k
    dsimp only [shearPhase] at hline ⊢
    simp_rw [hcoord] at hline
    rw [hline.unique hcos, smul_smul]
    congr 1
    rw [add_zero, ← add_assoc, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [smul_eq_mul]
    ring
  · simp only [hkj, ↓reduceIte]
    have hcoord : ∀ s : ℝ, (x + s • EuclideanSpace.single k (1 : ℝ)) j = x j := fun s ↦ by
      simp [PiLp.add_apply, EuclideanSpace.single, Ne.symm hkj]
    have hline := hasDerivAt_coordPartial_line_gen hd k
    dsimp only [shearPhase] at hline
    simp_rw [hcoord] at hline
    exact hline.unique (hasDerivAt_const 0 _)

private lemma pointwiseDiv_shearPhase {d : ℕ} (φ : ℝ) {i j : Fin d} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.pointwiseDiv (shearPhase φ i j) x = 0 := by
  have hd := (contDiff_shearPhase φ i j).differentiable (by simp) x
  rw [pointwiseDiv_eq_sum_coordPartial hd]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← coordPartial_euclidean_apply hd k k, coordPartial_shearPhase]
  by_cases hkj : k = j
  · rw [hkj]
    simp [shearPhase, EuclideanSpace.single, hij.symm]
  · simp [hkj]

private lemma isPeriodicZeroMean_shearPhase {d : ℕ} (φ : ℝ) (i j : Fin d) :
    IsPeriodicZeroMean 1 (shearPhase φ i j) := by
  refine ⟨isSpatiallyPeriodic_shearPhase φ i j, ?_⟩
  let prim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (2 * Real.pi)⁻¹ • shearPhase (φ - Real.pi / 2) i j y
  have hper : IsSpatiallyPeriodic 1 prim :=
    (isSpatiallyPeriodic_shearPhase (φ - Real.pi / 2) i j).const_smul _
  have hcd : ContDiff ℝ 1 prim :=
    ((contDiff_shearPhase (φ - Real.pi / 2) i j).of_le (by simp)).const_smul _
  have hder : coordPartial j prim = shearPhase φ i j := funext fun x ↦ by
    dsimp only [prim]
    rw [coordPartial_const_smul, coordPartial_shearPhase]
    simp only [↓reduceIte, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul, sub_add_cancel]
  rw [← hder]
  exact setIntegral_coordPartial_periodicBox_eq_zero zero_lt_one hper hcd j

private lemma multiPartialDeriv_shearPhase_const_dir {d : ℕ} (i j : Fin d) :
    ∀ (n : ℕ) (φ : ℝ), multiPartialDeriv (fun _ : Fin n ↦ j) (shearPhase φ i j) =
      fun x ↦ ((2 * Real.pi) ^ n) • shearPhase (φ + (n : ℝ) * (Real.pi / 2)) i j x
  | 0, φ => funext fun x ↦ by simp [multiPartialDeriv_zero]
  | n + 1, φ => funext fun x ↦ by
    have htail : Fin.tail (fun _ : Fin (n + 1) ↦ j) = fun _ : Fin n ↦ j := rfl
    rw [multiPartialDeriv_succ, htail, multiPartialDeriv_shearPhase_const_dir i j n φ,
      coordPartial_const_smul, coordPartial_shearPhase]
    simp only [↓reduceIte, smul_smul]
    exact congrArg₂ (fun a ψ ↦ a • shearPhase ψ i j x) (by ring) (by push_cast; ring)

private lemma cos_pi_div_four_add_nat_mul_ne_zero :
    ∀ n : ℕ, Real.cos (Real.pi / 4 + (n : ℝ) * (Real.pi / 2)) ≠ 0
  | 0 => by
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  | 1 => by
    simp only [Nat.cast_one, one_mul, Real.cos_add, Real.cos_pi_div_two, mul_zero,
      Real.sin_pi_div_two, mul_one, zero_sub, neg_ne_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
  | n + 2 => by
    have harg : Real.pi / 4 + ((n + 2 : ℕ) : ℝ) * (Real.pi / 2) =
        (Real.pi / 4 + (n : ℝ) * (Real.pi / 2)) + Real.pi := by
      push_cast
      ring
    rw [harg, Real.cos_add_pi, neg_ne_zero]
    exact cos_pi_div_four_add_nat_mul_ne_zero n

private lemma unitLpNorm_iteratedGradHSNorm_shearPhase_pos {d : ℕ} (i j : Fin d) (n : ℕ)
    {p : ℝ} (hp : 0 < p) :
    0 < unitLpNorm p (iteratedGradHSNorm n (shearPhase 0 i j)) := by
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ (1 / 8 : ℝ)
  have hx₀ : ∀ k : Fin d, x₀ k ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by
    change (1 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    norm_num
  have hcont : Continuous (iteratedGradHSNorm n (shearPhase 0 i j)) :=
    ((contDiff_shearPhase 0 i j).of_le (by simp)).continuous_iteratedGradHSNorm
  refine unitLpNorm_pos_of_continuous_pos_at hp hcont hx₀ ?_
  rw [iteratedGradHSNorm_def, Real.sqrt_pos, iteratedGradHSNormSq_def]
  have hterm_pos : 0 < ‖multiPartialDeriv (fun _ : Fin n ↦ j) (shearPhase 0 i j) x₀‖ ^ 2 := by
    rw [multiPartialDeriv_shearPhase_const_dir i j n 0]
    dsimp only [shearPhase]
    have hangle : 2 * Real.pi * x₀ j + (0 + (n : ℝ) * (Real.pi / 2)) =
        Real.pi / 4 + (n : ℝ) * (Real.pi / 2) := by
      change 2 * Real.pi * (1 / 8 : ℝ) + (0 + (n : ℝ) * (Real.pi / 2)) = _
      ring
    have hsingle : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
      simp [EuclideanSpace.single]
    rw [hangle, smul_smul, norm_smul, hsingle, mul_one, Real.norm_eq_abs, sq_abs]
    exact sq_pos_of_ne_zero (mul_ne_zero
      (pow_ne_zero n (mul_ne_zero two_ne_zero Real.pi_ne_zero))
      (cos_pi_div_four_add_nat_mul_ne_zero n))
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum
      (f := fun α : Fin n → Fin d ↦ ‖multiPartialDeriv α (shearPhase 0 i j) x₀‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (fun _ : Fin n ↦ j)))

private lemma iteratedGradHSNorm_const_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    iteratedGradHSNorm n (fun x ↦ c • u x) = fun x ↦ c * iteratedGradHSNorm n u x := by
  ext x
  rw [iteratedGradHSNorm_def, iteratedGradHSNorm_def]
  have hsq : iteratedGradHSNormSq n (fun y ↦ c • u y) x =
      c ^ 2 * iteratedGradHSNormSq n u x := by
    rw [iteratedGradHSNormSq_def, iteratedGradHSNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [multiPartialDeriv_const_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma unitLpNorm_const_mul_nonneg {d : ℕ} {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    unitLpNorm p (fun x ↦ c * f x) = c * unitLpNorm p f := by
  rw [unitLpNorm_def, periodicLpNorm_def, unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
  have hpt : ∀ x, ‖c * f x‖ ^ p = c ^ p * ‖f x‖ ^ p := fun x ↦ by
    rw [norm_mul, Real.norm_of_nonneg hc, Real.mul_rpow hc (norm_nonneg _)]
  simp_rw [hpt, integral_const_mul]
  rw [Real.mul_rpow (Real.rpow_nonneg hc p)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma unitLpNorm_iteratedGradHSNorm_zero_const {c : ℝ} (hc : 0 ≤ c) {p : ℝ} (hp : 0 < p)
    {e₀ : EuclideanSpace ℝ (Fin 2)} (he₀ : ‖e₀‖ = 1) :
    unitLpNorm (d := 2) p (iteratedGradHSNorm (d := 2) 0 (fun _ ↦ c • e₀)) = c := by
  rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
  have hpt : ∀ x, ‖iteratedGradHSNorm (d := 2) 0 (fun _ ↦ c • e₀) x‖ ^ p = c ^ p := fun _ ↦ by
    rw [iteratedGradHSNorm_zero, Real.norm_of_nonneg (norm_nonneg _), norm_smul, he₀, mul_one,
      Real.norm_of_nonneg hc]
  simp_rw [hpt]
  simp only [setIntegral_const, Measure.real_def, volume_unitPeriodicBox_eq 2,
    ENNReal.toReal_one, one_smul, ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one]

/-! ### 1. Bidirectional `m`-Ordering of `P_{n,m}` and `Q_{n,m}` -/

/-- Constant planar field with amplitude `c > 1` exhibits `P_{0,3} < P_{0,2}`. -/
theorem planarNormP_zero_two_gt_three_of_const_gt_one {c : ℝ} (hc : 1 < c)
    {e₀ : EuclideanSpace ℝ (Fin 2)} (he₀ : ‖e₀‖ = 1) :
    planarNormP 0 3 (fun _ ↦ c • e₀) < planarNormP 0 2 (fun _ ↦ c • e₀) := by
  have hc0 : 0 ≤ c := (zero_lt_one.trans hc).le
  rw [planarNormP_apply, planarNormP_apply, scalingExponent_two, scalingExponent_two]
  norm_num
  rw [unitLpNorm_iteratedGradHSNorm_zero_const hc0 (by norm_num) he₀,
    unitLpNorm_iteratedGradHSNorm_zero_const hc0 (by norm_num) he₀]
  exact pow_lt_pow_right₀ hc (by norm_num)

/-- Constant planar field with amplitude `0 < c < 1` exhibits `P_{0,2} < P_{0,3}`. -/
theorem planarNormP_zero_two_lt_three_of_const_lt_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {e₀ : EuclideanSpace ℝ (Fin 2)} (he₀ : ‖e₀‖ = 1) :
    planarNormP 0 2 (fun _ ↦ c • e₀) < planarNormP 0 3 (fun _ ↦ c • e₀) := by
  rw [planarNormP_apply, planarNormP_apply, scalingExponent_two, scalingExponent_two]
  norm_num
  rw [unitLpNorm_iteratedGradHSNorm_zero_const hc0.le (by norm_num) he₀,
    unitLpNorm_iteratedGradHSNorm_zero_const hc0.le (by norm_num) he₀]
  exact pow_lt_pow_right_of_lt_one₀ hc0 hc1 (by norm_num)

private lemma exists_pos_rpow_mul_lt_and_gt {α₁ α₂ C₁ C₂ : ℝ} (hα : α₂ < α₁)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    (∃ A > 0, A ^ α₁ * C₁ < A ^ α₂ * C₂) ∧ (∃ A > 0, A ^ α₂ * C₂ < A ^ α₁ * C₁) := by
  let δ : ℝ := α₁ - α₂
  have hδ : 0 < δ := sub_pos.mpr hα
  have hexp : α₁ = α₂ + δ := by dsimp only [δ]; ring
  constructor
  · let A₁ : ℝ := ((C₂ / C₁) / 2) ^ (1 / δ)
    have hA₁ : 0 < A₁ := Real.rpow_pos_of_pos (half_pos (div_pos hC₂ hC₁)) _
    refine ⟨A₁, hA₁, ?_⟩
    have hpow : A₁ ^ α₁ = A₁ ^ α₂ * ((C₂ / C₁) / 2) := by
      rw [hexp, Real.rpow_add hA₁]
      congr 1
      dsimp only [A₁]
      rw [← Real.rpow_mul (half_pos (div_pos hC₂ hC₁)).le, one_div_mul_cancel hδ.ne',
        Real.rpow_one]
    rw [hpow, mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ hC₁.ne']
    have hA₂_pos : 0 < A₁ ^ α₂ := Real.rpow_pos_of_pos hA₁ α₂
    nlinarith
  · let A₂ : ℝ := (C₂ / C₁ + 1) ^ (1 / δ)
    have hbase : 0 < C₂ / C₁ + 1 := add_pos (div_pos hC₂ hC₁) zero_lt_one
    have hA₂ : 0 < A₂ := Real.rpow_pos_of_pos hbase _
    refine ⟨A₂, hA₂, ?_⟩
    have hpow : A₂ ^ α₁ = A₂ ^ α₂ * (C₂ / C₁ + 1) := by
      rw [hexp, Real.rpow_add hA₂]
      congr 1
      dsimp only [A₂]
      rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
    rw [hpow, mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hC₁.ne']
    have hA₂_pos : 0 < A₂ ^ α₂ := Real.rpow_pos_of_pos hA₂ α₂
    nlinarith

/-- Bidirectional `m`-ordering for `planarNormP`: for every `n` and `m > 0` with
`1 < m(n + 1)`, there exist smooth `1`-periodic zero-mean divergence-free planar velocity fields
exhibiting both `P_{n,m}(u) < P_{n,m+1}(u)` and `P_{n,m+1}(v) < P_{n,m}(v)`. -/
theorem exists_solenoidal_planarNormP_lt_and_gt (n : ℕ) {m : ℝ} (hm : 0 < m)
    (hden : 1 < m * ((n : ℝ) + 1)) :
    (∃ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        IsPeriodicZeroMean 1 u ∧ ContDiff ℝ ∞ u ∧
          (∀ x, TauCeti.PDE.pointwiseDiv u x = 0) ∧
          planarNormP n m u < planarNormP n (m + 1) u) ∧
      (∃ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        IsPeriodicZeroMean 1 v ∧ ContDiff ℝ ∞ v ∧
          (∀ x, TauCeti.PDE.pointwiseDiv v x = 0) ∧
          planarNormP n (m + 1) v < planarNormP n m v) := by
  let w := shearPhase (d := 2) 0 0 1
  have hij : (0 : Fin 2) ≠ 1 := by decide
  have hden2 : ((2 : ℕ) : ℝ) < 2 * m * ((n : ℝ) + 1) := by push_cast; linarith
  have hα_lt : 2 * scalingExponent n (m + 1) 2 < 2 * scalingExponent n m 2 := by
    linarith [scalingExponent_strictAnti_m (by decide) (lt_add_one m) hden2]
  have hC₁ : 0 < planarNormP n m w := by
    rw [planarNormP_apply]
    exact Real.rpow_pos_of_pos
      (unitLpNorm_iteratedGradHSNorm_shearPhase_pos 0 1 n (mul_pos zero_lt_two hm)) _
  have hC₂ : 0 < planarNormP n (m + 1) w := by
    rw [planarNormP_apply]
    exact Real.rpow_pos_of_pos
      (unitLpNorm_iteratedGradHSNorm_shearPhase_pos 0 1 n (by linarith)) _
  have hscale : ∀ A : ℝ, 0 < A → ∀ μ : ℝ, 0 < μ →
      planarNormP n μ (fun x ↦ A • w x) = A ^ (2 * scalingExponent n μ 2) * planarNormP n μ w := by
    intro A hA μ hμ
    rw [planarNormP_apply, planarNormP_apply, iteratedGradHSNorm_const_smul hA.le,
      unitLpNorm_const_mul_nonneg hA.le (mul_pos zero_lt_two hμ),
      Real.mul_rpow hA.le (unitLpNorm_nonneg _ _)]
  have hdiv_smul : ∀ A : ℝ, ∀ x, TauCeti.PDE.pointwiseDiv (fun y ↦ A • w y) x = 0 := by
    intro A x
    rw [TauCeti.PDE.pointwiseDiv_apply, fderiv_const_smul_uncond]
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (A • (fderiv ℝ w x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) = 0
    rw [map_smul, smul_eq_mul, ← TauCeti.PDE.pointwiseDiv_apply, pointwiseDiv_shearPhase 0 hij,
      mul_zero]
  obtain ⟨⟨A₁, hA₁, hlt⟩, ⟨A₂, hA₂, hgt⟩⟩ := exists_pos_rpow_mul_lt_and_gt hα_lt hC₁ hC₂
  exact ⟨⟨fun x ↦ A₁ • w x, (isPeriodicZeroMean_shearPhase 0 0 1).smul A₁,
      (contDiff_shearPhase 0 0 1).const_smul A₁, hdiv_smul A₁,
      by rwa [hscale A₁ hA₁ m hm, hscale A₁ hA₁ (m + 1) (by linarith)]⟩,
    ⟨fun x ↦ A₂ • w x, (isPeriodicZeroMean_shearPhase 0 0 1).smul A₂,
      (contDiff_shearPhase 0 0 1).const_smul A₂, hdiv_smul A₂,
      by rwa [hscale A₂ hA₂ (m + 1) (by linarith), hscale A₂ hA₂ m hm]⟩⟩

/-- Bidirectional `m`-ordering for `threeDimNormQ`: for every `n` and `m > 0` with
`3 < 2m(n + 1)`, there exist smooth `1`-periodic zero-mean divergence-free 3D velocity fields
exhibiting both `Q_{n,m}(u) < Q_{n,m+1}(u)` and `Q_{n,m+1}(v) < Q_{n,m}(v)`. -/
theorem exists_solenoidal_threeDimNormQ_lt_and_gt (n : ℕ) {m : ℝ} (hm : 0 < m)
    (hden : (3 : ℝ) < 2 * m * ((n : ℝ) + 1)) :
    (∃ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsPeriodicZeroMean 1 u ∧ ContDiff ℝ ∞ u ∧
          (∀ x, TauCeti.PDE.pointwiseDiv u x = 0) ∧
          threeDimNormQ n m u < threeDimNormQ n (m + 1) u) ∧
      (∃ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsPeriodicZeroMean 1 v ∧ ContDiff ℝ ∞ v ∧
          (∀ x, TauCeti.PDE.pointwiseDiv v x = 0) ∧
          threeDimNormQ n (m + 1) v < threeDimNormQ n m v) := by
  let w := shearPhase (d := 3) 0 0 1
  have hij : (0 : Fin 3) ≠ 1 := by decide
  have hden3 : ((3 : ℕ) : ℝ) < 2 * m * ((n : ℝ) + 1) := by push_cast; exact hden
  have hα_lt : scalingExponent n (m + 1) 3 < scalingExponent n m 3 :=
    scalingExponent_strictAnti_m (by decide) (lt_add_one m) hden3
  have hC₁ : 0 < threeDimNormQ n m w := by
    rw [threeDimNormQ_apply]
    exact Real.rpow_pos_of_pos
      (unitLpNorm_iteratedGradHSNorm_shearPhase_pos 0 1 n (mul_pos zero_lt_two hm)) _
  have hC₂ : 0 < threeDimNormQ n (m + 1) w := by
    rw [threeDimNormQ_apply]
    exact Real.rpow_pos_of_pos
      (unitLpNorm_iteratedGradHSNorm_shearPhase_pos 0 1 n (by linarith)) _
  have hscale : ∀ A : ℝ, 0 < A → ∀ μ : ℝ, 0 < μ →
      threeDimNormQ n μ (fun x ↦ A • w x) =
        A ^ (scalingExponent n μ 3) * threeDimNormQ n μ w := by
    intro A hA μ hμ
    rw [threeDimNormQ_apply, threeDimNormQ_apply, iteratedGradHSNorm_const_smul hA.le,
      unitLpNorm_const_mul_nonneg hA.le (mul_pos zero_lt_two hμ),
      Real.mul_rpow hA.le (unitLpNorm_nonneg _ _)]
  have hdiv_smul : ∀ A : ℝ, ∀ x, TauCeti.PDE.pointwiseDiv (fun y ↦ A • w y) x = 0 := by
    intro A x
    rw [TauCeti.PDE.pointwiseDiv_apply, fderiv_const_smul_uncond]
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      (A • (fderiv ℝ w x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) = 0
    rw [map_smul, smul_eq_mul, ← TauCeti.PDE.pointwiseDiv_apply, pointwiseDiv_shearPhase 0 hij,
      mul_zero]
  obtain ⟨⟨A₁, hA₁, hlt⟩, ⟨A₂, hA₂, hgt⟩⟩ := exists_pos_rpow_mul_lt_and_gt hα_lt hC₁ hC₂
  exact ⟨⟨fun x ↦ A₁ • w x, (isPeriodicZeroMean_shearPhase 0 0 1).smul A₁,
      (contDiff_shearPhase 0 0 1).const_smul A₁, hdiv_smul A₁,
      by rwa [hscale A₁ hA₁ m hm, hscale A₁ hA₁ (m + 1) (by linarith)]⟩,
    ⟨fun x ↦ A₂ • w x, (isPeriodicZeroMean_shearPhase 0 0 1).smul A₂,
      (contDiff_shearPhase 0 0 1).const_smul A₂, hdiv_smul A₂,
      by rwa [hscale A₂ hA₂ (m + 1) (by linarith), hscale A₂ hA₂ m hm]⟩⟩

/-! ### 2. Three-Dimensional Vorticity Norms `D_m` vs `Q_{1,m}` -/

/-- Three-dimensional weighted vorticity norm `D_m(u) = \|\omega\|_{2m}^{\alpha_{1,m,3}}` on
`unitPeriodicBox 3`. -/
def vorticityNormD (m : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (unitLpNorm (2 * m) (vorticity3D u)) ^ (scalingExponent 1 m 3)

theorem vorticityNormD_def (m : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    vorticityNormD m u = (unitLpNorm (2 * m) (vorticity3D u)) ^ (scalingExponent 1 m 3) := by rfl

@[simp, grind =]
theorem vorticityNormD_apply (m : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    vorticityNormD m u = (unitLpNorm (2 * m) (vorticity3D u)) ^ (scalingExponent 1 m 3) := by rfl

/-- Nonnegativity of `vorticityNormD m u`. -/
theorem vorticityNormD_nonneg (m : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ vorticityNormD m u := by
  rw [vorticityNormD_apply]
  exact Real.rpow_nonneg (unitLpNorm_nonneg _ _) _

/-- At `m = 1`, `D_1(u) = Q_{1,1}(u)` for every `C^2` spatially `1`-periodic divergence-free
3D velocity field. -/
theorem vorticityNormD_one_eq_threeDimNormQ_one_one
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 2 u)
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv u x = 0) :
    vorticityNormD 1 u = threeDimNormQ 1 1 u := by
  have h1 : (unitLpNorm 2 (vorticity3D u)) ^ (2 : ℝ) = threeDimNormQ 1 1 u := by
    rw [unitLpNorm_rpow (d := 3) (p := 2) zero_lt_two,
      threeDimNormQ_one_one, unitSobolevEnergy_def,
      periodicSobolevEnergy_one_three_eq zero_lt_one hu_per hu_cd hdiv, periodicBox_one]
    exact setIntegral_congr_fun (measurableSet_unitPeriodicBox 3) fun x _ ↦ Real.rpow_two _
  rw [vorticityNormD_apply, scalingExponent_one_one_three, mul_one, h1]

/-- Smooth `1`-periodic zero-mean solenoidal 3D cellular shear field
`u(x) = (\cos(2\pi x_1), \cos(2\pi x_0), 0)` separating `D_2(u)` from `Q_{1,2}(u)`. -/
def cellularShear3D (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos (2 * Real.pi * x 1) • EuclideanSpace.single 0 (1 : ℝ) +
    Real.cos (2 * Real.pi * x 0) • EuclideanSpace.single 1 (1 : ℝ)

private lemma cellularShear3D_eq_add :
    cellularShear3D =
      fun x : EuclideanSpace ℝ (Fin 3) ↦ shearPhase 0 0 1 x + shearPhase 0 1 0 x :=
  funext fun x ↦ by simp [cellularShear3D, shearPhase]

private lemma contDiff_cellularShear3D : ContDiff ℝ ∞ cellularShear3D := by
  rw [cellularShear3D_eq_add]
  exact (contDiff_shearPhase 0 0 1).add (contDiff_shearPhase 0 1 0)

private lemma coordPartial_cellularShear3D (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    coordPartial k cellularShear3D x =
      (if k = 1 then
        (-((2 * Real.pi) * Real.sin ((2 * Real.pi) * x 1))) • EuclideanSpace.single 0 (1 : ℝ)
      else 0) +
      (if k = 0 then
        (-((2 * Real.pi) * Real.sin ((2 * Real.pi) * x 0))) • EuclideanSpace.single 1 (1 : ℝ)
      else 0) := by
  have hsp : ∀ i j : Fin 3,
      (2 * Real.pi) • shearPhase (Real.pi / 2) i j x =
        -(((2 * Real.pi) * Real.sin ((2 * Real.pi) * x j)) • EuclideanSpace.single i (1 : ℝ)) :=
    fun i j ↦ by
      dsimp only [shearPhase]
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, smul_smul, ← neg_smul]
      congr 1
      ring
  rw [cellularShear3D_eq_add, coordPartial_add
    ((contDiff_shearPhase 0 0 1).differentiable (by simp) x)
    ((contDiff_shearPhase 0 1 0).differentiable (by simp) x) k,
    coordPartial_shearPhase, coordPartial_shearPhase]
  simp only [zero_add, hsp, neg_smul]

private lemma grad4_cellularShear3D (x : EuclideanSpace ℝ (Fin 3)) :
    ‖iteratedGradHSNorm 1 cellularShear3D x‖ ^ (4 : ℝ) =
      (2 * Real.pi) ^ 4 *
        (Real.sin ((2 * Real.pi) * x 0) ^ 2 + Real.sin ((2 * Real.pi) * x 1) ^ 2) ^ 2 := by
  have hsq : iteratedGradHSNormSq 1 cellularShear3D x =
      (2 * Real.pi) ^ 2 *
        (Real.sin ((2 * Real.pi) * x 0) ^ 2 + Real.sin ((2 * Real.pi) * x 1) ^ 2) := by
    rw [iteratedGradHSNormSq_one, Fin.sum_univ_three, coordPartial_cellularShear3D 0 x,
      coordPartial_cellularShear3D 1 x, coordPartial_cellularShear3D 2 x]
    have hs0 : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simp [EuclideanSpace.single]
    have hs1 : ‖(EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simp [EuclideanSpace.single]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_add, add_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_smul, hs0, hs1, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have h4 : (4 : ℝ) = ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) := by norm_num
  rw [iteratedGradHSNorm_def, Real.norm_of_nonneg (Real.sqrt_nonneg _), h4,
    Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_natCast, Real.rpow_natCast,
    Real.sq_sqrt (by rw [hsq]; positivity), hsq]
  ring

private lemma vort4_cellularShear3D (x : EuclideanSpace ℝ (Fin 3)) :
    ‖vorticity3D cellularShear3D x‖ ^ (4 : ℝ) =
      (2 * Real.pi) ^ 4 *
        (Real.sin ((2 * Real.pi) * x 1) - Real.sin ((2 * Real.pi) * x 0)) ^ 4 := by
  have hd := contDiff_cellularShear3D.differentiable (by simp) x
  have hv0 : vorticity3D cellularShear3D x 0 = 0 := by
    rw [vorticity3D_apply_zero, ← coordPartial_euclidean_apply hd,
      ← coordPartial_euclidean_apply hd, coordPartial_cellularShear3D 1 x,
      coordPartial_cellularShear3D 2 x]
    simp [Fin.reduceEq, EuclideanSpace.single]
  have hv1 : vorticity3D cellularShear3D x 1 = 0 := by
    rw [vorticity3D_apply_one, ← coordPartial_euclidean_apply hd,
      ← coordPartial_euclidean_apply hd, coordPartial_cellularShear3D 2 x,
      coordPartial_cellularShear3D 0 x]
    simp [Fin.reduceEq, EuclideanSpace.single]
  have hv2 : vorticity3D cellularShear3D x 2 =
      (2 * Real.pi) * (Real.sin ((2 * Real.pi) * x 1) - Real.sin ((2 * Real.pi) * x 0)) := by
    rw [vorticity3D_apply_two, ← coordPartial_euclidean_apply hd,
      ← coordPartial_euclidean_apply hd, coordPartial_cellularShear3D 0 x,
      coordPartial_cellularShear3D 1 x]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, PiLp.smul_apply,
      EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one]
    ring
  have hnorm_sq : ‖vorticity3D cellularShear3D x‖ ^ 2 =
      (2 * Real.pi) ^ 2 *
        (Real.sin ((2 * Real.pi) * x 1) - Real.sin ((2 * Real.pi) * x 0)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hv0, hv1, hv2]
    simp only [Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    ring
  have h4 : (4 : ℝ) = ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) := by norm_num
  rw [h4, Real.rpow_mul (norm_nonneg _), Real.rpow_natCast, Real.rpow_natCast, hnorm_sq]
  ring

private def shearAux0 (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  4 * (2 * Real.pi)⁻¹ * Real.cos ((2 * Real.pi) * y 0) * Real.sin ((2 * Real.pi) * y 1) ^ 3

private def shearAux1 (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  4 * (2 * Real.pi)⁻¹ * Real.sin ((2 * Real.pi) * y 0) ^ 3 * Real.cos ((2 * Real.pi) * y 1)

private def shearAuxPsi (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * Real.sin ((2 * Real.pi) * x 0) * Real.sin ((2 * Real.pi) * x 1)

private lemma contDiff_shearAux0 : ContDiff ℝ ∞ shearAux0 := by
  unfold shearAux0
  have hp0 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hp0))).mul
    ((Real.contDiff_sin.comp (contDiff_const.mul hp1)).pow 3))

private lemma contDiff_shearAux1 : ContDiff ℝ ∞ shearAux1 := by
  unfold shearAux1
  have hp0 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact ((contDiff_const.mul ((Real.contDiff_sin.comp (contDiff_const.mul hp0)).pow 3)).mul
    (Real.contDiff_cos.comp (contDiff_const.mul hp1)))

private lemma isSpatiallyPeriodic_trig_coord (j : Fin 3) :
    IsSpatiallyPeriodic 1 (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sin ((2 * Real.pi) * y j)) ∧
      IsSpatiallyPeriodic 1
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.cos ((2 * Real.pi) * y j)) := by
  constructor <;> (
    intro x k
    dsimp only
    by_cases hkj : k = j
    · subst hkj
      have h1 : (x + (1 : ℝ) • EuclideanSpace.single k (1 : ℝ)) k = x k + 1 := by
        simp [PiLp.add_apply, EuclideanSpace.single]
      have harg : (2 * Real.pi) * (x k + 1) = (2 * Real.pi) * x k + (1 : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [h1, harg]
      first | exact Real.sin_add_int_mul_two_pi _ 1 | exact Real.cos_add_int_mul_two_pi _ 1
    · have h0 : (x + (1 : ℝ) • EuclideanSpace.single k (1 : ℝ)) j = x j := by
        simp [PiLp.add_apply, EuclideanSpace.single, Ne.symm hkj]
      rw [h0])

private lemma isSpatiallyPeriodic_shearAux0 : IsSpatiallyPeriodic 1 shearAux0 := fun x k ↦ by
  have hcos := (isSpatiallyPeriodic_trig_coord 0).2 x k
  have hsin := (isSpatiallyPeriodic_trig_coord 1).1 x k
  dsimp only at hcos hsin
  dsimp only [shearAux0]
  rw [hcos, hsin]

private lemma isSpatiallyPeriodic_shearAux1 : IsSpatiallyPeriodic 1 shearAux1 := fun x k ↦ by
  have hsin := (isSpatiallyPeriodic_trig_coord 0).1 x k
  have hcos := (isSpatiallyPeriodic_trig_coord 1).2 x k
  dsimp only at hsin hcos
  dsimp only [shearAux1]
  rw [hsin, hcos]

private lemma coordPartial_shearAux0 (x : EuclideanSpace ℝ (Fin 3)) :
    coordPartial 0 shearAux0 x =
      -4 * Real.sin ((2 * Real.pi) * x 0) * Real.sin ((2 * Real.pi) * x 1) ^ 3 := by
  have hc0 : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hline := hasDerivAt_coordPartial_line_gen
    (contDiff_shearAux0.differentiable (by simp) x) 0
  have hc00 : ∀ s : ℝ, (x + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = x 0 + s :=
    fun s ↦ by simp [PiLp.add_apply, EuclideanSpace.single]
  have hc01 : ∀ s : ℝ, (x + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = x 1 :=
    fun s ↦ by simp [PiLp.add_apply, EuclideanSpace.single]
  have hl : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi) * (x 0 + s)) (2 * Real.pi) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).const_mul (2 * Real.pi)
  have hd := (((Real.hasDerivAt_cos ((2 * Real.pi) * (x 0 + 0))).scomp (0 : ℝ) hl).const_mul
    (4 * (2 * Real.pi)⁻¹)).mul_const (Real.sin ((2 * Real.pi) * x 1) ^ 3)
  have hfun : (fun s : ℝ ↦ shearAux0 (x + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) =
      fun s ↦ 4 * (2 * Real.pi)⁻¹ * Real.cos ((2 * Real.pi) * (x 0 + s)) *
        Real.sin ((2 * Real.pi) * x 1) ^ 3 :=
    funext fun s ↦ by dsimp only [shearAux0]; rw [hc00 s, hc01 s]
  rw [hfun] at hline
  rw [hline.unique hd, add_zero]
  simp only [smul_eq_mul]
  field_simp

private lemma coordPartial_shearAux1 (x : EuclideanSpace ℝ (Fin 3)) :
    coordPartial 1 shearAux1 x =
      -4 * Real.sin ((2 * Real.pi) * x 0) ^ 3 * Real.sin ((2 * Real.pi) * x 1) := by
  have hc0 : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hline := hasDerivAt_coordPartial_line_gen
    (contDiff_shearAux1.differentiable (by simp) x) 1
  have hc10 : ∀ s : ℝ, (x + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = x 0 :=
    fun s ↦ by simp [PiLp.add_apply, EuclideanSpace.single]
  have hc11 : ∀ s : ℝ, (x + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = x 1 + s :=
    fun s ↦ by simp [PiLp.add_apply, EuclideanSpace.single]
  have hl : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi) * (x 1 + s)) (2 * Real.pi) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x 1)).const_mul (2 * Real.pi)
  have hd := ((Real.hasDerivAt_cos ((2 * Real.pi) * (x 1 + 0))).scomp (0 : ℝ) hl).const_mul
    (4 * (2 * Real.pi)⁻¹ * Real.sin ((2 * Real.pi) * x 0) ^ 3)
  have hfun : (fun s : ℝ ↦ shearAux1 (x + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) =
      fun s ↦ (4 * (2 * Real.pi)⁻¹ * Real.sin ((2 * Real.pi) * x 0) ^ 3) *
        Real.cos ((2 * Real.pi) * (x 1 + s)) :=
    funext fun s ↦ by dsimp only [shearAux1]; rw [hc10 s, hc11 s]
  rw [hfun] at hline
  rw [hline.unique hd, add_zero]
  simp only [smul_eq_mul]
  field_simp

private lemma cellularShear3D_integral_diff_pos :
    0 < (∫ x in unitPeriodicBox 3, ‖vorticity3D cellularShear3D x‖ ^ (4 : ℝ)) -
      (∫ x in unitPeriodicBox 3, ‖iteratedGradHSNorm 1 cellularShear3D x‖ ^ (4 : ℝ)) := by
  have hc_pos : 0 < (2 * Real.pi : ℝ) := mul_pos zero_lt_two Real.pi_pos
  have hident : ∀ x : EuclideanSpace ℝ (Fin 3),
      (Real.sin ((2 * Real.pi) * x 1) - Real.sin ((2 * Real.pi) * x 0)) ^ 4 -
          (Real.sin ((2 * Real.pi) * x 0) ^ 2 + Real.sin ((2 * Real.pi) * x 1) ^ 2) ^ 2 =
        ‖shearAuxPsi x‖ ^ (2 : ℝ) + coordPartial 0 shearAux0 x + coordPartial 1 shearAux1 x :=
    fun x ↦ by
      have hψ2 : ‖shearAuxPsi x‖ ^ (2 : ℝ) =
          4 * Real.sin ((2 * Real.pi) * x 0) ^ 2 * Real.sin ((2 * Real.pi) * x 1) ^ 2 := by
        rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
        unfold shearAuxPsi
        ring
      rw [hψ2, coordPartial_shearAux0 x, coordPartial_shearAux1 x]
      ring
  have hψ_cont : Continuous shearAuxPsi :=
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous))).mul
      (Real.continuous_sin.comp
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous))
  have hψ_pos : 0 < ∫ x in unitPeriodicBox 3, ‖shearAuxPsi x‖ ^ (2 : ℝ) := by
    rw [← unitLpNorm_rpow (d := 3) zero_lt_two shearAuxPsi]
    refine Real.rpow_pos_of_pos (unitLpNorm_pos_of_continuous_pos_at zero_lt_two hψ_cont
      (x₀ := WithLp.toLp 2 fun _ ↦ (1 / 4 : ℝ))
      (fun _ ↦ by change (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1; norm_num) ?_) _
    dsimp only [shearAuxPsi]
    have ha : (2 * Real.pi) * ((WithLp.toLp 2 fun _ : Fin 3 ↦ (1 / 4 : ℝ)) 0) = Real.pi / 2 := by
      change (2 * Real.pi) * (1 / 4 : ℝ) = Real.pi / 2; ring
    rw [ha, Real.sin_pi_div_two]
    norm_num
  have hint_v4 : IntegrableOn (fun x ↦ ‖vorticity3D cellularShear3D x‖ ^ (4 : ℝ))
      (unitPeriodicBox 3) volume := by
    have hv_cont : Continuous (fun x ↦ ‖vorticity3D cellularShear3D x‖ ^ (4 : ℝ)) := by
      simp_rw [vort4_cellularShear3D]
      exact continuous_const.mul
        (((Real.continuous_sin.comp (continuous_const.mul
          (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)).sub
          (Real.continuous_sin.comp (continuous_const.mul
            (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous))).pow 4)
    exact hv_cont.continuousOn.integrableOn_compact (isCompact_unitPeriodicBox 3)
  have hint_g4 : IntegrableOn (fun x ↦ ‖iteratedGradHSNorm 1 cellularShear3D x‖ ^ (4 : ℝ))
      (unitPeriodicBox 3) volume :=
    (((contDiff_cellularShear3D.of_le (by simp)).continuous_iteratedGradHSNorm.norm.rpow_const
      fun _ ↦ Or.inr (by norm_num))).continuousOn.integrableOn_compact (isCompact_unitPeriodicBox 3)
  rw [← integral_sub hint_v4 hint_g4]
  have hpt_sub : ∀ x, ‖vorticity3D cellularShear3D x‖ ^ (4 : ℝ) -
      ‖iteratedGradHSNorm 1 cellularShear3D x‖ ^ (4 : ℝ) =
      (2 * Real.pi) ^ 4 *
        (‖shearAuxPsi x‖ ^ (2 : ℝ) + coordPartial 0 shearAux0 x + coordPartial 1 shearAux1 x) :=
    fun x ↦ by rw [vort4_cellularShear3D x, grad4_cellularShear3D x, ← mul_sub, hident x]
  simp_rw [hpt_sub]
  have hi_ψ : IntegrableOn (fun x ↦ ‖shearAuxPsi x‖ ^ (2 : ℝ)) (unitPeriodicBox 3) volume :=
    (hψ_cont.norm.rpow_const fun _ ↦ Or.inr zero_le_two).continuousOn.integrableOn_compact
      (isCompact_unitPeriodicBox 3)
  have hi0 : IntegrableOn (coordPartial 0 shearAux0) (unitPeriodicBox 3) volume :=
    ((contDiff_shearAux0.of_le (by simp)).coordPartial
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) 0).continuous.continuousOn.integrableOn_compact
      (isCompact_unitPeriodicBox 3)
  have hi1 : IntegrableOn (coordPartial 1 shearAux1) (unitPeriodicBox 3) volume :=
    ((contDiff_shearAux1.of_le (by simp)).coordPartial
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) 1).continuous.continuousOn.integrableOn_compact
      (isCompact_unitPeriodicBox 3)
  have ha1 := integral_add (hi_ψ.add hi0) hi1
  have ha2 := integral_add hi_ψ hi0
  dsimp only [Pi.add_apply] at ha1 ha2
  rw [integral_const_mul, ha1, ha2,
    unitPeriodicBox_def,
    setIntegral_coordPartial_periodicBox_eq_zero zero_lt_one isSpatiallyPeriodic_shearAux0
      (contDiff_shearAux0.of_le (by simp)) 0,
    setIntegral_coordPartial_periodicBox_eq_zero zero_lt_one isSpatiallyPeriodic_shearAux1
      (contDiff_shearAux1.of_le (by simp)) 1,
    add_zero, add_zero, ← unitPeriodicBox_def]
  exact mul_pos (pow_pos hc_pos 4) hψ_pos

/-- `cellularShear3D` is smooth, `1`-periodic, zero-mean, and divergence-free, yet satisfies
`vorticityNormD 2 cellularShear3D ≠ threeDimNormQ 1 2 cellularShear3D` (showing `D_m` and
`Q_{1,m}` do not coincide at `m = 2`). -/
theorem vorticityNormD_two_ne_threeDimNormQ_one_two :
    IsPeriodicZeroMean 1 cellularShear3D ∧
      ContDiff ℝ ∞ cellularShear3D ∧
      (∀ x, TauCeti.PDE.pointwiseDiv cellularShear3D x = 0) ∧
      vorticityNormD 2 cellularShear3D ≠ threeDimNormQ 1 2 cellularShear3D := by
  have hzm : IsPeriodicZeroMean 1 cellularShear3D := by
    rw [cellularShear3D_eq_add]
    exact (isPeriodicZeroMean_shearPhase 0 0 1).add (isPeriodicZeroMean_shearPhase 0 1 0)
      ((contDiff_shearPhase 0 0 1).continuous.continuousOn.integrableOn_compact
        (by rw [← unitPeriodicBox_def]; exact isCompact_unitPeriodicBox 3))
      ((contDiff_shearPhase 0 1 0).continuous.continuousOn.integrableOn_compact
        (by rw [← unitPeriodicBox_def]; exact isCompact_unitPeriodicBox 3))
  have hdiv : ∀ x, TauCeti.PDE.pointwiseDiv cellularShear3D x = 0 := fun x ↦ by
    rw [TauCeti.PDE.pointwiseDiv_apply, cellularShear3D_eq_add,
      fderiv_fun_add ((contDiff_shearPhase 0 0 1).differentiable (by simp) x)
        ((contDiff_shearPhase 0 1 0).differentiable (by simp) x)]
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      ((fderiv ℝ (shearPhase 0 0 1) x :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) +
        (fderiv ℝ (shearPhase 0 1 0) x :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) = 0
    rw [map_add, ← TauCeti.PDE.pointwiseDiv_apply, ← TauCeti.PDE.pointwiseDiv_apply,
      pointwiseDiv_shearPhase 0 (by decide), pointwiseDiv_shearPhase 0 (by decide), add_zero]
  refine ⟨hzm, contDiff_cellularShear3D, hdiv, ?_⟩
  have hint_diff := cellularShear3D_integral_diff_pos
  intro heq
  rw [vorticityNormD_apply, threeDimNormQ_apply, show (2 : ℝ) * 2 = 4 by norm_num] at heq
  have hα : scalingExponent 1 2 3 = 4 / 5 := by rw [scalingExponent_three]; norm_num
  rw [hα] at heq
  have hpow5 := congrArg (fun z : ℝ ↦ z ^ (5 : ℝ)) heq
  rw [← Real.rpow_mul (unitLpNorm_nonneg 4 _), ← Real.rpow_mul (unitLpNorm_nonneg 4 _),
    show (4 / 5 : ℝ) * 5 = 4 by norm_num,
    unitLpNorm_rpow (d := 3) (p := 4) (by norm_num),
    unitLpNorm_rpow (d := 3) (p := 4) (by norm_num)] at hpow5
  linarith

end Papers.arxiv_2206_00414

end
