module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kapica, Radosław Zawiski,
   "Conditions for asymptotic stability of first order scalar differential-difference equation
   with complex coefficients", arXiv:2204.08729, https://arxiv.org/abs/2204.08729, DOI:
   https://doi.org/10.24425/acs.2023.146962. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08729.Fact2Kernels

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Principle of Linearized Instability for Retarded Delay Equations (Fact 2(ii))

Formalizes part (ii) of Fact 2 (Eq. (5), L150) in
Kapica and Zawiski, *Conditions for asymptotic stability of first order scalar
differential-difference equation with complex coefficients*, `arXiv:2204.08729` (2022-10-24): if
$f$ is $C^1$ near an equilibrium $x_0$ and all characteristic roots of the linearized equation
$x'(t) = A x(t) + B x(t - \tau)$ lie in the open right half-plane $\mathbb{C}_+$, then $x_0$ is
unstable (`IsUnstable f τ x₀`).

The proof constructs a nontrivial exponentially decaying backward solution on $(-\infty, 0]$ via a
contraction fixed point in a weighted space of bounded continuous functions using the dichotomy
Green's kernel `greenKernel`, verifies the nonlinear DDE via Fubini's theorem and the jump identity
`integral_greenKernel_diff_toEuclideanLin`, and shifts backward time to contradict Lyapunov
stability.

## Main declarations

* `exists_backward_unstable_solution`: existence of a nontrivial $C^1$ shifted solution `y` on
  $(-\infty, 0]$ solving $y'(u) = f(x_0 + y(u), x_0 + y(u - \tau))$ for $u < 0$ with exponential
  decay as $u \to -\infty$ and $y(-1) \ne 0$ (assuming `[NeZero n]`, i.e., $n \ge 1$, and
  `ContDiffAt ℝ 1`).
* `fact2_unstable`: principle of linearized instability (`Fact 2(ii)`), under `[NeZero n]` and
  `ContDiffAt ℝ 1`.
* `fact2_unstable_zero_degenerate`: verifies that `n = 0` is degenerate (`hspec` holds vacuously
  because `characteristicDet = 1`, while `IsLyapunovStable` holds unconditionally).
-/

public section

open Filter MeasureTheory Set Metric
open scoped Topology Interval NNReal

namespace Papers.arxiv_2204_08729

/-! ### 1. Kernel Measurability, Continuity, and Weighted Green Integral Bounds -/

section GreenIntegralBounds

private lemma norm_toEuclideanLin_le_sum {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin X v‖ ≤ ((n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |X i j|) * ‖v‖ := by
  have hcoord (i : Fin n) :
      ‖(Matrix.toEuclideanLin X v) i‖ ≤ (∑ a : Fin n, ∑ b : Fin n, |X a b|) * ‖v‖ := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    change ‖∑ j : Fin n, X i j * v j‖ ≤ _
    rw [Real.norm_eq_abs]
    have hsum :
        ∑ j : Fin n, |X i j * v j| ≤ (∑ j : Fin n, |X i j|) * ‖v‖ := by
      calc ∑ j : Fin n, |X i j * v j|
          = ∑ j : Fin n, |X i j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j : Fin n, |X i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left
              (Real.norm_eq_abs (v j) ▸ PiLp.norm_apply_le v j) (abs_nonneg _)
        _ = (∑ j : Fin n, |X i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    have hrow : ∑ j : Fin n, |X i j| ≤ ∑ a : Fin n, ∑ b : Fin n, |X a b| :=
      Finset.single_le_sum (f := fun a : Fin n ↦ ∑ b : Fin n, |X a b|)
        (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (hsum.trans (mul_le_mul_of_nonneg_right hrow (norm_nonneg _)))
  let M : ℝ := ∑ a : Fin n, ∑ b : Fin n, |X a b|
  have hM : 0 ≤ M :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq : ‖Matrix.toEuclideanLin X v‖ ^ 2 ≤ ((n : ℝ) * M * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖(Matrix.toEuclideanLin X v) i‖ ^ 2
        ≤ ∑ _i : Fin n, (M * ‖v‖) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ = (n : ℝ) * (M * ‖v‖) ^ 2 := by simp
      _ ≤ (n : ℝ) ^ 2 * (M * ‖v‖) ^ 2 := by
          have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            rcases n with _ | n
            · norm_num
            · have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
              nlinarith
          exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
      _ = ((n : ℝ) * M * ‖v‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private noncomputable def toEuclideanCLM {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous (Matrix.toEuclideanLin X)
    ((n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |X i j|) (norm_toEuclideanLin_le_sum X)

private lemma toEuclideanCLM_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    toEuclideanCLM X v = Matrix.toEuclideanLin X v :=
  rfl

private lemma measurable_greenKernel_entry {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      0 < s.re)
    (i j : Fin n) :
    Measurable (fun u : ℝ ↦ greenKernel A B τ u i j) := by
  refine measurable_of_continuousOn_compl_singleton (0 : ℝ) fun u hu ↦ ?_
  have hc := continuousAt_greenKernel A B hτ hroots hu
  exact ((continuous_apply j).continuousAt.comp
    ((continuous_apply i).continuousAt.comp hc)).continuousWithinAt

private lemma norm_toEuclideanLin_greenKernel_le_max {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) {τ C₁ C₂ α₂ : ℝ} (hC₂ : 0 ≤ C₂) (hα₂ : 0 < α₂)
    (h1 : ∀ u ≥ (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖ ≤ C₁ * ‖v‖)
    (h2 : ∀ u < (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖ ≤ C₂ * Real.exp (α₂ * u) * ‖v‖)
    (u : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖ ≤ max C₁ C₂ * ‖v‖ := by
  rcases le_or_gt 0 u with hu | hu
  · exact (h1 u hu v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hexp : Real.exp (α₂ * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα₂.le hu.le)
    calc ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖
        ≤ C₂ * Real.exp (α₂ * u) * ‖v‖ := h2 u hu v
      _ ≤ C₂ * 1 * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC₂) (norm_nonneg _)
      _ = C₂ * ‖v‖ := by rw [mul_one]
      _ ≤ max C₁ C₂ * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private lemma measurable_greenKernel_prod {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      0 < s.re)
    {G : ℝ → EuclideanSpace ℝ (Fin n)} (hG : Continuous G) (d : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦
      Matrix.toEuclideanLin (greenKernel A B τ (p.1 - d - p.2)) (G p.2)) := by
  have heq : (fun p : ℝ × ℝ ↦
      Matrix.toEuclideanLin (greenKernel A B τ (p.1 - d - p.2)) (G p.2)) =
      fun p ↦ WithLp.toLp 2 (fun i : Fin n ↦
        ∑ j : Fin n, greenKernel A B τ (p.1 - d - p.2) i j * G p.2 j) := by
    ext p i
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hm1 : Measurable (fun p : ℝ × ℝ ↦ greenKernel A B τ (p.1 - d - p.2) i j) :=
    (measurable_greenKernel_entry A B hτ hroots i j).comp
      ((continuous_fst.sub continuous_const).sub continuous_snd).measurable
  have hm2 : Measurable (fun p : ℝ × ℝ ↦ G p.2 j) :=
    ((PiLp.continuous_apply 2 _ j).comp (hG.comp continuous_snd)).measurable
  exact hm1.mul hm2

private lemma integrableOn_greenKernel_mul {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) {τ C₁ C₂ α₂ β M : ℝ}
    (hτ : 0 < τ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hα₂ : 0 < α₂) (hβ : 0 < β) (_hM : 0 ≤ M)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      0 < s.re)
    (h1 : ∀ u ≥ (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖ ≤ C₁ * ‖v‖)
    (h2 : ∀ u < (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖ ≤ C₂ * Real.exp (α₂ * u) * ‖v‖)
    {G : ℝ → EuclideanSpace ℝ (Fin n)} (hG_cont : Continuous G)
    (hG_bd : ∀ s ≤ (0 : ℝ), ‖G s‖ ≤ M * Real.exp (β * s)) (t : ℝ) :
    IntegrableOn
      (fun s : ℝ ↦ Matrix.toEuclideanLin (greenKernel A B τ (t - s)) (G s)) (Iic 0) := by
  have hmeas : Measurable
      (fun s : ℝ ↦ Matrix.toEuclideanLin (greenKernel A B τ (t - s)) (G s)) := by
    have hcomp := (measurable_greenKernel_prod A B hτ hroots hG_cont 0).comp
      (measurable_const.prodMk measurable_id : Measurable fun s : ℝ ↦ (t, s))
    simpa only [Function.comp_def, sub_zero] using hcomp
  have hdom : IntegrableOn (fun s : ℝ ↦ (max C₁ C₂ * M) * Real.exp (β * s)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hβ 0).const_mul _
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Iic fun s hs ↦ ?_
  have hK := norm_toEuclideanLin_greenKernel_le_max A B hC₂.le hα₂ h1 h2 (t - s) (G s)
  have hmax_nonneg : 0 ≤ max C₁ C₂ := le_trans hC₁.le (le_max_left _ _)
  calc ‖Matrix.toEuclideanLin (greenKernel A B τ (t - s)) (G s)‖
      ≤ max C₁ C₂ * ‖G s‖ := hK
    _ ≤ max C₁ C₂ * (M * Real.exp (β * s)) := mul_le_mul_of_nonneg_left (hG_bd s hs) hmax_nonneg
    _ = (max C₁ C₂ * M) * Real.exp (β * s) := by ring

private lemma continuous_greenKernel_integral {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) {τ C₁ C₂ α₂ β M : ℝ}
    (hτ : 0 < τ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hα₂ : 0 < α₂) (hβ : 0 < β) (hM : 0 ≤ M)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      0 < s.re)
    (h1 : ∀ u ≥ (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖ ≤ C₁ * ‖v‖)
    (h2 : ∀ u < (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖ ≤ C₂ * Real.exp (α₂ * u) * ‖v‖)
    {G : ℝ → EuclideanSpace ℝ (Fin n)} (hG_cont : Continuous G)
    (hG_bd : ∀ s ≤ (0 : ℝ), ‖G s‖ ≤ M * Real.exp (β * s)) :
    Continuous (fun t : ℝ ↦
      ∫ s in Iic (0 : ℝ), Matrix.toEuclideanLin (greenKernel A B τ (t - s)) (G s)) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  refine continuousAt_of_dominated
    (bound := fun s : ℝ ↦ (max C₁ C₂ * M) * Real.exp (β * s)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun t ↦ ?_
    exact (integrableOn_greenKernel_mul A B hτ hC₁ hC₂ hα₂ hβ hM hroots h1 h2 hG_cont hG_bd
      t).aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ ae_restrict_of_forall_mem measurableSet_Iic fun s hs ↦ ?_
    have hK := norm_toEuclideanLin_greenKernel_le_max A B hC₂.le hα₂ h1 h2 (t - s) (G s)
    have hmax_nonneg : 0 ≤ max C₁ C₂ := le_trans hC₁.le (le_max_left _ _)
    exact hK.trans ((mul_le_mul_of_nonneg_left (hG_bd s hs) hmax_nonneg).trans_eq (by ring))
  · exact (integrableOn_exp_mul_Iic hβ 0).const_mul _
  · refine ae_restrict_of_ae ?_
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t₀ := by
      rw [ae_iff]
      simp [measure_singleton]
    refine hne.mono fun s hs ↦ ?_
    have hsub : t₀ - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
    have hK_cont : ContinuousAt (fun t ↦ greenKernel A B τ (t - s)) t₀ :=
      ContinuousAt.comp (f := fun t : ℝ ↦ t - s) (g := greenKernel A B τ)
        (continuousAt_greenKernel A B hτ hroots hsub) (continuous_sub_right s).continuousAt
    have heq : (fun t ↦ Matrix.toEuclideanLin (greenKernel A B τ (t - s)) (G s)) =
        fun t ↦ WithLp.toLp 2 (fun i : Fin n ↦
          ∑ j : Fin n, greenKernel A B τ (t - s) i j * G s j) := by
      ext t i
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rfl
    rw [heq]
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun i ↦ ?_)
    change Tendsto (fun t ↦ ∑ j : Fin n, greenKernel A B τ (t - s) i j * G s j)
      (𝓝 t₀) (𝓝 (∑ j : Fin n, greenKernel A B τ (t₀ - s) i j * G s j))
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    exact (((continuous_apply j).continuousAt.comp
      ((continuous_apply i).continuousAt.comp hK_cont))).mul continuousAt_const

private lemma norm_exp_smul_greenKernel_integral_le {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) {τ C₁ C₂ α₂ β M : ℝ}
    (hτ : 0 < τ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hα₂ : 0 < α₂) (hβ : β = α₂ / 2) (hM : 0 ≤ M)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      0 < s.re)
    (h1 : ∀ u ≥ (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖ ≤ C₁ * ‖v‖)
    (h2 : ∀ u < (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖ ≤ C₂ * Real.exp (α₂ * u) * ‖v‖)
    {G : ℝ → EuclideanSpace ℝ (Fin n)} (hG_cont : Continuous G)
    (hG_bd : ∀ s ≤ (0 : ℝ), ‖G s‖ ≤ M * Real.exp (β * s)) {t : ℝ} (ht : t ≤ 0) :
    Real.exp (-β * t) *
        ‖∫ s in Iic (0 : ℝ), Matrix.toEuclideanLin (greenKernel A B τ (t - s)) (G s)‖ ≤
      ((C₁ + C₂) / β) * M := by
  have hβ_pos : 0 < β := by linarith
  have hint := integrableOn_greenKernel_mul A B hτ hC₁ hC₂ hα₂ hβ_pos hM hroots h1 h2 hG_cont
    hG_bd t
  let F : ℝ → ℝ := fun s ↦
    Real.exp (-β * t) * ‖Matrix.toEuclideanLin (greenKernel A B τ (t - s)) (G s)‖
  have hF_int : IntegrableOn F (Iic 0) := hint.norm.const_mul (Real.exp (-β * t))
  have hle_int : Real.exp (-β * t) *
      ‖∫ s in Iic (0 : ℝ), Matrix.toEuclideanLin (greenKernel A B τ (t - s)) (G s)‖ ≤
      ∫ s in Iic (0 : ℝ), F s := by
    calc Real.exp (-β * t) *
          ‖∫ s in Iic (0 : ℝ), Matrix.toEuclideanLin (greenKernel A B τ (t - s)) (G s)‖
        ≤ Real.exp (-β * t) *
            ∫ s in Iic (0 : ℝ), ‖Matrix.toEuclideanLin (greenKernel A B τ (t - s)) (G s)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.exp_pos _).le
      _ = ∫ s in Iic (0 : ℝ), F s := (integral_const_mul _ _).symm
  have hunion : Iic t ∪ Ioc t 0 = Iic (0 : ℝ) := Iic_union_Ioc_eq_Iic ht
  have hdisj : Disjoint (Iic t) (Ioc t 0) := Iic_disjoint_Ioc le_rfl
  have hsplit : ∫ s in Iic (0 : ℝ), F s =
      (∫ s in Iic t, F s) + (∫ s in Ioc t 0, F s) := by
    rw [← hunion]
    exact setIntegral_union hdisj measurableSet_Ioc
      (hF_int.mono_set (Iic_subset_Iic.mpr ht))
      (hF_int.mono_set Ioc_subset_Iic_self)
  have hleft : ∫ s in Iic t, F s ≤ (C₁ / β) * M := by
    have hdom1 : IntegrableOn (fun s ↦ (C₁ * M * Real.exp (-β * t)) * Real.exp (β * s)) (Iic t) :=
      (integrableOn_exp_mul_Iic hβ_pos t).const_mul _
    have hmono : ∫ s in Iic t, F s ≤
        ∫ s in Iic t, (C₁ * M * Real.exp (-β * t)) * Real.exp (β * s) := by
      refine setIntegral_mono_on (hF_int.mono_set (Iic_subset_Iic.mpr ht)) hdom1
        measurableSet_Iic fun s hs ↦ ?_
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs
      have hs0 : s ≤ 0 := hs.trans ht
      have hK1 := h1 (t - s) hts (G s)
      calc F s = Real.exp (-β * t) * ‖Matrix.toEuclideanLin (greenKernel A B τ (t - s)) (G s)‖ :=
            rfl
        _ ≤ Real.exp (-β * t) * (C₁ * ‖G s‖) :=
            mul_le_mul_of_nonneg_left hK1 (Real.exp_pos _).le
        _ ≤ Real.exp (-β * t) * (C₁ * (M * Real.exp (β * s))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hG_bd s hs0) hC₁.le)
              (Real.exp_pos _).le
        _ = (C₁ * M * Real.exp (-β * t)) * Real.exp (β * s) := by ring
    calc ∫ s in Iic t, F s
        ≤ ∫ s in Iic t, (C₁ * M * Real.exp (-β * t)) * Real.exp (β * s) := hmono
      _ = (C₁ * M * Real.exp (-β * t)) * ∫ s in Iic t, Real.exp (β * s) :=
          integral_const_mul _ _
      _ = (C₁ * M * Real.exp (-β * t)) * (Real.exp (β * t) / β) := by
          rw [integral_exp_mul_Iic hβ_pos t]
      _ = (C₁ / β) * M := by
          rw [show (C₁ * M * Real.exp (-β * t)) * (Real.exp (β * t) / β) =
              (C₁ / β) * M * (Real.exp (-β * t) * Real.exp (β * t)) by ring,
            ← Real.exp_add, show -β * t + β * t = 0 by ring, Real.exp_zero, mul_one]
  have hright : ∫ s in Ioc t 0, F s ≤ (C₂ / β) * M := by
    have hdom2 :
        IntegrableOn (fun s ↦ (C₂ * M * Real.exp (β * t)) * Real.exp ((-β) * s)) (Ioc t 0) :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ_pos) t).mono_set
        Ioc_subset_Ioi_self).const_mul _
    have hmono : ∫ s in Ioc t 0, F s ≤
        ∫ s in Ioc t 0, (C₂ * M * Real.exp (β * t)) * Real.exp ((-β) * s) := by
      refine setIntegral_mono_on (hF_int.mono_set Ioc_subset_Iic_self) hdom2
        measurableSet_Ioc fun s hs ↦ ?_
      have hts : t - s < 0 := sub_neg.mpr hs.1
      have hs0 : s ≤ 0 := hs.2
      have hK2 := h2 (t - s) hts (G s)
      have hexp_eq :
          Real.exp (-β * t) * Real.exp (α₂ * (t - s)) * Real.exp (β * s) =
            Real.exp (β * t) * Real.exp ((-β) * s) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hβ]
        ring
      calc F s = Real.exp (-β * t) * ‖Matrix.toEuclideanLin (greenKernel A B τ (t - s)) (G s)‖ :=
            rfl
        _ ≤ Real.exp (-β * t) * (C₂ * Real.exp (α₂ * (t - s)) * ‖G s‖) :=
            mul_le_mul_of_nonneg_left hK2 (Real.exp_pos _).le
        _ ≤ Real.exp (-β * t) * (C₂ * Real.exp (α₂ * (t - s)) * (M * Real.exp (β * s))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hG_bd s hs0) (mul_nonneg hC₂.le (Real.exp_pos _).le))
              (Real.exp_pos _).le
        _ = C₂ * M * (Real.exp (-β * t) * Real.exp (α₂ * (t - s)) * Real.exp (β * s)) := by ring
        _ = (C₂ * M * Real.exp (β * t)) * Real.exp ((-β) * s) := by rw [hexp_eq]; ring
    have hset : ∫ s in Ioc t 0, Real.exp ((-β) * s) ≤ ∫ s in Ioi t, Real.exp ((-β) * s) :=
      setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ_pos) t)
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Eventually.of_forall fun _ h ↦ h.1)
    calc ∫ s in Ioc t 0, F s
        ≤ ∫ s in Ioc t 0, (C₂ * M * Real.exp (β * t)) * Real.exp ((-β) * s) := hmono
      _ = (C₂ * M * Real.exp (β * t)) * ∫ s in Ioc t 0, Real.exp ((-β) * s) :=
          integral_const_mul _ _
      _ ≤ (C₂ * M * Real.exp (β * t)) * ∫ s in Ioi t, Real.exp ((-β) * s) :=
          mul_le_mul_of_nonneg_left hset (by positivity)
      _ = (C₂ * M * Real.exp (β * t)) * (Real.exp (-β * t) / β) := by
          rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hβ_pos) t, neg_mul, neg_div_neg_eq]
      _ = (C₂ / β) * M := by
          rw [show (C₂ * M * Real.exp (β * t)) * (Real.exp (-β * t) / β) =
              (C₂ / β) * M * (Real.exp (β * t) * Real.exp (-β * t)) by ring,
            ← Real.exp_add, show β * t + -β * t = 0 by ring, Real.exp_zero, mul_one]
  calc Real.exp (-β * t) *
        ‖∫ s in Iic (0 : ℝ), Matrix.toEuclideanLin (greenKernel A B τ (t - s)) (G s)‖
      ≤ ∫ s in Iic (0 : ℝ), F s := hle_int
    _ = (∫ s in Iic t, F s) + (∫ s in Ioc t 0, F s) := hsplit
    _ ≤ (C₁ / β) * M + (C₂ / β) * M := add_le_add hleft hright
    _ = ((C₁ + C₂) / β) * M := by ring

private lemma intervalIntegrable_toEuclideanLin_greenKernel {n : ℕ}
    (A B M : Matrix (Fin n) (Fin n) ℝ) {τ C₁ C₂ α₂ : ℝ} (hτ : 0 < τ) (hC₂ : 0 ≤ C₂)
    (hα₂ : 0 < α₂)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      0 < s.re)
    (h1 : ∀ u ≥ (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖ ≤ C₁ * ‖v‖)
    (h2 : ∀ u < (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖ ≤ C₂ * Real.exp (α₂ * u) * ‖v‖)
    (v : EuclideanSpace ℝ (Fin n)) (d s a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin (greenKernel A B τ (t - d - s)) v))
      volume a b := by
  have heq : (fun t : ℝ ↦ Matrix.toEuclideanLin (greenKernel A B τ (t - d - s)) v) =
      fun t ↦ WithLp.toLp 2 (fun i : Fin n ↦
        ∑ j : Fin n, greenKernel A B τ (t - d - s) i j * v j) := by
    ext t i
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rfl
  have hm1 :
      Measurable (fun t : ℝ ↦ Matrix.toEuclideanLin (greenKernel A B τ (t - d - s)) v) := by
    rw [heq]
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact ((measurable_greenKernel_entry A B hτ hroots i j).comp
      ((continuous_id.sub continuous_const).sub continuous_const).measurable).mul measurable_const
  have hm : Measurable (fun t : ℝ ↦
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin (greenKernel A B τ (t - d - s)) v)) :=
    (toEuclideanCLM M).continuous.measurable.comp hm1
  refine (intervalIntegrable_const (c := ‖toEuclideanCLM M‖ * max C₁ C₂ * ‖v‖)).mono_fun'
    hm.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  exact ((toEuclideanCLM M).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left
      (norm_toEuclideanLin_greenKernel_le_max A B hC₂ hα₂ h1 h2 (t - d - s) v)
      (norm_nonneg _)).trans_eq (by ring))

private lemma integrable_uncurry_toEuclideanLin_greenKernel {n : ℕ}
    (A B M : Matrix (Fin n) (Fin n) ℝ) {τ C₁ C₂ α₂ β M_G : ℝ}
    (hτ : 0 < τ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hα₂ : 0 < α₂) (hβ : 0 < β)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      0 < s.re)
    (h1 : ∀ u ≥ (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖ ≤ C₁ * ‖v‖)
    (h2 : ∀ u < (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖ ≤ C₂ * Real.exp (α₂ * u) * ‖v‖)
    {G : ℝ → EuclideanSpace ℝ (Fin n)} (hG_cont : Continuous G)
    (hG_bd : ∀ s ≤ (0 : ℝ), ‖G s‖ ≤ M_G * Real.exp (β * s))
    (d : ℝ) {u₀ u₁ : ℝ} (hu : u₀ ≤ u₁) :
    Integrable (fun p : ℝ × ℝ ↦
      Matrix.toEuclideanLin M
        (Matrix.toEuclideanLin (greenKernel A B τ (p.1 - d - p.2)) (G p.2)))
      ((volume.restrict (uIoc u₀ u₁)).prod (volume.restrict (Iic (0 : ℝ)))) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ Matrix.toEuclideanLin M
      (Matrix.toEuclideanLin (greenKernel A B τ (p.1 - d - p.2)) (G p.2))) :=
    (toEuclideanCLM M).continuous.measurable.comp
      (measurable_greenKernel_prod A B hτ hroots hG_cont d)
  have hfin : volume (uIoc u₀ u₁) ≠ ⊤ := by
    rw [uIoc_of_le hu]; exact measure_Ioc_lt_top.ne
  have hprod_dom : Integrable (fun p : ℝ × ℝ ↦
      (1 : ℝ) * ((‖toEuclideanCLM M‖ * max C₁ C₂ * M_G) * Real.exp (β * p.2)))
      ((volume.restrict (uIoc u₀ u₁)).prod (volume.restrict (Iic (0 : ℝ)))) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := hfin)).mul_prod
      ((integrableOn_exp_mul_Iic hβ 0).const_mul _)
  refine hprod_dom.mono' hm.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  refine ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_Iic) fun p hp ↦ ?_
  have hLM := (toEuclideanCLM M).le_opNorm
    (Matrix.toEuclideanLin (greenKernel A B τ (p.1 - d - p.2)) (G p.2))
  have hK := norm_toEuclideanLin_greenKernel_le_max A B hC₂ hα₂ h1 h2 (p.1 - d - p.2) (G p.2)
  have hG_s := hG_bd p.2 hp.2
  calc ‖Matrix.toEuclideanLin M
        (Matrix.toEuclideanLin (greenKernel A B τ (p.1 - d - p.2)) (G p.2))‖
      ≤ ‖toEuclideanCLM M‖ *
          ‖Matrix.toEuclideanLin (greenKernel A B τ (p.1 - d - p.2)) (G p.2)‖ := hLM
    _ ≤ ‖toEuclideanCLM M‖ * (max C₁ C₂ * ‖G p.2‖) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ ≤ ‖toEuclideanCLM M‖ * (max C₁ C₂ * (M_G * Real.exp (β * p.2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hG_s (le_trans hC₁ (le_max_left _ _)))
          (norm_nonneg _)
    _ = (1 : ℝ) * ((‖toEuclideanCLM M‖ * max C₁ C₂ * M_G) * Real.exp (β * p.2)) := by ring

end GreenIntegralBounds

/-! ### 2. Weighted Function Evaluation and Backward Contraction Fixed Point -/

section ContractionSetup

private abbrev BCF (n : ℕ) :=
  BoundedContinuousFunction (Iic (0 : ℝ)) (EuclideanSpace ℝ (Fin n))

private noncomputable def evalDecay {n : ℕ} (β : ℝ) (z : BCF n) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Real.exp (β * min t 0) • z ⟨min t 0, min_le_right t 0⟩

private lemma evalDecay_of_nonpos {n : ℕ} (β : ℝ) (z : BCF n) {t : ℝ} (ht : t ≤ 0) :
    evalDecay β z t = Real.exp (β * t) • z ⟨t, ht⟩ := by
  have hmin : min t 0 = t := min_eq_left ht
  simp only [evalDecay]
  congr 1
  · rw [hmin]
  · exact congrArg z (Subtype.ext hmin)

private lemma continuous_evalDecay {n : ℕ} (β : ℝ) (z : BCF n) :
    Continuous (evalDecay β z) := by
  have hmin : Continuous (fun t : ℝ ↦ (⟨min t 0, min_le_right t 0⟩ : Iic (0 : ℝ))) :=
    (continuous_id.min continuous_const).subtype_mk _
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_id.min continuous_const))).smul
    (z.continuous.comp hmin)

private lemma norm_evalDecay_le {n : ℕ} {β : ℝ} (z : BCF n) (t : ℝ) :
    ‖evalDecay β z t‖ ≤ ‖z‖ * Real.exp (β * min t 0) := by
  rw [evalDecay, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right (z.norm_coe_le_norm _) (Real.exp_pos _).le

private lemma norm_evalDecay_le_norm {n : ℕ} {β : ℝ} (hβ : 0 < β) (z : BCF n) (t : ℝ) :
    ‖evalDecay β z t‖ ≤ ‖z‖ := by
  have hexp : Real.exp (β * min t 0) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le (min_le_right t 0))
  exact (norm_evalDecay_le z t).trans (mul_le_of_le_one_right (norm_nonneg z) hexp)

private lemma norm_evalDecay_sub_le {n : ℕ} (β : ℝ) (z₁ z₂ : BCF n) (t : ℝ) :
    ‖evalDecay β z₁ t - evalDecay β z₂ t‖ ≤ dist z₁ z₂ * Real.exp (β * min t 0) := by
  rw [evalDecay, evalDecay, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_comm]
  have hdist : ‖z₁ ⟨min t 0, min_le_right t 0⟩ - z₂ ⟨min t 0, min_le_right t 0⟩‖ ≤
      dist z₁ z₂ := by
    simpa only [dist_eq_norm] using z₁.dist_coe_le_dist ⟨min t 0, min_le_right t 0⟩
  exact mul_le_mul_of_nonneg_right hdist (Real.exp_pos _).le

private lemma unstable_contraction_fixedPoint {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (hτ : 0 < τ) (heq : IsEquilibrium f x₀)
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (x₀, x₀))
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix (jacobianFst f x₀))
      (toComplexMatrix (jacobianSnd f x₀)) τ s = 0 → 0 < s.re) :
    ∃ (y φ : ℝ → EuclideanSpace ℝ (Fin n)) (R β η₀ M_G : ℝ),
      0 < R ∧ 0 < β ∧ 0 ≤ M_G ∧ Continuous y ∧ Continuous φ ∧
      Continuous (fun s ↦ nonlinearRemainder f x₀ (y s) (y (s - τ))) ∧ y (-1) ≠ 0 ∧
      (∀ t : ℝ, HasDerivAt φ (Matrix.toEuclideanLin (jacobianFst f x₀) (φ t) +
        Matrix.toEuclideanLin (jacobianSnd f x₀) (φ (t - τ))) t) ∧
      (∀ t ≤ (0 : ℝ), ‖y t‖ ≤ R * Real.exp (β * t)) ∧
      (∀ s ≤ (0 : ℝ), ‖nonlinearRemainder f x₀ (y s) (y (s - τ))‖ ≤ M_G * Real.exp (β * s)) ∧
      (∀ t ≤ (0 : ℝ), y t = η₀ • φ t +
        ∫ s in Iic (0 : ℝ), Matrix.toEuclideanLin (greenKernel (jacobianFst f x₀)
          (jacobianSnd f x₀) τ (t - s)) (nonlinearRemainder f x₀ (y s) (y (s - τ)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let A : Matrix (Fin n) (Fin n) ℝ := jacobianFst f x₀
  let B : Matrix (Fin n) (Fin n) ℝ := jacobianSnd f x₀
  let g : E → E → E := nonlinearRemainder f x₀
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨s₀, hs₀_det⟩ := exists_characteristicDet_eq_zero (toComplexMatrix A) (toComplexMatrix B)
    hτ.le
  have hs₀_re : 0 < s₀.re := hroots s₀ hs₀_det
  obtain ⟨α₂, hα₂, hdet_strip, C₂, hC₂, hbd_neg⟩ := greenKernel_bound_neg A B hτ hroots
  obtain ⟨C₁, hC₁, hbd_nonneg⟩ := greenKernel_bound_nonneg A B hτ hroots
  have hα₂_lt_s₀ : α₂ < s₀.re := by
    by_contra hle
    exact hdet_strip s₀ hs₀_re.le (not_lt.mp hle) hs₀_det
  let β : ℝ := α₂ / 2
  have hβ_pos : 0 < β := half_pos hα₂.1
  have hβ_lt_s₀ : β < s₀.re := by dsimp [β]; linarith
  obtain ⟨φ, hφ_ne, hφ_deriv, Mφ, hMφ_pos, hφ_bd⟩ := exists_real_linear_mode hn A B hs₀_det
  have hφ_norm_pos : 0 < ‖φ (-1)‖ := norm_pos_iff.mpr hφ_ne
  let K_I : ℝ := (C₁ + C₂) / β
  have hK_I_pos : 0 < K_I := div_pos (add_pos hC₁ hC₂) hβ_pos
  let ε : ℝ := min (1 / (8 * K_I)) (‖φ (-1)‖ / (16 * K_I * Mφ))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_contr : 2 * K_I * ε ≤ 1 / 4 := by
    have h1 : ε ≤ 1 / (8 * K_I) := min_le_left _ _
    calc 2 * K_I * ε ≤ 2 * K_I * (1 / (8 * K_I)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 4 := by field_simp [hK_I_pos.ne']; norm_num
  have hε_lower : 2 * K_I * ε ≤ ‖φ (-1)‖ / (8 * Mφ) := by
    have h2 : ε ≤ ‖φ (-1)‖ / (16 * K_I * Mφ) := min_le_right _ _
    calc 2 * K_I * ε ≤ 2 * K_I * (‖φ (-1)‖ / (16 * K_I * Mφ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ‖φ (-1)‖ / (8 * Mφ) := by field_simp [hK_I_pos.ne', hMφ_pos.ne']; norm_num
  obtain ⟨r_lip, hr_lip_pos, hlip⟩ := exists_ball_lipschitz_remainder hf hε_pos
  let R_ball : ℝ := r_lip / 2
  have hR_pos : 0 < R_ball := half_pos hr_lip_pos
  have hR_lt : R_ball < r_lip := half_lt_self hr_lip_pos
  let η₀ : ℝ := R_ball / (2 * Mφ)
  have hη₀_pos : 0 < η₀ := div_pos hR_pos (mul_pos zero_lt_two hMφ_pos)
  have hη₀_Mφ : η₀ * Mφ = R_ball / 2 := by
    dsimp [η₀]; field_simp [hMφ_pos.ne']
  let G_fn (z : BCF n) (s : ℝ) : E := g (evalDecay β z s) (evalDecay β z (s - τ))
  have hG_cont_of (z : BCF n) (hz : z ∈ closedBall (0 : BCF n) R_ball) :
      Continuous (G_fn z) := by
    have hz_norm : ‖z‖ ≤ R_ball := mem_closedBall_zero_iff.mp hz
    have hev_lt : ∀ s : ℝ, ‖evalDecay β z s‖ < r_lip := fun s ↦
      (norm_evalDecay_le_norm hβ_pos z s).trans_lt (hz_norm.trans_lt hR_lt)
    rw [Metric.continuous_iff]
    intro s δ hδ
    have hy_cont := continuous_evalDecay β z
    obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuous_iff.mp hy_cont s (δ / (2 * ε)) (by positivity)
    obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuous_iff.mp (hy_cont.comp (continuous_sub_right τ))
      s (δ / (2 * ε)) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s' hs' ↦ ?_⟩
    have h1 := hd₁ s' (lt_of_lt_of_le hs' (min_le_left _ _))
    have h2 := hd₂ s' (lt_of_lt_of_le hs' (min_le_right _ _))
    rw [dist_eq_norm] at h1 h2 ⊢
    dsimp only [Function.comp_def] at h2
    have hl := hlip (evalDecay β z s') (evalDecay β z (s' - τ)) (evalDecay β z s)
      (evalDecay β z (s - τ)) (hev_lt s') (hev_lt (s' - τ)) (hev_lt s) (hev_lt (s - τ))
    have hsum : ε * (‖evalDecay β z s' - evalDecay β z s‖ +
        ‖evalDecay β z (s' - τ) - evalDecay β z (s - τ)‖) < δ := by
      calc ε * (‖evalDecay β z s' - evalDecay β z s‖ +
            ‖evalDecay β z (s' - τ) - evalDecay β z (s - τ)‖)
          < ε * (δ / (2 * ε) + δ / (2 * ε)) :=
            mul_lt_mul_of_pos_left (add_lt_add h1 h2) hε_pos
        _ = δ := by field_simp [hε_pos.ne']; ring
    exact hl.trans_lt hsum
  have hG_bd_of (z : BCF n) (hz : z ∈ closedBall (0 : BCF n) R_ball) :
      ∀ s ≤ (0 : ℝ), ‖G_fn z s‖ ≤ (2 * ε * R_ball) * Real.exp (β * s) := by
    intro s hs
    have hz_norm : ‖z‖ ≤ R_ball := mem_closedBall_zero_iff.mp hz
    have h1 : ‖evalDecay β z s‖ ≤ R_ball * Real.exp (β * s) := by
      simpa only [min_eq_left hs] using (norm_evalDecay_le z s).trans
        (mul_le_mul_of_nonneg_right hz_norm (Real.exp_pos _).le)
    have hsτ : s - τ ≤ 0 := by linarith
    have h2 : ‖evalDecay β z (s - τ)‖ ≤ R_ball * Real.exp (β * s) := by
      have hexp_le : Real.exp (β * (s - τ)) ≤ Real.exp (β * s) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc ‖evalDecay β z (s - τ)‖
          ≤ ‖z‖ * Real.exp (β * (s - τ)) := by
            simpa only [min_eq_left hsτ] using norm_evalDecay_le z (s - τ)
        _ ≤ R_ball * Real.exp (β * s) :=
            mul_le_mul hz_norm hexp_le (Real.exp_pos _).le hR_pos.le
    have hlt1 : ‖evalDecay β z s‖ < r_lip :=
      (norm_evalDecay_le_norm hβ_pos z s).trans_lt (hz_norm.trans_lt hR_lt)
    have hlt2 : ‖evalDecay β z (s - τ)‖ < r_lip :=
      (norm_evalDecay_le_norm hβ_pos z (s - τ)).trans_lt (hz_norm.trans_lt hR_lt)
    have h0 : ‖(0 : E)‖ < r_lip := by simpa using hr_lip_pos
    have hl := hlip (evalDecay β z s) (evalDecay β z (s - τ)) 0 0 hlt1 hlt2 h0 h0
    simp only [nonlinearRemainder_zero_zero heq, sub_zero] at hl
    exact hl.trans (by nlinarith)
  let I_fn (z : BCF n) (t : ℝ) : E :=
    ∫ s in Iic (0 : ℝ), Matrix.toEuclideanLin (greenKernel A B τ (t - s)) (G_fn z s)
  have hI_cont_of (z : BCF n) (hz : z ∈ closedBall (0 : BCF n) R_ball) :
      Continuous (I_fn z) :=
    continuous_greenKernel_integral A B hτ hC₁ hC₂ hα₂.1 hβ_pos (by positivity) hroots
      hbd_nonneg hbd_neg (hG_cont_of z hz) (hG_bd_of z hz)
  have hI_bd_of (z : BCF n) (hz : z ∈ closedBall (0 : BCF n) R_ball)
      {t : ℝ} (ht : t ≤ 0) :
      Real.exp (-β * t) * ‖I_fn z t‖ ≤ (1 / 4) * R_ball := by
    have hb := norm_exp_smul_greenKernel_integral_le A B hτ hC₁ hC₂ hα₂.1 rfl (by positivity)
      hroots hbd_nonneg hbd_neg (hG_cont_of z hz) (hG_bd_of z hz) ht
    calc Real.exp (-β * t) * ‖I_fn z t‖
        ≤ K_I * (2 * ε * R_ball) := hb
      _ = (2 * K_I * ε) * R_ball := by ring
      _ ≤ (1 / 4) * R_ball := mul_le_mul_of_nonneg_right hε_contr hR_pos.le
  let S := closedBall (0 : BCF n) R_ball
  let rawMap (z : BCF n) (t : Iic (0 : ℝ)) : E :=
    Real.exp (-β * (t : ℝ)) • (η₀ • φ (t : ℝ) + I_fn z (t : ℝ))
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun u ↦ (hφ_deriv u).continuousAt
  have hφ_exp_bd (t : ℝ) (ht : t ≤ 0) : Real.exp (-β * t) * ‖η₀ • φ t‖ ≤ R_ball / 2 := by
    have h1 : ‖φ t‖ ≤ Mφ * Real.exp (β * t) :=
      (hφ_bd t ht).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hβ_lt_s₀.le ht)) hMφ_pos.le)
    rw [norm_smul, Real.norm_of_nonneg hη₀_pos.le]
    calc Real.exp (-β * t) * (η₀ * ‖φ t‖)
        ≤ Real.exp (-β * t) * (η₀ * (Mφ * Real.exp (β * t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hη₀_pos.le) (Real.exp_pos _).le
      _ = (η₀ * Mφ) * (Real.exp (-β * t) * Real.exp (β * t)) := by ring
      _ = R_ball / 2 := by
          rw [← Real.exp_add, show -β * t + β * t = 0 by ring, Real.exp_zero, mul_one, hη₀_Mφ]
  have hraw_bd (z : S) (t : Iic (0 : ℝ)) : ‖rawMap z.1 t‖ ≤ R_ball := by
    dsimp [rawMap]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have htri := norm_add_le (η₀ • φ (t : ℝ)) (I_fn z.1 (t : ℝ))
    have hm := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-β * (t : ℝ))).le
    have h1 := hφ_exp_bd (t : ℝ) t.2
    have h2 := hI_bd_of z.1 z.2 t.2
    linarith
  have hraw_cont (z : S) : Continuous (rawMap z.1) := by
    have h1 : Continuous (fun t : Iic (0 : ℝ) ↦ Real.exp (-β * (t : ℝ))) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)
    have h2 : Continuous (fun t : Iic (0 : ℝ) ↦ η₀ • φ (t : ℝ) + I_fn z.1 (t : ℝ)) :=
      ((hφ_cont.comp continuous_subtype_val).const_smul η₀).add
        ((hI_cont_of z.1 z.2).comp continuous_subtype_val)
    exact h1.smul h2
  let Φ : S → S := fun z ↦
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (rawMap z.1) (hraw_cont z) R_ball (hraw_bd z),
      mem_closedBall_zero_iff.mpr
        (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hR_pos.le (hraw_bd z))⟩
  have hΦ_contr : ContractingWith (1 / 4 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    change dist (Φ z₁).1 (Φ z₂).1 ≤ ((1 / 4 : ℝ≥0) : ℝ) * dist z₁.1 z₂.1
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    have hdiff_eval :
        (Φ z₁).1 t - (Φ z₂).1 t = Real.exp (-β * (t : ℝ)) •
          ∫ s in Iic (0 : ℝ), Matrix.toEuclideanLin (greenKernel A B τ ((t : ℝ) - s))
            (G_fn z₁.1 s - G_fn z₂.1 s) := by
      change rawMap z₁.1 t - rawMap z₂.1 t = _
      dsimp [rawMap, I_fn]
      rw [← smul_sub, add_sub_add_left_eq_sub]
      congr 1
      have hi1 := integrableOn_greenKernel_mul A B hτ hC₁ hC₂ hα₂.1 hβ_pos (by positivity) hroots
        hbd_nonneg hbd_neg (hG_cont_of z₁.1 z₁.2) (hG_bd_of z₁.1 z₁.2) (t : ℝ)
      have hi2 := integrableOn_greenKernel_mul A B hτ hC₁ hC₂ hα₂.1 hβ_pos (by positivity) hroots
        hbd_nonneg hbd_neg (hG_cont_of z₂.1 z₂.2) (hG_bd_of z₂.1 z₂.2) (t : ℝ)
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
      rw [map_sub]
    have hGdiff_bd (s : ℝ) (hs : s ≤ 0) :
        ‖G_fn z₁.1 s - G_fn z₂.1 s‖ ≤ (2 * ε * dist z₁.1 z₂.1) * Real.exp (β * s) := by
      have hz1 : ‖z₁.1‖ ≤ R_ball := mem_closedBall_zero_iff.mp z₁.2
      have hz2 : ‖z₂.1‖ ≤ R_ball := mem_closedBall_zero_iff.mp z₂.2
      have hlt1 : ‖evalDecay β z₁.1 s‖ < r_lip :=
        (norm_evalDecay_le_norm hβ_pos z₁.1 s).trans_lt (hz1.trans_lt hR_lt)
      have hlt2 : ‖evalDecay β z₁.1 (s - τ)‖ < r_lip :=
        (norm_evalDecay_le_norm hβ_pos z₁.1 (s - τ)).trans_lt (hz1.trans_lt hR_lt)
      have hlt3 : ‖evalDecay β z₂.1 s‖ < r_lip :=
        (norm_evalDecay_le_norm hβ_pos z₂.1 s).trans_lt (hz2.trans_lt hR_lt)
      have hlt4 : ‖evalDecay β z₂.1 (s - τ)‖ < r_lip :=
        (norm_evalDecay_le_norm hβ_pos z₂.1 (s - τ)).trans_lt (hz2.trans_lt hR_lt)
      have hl := hlip (evalDecay β z₁.1 s) (evalDecay β z₁.1 (s - τ))
        (evalDecay β z₂.1 s) (evalDecay β z₂.1 (s - τ)) hlt1 hlt2 hlt3 hlt4
      have hd1 : ‖evalDecay β z₁.1 s - evalDecay β z₂.1 s‖ ≤ dist z₁.1 z₂.1 * Real.exp (β * s) := by
        simpa only [min_eq_left hs] using norm_evalDecay_sub_le β z₁.1 z₂.1 s
      have hsτ : s - τ ≤ 0 := by linarith
      have hd2 : ‖evalDecay β z₁.1 (s - τ) - evalDecay β z₂.1 (s - τ)‖ ≤
          dist z₁.1 z₂.1 * Real.exp (β * s) := by
        have hexp_le : Real.exp (β * (s - τ)) ≤ Real.exp (β * s) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc ‖evalDecay β z₁.1 (s - τ) - evalDecay β z₂.1 (s - τ)‖
            ≤ dist z₁.1 z₂.1 * Real.exp (β * (s - τ)) := by
              simpa only [min_eq_left hsτ] using norm_evalDecay_sub_le β z₁.1 z₂.1 (s - τ)
          _ ≤ dist z₁.1 z₂.1 * Real.exp (β * s) :=
              mul_le_mul_of_nonneg_left hexp_le dist_nonneg
      exact hl.trans (by nlinarith)
    have hb := norm_exp_smul_greenKernel_integral_le A B hτ hC₁ hC₂ hα₂.1 rfl (by positivity)
      hroots hbd_nonneg hbd_neg ((hG_cont_of z₁.1 z₁.2).sub (hG_cont_of z₂.1 z₂.2)) hGdiff_bd t.2
    rw [dist_eq_norm, hdiff_eval, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-β * (t : ℝ)) *
          ‖∫ s in Iic (0 : ℝ), Matrix.toEuclideanLin (greenKernel A B τ ((t : ℝ) - s))
            (G_fn z₁.1 s - G_fn z₂.1 s)‖
        ≤ K_I * (2 * ε * dist z₁.1 z₂.1) := hb
      _ = (2 * K_I * ε) * dist z₁.1 z₂.1 := by ring
      _ ≤ ((1 / 4 : ℝ≥0) : ℝ) * dist z₁.1 z₂.1 := by
          norm_num; exact mul_le_mul_of_nonneg_right hε_contr dist_nonneg
  have : Nonempty S := ⟨⟨0, mem_closedBall_self hR_pos.le⟩⟩
  have : CompleteSpace S := isClosed_closedBall.isComplete.completeSpace_coe
  let z_star : S := hΦ_contr.fixedPoint Φ
  have hz_fix : Φ z_star = z_star := hΦ_contr.fixedPoint_isFixedPt
  let y : ℝ → E := evalDecay β z_star.1
  let G : ℝ → E := G_fn z_star.1
  have hy_cont : Continuous y := continuous_evalDecay β z_star.1
  have hG_cont : Continuous G := hG_cont_of z_star.1 z_star.2
  have hG_bd : ∀ s ≤ (0 : ℝ), ‖G s‖ ≤ (2 * ε * R_ball) * Real.exp (β * s) :=
    hG_bd_of z_star.1 z_star.2
  have hy_eq : ∀ t ≤ (0 : ℝ), y t = η₀ • φ t + I_fn z_star.1 t := by
    intro t ht
    have hz_pt : (Φ z_star).1 ⟨t, ht⟩ = z_star.1 ⟨t, ht⟩ :=
      congrArg (fun w : S ↦ w.1 ⟨t, ht⟩) hz_fix
    have hraw : Real.exp (-β * t) • (η₀ • φ t + I_fn z_star.1 t) = z_star.1 ⟨t, ht⟩ := by
      simpa [Φ, rawMap] using hz_pt
    dsimp only [y]
    rw [evalDecay_of_nonpos β z_star.1 ht, ← hraw, smul_smul, ← Real.exp_add,
      show β * t + -β * t = 0 by ring, Real.exp_zero, one_smul]
  have hy_bd : ∀ t ≤ (0 : ℝ), ‖y t‖ ≤ R_ball * Real.exp (β * t) := by
    intro t ht
    have hz_norm : ‖z_star.1‖ ≤ R_ball := mem_closedBall_zero_iff.mp z_star.2
    simpa only [min_eq_left ht] using (norm_evalDecay_le z_star.1 t).trans
      (mul_le_mul_of_nonneg_right hz_norm (Real.exp_pos _).le)
  have hy_neg1 : y (-1) ≠ 0 := by
    have heq1 := hy_eq (-1) (by norm_num)
    have hI_norm : ‖I_fn z_star.1 (-1)‖ ≤ (1 / 4) * η₀ * ‖φ (-1)‖ := by
      have hb := norm_exp_smul_greenKernel_integral_le A B hτ hC₁ hC₂ hα₂.1 rfl (by positivity)
        hroots hbd_nonneg hbd_neg hG_cont hG_bd (by norm_num : (-1 : ℝ) ≤ 0)
      have hexp_ge1 : 1 ≤ Real.exp (-β * (-1 : ℝ)) :=
        Real.one_le_exp (by nlinarith)
      have hR_eq : R_ball = 2 * η₀ * Mφ := by linarith
      calc ‖I_fn z_star.1 (-1)‖
          ≤ Real.exp (-β * (-1 : ℝ)) * ‖I_fn z_star.1 (-1)‖ :=
            le_mul_of_one_le_left (norm_nonneg _) hexp_ge1
        _ ≤ K_I * (2 * ε * R_ball) := hb
        _ = (2 * K_I * ε) * (2 * η₀ * Mφ) := by rw [hR_eq]; ring
        _ ≤ (‖φ (-1)‖ / (8 * Mφ)) * (2 * η₀ * Mφ) :=
            mul_le_mul_of_nonneg_right hε_lower (by positivity)
        _ = (1 / 4) * η₀ * ‖φ (-1)‖ := by field_simp [hMφ_pos.ne']; norm_num
    have hrev := norm_sub_norm_le (η₀ • φ (-1)) (-I_fn z_star.1 (-1))
    rw [sub_neg_eq_add, ← heq1, norm_neg, norm_smul, Real.norm_of_nonneg hη₀_pos.le] at hrev
    have hpos : 0 < (3 / 4 : ℝ) * η₀ * ‖φ (-1)‖ := by positivity
    exact norm_pos_iff.mp (lt_of_lt_of_le hpos (by linarith))
  exact ⟨y, φ, R_ball, β, η₀, 2 * ε * R_ball, hR_pos, hβ_pos, by positivity, hy_cont, hφ_cont,
    hG_cont, hy_neg1, hφ_deriv, hy_bd, hG_bd, hy_eq⟩

end ContractionSetup

/-! ### 3. Backward Solution Verification and Instability (`fact2_unstable`) -/

section MainTheorems

private lemma integral_diff_of_greenKernel_fixedPt {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {τ : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix (jacobianFst f x₀))
      (toComplexMatrix (jacobianSnd f x₀)) τ s = 0 → 0 < s.re)
    {y φ : ℝ → EuclideanSpace ℝ (Fin n)} {β η₀ M_G : ℝ}
    (hβ : 0 < β) (hM_G : 0 ≤ M_G)
    (hφ_cont : Continuous φ)
    (hφ_deriv : ∀ t : ℝ, HasDerivAt φ (Matrix.toEuclideanLin (jacobianFst f x₀) (φ t) +
      Matrix.toEuclideanLin (jacobianSnd f x₀) (φ (t - τ))) t)
    (hG_cont : Continuous (fun s ↦ nonlinearRemainder f x₀ (y s) (y (s - τ))))
    (hy_bd_G : ∀ s ≤ (0 : ℝ), ‖nonlinearRemainder f x₀ (y s) (y (s - τ))‖ ≤
      M_G * Real.exp (β * s))
    (hy_eq : ∀ t ≤ (0 : ℝ), y t = η₀ • φ t +
      ∫ s in Iic (0 : ℝ), Matrix.toEuclideanLin (greenKernel (jacobianFst f x₀)
        (jacobianSnd f x₀) τ (t - s)) (nonlinearRemainder f x₀ (y s) (y (s - τ))))
    {u₀ u₁ : ℝ} (hu : u₀ < u₁) (hu1 : u₁ < 0) :
    y u₁ - y u₀ = ∫ t in u₀..u₁, f (x₀ + y t) (x₀ + y (t - τ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let A : Matrix (Fin n) (Fin n) ℝ := jacobianFst f x₀
  let B : Matrix (Fin n) (Fin n) ℝ := jacobianSnd f x₀
  let G : ℝ → E := fun s ↦ nonlinearRemainder f x₀ (y s) (y (s - τ))
  let I_fn : ℝ → E := fun t ↦
    ∫ s in Iic (0 : ℝ), Matrix.toEuclideanLin (greenKernel A B τ (t - s)) (G s)
  obtain ⟨α₂, hα₂, _, C₂, hC₂, hbd_neg⟩ := greenKernel_bound_neg A B hτ hroots
  obtain ⟨C₁, hC₁, hbd_nonneg⟩ := greenKernel_bound_nonneg A B hτ hroots
  have hI_cont : Continuous I_fn :=
    continuous_greenKernel_integral A B hτ hC₁ hC₂ hα₂.1 hβ hM_G hroots hbd_nonneg hbd_neg
      hG_cont hy_bd_G
  have hu0 : u₀ < 0 := hu.trans hu1
  have hφ_rhs_cont : Continuous (fun t ↦ Matrix.toEuclideanLin A (φ t) +
      Matrix.toEuclideanLin B (φ (t - τ))) :=
    ((toEuclideanCLM A).continuous.comp hφ_cont).add
      ((toEuclideanCLM B).continuous.comp (hφ_cont.comp (continuous_sub_right τ)))
  have hφ_ftc : η₀ • (φ u₁ - φ u₀) =
      ∫ t in u₀..u₁, (Matrix.toEuclideanLin A (η₀ • φ t) +
        Matrix.toEuclideanLin B (η₀ • φ (t - τ))) := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hφ_deriv t) (hφ_rhs_cont.intervalIntegrable u₀ u₁)
    rw [← hsub, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [smul_add, map_smul, A, B]
  have hG_int_u : IntegrableOn G (Iic 0) :=
    ((integrableOn_exp_mul_Iic hβ 0).const_mul M_G).mono' hG_cont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iic fun s hs ↦ hy_bd_G s hs)
  let KA : ℝ → ℝ → E := fun t s ↦
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin (greenKernel A B τ (t - s)) (G s))
  let KB : ℝ → ℝ → E := fun t s ↦
    Matrix.toEuclideanLin B (Matrix.toEuclideanLin (greenKernel A B τ (t - τ - s)) (G s))
  have hKA_int : Integrable (Function.uncurry KA)
      ((volume.restrict (uIoc u₀ u₁)).prod (volume.restrict (Iic (0 : ℝ)))) := by
    have hraw := integrable_uncurry_toEuclideanLin_greenKernel A B A hτ hC₁.le hC₂.le hα₂.1 hβ
      hroots hbd_nonneg hbd_neg hG_cont hy_bd_G 0 hu.le
    simp only [sub_zero] at hraw
    exact hraw
  have hKB_int : Integrable (Function.uncurry KB)
      ((volume.restrict (uIoc u₀ u₁)).prod (volume.restrict (Iic (0 : ℝ)))) :=
    integrable_uncurry_toEuclideanLin_greenKernel A B B hτ hC₁.le hC₂.le hα₂.1 hβ hroots
      hbd_nonneg hbd_neg hG_cont hy_bd_G τ hu.le
  have hKA_swap := intervalIntegral_integral_swap hKA_int
  have hKB_swap := intervalIntegral_integral_swap hKB_int
  have hKA_s : IntegrableOn (fun s ↦ ∫ t in u₀..u₁, KA t s) (Iic 0) := by
    have hs_int : Integrable (fun s ↦ ∫ t in uIoc u₀ u₁, KA t s) (volume.restrict (Iic (0 : ℝ))) :=
      hKA_int.integral_prod_right
    refine hs_int.congr (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [uIoc_of_le hu.le, ← intervalIntegral.integral_of_le hu.le]
  have hKB_s : IntegrableOn (fun s ↦ ∫ t in u₀..u₁, KB t s) (Iic 0) := by
    have hs_int : Integrable (fun s ↦ ∫ t in uIoc u₀ u₁, KB t s) (volume.restrict (Iic (0 : ℝ))) :=
      hKB_int.integral_prod_right
    refine hs_int.congr (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [uIoc_of_le hu.le, ← intervalIntegral.integral_of_le hu.le]
  have hdiff_int : I_fn u₁ - I_fn u₀ =
      (∫ t in u₀..u₁, G t) +
        ∫ t in u₀..u₁, (Matrix.toEuclideanLin A (I_fn t) +
          Matrix.toEuclideanLin B (I_fn (t - τ))) := by
    have hi_u1 := integrableOn_greenKernel_mul A B hτ hC₁ hC₂ hα₂.1 hβ hM_G hroots hbd_nonneg
      hbd_neg hG_cont hy_bd_G u₁
    have hi_u0 := integrableOn_greenKernel_mul A B hτ hC₁ hC₂ hα₂.1 hβ hM_G hroots hbd_nonneg
      hbd_neg hG_cont hy_bd_G u₀
    have hne0 : ∀ᵐ s ∂(volume.restrict (Iic (0 : ℝ))), s ≠ u₀ :=
      ae_restrict_of_ae (by rw [ae_iff]; simp [measure_singleton])
    have hne1 : ∀ᵐ s ∂(volume.restrict (Iic (0 : ℝ))), s ≠ u₁ :=
      ae_restrict_of_ae (by rw [ae_iff]; simp [measure_singleton])
    have hae_eq : (fun s ↦ Matrix.toEuclideanLin (greenKernel A B τ (u₁ - s)) (G s) -
        Matrix.toEuclideanLin (greenKernel A B τ (u₀ - s)) (G s)) =ᵐ[volume.restrict (Iic 0)]
        fun s ↦ (if s ∈ Ioo u₀ u₁ then G s else 0) +
          ((∫ t in u₀..u₁, KA t s) + (∫ t in u₀..u₁, KB t s)) := by
      filter_upwards [hne0, hne1] with s hs0 hs1
      rw [integral_greenKernel_diff_toEuclideanLin A B hτ hroots hu hs0 hs1 (G s)]
      congr 1
      have hKA_t : IntervalIntegrable (fun t ↦ KA t s) volume u₀ u₁ := by
        simpa only [KA, sub_zero] using
          intervalIntegrable_toEuclideanLin_greenKernel A B A hτ hC₂.le hα₂.1 hroots
            hbd_nonneg hbd_neg (G s) 0 s u₀ u₁
      have hKB_t : IntervalIntegrable (fun t ↦ KB t s) volume u₀ u₁ :=
        intervalIntegrable_toEuclideanLin_greenKernel A B B hτ hC₂.le hα₂.1 hroots
          hbd_nonneg hbd_neg (G s) τ s u₀ u₁
      exact intervalIntegral.integral_add hKA_t hKB_t
    have hI_ind : IntegrableOn (fun s ↦ if s ∈ Ioo u₀ u₁ then G s else 0) (Iic 0) := by
      rw [show (fun s ↦ if s ∈ Ioo u₀ u₁ then G s else 0) = (Ioo u₀ u₁).indicator G from
        funext fun s ↦ (Set.indicator_apply (Ioo u₀ u₁) G s).symm]
      exact hG_int_u.integrable.indicator measurableSet_Ioo
    have hI_ind_val :
        ∫ s in Iic (0 : ℝ), (if s ∈ Ioo u₀ u₁ then G s else 0) = ∫ t in u₀..u₁, G t := by
      rw [show (fun s ↦ if s ∈ Ioo u₀ u₁ then G s else 0) = (Ioo u₀ u₁).indicator G from
        funext fun s ↦ (Set.indicator_apply (Ioo u₀ u₁) G s).symm]
      rw [setIntegral_indicator measurableSet_Ioo]
      have hinter : Iic (0 : ℝ) ∩ Ioo u₀ u₁ = Ioo u₀ u₁ := by
        ext s
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(h.2.trans hu1).le, h⟩⟩
      rw [hinter, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu.le]
    have hA_comm :
        ∫ t in u₀..u₁, ∫ s in Iic (0 : ℝ), KA t s =
          ∫ t in u₀..u₁, Matrix.toEuclideanLin A (I_fn t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hi_t := integrableOn_greenKernel_mul A B hτ hC₁ hC₂ hα₂.1 hβ hM_G hroots hbd_nonneg
        hbd_neg hG_cont hy_bd_G t
      exact (toEuclideanCLM A).integral_comp_comm hi_t
    have hB_comm :
        ∫ t in u₀..u₁, ∫ s in Iic (0 : ℝ), KB t s =
          ∫ t in u₀..u₁, Matrix.toEuclideanLin B (I_fn (t - τ)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hi_tτ := integrableOn_greenKernel_mul A B hτ hC₁ hC₂ hα₂.1 hβ hM_G hroots hbd_nonneg
        hbd_neg hG_cont hy_bd_G (t - τ)
      have hcomp := (toEuclideanCLM B).integral_comp_comm hi_tτ
      simpa only [toEuclideanCLM_apply, show ∀ s : ℝ, t - τ - s = (t - τ) - s from fun _ ↦ rfl]
        using hcomp
    have hIA_int : IntervalIntegrable (fun t ↦ Matrix.toEuclideanLin A (I_fn t)) volume u₀ u₁ :=
      ((toEuclideanCLM A).continuous.comp hI_cont).intervalIntegrable u₀ u₁
    have hIB_int :
        IntervalIntegrable (fun t ↦ Matrix.toEuclideanLin B (I_fn (t - τ))) volume u₀ u₁ :=
      ((toEuclideanCLM B).continuous.comp
        (hI_cont.comp (continuous_sub_right τ))).intervalIntegrable u₀ u₁
    calc I_fn u₁ - I_fn u₀
        = ∫ s in Iic (0 : ℝ),
            (Matrix.toEuclideanLin (greenKernel A B τ (u₁ - s)) (G s) -
              Matrix.toEuclideanLin (greenKernel A B τ (u₀ - s)) (G s)) :=
          (integral_sub hi_u1 hi_u0).symm
      _ = ∫ s in Iic (0 : ℝ),
            ((if s ∈ Ioo u₀ u₁ then G s else 0) +
              ((∫ t in u₀..u₁, KA t s) + (∫ t in u₀..u₁, KB t s))) :=
          integral_congr_ae hae_eq
      _ = (∫ s in Iic (0 : ℝ), (if s ∈ Ioo u₀ u₁ then G s else 0)) +
            ((∫ s in Iic (0 : ℝ), ∫ t in u₀..u₁, KA t s) +
              (∫ s in Iic (0 : ℝ), ∫ t in u₀..u₁, KB t s)) := by
          rw [integral_add
              (f := fun s ↦ if s ∈ Ioo u₀ u₁ then G s else 0)
              (g := fun s ↦ (∫ t in u₀..u₁, KA t s) + (∫ t in u₀..u₁, KB t s))
              hI_ind (hKA_s.add hKB_s),
            integral_add
              (f := fun s ↦ ∫ t in u₀..u₁, KA t s)
              (g := fun s ↦ ∫ t in u₀..u₁, KB t s)
              hKA_s hKB_s]
      _ = (∫ t in u₀..u₁, G t) +
            ((∫ t in u₀..u₁, ∫ s in Iic (0 : ℝ), KA t s) +
              (∫ t in u₀..u₁, ∫ s in Iic (0 : ℝ), KB t s)) := by
          rw [hI_ind_val, hKA_swap, hKB_swap]
      _ = (∫ t in u₀..u₁, G t) +
            ((∫ t in u₀..u₁, Matrix.toEuclideanLin A (I_fn t)) +
              (∫ t in u₀..u₁, Matrix.toEuclideanLin B (I_fn (t - τ)))) := by
          rw [hA_comm, hB_comm]
      _ = (∫ t in u₀..u₁, G t) +
            ∫ t in u₀..u₁, (Matrix.toEuclideanLin A (I_fn t) +
              Matrix.toEuclideanLin B (I_fn (t - τ))) := by
          rw [intervalIntegral.integral_add hIA_int hIB_int]
  have hint_φ : IntervalIntegrable
      (fun t ↦ Matrix.toEuclideanLin A (η₀ • φ t) + Matrix.toEuclideanLin B (η₀ • φ (t - τ)))
      volume u₀ u₁ :=
    (((toEuclideanCLM A).continuous.comp (hφ_cont.const_smul η₀)).add
      ((toEuclideanCLM B).continuous.comp
        ((hφ_cont.comp (continuous_sub_right τ)).const_smul η₀))).intervalIntegrable
      u₀ u₁
  have hint_I : IntervalIntegrable
      (fun t ↦ Matrix.toEuclideanLin A (I_fn t) +
        Matrix.toEuclideanLin B (I_fn (t - τ)))
      volume u₀ u₁ :=
    (((toEuclideanCLM A).continuous.comp hI_cont).add
      ((toEuclideanCLM B).continuous.comp
        (hI_cont.comp (continuous_sub_right τ)))).intervalIntegrable u₀ u₁
  have hint_G : IntervalIntegrable G volume u₀ u₁ := hG_cont.intervalIntegrable u₀ u₁
  rw [hy_eq u₁ hu1.le, hy_eq u₀ hu0.le, add_sub_add_comm, ← smul_sub, hφ_ftc, hdiff_int,
    add_comm (∫ t in u₀..u₁, G t), ← add_assoc,
    ← intervalIntegral.integral_add hint_φ hint_I,
    ← intervalIntegral.integral_add (hint_φ.add hint_I) hint_G]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hu.le] at ht
  have ht0 : t ≤ 0 := ht.2.trans hu1.le
  have htτ0 : t - τ ≤ 0 := by linarith
  have hA_eq : Matrix.toEuclideanLin (jacobianFst f x₀) (η₀ • φ t) +
      Matrix.toEuclideanLin (jacobianFst f x₀) (I_fn t) =
      Matrix.toEuclideanLin (jacobianFst f x₀) (y t) := by
    rw [← map_add, ← hy_eq t ht0]
  have hB_eq : Matrix.toEuclideanLin (jacobianSnd f x₀) (η₀ • φ (t - τ)) +
      Matrix.toEuclideanLin (jacobianSnd f x₀) (I_fn (t - τ)) =
      Matrix.toEuclideanLin (jacobianSnd f x₀) (y (t - τ)) := by
    rw [← map_add, ← hy_eq (t - τ) htτ0]
  dsimp only [G, A, B]
  rw [nonlinearRemainder_apply, ← hA_eq, ← hB_eq]
  abel

/-- Existence of a nontrivial backward-decaying shifted solution `y` solving the nonlinear delay
equation `y'(u) = f (x₀ + y u) (x₀ + y (u - τ))` on `(-∞, 0)` when all characteristic roots of
the linearization at `x₀` have strictly positive real part. -/
theorem exists_backward_unstable_solution {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (hτ : 0 < τ) (heq : IsEquilibrium f x₀)
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (x₀, x₀))
    (hspec : ∀ s : ℂ,
      characteristicDet (jacobianFstC f x₀) (jacobianSndC f x₀) τ s = 0 → s ∈ cPlus) :
    ∃ (y : ℝ → EuclideanSpace ℝ (Fin n)) (R β : ℝ),
      0 < R ∧ 0 < β ∧ Continuous y ∧ y (-1) ≠ 0 ∧
      (∀ t ≤ (0 : ℝ), ‖y t‖ ≤ R * Real.exp (β * t)) ∧
      (∀ u < (0 : ℝ), HasDerivAt y (f (x₀ + y u) (x₀ + y (u - τ))) u) := by
  have hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix (jacobianFst f x₀))
      (toComplexMatrix (jacobianSnd f x₀)) τ s = 0 → 0 < s.re := by
    intro s hs
    have hs' : characteristicDet (jacobianFstC f x₀) (jacobianSndC f x₀) τ s = 0 := by
      simpa only [jacobianFstC_def, jacobianSndC_def] using hs
    exact (mem_cPlus_iff s).mp (hspec s hs')
  obtain ⟨y, φ, R, β, η₀, M_G, hR, hβ, hM_G, hy_cont, hφ_cont, hG_cont, hy_neg1, hφ_deriv,
    hy_bd, hy_bd_G, hy_eq⟩ :=
    unstable_contraction_fixedPoint f τ x₀ hτ heq hf hroots
  have hy_int_diff : ∀ u₀ u₁ : ℝ, u₀ < u₁ → u₁ < 0 →
      y u₁ - y u₀ = ∫ t in u₀..u₁, f (x₀ + y t) (x₀ + y (t - τ)) :=
    fun u₀ u₁ hu hu1 ↦ integral_diff_of_greenKernel_fixedPt f x₀ hτ hroots hβ hM_G
      hφ_cont hφ_deriv hG_cont hy_bd_G hy_eq hu hu1
  have hy_deriv : ∀ u < (0 : ℝ), HasDerivAt y (f (x₀ + y u) (x₀ + y (u - τ))) u := by
    intro u hu
    let rhs : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ f (x₀ + y t) (x₀ + y (t - τ))
    have hrhs_eq : rhs = fun t ↦ Matrix.toEuclideanLin (jacobianFst f x₀) (y t) +
        Matrix.toEuclideanLin (jacobianSnd f x₀) (y (t - τ)) +
        nonlinearRemainder f x₀ (y t) (y (t - τ)) := by
      funext t
      simp only [rhs, nonlinearRemainder_apply]
      abel
    have hrhs_cont : Continuous rhs := by
      rw [hrhs_eq]
      exact (((toEuclideanCLM (jacobianFst f x₀)).continuous.comp hy_cont).add
        ((toEuclideanCLM (jacobianSnd f x₀)).continuous.comp
          (hy_cont.comp (continuous_sub_right τ)))).add hG_cont
    let u₀ : ℝ := u - 1
    have hderiv_int : HasDerivAt (fun v ↦ y u₀ + ∫ t in u₀..v, rhs t) (rhs u) u :=
      (intervalIntegral.integral_hasDerivAt_right
        (hrhs_cont.intervalIntegrable u₀ u)
        (hrhs_cont.stronglyMeasurableAtFilter volume (𝓝 u))
        hrhs_cont.continuousAt).const_add (y u₀)
    refine hderiv_int.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by linarith : u₀ < u) hu] with v hv
    exact eq_add_of_sub_eq' (hy_int_diff u₀ v hv.1 hv.2)
  exact ⟨y, R, β, hR, hβ, hy_cont, hy_neg1, hy_bd, hy_deriv⟩

/-- **Principle of Linearized Instability (Fact 2(ii))**: if $f$ is $C^1$ near an equilibrium
$x_0$ (`IsEquilibrium f x₀`) and every characteristic root of the linearized delay equation
$x'(t) = J_1 f(x_0, x_0) x(t) + J_2 f(x_0, x_0) x(t - \tau)$ has strictly positive real part
(`s ∈ cPlus`), then $x_0$ is unstable (`IsUnstable f τ x₀`). -/
theorem fact2_unstable {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (hτ : 0 < τ) (heq : IsEquilibrium f x₀)
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (x₀, x₀))
    (hspec : ∀ s : ℂ,
      characteristicDet (jacobianFstC f x₀) (jacobianSndC f x₀) τ s = 0 → s ∈ cPlus) :
    IsUnstable f τ x₀ := by
  obtain ⟨y, R, β, hR, hβ, hy_cont, hy_neg1, hy_bd, hy_deriv⟩ :=
    exists_backward_unstable_solution f τ x₀ hτ heq hf hspec
  rw [isUnstable_iff, isLyapunovStable_def]
  intro hstab
  set ε₀ : ℝ := ‖y (-1)‖
  have hε₀ : 0 < ε₀ := norm_pos_iff.mpr hy_neg1
  obtain ⟨δ, hδ, hbound⟩ := hstab ε₀ hε₀
  let T : ℝ := R / (β * δ)
  have hT_pos : 0 < T := div_pos hR (mul_pos hβ hδ)
  have hexp_lt : R * Real.exp (-β * (T + 1)) < δ := by
    have h1 : R / δ < β * (T + 1) + 1 := by
      have hβT : β * T = R / δ := by
        dsimp [T]; field_simp [hβ.ne', hδ.ne']
      linarith
    have h2 : R / δ < Real.exp (β * (T + 1)) := h1.trans_le (Real.add_one_le_exp (β * (T + 1)))
    have h3 : Real.exp (-β * (T + 1)) < δ / R := by
      rw [show -β * (T + 1) = -(β * (T + 1)) by ring, Real.exp_neg]
      calc (Real.exp (β * (T + 1)))⁻¹
          < (R / δ)⁻¹ := inv_strictAnti₀ (div_pos hR hδ) h2
        _ = δ / R := inv_div R δ
    calc R * Real.exp (-β * (T + 1))
        < R * (δ / R) := mul_lt_mul_of_pos_left h3 hR
      _ = δ := mul_div_cancel₀ δ hR.ne'
  let x : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + y (t - (T + 1))
  have hx_sol : IsDDESolutionOn f τ T x := by
    rw [isDDESolutionOn_iff]
    refine ⟨(continuous_const.add (hy_cont.comp (continuous_sub_right (T + 1)))).continuousOn,
      fun t ht ↦ ?_⟩
    have hu_lt : t - (T + 1) < 0 := by linarith [ht.2]
    have hsub_d : HasDerivAt (fun s : ℝ ↦ s - (T + 1)) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (T + 1)
    have hcomp := (hy_deriv (t - (T + 1)) hu_lt).scomp t hsub_d
    have hadd := (hasDerivAt_const t x₀).add hcomp
    simp only [zero_add, one_smul] at hadd
    have hrhs : f (x₀ + y (t - (T + 1))) (x₀ + y (t - (T + 1) - τ)) = f (x t) (x (t - τ)) := by
      simp only [x, show t - τ - (T + 1) = t - (T + 1) - τ by ring]
    rw [hrhs] at hadd
    exact hadd.hasDerivWithinAt
  have hx_init : ∀ t ∈ Icc (-τ) 0, ‖x t - x₀‖ < δ := by
    intro t ht
    have hsub_le : t - (T + 1) ≤ -(T + 1) := by linarith [ht.2]
    have hsub_nonpos : t - (T + 1) ≤ 0 := by linarith [hT_pos]
    have hexp_le : Real.exp (β * (t - (T + 1))) ≤ Real.exp (-β * (T + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc ‖x t - x₀‖
        = ‖y (t - (T + 1))‖ := by simp [x]
      _ ≤ R * Real.exp (β * (t - (T + 1))) := hy_bd _ hsub_nonpos
      _ ≤ R * Real.exp (-β * (T + 1)) := mul_le_mul_of_nonneg_left hexp_le hR.le
      _ < δ := hexp_lt
  have hT_mem : T ∈ Icc (0 : ℝ) T := ⟨hT_pos.le, le_rfl⟩
  have hlt := hbound T hT_pos.le x hx_sol hx_init T hT_mem
  have hT_eq : ‖x T - x₀‖ = ε₀ := by
    simp [x, ε₀, show T - (T + 1) = -1 by ring]
  linarith

/-- Zero-dimension degeneracy of Fact 2(ii): when `n = 0`, every characteristic determinant
equals `1 ≠ 0` (so the spectral hypothesis `∀ s, det = 0 → s ∈ cPlus` holds vacuously), yet
`EuclideanSpace ℝ (Fin 0)` is trivial and every equilibrium is Lyapunov stable (`¬ IsUnstable`).
This explains why `[NeZero n]` (`n ≥ 1`, implicit in $\mathbb{R}^n$) is required in
`fact2_unstable`. -/
theorem fact2_unstable_zero_degenerate
    (f : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0))
    (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 0)) :
    (∀ s : ℂ, characteristicDet (jacobianFstC f x₀) (jacobianSndC f x₀) τ s = 0 → s ∈ cPlus) ∧
      ¬ IsUnstable f τ x₀ := by
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · simp [characteristicDet_apply] at hs
  · rw [isUnstable_iff, not_not, isLyapunovStable_def]
    intro ε hε
    refine ⟨1, one_pos, fun T _ x _ _ t _ ↦ ?_⟩
    simpa [Subsingleton.elim (x t) x₀] using hε

/-- Concrete zero-dimension counterexample showing all standing hypotheses of `fact2_unstable`
except `[NeZero n]` are jointly satisfied at `n = 0`, `f = 0`, `τ = 1`, `x₀ = 0`, yet
`¬ IsUnstable f 1 0`. -/
theorem fact2_unstable_zero_counterexample :
    let f : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) :=
      fun _ _ ↦ 0
    0 < (1 : ℝ) ∧ IsEquilibrium f 0 ∧ ContDiffAt ℝ 1 (Function.uncurry f) (0, 0) ∧
      (∀ s : ℂ, characteristicDet (jacobianFstC f 0) (jacobianSndC f 0) 1 s = 0 → s ∈ cPlus) ∧
      ¬ IsUnstable f 1 0 := by
  dsimp only
  have heq :
      IsEquilibrium (fun _ _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : EuclideanSpace ℝ (Fin 0))) 0 :=
    (isEquilibrium_iff _ _).mpr rfl
  have hf : ContDiffAt ℝ 1
      (Function.uncurry (fun _ _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : EuclideanSpace ℝ (Fin 0))))
      (0, 0) := by
    change ContDiffAt ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0) ↦
      (0 : EuclideanSpace ℝ (Fin 0))) (0, 0)
    exact contDiffAt_const
  obtain ⟨hspec, hnot⟩ :=
    fact2_unstable_zero_degenerate (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 0))) 1 0
  exact ⟨one_pos, heq, hf, hspec, hnot⟩

end MainTheorems

end Papers.arxiv_2204_08729
