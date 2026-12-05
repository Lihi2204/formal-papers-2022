module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11675.SemiDiscreteOperators
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fréchet Gradient, Taylor Remainder, and Lipschitz Estimate for $J_\lambda$

This module formalizes the linearization, explicit Riesz Fréchet gradient `rteCostGrad`, Fréchet
differentiability, gradient Lipschitz bound `(4.80)` (Theorem 4.2, Part 1), and residual
perturbation estimates (`(5.21)`--`(5.22)`) of `arXiv:2206.11675v1`, proved under standard Lean
axioms:

1. **Representative linearity and $L^2$ bounds (`Helpers`)**: `semiDiscreteRepVec` linearity,
   weighted $L^2$ inner-product and pointwise representation bounds.
2. **Linearization and Riesz gradient (`LinearizationAndGradient`)**:
   `rteSemiDiscreteNonlinDerivOp` ($F_1^h$), `rteSemiDiscreteFullLinDerivOp`,
   `rteSemiDiscreteNonlinRem` ($F_2^h$), `rteCostGrad` ($J_\lambda^\prime$), and exact Taylor
   identity `(5.13)`--`(5.14)`.
3. **Fréchet differentiability and Lipschitz continuity (`FrechetAndLipschitz`)**: `HasFDerivAt`,
   gradient Lipschitz continuity `(4.80)` on `semiDiscreteClosedBall hm hab h R P`, and quadratic
   residual perturbation bounds.

## Source correspondence & notes

* `arXiv:2206.11675v1`, Section 4 (`(4.80)`), Section 5.2 (`(5.6)`--`(5.14)`), and Section 5.3
  (`(5.21)`--`(5.22)`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set
open scoped Topology Interval InnerProductSpace ENNReal

namespace Papers.arxiv_2206_11675

open TauCeti

local instance instIsFiniteMeasureIooConv (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by simp⟩

/-! ### Section 1: Representative Linearity and $L^2$ Inner-Product Bounds -/

section Helpers

/-- Any function continuous on `[a, b]` lies in `L²(Ioo a b)`. -/
theorem memLp_of_continuousOn_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Ioo a b)) := by
  by_cases hlt : a < b
  · obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc
    refine MemLp.of_bound ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      B ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hB y (Ioo_subset_Icc_self hy)
  · rw [Ioo_eq_empty hlt, Measure.restrict_empty]; simp

private lemma exists_entry_bound_of_continuousOn_conv {N n : ℕ} {A a b : ℝ}
    {M : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin N) (Fin N) ℝ}
    (hM : ContinuousOn M (rteClosedPrism n A a b)) :
    ∃ B ≥ 0, ∀ x ∈ rteClosedPrism n A a b, ∀ k s : Fin N, |M x k s| ≤ B := by
  have hentry : ∀ k s : Fin N, ∃ B : ℝ, ∀ x ∈ rteClosedPrism n A a b, |M x k s| ≤ B :=
    fun k s ↦ by
      simpa [Real.norm_eq_abs] using
        (isCompact_rteClosedPrism n A a b).exists_bound_of_continuousOn
          ((Continuous.matrix_elem continuous_id k s).comp_continuousOn hM)
  choose B hB using hentry
  refine ⟨∑ k : Fin N, ∑ s : Fin N, max 0 (B k s),
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ le_max_left 0 _, fun x hx k s ↦ ?_⟩
  exact (hB k s x hx).trans ((le_max_right 0 (B k s)).trans
    ((single_le_sum (fun s' _ ↦ le_max_left 0 (B k s')) (mem_univ s)).trans
      (single_le_sum (fun k' _ ↦ sum_nonneg fun s' _ ↦ le_max_left 0 (B k' s'))
        (mem_univ k))))

/-- Additivity of `semiDiscreteRepVec` in `W : SemiDiscreteH1`. -/
theorem semiDiscreteRepVec_add {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (W₁ W₂ : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (y : ℝ) :
    semiDiscreteRepVec hm hab (W₁ + W₂) j y =
      semiDiscreteRepVec hm hab W₁ j y + semiDiscreteRepVec hm hab W₂ j y := by
  apply PiLp.ext; intro s; simp [semiDiscreteRepVec_apply, semiDiscreteRep_def, Pi.add_apply]

/-- Subtraction compatibility of `semiDiscreteRepVec` in `W : SemiDiscreteH1`. -/
theorem semiDiscreteRepVec_sub {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (W₁ W₂ : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (y : ℝ) :
    semiDiscreteRepVec hm hab (W₁ - W₂) j y =
      semiDiscreteRepVec hm hab W₁ j y - semiDiscreteRepVec hm hab W₂ j y := by
  apply PiLp.ext; intro s; simp [semiDiscreteRepVec_apply, semiDiscreteRep_def, Pi.sub_apply]

/-- Scalar multiplication compatibility of `semiDiscreteRepVec` in `W : SemiDiscreteH1`. -/
theorem semiDiscreteRepVec_smul {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (c : ℝ) (W : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (y : ℝ) :
    semiDiscreteRepVec hm hab (c • W) j y = c • semiDiscreteRepVec hm hab W j y := by
  apply PiLp.ext; intro s; simp [semiDiscreteRepVec_apply, semiDiscreteRep_def, Pi.smul_apply]

/-- Integral representation of `‖carlemanWeightL2 a b lam (semiDiscreteValue hm U)‖ ^ 2` via
`semiDiscreteRepVec`. -/
theorem norm_sq_carlemanWeightL2_value_eq_sum_integral_repVec {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m)
    (hab : a < b) (lam : ℝ) (U : SemiDiscreteH1 N n m a b) :
    ∑ j : InteriorGridIndex n m,
        ∫ y in Ioo a b, ‖semiDiscreteRepVec hm hab U j y‖ ^ 2 * Real.exp (2 * lam * y) =
      ‖carlemanWeightL2 a b lam (semiDiscreteValue hm U)‖ ^ 2 := by
  rw [norm_sq_eq_sum_integral]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint : ∀ s : Fin N, Integrable
      (fun y ↦ (carlemanWeightL2 a b lam (semiDiscreteValue hm U) j s y) ^ 2)
      (volume.restrict (Ioo a b)) := fun s ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (carlemanWeightL2 a b lam (semiDiscreteValue hm U) j s)).integrable_sq
  rw [← integral_finsetSum univ fun s _ ↦ hint s]; refine integral_congr_ae ?_
  have hall_val : ∀ᵐ y ∂volume.restrict (Ioo a b), ∀ s : Fin N,
      (semiDiscreteValue hm U j s : ℝ → ℝ) y = semiDiscreteRepVec hm hab U j y s :=
    eventually_all.mpr fun s ↦ by
      filter_upwards [value_ae_eq_semiDiscreteRep hab U (interiorToFullGrid hm j) s] with y hy
      simpa only [semiDiscreteValue_apply, semiDiscreteRepVec_apply] using hy
  filter_upwards [hall_val,
    eventually_all.mpr fun s ↦ carlemanWeightL2_apply_ae a b lam (semiDiscreteValue hm U) j s]
    with y hy_val hy_cw
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, hy_cw s, hy_val s, mul_pow, ← Real.exp_nat_mul,
    show (2 : ℕ) * (lam * y) = 2 * lam * y by push_cast; ring]; ring

/-- Carleman-weighted `L²` norm bound from a pointwise `semiDiscreteRepVec` estimate. -/
theorem norm_sq_carlemanWeightL2_le_of_repVec_bound {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m)
    (hab : a < b) (lam : ℝ) (Q : SemiDiscreteL2 N n m a b) (U : SemiDiscreteH1 N n m a b)
    {C : ℝ} (f : InteriorGridIndex n m → ℝ → EuclideanSpace ℝ (Fin N))
    (hf : ∀ j k, (Q j k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun y ↦ f j y k)
    (hpt : ∀ j, ∀ᵐ y ∂volume.restrict (Ioo a b),
      ‖f j y‖ ≤ C * ‖semiDiscreteRepVec hm hab U j y‖) :
    ‖carlemanWeightL2 a b lam Q‖ ^ 2 ≤
      C ^ 2 * ‖carlemanWeightL2 a b lam (semiDiscreteValue hm U)‖ ^ 2 := by
  rw [norm_sq_eq_sum_integral,
    ← norm_sq_carlemanWeightL2_value_eq_sum_integral_repVec hm hab lam U, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hq_int : ∀ k : Fin N, Integrable (fun y ↦ (carlemanWeightL2 a b lam Q j k y) ^ 2)
      (volume.restrict (Ioo a b)) := fun k ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (carlemanWeightL2 a b lam Q j k)).integrable_sq
  have hc_u : Continuous (fun y ↦
      C ^ 2 * (‖semiDiscreteRepVec hm hab U j y‖ ^ 2 * Real.exp (2 * lam * y))) :=
    continuous_const.mul ((((continuous_semiDiscreteRepVec hm hab U j).norm).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  rw [← integral_finsetSum univ fun k _ ↦ hq_int k, ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum univ fun k _ ↦ hq_int k)
    (hc_u.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_
  have hcw : ∀ᵐ y ∂volume.restrict (Ioo a b), ∀ k : Fin N,
      (carlemanWeightL2 a b lam Q j k : ℝ → ℝ) y = Real.exp (lam * y) * f j y k :=
    eventually_all.mpr fun k ↦ by
      filter_upwards [carlemanWeightL2_apply_ae a b lam Q j k, hf j k] with y h1 h2; rw [h1, h2]
  filter_upwards [hcw, hpt j] with y hy hfy
  have hsum : ∑ k : Fin N, (carlemanWeightL2 a b lam Q j k y) ^ 2 =
      ‖f j y‖ ^ 2 * Real.exp (2 * lam * y) := by
    rw [show ‖f j y‖ ^ 2 = ∑ k : Fin N, (f j y k) ^ 2 by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs], Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hy k, mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (lam * y) = 2 * lam * y by
      push_cast; ring]; ring
  have hsq : ‖f j y‖ ^ 2 ≤ C ^ 2 * ‖semiDiscreteRepVec hm hab U j y‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hfy 2
  rw [hsum]; exact (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le).trans_eq (by ring)

private lemma norm_semiDiscreteL2_le_of_repVec_bound {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m)
    (hab : a < b) (Q : SemiDiscreteL2 N n m a b) (U : SemiDiscreteH1 N n m a b)
    {C : ℝ} (hC : 0 ≤ C) (f : InteriorGridIndex n m → ℝ → EuclideanSpace ℝ (Fin N))
    (hf : ∀ j k, (Q j k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun y ↦ f j y k)
    (hpt : ∀ j, ∀ᵐ y ∂volume.restrict (Ioo a b),
      ‖f j y‖ ≤ C * ‖semiDiscreteRepVec hm hab U j y‖) :
    ‖Q‖ ≤ C * ‖semiDiscreteValue hm U‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
  have hcw0 : ∀ R : SemiDiscreteL2 N n m a b, carlemanWeightL2 a b 0 R = R := fun R ↦ by
    apply PiLp.ext; intro j; apply PiLp.ext; intro s; apply Lp.ext
    filter_upwards [carlemanWeightL2_apply_ae a b 0 R j s] with y hy
    simpa only [zero_mul, Real.exp_zero, one_mul] using hy
  have hw := norm_sq_carlemanWeightL2_le_of_repVec_bound hm hab 0 Q U f hf hpt
  rw [hcw0, hcw0] at hw; rwa [mul_pow]

private lemma norm_semiDiscreteValue_le_h1Norm {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (h : ℝ)
    (U : SemiDiscreteH1 N n m a b) : ‖semiDiscreteValue hm U‖ ≤ semiDiscreteH1Norm hm h U := by
  refine le_of_sq_le_sq ?_ (semiDiscreteH1Norm_nonneg hm h U)
  rw [semiDiscreteH1Norm_sq, semiDiscreteH1NormSq_def]
  linarith [sum_nonneg (s := univ) fun k _ ↦ sq_nonneg ‖semiDiscreteDiffX hm h k U‖,
    sq_nonneg ‖semiDiscreteDerivY hm U‖]

/-- Integral expansion of the real Hilbert inner product on `SemiDiscreteL2 N n m a b`. -/
theorem inner_semiDiscreteL2_eq_sum_integral {N n m : ℕ} {a b : ℝ}
    (Q₁ Q₂ : SemiDiscreteL2 N n m a b) :
    ⟪Q₁, Q₂⟫_ℝ =
      ∑ j : InteriorGridIndex n m, ∫ y in Ioo a b, ∑ k : Fin N, Q₁ j k y * Q₂ j k y := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [PiLp.inner_apply]
  have hint : ∀ k : Fin N, Integrable (fun y ↦ Q₁ j k y * Q₂ j k y)
      (volume.restrict (Ioo a b)) := fun k ↦
    (Lp.memLp (Q₁ j k)).integrable_mul (Lp.memLp (Q₂ j k))
  simp_rw [MeasureTheory.L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← integral_finsetSum univ fun k _ ↦ hint k]

/-- Membership in `L²(Ioo a b)` of the pointwise Euclidean norm of `Q j`. -/
theorem memLp_sqrt_sum_sq {N n m : ℕ} {a b : ℝ} (Q : SemiDiscreteL2 N n m a b)
    (j : InteriorGridIndex n m) :
    MemLp (fun y ↦ Real.sqrt (∑ k : Fin N, (Q j k y) ^ 2)) 2 (volume.restrict (Ioo a b)) := by
  refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum univ fun k _ ↦
      (Lp.aestronglyMeasurable (Q j k)).pow 2))).2 ?_
  exact (integrable_finsetSum univ fun k _ ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (Q j k)).integrable_sq).congr
    (Eventually.of_forall fun y ↦ (Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)).symm)

/-- Integrability of the Carleman-weighted pointwise Cauchy--Schwarz integrand. -/
theorem integrable_sqrt_sum_sq_mul_exp {N n m : ℕ} {a b : ℝ} (lam : ℝ)
    (Q₁ Q₂ : SemiDiscreteL2 N n m a b) (j : InteriorGridIndex n m) :
    Integrable (fun y ↦ Real.sqrt (∑ k : Fin N, (Q₁ j k y) ^ 2) *
      Real.sqrt (∑ k : Fin N, (Q₂ j k y) ^ 2) * Real.exp (2 * lam * y))
      (volume.restrict (Ioo a b)) := by
  refine ((memLp_sqrt_sum_sq (carlemanWeightL2 a b lam Q₁) j).integrable_mul
    (memLp_sqrt_sum_sq (carlemanWeightL2 a b lam Q₂) j)).congr ?_
  filter_upwards [eventually_all.mpr fun k ↦ carlemanWeightL2_apply_ae a b lam Q₁ j k,
    eventually_all.mpr fun k ↦ carlemanWeightL2_apply_ae a b lam Q₂ j k] with y h1y h2y
  have hsum : ∀ (Q : SemiDiscreteL2 N n m a b),
      (∀ k, (carlemanWeightL2 a b lam Q j k : ℝ → ℝ) y = Real.exp (lam * y) * Q j k y) →
      ∑ k : Fin N, (carlemanWeightL2 a b lam Q j k y) ^ 2 =
        Real.exp (lam * y) ^ 2 * ∑ k : Fin N, (Q j k y) ^ 2 := fun Q hQ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hQ k, mul_pow]
  simp only [Pi.mul_apply, hsum Q₁ h1y, hsum Q₂ h2y, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.exp_pos _).le]
  rw [show Real.exp (lam * y) * Real.sqrt (∑ k : Fin N, (Q₁ j k y) ^ 2) *
        (Real.exp (lam * y) * Real.sqrt (∑ k : Fin N, (Q₂ j k y) ^ 2)) =
      Real.sqrt (∑ k : Fin N, (Q₁ j k y) ^ 2) * Real.sqrt (∑ k : Fin N, (Q₂ j k y) ^ 2) *
        (Real.exp (lam * y) * Real.exp (lam * y)) by ring, ← Real.exp_add]
  congr 2; ring

/-- Pointwise Cauchy--Schwarz upper bound for the Carleman-weighted `SemiDiscreteL2` inner
product. -/
theorem abs_inner_carlemanWeightL2_le {N n m : ℕ} {a b : ℝ} (lam : ℝ)
    (Q₁ Q₂ : SemiDiscreteL2 N n m a b) :
    |⟪carlemanWeightL2 a b lam Q₁, carlemanWeightL2 a b lam Q₂⟫_ℝ| ≤
      ∑ j : InteriorGridIndex n m, ∫ y in Ioo a b,
        Real.sqrt (∑ k : Fin N, (Q₁ j k y) ^ 2) *
          Real.sqrt (∑ k : Fin N, (Q₂ j k y) ^ 2) * Real.exp (2 * lam * y) := by
  rw [inner_semiDiscreteL2_eq_sum_integral]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hint_prod : Integrable (fun y ↦ ∑ k : Fin N,
      carlemanWeightL2 a b lam Q₁ j k y * carlemanWeightL2 a b lam Q₂ j k y)
      (volume.restrict (Ioo a b)) :=
    integrable_finsetSum univ fun k _ ↦ (Lp.memLp _).integrable_mul (Lp.memLp _)
  refine abs_integral_le_integral_abs.trans (integral_mono_ae hint_prod.abs
    (integrable_sqrt_sum_sq_mul_exp lam Q₁ Q₂ j) ?_)
  filter_upwards [eventually_all.mpr fun k ↦ carlemanWeightL2_apply_ae a b lam Q₁ j k,
    eventually_all.mpr fun k ↦ carlemanWeightL2_apply_ae a b lam Q₂ j k] with y h1y h2y
  have heq_sum : ∑ k : Fin N,
        carlemanWeightL2 a b lam Q₁ j k y * carlemanWeightL2 a b lam Q₂ j k y =
      Real.exp (2 * lam * y) * ∑ k : Fin N, Q₁ j k y * Q₂ j k y := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [h1y k, h2y k]
    rw [show (Real.exp (lam * y) * Q₁ j k y) * (Real.exp (lam * y) * Q₂ j k y) =
        (Real.exp (lam * y) * Real.exp (lam * y)) * (Q₁ j k y * Q₂ j k y) by ring,
      ← Real.exp_add, show lam * y + lam * y = 2 * lam * y by ring]
  rw [heq_sum, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hcs : |∑ k : Fin N, Q₁ j k y * Q₂ j k y| ≤
      Real.sqrt (∑ k : Fin N, (Q₁ j k y) ^ 2) * Real.sqrt (∑ k : Fin N, (Q₂ j k y) ^ 2) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [sq_abs, mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact sum_mul_sq_le_sq_mul_sq univ (fun k ↦ Q₁ j k y) (fun k ↦ Q₂ j k y)
  exact (mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le).trans_eq (by ring)

end Helpers

/-! ### Section 2: Linearized Reaction, Taylor Remainder, and Riesz Gradient -/

section LinearizationAndGradient

/-- Pointwise boundedness and Lipschitz/Taylor remainder estimates for `rteNonlinearReactionDeriv`
and `rteNonlinearReactionRem` along `H_N^{1,h}`-bounded fields. -/
theorem exists_rteNonlin_pt_bounds {n m : ℕ} {A a b d : ℝ} (N : ℕ) (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ CF > 0,
      (∀ W U : SemiDiscreteH1 N n m a b, semiDiscreteH1Norm hm h W ≤ M →
        ∀ j, ∀ᵐ y ∂volume.restrict (Ioo a b),
          ‖rteNonlinearReactionDeriv n d μs K (semiDiscreteRepVec hm hab W j y)
              (rteGridPoint A (interiorToFullGrid hm j) y) (semiDiscreteRepVec hm hab U j y)‖ ≤
            CF * ‖semiDiscreteRepVec hm hab U j y‖) ∧
      (∀ W₁ W₂ U : SemiDiscreteH1 N n m a b,
        semiDiscreteH1Norm hm h W₁ ≤ M → semiDiscreteH1Norm hm h W₂ ≤ M →
        ∀ j, ∀ᵐ y ∂volume.restrict (Ioo a b),
          ‖(rteNonlinearReactionDeriv n d μs K (semiDiscreteRepVec hm hab W₁ j y)
              (rteGridPoint A (interiorToFullGrid hm j) y) -
            rteNonlinearReactionDeriv n d μs K (semiDiscreteRepVec hm hab W₂ j y)
              (rteGridPoint A (interiorToFullGrid hm j) y)) (semiDiscreteRepVec hm hab U j y)‖ ≤
            CF * (Real.sqrt N * TauCeti.sobolevIntervalConst (b - a) *
              semiDiscreteH1Norm hm h (W₁ - W₂)) * ‖semiDiscreteRepVec hm hab U j y‖) ∧
      (∀ W₁ W₂ : SemiDiscreteH1 N n m a b,
        semiDiscreteH1Norm hm h W₁ ≤ M → semiDiscreteH1Norm hm h W₂ ≤ M →
        ∀ j, ∀ᵐ y ∂volume.restrict (Ioo a b),
          ‖rteNonlinearReactionRem n d μs K (semiDiscreteRepVec hm hab W₁ j y)
              (semiDiscreteRepVec hm hab W₂ j y)
              (rteGridPoint A (interiorToFullGrid hm j) y)‖ ≤
            CF * ‖semiDiscreteRepVec hm hab (W₂ - W₁) j y‖ ^ 2) := by
  let Sconst : ℝ := Real.sqrt N * TauCeti.sobolevIntervalConst (b - a)
  have hSconst_nn : 0 ≤ Sconst :=
    mul_nonneg (Real.sqrt_nonneg _) (TauCeti.sobolevIntervalConst_nonneg _)
  obtain ⟨CF, hCF_pos, hCF⟩ := exists_rteNonlinearReaction_taylor_bounds (N := N) hn hA ha hab hd
    hμ hK (mul_nonneg hSconst_nn hM)
  have hpt : ∀ {W : SemiDiscreteH1 N n m a b}, semiDiscreteH1Norm hm h W ≤ M →
      ∀ j {y : ℝ}, y ∈ Ioo a b →
        y ∈ Icc a b ∧ ‖semiDiscreteRepVec hm hab W j y‖ ≤ Sconst * M := fun {W} hW j _ hyI ↦
    ⟨Ioo_subset_Icc_self hyI,
      (norm_semiDiscreteRepVec_le hm hab h W j _).trans (mul_le_mul_of_nonneg_left hW hSconst_nn)⟩
  refine ⟨CF, hCF_pos, fun W U hW j ↦ ?_, fun W₁ W₂ U hW₁ hW₂ j ↦ ?_,
      fun W₁ W₂ hW₁ hW₂ j ↦ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hyI
    have h1 := ((hCF _ (rteGridPoint_mem_rteClosedPrism hA.le (interiorToFullGrid hm j)
      (hpt hW j hyI).1)).1 _ (hpt hW j hyI).2).2
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hyI
    have h1 := ((hCF _ (rteGridPoint_mem_rteClosedPrism hA.le (interiorToFullGrid hm j)
      (hpt hW₁ j hyI).1)).2 _ _ (hpt hW₁ j hyI).2 (hpt hW₂ j hyI).2).1
    rw [← semiDiscreteRepVec_sub hm hab] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left
      (norm_semiDiscreteRepVec_le hm hab h (W₁ - W₂) j y) hCF_pos.le)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (h2.trans_eq (by dsimp [Sconst])) (norm_nonneg _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hyI
    have hr := ((hCF _ (rteGridPoint_mem_rteClosedPrism hA.le (interiorToFullGrid hm j)
      (hpt hW₁ j hyI).1)).2 _ _ (hpt hW₁ j hyI).2 (hpt hW₂ j hyI).2).2
    rwa [← semiDiscreteRepVec_sub hm hab] at hr

private lemma memLp_nonlinDerivOp_entry {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    {h : ℝ} (W : SemiDiscreteH1 N n m a b) (u : SemiDiscreteH10 N n m a b h)
    (j : InteriorGridIndex n m) (k : Fin N) :
    MemLp (fun y ↦ rteNonlinearReactionDeriv n d μs K (semiDiscreteRepVec hm hab W j y)
      (rteGridPoint A (interiorToFullGrid hm j) y)
      (semiDiscreteRepVec hm hab (u.toH1 hm) j y) k) 2 (volume.restrict (Ioo a b)) := by
  have hc_op : ContinuousOn (fun y ↦ rteNonlinearReactionDeriv n d μs K
      (semiDiscreteRepVec hm hab W j y) (rteGridPoint A (interiorToFullGrid hm j) y)) (Icc a b) :=
    (continuousOn_rteNonlinearReactionDeriv (N := N) hn hA ha hab hd hμ hK).comp
      (((continuous_semiDiscreteRepVec hm hab W j).prodMk
        (continuous_rteGridPoint A (interiorToFullGrid hm j))).continuousOn)
      fun y hy ↦ ⟨trivial, rteGridPoint_mem_rteClosedPrism hA.le _ hy⟩
  exact memLp_of_continuousOn_Icc (((continuous_apply k).comp
    (PiLp.continuous_ofLp 2 _)).comp_continuousOn (ContinuousOn.clm_apply hc_op
      (continuous_semiDiscreteRepVec hm hab (u.toH1 hm) j).continuousOn))

private def nonlinDerivVal {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    {h : ℝ} (W : SemiDiscreteH1 N n m a b) (u : SemiDiscreteH10 N n m a b h) :
    SemiDiscreteL2 N n m a b :=
  mkSemiDiscreteL2
    (fun j k y ↦ rteNonlinearReactionDeriv n d μs K (semiDiscreteRepVec hm hab W j y)
      (rteGridPoint A (interiorToFullGrid hm j) y)
      (semiDiscreteRepVec hm hab (u.toH1 hm) j y) k)
    (fun j k ↦ memLp_nonlinDerivOp_entry hm hn hA ha hab hd hμ hK W u j k)

private lemma norm_nonlinDerivVal_le {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > 0, ∀ W : SemiDiscreteH1 N n m a b, semiDiscreteH1Norm hm h W ≤ M →
      ∀ u : SemiDiscreteH10 N n m a b h,
        ‖nonlinDerivVal hm hn hA ha hab hd hμ hK W u‖ ≤ C * ‖u‖ := by
  obtain ⟨CF, hCF_pos, hCF1, _, _⟩ := exists_rteNonlin_pt_bounds N hm hn hA ha hab hd hμ hK h hM
  refine ⟨CF, hCF_pos, fun W hW u ↦ ?_⟩
  have hle := norm_semiDiscreteL2_le_of_repVec_bound hm hab
    (nonlinDerivVal hm hn hA ha hab hd hμ hK W u) (u.toH1 hm) hCF_pos.le
    (fun j y ↦ rteNonlinearReactionDeriv n d μs K (semiDiscreteRepVec hm hab W j y)
      (rteGridPoint A (interiorToFullGrid hm j) y) (semiDiscreteRepVec hm hab (u.toH1 hm) j y))
    (fun j k ↦ mkSemiDiscreteL2_apply_ae _ _ j k) (fun j ↦ hCF1 W (u.toH1 hm) hW j)
  exact hle.trans (mul_le_mul_of_nonneg_left
    ((norm_semiDiscreteValue_le_h1Norm hm h (u.toH1 hm)).trans_eq
      (SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm u)) hCF_pos.le)

/-- Fréchet-linearized nonlinear reaction operator $F_1^h(W^h) : H_{N,0}^{1,h}(\Omega^h) \to_L
L_N^{2,h}(\Omega^h)$ acting on zero-trace perturbations $v^h$. -/
def rteSemiDiscreteNonlinDerivOp (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 N n m a b) :
    SemiDiscreteH10 N n m a b h →L[ℝ] SemiDiscreteL2 N n m a b :=
  let hb := norm_nonlinDerivVal_le hm hn hA ha hab hd hμ hK h (semiDiscreteH1Norm_nonneg hm h W)
  let f := nonlinDerivVal hm hn hA ha hab hd hμ hK W
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u₁ u₂ ↦ by
        apply PiLp.ext; intro j; apply PiLp.ext; intro k; apply Lp.ext
        filter_upwards [mkSemiDiscreteL2_apply_ae _ _ j k, Lp.coeFn_add (f u₁ j k) (f u₂ j k),
          mkSemiDiscreteL2_apply_ae _ _ j k, mkSemiDiscreteL2_apply_ae _ _ j k]
          with y h12 hadd h1 h2
        rw [Pi.add_apply] at hadd
        have h1' : (f u₁ j k : ℝ → ℝ) y = _ := h1
        have h2' : (f u₂ j k : ℝ → ℝ) y = _ := h2
        have h12' : (f (u₁ + u₂) j k : ℝ → ℝ) y = _ := h12
        change (f (u₁ + u₂) j k : ℝ → ℝ) y = _
        simp only [PiLp.add_apply]
        rw [h12', hadd, h1', h2', map_add, semiDiscreteRepVec_add hm hab, map_add]; rfl
      map_smul' := fun c u ↦ by
        apply PiLp.ext; intro j; apply PiLp.ext; intro k; apply Lp.ext
        filter_upwards [mkSemiDiscreteL2_apply_ae _ _ j k, Lp.coeFn_smul c (f u j k),
          mkSemiDiscreteL2_apply_ae _ _ j k] with y hcu hsm h1
        rw [Pi.smul_apply] at hsm
        have h1' : (f u j k : ℝ → ℝ) y = _ := h1
        have hcu' : (f (c • u) j k : ℝ → ℝ) y = _ := hcu
        change (f (c • u) j k : ℝ → ℝ) y = _
        simp only [RingHom.id_apply, PiLp.smul_apply]
        rw [hcu', hsm, h1', map_smul, semiDiscreteRepVec_smul hm hab, map_smul]; rfl }
    hb.choose (hb.choose_spec.2 W le_rfl)

/-- Full linearized semi-discrete RTE operator
`L^h + F_1^h(W^h) : SemiDiscreteH10 N n m a b h →L[ℝ] SemiDiscreteL2 N n m a b`. -/
def rteSemiDiscreteFullLinDerivOp (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 N n m a b) :
    SemiDiscreteH10 N n m a b h →L[ℝ] SemiDiscreteL2 N n m a b :=
  rteSemiDiscreteLinOpH10 n m A a b d N hm hn hA.le ha h +
    rteSemiDiscreteNonlinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W

/-- Definitional unfolding of `rteSemiDiscreteFullLinDerivOp`. -/
theorem rteSemiDiscreteFullLinDerivOp_def (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 N n m a b) :
    rteSemiDiscreteFullLinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W =
      rteSemiDiscreteLinOpH10 n m A a b d N hm hn hA.le ha h +
        rteSemiDiscreteNonlinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W := by rfl

private lemma memLp_nonlinRem_entry {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (W₁ W₂ : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (k : Fin N) :
    MemLp (fun y ↦ rteNonlinearReactionRem n d μs K (semiDiscreteRepVec hm hab W₁ j y)
      (semiDiscreteRepVec hm hab W₂ j y) (rteGridPoint A (interiorToFullGrid hm j) y) k)
      2 (volume.restrict (Ioo a b)) := by
  have hcF : ∀ W : SemiDiscreteH1 N n m a b, ContinuousOn
      (fun y ↦ rteNonlinearReaction n d μs K (semiDiscreteRepVec hm hab W j y)
        (rteGridPoint A (interiorToFullGrid hm j) y)) (Icc a b) := fun W ↦
    (continuousOn_rteNonlinearReaction (N := N) hn hA ha hab hd hμ hK).comp
      (((continuous_semiDiscreteRepVec hm hab W j).prodMk
        (continuous_rteGridPoint A (interiorToFullGrid hm j))).continuousOn)
      fun y hy ↦ ⟨trivial, rteGridPoint_mem_rteClosedPrism hA.le _ hy⟩
  have hcD : ContinuousOn (fun y ↦ (rteNonlinearReactionDeriv n d μs K
      (semiDiscreteRepVec hm hab W₁ j y) (rteGridPoint A (interiorToFullGrid hm j) y))
      (semiDiscreteRepVec hm hab W₂ j y - semiDiscreteRepVec hm hab W₁ j y)) (Icc a b) :=
    ContinuousOn.clm_apply
      ((continuousOn_rteNonlinearReactionDeriv (N := N) hn hA ha hab hd hμ hK).comp
        (((continuous_semiDiscreteRepVec hm hab W₁ j).prodMk
          (continuous_rteGridPoint A (interiorToFullGrid hm j))).continuousOn)
        fun y hy ↦ ⟨trivial, rteGridPoint_mem_rteClosedPrism hA.le _ hy⟩)
      ((continuous_semiDiscreteRepVec hm hab W₂ j).sub
        (continuous_semiDiscreteRepVec hm hab W₁ j)).continuousOn
  exact memLp_of_continuousOn_Icc ((((continuous_apply k).comp
    (PiLp.continuous_ofLp 2 _)).comp_continuousOn (((hcF W₂).sub (hcF W₁)).sub hcD)).congr
      fun y _ ↦ by simp [rteNonlinearReactionRem_apply])

/-- First-order Taylor remainder $F_2^h(W_1^h, W_2^h, \mathbf{x}^h)$ in
`SemiDiscreteL2 N n m a b`. -/
def rteSemiDiscreteNonlinRem (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (W₁ W₂ : SemiDiscreteH1 N n m a b) : SemiDiscreteL2 N n m a b :=
  mkSemiDiscreteL2
    (fun j k y ↦ rteNonlinearReactionRem n d μs K (semiDiscreteRepVec hm hab W₁ j y)
      (semiDiscreteRepVec hm hab W₂ j y) (rteGridPoint A (interiorToFullGrid hm j) y) k)
    (fun j k ↦ memLp_nonlinRem_entry hm hn hA ha hab hd hμ hK W₁ W₂ j k)

/-- Explicit Riesz Fréchet gradient $J_\lambda'(W^h) \in H_{N,0}^{1,h}(\Omega^h)$ of the
weighted least-squares functional $J_\lambda$, constructed via the Hilbert-space adjoint `(5.14)`.
-/
def rteCostGrad (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h lam : ℝ) (W : SemiDiscreteH1 N n m a b) : SemiDiscreteH10 N n m a b h :=
  (2 : ℝ) • (((carlemanWeightL2 a b lam).comp
    (rteSemiDiscreteFullLinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W)).adjoint
    (carlemanWeightL2 a b lam
      (rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h W)))

/-- Definitional unfolding of `rteCostGrad`. -/
theorem rteCostGrad_def (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h lam : ℝ) (W : SemiDiscreteH1 N n m a b) :
    rteCostGrad n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W =
      (2 : ℝ) • (((carlemanWeightL2 a b lam).comp
        (rteSemiDiscreteFullLinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W)).adjoint
        (carlemanWeightL2 a b lam
          (rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h W))) := by rfl

section WithPrismOps

variable {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
  (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
  {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
  {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
  (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
    (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))

/-- Almost-everywhere evaluation of `rteSemiDiscreteNonlinDerivOp`. -/
theorem rteSemiDiscreteNonlinDerivOp_apply_ae (h : ℝ) (W : SemiDiscreteH1 N n m a b)
    (u : SemiDiscreteH10 N n m a b h) (j : InteriorGridIndex n m) (k : Fin N) :
    (rteSemiDiscreteNonlinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W u j k :
        ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun y ↦ rteNonlinearReactionDeriv n d μs K (semiDiscreteRepVec hm hab W j y)
        (rteGridPoint A (interiorToFullGrid hm j) y)
        (semiDiscreteRepVec hm hab (u.toH1 hm) j y) k := by
  change (nonlinDerivVal hm hn hA ha hab hd hμ hK W u j k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] _
  exact mkSemiDiscreteL2_apply_ae _ _ j k

@[simp]
theorem rteSemiDiscreteFullLinDerivOp_apply (h : ℝ) (W : SemiDiscreteH1 N n m a b)
    (u : SemiDiscreteH10 N n m a b h) :
    rteSemiDiscreteFullLinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W u =
      rteSemiDiscreteLinOpH10 n m A a b d N hm hn hA.le ha h u +
        rteSemiDiscreteNonlinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W u := by rfl

/-- Almost-everywhere evaluation of `rteSemiDiscreteNonlinRem`. -/
theorem rteSemiDiscreteNonlinRem_apply_ae (W₁ W₂ : SemiDiscreteH1 N n m a b)
    (j : InteriorGridIndex n m) (k : Fin N) :
    (rteSemiDiscreteNonlinRem n m A a b d N hm hn hA ha hab hd μs hμ K hK W₁ W₂ j k :
        ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun y ↦ rteNonlinearReactionRem n d μs K (semiDiscreteRepVec hm hab W₁ j y)
        (semiDiscreteRepVec hm hab W₂ j y) (rteGridPoint A (interiorToFullGrid hm j) y) k :=
  mkSemiDiscreteL2_apply_ae _ _ j k

/-- Exact first-order Taylor expansion of the semi-discrete residual `(3.42)` under a zero-trace
perturbation `v : SemiDiscreteH10 N n m a b h`. -/
theorem rteSemiDiscreteResidual_add_toH1 (h : ℝ) (W₁ : SemiDiscreteH1 N n m a b)
    (v : SemiDiscreteH10 N n m a b h) :
    rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h (W₁ + v.toH1 hm) =
      rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₁ +
        rteSemiDiscreteFullLinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₁ v +
        rteSemiDiscreteNonlinRem n m A a b d N hm hn hA ha hab hd μs hμ K hK W₁
          (W₁ + v.toH1 hm) := by
  let Fop := rteSemiDiscreteNonlinOp n m A a b d N hm hn hA ha hab hd μs hμ K hK
  let Dop := rteSemiDiscreteNonlinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₁ v
  let Rop := rteSemiDiscreteNonlinRem n m A a b d N hm hn hA ha hab hd μs hμ K hK W₁
    (W₁ + v.toH1 hm)
  have hnonlin : Fop (W₁ + v.toH1 hm) = Fop W₁ + Dop + Rop := by
    apply PiLp.ext; intro j; apply PiLp.ext; intro k; apply Lp.ext
    filter_upwards [
      rteSemiDiscreteNonlinOp_apply_ae hm hn hA ha hab hd hμ hK (W₁ + v.toH1 hm) j k,
      Lp.coeFn_add (Fop W₁ j k + Dop j k) (Rop j k), Lp.coeFn_add (Fop W₁ j k) (Dop j k),
      rteSemiDiscreteNonlinOp_apply_ae hm hn hA ha hab hd hμ hK W₁ j k,
      rteSemiDiscreteNonlinDerivOp_apply_ae hm hn hA ha hab hd hμ hK h W₁ v j k,
      rteSemiDiscreteNonlinRem_apply_ae hm hn hA ha hab hd hμ hK W₁ (W₁ + v.toH1 hm) j k]
      with y hL ha1 ha2 hF hD hR
    rw [Pi.add_apply] at ha1 ha2
    have hF' : (Fop W₁ j k : ℝ → ℝ) y = _ := hF
    have hD' : (Dop j k : ℝ → ℝ) y = _ := hD
    have hR' : (Rop j k : ℝ → ℝ) y = _ := hR
    simp only [PiLp.add_apply]
    rw [hL, ha1, ha2, hF', hD', hR']
    have htay := congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ z k)
      (rteNonlinearReaction_eq_add_deriv_add_rem n d μs K (semiDiscreteRepVec hm hab W₁ j y)
        (semiDiscreteRepVec hm hab (W₁ + v.toH1 hm) j y)
        (rteGridPoint A (interiorToFullGrid hm j) y))
    have hdiff : semiDiscreteRepVec hm hab (W₁ + v.toH1 hm) j y -
        semiDiscreteRepVec hm hab W₁ j y = semiDiscreteRepVec hm hab (v.toH1 hm) j y := by
      rw [semiDiscreteRepVec_add hm hab, add_sub_cancel_left]
    rwa [hdiff] at htay
  rw [rteSemiDiscreteResidual_def, rteSemiDiscreteResidual_def,
    rteSemiDiscreteFullLinDerivOp_apply, map_add, ← rteSemiDiscreteLinOpH10_apply]
  change _ + Fop (W₁ + v.toH1 hm) = _ + (_ + Dop) + Rop
  rw [hnonlin]; abel

/-- Riesz representation identity `(5.14)` for `rteCostGrad` on `SemiDiscreteH10`. -/
theorem inner_rteCostGrad (h lam : ℝ) (W : SemiDiscreteH1 N n m a b)
    (v : SemiDiscreteH10 N n m a b h) :
    ⟪rteCostGrad n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W, v⟫_ℝ =
      2 * ⟪carlemanWeightL2 a b lam
          (rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h W),
        carlemanWeightL2 a b lam
          (rteSemiDiscreteFullLinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W
            v)⟫_ℝ := by
  rw [rteCostGrad_def, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.comp_apply]

/-- Exact Taylor identity `(5.13)` for the cost functional `rteCostFunctional` along
`v : SemiDiscreteH10 N n m a b h`. -/
theorem rteCostFunctional_add_toH1_sub (h lam : ℝ) (W₁ : SemiDiscreteH1 N n m a b)
    (v : SemiDiscreteH10 N n m a b h) :
    rteCostFunctional n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam (W₁ + v.toH1 hm) -
        rteCostFunctional n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W₁ -
        ⟪rteCostGrad n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W₁, v⟫_ℝ =
      ‖carlemanWeightL2 a b lam
          (rteSemiDiscreteFullLinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₁ v +
            rteSemiDiscreteNonlinRem n m A a b d N hm hn hA ha hab hd μs hμ K hK W₁
              (W₁ + v.toH1 hm))‖ ^ 2 +
        2 * ⟪carlemanWeightL2 a b lam
            (rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₁),
          carlemanWeightL2 a b lam
            (rteSemiDiscreteNonlinRem n m A a b d N hm hn hA ha hab hd μs hμ K hK W₁
              (W₁ + v.toH1 hm))⟫_ℝ := by
  rw [rteCostFunctional_def, rteCostFunctional_def, rteSemiDiscreteResidual_add_toH1,
    add_assoc, map_add, norm_add_sq_real, inner_rteCostGrad, map_add, inner_add_right]
  ring

end WithPrismOps

end LinearizationAndGradient

/-! ### Section 3: Fréchet Differentiability, Lipschitz `(4.80)`, and Perturbation Bounds -/

section FrechetAndLipschitz

variable {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
  (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
  {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
  {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
  (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
    (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))

/-- Operator-norm bound for `rteSemiDiscreteNonlinDerivOp` on bounded `H_N^{1,h}` balls. -/
theorem norm_rteSemiDiscreteNonlinDerivOp_le (h : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > 0, ∀ W : SemiDiscreteH1 N n m a b, semiDiscreteH1Norm hm h W ≤ M →
      ‖rteSemiDiscreteNonlinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W‖ ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := norm_nonlinDerivVal_le hm hn hA ha hab hd hμ hK h hM
  exact ⟨C, hC_pos, fun W hW ↦ ContinuousLinearMap.opNorm_le_bound _ hC_pos.le fun u ↦ hC W hW u⟩

/-- Quadratic `L²` bound on `rteSemiDiscreteNonlinRem` on bounded `H_N^{1,h}` balls. -/
theorem norm_rteSemiDiscreteNonlinRem_le (h : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > 0, ∀ W₁ W₂ : SemiDiscreteH1 N n m a b,
      semiDiscreteH1Norm hm h W₁ ≤ M → semiDiscreteH1Norm hm h W₂ ≤ M →
      ‖rteSemiDiscreteNonlinRem n m A a b d N hm hn hA ha hab hd μs hμ K hK W₁ W₂‖ ≤
        C * semiDiscreteH1Norm hm h (W₂ - W₁) ^ 2 := by
  let Sconst : ℝ := Real.sqrt N * TauCeti.sobolevIntervalConst (b - a)
  have hSconst_nn : 0 ≤ Sconst :=
    mul_nonneg (Real.sqrt_nonneg _) (TauCeti.sobolevIntervalConst_nonneg _)
  obtain ⟨CF, hCF_pos, _, _, hCF3⟩ := exists_rteNonlin_pt_bounds N hm hn hA ha hab hd hμ hK h hM
  refine ⟨CF * (Sconst + 1), by positivity, fun W₁ W₂ hW₁ hW₂ ↦ ?_⟩
  let Cpt : ℝ := CF * Sconst * semiDiscreteH1Norm hm h (W₂ - W₁)
  have hCpt_nn : 0 ≤ Cpt := mul_nonneg (mul_nonneg hCF_pos.le hSconst_nn)
    (semiDiscreteH1Norm_nonneg hm h _)
  have hle := norm_semiDiscreteL2_le_of_repVec_bound hm hab
    (rteSemiDiscreteNonlinRem n m A a b d N hm hn hA ha hab hd μs hμ K hK W₁ W₂)
    (W₂ - W₁) hCpt_nn
    (fun j y ↦ rteNonlinearReactionRem n d μs K (semiDiscreteRepVec hm hab W₁ j y)
      (semiDiscreteRepVec hm hab W₂ j y) (rteGridPoint A (interiorToFullGrid hm j) y))
    (fun j k ↦ rteSemiDiscreteNonlinRem_apply_ae hm hn hA ha hab hd hμ hK W₁ W₂ j k)
    fun j ↦ by
      filter_upwards [hCF3 W₁ W₂ hW₁ hW₂ j] with y hy
      have hmul : CF * ‖semiDiscreteRepVec hm hab (W₂ - W₁) j y‖ ≤ Cpt :=
        (mul_le_mul_of_nonneg_left (norm_semiDiscreteRepVec_le hm hab h (W₂ - W₁) j y)
          hCF_pos.le).trans_eq (by dsimp [Cpt]; ring)
      exact hy.trans (by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _))
  have hle' := hle.trans (mul_le_mul_of_nonneg_left (norm_semiDiscreteValue_le_h1Norm hm h _)
    hCpt_nn)
  exact hle'.trans (by
    rw [show Cpt * semiDiscreteH1Norm hm h (W₂ - W₁) =
      (CF * Sconst) * semiDiscreteH1Norm hm h (W₂ - W₁) ^ 2 by dsimp [Cpt]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCF_pos.le)
      (sq_nonneg _))

/-- **Theorem 4.2, Part 1 (Fréchet differentiability on shifted `SemiDiscreteH10`)**:
around any anchor `S : SemiDiscreteH1 N n m a b` and any `u₀ : SemiDiscreteH10 N n m a b h`,
the shifted cost functional `u ↦ J_λ(S + u.toH1 hm)` has Fréchet derivative
`innerSL ℝ (rteCostGrad ... h lam (S + u₀.toH1 hm))` at `u₀`. -/
theorem hasFDerivAt_rteCostFunctional_shifted (h lam : ℝ) (S : SemiDiscreteH1 N n m a b)
    (u₀ : SemiDiscreteH10 N n m a b h) :
    HasFDerivAt
      (fun u : SemiDiscreteH10 N n m a b h ↦
        rteCostFunctional n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam (S + u.toH1 hm))
      (innerSL ℝ
        (rteCostGrad n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam (S + u₀.toH1 hm)))
      u₀ := by
  let W₀ : SemiDiscreteH1 N n m a b := S + u₀.toH1 hm
  let M : ℝ := semiDiscreteH1Norm hm h W₀ + 1
  have hM : 0 ≤ M := by have := semiDiscreteH1Norm_nonneg hm h W₀; linarith
  obtain ⟨Crem, hCrem_pos, hRem⟩ :=
    norm_rteSemiDiscreteNonlinRem_le hm hn hA ha hab hd hμ hK h hM
  let Lop := rteSemiDiscreteFullLinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₀
  let Ccw : ℝ := ‖carlemanWeightL2 (N := N) (n := n) (m := m) a b lam‖
  let R₀ := carlemanWeightL2 a b lam
    (rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₀)
  let Cquad : ℝ := 2 * Ccw ^ 2 * (‖Lop‖ + Crem) ^ 2 + 2 * ‖R₀‖ * Ccw * Crem
  have hCquad_nn : 0 ≤ Cquad := by positivity
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  refine Filter.eventually_of_mem
    (Metric.ball_mem_nhds 0
      (lt_min zero_lt_one (div_pos hc (add_pos_of_nonneg_of_pos hCquad_nn zero_lt_one))))
    fun v hv ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hv
  have hv1 : ‖v‖ ≤ 1 := hv.le.trans (min_le_left _ _)
  have hv_sq : ‖v‖ ^ 2 ≤ ‖v‖ := by nlinarith [norm_nonneg v]
  have hv_small : Cquad * ‖v‖ ≤ c := by
    have hvd : ‖v‖ ≤ c / (Cquad + 1) := hv.le.trans (min_le_right _ _)
    calc Cquad * ‖v‖ ≤ Cquad * (c / (Cquad + 1)) := mul_le_mul_of_nonneg_left hvd hCquad_nn
      _ = c * (Cquad / (Cquad + 1)) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) hc.le
      _ = c := mul_one c
  have hS_eq : S + (u₀ + v).toH1 hm = W₀ + v.toH1 hm := by rw [map_add, ← add_assoc]
  have hW₀M : semiDiscreteH1Norm hm h W₀ ≤ M := by dsimp [M]; linarith
  have hWvM : semiDiscreteH1Norm hm h (W₀ + v.toH1 hm) ≤ M :=
    (semiDiscreteH1Norm_add_le hm h W₀ (v.toH1 hm)).trans (by
      rw [SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm]; dsimp [M]; linarith)
  let Remv := rteSemiDiscreteNonlinRem n m A a b d N hm hn hA ha hab hd μs hμ K hK W₀
    (W₀ + v.toH1 hm)
  have hrem_bd : ‖Remv‖ ≤ Crem * ‖v‖ ^ 2 := by
    simpa only [Remv, add_sub_cancel_left, SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm] using
      hRem W₀ (W₀ + v.toH1 hm) hW₀M hWvM
  have hrem_bd1 : ‖Remv‖ ≤ Crem * ‖v‖ :=
    hrem_bd.trans (mul_le_mul_of_nonneg_left hv_sq hCrem_pos.le)
  have hterm1 : ‖carlemanWeightL2 a b lam (Lop v + Remv)‖ ^ 2 ≤
      (2 * Ccw ^ 2 * (‖Lop‖ + Crem) ^ 2) * ‖v‖ ^ 2 := by
    have hsum : ‖Lop v + Remv‖ ≤ (‖Lop‖ + Crem) * ‖v‖ :=
      (norm_add_le _ _).trans (by linarith [ContinuousLinearMap.le_opNorm Lop v])
    have hcw := (ContinuousLinearMap.le_opNorm (carlemanWeightL2 a b lam) _).trans
      (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hcw 2, sq_nonneg (Ccw * (‖Lop‖ + Crem) * ‖v‖)]
  have hterm2 : |2 * ⟪R₀, carlemanWeightL2 a b lam Remv⟫_ℝ| ≤
      (2 * ‖R₀‖ * Ccw * Crem) * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.norm_eq_abs]
    have hcs := norm_inner_le_norm (𝕜 := ℝ) R₀ (carlemanWeightL2 a b lam Remv)
    have hcw := (ContinuousLinearMap.le_opNorm (carlemanWeightL2 a b lam) Remv).trans
      (mul_le_mul_of_nonneg_left hrem_bd (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hcw (norm_nonneg _)))
      (by norm_num)).trans_eq (by ring)
  rw [hS_eq, innerSL_apply_apply, rteCostFunctional_add_toH1_sub, Real.norm_eq_abs]
  have htri : |‖carlemanWeightL2 a b lam (Lop v + Remv)‖ ^ 2 +
      2 * ⟪R₀, carlemanWeightL2 a b lam Remv⟫_ℝ| ≤ Cquad * ‖v‖ ^ 2 :=
    (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; dsimp [Cquad]; linarith)
  exact htri.trans ((mul_le_mul_of_nonneg_right hv_small (norm_nonneg _)).trans_eq' (by ring))

/-- Fréchet differentiability of `v ↦ J_λ(W + v.toH1 hm)` at `0` for any `W : SemiDiscreteH1`. -/
theorem hasFDerivAt_rteCostFunctional_at (h lam : ℝ) (W : SemiDiscreteH1 N n m a b) :
    HasFDerivAt
      (fun v : SemiDiscreteH10 N n m a b h ↦
        rteCostFunctional n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam (W + v.toH1 hm))
      (innerSL ℝ (rteCostGrad n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W)) 0 := by
  simpa only [map_zero, add_zero] using
    hasFDerivAt_rteCostFunctional_shifted hm hn hA ha hab hd hμ hK h lam W 0

/-- Right-hand directional derivative of `rteCostFunctional` along `u : SemiDiscreteH10`. -/
theorem tendsto_lineDeriv_rteCostFunctional (h lam : ℝ) (W : SemiDiscreteH1 N n m a b)
    (u : SemiDiscreteH10 N n m a b h) :
    Tendsto (fun t : ℝ ↦
        (rteCostFunctional n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam (W + t • u.toH1 hm) -
          rteCostFunctional n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W) / t)
      (𝓝[>] 0) (𝓝 ⟪rteCostGrad n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W, u⟫_ℝ) := by
  have hfd := hasFDerivAt_rteCostFunctional_at hm hn hA ha hab hd hμ hK h lam W
  simpa only [zero_add, sub_zero, map_smul, map_zero, add_zero] using
    tendsto_lineDeriv_of_hasFDerivAt (g := fun _ ↦
      rteCostGrad n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W) hfd u

private lemma norm_rteSemiDiscreteLinOp_le {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (h : ℝ) :
    ∃ C > 0, ∀ W : SemiDiscreteH1 N n m a b,
      ‖rteSemiDiscreteLinOp n m A a b d N hm hn hA.le ha h W‖ ≤
        C * semiDiscreteH1Norm hm h W := by
  obtain ⟨BD, hBD_nn, hBD⟩ := exists_entry_bound_of_continuousOn_conv
    (continuousOn_rtePrincipalMatrix d N hn ha)
  choose BA hBA_nn hBA using fun i : Fin n ↦
    exists_entry_bound_of_continuousOn_conv (continuousOn_rteGalerkinMatrixX d N i hn ha)
  let BAmax : ℝ := ∑ i : Fin n, BA i
  have hBAmax_nn : 0 ≤ BAmax := sum_nonneg fun i _ ↦ hBA_nn i
  refine ⟨(N : ℝ) * BD + (n : ℝ) * ((N : ℝ) * BAmax) + 1, by positivity, fun W ↦ ?_⟩
  rw [rteSemiDiscreteLinOp_apply]
  have hder_le : ‖semiDiscreteDerivY hm W‖ ≤ semiDiscreteH1Norm hm h W :=
    le_of_sq_le_sq (by
      rw [semiDiscreteH1Norm_sq, semiDiscreteH1NormSq_def]
      linarith [sum_nonneg (s := univ) fun k _ ↦ sq_nonneg ‖semiDiscreteDiffX hm h k W‖,
        sq_nonneg ‖semiDiscreteValue hm W‖]) (semiDiscreteH1Norm_nonneg hm h W)
  have hdiff_le : ∀ i : Fin n, ‖semiDiscreteDiffX hm h i W‖ ≤ semiDiscreteH1Norm hm h W :=
    fun i ↦ le_of_sq_le_sq (by
      rw [semiDiscreteH1Norm_sq, semiDiscreteH1NormSq_def]
      linarith [sq_nonneg ‖semiDiscreteValue hm W‖, sq_nonneg ‖semiDiscreteDerivY hm W‖,
        single_le_sum (f := fun k ↦ ‖semiDiscreteDiffX hm h k W‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (mem_univ i)]) (semiDiscreteH1Norm_nonneg hm h W)
  have hD_le := (ContinuousLinearMap.le_opNorm _ (semiDiscreteDerivY hm W)).trans
    (mul_le_mul (norm_rteMatrixMulL2_le_of_entry_bound hm hA.le
      (continuousOn_rtePrincipalMatrix d N hn ha) hBD_nn hBD) hder_le (norm_nonneg _)
      (by positivity))
  have hAi_le : ∀ i : Fin n,
      ‖rteMatrixMulL2 hm hA.le (rteGalerkinMatrixX n d N i)
          (continuousOn_rteGalerkinMatrixX d N i hn ha) (semiDiscreteDiffX hm h i W)‖ ≤
        (N : ℝ) * BAmax * semiDiscreteH1Norm hm h W := fun i ↦
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((norm_rteMatrixMulL2_le_of_entry_bound hm hA.le
        (continuousOn_rteGalerkinMatrixX d N i hn ha) (hBA_nn i) (hBA i)).trans
        (mul_le_mul_of_nonneg_left (single_le_sum (f := BA) (fun j _ ↦ hBA_nn j) (mem_univ i))
          (Nat.cast_nonneg N))) (hdiff_le i) (norm_nonneg _) (by positivity))
  have hsum_le :
      ‖∑ i : Fin n, rteMatrixMulL2 hm hA.le (rteGalerkinMatrixX n d N i)
          (continuousOn_rteGalerkinMatrixX d N i hn ha) (semiDiscreteDiffX hm h i W)‖ ≤
        (n : ℝ) * ((N : ℝ) * BAmax) * semiDiscreteH1Norm hm h W :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hAi_le i).trans_eq (by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  exact (norm_add_le _ _).trans (by linarith [semiDiscreteH1Norm_nonneg hm h W])

private lemma norm_rteSemiDiscreteLinOpH10_le {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (h : ℝ) :
    ∃ C > 0, ‖rteSemiDiscreteLinOpH10 n m A a b d N hm hn hA.le ha h‖ ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := norm_rteSemiDiscreteLinOp_le (m := m) (A := A) (b := b) (d := d)
    (N := N) hm hn hA ha h
  refine ⟨C, hC_pos, ContinuousLinearMap.opNorm_le_bound _ hC_pos.le fun u ↦ ?_⟩
  rw [rteSemiDiscreteLinOpH10_apply]
  simpa only [SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm] using hC (u.toH1 hm)

/-- Lipschitz bound for `rteSemiDiscreteResidual` on bounded `H_N^{1,h}` balls (without assuming
matching boundary traces). -/
theorem exists_lipschitz_rteSemiDiscreteResidual (h : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > 0, ∀ W₁ W₂ : SemiDiscreteH1 N n m a b,
      semiDiscreteH1Norm hm h W₁ ≤ M → semiDiscreteH1Norm hm h W₂ ≤ M →
      ‖rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₂ -
          rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₁‖ ≤
        C * semiDiscreteH1Norm hm h (W₂ - W₁) := by
  obtain ⟨Clin, hClin_pos, hClin⟩ :=
    norm_rteSemiDiscreteLinOp_le (m := m) (A := A) (b := b) (d := d) (N := N) hm hn hA ha h
  let Sconst : ℝ := Real.sqrt N * TauCeti.sobolevIntervalConst (b - a)
  have hSconst_nn : 0 ≤ Sconst :=
    mul_nonneg (Real.sqrt_nonneg _) (TauCeti.sobolevIntervalConst_nonneg _)
  obtain ⟨CF, hCF_pos, hCF1, _, hCF3⟩ :=
    exists_rteNonlin_pt_bounds N hm hn hA ha hab hd hμ hK h hM
  let Cnl : ℝ := CF * (1 + 2 * (Sconst * M))
  have hCnl_pos : 0 < Cnl := by positivity
  refine ⟨Clin + Cnl, add_pos hClin_pos hCnl_pos, fun W₁ W₂ hW₁ hW₂ ↦ ?_⟩
  let Fop := rteSemiDiscreteNonlinOp n m A a b d N hm hn hA ha hab hd μs hμ K hK
  let Fdiff := Fop W₂ - Fop W₁
  have hsub_eq :
      rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₂ -
          rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₁ =
        rteSemiDiscreteLinOp n m A a b d N hm hn hA.le ha h (W₂ - W₁) + Fdiff := by
    rw [rteSemiDiscreteResidual_def, rteSemiDiscreteResidual_def, map_sub]
    dsimp only [Fdiff, Fop]; abel
  have hFdiff_le := (norm_semiDiscreteL2_le_of_repVec_bound hm hab Fdiff (W₂ - W₁) hCnl_pos.le
    (fun j y ↦ rteNonlinearReaction n d μs K (semiDiscreteRepVec hm hab W₂ j y)
        (rteGridPoint A (interiorToFullGrid hm j) y) -
      rteNonlinearReaction n d μs K (semiDiscreteRepVec hm hab W₁ j y)
        (rteGridPoint A (interiorToFullGrid hm j) y))
    (fun j k ↦ by
      filter_upwards [Lp.coeFn_sub (Fop W₂ j k) (Fop W₁ j k),
        rteSemiDiscreteNonlinOp_apply_ae hm hn hA ha hab hd hμ hK W₂ j k,
        rteSemiDiscreteNonlinOp_apply_ae hm hn hA ha hab hd hμ hK W₁ j k] with y hy hy2 hy1
      simpa only [Fdiff, Fop, PiLp.sub_apply, Pi.sub_apply, hy2, hy1] using hy)
    fun j ↦ by
      filter_upwards [hCF1 W₁ (W₂ - W₁) hW₁ j, hCF3 W₁ W₂ hW₁ hW₂ j,
        ae_restrict_mem measurableSet_Ioo] with y h1 h2 _
      have hdiff_pt : ‖semiDiscreteRepVec hm hab (W₂ - W₁) j y‖ ≤ 2 * (Sconst * M) := by
        rw [semiDiscreteRepVec_sub hm hab]
        exact (norm_sub_le _ _).trans (by
          linarith [(norm_semiDiscreteRepVec_le hm hab h W₂ j y).trans
              (mul_le_mul_of_nonneg_left hW₂ hSconst_nn),
            (norm_semiDiscreteRepVec_le hm hab h W₁ j y).trans
              (mul_le_mul_of_nonneg_left hW₁ hSconst_nn)])
      have hdecomp :
          rteNonlinearReaction n d μs K (semiDiscreteRepVec hm hab W₂ j y)
              (rteGridPoint A (interiorToFullGrid hm j) y) -
            rteNonlinearReaction n d μs K (semiDiscreteRepVec hm hab W₁ j y)
              (rteGridPoint A (interiorToFullGrid hm j) y) =
            rteNonlinearReactionDeriv n d μs K (semiDiscreteRepVec hm hab W₁ j y)
                (rteGridPoint A (interiorToFullGrid hm j) y)
                (semiDiscreteRepVec hm hab (W₂ - W₁) j y) +
              rteNonlinearReactionRem n d μs K (semiDiscreteRepVec hm hab W₁ j y)
                (semiDiscreteRepVec hm hab W₂ j y)
                (rteGridPoint A (interiorToFullGrid hm j) y) := by
        rw [rteNonlinearReaction_eq_add_deriv_add_rem, semiDiscreteRepVec_sub hm hab]; abel
      have h2' : ‖rteNonlinearReactionRem n d μs K (semiDiscreteRepVec hm hab W₁ j y)
            (semiDiscreteRepVec hm hab W₂ j y)
            (rteGridPoint A (interiorToFullGrid hm j) y)‖ ≤
          CF * (2 * (Sconst * M)) * ‖semiDiscreteRepVec hm hab (W₂ - W₁) j y‖ :=
        h2.trans (by
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiff_pt hCF_pos.le) (norm_nonneg _))
      rw [hdecomp]; exact (norm_add_le _ _).trans (by dsimp only [Cnl]; linarith)).trans
    (mul_le_mul_of_nonneg_left (norm_semiDiscreteValue_le_h1Norm hm h (W₂ - W₁)) hCnl_pos.le)
  rw [hsub_eq]; exact (norm_add_le _ _).trans (by linarith [hClin (W₂ - W₁)])

/-- Residual perturbation bound for `rteCostFunctional` needed in Theorem 4.4
(`(5.21)`--`(5.22)`): when `rteSemiDiscreteResidual ... h Wstar = 0` and `Wstar, Wstar + v` have
`H_N^{1,h}` norm at most `M`, `J_λ(Wstar + v) ≤ C * Real.exp (2 * lam * b) * ‖v‖ ^ 2` for all
`lam ≥ 0`. -/
theorem exists_rteCostFunctional_perturbation_bound (h : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (lam : ℝ), 0 ≤ lam → ∀ Wstar v : SemiDiscreteH1 N n m a b,
      rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h Wstar = 0 →
      semiDiscreteH1Norm hm h Wstar ≤ M → semiDiscreteH1Norm hm h (Wstar + v) ≤ M →
      rteCostFunctional n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam (Wstar + v) ≤
        C * Real.exp (2 * lam * b) * semiDiscreteH1Norm hm h v ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_lipschitz_rteSemiDiscreteResidual hm hn hA ha hab hd hμ hK h hM
  refine ⟨C ^ 2, sq_pos_of_pos hC_pos, fun lam hlam Wstar v hres hWs hWv ↦ ?_⟩
  rw [rteCostFunctional_def]
  refine (norm_sq_carlemanWeightL2_le_exp_mul hlam _).trans ?_
  have hlip := hC Wstar (Wstar + v) hWs hWv
  rw [hres, sub_zero, add_sub_cancel_left] at hlip
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
  rw [mul_pow] at hsq
  exact (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le).trans_eq (by ring)

/-- Fixed-`λ` residual perturbation bound `J_λ(Wstar + v) ≤ C * ‖v‖ ^ 2` when
`rteSemiDiscreteResidual ... h Wstar = 0` and `‖Wstar‖, ‖Wstar + v‖ ≤ M`. -/
theorem exists_rteCostFunctional_perturbation_bound_fixed (h lam : ℝ) (hlam : 0 ≤ lam) {M : ℝ}
    (hM : 0 ≤ M) :
    ∃ C > 0, ∀ Wstar v : SemiDiscreteH1 N n m a b,
      rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h Wstar = 0 →
      semiDiscreteH1Norm hm h Wstar ≤ M → semiDiscreteH1Norm hm h (Wstar + v) ≤ M →
      rteCostFunctional n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam (Wstar + v) ≤
        C * semiDiscreteH1Norm hm h v ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_rteCostFunctional_perturbation_bound hm hn hA ha hab hd hμ hK h hM
  exact ⟨C₀ * Real.exp (2 * lam * b), mul_pos hC₀_pos (Real.exp_pos _),
    fun Wstar v hres hWs hWv ↦ hC₀ lam hlam Wstar v hres hWs hWv⟩

private lemma norm_rteSemiDiscreteNonlinDerivOp_sub_le (h : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > 0, ∀ W₁ W₂ : SemiDiscreteH1 N n m a b,
      semiDiscreteH1Norm hm h W₁ ≤ M → semiDiscreteH1Norm hm h W₂ ≤ M →
      ‖rteSemiDiscreteNonlinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₁ -
          rteSemiDiscreteNonlinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₂‖ ≤
        C * semiDiscreteH1Norm hm h (W₁ - W₂) := by
  let Sconst : ℝ := Real.sqrt N * TauCeti.sobolevIntervalConst (b - a)
  have hSconst_nn : 0 ≤ Sconst :=
    mul_nonneg (Real.sqrt_nonneg _) (TauCeti.sobolevIntervalConst_nonneg _)
  obtain ⟨CF, hCF_pos, _, hCF2, _⟩ := exists_rteNonlin_pt_bounds N hm hn hA ha hab hd hμ hK h hM
  refine ⟨CF * (Sconst + 1), by positivity, fun W₁ W₂ hW₁ hW₂ ↦
    ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by positivity) (semiDiscreteH1Norm_nonneg hm h _)) fun u ↦ ?_⟩
  let D := rteSemiDiscreteNonlinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h
  let Cpt : ℝ := CF * (Sconst * semiDiscreteH1Norm hm h (W₁ - W₂))
  have hCpt_nn : 0 ≤ Cpt := mul_nonneg hCF_pos.le
    (mul_nonneg hSconst_nn (semiDiscreteH1Norm_nonneg hm h _))
  have hle := (norm_semiDiscreteL2_le_of_repVec_bound hm hab (D W₁ u - D W₂ u) (u.toH1 hm) hCpt_nn
    (fun j y ↦ (rteNonlinearReactionDeriv n d μs K (semiDiscreteRepVec hm hab W₁ j y)
        (rteGridPoint A (interiorToFullGrid hm j) y) -
      rteNonlinearReactionDeriv n d μs K (semiDiscreteRepVec hm hab W₂ j y)
        (rteGridPoint A (interiorToFullGrid hm j) y)) (semiDiscreteRepVec hm hab (u.toH1 hm) j y))
    (fun j k ↦ by
      filter_upwards [Lp.coeFn_sub (D W₁ u j k) (D W₂ u j k),
        rteSemiDiscreteNonlinDerivOp_apply_ae hm hn hA ha hab hd hμ hK h W₁ u j k,
        rteSemiDiscreteNonlinDerivOp_apply_ae hm hn hA ha hab hd hμ hK h W₂ u j k]
        with y hy hy1 hy2
      simpa only [D, PiLp.sub_apply, Pi.sub_apply, hy1, hy2, sub_apply] using hy)
    (fun j ↦ hCF2 W₁ W₂ (u.toH1 hm) hW₁ hW₂ j)).trans
    (mul_le_mul_of_nonneg_left ((norm_semiDiscreteValue_le_h1Norm hm h (u.toH1 hm)).trans_eq
      (SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm u)) hCpt_nn)
  exact hle.trans (by
    rw [show Cpt * ‖u‖ = CF * Sconst * semiDiscreteH1Norm hm h (W₁ - W₂) * ‖u‖ by
      dsimp [Cpt]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hCF_pos.le) (semiDiscreteH1Norm_nonneg hm h _))
      (norm_nonneg _))

/-- Lipschitz bound `(4.80)` for the explicit Riesz gradient `rteCostGrad` on any norm ball
`{W | semiDiscreteH1Norm hm h W ≤ R}`. -/
theorem exists_lipschitz_rteCostGrad_of_norm_le (h lam : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C₄ > 0, ∀ W₁ W₂ : SemiDiscreteH1 N n m a b,
      semiDiscreteH1Norm hm h W₁ ≤ R → semiDiscreteH1Norm hm h W₂ ≤ R →
      ‖rteCostGrad n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W₁ -
          rteCostGrad n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W₂‖ ≤
        C₄ * semiDiscreteH1Norm hm h (W₁ - W₂) := by
  obtain ⟨Clin, hClin_pos, hClin⟩ :=
    norm_rteSemiDiscreteLinOpH10_le (m := m) (A := A) (b := b) (d := d) (N := N) hm hn hA ha h
  obtain ⟨Cder, hCder_pos, hCder⟩ :=
    norm_rteSemiDiscreteNonlinDerivOp_le hm hn hA ha hab hd hμ hK h hR
  obtain ⟨Cd_lip, hCd_lip_pos, hCd_lip⟩ :=
    norm_rteSemiDiscreteNonlinDerivOp_sub_le hm hn hA ha hab hd hμ hK h hR
  obtain ⟨Cres_lip, hCres_lip_pos, hCres_lip⟩ :=
    exists_lipschitz_rteSemiDiscreteResidual hm hn hA ha hab hd hμ hK h hR
  let Res := rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h
  let Flin := rteSemiDiscreteFullLinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h
  let Ccw : ℝ := ‖carlemanWeightL2 (N := N) (n := n) (m := m) a b lam‖
  let Cres : ℝ := ‖carlemanWeightL2 a b lam (Res 0)‖ + Ccw * (Cres_lip * R)
  have hCres_nn : 0 ≤ Cres :=
    add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg hCres_lip_pos.le hR))
  let C₄ : ℝ := 2 * (Ccw ^ 2 * ((Clin + Cder) * Cres_lip) + Ccw * (Cd_lip * Cres)) + 1
  refine ⟨C₄, by positivity, fun W₁ W₂ hW₁ hW₂ ↦ ?_⟩
  let L₁ := (carlemanWeightL2 a b lam).comp (Flin W₁)
  let L₂ := (carlemanWeightL2 a b lam).comp (Flin W₂)
  let y₁ := carlemanWeightL2 a b lam (Res W₁); let y₂ := carlemanWeightL2 a b lam (Res W₂)
  have hgrad_sub :
      rteCostGrad n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W₁ -
          rteCostGrad n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W₂ =
        (2 : ℝ) • (L₁.adjoint (y₁ - y₂) + (L₁ - L₂).adjoint y₂) := by
    rw [rteCostGrad_def, rteCostGrad_def, ← smul_sub]; congr 1
    change L₁.adjoint y₁ - L₂.adjoint y₂ = L₁.adjoint (y₁ - y₂) + (L₁ - L₂).adjoint y₂
    rw [map_sub, map_sub, sub_apply]; abel
  have hL1_norm : ‖L₁‖ ≤ Ccw * (Clin + Cder) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (by
      dsimp only [Flin]; rw [rteSemiDiscreteFullLinDerivOp_def]
      exact (norm_add_le _ _).trans (add_le_add hClin (hCder W₁ hW₁))) (norm_nonneg _))
  have hy12_norm : ‖y₁ - y₂‖ ≤ Ccw * (Cres_lip * semiDiscreteH1Norm hm h (W₁ - W₂)) := by
    dsimp only [y₁, y₂, Res]; rw [← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hCres_lip W₂ W₁ hW₂ hW₁) (norm_nonneg _))
  have hL12_norm : ‖L₁ - L₂‖ ≤ Ccw * (Cd_lip * semiDiscreteH1Norm hm h (W₁ - W₂)) := by
    have hcomp : L₁ - L₂ = (carlemanWeightL2 a b lam).comp
        (rteSemiDiscreteNonlinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₁ -
          rteSemiDiscreteNonlinDerivOp n m A a b d N hm hn hA ha hab hd μs hμ K hK h W₂) := by
      ext u; simp [L₁, L₂, Flin]
    rw [hcomp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hCd_lip W₁ W₂ hW₁ hW₂) (norm_nonneg _))
  have hy2_norm : ‖y₂‖ ≤ Cres := by
    have hy2_eq : y₂ = carlemanWeightL2 a b lam (Res 0) +
        carlemanWeightL2 a b lam (Res W₂ - Res 0) := by simp [y₂, map_sub]
    rw [hy2_eq]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))))
    have hlip0 := hCres_lip 0 W₂ (by simpa [semiDiscreteH1Norm_zero] using hR) hW₂
    rw [sub_zero] at hlip0; exact hlip0.trans (mul_le_mul_of_nonneg_left hW₂ hCres_lip_pos.le)
  have hadj1 : ‖L₁.adjoint (y₁ - y₂)‖ ≤
      (Ccw ^ 2 * ((Clin + Cder) * Cres_lip)) * semiDiscreteH1Norm hm h (W₁ - W₂) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_; rw [ContinuousLinearMap.adjoint.norm_map]
    exact (mul_le_mul hL1_norm hy12_norm (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (add_pos hClin_pos hCder_pos).le)).trans_eq (by ring)
  have hadj2 : ‖(L₁ - L₂).adjoint y₂‖ ≤
      (Ccw * (Cd_lip * Cres)) * semiDiscreteH1Norm hm h (W₁ - W₂) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_; rw [ContinuousLinearMap.adjoint.norm_map]
    exact (mul_le_mul hL12_norm hy2_norm (norm_nonneg _) (mul_nonneg (norm_nonneg _)
      (mul_nonneg hCd_lip_pos.le (semiDiscreteH1Norm_nonneg hm h _)))).trans_eq (by ring)
  rw [hgrad_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum := (norm_add_le _ _).trans (add_le_add hadj1 hadj2)
  nlinarith [semiDiscreteH1Norm_nonneg hm h (W₁ - W₂)]

/-- **Theorem 4.2, Part 1 (`(4.80)`)**: `rteCostGrad` is Lipschitz continuous on
`semiDiscreteClosedBall hm hab h R P` for all `lam : ℝ`. -/
theorem exists_lipschitz_rteCostGrad (h lam R : ℝ) (hR : 0 ≤ R)
    (P : SemiDiscreteBoundaryTrace N n m a b) :
    ∃ C₄ > 0, ∀ W₁ ∈ semiDiscreteClosedBall hm hab h R P,
      ∀ W₂ ∈ semiDiscreteClosedBall hm hab h R P,
      ‖rteCostGrad n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W₁ -
          rteCostGrad n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W₂‖ ≤
        C₄ * semiDiscreteH1Norm hm h (W₁ - W₂) := by
  obtain ⟨C₄, hC₄_pos, hC₄⟩ :=
    exists_lipschitz_rteCostGrad_of_norm_le hm hn hA ha hab hd hμ hK h lam hR
  exact ⟨C₄, hC₄_pos, fun W₁ hW₁ W₂ hW₂ ↦ hC₄ W₁ W₂ hW₁.2 hW₂.2⟩

end FrechetAndLipschitz

end Papers.arxiv_2206_11675
