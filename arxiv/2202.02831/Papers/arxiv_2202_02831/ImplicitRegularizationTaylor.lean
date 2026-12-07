module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Hans Kersting, Frank
   Proske, Francis Bach, Aurelien Lucchi, "Anticorrelated Noise Injection for Improved
   Generalization", arXiv:2202.02831 (v3), https://arxiv.org/abs/2202.02831. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02831.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor

/-!
# Taylor Expansion and Conditional Moments for Anti-PGD

This module formalizes the derivative bounds, smoothness of the modified loss `L̃`,
coordinate-wise second-order Taylor decomposition of `∇ L(z + ξ)`, and conditional moment
identities for Anti-PGD and PGD from Section 2.1 (Eqs. `eq:z_n_dyn_by_dim`,
`eq:implicit_bias`) and Appendix A (`app:cond_var`) of `arXiv:2202.02831v3`.

All results are proved under standard Lean axioms.

## Main declarations

* `norm_fderiv_gradient_le`, `norm_fderiv_fderiv_le`, `norm_iteratedFDeriv_two_le`,
  `abs_laplacian_le_of_lipschitzWith_gradient`, `modifiedLoss_bddBelow`,
  `norm_iteratedFDeriv_three_le_of_lipschitz`: derivative and lower bounds for `C^4` losses.
* `gradient_laplacian_coord_eq`, `gradient_modifiedLoss_eq`, `lipschitzWith_gradient_modifiedLoss`:
  Clairaut's identity for `∇ (Δ L)` and global smoothness of `modifiedLoss L σ`.
* `antiPgdNoiseTerm`, `antiPgdTaylorRemainder`, `gradient_add_eq_modified_add_noise_add_remainder`,
  `norm_antiPgdTaylorRemainder_le`, `norm_sq_antiPgdNoiseTerm_le`: coordinate-wise second-order
  Taylor decomposition of `∇ L(z + ξ)` and pointwise bounds.
* `integral_antiPgdNoiseTerm_eq_zero`, `integral_norm_sq_antiPgdNoiseTerm_le`,
  `antiPgd_conditional_mean_error`, `pgd_conditional_mean_and_variance`: conditional moments of
  Anti-PGD and PGD under symmetric centered Bernoulli noise.
-/

open MeasureTheory ProbabilityTheory Topology Set
open scoped InnerProductSpace RealInnerProductSpace Laplacian Gradient NNReal

namespace Papers.arxiv_2202_02831

public section

/-! ### Part 1: Derivative Bounds and Smoothness of `modifiedLoss` -/

private noncomputable abbrev stdBasis {d : ℕ} (i : Fin d) : Euc d :=
  EuclideanSpace.single i (1 : ℝ)

private lemma norm_stdBasis {d : ℕ} (i : Fin d) : ‖stdBasis i‖ = 1 := by simp [stdBasis]

private lemma inner_stdBasis_right {d : ℕ} (x : Euc d) (i : Fin d) : ⟪x, stdBasis i⟫_ℝ = x i := by
  simp [stdBasis, EuclideanSpace.inner_single_right]

private lemma eq_sum_smul_stdBasis {d : ℕ} (x : Euc d) : x = ∑ j : Fin d, x j • stdBasis j := by
  ext i; simp [stdBasis, EuclideanSpace.single, Pi.single_apply]

private lemma norm_le_sqrt_mul_of_coord_le {d : ℕ} {v : Euc d} {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ i : Fin d, |v i| ≤ C) : ‖v‖ ≤ Real.sqrt d * C := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt d * C) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖v i‖ ^ 2
        ≤ ∑ _i : Fin d, C ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact sq_le_sq' (by linarith [hv i, abs_nonneg (v i)]) (hv i)
      _ = (d : ℝ) * C ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Real.sqrt d * C) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hnonneg : 0 ≤ Real.sqrt d * C := mul_nonneg (Real.sqrt_nonneg _) hC
  nlinarith [norm_nonneg v, sq_nonneg (‖v‖ - Real.sqrt d * C)]

private lemma fderiv_apply_eq_inner_gradient {d : ℕ} {f : Euc d → ℝ} {z : Euc d}
    (hf : DifferentiableAt ℝ f z) (v : Euc d) : fderiv ℝ f z v = ⟪gradient f z, v⟫_ℝ := by
  rw [hf.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]

private lemma gradient_coord_eq_fderiv {d : ℕ} {f : Euc d → ℝ} {z : Euc d}
    (hf : DifferentiableAt ℝ f z) (i : Fin d) : gradient f z i = fderiv ℝ f z (stdBasis i) := by
  rw [fderiv_apply_eq_inner_gradient hf, inner_stdBasis_right]

/-- The Fréchet derivative `fderiv ℝ L` of a `C^2` function `L` is differentiable everywhere. -/
theorem diff_fderiv_of_contDiff {d : ℕ} {L : Euc d → ℝ} (hL : ContDiff ℝ 2 L) (z : Euc d) :
    DifferentiableAt ℝ (fderiv ℝ L) z :=
  ((hL.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt

/-- The second iterated Fréchet derivative `iteratedFDeriv ℝ 2 L` of a `C^3` function is
differentiable everywhere. -/
theorem diff_iter2_of_contDiff {d : ℕ} {L : Euc d → ℝ} (hL : ContDiff ℝ 3 L) (z : Euc d) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ 2 L) z :=
  ((hL.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).differentiable
    (by norm_num)).differentiableAt

/-- The second iterated Fréchet derivative `iteratedFDeriv ℝ 2 L` of a `C^3` function is
continuous. -/
theorem cont_iter2_of_contDiff {d : ℕ} {L : Euc d → ℝ} (hL : ContDiff ℝ 3 L) :
    Continuous (iteratedFDeriv ℝ 2 L) :=
  (hL.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).continuous

/-- The third iterated Fréchet derivative `iteratedFDeriv ℝ 3 L` of a `C^4` function is
continuous. -/
theorem cont_iter3_of_contDiff {d : ℕ} {L : Euc d → ℝ} (hL : ContDiff ℝ 4 L) :
    Continuous (iteratedFDeriv ℝ 3 L) :=
  (hL.iteratedFDeriv_right (m := 1) (i := 3) (by norm_num)).continuous

/-- For a `C^2` function `L`, `iteratedFDeriv ℝ 2 L z ![u, v]` equals
`⟪fderiv ℝ (gradient L) z u, v⟫_ℝ`. -/
theorem iteratedFDeriv_two_eq_inner_fderiv_gradient {d : ℕ} {L : Euc d → ℝ}
    (hL : ContDiff ℝ 2 L) (z u v : Euc d) :
    iteratedFDeriv ℝ 2 L z ![u, v] = ⟪fderiv ℝ (gradient L) z u, v⟫_ℝ := by
  have hdiff1 : ∀ y, DifferentiableAt ℝ L y :=
    fun y ↦ (hL.differentiable (by norm_num)).differentiableAt
  have hdiff_fd := diff_fderiv_of_contDiff hL z
  have hdiff_grad : DifferentiableAt ℝ (gradient L) z := by
    change DifferentiableAt ℝ ((InnerProductSpace.toDual ℝ (Euc d)).symm ∘ fderiv ℝ L) z
    exact (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearMap.differentiableAt.comp z
      hdiff_fd
  have hfun : (fun y ↦ fderiv ℝ L y v) = fun y ↦ ⟪v, gradient L y⟫_ℝ := by
    ext y; rw [fderiv_apply_eq_inner_gradient (hdiff1 y) v, real_inner_comm]
  have h1 : HasFDerivAt (fun y ↦ fderiv ℝ L y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ L) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hdiff_fd.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ ⟪v, gradient L y⟫_ℝ)
      ((innerSL ℝ v).comp (fderiv ℝ (gradient L) z)) z :=
    (innerSL ℝ v).hasFDerivAt.comp z hdiff_grad.hasFDerivAt
  have heq := (hfun ▸ h1).unique h2
  have happ := congrArg (fun T : Euc d →L[ℝ] ℝ ↦ T u) heq
  simpa [iteratedFDeriv_two_apply, real_inner_comm] using happ

/-- If `∇ L` is `L₁`-Lipschitz, then `‖fderiv ℝ (gradient L) z‖ ≤ L₁` everywhere. -/
theorem norm_fderiv_gradient_le {d : ℕ} {L : Euc d → ℝ} {L₁ : ℝ≥0}
    (hL_lipGrad : LipschitzWith L₁ (gradient L)) (z : Euc d) :
    ‖fderiv ℝ (gradient L) z‖ ≤ (L₁ : ℝ) :=
  norm_fderiv_le_of_lipschitz ℝ hL_lipGrad

/-- If `L` is `C^2` with `L₁`-Lipschitz gradient, then `‖fderiv ℝ (fderiv ℝ L) z‖ ≤ L₁`. -/
theorem norm_fderiv_fderiv_le {d : ℕ} {L : Euc d → ℝ} {L₁ : ℝ≥0}
    (hL : ContDiff ℝ 2 L) (hL_lipGrad : LipschitzWith L₁ (gradient L)) (z : Euc d) :
    ‖fderiv ℝ (fderiv ℝ L) z‖ ≤ (L₁ : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ L₁.coe_nonneg fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg L₁.coe_nonneg (norm_nonneg u)) fun v ↦ ?_
  have h2 : fderiv ℝ (fderiv ℝ L) z u v = ⟪fderiv ℝ (gradient L) z u, v⟫_ℝ := by
    rw [← iteratedFDeriv_two_eq_inner_fderiv_gradient hL z u v, iteratedFDeriv_two_apply]; rfl
  rw [h2]
  calc ‖⟪fderiv ℝ (gradient L) z u, v⟫_ℝ‖
      ≤ ‖fderiv ℝ (gradient L) z u‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖fderiv ℝ (gradient L) z‖ * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
    _ ≤ ((L₁ : ℝ) * ‖u‖) * ‖v‖ := by gcongr; exact norm_fderiv_gradient_le hL_lipGrad z

/-- If `L` is `C^2` with `L₁`-Lipschitz gradient, then `‖iteratedFDeriv ℝ 2 L z‖ ≤ L₁`. -/
theorem norm_iteratedFDeriv_two_le {d : ℕ} {L : Euc d → ℝ} {L₁ : ℝ≥0}
    (hL : ContDiff ℝ 2 L) (hL_lipGrad : LipschitzWith L₁ (gradient L)) (z : Euc d) :
    ‖iteratedFDeriv ℝ 2 L z‖ ≤ (L₁ : ℝ) := by
  refine ContinuousMultilinearMap.opNorm_le_bound L₁.coe_nonneg fun m ↦ ?_
  have hm : m = ![m 0, m 1] := by ext k; fin_cases k <;> rfl
  rw [hm, iteratedFDeriv_two_eq_inner_fderiv_gradient hL]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc ‖⟪fderiv ℝ (gradient L) z (m 0), m 1⟫_ℝ‖
      ≤ ‖fderiv ℝ (gradient L) z (m 0)‖ * ‖m 1‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖fderiv ℝ (gradient L) z‖ * ‖m 0‖) * ‖m 1‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ((L₁ : ℝ) * ‖m 0‖) * ‖m 1‖ := by gcongr; exact norm_fderiv_gradient_le hL_lipGrad z
    _ = (L₁ : ℝ) * (‖m 0‖ * ‖m 1‖) := by ring

/-- If `L` is `C^2` with `L₁`-Lipschitz gradient, then `|Δ L z| ≤ d * L₁` everywhere. -/
theorem abs_laplacian_le_of_lipschitzWith_gradient {d : ℕ} {L : Euc d → ℝ} {L₁ : ℝ≥0}
    (hL : ContDiff ℝ 2 L) (hL_lipGrad : LipschitzWith L₁ (gradient L)) (z : Euc d) :
    |Δ L z| ≤ (d : ℝ) * (L₁ : ℝ) := by
  have h1 := TauCeti.norm_laplacian_le L z
  rw [Real.norm_eq_abs, finrank_euclideanSpace_fin] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_fderiv_fderiv_le hL hL_lipGrad z)
    (Nat.cast_nonneg d))

/-- Lower bound on the modified loss `L̃(z) = L(z) + (σ^2 / 2) Δ L(z)` (`appendix.tex:152`). -/
theorem modifiedLoss_bddBelow {d : ℕ} {L : Euc d → ℝ} {L₁ : ℝ≥0} {L_min σ : ℝ}
    (hL : ContDiff ℝ 2 L) (hL_lipGrad : LipschitzWith L₁ (gradient L))
    (hL_bdd : ∀ z, L_min ≤ L z) (z : Euc d) :
    L_min - (σ ^ 2 / 2) * (d : ℝ) * (L₁ : ℝ) ≤ modifiedLoss L σ z := by
  rw [modifiedLoss_apply]
  have hlap := (abs_le.mp (abs_laplacian_le_of_lipschitzWith_gradient hL hL_lipGrad z)).1
  have hσ2 : 0 ≤ σ ^ 2 / 2 := by positivity
  nlinarith [hL_bdd z]

private lemma hasDerivAt_iteratedFDeriv_two_line {d : ℕ} {L : Euc d → ℝ}
    (hL : ContDiff ℝ 3 L) (z u v w : Euc d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ 2 L (z + s • u) ![v, w])
      (iteratedFDeriv ℝ 3 L (z + t • u) ![u, v, w]) t := by
  have hdiff2 := diff_iter2_of_contDiff hL (z + t • u)
  have happ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc d) ℝ
    ![v, w]).hasFDerivAt.comp (z + t • u) hdiff2.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ z + s • u) u t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_add z
  have hcomp := happ.comp_hasDerivAt t hline
  have heq : ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc d) ℝ ![v, w]).comp
      (fderiv ℝ (iteratedFDeriv ℝ 2 L) (z + t • u))) u =
      iteratedFDeriv ℝ 3 L (z + t • u) ![u, v, w] := by
    rw [iteratedFDeriv_succ_apply_left]; rfl
  simpa [Function.comp_def, heq] using hcomp

/-- Uniform bound on third-order partial derivatives of a `C^4` function with `L₁`-Lipschitz
gradient and `β`-Lipschitz third derivative, via 1D Taylor interpolation on `[-1, 1]`. -/
theorem norm_iteratedFDeriv_three_le_of_lipschitz {d : ℕ} {L : Euc d → ℝ} {L₁ β : ℝ≥0}
    (hL_smooth : ContDiff ℝ 4 L) (hL_lipGrad : LipschitzWith L₁ (gradient L))
    (hL_lip3 : LipschitzWith β (iteratedFDeriv ℝ 3 L)) (z : Euc d) (i j k : Fin d) :
    |iteratedFDeriv ℝ 3 L z ![EuclideanSpace.single i (1 : ℝ),
      EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k (1 : ℝ)]| ≤
      (L₁ : ℝ) + (β : ℝ) / 2 := by
  let u := stdBasis i; let v := stdBasis j; let w := stdBasis k
  let g : ℝ → ℝ := fun s ↦ iteratedFDeriv ℝ 2 L (z + s • u) ![v, w]
  let g' : ℝ → ℝ := fun s ↦ iteratedFDeriv ℝ 3 L (z + s • u) ![u, v, w]
  have hL3 : ContDiff ℝ 3 L := hL_smooth.of_le (by norm_num)
  have hL2 : ContDiff ℝ 2 L := hL_smooth.of_le (by norm_num)
  have hg_deriv : ∀ s, HasDerivAt g (g' s) s :=
    fun s ↦ hasDerivAt_iteratedFDeriv_two_line hL3 z u v w s
  have hg'_cont : Continuous g' :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ Euc d) ℝ ![u, v, w]).continuous.comp
      ((cont_iter3_of_contDiff hL_smooth).comp
        (continuous_const.add (continuous_id.smul continuous_const)))
  have hg_bound : ∀ s, |g s| ≤ (L₁ : ℝ) := fun s ↦ by
    have hop := (iteratedFDeriv ℝ 2 L (z + s • u)).le_opNorm ![v, w]
    simp [Real.norm_eq_abs, Fin.prod_univ_two, u, v, w] at hop
    exact hop.trans (norm_iteratedFDeriv_two_le hL2 hL_lipGrad _)
  have hg'_lip : ∀ s, |g' s - g' 0| ≤ (β : ℝ) * |s| := fun s ↦ by
    have hsub : g' s - g' 0 =
        (iteratedFDeriv ℝ 3 L (z + s • u) - iteratedFDeriv ℝ 3 L z) ![u, v, w] := by simp [g']
    rw [hsub]
    have hop := (iteratedFDeriv ℝ 3 L (z + s • u) - iteratedFDeriv ℝ 3 L z).le_opNorm ![u, v, w]
    simp [Real.norm_eq_abs, Fin.prod_univ_three, u, v, w] at hop
    have hlip := hL_lip3.dist_le_mul (z + s • u) z
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_stdBasis,
      mul_one] at hlip
    exact hop.trans hlip
  have hftc : ∀ a b : ℝ, (g b - g' 0 * b) - (g a - g' 0 * a) = ∫ s in a..b, (g' s - g' 0) :=
    fun a b ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hg_deriv s).sub (((hasDerivAt_id s).const_mul (g' 0)).congr_deriv (mul_one _)))
      ((hg'_cont.sub continuous_const).intervalIntegrable a b)).symm
  have hpos : |g 1 - g 0 - g' 0| ≤ (β : ℝ) / 2 := by
    have heq : g 1 - g 0 - g' 0 = ∫ s in (0 : ℝ)..1, (g' s - g' 0) := by linarith [hftc 0 1]
    rw [heq, ← Real.norm_eq_abs]
    calc ‖∫ s in (0 : ℝ)..1, (g' s - g' 0)‖
        ≤ ∫ s in (0 : ℝ)..1, ‖g' s - g' 0‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ s in (0 : ℝ)..1, (β : ℝ) * s := intervalIntegral.integral_mono_on (by norm_num)
          ((hg'_cont.sub continuous_const).norm.intervalIntegrable 0 1)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun s hs ↦ by
            rw [Real.norm_eq_abs]; simpa [abs_of_nonneg hs.1] using hg'_lip s
      _ = (β : ℝ) / 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hneg : |g 0 - g (-1) - g' 0| ≤ (β : ℝ) / 2 := by
    have heq : g 0 - g (-1) - g' 0 = ∫ s in (-1 : ℝ)..0, (g' s - g' 0) := by linarith [hftc (-1) 0]
    rw [heq, ← Real.norm_eq_abs]
    calc ‖∫ s in (-1 : ℝ)..0, (g' s - g' 0)‖
        ≤ ∫ s in (-1 : ℝ)..0, ‖g' s - g' 0‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ s in (-1 : ℝ)..0, (β : ℝ) * (-s) := intervalIntegral.integral_mono_on (by norm_num)
          ((hg'_cont.sub continuous_const).norm.intervalIntegrable (-1) 0)
          ((continuous_const.mul continuous_neg).intervalIntegrable (-1) 0) fun s hs ↦ by
            rw [Real.norm_eq_abs]; simpa [abs_of_nonpos hs.2] using hg'_lip s
      _ = (β : ℝ) / 2 := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_id]; ring
  have hg'0 : g' 0 = iteratedFDeriv ℝ 3 L z ![u, v, w] := by simp [g']
  rw [← hg'0]
  have h2g : |2 * g' 0| ≤ 2 * (L₁ : ℝ) + (β : ℝ) := by
    have hsplit : 2 * g' 0 =
        (g 1 - g (-1)) - ((g 1 - g 0 - g' 0) + (g 0 - g (-1) - g' 0)) := by ring
    rw [hsplit]
    linarith [abs_sub (g 1 - g (-1)) ((g 1 - g 0 - g' 0) + (g 0 - g (-1) - g' 0)),
      abs_sub (g 1) (g (-1)), abs_add_le (g 1 - g 0 - g' 0) (g 0 - g (-1) - g' 0),
      hg_bound 1, hg_bound (-1)]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2g
  linarith

/-- **Clairaut identity for the gradient of the Laplacian** (`paper.tex:273-275`,
`appendix.tex:102`): `∂_i (Δ L)(z) = ∑_j ∂^3_{i j j} L(z)`. -/
theorem gradient_laplacian_coord_eq {d : ℕ} {L : Euc d → ℝ}
    (hL_smooth : ContDiff ℝ 4 L) (z : Euc d) (i : Fin d) :
    gradient (Δ L) z i =
      ∑ j : Fin d, iteratedFDeriv ℝ 3 L z ![EuclideanSpace.single i (1 : ℝ),
        EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] := by
  have hlap_diff : DifferentiableAt ℝ (Δ L) z :=
    ((hL_smooth.laplacian (m := 2) (by norm_num)).differentiable (by norm_num)).differentiableAt
  rw [gradient_coord_eq_fderiv hlap_diff i]
  have hlap_eq : Δ L = fun y ↦ ∑ j : Fin d, iteratedFDeriv ℝ 2 L y ![stdBasis j, stdBasis j] := by
    ext y
    have hdiff_fd := diff_fderiv_of_contDiff (hL_smooth.of_le (by norm_num)) y
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdiff_fd]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
    have h1 : HasFDerivAt (fun x ↦ fderiv ℝ L x (stdBasis j))
        ((ContinuousLinearMap.apply ℝ ℝ (stdBasis j)).comp (fderiv ℝ (fderiv ℝ L) y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis j)).hasFDerivAt.comp y hdiff_fd.hasFDerivAt
    simpa [stdBasis] using congrArg (fun T : Euc d →L[ℝ] ℝ ↦ T (stdBasis j)) h1.fderiv
  have hdiff2 := diff_iter2_of_contDiff (hL_smooth.of_le (by norm_num)) z
  have hterm_diff : ∀ j : Fin d,
      DifferentiableAt ℝ (fun y ↦ iteratedFDeriv ℝ 2 L y ![stdBasis j, stdBasis j]) z := fun j ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc d) ℝ
      ![stdBasis j, stdBasis j]).differentiableAt.comp z hdiff2
  rw [hlap_eq, fderiv_fun_sum (fun j _ ↦ hterm_diff j), sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hdiff2.iteratedFDeriv_succ_apply_left']; rfl

/-- Gradient of the modified loss `L̃(z) = L(z) + (σ^2 / 2) Δ L(z)`. -/
theorem gradient_modifiedLoss_eq {d : ℕ} {L : Euc d → ℝ}
    (hL_smooth : ContDiff ℝ 4 L) (σ : ℝ) (z : Euc d) :
    gradient (modifiedLoss L σ) z = gradient L z + (σ ^ 2 / 2) • gradient (Δ L) z := by
  have hL_diff : DifferentiableAt ℝ L z :=
    (hL_smooth.differentiable (by norm_num)).differentiableAt
  have hlap_diff : DifferentiableAt ℝ (Δ L) z :=
    ((hL_smooth.laplacian (m := 2) (by norm_num)).differentiable (by norm_num)).differentiableAt
  have hfd : HasFDerivAt (modifiedLoss L σ)
      (InnerProductSpace.toDual ℝ (Euc d) (gradient L z + (σ ^ 2 / 2) • gradient (Δ L) z)) z := by
    rw [modifiedLoss_def, map_add, map_smul]
    exact hL_diff.hasGradientAt.hasFDerivAt.add
      (hlap_diff.hasGradientAt.hasFDerivAt.const_mul (σ ^ 2 / 2))
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

/-- Explicit Lipschitz smoothness constant `β̃` of `∇ (modifiedLoss L σ)`. -/
@[nolint defsWithUnderscore]
noncomputable def modifiedLossSmoothnessConst (d : ℕ) (L₁ β : ℝ≥0) (σ : ℝ) : ℝ≥0 :=
  L₁ + ⟨(σ ^ 2 / 2) * (d : ℝ) * Real.sqrt d * (β : ℝ), by positivity⟩

theorem modifiedLossSmoothnessConst_def (d : ℕ) (L₁ β : ℝ≥0) (σ : ℝ) :
    modifiedLossSmoothnessConst d L₁ β σ =
      L₁ + ⟨(σ ^ 2 / 2) * (d : ℝ) * Real.sqrt d * (β : ℝ), by positivity⟩ := by rfl

theorem modifiedLossSmoothnessConst_coe (d : ℕ) (L₁ β : ℝ≥0) (σ : ℝ) :
    (modifiedLossSmoothnessConst d L₁ β σ : ℝ) =
      (L₁ : ℝ) + (σ ^ 2 / 2) * (d : ℝ) * Real.sqrt d * (β : ℝ) := by rfl

/-- Global Lipschitz smoothness of `∇ (modifiedLoss L σ)` (`appendix.tex:104`). -/
theorem lipschitzWith_gradient_modifiedLoss {d : ℕ} {L : Euc d → ℝ} {L₁ β : ℝ≥0}
    (hL_smooth : ContDiff ℝ 4 L) (hL_lipGrad : LipschitzWith L₁ (gradient L))
    (hL_lip3 : LipschitzWith β (iteratedFDeriv ℝ 3 L)) (σ : ℝ) :
    LipschitzWith (modifiedLossSmoothnessConst d L₁ β σ) (gradient (modifiedLoss L σ)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, gradient_modifiedLoss_eq hL_smooth σ x,
    gradient_modifiedLoss_eq hL_smooth σ y]
  have hsplit : (gradient L x + (σ ^ 2 / 2) • gradient (Δ L) x) -
      (gradient L y + (σ ^ 2 / 2) • gradient (Δ L) y) =
      (gradient L x - gradient L y) + (σ ^ 2 / 2) • (gradient (Δ L) x - gradient (Δ L) y) := by
    module
  rw [hsplit]
  have h1 : ‖gradient L x - gradient L y‖ ≤ (L₁ : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hL_lipGrad.dist_le_mul x y
  have hcoord : ∀ i : Fin d,
      |(gradient (Δ L) x - gradient (Δ L) y) i| ≤ (d : ℝ) * (β : ℝ) * ‖x - y‖ := fun i ↦ by
    rw [PiLp.sub_apply, gradient_laplacian_coord_eq hL_smooth x i,
      gradient_laplacian_coord_eq hL_smooth y i, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin d, (iteratedFDeriv ℝ 3 L x ![stdBasis i, stdBasis j, stdBasis j] -
            iteratedFDeriv ℝ 3 L y ![stdBasis i, stdBasis j, stdBasis j])|
        ≤ ∑ j : Fin d, |iteratedFDeriv ℝ 3 L x ![stdBasis i, stdBasis j, stdBasis j] -
            iteratedFDeriv ℝ 3 L y ![stdBasis i, stdBasis j, stdBasis j]| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, (β : ℝ) * ‖x - y‖ := Finset.sum_le_sum fun j _ ↦ by
          have hop := (iteratedFDeriv ℝ 3 L x - iteratedFDeriv ℝ 3 L y).le_opNorm
            ![stdBasis i, stdBasis j, stdBasis j]
          simp [Real.norm_eq_abs, Fin.prod_univ_three] at hop
          exact hop.trans (by simpa only [dist_eq_norm] using hL_lip3.dist_le_mul x y)
      _ = (d : ℝ) * (β : ℝ) * ‖x - y‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hlap_lip : ‖gradient (Δ L) x - gradient (Δ L) y‖ ≤
      (d : ℝ) * Real.sqrt d * (β : ℝ) * ‖x - y‖ := by
    have h := norm_le_sqrt_mul_of_coord_le (by positivity) hcoord
    linarith
  calc ‖(gradient L x - gradient L y) + (σ ^ 2 / 2) • (gradient (Δ L) x - gradient (Δ L) y)‖
      ≤ ‖gradient L x - gradient L y‖ +
          ‖(σ ^ 2 / 2) • (gradient (Δ L) x - gradient (Δ L) y)‖ := norm_add_le _ _
    _ = ‖gradient L x - gradient L y‖ + (σ ^ 2 / 2) * ‖gradient (Δ L) x - gradient (Δ L) y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ σ ^ 2 / 2)]
    _ ≤ (L₁ : ℝ) * ‖x - y‖ + (σ ^ 2 / 2) * ((d : ℝ) * Real.sqrt d * (β : ℝ) * ‖x - y‖) := by gcongr
    _ = ((modifiedLossSmoothnessConst d L₁ β σ : ℝ≥0) : ℝ) * ‖x - y‖ := by
        rw [modifiedLossSmoothnessConst_coe]; ring

/-! ### Part 2: Coordinate-Wise Second-Order Taylor Expansion and Moments -/

/-- Mean-zero perturbation vector `B(z, ξ)` from the coordinate-wise second-order Taylor
expansion of `∇ L(z + ξ)` (`eq:z_n_dyn_by_dim`, `eq:writing_out_z_n_for_Ber`). -/
@[nolint defsWithUnderscore]
noncomputable def antiPgdNoiseTerm {d : ℕ} (L : Euc d → ℝ) (z ξ : Euc d) : Euc d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦
    (∑ j : Fin d, iteratedFDeriv ℝ 2 L z ![stdBasis i, stdBasis j] * ξ j) +
      (1 / 2) * ∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
        iteratedFDeriv ℝ 3 L z ![stdBasis i, stdBasis j, stdBasis k] * ξ j * ξ k

@[simp]
theorem antiPgdNoiseTerm_apply {d : ℕ} (L : Euc d → ℝ) (z ξ : Euc d) (i : Fin d) :
    antiPgdNoiseTerm L z ξ i =
      (∑ j : Fin d, iteratedFDeriv ℝ 2 L z ![EuclideanSpace.single i (1 : ℝ),
        EuclideanSpace.single j (1 : ℝ)] * ξ j) +
        (1 / 2) * ∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
          iteratedFDeriv ℝ 3 L z ![EuclideanSpace.single i (1 : ℝ),
            EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k (1 : ℝ)] *
            ξ j * ξ k := by rfl

/-- Third-order Taylor remainder `R(z, ξ) = ∇ L(z + ξ) - ∇ L̃(z) - B(z, ξ)`. -/
@[nolint defsWithUnderscore]
noncomputable def antiPgdTaylorRemainder {d : ℕ} (L : Euc d → ℝ) (σ : ℝ) (z ξ : Euc d) : Euc d :=
  gradient L (z + ξ) - gradient (modifiedLoss L σ) z - antiPgdNoiseTerm L z ξ

theorem antiPgdTaylorRemainder_def {d : ℕ} (L : Euc d → ℝ) (σ : ℝ) (z ξ : Euc d) :
    antiPgdTaylorRemainder L σ z ξ =
      gradient L (z + ξ) - gradient (modifiedLoss L σ) z - antiPgdNoiseTerm L z ξ := by rfl

/-- Exact decomposition `∇ L(z + ξ) = ∇ L̃(z) + B(z, ξ) + R(z, ξ)`
(`eq:writing_out_z_n_for_Ber`). -/
theorem gradient_add_eq_modified_add_noise_add_remainder {d : ℕ} (L : Euc d → ℝ) (σ : ℝ)
    (z ξ : Euc d) :
    gradient L (z + ξ) =
      gradient (modifiedLoss L σ) z + antiPgdNoiseTerm L z ξ +
        antiPgdTaylorRemainder L σ z ξ := by
  rw [antiPgdTaylorRemainder_def]; abel

private lemma iteratedFDeriv_three_swap12 {d : ℕ} {L : Euc d → ℝ}
    (hL : ContDiff ℝ 3 L) (z u v w : Euc d) :
    iteratedFDeriv ℝ 3 L z ![u, v, w] = iteratedFDeriv ℝ 3 L z ![u, w, v] := by
  have hdiff2 := diff_iter2_of_contDiff hL z
  have hL2 : ContDiff ℝ 2 L := hL.of_le (by norm_num)
  rw [hdiff2.iteratedFDeriv_succ_apply_left', hdiff2.iteratedFDeriv_succ_apply_left']
  have hsymm : (fun y ↦ iteratedFDeriv ℝ 2 L y (Fin.tail ![u, v, w])) =
      fun y ↦ iteratedFDeriv ℝ 2 L y (Fin.tail ![u, w, v]) := by
    ext y
    have hs : IsSymmSndFDerivAt ℝ L y := hL2.contDiffAt.isSymmSndFDerivAt (by simp)
    simpa [Fin.tail] using hs.iteratedFDeriv_cons (v := v) (w := w)
  rw [hsymm]; simp

private lemma iteratedFDeriv_three_swap01 {d : ℕ} {L : Euc d → ℝ}
    (hL : ContDiff ℝ 3 L) (z u v w : Euc d) :
    iteratedFDeriv ℝ 3 L z ![u, v, w] = iteratedFDeriv ℝ 3 L z ![v, u, w] := by
  let g : Euc d → ℝ := fun y ↦ fderiv ℝ L y w
  have hg : ContDiff ℝ 2 g :=
    (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp (hL.fderiv_right (m := 2) (by norm_num))
  have hsymm : IsSymmSndFDerivAt ℝ g z := hg.contDiffAt.isSymmSndFDerivAt (by simp)
  have hrel : ∀ a b : Euc d, fderiv ℝ (fderiv ℝ g) z a b = iteratedFDeriv ℝ 3 L z ![a, b, w] := by
    intro a b
    have hdiff2 := diff_iter2_of_contDiff hL z
    have hdiff_fg := diff_fderiv_of_contDiff hg z
    have h1 : fderiv ℝ (fderiv ℝ g) z a b = fderiv ℝ (fun y ↦ fderiv ℝ g y b) z a := by
      have hf : HasFDerivAt (fun y ↦ fderiv ℝ g y b)
          ((ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ (fderiv ℝ g) z)) z :=
        (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp z hdiff_fg.hasFDerivAt
      simpa using (congrArg (fun T : Euc d →L[ℝ] ℝ ↦ T a) hf.fderiv).symm
    have h2 : (fun y ↦ fderiv ℝ g y b) = fun y ↦ iteratedFDeriv ℝ 2 L y ![b, w] := by
      ext y
      have hdiff_fd := diff_fderiv_of_contDiff (hL.of_le (by norm_num)) y
      have hf : HasFDerivAt g
          ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ L) y)) y :=
        (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y hdiff_fd.hasFDerivAt
      rw [iteratedFDeriv_two_apply]
      simpa [g] using congrArg (fun T : Euc d →L[ℝ] ℝ ↦ T b) hf.fderiv
    rw [h1, h2, hdiff2.iteratedFDeriv_succ_apply_left']; rfl
  rw [← hrel u v, ← hrel v u]; exact hsymm.eq u v

private lemma iteratedFDeriv_three_rotate {d : ℕ} {L : Euc d → ℝ}
    (hL : ContDiff ℝ 3 L) (z u v w : Euc d) :
    iteratedFDeriv ℝ 3 L z ![u, v, w] = iteratedFDeriv ℝ 3 L z ![w, u, v] := by
  rw [iteratedFDeriv_three_swap12 hL z u v w, iteratedFDeriv_three_swap01 hL z u w v]

private lemma cmm_map_update_sum {d n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Euc d) ℝ)
    (m : Fin n → Euc d) (k : Fin n) (ξ : Euc d) :
    M (Function.update m k ξ) = ∑ j : Fin d, M (Function.update m k (stdBasis j)) * ξ j := by
  let φ : Euc d →ₗ[ℝ] ℝ := M.toMultilinearMap.toLinearMap m k
  change φ ξ = ∑ j : Fin d, φ (stdBasis j) * ξ j
  conv_lhs => rw [eq_sum_smul_stdBasis ξ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma iteratedFDeriv_two_expand {d : ℕ} {L : Euc d → ℝ}
    (hL : ContDiff ℝ 2 L) (z ξ : Euc d) (i : Fin d) :
    iteratedFDeriv ℝ 2 L z ![ξ, stdBasis i] =
      ∑ j : Fin d, iteratedFDeriv ℝ 2 L z ![stdBasis i, stdBasis j] * ξ j := by
  have hsymm : IsSymmSndFDerivAt ℝ L z := hL.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [hsymm.iteratedFDeriv_cons]
  have hupd : ∀ x : Euc d, ![stdBasis i, x] = Function.update ![stdBasis i, (0 : Euc d)] 1 x := by
    intro x; ext k; fin_cases k <;> simp
  rw [hupd ξ, cmm_map_update_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [← hupd]

private lemma iteratedFDeriv_three_expand {d : ℕ} {L : Euc d → ℝ}
    (hL : ContDiff ℝ 3 L) (z ξ : Euc d) (i : Fin d) :
    iteratedFDeriv ℝ 3 L z ![ξ, ξ, stdBasis i] =
      ∑ j : Fin d, ∑ k : Fin d,
        iteratedFDeriv ℝ 3 L z ![stdBasis i, stdBasis j, stdBasis k] * ξ j * ξ k := by
  rw [iteratedFDeriv_three_rotate hL z ξ ξ (stdBasis i)]
  have hupd1 : ∀ x y : Euc d,
      ![stdBasis i, x, y] = Function.update ![stdBasis i, (0 : Euc d), y] 1 x := by
    intro x y; ext k; fin_cases k <;> simp
  have hupd2 : ∀ j : Fin d, ∀ x : Euc d,
      ![stdBasis i, stdBasis j, x] =
        Function.update ![stdBasis i, stdBasis j, (0 : Euc d)] 2 x := by
    intro j x; ext k; fin_cases k <;> simp
  rw [hupd1 ξ ξ, cmm_map_update_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hupd1, hupd2 j ξ, cmm_map_update_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [← hupd2]; ring

/-- **Third-order Taylor remainder bound** (`eq:z_n_dyn_by_dim`):
when every coordinate satisfies `(ξ j)^2 = σ^2`, the remainder satisfies
`‖R(z, ξ)‖ ≤ (√d / 6) * β * ‖ξ‖^3`. -/
theorem norm_antiPgdTaylorRemainder_le {d : ℕ} {L : Euc d → ℝ} {β : ℝ≥0} {σ : ℝ}
    (hL_smooth : ContDiff ℝ 4 L) (hL_lip3 : LipschitzWith β (iteratedFDeriv ℝ 3 L))
    (z ξ : Euc d) (hξ_sq : ∀ j : Fin d, (ξ j) ^ 2 = σ ^ 2) :
    ‖antiPgdTaylorRemainder L σ z ξ‖ ≤ (Real.sqrt d / 6) * (β : ℝ) * ‖ξ‖ ^ 3 := by
  have hL3 : ContDiff ℝ 3 L := hL_smooth.of_le (by norm_num)
  have hL2 : ContDiff ℝ 2 L := hL_smooth.of_le (by norm_num)
  have hL1 : Differentiable ℝ L := hL_smooth.differentiable (by norm_num)
  have hcoord : ∀ i : Fin d,
      |antiPgdTaylorRemainder L σ z ξ i| ≤ (1 / 6 : ℝ) * (β : ℝ) * ‖ξ‖ ^ 3 := by
    intro i
    let f : ℝ → ℝ := fun t ↦ fderiv ℝ L (z + t • ξ) (stdBasis i)
    let f' : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 2 L (z + t • ξ) ![ξ, stdBasis i]
    let f'' : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 3 L (z + t • ξ) ![ξ, ξ, stdBasis i]
    have hf_deriv : ∀ t, HasDerivAt f (f' t) t := fun t ↦ by
      have hdiff_fd := diff_fderiv_of_contDiff hL2 (z + t • ξ)
      have happ : HasFDerivAt (fun y : Euc d ↦ fderiv ℝ L y (stdBasis i))
          ((ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).comp (fderiv ℝ (fderiv ℝ L) (z + t • ξ)))
          (z + t • ξ) :=
        (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).hasFDerivAt.comp (z + t • ξ)
          hdiff_fd.hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ z + s • ξ) ξ t := by
        simpa using ((hasDerivAt_id t).smul_const ξ).const_add z
      simpa [f, f', Function.comp_def, iteratedFDeriv_two_apply] using happ.comp_hasDerivAt t hline
    have hf'_deriv : ∀ t, HasDerivAt f' (f'' t) t :=
      fun t ↦ hasDerivAt_iteratedFDeriv_two_line hL3 z ξ ξ (stdBasis i) t
    have hf''_cont : Continuous f'' :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ Euc d) ℝ
        ![ξ, ξ, stdBasis i]).continuous.comp
        ((cont_iter3_of_contDiff hL_smooth).comp
          (continuous_const.add (continuous_id.smul continuous_const)))
    have hIBP : f 1 - f 0 - f' 0 = ∫ t in (0 : ℝ)..1, (1 - t) * f'' t := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ f s + (1 - s) * f' s) (f' := fun s ↦ (1 - s) * f'' s) (a := 0) (b := 1)
        (fun t _ ↦ ((hf_deriv t).add
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul (hf'_deriv t))).congr_deriv
          (by simp))
        (((continuous_const.sub continuous_id).mul hf''_cont).intervalIntegrable 0 1)
      linarith
    have hrem_int : f 1 - f 0 - f' 0 - (1 / 2) * f'' 0 =
        ∫ t in (0 : ℝ)..1, (1 - t) * (f'' t - f'' 0) := by
      have hhalf : ∫ t in (0 : ℝ)..1, (1 - t) * f'' 0 = (1 / 2) * f'' 0 := by
        have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
          continuous_const.intervalIntegrable 0 1
        have h2 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
          continuous_id.intervalIntegrable 0 1
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub h1 h2,
          intervalIntegral.integral_const, integral_id]
        norm_num
      have hsub_int : ∫ t in (0 : ℝ)..1, (1 - t) * (f'' t - f'' 0) =
          (∫ t in (0 : ℝ)..1, (1 - t) * f'' t) - ∫ t in (0 : ℝ)..1, (1 - t) * f'' 0 := by
        have hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * f'' t) volume 0 1 :=
          ((continuous_const.sub continuous_id).mul hf''_cont).intervalIntegrable 0 1
        have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * f'' 0) volume 0 1 :=
          ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
        have hfn : (fun t : ℝ ↦ (1 - t) * (f'' t - f'' 0)) =
            fun t ↦ (1 - t) * f'' t - (1 - t) * f'' 0 := by ext t; ring
        rw [hfn, intervalIntegral.integral_sub hi1 hi2]
      linarith
    have hrem_eq : antiPgdTaylorRemainder L σ z ξ i = f 1 - f 0 - f' 0 - (1 / 2) * f'' 0 := by
      rw [antiPgdTaylorRemainder_def]
      simp only [PiLp.sub_apply, gradient_modifiedLoss_eq hL_smooth σ z, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, gradient_laplacian_coord_eq hL_smooth z i,
        antiPgdNoiseTerm_apply]
      have hf1 : f 1 = gradient L (z + ξ) i := by
        simp [f, gradient_coord_eq_fderiv (hL1 (z + ξ)) i]
      have hf0 : f 0 = gradient L z i := by
        simp [f, gradient_coord_eq_fderiv (hL1 z) i]
      have hf'0 : f' 0 = ∑ j : Fin d, iteratedFDeriv ℝ 2 L z ![stdBasis i, stdBasis j] * ξ j := by
        simpa [f'] using iteratedFDeriv_two_expand hL2 z ξ i
      have hf''0 : f'' 0 =
          σ ^ 2 * (∑ j : Fin d, iteratedFDeriv ℝ 3 L z ![stdBasis i, stdBasis j, stdBasis j]) +
            ∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
              iteratedFDeriv ℝ 3 L z ![stdBasis i, stdBasis j, stdBasis k] * ξ j * ξ k := by
        have hexp : f'' 0 = ∑ j : Fin d, ∑ k : Fin d,
            iteratedFDeriv ℝ 3 L z ![stdBasis i, stdBasis j, stdBasis k] * ξ j * ξ k := by
          simpa [f''] using iteratedFDeriv_three_expand hL3 z ξ i
        rw [hexp, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), mul_assoc, ← sq, hξ_sq j,
          mul_comm]
      rw [hf1, hf0, hf'0, hf''0]; ring
    rw [hrem_eq, hrem_int, ← Real.norm_eq_abs]
    have hf''_lip : ∀ t ∈ Icc (0 : ℝ) 1, ‖(1 - t) * (f'' t - f'' 0)‖ ≤
        (β : ℝ) * ‖ξ‖ ^ 3 * ((1 - t) * t) := fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      have hop := (iteratedFDeriv ℝ 3 L (z + t • ξ) - iteratedFDeriv ℝ 3 L z).le_opNorm
        ![ξ, ξ, stdBasis i]
      simp only [sub_apply, Real.norm_eq_abs, Fin.prod_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.norm_single, norm_one,
        mul_one] at hop
      have hlip := hL_lip3.dist_le_mul (z + t • ξ) z
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1] at hlip
      have hsub : f'' t - f'' 0 =
          iteratedFDeriv ℝ 3 L (z + t • ξ) ![ξ, ξ, stdBasis i] -
            iteratedFDeriv ℝ 3 L z ![ξ, ξ, stdBasis i] := by simp [f'']
      rw [hsub]
      have hbound : |iteratedFDeriv ℝ 3 L (z + t • ξ) ![ξ, ξ, stdBasis i] -
          iteratedFDeriv ℝ 3 L z ![ξ, ξ, stdBasis i]| ≤ (β : ℝ) * ‖ξ‖ ^ 3 * t := by
        have hmul := mul_le_mul_of_nonneg_right hlip (mul_nonneg (norm_nonneg ξ) (norm_nonneg ξ))
        nlinarith
      nlinarith [sub_nonneg.mpr ht.2]
    calc ‖∫ t in (0 : ℝ)..1, (1 - t) * (f'' t - f'' 0)‖
        ≤ ∫ t in (0 : ℝ)..1, ‖(1 - t) * (f'' t - f'' 0)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ t in (0 : ℝ)..1, (β : ℝ) * ‖ξ‖ ^ 3 * ((1 - t) * t) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (((continuous_const.sub continuous_id).mul
              (hf''_cont.sub continuous_const)).norm.intervalIntegrable 0 1)
            ((continuous_const.mul ((continuous_const.sub continuous_id).mul
              continuous_id)).intervalIntegrable 0 1) hf''_lip
      _ = (1 / 6 : ℝ) * (β : ℝ) * ‖ξ‖ ^ 3 := by
          rw [intervalIntegral.integral_const_mul]
          have hpoly : (fun t : ℝ ↦ (1 - t) * t) = fun t ↦ t - t ^ 2 := by ext t; ring
          have hi1 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
            continuous_id.intervalIntegrable 0 1
          have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 1 :=
            (continuous_id.pow 2).intervalIntegrable 0 1
          rw [hpoly, intervalIntegral.integral_sub hi1 hi2, integral_id, integral_pow]; ring
  have h := norm_le_sqrt_mul_of_coord_le (by positivity) hcoord
  linarith

/-- Explicit dimension-and-smoothness constant `C_B` bounding `‖antiPgdNoiseTerm L z ξ‖^2` by
`C_B * (σ^2 + σ^4)` when every coordinate of `ξ` has magnitude `|σ|`. -/
@[nolint defsWithUnderscore]
noncomputable def noiseVarianceConst (d : ℕ) (L₁ β : ℝ≥0) : ℝ :=
  2 * (d : ℝ) ^ 3 * (L₁ : ℝ) ^ 2 + (1 / 2) * (d : ℝ) ^ 5 * ((L₁ : ℝ) + (β : ℝ) / 2) ^ 2

theorem noiseVarianceConst_def (d : ℕ) (L₁ β : ℝ≥0) :
    noiseVarianceConst d L₁ β =
      2 * (d : ℝ) ^ 3 * (L₁ : ℝ) ^ 2 +
        (1 / 2) * (d : ℝ) ^ 5 * ((L₁ : ℝ) + (β : ℝ) / 2) ^ 2 := by rfl

theorem noiseVarianceConst_nonneg (d : ℕ) (L₁ β : ℝ≥0) : 0 ≤ noiseVarianceConst d L₁ β := by
  rw [noiseVarianceConst_def]; positivity

/-- Pointwise bound `‖B(z, ξ)‖^2 ≤ noiseVarianceConst d L₁ β * (σ^2 + σ^4)` when every coordinate
of `ξ` has magnitude `|σ|`. -/
theorem norm_sq_antiPgdNoiseTerm_le {d : ℕ} {L : Euc d → ℝ} {L₁ β : ℝ≥0} {σ : ℝ}
    (hL_smooth : ContDiff ℝ 4 L) (hL_lipGrad : LipschitzWith L₁ (gradient L))
    (hL_lip3 : LipschitzWith β (iteratedFDeriv ℝ 3 L))
    (z ξ : Euc d) (hξ_abs : ∀ j : Fin d, |ξ j| = |σ|) :
    ‖antiPgdNoiseTerm L z ξ‖ ^ 2 ≤ noiseVarianceConst d L₁ β * (σ ^ 2 + σ ^ 4) := by
  have hL2 : ContDiff ℝ 2 L := hL_smooth.of_le (by norm_num)
  have hcoord : ∀ i : Fin d, |antiPgdNoiseTerm L z ξ i| ^ 2 ≤
      2 * ((d : ℝ) * (L₁ : ℝ)) ^ 2 * σ ^ 2 +
        (1 / 2) * ((d : ℝ) ^ 2 * ((L₁ : ℝ) + (β : ℝ) / 2)) ^ 2 * σ ^ 4 := by
    intro i
    let A := ∑ j : Fin d, iteratedFDeriv ℝ 2 L z ![stdBasis i, stdBasis j] * ξ j
    let B := (1 / 2) * ∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
      iteratedFDeriv ℝ 3 L z ![stdBasis i, stdBasis j, stdBasis k] * ξ j * ξ k
    have hA : |A| ≤ (d : ℝ) * (L₁ : ℝ) * |σ| := by
      calc |A| ≤ ∑ j : Fin d, |iteratedFDeriv ℝ 2 L z ![stdBasis i, stdBasis j] * ξ j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, (L₁ : ℝ) * |σ| := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, hξ_abs j]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg σ)
            have hop := (iteratedFDeriv ℝ 2 L z).le_opNorm ![stdBasis i, stdBasis j]
            simp [Real.norm_eq_abs, Fin.prod_univ_two] at hop
            exact hop.trans (norm_iteratedFDeriv_two_le hL2 hL_lipGrad z)
        _ = (d : ℝ) * (L₁ : ℝ) * |σ| := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hB : |B| ≤ (1 / 2) * (d : ℝ) ^ 2 * ((L₁ : ℝ) + (β : ℝ) / 2) * σ ^ 2 := by
      have hsum : |∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
          iteratedFDeriv ℝ 3 L z ![stdBasis i, stdBasis j, stdBasis k] * ξ j * ξ k| ≤
          (d : ℝ) ^ 2 * ((L₁ : ℝ) + (β : ℝ) / 2) * σ ^ 2 := by
        calc _ ≤ ∑ j : Fin d, |∑ k ∈ Finset.univ.erase j,
              iteratedFDeriv ℝ 3 L z ![stdBasis i, stdBasis j, stdBasis k] * ξ j * ξ k| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin d, (d : ℝ) * (((L₁ : ℝ) + (β : ℝ) / 2) * σ ^ 2) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hinner : ∑ k ∈ Finset.univ.erase j,
                  |iteratedFDeriv ℝ 3 L z ![stdBasis i, stdBasis j, stdBasis k] * ξ j * ξ k| ≤
                  ∑ _k ∈ Finset.univ.erase j, ((L₁ : ℝ) + (β : ℝ) / 2) * σ ^ 2 :=
                Finset.sum_le_sum fun k _ ↦ by
                  rw [abs_mul, abs_mul, hξ_abs j, hξ_abs k, mul_assoc, ← sq, sq_abs]
                  exact mul_le_mul_of_nonneg_right
                    (norm_iteratedFDeriv_three_le_of_lipschitz hL_smooth hL_lipGrad hL_lip3 z i j k)
                    (sq_nonneg σ)
              have hsub : ∑ _k ∈ Finset.univ.erase j, ((L₁ : ℝ) + (β : ℝ) / 2) * σ ^ 2 ≤
                  ∑ _k : Fin d, ((L₁ : ℝ) + (β : ℝ) / 2) * σ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _) fun _ _ _ ↦ by
                  positivity
              have hcard : ∑ _k : Fin d, ((L₁ : ℝ) + (β : ℝ) / 2) * σ ^ 2 =
                  (d : ℝ) * (((L₁ : ℝ) + (β : ℝ) / 2) * σ ^ 2) := by
                simp [Finset.sum_const, nsmul_eq_mul]
              exact (Finset.abs_sum_le_sum_abs _ _).trans (hinner.trans (hsub.trans hcard.le))
          _ = (d : ℝ) ^ 2 * ((L₁ : ℝ) + (β : ℝ) / 2) * σ ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      change |(1 / 2 : ℝ) * _| ≤ _
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
    have hAB : antiPgdNoiseTerm L z ξ i = A + B := by simp [antiPgdNoiseTerm_apply, A, B]
    rw [hAB, sq_abs]
    have hsqA : A ^ 2 ≤ ((d : ℝ) * (L₁ : ℝ)) ^ 2 * σ ^ 2 := by
      have h := sq_le_sq' (by linarith [hA, abs_nonneg A]) hA
      have hab : |σ| ^ 2 = σ ^ 2 := sq_abs σ
      nlinarith [sq_abs A]
    have hsqB : B ^ 2 ≤ (1 / 4) * ((d : ℝ) ^ 2 * ((L₁ : ℝ) + (β : ℝ) / 2)) ^ 2 * σ ^ 4 := by
      have h := sq_le_sq' (by linarith [hB, abs_nonneg B]) hB
      nlinarith [sq_abs B]
    nlinarith [sq_nonneg (A - B)]
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin d, ‖antiPgdNoiseTerm L z ξ i‖ ^ 2
      ≤ ∑ _i : Fin d, (2 * ((d : ℝ) * (L₁ : ℝ)) ^ 2 * σ ^ 2 +
          (1 / 2) * ((d : ℝ) ^ 2 * ((L₁ : ℝ) + (β : ℝ) / 2)) ^ 2 * σ ^ 4) :=
        Finset.sum_le_sum fun i _ ↦ by rw [Real.norm_eq_abs]; exact hcoord i
    _ = 2 * (d : ℝ) ^ 3 * (L₁ : ℝ) ^ 2 * σ ^ 2 +
          (1 / 2) * (d : ℝ) ^ 5 * ((L₁ : ℝ) + (β : ℝ) / 2) ^ 2 * σ ^ 4 := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ noiseVarianceConst d L₁ β * (σ ^ 2 + σ ^ 4) := by
        rw [noiseVarianceConst_def]
        have h1 : 0 ≤ 2 * (d : ℝ) ^ 3 * (L₁ : ℝ) ^ 2 * σ ^ 4 := by positivity
        have h2 : 0 ≤ (1 / 2) * (d : ℝ) ^ 5 * ((L₁ : ℝ) + (β : ℝ) / 2) ^ 2 * σ ^ 2 := by positivity
        linarith

private lemma measurable_antiPgdNoiseTerm_right {d : ℕ} (L : Euc d → ℝ) (z : Euc d) :
    Measurable (fun ξ : Euc d ↦ antiPgdNoiseTerm L z ξ) := by
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ Measurable.add ?_ ?_)
  · exact Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul (EuclideanSpace.proj j).continuous.measurable
  · exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      Finset.measurable_sum _ fun k _ ↦
        (measurable_const.mul (EuclideanSpace.proj j).continuous.measurable).mul
          (EuclideanSpace.proj k).continuous.measurable)

private lemma integrable_antiPgdNoiseTerm_det {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Euc d → ℝ} {L₁ β : ℝ≥0} {σ : ℝ}
    {ξ : ℕ → Ω → Euc d} (hL_smooth : ContDiff ℝ 4 L) (hL_lipGrad : LipschitzWith L₁ (gradient L))
    (hL_lip3 : LipschitzWith β (iteratedFDeriv ℝ 3 L))
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (z : Euc d) (n : ℕ) :
    Integrable (fun ω ↦ antiPgdNoiseTerm L z (ξ n ω)) μ := by
  refine Integrable.of_bound
    ((measurable_antiPgdNoiseTerm_right L z).comp (hξ.measurable_vec n)).aestronglyMeasurable
    (Real.sqrt (noiseVarianceConst d L₁ β * (σ ^ 2 + σ ^ 4))) ?_
  filter_upwards [ae_all_iff.mpr (fun j ↦ hξ.ae_coord_abs n j)] with ω hω
  exact Real.le_sqrt_of_sq_le
    (norm_sq_antiPgdNoiseTerm_le hL_smooth hL_lipGrad hL_lip3 z (ξ n ω) hω)

/-- For any deterministic `z`, the Taylor perturbation `antiPgdNoiseTerm L z (ξ n ω)` has mean
zero under symmetric centered Bernoulli noise. -/
theorem integral_antiPgdNoiseTerm_eq_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Euc d → ℝ} {L₁ β : ℝ≥0} {σ : ℝ}
    {ξ : ℕ → Ω → Euc d} (hL_smooth : ContDiff ℝ 4 L) (hL_lipGrad : LipschitzWith L₁ (gradient L))
    (hL_lip3 : LipschitzWith β (iteratedFDeriv ℝ 3 L))
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (z : Euc d) (n : ℕ) :
    ∫ ω, antiPgdNoiseTerm L z (ξ n ω) ∂μ = 0 := by
  ext i
  have hint := integrable_antiPgdNoiseTerm_det hL_smooth hL_lipGrad hL_lip3 hξ z n
  have hproj := (EuclideanSpace.proj i).integral_comp_comm hint
  change (EuclideanSpace.proj i) (∫ ω, antiPgdNoiseTerm L z (ξ n ω) ∂μ) = 0
  rw [← hproj]
  change ∫ ω, antiPgdNoiseTerm L z (ξ n ω) i ∂μ = 0
  simp_rw [antiPgdNoiseTerm_apply]
  have hint1 : Integrable (fun ω ↦ ∑ j : Fin d,
      iteratedFDeriv ℝ 2 L z ![stdBasis i, stdBasis j] * ξ n ω j) μ :=
    integrable_finsetSum _ fun j _ ↦ (hξ.integrable_coord n j).const_mul _
  have hint_prod : ∀ j k : Fin d, Integrable (fun ω ↦
      iteratedFDeriv ℝ 3 L z ![stdBasis i, stdBasis j, stdBasis k] * ξ n ω j * ξ n ω k) μ :=
    fun j k ↦ Integrable.of_bound
      (((measurable_const.mul (hξ.measurable_coord n j)).mul
        (hξ.measurable_coord n k)).aestronglyMeasurable)
      (|iteratedFDeriv ℝ 3 L z ![stdBasis i, stdBasis j, stdBasis k]| * |σ| * |σ|) <| by
        filter_upwards [hξ.ae_coord_abs n j, hξ.ae_coord_abs n k] with ω hj hk
        simp [Real.norm_eq_abs, hj, hk]
  have hint2 : Integrable (fun ω ↦ (1 / 2) * ∑ j : Fin d, ∑ k ∈ Finset.univ.erase j,
      iteratedFDeriv ℝ 3 L z ![stdBasis i, stdBasis j, stdBasis k] * ξ n ω j * ξ n ω k) μ :=
    (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_prod j k).const_mul _
  rw [integral_add hint1 hint2,
    integral_finsetSum _ (fun j _ ↦ (hξ.integrable_coord n j).const_mul _),
    integral_const_mul,
    integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_prod j k)]
  have hs1 : ∑ j : Fin d, ∫ ω, iteratedFDeriv ℝ 2 L z ![stdBasis i, stdBasis j] * ξ n ω j ∂μ = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hξ.integral_coord_eq_zero n j, mul_zero]
  have hs2 : ∑ j : Fin d, ∫ ω, ∑ k ∈ Finset.univ.erase j,
      iteratedFDeriv ℝ 3 L z ![stdBasis i, stdBasis j, stdBasis k] * ξ n ω j * ξ n ω k ∂μ = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [integral_finsetSum _ (fun k _ ↦ hint_prod j k)]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hfn : (fun ω ↦ iteratedFDeriv ℝ 3 L z ![stdBasis i, stdBasis j, stdBasis k] *
          ξ n ω j * ξ n ω k) = fun ω ↦
            iteratedFDeriv ℝ 3 L z ![stdBasis i, stdBasis j, stdBasis k] * (ξ n ω j * ξ n ω k) := by
        ext ω; ring
      rw [hfn, integral_const_mul, hξ.integral_coord_mul_eq_zero (by simp [hkj.symm]), mul_zero]
  rw [hs1, hs2]; ring

/-- Second-moment bound `𝔼[‖B(z, ξ_n)‖^2] ≤ C_B * (σ^2 + σ^4)` for deterministic `z`. -/
theorem integral_norm_sq_antiPgdNoiseTerm_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Euc d → ℝ} {L₁ β : ℝ≥0} {σ : ℝ}
    {ξ : ℕ → Ω → Euc d} (hL_smooth : ContDiff ℝ 4 L) (hL_lipGrad : LipschitzWith L₁ (gradient L))
    (hL_lip3 : LipschitzWith β (iteratedFDeriv ℝ 3 L))
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (z : Euc d) (n : ℕ) :
    ∫ ω, ‖antiPgdNoiseTerm L z (ξ n ω)‖ ^ 2 ∂μ ≤ noiseVarianceConst d L₁ β * (σ ^ 2 + σ ^ 4) := by
  have hall := ae_all_iff.mpr (fun j ↦ hξ.ae_coord_abs n j)
  have hint : Integrable (fun ω ↦ ‖antiPgdNoiseTerm L z (ξ n ω)‖ ^ 2) μ :=
    Integrable.of_bound
      ((((measurable_antiPgdNoiseTerm_right L z).comp (hξ.measurable_vec n)).norm.pow_const
        2).aestronglyMeasurable) (noiseVarianceConst d L₁ β * (σ ^ 2 + σ ^ 4)) <| by
      filter_upwards [hall] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact norm_sq_antiPgdNoiseTerm_le hL_smooth hL_lipGrad hL_lip3 z (ξ n ω) hω
  calc ∫ ω, ‖antiPgdNoiseTerm L z (ξ n ω)‖ ^ 2 ∂μ
      ≤ ∫ _ω, noiseVarianceConst d L₁ β * (σ ^ 2 + σ ^ 4) ∂μ :=
        integral_mono_ae hint (integrable_const _) <| by
          filter_upwards [hall] with ω hω
          exact norm_sq_antiPgdNoiseTerm_le hL_smooth hL_lipGrad hL_lip3 z (ξ n ω) hω
    _ = noiseVarianceConst d L₁ β * (σ ^ 2 + σ ^ 4) := by simp

/-- **Conditional mean bias of Anti-PGD** (`eq:implicit_bias`, `paper.tex:278-281`):
`‖𝔼[z - η ∇ L(z + ξ_n)] - (z - η ∇ L̃(z))‖ ≤ |η| * (√d / 6) * β * (√d * |σ|)^3`. -/
theorem antiPgd_conditional_mean_error {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Euc d → ℝ} {L₁ β : ℝ≥0} {σ η : ℝ}
    {ξ : ℕ → Ω → Euc d} (hL_smooth : ContDiff ℝ 4 L) (hL_lipGrad : LipschitzWith L₁ (gradient L))
    (hL_lip3 : LipschitzWith β (iteratedFDeriv ℝ 3 L))
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (z : Euc d) (n : ℕ) :
    ‖(∫ ω, (z - η • gradient L (z + ξ n ω)) ∂μ) - (z - η • gradient (modifiedLoss L σ) z)‖ ≤
      |η| * (Real.sqrt d / 6) * (β : ℝ) * (Real.sqrt d * |σ|) ^ 3 := by
  have hgrad_int : Integrable (fun ω ↦ gradient L (z + ξ n ω)) μ :=
    Integrable.of_bound
      ((hL_lipGrad.continuous.measurable.comp
        (measurable_const.add (hξ.measurable_vec n))).aestronglyMeasurable)
      (‖gradient L z‖ + (L₁ : ℝ) * (Real.sqrt d * |σ|)) <| by
      filter_upwards [hξ.ae_norm n] with ω hω
      have hlip : ‖gradient L (z + ξ n ω) - gradient L z‖ ≤ (L₁ : ℝ) * ‖ξ n ω‖ := by
        simpa only [dist_eq_norm, add_sub_cancel_left] using hL_lipGrad.dist_le_mul (z + ξ n ω) z
      calc ‖gradient L (z + ξ n ω)‖
          = ‖gradient L z + (gradient L (z + ξ n ω) - gradient L z)‖ := by abel_nf
        _ ≤ ‖gradient L z‖ + ‖gradient L (z + ξ n ω) - gradient L z‖ := norm_add_le _ _
        _ ≤ ‖gradient L z‖ + (L₁ : ℝ) * (Real.sqrt d * |σ|) := by rw [← hω]; linarith
  have hB_int := integrable_antiPgdNoiseTerm_det hL_smooth hL_lipGrad hL_lip3 hξ z n
  have hR_int : Integrable (fun ω ↦ antiPgdTaylorRemainder L σ z (ξ n ω)) μ := by
    have heq : (fun ω ↦ antiPgdTaylorRemainder L σ z (ξ n ω)) =
        fun ω ↦ gradient L (z + ξ n ω) - gradient (modifiedLoss L σ) z -
          antiPgdNoiseTerm L z (ξ n ω) := funext fun ω ↦ antiPgdTaylorRemainder_def L σ z (ξ n ω)
    rw [heq]; exact (hgrad_int.sub (integrable_const _)).sub hB_int
  have hstep_int : Integrable (fun ω ↦ z - η • gradient L (z + ξ n ω)) μ :=
    (integrable_const z).sub (hgrad_int.smul η)
  have hdiff_eq : (∫ ω, (z - η • gradient L (z + ξ n ω)) ∂μ) -
      (z - η • gradient (modifiedLoss L σ) z) =
      (-η) • ∫ ω, antiPgdTaylorRemainder L σ z (ξ n ω) ∂μ := by
    have hconst : z - η • gradient (modifiedLoss L σ) z =
        ∫ _ω, (z - η • gradient (modifiedLoss L σ) z) ∂μ := by simp
    rw [hconst, ← integral_sub hstep_int (integrable_const _)]
    have hpt : (fun ω ↦ (z - η • gradient L (z + ξ n ω)) -
        (z - η • gradient (modifiedLoss L σ) z)) =
        fun ω ↦ (-η) • antiPgdNoiseTerm L z (ξ n ω) +
          (-η) • antiPgdTaylorRemainder L σ z (ξ n ω) := funext fun ω ↦ by
      rw [gradient_add_eq_modified_add_noise_add_remainder L σ z (ξ n ω)]; module
    have hB_smul : Integrable (fun ω ↦ (-η) • antiPgdNoiseTerm L z (ξ n ω)) μ := hB_int.smul (-η)
    have hR_smul : Integrable (fun ω ↦ (-η) • antiPgdTaylorRemainder L σ z (ξ n ω)) μ :=
      hR_int.smul (-η)
    rw [hpt, integral_add hB_smul hR_smul, integral_smul, integral_smul,
      integral_antiPgdNoiseTerm_eq_zero hL_smooth hL_lipGrad hL_lip3 hξ z n, smul_zero, zero_add]
  rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_neg]
  have hR_norm : ‖∫ ω, antiPgdTaylorRemainder L σ z (ξ n ω) ∂μ‖ ≤
      (Real.sqrt d / 6) * (β : ℝ) * (Real.sqrt d * |σ|) ^ 3 :=
    (norm_integral_le_integral_norm _).trans <|
      (integral_mono_ae hR_int.norm
        (integrable_const ((Real.sqrt d / 6) * (β : ℝ) * (Real.sqrt d * |σ|) ^ 3)) <| by
        filter_upwards [ae_all_iff.mpr (fun j ↦ hξ.ae_coord_sq n j), hξ.ae_norm n] with ω hω hnorm
        rw [← hnorm]; exact norm_antiPgdTaylorRemainder_le hL_smooth hL_lip3 z (ξ n ω) hω).trans
        (by simp)
  have hmul := mul_le_mul_of_nonneg_left hR_norm (abs_nonneg η)
  linarith

/-- **Conditional mean and variance of PGD** (`appendix.tex:19-34`): for a fixed iterate `w`,
`𝔼[w - η ∇ L(w) + ξ_n] = w - η ∇ L(w)` and each coordinate has conditional variance `σ^2`. -/
theorem pgd_conditional_mean_and_variance {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (L : Euc d → ℝ) (η : ℝ) (w : Euc d) (n : ℕ) :
    (∫ ω, (w - η • gradient L w + ξ n ω) ∂μ = w - η • gradient L w) ∧
      ∀ i : Fin d,
        ∫ ω, ((w - η • gradient L w + ξ n ω) i - (w - η • gradient L w) i) ^ 2 ∂μ = σ ^ 2 := by
  have hξ_int : Integrable (ξ n) μ :=
    Integrable.of_bound (hξ.measurable_vec n).aestronglyMeasurable (Real.sqrt d * |σ|) <| by
      filter_upwards [hξ.ae_norm n] with ω hω; linarith
  have hξ_mean : ∫ ω, ξ n ω ∂μ = 0 := by
    ext i
    have hproj := (EuclideanSpace.proj i).integral_comp_comm hξ_int
    change (EuclideanSpace.proj i) (∫ ω, ξ n ω ∂μ) = 0
    rw [← hproj]; exact hξ.integral_coord_eq_zero n i
  refine ⟨?_, fun i ↦ by simpa using hξ.integral_coord_sq n i⟩
  rw [integral_add (integrable_const _) hξ_int, integral_const, hξ_mean]; simp

end

end Papers.arxiv_2202_02831
