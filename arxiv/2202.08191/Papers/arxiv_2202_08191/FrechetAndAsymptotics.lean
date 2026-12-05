module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Rahm, "Sampling The Lowest Eigenfunction
   to Recover the Potential in a One-Dimensional Schrödinger Equation", arXiv:2202.08191 (v1,
   2022-02-16), https://arxiv.org/abs/2202.08191. Original paper copyright (c) 2022 Rob Rahm,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (CC BY 4.0 Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2202_08191.BasisSelection
public import Papers.arxiv_2202_08191.SchrodingerIVP

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Pöschel–Trubowitz Fréchet Derivative and High-Energy Asymptotics

Formalizes the variation-of-parameters identity for `q ↦ y₂(x, λ, q)` on `L²([0, 1])`, the
Pöschel–Trubowitz Fréchet derivative kernel `K_p(t, x; λ)` and continuous linear differential
`schrodingerFrechetCLM`, the quadratic linearization remainder estimate, the free-potential kernel
`K₀(t, x; λ) = s_λ(t) s_λ(x - t)`, and the high-energy solution and Dirichlet eigenvalue
asymptotics with `ℓ²` remainder `α_k(q)` from Rob Rahm's inverse Sturm–Liouville sampling paper
(`arXiv:2202.08191v1`, 2022-02-16).

## Main declarations

* **Variation of parameters and uniform Lipschitz bound**:
  `Papers.arxiv_2202_08191.schrodingerY2_sub_eq_integral`,
  `Papers.arxiv_2202_08191.norm_schrodingerY2_sub_le`.
* **Pöschel–Trubowitz Fréchet derivative and linearization**:
  `Papers.arxiv_2202_08191.frechetKernel`, `Papers.arxiv_2202_08191.frechetKernel_def`,
  `Papers.arxiv_2202_08191.frechetKernel_apply`,
  `Papers.arxiv_2202_08191.frechetKernel_of_mem_Icc`,
  `Papers.arxiv_2202_08191.frechetKernel_of_notMem_Icc`,
  `Papers.arxiv_2202_08191.continuousOn_frechetKernel`,
  `Papers.arxiv_2202_08191.schrodingerFrechetCLM`,
  `Papers.arxiv_2202_08191.schrodingerFrechetCLM_def`,
  `Papers.arxiv_2202_08191.schrodingerFrechetCLM_apply_unit`,
  `Papers.arxiv_2202_08191.schrodingerFrechetCLM_apply`,
  `Papers.arxiv_2202_08191.exists_norm_schrodingerY2_sub_frechet_le_sq`,
  `Papers.arxiv_2202_08191.hasFDerivAt_schrodingerY2`,
  `Papers.arxiv_2202_08191.norm_schrodingerY2_sub_le_integral_add_sq`,
  `Papers.arxiv_2202_08191.frechetKernel_zero`.
* **High-energy solution and Dirichlet eigenvalue asymptotics**:
  `Papers.arxiv_2202_08191.schrodingerY2_sub_freeKernelSin_eq_integral`,
  `Papers.arxiv_2202_08191.abs_schrodingerY2_le_div_sqrt`,
  `Papers.arxiv_2202_08191.abs_schrodingerY2_sub_freeKernelSin_le`,
  `Papers.arxiv_2202_08191.abs_mu_mul_schrodingerY2_one_expansion_le`,
  `Papers.arxiv_2202_08191.abs_mu_mul_schrodingerY2_one_expansion`,
  `Papers.arxiv_2202_08191.continuous_schrodingerY2_lam`,
  `Papers.arxiv_2202_08191.exists_dirichletEigenvalue_near_sq_pi`,
  `Papers.arxiv_2202_08191.exists_dirichletEigenvalueSeq_asymptotic`,
  `Papers.arxiv_2202_08191.abs_cos_coeff_le_of_hasDerivAt`,
  `Papers.arxiv_2202_08191.tenth_eigenvalue_precision_lt`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2202.08191v1`, 2022-02-16):
* Section 1 (`lines 204–225`): Fréchet derivative `schrodingerFrechetCLM`, `frechetKernel`, and
  `hasFDerivAt_schrodingerY2`.
* Section 2 (`lines 295–317`): Dirichlet eigenvalue asymptotics
  `exists_dirichletEigenvalueSeq_asymptotic`, solution asymptotic
  `abs_schrodingerY2_sub_freeKernelSin_le`, `C¹` decay `abs_cos_coeff_le_of_hasDerivAt`, and
  `k = 10` precision estimate `tenth_eigenvalue_precision_lt`.
* Section 3.1 (, `lines 356–409`): `schrodingerFrechetCLM_apply`,
  `norm_schrodingerY2_sub_le_integral_add_sq`, and `frechetKernel_zero`.
* Section 3.2 (`lines 622–626`): quadratic linearization bound
  `norm_schrodingerY2_sub_le_integral_add_sq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2202_08191

/-! ### 1. Variation-of-Parameters Identity and Uniform Lipschitz Estimate -/

section VariationOfParameters

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma ae_uIoc_of_ae_unitIntervalMeasure {P : ℝ → Prop}
    (h : ∀ᵐ t ∂unitIntervalMeasure, P t) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 x → P t := by
  rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc] at h
  exact h.mono fun t ht hmem ↦ by
    rw [uIoc_of_le hx.1] at hmem
    exact ht ⟨hmem.1.le, hmem.2.trans hx.2⟩

private lemma ae_hasDerivAt_schrodingerSol (q : L2Unit 𝕜) (lam y₀ y₁ : 𝕜) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 1),
      HasDerivAt (schrodingerSol q lam y₀ y₁) (schrodingerSolDeriv q lam y₀ y₁ t) t :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := schrodingerSol q lam y₀ y₁) zero_le_one
    (continuousOn_schrodingerSolDeriv q lam y₀ y₁).integrableOn_Icc).mpr fun t ht ↦ by
      rw [schrodingerSol_zero]; exact schrodingerSol_eq_add_intervalIntegral q lam y₀ y₁ t ht).2

private lemma integrableOn_continuousOn_mul_fun {f : ℝ → 𝕜}
    (hf : ContinuousOn f (Set.Icc 0 1)) {g : ℝ → 𝕜} (hg : IntegrableOn g (Set.Icc 0 1)) :
    IntegrableOn (fun t ↦ f t * g t) (Set.Icc 0 1) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (hg.norm.const_mul (max M 0)).mono'
    ((hf.aestronglyMeasurable measurableSet_Icc).mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)

private lemma intervalIntegrable_of_integrableOn_sub_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IntegrableOn f (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable f volume 0 x :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
    (hf.mono_set (Set.Icc_subset_Icc_right hx.2))

private lemma integral_norm_sub_le (q p : L2Unit 𝕜) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, ‖q t - p t‖ ≤ ‖q - p‖ := by
  have hsub_ae : (fun t ↦ ‖q t - p t‖) =ᵐ[unitIntervalMeasure] fun t ↦ ‖(q - p) t‖ :=
    (MeasureTheory.Lp.coeFn_sub q p).symm.mono fun t ht ↦ by
      dsimp only; rw [← ht, Pi.sub_apply]
  have hcongr : ∫ t in (0 : ℝ)..x, ‖q t - p t‖ = ∫ t in (0 : ℝ)..x, ‖(q - p) t‖ :=
    intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_unitIntervalMeasure hsub_ae hx)
  have hmono : ∫ t in (0 : ℝ)..x, ‖(q - p) t‖ ≤ ∫ t in (0 : ℝ)..1, ‖(q - p) t‖ :=
    intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (intervalIntegrable_of_l2Unit (q - p)).norm
  rw [hcongr]
  exact hmono.trans (l2Unit_l1_norm_le (q - p))

private lemma continuousOn_wronskianKernel (p : L2Unit 𝕜) (lam : 𝕜) (x : ℝ) :
    ContinuousOn (fun t ↦ schrodingerY1 p lam t * schrodingerY2 p lam x -
      schrodingerY1 p lam x * schrodingerY2 p lam t) (Set.Icc 0 1) :=
  ((continuousOn_schrodingerSol p lam 1 0).mul continuousOn_const).sub
    (continuousOn_const.mul (continuousOn_schrodingerSol p lam 0 1))

private lemma norm_wronskianKernel_le (p : L2Unit 𝕜) (lam : 𝕜)
    {t x : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖schrodingerY1 p lam t * schrodingerY2 p lam x -
        schrodingerY1 p lam x * schrodingerY2 p lam t‖ ≤
      2 * Real.exp (2 * (1 + ‖p‖ + ‖lam‖)) := by
  let A : ℝ := 1 + ‖p‖ + ‖lam‖
  have hy1t := norm_schrodingerY1_le p lam ht
  have hy1x := norm_schrodingerY1_le p lam hx
  have hy2t := norm_schrodingerY2_le p lam ht
  have hy2x := norm_schrodingerY2_le p lam hx
  calc ‖schrodingerY1 p lam t * schrodingerY2 p lam x -
          schrodingerY1 p lam x * schrodingerY2 p lam t‖
    _ ≤ ‖schrodingerY1 p lam t * schrodingerY2 p lam x‖ +
          ‖schrodingerY1 p lam x * schrodingerY2 p lam t‖ := norm_sub_le _ _
    _ = ‖schrodingerY1 p lam t‖ * ‖schrodingerY2 p lam x‖ +
          ‖schrodingerY1 p lam x‖ * ‖schrodingerY2 p lam t‖ := by simp only [norm_mul]
    _ ≤ Real.exp A * Real.exp A + Real.exp A * Real.exp A := by gcongr
    _ = 2 * Real.exp (2 * A) := by rw [← two_mul, ← Real.exp_add, ← two_mul]

/-- **Exact variation-of-parameters identity** comparing `schrodingerY2 q lam` and
`schrodingerY2 p lam` on `[0, 1]`. -/
theorem schrodingerY2_sub_eq_integral (q p : L2Unit 𝕜) (lam : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerY2 q lam x - schrodingerY2 p lam x =
      ∫ t in (0 : ℝ)..x,
        (schrodingerY1 p lam t * schrodingerY2 p lam x -
          schrodingerY1 p lam x * schrodingerY2 p lam t) *
          schrodingerY2 q lam t * (q t - p t) := by
  let y1 := schrodingerY1 p lam
  let y1' := schrodingerY1Deriv p lam
  let y2 := schrodingerY2 p lam
  let y2' := schrodingerY2Deriv p lam
  let z := schrodingerY2 q lam
  let z' := schrodingerY2Deriv q lam
  let w : ℝ → 𝕜 := fun t ↦ z t - y2 t
  let w' : ℝ → 𝕜 := fun t ↦ z' t - y2' t
  let H : ℝ → 𝕜 := fun t ↦
    y2 x * (y1 t * w' t - y1' t * w t) - y1 x * (y2 t * w' t - y2' t * w t)
  have hw_ac : AbsolutelyContinuousOnInterval w 0 1 :=
    (absolutelyContinuousOnInterval_schrodingerSol q lam 0 1).sub
      (absolutelyContinuousOnInterval_schrodingerSol p lam 0 1)
  have hw'_ac : AbsolutelyContinuousOnInterval w' 0 1 :=
    (absolutelyContinuousOnInterval_schrodingerSolDeriv q lam 0 1).sub
      (absolutelyContinuousOnInterval_schrodingerSolDeriv p lam 0 1)
  have hH_ac : AbsolutelyContinuousOnInterval H 0 1 :=
    ((((absolutelyContinuousOnInterval_schrodingerSol p lam 1 0).smul hw'_ac).sub
      ((absolutelyContinuousOnInterval_schrodingerSolDeriv p lam 1 0).smul hw_ac)).const_smul
        (y2 x)).sub
      ((((absolutelyContinuousOnInterval_schrodingerSol p lam 0 1).smul hw'_ac).sub
        ((absolutelyContinuousOnInterval_schrodingerSolDeriv p lam 0 1).smul hw_ac)).const_smul
          (y1 x))
  let g : ℝ → 𝕜 := fun t ↦ (y1 t * y2 x - y1 x * y2 t) * z t * (q t - p t)
  have hg_cont : ContinuousOn (fun t ↦ (y1 t * y2 x - y1 x * y2 t) * z t) (Set.Icc 0 1) :=
    (continuousOn_wronskianKernel p lam x).mul (continuousOn_schrodingerSol q lam 0 1)
  have hg_int : IntegrableOn g (Set.Icc 0 1) :=
    integrableOn_continuousOn_mul_fun hg_cont ((integrableOn_l2Unit q).sub (integrableOn_l2Unit p))
  have hy1'_ae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 1),
      HasDerivAt y1' ((p t - lam) * y1 t) t := by
    simpa only [unitIntervalMeasure_def, y1, y1', schrodingerY1_def, schrodingerY1Deriv_def] using
      ae_hasDerivAt_schrodingerSolDeriv p lam 1 0
  have hy2'_ae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 1),
      HasDerivAt y2' ((p t - lam) * y2 t) t := by
    simpa only [unitIntervalMeasure_def, y2, y2', schrodingerY2_def, schrodingerY2Deriv_def] using
      ae_hasDerivAt_schrodingerSolDeriv p lam 0 1
  have hz'_ae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 1),
      HasDerivAt z' ((q t - lam) * z t) t := by
    simpa only [unitIntervalMeasure_def, z, z', schrodingerY2_def, schrodingerY2Deriv_def] using
      ae_hasDerivAt_schrodingerSolDeriv q lam 0 1
  have hH_ae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 1), HasDerivAt H (g t) t := by
    filter_upwards [ae_hasDerivAt_schrodingerSol p lam 1 0,
      ae_hasDerivAt_schrodingerSol p lam 0 1, ae_hasDerivAt_schrodingerSol q lam 0 1,
      hy1'_ae, hy2'_ae, hz'_ae] with t hy1 hy2 hz hy1' hy2' hz'
    have hw : HasDerivAt w (w' t) t := hz.sub hy2
    have hw' : HasDerivAt w' ((q t - lam) * z t - (p t - lam) * y2 t) t := hz'.sub hy2'
    have hterm1 : HasDerivAt (fun s ↦ y1 s * w' s - y1' s * w s)
        (y1' t * w' t + y1 t * ((q t - lam) * z t - (p t - lam) * y2 t) -
          (((p t - lam) * y1 t) * w t + y1' t * w' t)) t :=
      (hy1.mul hw').sub (hy1'.mul hw)
    have hterm2 : HasDerivAt (fun s ↦ y2 s * w' s - y2' s * w s)
        (y2' t * w' t + y2 t * ((q t - lam) * z t - (p t - lam) * y2 t) -
          (((p t - lam) * y2 t) * w t + y2' t * w' t)) t :=
      (hy2.mul hw').sub (hy2'.mul hw)
    exact ((hterm1.const_mul (y2 x)).sub (hterm2.const_mul (y1 x))).congr_deriv
      (by dsimp only [g, w, w']; ring)
  have heq := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := H) zero_le_one hg_int).mp ⟨hH_ac, hH_ae⟩) x hx
  have hH0 : H 0 = 0 := by
    simp [H, w, w', z, z', y2, y2', schrodingerY2_zero, schrodingerY2Deriv_zero]
  have hHx : H x = z x - y2 x := by
    have hwr := wronskian_schrodingerY1_schrodingerY2 p lam hx
    have hfact : H x = (y1 x * y2' x - y1' x * y2 x) * (z x - y2 x) := by
      dsimp only [H, w, w', y1, y1', y2, y2', z, z']; ring
    rw [hfact, hwr, one_mul]
  rw [hHx, hH0, zero_add] at heq
  exact heq

/-- **Uniform Lipschitz difference bound** on `[0, 1]` in the unit ball `‖q - p‖ ≤ 1`. -/
theorem norm_schrodingerY2_sub_le (q p : L2Unit 𝕜) (lam : 𝕜) (hqp : ‖q - p‖ ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖schrodingerY2 q lam x - schrodingerY2 p lam x‖ ≤
      2 * Real.exp (4 + 3 * ‖p‖ + 3 * ‖lam‖) * ‖q - p‖ := by
  rw [schrodingerY2_sub_eq_integral q p lam hx]
  let A : ℝ := 1 + ‖p‖ + ‖lam‖
  let K : ℝ → 𝕜 := fun t ↦ schrodingerY1 p lam t * schrodingerY2 p lam x -
    schrodingerY1 p lam x * schrodingerY2 p lam t
  have hq_norm : ‖q‖ ≤ ‖p‖ + 1 := by
    calc ‖q‖ = ‖(q - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖q - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ ‖p‖ + 1 := by linarith
  have hC_int : IntegrableOn (fun t ↦ (2 * Real.exp (4 + 3 * ‖p‖ + 3 * ‖lam‖)) * ‖q t - p t‖)
      (Set.Icc 0 1) :=
    ((integrableOn_l2Unit q).sub (integrableOn_l2Unit p)).norm.const_mul _
  have hg_int : IntegrableOn (fun t ↦ K t * schrodingerY2 q lam t * (q t - p t)) (Set.Icc 0 1) :=
    integrableOn_continuousOn_mul_fun
      ((continuousOn_wronskianKernel p lam x).mul (continuousOn_schrodingerSol q lam 0 1))
      ((integrableOn_l2Unit q).sub (integrableOn_l2Unit p))
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖K t * schrodingerY2 q lam t * (q t - p t)‖ ≤
        2 * Real.exp (4 + 3 * ‖p‖ + 3 * ‖lam‖) * ‖q t - p t‖ := fun t ht ↦ by
    have hz : ‖schrodingerY2 q lam t‖ ≤ Real.exp (2 + ‖p‖ + ‖lam‖) :=
      (norm_schrodingerY2_le q lam ht).trans (Real.exp_le_exp.mpr (by linarith [hq_norm]))
    have hexp_eq : 2 * Real.exp (2 * A) * Real.exp (2 + ‖p‖ + ‖lam‖) =
        2 * Real.exp (4 + 3 * ‖p‖ + 3 * ‖lam‖) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [A]; ring
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (mul_le_mul (norm_wronskianKernel_le p lam ht hx) hz (norm_nonneg _)
      (by positivity)).trans_eq hexp_eq
  calc ‖∫ t in (0 : ℝ)..x, K t * schrodingerY2 q lam t * (q t - p t)‖
    _ ≤ ∫ t in (0 : ℝ)..x, ‖K t * schrodingerY2 q lam t * (q t - p t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
    _ ≤ ∫ t in (0 : ℝ)..x, 2 * Real.exp (4 + 3 * ‖p‖ + 3 * ‖lam‖) * ‖q t - p t‖ :=
        intervalIntegral.integral_mono_on hx.1
          (intervalIntegrable_of_integrableOn_sub_Icc hg_int hx).norm
          (intervalIntegrable_of_integrableOn_sub_Icc hC_int hx)
          (fun t ht ↦ hpt t ⟨ht.1, ht.2.trans hx.2⟩)
    _ = 2 * Real.exp (4 + 3 * ‖p‖ + 3 * ‖lam‖) * ∫ t in (0 : ℝ)..x, ‖q t - p t‖ :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ 2 * Real.exp (4 + 3 * ‖p‖ + 3 * ‖lam‖) * ‖q - p‖ :=
        mul_le_mul_of_nonneg_left (integral_norm_sub_le q p hx) (by positivity)

end VariationOfParameters

/-! ### 2. Pöschel–Trubowitz Fréchet Derivative and Linearization Estimate -/

section FrechetDerivative

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Pöschel–Trubowitz Fréchet derivative kernel
`K_p(t, x; λ) = y₂(t) (y₁(t) y₂(x) - y₁(x) y₂(t)) 1_{[0, x]}(t)`. -/
noncomputable def frechetKernel (p : L2Unit 𝕜) (lam : 𝕜) (t x : ℝ) : 𝕜 :=
  Set.indicator (Set.Icc 0 x)
    (fun s ↦ schrodingerY2 p lam s *
      (schrodingerY1 p lam s * schrodingerY2 p lam x -
        schrodingerY1 p lam x * schrodingerY2 p lam s)) t

/-- Definitional formula for `frechetKernel`. -/
theorem frechetKernel_def (p : L2Unit 𝕜) (lam : 𝕜) (t x : ℝ) :
    frechetKernel p lam t x =
      Set.indicator (Set.Icc 0 x)
        (fun s ↦ schrodingerY2 p lam s *
          (schrodingerY1 p lam s * schrodingerY2 p lam x -
            schrodingerY1 p lam x * schrodingerY2 p lam s)) t := rfl

@[grind =]
theorem frechetKernel_apply (p : L2Unit 𝕜) (lam : 𝕜) (t x : ℝ) :
    frechetKernel p lam t x =
      Set.indicator (Set.Icc 0 x)
        (fun s ↦ schrodingerY2 p lam s *
          (schrodingerY1 p lam s * schrodingerY2 p lam x -
            schrodingerY1 p lam x * schrodingerY2 p lam s)) t := rfl

@[simp, grind =]
theorem frechetKernel_of_mem_Icc (p : L2Unit 𝕜) (lam : 𝕜) {t x : ℝ}
    (ht : t ∈ Set.Icc 0 x) :
    frechetKernel p lam t x =
      schrodingerY2 p lam t *
        (schrodingerY1 p lam t * schrodingerY2 p lam x -
          schrodingerY1 p lam x * schrodingerY2 p lam t) :=
  Set.indicator_of_mem ht _

@[simp, grind =]
theorem frechetKernel_of_notMem_Icc (p : L2Unit 𝕜) (lam : 𝕜) {t x : ℝ}
    (ht : t ∉ Set.Icc 0 x) :
    frechetKernel p lam t x = 0 :=
  Set.indicator_of_notMem ht _

/-- For `x ∈ [0, 1]`, `t ↦ frechetKernel p lam t x` is continuous on `[0, 1]` (since the interior
factor vanishes at `t = x`). -/
theorem continuousOn_frechetKernel (p : L2Unit 𝕜) (lam : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun t ↦ frechetKernel p lam t x) (Set.Icc 0 1) := by
  let g : ℝ → 𝕜 := fun t ↦ schrodingerY2 p lam t *
    (schrodingerY1 p lam t * schrodingerY2 p lam x -
      schrodingerY1 p lam x * schrodingerY2 p lam t)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuousOn_schrodingerSol p lam 0 1).mul (continuousOn_wronskianKernel p lam x)
  have h1 : ContinuousOn (fun t ↦ frechetKernel p lam t x) (Set.Icc 0 x) :=
    (hg_cont.mono (Set.Icc_subset_Icc_right hx.2)).congr
      (fun t ht ↦ frechetKernel_of_mem_Icc p lam ht)
  have h2 : ContinuousOn (fun t ↦ frechetKernel p lam t x) (Set.Icc x 1) := by
    refine (continuousOn_const (c := (0 : 𝕜))).congr fun t ht ↦ ?_
    rcases ht.1.eq_or_lt with rfl | hlt
    · rw [frechetKernel_of_mem_Icc p lam ⟨hx.1, le_rfl⟩]; ring
    · exact frechetKernel_of_notMem_Icc p lam (fun hmem ↦ hlt.not_ge hmem.2)
  refine (h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).mono fun t ht ↦ ?_
  rcases le_total t x with hle | hle
  · exact Or.inl ⟨ht.1, hle⟩
  · exact Or.inr ⟨hle, ht.2⟩

private lemma frechetKernel_norm_bound (p : L2Unit 𝕜) (lam : 𝕜) (x : ℝ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖frechetKernel p lam t x‖ ≤
        (‖schrodingerY2 p lam x‖ + ‖schrodingerY1 p lam x‖) *
          Real.exp (2 * (1 + ‖p‖ + ‖lam‖)) := by
  intro t ht
  by_cases htx : t ∈ Set.Icc 0 x
  · rw [frechetKernel_of_mem_Icc p lam htx, norm_mul]
    have hy2 := norm_schrodingerY2_le p lam ht
    let A := 1 + ‖p‖ + ‖lam‖
    calc ‖schrodingerY2 p lam t‖ *
          ‖schrodingerY1 p lam t * schrodingerY2 p lam x -
            schrodingerY1 p lam x * schrodingerY2 p lam t‖
      _ ≤ ‖schrodingerY2 p lam t‖ *
            (‖schrodingerY1 p lam t‖ * ‖schrodingerY2 p lam x‖ +
              ‖schrodingerY1 p lam x‖ * ‖schrodingerY2 p lam t‖) := by
          gcongr; exact (norm_sub_le _ _).trans (by simp only [norm_mul, le_rfl])
      _ ≤ Real.exp A * (Real.exp A * ‖schrodingerY2 p lam x‖ +
            ‖schrodingerY1 p lam x‖ * Real.exp A) := by
          gcongr; exact norm_schrodingerY1_le p lam ht
      _ = (‖schrodingerY2 p lam x‖ + ‖schrodingerY1 p lam x‖) * Real.exp (2 * A) := by
          rw [show Real.exp (2 * A) = Real.exp A * Real.exp A by rw [← Real.exp_add, ← two_mul]]
          ring
  · rw [frechetKernel_of_notMem_Icc p lam htx, norm_zero]; positivity

private lemma intervalIntegrable_frechetKernel_mul (p : L2Unit 𝕜) (lam : 𝕜) (x : ℝ)
    (v : L2Unit 𝕜) :
    IntervalIntegrable (fun t ↦ frechetKernel p lam t x * v t) volume 0 1 := by
  let g : ℝ → 𝕜 := fun t ↦ schrodingerY2 p lam t *
    (schrodingerY1 p lam t * schrodingerY2 p lam x -
      schrodingerY1 p lam x * schrodingerY2 p lam t)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuousOn_schrodingerSol p lam 0 1).mul (continuousOn_wronskianKernel p lam x)
  have hk_meas : AEStronglyMeasurable (fun t ↦ frechetKernel p lam t x)
      (volume.restrict (Set.Icc 0 1)) := by
    have heq : (fun t ↦ frechetKernel p lam t x) = Set.indicator (Set.Icc 0 x) g := rfl
    rw [heq]
    exact (hg_cont.aestronglyMeasurable measurableSet_Icc).indicator measurableSet_Icc
  let M := (‖schrodingerY2 p lam x‖ + ‖schrodingerY1 p lam x‖) * Real.exp (2 * (1 + ‖p‖ + ‖lam‖))
  have hint : IntegrableOn (fun t ↦ frechetKernel p lam t x * v t) (Set.Icc 0 1) := by
    refine ((integrableOn_l2Unit v).norm.const_mul M).mono'
      (hk_meas.mul (integrableOn_l2Unit v).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (frechetKernel_norm_bound p lam x t ht) (norm_nonneg _)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hint

/-- Pöschel–Trubowitz Fréchet derivative of `q ↦ schrodingerY2 q lam x` at `p : L2Unit 𝕜`. -/
noncomputable def schrodingerFrechetCLM (p : L2Unit 𝕜) (lam : 𝕜) (x : ℝ) : L2Unit 𝕜 →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ t in (0 : ℝ)..1, frechetKernel p lam t x * v t
      map_add' := fun u v ↦ by
        have hadd_ae : (fun t ↦ frechetKernel p lam t x * (u + v) t) =ᵐ[unitIntervalMeasure]
            fun t ↦ frechetKernel p lam t x * u t + frechetKernel p lam t x * v t :=
          (MeasureTheory.Lp.coeFn_add u v).mono fun t ht ↦ by
            dsimp only; rw [ht, Pi.add_apply, mul_add]
        rw [intervalIntegral.integral_congr_ae
          (ae_uIoc_of_ae_unitIntervalMeasure hadd_ae (right_mem_Icc.mpr zero_le_one)),
          intervalIntegral.integral_add (intervalIntegrable_frechetKernel_mul p lam x u)
            (intervalIntegrable_frechetKernel_mul p lam x v)]
      map_smul' := fun c v ↦ by
        have hsmul_ae : (fun t ↦ frechetKernel p lam t x * (c • v) t) =ᵐ[unitIntervalMeasure]
            fun t ↦ c * (frechetKernel p lam t x * v t) :=
          (MeasureTheory.Lp.coeFn_smul c v).mono fun t ht ↦ by
            dsimp only; rw [ht, Pi.smul_apply, smul_eq_mul, mul_left_comm]
        rw [intervalIntegral.integral_congr_ae
          (ae_uIoc_of_ae_unitIntervalMeasure hsmul_ae (right_mem_Icc.mpr zero_le_one)),
          intervalIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    ((‖schrodingerY2 p lam x‖ + ‖schrodingerY1 p lam x‖) * Real.exp (2 * (1 + ‖p‖ + ‖lam‖)))
    (fun v ↦ by
      let M := (‖schrodingerY2 p lam x‖ + ‖schrodingerY1 p lam x‖) *
        Real.exp (2 * (1 + ‖p‖ + ‖lam‖))
      have hint_v := intervalIntegrable_frechetKernel_mul p lam x v
      have hint_M : IntervalIntegrable (fun t ↦ M * ‖v t‖) volume 0 1 :=
        (intervalIntegrable_of_l2Unit v).norm.const_mul M
      calc ‖∫ t in (0 : ℝ)..1, frechetKernel p lam t x * v t‖
        _ ≤ ∫ t in (0 : ℝ)..1, ‖frechetKernel p lam t x * v t‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ t in (0 : ℝ)..1, M * ‖v t‖ :=
            intervalIntegral.integral_mono_on zero_le_one hint_v.norm hint_M fun t ht ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (frechetKernel_norm_bound p lam x t ht)
                (norm_nonneg _)
        _ = M * ∫ t in (0 : ℝ)..1, ‖v t‖ := intervalIntegral.integral_const_mul _ _
        _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_left (l2Unit_l1_norm_le v) (by positivity))

/-- Definitional unfolding of the underlying map of `schrodingerFrechetCLM`. -/
theorem schrodingerFrechetCLM_def (p : L2Unit 𝕜) (lam : 𝕜) (x : ℝ) :
    ⇑(schrodingerFrechetCLM p lam x) =
      fun v ↦ ∫ t in (0 : ℝ)..1, frechetKernel p lam t x * v t := rfl

/-- Full `[0, 1]` integral evaluation of `schrodingerFrechetCLM p lam x v`. -/
@[simp, grind =]
theorem schrodingerFrechetCLM_apply_unit (p : L2Unit 𝕜) (lam : 𝕜) (x : ℝ) (v : L2Unit 𝕜) :
    schrodingerFrechetCLM p lam x v = ∫ t in (0 : ℝ)..1, frechetKernel p lam t x * v t := rfl

/-- `[0, x]` integral evaluation of `schrodingerFrechetCLM p lam x v` for `x ∈ [0, 1]`. -/
theorem schrodingerFrechetCLM_apply (p : L2Unit 𝕜) (lam : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (v : L2Unit 𝕜) :
    schrodingerFrechetCLM p lam x v =
      ∫ t in (0 : ℝ)..x,
        schrodingerY2 p lam t *
          (schrodingerY1 p lam t * schrodingerY2 p lam x -
            schrodingerY1 p lam x * schrodingerY2 p lam t) * v t := by
  rw [schrodingerFrechetCLM_apply_unit]
  have hint := intervalIntegrable_frechetKernel_mul p lam x v
  have h1 : IntervalIntegrable (fun t ↦ frechetKernel p lam t x * v t) volume 0 x :=
    hint.mono_set <| by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hx.1]
      exact Set.Icc_subset_Icc_right hx.2
  have h2 : IntervalIntegrable (fun t ↦ frechetKernel p lam t x * v t) volume x 1 :=
    hint.mono_set <| by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hx.2]
      exact Set.Icc_subset_Icc_left hx.1
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hzero : ∫ t in x..1, frechetKernel p lam t x * v t = 0 := by
    rw [← intervalIntegral.integral_zero (a := x) (b := 1)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le hx.2] at ht
    rw [frechetKernel_of_notMem_Icc p lam (fun hmem ↦ ht.1.not_ge hmem.2), zero_mul]
  rw [hzero, add_zero]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hx.1] at ht
  rw [frechetKernel_of_mem_Icc p lam ht]

/-- **Uniform quadratic linearization remainder bound** on `[0, 1]`: for `‖q - p‖ ≤ 1` and
`x ∈ [0, 1]`, `‖y₂(x, λ, q) - y₂(x, λ, p) - T_p'(q - p)‖ ≤ C ‖q - p‖²`. -/
theorem exists_norm_schrodingerY2_sub_frechet_le_sq (p : L2Unit 𝕜) (lam : 𝕜) :
    ∃ C ≥ 0, ∀ q : L2Unit 𝕜, ‖q - p‖ ≤ 1 → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖schrodingerY2 q lam x - schrodingerY2 p lam x - schrodingerFrechetCLM p lam x (q - p)‖ ≤
        C * ‖q - p‖ ^ 2 := by
  let C₁ : ℝ := 2 * Real.exp (4 + 3 * ‖p‖ + 3 * ‖lam‖)
  let C : ℝ := 2 * Real.exp (2 * (1 + ‖p‖ + ‖lam‖)) * C₁
  refine ⟨C, by positivity, fun q hqp x hx ↦ ?_⟩
  have hsub := schrodingerY2_sub_eq_integral q p lam hx
  let K : ℝ → 𝕜 := fun t ↦ schrodingerY1 p lam t * schrodingerY2 p lam x -
    schrodingerY1 p lam x * schrodingerY2 p lam t
  have hlin_eq : schrodingerFrechetCLM p lam x (q - p) =
      ∫ t in (0 : ℝ)..x, K t * schrodingerY2 p lam t * (q t - p t) := by
    rw [schrodingerFrechetCLM_apply p lam hx (q - p)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_uIoc_of_ae_unitIntervalMeasure (MeasureTheory.Lp.coeFn_sub q p) hx] with t
      ht hmem
    rw [ht hmem, Pi.sub_apply]; dsimp only [K]; ring
  have hqp_int := (integrableOn_l2Unit q).sub (integrableOn_l2Unit p)
  have hint_fn (z : L2Unit 𝕜) :
      IntervalIntegrable (fun t ↦ K t * schrodingerY2 z lam t * (q t - p t)) volume 0 x :=
    intervalIntegrable_of_integrableOn_sub_Icc
      (integrableOn_continuousOn_mul_fun
        ((continuousOn_wronskianKernel p lam x).mul (continuousOn_schrodingerSol z lam 0 1))
        hqp_int) hx
  have hdiff_eq :
      schrodingerY2 q lam x - schrodingerY2 p lam x - schrodingerFrechetCLM p lam x (q - p) =
        ∫ t in (0 : ℝ)..x, K t * (schrodingerY2 q lam t - schrodingerY2 p lam t) * (q t - p t) := by
    rw [hsub, hlin_eq, ← intervalIntegral.integral_sub (hint_fn q) (hint_fn p)]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [K]; ring
  rw [hdiff_eq]
  have hint_diff : IntervalIntegrable (fun t ↦
      K t * (schrodingerY2 q lam t - schrodingerY2 p lam t) * (q t - p t)) volume 0 x :=
    intervalIntegrable_of_integrableOn_sub_Icc
      (integrableOn_continuousOn_mul_fun
        ((continuousOn_wronskianKernel p lam x).mul
          ((continuousOn_schrodingerSol q lam 0 1).sub (continuousOn_schrodingerSol p lam 0 1)))
        hqp_int) hx
  have hint_bnd : IntervalIntegrable (fun t ↦ (C * ‖q - p‖) * ‖q t - p t‖) volume 0 x :=
    intervalIntegrable_of_integrableOn_sub_Icc (hqp_int.norm.const_mul _) hx
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) x,
      ‖K t * (schrodingerY2 q lam t - schrodingerY2 p lam t) * (q t - p t)‖ ≤
        (C * ‖q - p‖) * ‖q t - p t‖ := fun t ht ↦ by
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (mul_le_mul (norm_wronskianKernel_le p lam ht01 hx)
      (norm_schrodingerY2_sub_le q p lam hqp ht01) (norm_nonneg _) (by positivity)).trans_eq
      (by dsimp only [C]; ring)
  calc ‖∫ t in (0 : ℝ)..x, K t * (schrodingerY2 q lam t - schrodingerY2 p lam t) * (q t - p t)‖
    _ ≤ ∫ t in (0 : ℝ)..x, ‖K t * (schrodingerY2 q lam t - schrodingerY2 p lam t) * (q t - p t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
    _ ≤ ∫ t in (0 : ℝ)..x, (C * ‖q - p‖) * ‖q t - p t‖ :=
        intervalIntegral.integral_mono_on hx.1 hint_diff.norm hint_bnd hpt
    _ = (C * ‖q - p‖) * ∫ t in (0 : ℝ)..x, ‖q t - p t‖ := intervalIntegral.integral_const_mul _ _
    _ ≤ (C * ‖q - p‖) * ‖q - p‖ :=
        mul_le_mul_of_nonneg_left (integral_norm_sub_le q p hx) (by positivity)
    _ = C * ‖q - p‖ ^ 2 := by ring

/-- **Pöschel–Trubowitz Fréchet differentiability** of `q ↦ schrodingerY2 q lam x` on `L2Unit 𝕜`
at every `p` and `x ∈ [0, 1]`. -/
theorem hasFDerivAt_schrodingerY2 (p : L2Unit 𝕜) (lam : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasFDerivAt (fun q ↦ schrodingerY2 q lam x) (schrodingerFrechetCLM p lam x) p := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_schrodingerY2_sub_frechet_le_sq p lam
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let δ := min 1 (c / (C + 1))
  have hδ : 0 < δ := lt_min one_pos (div_pos hc (by linarith))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun q hq ↦ ?_⟩
  rw [dist_eq_norm] at hq
  have h1 : ‖q - p‖ ≤ 1 := hq.le.trans (min_le_left _ _)
  have h2 : C * ‖q - p‖ ≤ c := by
    have hq_le : ‖q - p‖ ≤ c / (C + 1) := hq.le.trans (min_le_right _ _)
    calc C * ‖q - p‖ ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left hq_le hC0
      _ ≤ (C + 1) * (c / (C + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = c := mul_div_cancel₀ c (by linarith)
  calc ‖schrodingerY2 q lam x - schrodingerY2 p lam x - schrodingerFrechetCLM p lam x (q - p)‖
    _ ≤ C * ‖q - p‖ ^ 2 := hC q h1 x hx
    _ = (C * ‖q - p‖) * ‖q - p‖ := by ring
    _ ≤ c * ‖q - p‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- **Quadratic linearization error estimate** on `[0, 1]`:
`‖y₂(x, λ, q) - y₂(x, λ, p)‖ ≤ ∫₀ˣ ‖K_p(t, x; λ) (q(t) - p(t))‖ dt + C ‖q - p‖²`. -/
theorem norm_schrodingerY2_sub_le_integral_add_sq (p : L2Unit 𝕜) (lam : 𝕜) :
    ∃ C ≥ 0, ∀ q : L2Unit 𝕜, ‖q - p‖ ≤ 1 → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖schrodingerY2 q lam x - schrodingerY2 p lam x‖ ≤
        (∫ t in (0 : ℝ)..x, ‖frechetKernel p lam t x * (q t - p t)‖) + C * ‖q - p‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_schrodingerY2_sub_frechet_le_sq p lam
  refine ⟨C, hC0, fun q hqp x hx ↦ ?_⟩
  have hclm_eq : schrodingerFrechetCLM p lam x (q - p) =
      ∫ t in (0 : ℝ)..x, frechetKernel p lam t x * (q t - p t) := by
    rw [schrodingerFrechetCLM_apply p lam hx (q - p)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_uIoc_of_ae_unitIntervalMeasure (MeasureTheory.Lp.coeFn_sub q p) hx] with t
      ht hmem
    have ht_mem := hmem
    rw [Set.uIoc_of_le hx.1] at ht_mem
    rw [frechetKernel_of_mem_Icc p lam ⟨ht_mem.1.le, ht_mem.2⟩, ht hmem, Pi.sub_apply]
  have hlin_le : ‖schrodingerFrechetCLM p lam x (q - p)‖ ≤
      ∫ t in (0 : ℝ)..x, ‖frechetKernel p lam t x * (q t - p t)‖ := by
    rw [hclm_eq]
    exact intervalIntegral.norm_integral_le_integral_norm hx.1
  calc ‖schrodingerY2 q lam x - schrodingerY2 p lam x‖
    _ = ‖schrodingerFrechetCLM p lam x (q - p) +
          (schrodingerY2 q lam x - schrodingerY2 p lam x -
            schrodingerFrechetCLM p lam x (q - p))‖ := by congr 1; abel
    _ ≤ ‖schrodingerFrechetCLM p lam x (q - p)‖ +
          ‖schrodingerY2 q lam x - schrodingerY2 p lam x -
            schrodingerFrechetCLM p lam x (q - p)‖ := norm_add_le _ _
    _ ≤ (∫ t in (0 : ℝ)..x, ‖frechetKernel p lam t x * (q t - p t)‖) + C * ‖q - p‖ ^ 2 :=
        add_le_add hlin_le (hC q hqp x hx)

/-- **Free-potential Fréchet kernel**: at `p = 0` and `0 < lam`,
`K₀(t, x; λ) = s_λ(t) s_λ(x - t)` for `0 ≤ t ≤ x ≤ 1`. -/
theorem frechetKernel_zero {lam : ℝ} (hlam : 0 < lam) {t x : ℝ}
    (ht0 : 0 ≤ t) (htx : t ≤ x) (hx1 : x ≤ 1) :
    frechetKernel (0 : L2Unit ℝ) lam t x = freeKernelSin lam t * freeKernelSin lam (x - t) := by
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, htx.trans hx1⟩
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.trans htx, hx1⟩
  rw [frechetKernel_of_mem_Icc (0 : L2Unit ℝ) lam ⟨ht0, htx⟩,
    schrodingerY1_zero_of_pos hlam ht, schrodingerY1_zero_of_pos hlam hx,
    schrodingerY2_zero_of_pos hlam ht, schrodingerY2_zero_of_pos hlam hx,
    freeKernelSin_apply, freeKernelSin_apply, freeKernelSin_apply]
  have hsin : Real.cos (Real.sqrt lam * t) * Real.sin (Real.sqrt lam * x) -
      Real.cos (Real.sqrt lam * x) * Real.sin (Real.sqrt lam * t) =
      Real.sin (Real.sqrt lam * (x - t)) := by
    rw [mul_sub, Real.sin_sub]; ring
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, hsin]

end FrechetDerivative

/-! ### 3. High-Energy `y₂` and Dirichlet Eigenvalue Asymptotics -/

section HighEnergyAsymptotics

private lemma continuous_freeKernelSin (lam : ℝ) : Continuous (freeKernelSin lam) := by
  rw [show freeKernelSin lam = fun x ↦ Real.sin (Real.sqrt lam * x) / Real.sqrt lam from
    funext (freeKernelSin_def lam)]
  fun_prop

private lemma abs_freeKernelSin_le (lam u : ℝ) (hlam : 0 < lam) :
    |freeKernelSin lam u| ≤ 1 / Real.sqrt lam := by
  rw [freeKernelSin_apply, abs_div, abs_of_pos (Real.sqrt_pos.mpr hlam)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)

/-- Variation-of-parameters integral equation around the free potential `p = 0` for `0 < lam`. -/
theorem schrodingerY2_sub_freeKernelSin_eq_integral (q : L2Unit ℝ) {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    schrodingerY2 q lam x - freeKernelSin lam x =
      ∫ t in (0 : ℝ)..x, freeKernelSin lam (x - t) * q t * schrodingerY2 q lam t := by
  have hsub := schrodingerY2_sub_eq_integral q (0 : L2Unit ℝ) lam hx
  rw [schrodingerY2_zero_of_pos hlam hx] at hsub
  rw [hsub]
  refine intervalIntegral.integral_congr_ae ?_
  have hz_ae : (⇑(0 : L2Unit ℝ) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] 0 :=
    MeasureTheory.Lp.coeFn_zero ℝ 2 unitIntervalMeasure
  filter_upwards [ae_uIoc_of_ae_unitIntervalMeasure hz_ae hx] with t ht hmem
  have ht_mem := hmem
  rw [Set.uIoc_of_le hx.1] at ht_mem
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_mem.1.le, ht_mem.2.trans hx.2⟩
  have hz0 : (0 : L2Unit ℝ) t = 0 := ht hmem
  rw [schrodingerY1_zero_of_pos hlam ht01, schrodingerY1_zero_of_pos hlam hx,
    schrodingerY2_zero_of_pos hlam ht01, freeKernelSin_apply, freeKernelSin_apply,
    freeKernelSin_apply, hz0, sub_zero]
  have hsin : Real.cos (Real.sqrt lam * t) * (Real.sin (Real.sqrt lam * x) / Real.sqrt lam) -
      Real.cos (Real.sqrt lam * x) * (Real.sin (Real.sqrt lam * t) / Real.sqrt lam) =
      Real.sin (Real.sqrt lam * (x - t)) / Real.sqrt lam := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, mul_sub, Real.sin_sub]; ring
  rw [hsin]; ring

private lemma integrableOn_freeKernelSin_mul_y2 (q : L2Unit ℝ) (lam x : ℝ) :
    IntegrableOn (fun s ↦ freeKernelSin lam (x - s) * q s * schrodingerY2 q lam s)
      (Set.Icc 0 1) := by
  have hcont : ContinuousOn (fun s ↦ freeKernelSin lam (x - s) * schrodingerY2 q lam s)
      (Set.Icc 0 1) :=
    ((continuous_freeKernelSin lam).comp (continuous_const.sub continuous_id)).continuousOn.mul
      (continuousOn_schrodingerSol q lam 0 1)
  exact (integrableOn_continuousOn_mul_fun hcont (integrableOn_l2Unit q)).congr_fun
    (fun _ _ ↦ by ring) measurableSet_Icc

/-- **High-energy Grönwall bound** for `y₂(x, λ, q)` on `[0, 1]` when `0 < λ`. -/
theorem abs_schrodingerY2_le_div_sqrt (q : L2Unit ℝ) {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |schrodingerY2 q lam x| ≤ Real.exp (‖q‖ / Real.sqrt lam) / Real.sqrt lam := by
  let u : ℝ → ℝ := fun t ↦ |schrodingerY2 q lam t|
  let k : ℝ → ℝ := fun t ↦ |q t| / Real.sqrt lam
  have hu_cont : ContinuousOn u (Set.Icc 0 1) := (continuousOn_schrodingerSol q lam 0 1).norm
  have hk_int : IntegrableOn k (Set.Icc 0 1) :=
    (integrableOn_l2Unit q).norm.div_const (Real.sqrt lam)
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      u t ≤ 1 / Real.sqrt lam + ∫ s in (0 : ℝ)..t, k s * u s := fun t ht ↦ by
    have hsub := schrodingerY2_sub_freeKernelSin_eq_integral q hlam ht
    have hku_int : IntegrableOn (fun s ↦ k s * u s) (Set.Icc 0 1) :=
      (integrableOn_continuousOn_mul_fun (hu_cont.div_const (Real.sqrt lam))
        (integrableOn_l2Unit q).norm).congr_fun
        (fun s _ ↦ by dsimp only [k]; rw [Real.norm_eq_abs]; ring) measurableSet_Icc
    calc u t = |freeKernelSin lam t +
            ∫ s in (0 : ℝ)..t, freeKernelSin lam (t - s) * q s * schrodingerY2 q lam s| := by
          dsimp only [u]; rw [← hsub, add_sub_cancel]
      _ ≤ 1 / Real.sqrt lam +
            ∫ s in (0 : ℝ)..t, |freeKernelSin lam (t - s) * q s * schrodingerY2 q lam s| :=
          (abs_add_le _ _).trans (add_le_add (abs_freeKernelSin_le lam t hlam)
            (intervalIntegral.abs_integral_le_integral_abs ht.1))
      _ ≤ 1 / Real.sqrt lam + ∫ s in (0 : ℝ)..t, k s * u s := by
          gcongr
          refine intervalIntegral.integral_mono_on ht.1
            (intervalIntegrable_of_integrableOn_sub_Icc
              (integrableOn_freeKernelSin_mul_y2 q lam t) ht).norm
            (intervalIntegrable_of_integrableOn_sub_Icc hku_int ht) fun s _ ↦ ?_
          rw [abs_mul, abs_mul]
          have hsin := abs_freeKernelSin_le lam (t - s) hlam
          calc |freeKernelSin lam (t - s)| * |q s| * |schrodingerY2 q lam s|
            _ ≤ (1 / Real.sqrt lam) * |q s| * u s := by gcongr
            _ = k s * u s := by dsimp only [k]; ring
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont hk_int
    (Eventually.of_forall fun _ ↦ by positivity) hle x hx
  have hK_le : ∫ s in (0 : ℝ)..x, k s ≤ ‖q‖ / Real.sqrt lam := by
    rw [show ∫ s in (0 : ℝ)..x, k s = (∫ s in (0 : ℝ)..x, |q s|) / Real.sqrt lam by
      simp only [k, intervalIntegral.integral_div]]
    exact div_le_div_of_nonneg_right
      ((intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (intervalIntegrable_of_l2Unit q).norm).trans (l2Unit_l1_norm_le q)) (Real.sqrt_nonneg _)
  calc |schrodingerY2 q lam x| ≤ (1 / Real.sqrt lam) * Real.exp (∫ s in (0 : ℝ)..x, k s) := hgr
    _ ≤ (1 / Real.sqrt lam) * Real.exp (‖q‖ / Real.sqrt lam) := by gcongr
    _ = Real.exp (‖q‖ / Real.sqrt lam) / Real.sqrt lam := by ring

/-- **First-order high-energy asymptotic** for `y₂(x, λ, q)`:
`|y₂(x, λ, q) - sin(√λ x) / √λ| ≤ ‖q‖ exp(‖q‖ / √λ) / λ`. -/
theorem abs_schrodingerY2_sub_freeKernelSin_le (q : L2Unit ℝ) {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |schrodingerY2 q lam x - freeKernelSin lam x| ≤
      ‖q‖ * Real.exp (‖q‖ / Real.sqrt lam) / lam := by
  rw [schrodingerY2_sub_freeKernelSin_eq_integral q hlam hx]
  let M := Real.exp (‖q‖ / Real.sqrt lam) / lam
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) x,
      |freeKernelSin lam (x - t) * q t * schrodingerY2 q lam t| ≤ M * |q t| := fun t ht ↦ by
    rw [abs_mul, abs_mul]
    have hs := abs_freeKernelSin_le lam (x - t) hlam
    have hy := abs_schrodingerY2_le_div_sqrt q hlam ⟨ht.1, ht.2.trans hx.2⟩
    calc |freeKernelSin lam (x - t)| * |q t| * |schrodingerY2 q lam t|
      _ ≤ (1 / Real.sqrt lam) * |q t| * (Real.exp (‖q‖ / Real.sqrt lam) / Real.sqrt lam) := by
          gcongr
      _ = (Real.exp (‖q‖ / Real.sqrt lam) / (Real.sqrt lam * Real.sqrt lam)) * |q t| := by ring
      _ = M * |q t| := by rw [Real.mul_self_sqrt hlam.le]
  have hq_mono : ∫ t in (0 : ℝ)..x, |q t| ≤ ‖q‖ :=
    (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (intervalIntegrable_of_l2Unit q).norm).trans (l2Unit_l1_norm_le q)
  calc |∫ t in (0 : ℝ)..x, freeKernelSin lam (x - t) * q t * schrodingerY2 q lam t|
    _ ≤ ∫ t in (0 : ℝ)..x, |freeKernelSin lam (x - t) * q t * schrodingerY2 q lam t| :=
        intervalIntegral.abs_integral_le_integral_abs hx.1
    _ ≤ ∫ t in (0 : ℝ)..x, M * |q t| :=
        intervalIntegral.integral_mono_on hx.1
          (intervalIntegrable_of_integrableOn_sub_Icc
            (integrableOn_freeKernelSin_mul_y2 q lam x) hx).norm
          (intervalIntegrable_of_integrableOn_sub_Icc
            ((integrableOn_l2Unit q).norm.const_mul M) hx) hpt
    _ = M * ∫ t in (0 : ℝ)..x, |q t| := intervalIntegral.integral_const_mul _ _
    _ ≤ M * ‖q‖ := mul_le_mul_of_nonneg_left hq_mono (by positivity)
    _ = ‖q‖ * Real.exp (‖q‖ / Real.sqrt lam) / lam := by dsimp only [M]; ring

private lemma intervalIntegrable_cos_affine_mul_l2 (q : L2Unit ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.cos (a * t + b) * q t) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    (integrableOn_continuousOn_mul_fun
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add
        continuous_const)).continuousOn (integrableOn_l2Unit q))

/-- Explicit second-order high-energy expansion at `x = 1`, `lam = μ ^ 2` (`1 ≤ μ`). -/
theorem abs_mu_mul_schrodingerY2_one_expansion_le (q : L2Unit ℝ) {μ : ℝ} (hμ : 1 ≤ μ) :
    |μ * schrodingerY2 q (μ ^ 2) 1 -
      (Real.sin μ - Real.cos μ / (2 * μ) * (∫ t in (0 : ℝ)..1, q t) +
        1 / (2 * μ) * ∫ t in (0 : ℝ)..1, Real.cos (μ * (1 - 2 * t)) * q t)| ≤
      ‖q‖ ^ 2 * Real.exp ‖q‖ / μ ^ 2 := by
  have hμ0 : 0 < μ := by linarith
  have hlam : 0 < μ ^ 2 := sq_pos_of_pos hμ0
  have hsqrt : Real.sqrt (μ ^ 2) = μ := Real.sqrt_sq hμ0.le
  have hsub := schrodingerY2_sub_freeKernelSin_eq_integral q hlam (right_mem_Icc.mpr zero_le_one)
  have hfree1 : freeKernelSin (μ ^ 2) 1 = Real.sin μ / μ := by
    rw [freeKernelSin_apply, hsqrt, mul_one]
  have hi_main : IntervalIntegrable (fun t ↦ Real.sin (μ * (1 - t)) * q t *
      schrodingerY2 q (μ ^ 2) t) volume 0 1 := by
    have hcont : ContinuousOn (fun t ↦ Real.sin (μ * (1 - t)) * schrodingerY2 q (μ ^ 2) t)
        (Set.Icc 0 1) :=
      (Real.continuous_sin.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
        (continuousOn_schrodingerSol q (μ ^ 2) 0 1)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((integrableOn_continuousOn_mul_fun hcont (integrableOn_l2Unit q)).congr_fun
        (fun t _ ↦ by ring) measurableSet_Icc)
  have hmu_sub : μ * schrodingerY2 q (μ ^ 2) 1 - Real.sin μ =
      ∫ t in (0 : ℝ)..1, Real.sin (μ * (1 - t)) * q t * schrodingerY2 q (μ ^ 2) t := by
    have h1 : μ * (schrodingerY2 q (μ ^ 2) 1 - freeKernelSin (μ ^ 2) 1) =
        μ * schrodingerY2 q (μ ^ 2) 1 - Real.sin μ := by
      rw [hfree1, mul_sub, mul_div_cancel₀ _ hμ0.ne']
    rw [← h1, hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [freeKernelSin_apply, hsqrt]
    field_simp [hμ0.ne']
  have hi_free : IntervalIntegrable (fun t ↦ Real.sin (μ * (1 - t)) * q t *
      freeKernelSin (μ ^ 2) t) volume 0 1 := by
    have hcont : ContinuousOn (fun t ↦ Real.sin (μ * (1 - t)) * freeKernelSin (μ ^ 2) t)
        (Set.Icc 0 1) :=
      ((Real.continuous_sin.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (continuous_freeKernelSin (μ ^ 2))).continuousOn
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((integrableOn_continuousOn_mul_fun hcont (integrableOn_l2Unit q)).congr_fun
        (fun t _ ↦ by ring) measurableSet_Icc)
  have hi_cos : IntervalIntegrable (fun t ↦ Real.cos (μ * (1 - 2 * t)) * q t) volume 0 1 := by
    simpa only [show ∀ t, μ * (1 - 2 * t) = (-2 * μ) * t + μ from fun t ↦ by ring] using
      intervalIntegrable_cos_affine_mul_l2 q (-2 * μ) μ
  have hi_q := intervalIntegrable_of_l2Unit q
  have htrig_id : ∫ t in (0 : ℝ)..1, Real.sin (μ * (1 - t)) * q t * freeKernelSin (μ ^ 2) t =
      -(Real.cos μ / (2 * μ) * ∫ t in (0 : ℝ)..1, q t) +
        1 / (2 * μ) * ∫ t in (0 : ℝ)..1, Real.cos (μ * (1 - 2 * t)) * q t := by
    have hfun : (fun t ↦ Real.sin (μ * (1 - t)) * q t * freeKernelSin (μ ^ 2) t) =
        fun t ↦ (1 / (2 * μ)) * (Real.cos (μ * (1 - 2 * t)) * q t) -
          (Real.cos μ / (2 * μ)) * q t := by
      ext t
      rw [freeKernelSin_apply, hsqrt]
      have hsin2 : 2 * Real.sin (μ * (1 - t)) * Real.sin (μ * t) =
          Real.cos (μ * (1 - 2 * t)) - Real.cos μ := by
        rw [show Real.cos (μ * (1 - 2 * t)) = Real.cos (μ * (1 - t) - μ * t) by congr 1; ring,
          show Real.cos μ = Real.cos (μ * (1 - t) + μ * t) by congr 1; ring,
          Real.cos_sub, Real.cos_add]
        ring
      calc Real.sin (μ * (1 - t)) * q t * (Real.sin (μ * t) / μ)
        _ = (2 * Real.sin (μ * (1 - t)) * Real.sin (μ * t)) * q t / (2 * μ) := by
            field_simp [hμ0.ne']
        _ = (Real.cos (μ * (1 - 2 * t)) - Real.cos μ) * q t / (2 * μ) := by rw [hsin2]
        _ = 1 / (2 * μ) * (Real.cos (μ * (1 - 2 * t)) * q t) - Real.cos μ / (2 * μ) * q t := by
            ring
    rw [hfun, intervalIntegral.integral_sub (hi_cos.const_mul _) (hi_q.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hrem_eq : μ * schrodingerY2 q (μ ^ 2) 1 -
      (Real.sin μ - Real.cos μ / (2 * μ) * (∫ t in (0 : ℝ)..1, q t) +
        1 / (2 * μ) * ∫ t in (0 : ℝ)..1, Real.cos (μ * (1 - 2 * t)) * q t) =
      ∫ t in (0 : ℝ)..1, Real.sin (μ * (1 - t)) * q t *
        (schrodingerY2 q (μ ^ 2) t - freeKernelSin (μ ^ 2) t) := by
    have hdiff : ∫ t in (0 : ℝ)..1, Real.sin (μ * (1 - t)) * q t *
          (schrodingerY2 q (μ ^ 2) t - freeKernelSin (μ ^ 2) t) =
        (∫ t in (0 : ℝ)..1, Real.sin (μ * (1 - t)) * q t * schrodingerY2 q (μ ^ 2) t) -
          (∫ t in (0 : ℝ)..1, Real.sin (μ * (1 - t)) * q t * freeKernelSin (μ ^ 2) t) := by
      rw [← intervalIntegral.integral_sub hi_main hi_free]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
    rw [hdiff, ← hmu_sub, htrig_id]; ring
  rw [hrem_eq]
  let K := ‖q‖ * Real.exp ‖q‖ / μ ^ 2
  have hi_rem : IntervalIntegrable (fun t ↦ Real.sin (μ * (1 - t)) * q t *
      (schrodingerY2 q (μ ^ 2) t - freeKernelSin (μ ^ 2) t)) volume 0 1 :=
    (hi_main.sub hi_free).congr fun t _ ↦ by ring
  have hi_K : IntervalIntegrable (fun t ↦ K * |q t|) volume 0 1 := hi_q.norm.const_mul K
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |Real.sin (μ * (1 - t)) * q t * (schrodingerY2 q (μ ^ 2) t - freeKernelSin (μ ^ 2) t)| ≤
        K * |q t| := by
    intro t ht
    have hbd := abs_schrodingerY2_sub_freeKernelSin_le q hlam ht
    rw [hsqrt] at hbd
    have hexp : Real.exp (‖q‖ / μ) ≤ Real.exp ‖q‖ :=
      Real.exp_le_exp.mpr (div_le_self (norm_nonneg _) hμ)
    have hbd' : |schrodingerY2 q (μ ^ 2) t - freeKernelSin (μ ^ 2) t| ≤ K :=
      hbd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
        (by positivity))
    rw [abs_mul, abs_mul]
    calc |Real.sin (μ * (1 - t))| * |q t| * |schrodingerY2 q (μ ^ 2) t - freeKernelSin (μ ^ 2) t|
      _ ≤ 1 * |q t| * K := by gcongr; exact Real.abs_sin_le_one _
      _ = K * |q t| := by ring
  calc |∫ t in (0 : ℝ)..1, Real.sin (μ * (1 - t)) * q t *
          (schrodingerY2 q (μ ^ 2) t - freeKernelSin (μ ^ 2) t)|
    _ ≤ ∫ t in (0 : ℝ)..1, |Real.sin (μ * (1 - t)) * q t *
          (schrodingerY2 q (μ ^ 2) t - freeKernelSin (μ ^ 2) t)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, K * |q t| :=
        intervalIntegral.integral_mono_on zero_le_one hi_rem.norm hi_K hpt
    _ = K * ∫ t in (0 : ℝ)..1, |q t| := intervalIntegral.integral_const_mul _ _
    _ ≤ K * ‖q‖ := mul_le_mul_of_nonneg_left (l2Unit_l1_norm_le q) (by positivity)
    _ = ‖q‖ ^ 2 * Real.exp ‖q‖ / μ ^ 2 := by dsimp only [K]; ring

/-- Second-order high-energy expansion at `x = 1`, `lam = μ ^ 2` (`1 ≤ μ`). -/
theorem abs_mu_mul_schrodingerY2_one_expansion (q : L2Unit ℝ) :
    ∃ C ≥ 0, ∀ μ ≥ 1,
      |μ * schrodingerY2 q (μ ^ 2) 1 -
        (Real.sin μ - Real.cos μ / (2 * μ) * (∫ t in (0 : ℝ)..1, q t) +
          1 / (2 * μ) * ∫ t in (0 : ℝ)..1, Real.cos (μ * (1 - 2 * t)) * q t)| ≤
        C / μ ^ 2 :=
  ⟨‖q‖ ^ 2 * Real.exp ‖q‖, by positivity, fun _ hμ ↦
    abs_mu_mul_schrodingerY2_one_expansion_le q hμ⟩

/-- **Continuity in the spectral parameter**: for fixed `q : L2Unit 𝕜` and `x ∈ [0, 1]`,
`lam ↦ schrodingerY2 q lam x` is continuous on `𝕜`. -/
theorem continuous_schrodingerY2_lam {𝕜 : Type*} [RCLike 𝕜] (q : L2Unit 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (fun lam : 𝕜 ↦ schrodingerY2 q lam x) := by
  rw [Metric.continuous_iff]
  intro lam₀ ε hε
  let M : ℝ := 2 * Real.exp (4 + 3 * ‖q‖ + 3 * ‖lam₀‖)
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min one_pos (div_pos hε hM), fun lam hlam ↦ ?_⟩
  rw [dist_eq_norm] at hlam ⊢
  have h1 : ‖lam₀ - lam‖ ≤ 1 := by
    rw [norm_sub_rev]; exact hlam.le.trans (min_le_left _ _)
  have hq_eq : schrodingerY2 q lam x = schrodingerY2 (q + constL2Unit (lam₀ - lam)) lam₀ x := by
    rw [schrodingerY2_add_constL2Unit q (lam₀ - lam) lam₀ hx, sub_sub_cancel]
  have hnorm_diff : ‖q + constL2Unit (lam₀ - lam) - q‖ = ‖lam₀ - lam‖ := by
    rw [add_sub_cancel_left, norm_constL2Unit]
  have hbd := norm_schrodingerY2_sub_le (q + constL2Unit (lam₀ - lam)) q lam₀
    (hnorm_diff ▸ h1) hx
  rw [← hq_eq, hnorm_diff, norm_sub_rev lam₀ lam] at hbd
  calc ‖schrodingerY2 q lam x - schrodingerY2 q lam₀ x‖
    _ ≤ M * ‖lam - lam₀‖ := hbd
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hlam.trans_le (min_le_right _ _)) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma integral_cos_two_nat_mul_pi (k : ℕ) (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..1, Real.cos (2 * (k : ℝ) * Real.pi * t) = 0 := by
  have hk0 : k ≠ 0 := by omega
  have h0 := integral_evenCosineMode_mul k 0
  rw [ite_eq_right hk0] at h0
  have heq : (fun t ↦ evenCosineMode k t * evenCosineMode 0 t) =
      fun t ↦ Real.sqrt 2 * Real.cos (2 * (k : ℝ) * Real.pi * t) := by
    ext t; rw [evenCosineMode_zero, evenCosineMode_of_ne_zero hk0, mul_one]
  rw [heq, intervalIntegral.integral_const_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))

private lemma integral_sub_const_eq_zero (q : L2Unit ℝ) :
    ∫ t in (0 : ℝ)..1, (q - constL2Unit (∫ s in (0 : ℝ)..1, q s)) t = 0 := by
  let qbar := ∫ s in (0 : ℝ)..1, q s
  have hae : (⇑(q - constL2Unit qbar) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun t ↦ q t - qbar := by
    filter_upwards [MeasureTheory.Lp.coeFn_sub q (constL2Unit qbar), constL2Unit_ae_eq qbar]
      with t hsub hc
    rw [hsub, Pi.sub_apply, hc]
  rw [intervalIntegral.integral_congr_ae
    (ae_uIoc_of_ae_unitIntervalMeasure hae (right_mem_Icc.mpr zero_le_one)),
    intervalIntegral.integral_sub (intervalIntegrable_of_l2Unit q) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul, sub_self]

private lemma abs_integral_cos_affine_mul_le (q : L2Unit ℝ) (a b : ℝ) :
    |∫ t in (0 : ℝ)..1, Real.cos (a * t + b) * q t| ≤ ‖q‖ := by
  calc |∫ t in (0 : ℝ)..1, Real.cos (a * t + b) * q t|
    _ ≤ ∫ t in (0 : ℝ)..1, |Real.cos (a * t + b) * q t| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, |q t| :=
        intervalIntegral.integral_mono_on zero_le_one
          (intervalIntegrable_cos_affine_mul_l2 q a b).norm (intervalIntegrable_of_l2Unit q).norm
          fun t _ ↦ by
            rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    _ ≤ ‖q‖ := l2Unit_l1_norm_le q

/-- **High-energy Dirichlet eigenvalue existence near `(k π)² + ∫ q`**: for all sufficiently large
`k ≥ K₀`, there exists `μ ∈ [k π - π/4, k π + π/4]` such that `μ² + ∫₀¹ q` is a Dirichlet
eigenvalue of `-y'' + q y = λ y` on `[0, 1]`. -/
theorem exists_dirichletEigenvalue_near_sq_pi (q : L2Unit ℝ) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k ≥ K₀,
      ∃ μ ∈ Set.Icc ((k : ℝ) * Real.pi - Real.pi / 4) ((k : ℝ) * Real.pi + Real.pi / 4),
        IsSchrodingerDirichletEigenpair (⇑q) (μ ^ 2 + ∫ t in (0 : ℝ)..1, q t)
          (schrodingerY2 q (μ ^ 2 + ∫ t in (0 : ℝ)..1, q t)) := by
  let qbar : ℝ := ∫ t in (0 : ℝ)..1, q t
  let q0 : L2Unit ℝ := q - constL2Unit qbar
  let C0 : ℝ := ‖q0‖ ^ 2 * Real.exp ‖q0‖
  let B : ℝ := ‖q0‖ / 2 + C0
  have hB : 0 ≤ B := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * B + 1)
  have hK₀_ge1 : 1 ≤ K₀ := by
    by_contra hlt; have hk0 : K₀ = 0 := by omega
    rw [hk0, Nat.cast_zero] at hK₀; linarith
  have hq0_int : ∫ t in (0 : ℝ)..1, q0 t = 0 := integral_sub_const_eq_zero q
  have hsin_diff : ∀ μ : ℝ, 1 ≤ μ → |μ * schrodingerY2 q0 (μ ^ 2) 1 - Real.sin μ| ≤ B / μ := by
    intro μ hμ
    have hμ0 : 0 < μ := by linarith
    have hexp := abs_mu_mul_schrodingerY2_one_expansion_le q0 hμ
    rw [hq0_int, mul_zero, sub_zero] at hexp
    let r := 1 / (2 * μ) * ∫ t in (0 : ℝ)..1, Real.cos (μ * (1 - 2 * t)) * q0 t
    have hint_le : |∫ t in (0 : ℝ)..1, Real.cos (μ * (1 - 2 * t)) * q0 t| ≤ ‖q0‖ := by
      simpa only [show ∀ t, μ * (1 - 2 * t) = (-2 * μ) * t + μ from fun t ↦ by ring] using
        abs_integral_cos_affine_mul_le q0 (-2 * μ) μ
    have hcos_bd : |r| ≤ ‖q0‖ / (2 * μ) := by
      rw [show |r| = |1 / (2 * μ) * ∫ t in (0 : ℝ)..1, Real.cos (μ * (1 - 2 * t)) * q0 t| from rfl,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * μ))]
      exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)
    have hC_bd : C0 / μ ^ 2 ≤ C0 / μ :=
      div_le_div_of_nonneg_left (by positivity) hμ0 (le_self_pow₀ hμ (by norm_num))
    have htri : |μ * schrodingerY2 q0 (μ ^ 2) 1 - Real.sin μ| ≤
        |μ * schrodingerY2 q0 (μ ^ 2) 1 - (Real.sin μ + r)| + |r| := by
      simpa only [add_sub_cancel_left] using
        abs_sub_le (μ * schrodingerY2 q0 (μ ^ 2) 1) (Real.sin μ + r) (Real.sin μ)
    calc |μ * schrodingerY2 q0 (μ ^ 2) 1 - Real.sin μ|
      _ ≤ C0 / μ ^ 2 + ‖q0‖ / (2 * μ) := htri.trans (add_le_add hexp hcos_bd)
      _ ≤ C0 / μ + ‖q0‖ / (2 * μ) := by linarith
      _ = B / μ := by dsimp only [B]; ring
  refine ⟨K₀, hK₀_ge1, fun k hk ↦ ?_⟩
  let a := (k : ℝ) * Real.pi - Real.pi / 4
  let b := (k : ℝ) * Real.pi + Real.pi / 4
  have hab : a ≤ b := by dsimp only [a, b]; linarith [Real.pi_pos]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (hK₀_ge1.trans hk)
  have ha_ge : 2 * (k : ℝ) ≤ a := by dsimp only [a]; nlinarith [Real.pi_gt_three, Real.pi_lt_four]
  have ha1 : 1 ≤ a := by linarith
  have hb1 : 1 ≤ b := ha1.trans hab
  have hB_lt : B / a < Real.sqrt 2 / 2 := by
    have hkK : (K₀ : ℝ) ≤ k := by exact_mod_cast hk
    have hBa : B / a ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hs2 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    exact hBa.trans_lt (by linarith)
  have hBb : B / b < Real.sqrt 2 / 2 :=
    (div_le_div_of_nonneg_left hB (by linarith) hab).trans_lt hB_lt
  have hfa := (hsin_diff a ha1).trans_lt hB_lt
  have hfb := (hsin_diff b hb1).trans_lt hBb
  have hsina : Real.sin a = -((-1 : ℝ) ^ k * (Real.sqrt 2 / 2)) := by
    dsimp only [a]; rw [Real.sin_nat_mul_pi_sub, Real.sin_pi_div_four]
  have hsinb : Real.sin b = (-1 : ℝ) ^ k * (Real.sqrt 2 / 2) := by
    dsimp only [b]; rw [add_comm, Real.sin_add_nat_mul_pi, Real.sin_pi_div_four]
  let f : ℝ → ℝ := fun μ ↦ schrodingerY2 q0 (μ ^ 2) 1
  have hf_cont : Continuous f :=
    (continuous_schrodingerY2_lam q0 (right_mem_Icc.mpr zero_le_one)).comp (continuous_pow 2)
  have hμ_ex : ∃ μ ∈ Set.Icc a b, f μ = 0 := by
    rcases neg_one_pow_eq_or ℝ k with hpow | hpow
    · rw [hsina, hpow, one_mul] at hfa; rw [hsinb, hpow, one_mul] at hfb
      exact intermediate_value_Icc hab hf_cont.continuousOn
        ⟨by nlinarith [(abs_lt.mp hfa).2], by nlinarith [(abs_lt.mp hfb).1]⟩
    · rw [hsina, hpow] at hfa; rw [hsinb, hpow] at hfb
      exact intermediate_value_Icc' hab hf_cont.continuousOn
        ⟨by nlinarith [(abs_lt.mp hfb).2], by nlinarith [(abs_lt.mp hfa).1]⟩
  obtain ⟨μ, hμ_mem, hμ0⟩ := hμ_ex
  refine ⟨μ, hμ_mem, ?_⟩
  rw [isSchrodingerDirichletEigenpair_schrodingerY2_iff]
  have hshift := schrodingerY2_add_constL2Unit q0 qbar (μ ^ 2 + qbar)
    (right_mem_Icc.mpr zero_le_one)
  rw [show q0 + constL2Unit qbar = q from sub_add_cancel _ _, add_sub_cancel_right] at hshift
  exact hshift.trans hμ0

private lemma dirichletEigenvalue_delta_bound (q : L2Unit ℝ) {k : ℕ} (hk : 1 ≤ k) {μ : ℝ}
    (hmem : μ ∈ Set.Icc ((k : ℝ) * Real.pi - Real.pi / 4) ((k : ℝ) * Real.pi + Real.pi / 4))
    (heig : schrodingerY2 q (μ ^ 2 + ∫ t in (0 : ℝ)..1, q t) 1 = 0) :
    let q0 : L2Unit ℝ := q - constL2Unit (∫ t in (0 : ℝ)..1, q t)
    let C0 : ℝ := ‖q0‖ ^ 2 * Real.exp ‖q0‖
    let δ : ℝ := μ - (k : ℝ) * Real.pi
    let I_shift : ℝ :=
      ∫ t in (0 : ℝ)..1, Real.cos (2 * (k : ℝ) * Real.pi * t - δ * (1 - 2 * t)) * q0 t
    2 * (k : ℝ) ≤ μ ∧ |δ| ≤ Real.pi / 4 ∧
      |Real.sin δ + 1 / (2 * μ) * I_shift| ≤ C0 / μ ^ 2 ∧
      |I_shift| ≤ ‖q0‖ ∧
      |δ| ≤ ((Real.pi / 4) * (‖q0‖ / 2 + C0)) / (k : ℝ) := by
  let qbar : ℝ := ∫ t in (0 : ℝ)..1, q t
  let q0 : L2Unit ℝ := q - constL2Unit qbar
  let C0 : ℝ := ‖q0‖ ^ 2 * Real.exp ‖q0‖
  let δ := μ - (k : ℝ) * Real.pi
  let I_shift : ℝ :=
    ∫ t in (0 : ℝ)..1, Real.cos (2 * (k : ℝ) * Real.pi * t - δ * (1 - 2 * t)) * q0 t
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ_abs : |δ| ≤ Real.pi / 4 := abs_sub_le_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hμ_ge : 2 * (k : ℝ) ≤ μ := by
    have : 2 * (k : ℝ) ≤ (k : ℝ) * Real.pi - Real.pi / 4 := by
      nlinarith [Real.pi_gt_three, Real.pi_lt_four]
    linarith [hmem.1]
  have hμ1 : 1 ≤ μ := by linarith
  have hμ_pos : 0 < μ := by linarith
  have hq0_int : ∫ t in (0 : ℝ)..1, q0 t = 0 := integral_sub_const_eq_zero q
  have hq0_zero : schrodingerY2 q0 (μ ^ 2) 1 = 0 := by
    have hshift := schrodingerY2_add_constL2Unit q0 qbar (μ ^ 2 + qbar)
      (right_mem_Icc.mpr zero_le_one)
    rw [show q0 + constL2Unit qbar = q from sub_add_cancel _ _, add_sub_cancel_right] at hshift
    exact hshift.symm.trans heig
  have hexp := abs_mu_mul_schrodingerY2_one_expansion_le q0 hμ1
  rw [hq0_zero, mul_zero, hq0_int, mul_zero, sub_zero, zero_sub, abs_neg] at hexp
  have hsin_eq : Real.sin μ = (-1 : ℝ) ^ k * Real.sin δ := by
    rw [show μ = δ + (k : ℝ) * Real.pi by dsimp only [δ]; ring, Real.sin_add_nat_mul_pi]
  have hcos_eq : ∀ t : ℝ, Real.cos (μ * (1 - 2 * t)) =
      (-1 : ℝ) ^ k * Real.cos (2 * (k : ℝ) * Real.pi * t - δ * (1 - 2 * t)) := fun t ↦ by
    rw [show μ * (1 - 2 * t) = (δ * (1 - 2 * t) - 2 * (k : ℝ) * Real.pi * t) +
        (k : ℝ) * Real.pi by dsimp only [δ]; ring,
      Real.cos_add_nat_mul_pi, ← Real.cos_neg (δ * (1 - 2 * t) - 2 * (k : ℝ) * Real.pi * t)]
    congr 2; ring
  have hS_bd : |Real.sin δ + 1 / (2 * μ) * I_shift| ≤ C0 / μ ^ 2 := by
    have heq_int : ∫ t in (0 : ℝ)..1, Real.cos (μ * (1 - 2 * t)) * q0 t =
        (-1 : ℝ) ^ k * I_shift := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hcos_eq t]; ring
    have hfactor : Real.sin μ + 1 / (2 * μ) * ∫ t in (0 : ℝ)..1, Real.cos (μ * (1 - 2 * t)) * q0 t =
        (-1 : ℝ) ^ k * (Real.sin δ + 1 / (2 * μ) * I_shift) := by
      rw [hsin_eq, heq_int]; ring
    rw [hfactor, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hexp
    exact hexp
  have hI_shift_bd : |I_shift| ≤ ‖q0‖ := by
    simpa only [I_shift, show ∀ t, 2 * (k : ℝ) * Real.pi * t - δ * (1 - 2 * t) =
      (2 * (k : ℝ) * Real.pi + 2 * δ) * t + (-δ) from fun t ↦ by ring] using
      abs_integral_cos_affine_mul_le q0 (2 * (k : ℝ) * Real.pi + 2 * δ) (-δ)
  have hδ_bd : |δ| ≤ ((Real.pi / 4) * (‖q0‖ / 2 + C0)) / (k : ℝ) := by
    have hjordan : 2 / Real.pi * |δ| ≤ |Real.sin δ| :=
      Real.mul_abs_le_abs_sin (hδ_abs.trans (by linarith [Real.pi_pos]))
    let T := 1 / (2 * μ) * I_shift
    have htri : |Real.sin δ| ≤ |Real.sin δ + T| + |T| := by
      simpa only [add_sub_cancel_right] using abs_add_le (Real.sin δ + T) (-T) |> fun h ↦ by
        simpa only [add_neg_cancel_right, abs_neg] using h
    have h2 : |T| ≤ ‖q0‖ / (2 * μ) := by
      rw [show |T| = |1 / (2 * μ) * I_shift| from rfl,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * μ))]
      exact (mul_le_mul_of_nonneg_left hI_shift_bd (by positivity)).trans_eq (by ring)
    have h1 : C0 / μ ^ 2 ≤ C0 / μ :=
      div_le_div_of_nonneg_left (by positivity) hμ_pos (le_self_pow₀ hμ1 (by norm_num))
    have hsin_bd : |Real.sin δ| ≤ (‖q0‖ / 2 + C0) / (2 * (k : ℝ)) := by
      calc |Real.sin δ| ≤ C0 / μ ^ 2 + ‖q0‖ / (2 * μ) := htri.trans (add_le_add hS_bd h2)
        _ ≤ C0 / μ + ‖q0‖ / (2 * μ) := by linarith
        _ = (‖q0‖ / 2 + C0) / μ := by ring
        _ ≤ (‖q0‖ / 2 + C0) / (2 * (k : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hμ_ge
    calc |δ| = (Real.pi / 2) * (2 / Real.pi * |δ|) := by field_simp [Real.pi_ne_zero]
      _ ≤ (Real.pi / 2) * |Real.sin δ| := mul_le_mul_of_nonneg_left hjordan (by positivity)
      _ ≤ (Real.pi / 2) * ((‖q0‖ / 2 + C0) / (2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hsin_bd (by positivity)
      _ = ((Real.pi / 4) * (‖q0‖ / 2 + C0)) / (k : ℝ) := by ring
  exact ⟨hμ_ge, hδ_abs, hS_bd, hI_shift_bd, hδ_bd⟩

private lemma dirichletEigenvalue_alpha_bound (q : L2Unit ℝ) {k : ℕ} (hk : 1 ≤ k) {μ : ℝ}
    (hmem : μ ∈ Set.Icc ((k : ℝ) * Real.pi - Real.pi / 4) ((k : ℝ) * Real.pi + Real.pi / 4))
    (heig : schrodingerY2 q (μ ^ 2 + ∫ t in (0 : ℝ)..1, q t) 1 = 0) :
    let qbar : ℝ := ∫ t in (0 : ℝ)..1, q t
    let q0 : L2Unit ℝ := q - constL2Unit qbar
    let C0 : ℝ := ‖q0‖ ^ 2 * Real.exp ‖q0‖
    let D : ℝ := (Real.pi / 4) * (‖q0‖ / 2 + C0)
    let C : ℝ := Real.pi * C0 / 2 + 2 * Real.pi * D ^ 2 + D ^ 2 + 3 * D * ‖q0‖ / 2
    |μ ^ 2 - ((k : ℝ) * Real.pi) ^ 2| ≤
      |∫ t in (0 : ℝ)..1, q t * Real.cos (2 * (k : ℝ) * Real.pi * t)| + C / (k : ℝ) := by
  let qbar : ℝ := ∫ t in (0 : ℝ)..1, q t
  let q0 : L2Unit ℝ := q - constL2Unit qbar
  let C0 : ℝ := ‖q0‖ ^ 2 * Real.exp ‖q0‖
  let D : ℝ := (Real.pi / 4) * (‖q0‖ / 2 + C0)
  let C : ℝ := Real.pi * C0 / 2 + 2 * Real.pi * D ^ 2 + D ^ 2 + 3 * D * ‖q0‖ / 2
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by positivity
  let δ := μ - (k : ℝ) * Real.pi
  let I_shift : ℝ :=
    ∫ t in (0 : ℝ)..1, Real.cos (2 * (k : ℝ) * Real.pi * t - δ * (1 - 2 * t)) * q0 t
  obtain ⟨hμ_ge, hδ_abs, hS_bd, hI_shift_bd, hδ_bd⟩ :=
    dirichletEigenvalue_delta_bound q hk hmem heig
  have hμ_pos : 0 < μ := by linarith
  have hcos_q_eq : ∫ t in (0 : ℝ)..1, q t * Real.cos (2 * (k : ℝ) * Real.pi * t) =
      ∫ t in (0 : ℝ)..1, Real.cos (2 * (k : ℝ) * Real.pi * t) * q0 t := by
    have hae : (fun t ↦ Real.cos (2 * (k : ℝ) * Real.pi * t) * q0 t) =ᵐ[unitIntervalMeasure]
        fun t ↦ q t * Real.cos (2 * (k : ℝ) * Real.pi * t) -
          qbar * Real.cos (2 * (k : ℝ) * Real.pi * t) := by
      filter_upwards [MeasureTheory.Lp.coeFn_sub q (constL2Unit qbar), constL2Unit_ae_eq qbar]
        with t hsub hc
      rw [hsub, Pi.sub_apply, hc]; ring
    have hi1 : IntervalIntegrable (fun t ↦ q t * Real.cos (2 * (k : ℝ) * Real.pi * t))
        volume 0 1 :=
      (intervalIntegrable_cos_affine_mul_l2 q (2 * (k : ℝ) * Real.pi) 0).congr
        fun t _ ↦ by rw [add_zero, mul_comm]
    have hi2 : IntervalIntegrable (fun t ↦ qbar * Real.cos (2 * (k : ℝ) * Real.pi * t))
        volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul _
        |>.intervalIntegrable 0 1
    rw [intervalIntegral.integral_congr_ae
      (ae_uIoc_of_ae_unitIntervalMeasure hae (right_mem_Icc.mpr zero_le_one)),
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      integral_cos_two_nat_mul_pi k hk, mul_zero, sub_zero]
  let S := Real.sin δ + 1 / (2 * μ) * I_shift
  let I_cos := ∫ t in (0 : ℝ)..1, Real.cos (2 * (k : ℝ) * Real.pi * t) * q0 t
  have hα_split : (μ ^ 2 - ((k : ℝ) * Real.pi) ^ 2) +
      ∫ t in (0 : ℝ)..1, q t * Real.cos (2 * (k : ℝ) * Real.pi * t) =
      2 * (k : ℝ) * Real.pi * S + 2 * (k : ℝ) * Real.pi * (δ - Real.sin δ) + δ ^ 2 +
        (1 - (k : ℝ) * Real.pi / μ) * I_shift + (I_cos - I_shift) := by
    rw [show μ ^ 2 - ((k : ℝ) * Real.pi) ^ 2 = 2 * (k : ℝ) * Real.pi * δ + δ ^ 2 by
        dsimp only [δ]; ring, hcos_q_eq]
    dsimp only [S, I_cos]
    field_simp [hμ_pos.ne']; ring
  have hδsq : |δ| ^ 2 ≤ (D / (k : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hδ_bd 2
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ hk1 (by norm_num)
  have hT1 : |2 * (k : ℝ) * Real.pi * S| ≤ (Real.pi * C0 / 2) / (k : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) * Real.pi)]
    calc 2 * (k : ℝ) * Real.pi * |S| ≤ 2 * (k : ℝ) * Real.pi * (C0 / μ ^ 2) :=
          mul_le_mul_of_nonneg_left hS_bd (by positivity)
      _ ≤ 2 * (k : ℝ) * Real.pi * (C0 / (2 * (k : ℝ)) ^ 2) := by gcongr
      _ = (Real.pi * C0 / 2) / (k : ℝ) := by field_simp [hk_pos.ne']
  have hT2 : |2 * (k : ℝ) * Real.pi * (δ - Real.sin δ)| ≤ (2 * Real.pi * D ^ 2) / (k : ℝ) := by
    have hδ_le_1 : |δ| ≤ 1 := hδ_abs.trans (by linarith [Real.pi_lt_four])
    have hcube_le_sq : |δ| ^ 3 / 6 ≤ |δ| ^ 2 := by
      calc |δ| ^ 3 / 6 = |δ| ^ 2 * (|δ| / 6) := by ring
        _ ≤ |δ| ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ = |δ| ^ 2 := mul_one _
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) * Real.pi)]
    calc 2 * (k : ℝ) * Real.pi * |δ - Real.sin δ|
      _ ≤ 2 * (k : ℝ) * Real.pi * (D / (k : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left ((Real.abs_sub_sin_le δ).trans (hcube_le_sq.trans hδsq))
            (by positivity)
      _ = (2 * Real.pi * D ^ 2) / (k : ℝ) := by field_simp [hk_pos.ne']
  have hT3 : |δ ^ 2| ≤ D ^ 2 / (k : ℝ) := by
    rw [abs_pow]
    exact (by simpa [div_pow] using hδsq : |δ| ^ 2 ≤ D ^ 2 / (k : ℝ) ^ 2).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hk_pos hk_sq)
  have hT4 : |(1 - (k : ℝ) * Real.pi / μ) * I_shift| ≤ (D * ‖q0‖ / 2) / (k : ℝ) := by
    have h1sub : |1 - (k : ℝ) * Real.pi / μ| = |δ| / μ := by
      rw [show 1 - (k : ℝ) * Real.pi / μ = δ / μ by dsimp only [δ]; field_simp [hμ_pos.ne'],
        abs_div, abs_of_pos hμ_pos]
    rw [abs_mul, h1sub]
    calc (|δ| / μ) * |I_shift| ≤ ((D / (k : ℝ)) / (2 * (k : ℝ))) * ‖q0‖ := by gcongr
      _ = (D * ‖q0‖ / 2) / (k : ℝ) ^ 2 := by ring
      _ ≤ (D * ‖q0‖ / 2) / (k : ℝ) := div_le_div_of_nonneg_left (by positivity) hk_pos hk_sq
  have hT5 : |I_cos - I_shift| ≤ (D * ‖q0‖) / (k : ℝ) := by
    have hi_c : IntervalIntegrable (fun t ↦ Real.cos (2 * (k : ℝ) * Real.pi * t) * q0 t)
        volume 0 1 := by
      simpa only [add_zero] using intervalIntegrable_cos_affine_mul_l2 q0 (2 * (k : ℝ) * Real.pi) 0
    have hi_s : IntervalIntegrable (fun t ↦
        Real.cos (2 * (k : ℝ) * Real.pi * t - δ * (1 - 2 * t)) * q0 t) volume 0 1 := by
      simpa only [show ∀ t, 2 * (k : ℝ) * Real.pi * t - δ * (1 - 2 * t) =
        (2 * (k : ℝ) * Real.pi + 2 * δ) * t + (-δ) from fun t ↦ by ring] using
        intervalIntegrable_cos_affine_mul_l2 q0 (2 * (k : ℝ) * Real.pi + 2 * δ) (-δ)
    rw [show I_cos - I_shift = ∫ t in (0 : ℝ)..1,
        (Real.cos (2 * (k : ℝ) * Real.pi * t) -
          Real.cos (2 * (k : ℝ) * Real.pi * t - δ * (1 - 2 * t))) * q0 t by
      dsimp only [I_cos, I_shift]; rw [← intervalIntegral.integral_sub hi_c hi_s]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring]
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(Real.cos (2 * (k : ℝ) * Real.pi * t) -
          Real.cos (2 * (k : ℝ) * Real.pi * t - δ * (1 - 2 * t))) * q0 t| ≤
          (D / (k : ℝ)) * |q0 t| := fun t ht ↦ by
      have hcos_lip := Real.abs_cos_sub_cos_le (2 * (k : ℝ) * Real.pi * t)
        (2 * (k : ℝ) * Real.pi * t - δ * (1 - 2 * t))
      rw [show 2 * (k : ℝ) * Real.pi * t - (2 * (k : ℝ) * Real.pi * t - δ * (1 - 2 * t)) =
          δ * (1 - 2 * t) by ring, abs_mul] at hcos_lip
      have h12t : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hcos_lip.trans ((mul_le_of_le_one_right (abs_nonneg _) h12t).trans hδ_bd)) (abs_nonneg _)
    calc |∫ t in (0 : ℝ)..1, (Real.cos (2 * (k : ℝ) * Real.pi * t) -
            Real.cos (2 * (k : ℝ) * Real.pi * t - δ * (1 - 2 * t))) * q0 t|
      _ ≤ ∫ t in (0 : ℝ)..1, |(Real.cos (2 * (k : ℝ) * Real.pi * t) -
            Real.cos (2 * (k : ℝ) * Real.pi * t - δ * (1 - 2 * t))) * q0 t| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, (D / (k : ℝ)) * |q0 t| :=
          intervalIntegral.integral_mono_on zero_le_one
            ((hi_c.sub hi_s).congr fun t _ ↦ by ring).norm
            ((intervalIntegrable_of_l2Unit q0).norm.const_mul _) hpt
      _ = (D / (k : ℝ)) * ∫ t in (0 : ℝ)..1, |q0 t| := intervalIntegral.integral_const_mul _ _
      _ ≤ (D / (k : ℝ)) * ‖q0‖ := mul_le_mul_of_nonneg_left (l2Unit_l1_norm_le q0) (by positivity)
      _ = (D * ‖q0‖) / (k : ℝ) := by ring
  have hsum_err : |(μ ^ 2 - ((k : ℝ) * Real.pi) ^ 2) +
      ∫ t in (0 : ℝ)..1, q t * Real.cos (2 * (k : ℝ) * Real.pi * t)| ≤ C / (k : ℝ) := by
    rw [hα_split]
    let A₁ := 2 * (k : ℝ) * Real.pi * S
    let A₂ := 2 * (k : ℝ) * Real.pi * (δ - Real.sin δ)
    let A₃ := (1 - (k : ℝ) * Real.pi / μ) * I_shift
    have htri : |A₁ + A₂ + δ ^ 2 + A₃ + (I_cos - I_shift)| ≤
        |A₁| + |A₂| + |δ ^ 2| + |A₃| + |I_cos - I_shift| := by
      linarith [abs_add_le (A₁ + A₂ + δ ^ 2 + A₃) (I_cos - I_shift),
        abs_add_le (A₁ + A₂ + δ ^ 2) A₃, abs_add_le (A₁ + A₂) (δ ^ 2), abs_add_le A₁ A₂]
    exact htri.trans ((by linarith : |A₁| + |A₂| + |δ ^ 2| + |A₃| + |I_cos - I_shift| ≤
      (Real.pi * C0 / 2) / (k : ℝ) + (2 * Real.pi * D ^ 2) / (k : ℝ) + D ^ 2 / (k : ℝ) +
        (D * ‖q0‖ / 2) / (k : ℝ) + (D * ‖q0‖) / (k : ℝ)).trans_eq (by dsimp only [C]; ring))
  let J := ∫ t in (0 : ℝ)..1, q t * Real.cos (2 * (k : ℝ) * Real.pi * t)
  have htri_J : |μ ^ 2 - ((k : ℝ) * Real.pi) ^ 2| ≤
      |(μ ^ 2 - ((k : ℝ) * Real.pi) ^ 2) + J| + |J| := by
    simpa only [sub_zero, sub_neg_eq_add, abs_neg] using
      abs_sub_le (μ ^ 2 - ((k : ℝ) * Real.pi) ^ 2) (-J) 0
  linarith [htri_J, hsum_err]

private lemma summable_cos_integral_sq (q : L2Unit ℝ) :
    Summable fun k : ℕ ↦ (∫ t in (0 : ℝ)..1, q t * Real.cos (2 * (k : ℝ) * Real.pi * t)) ^ 2 := by
  let f : ℝ → ℝ := ⇑q
  have hq_mem : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have h : MemLp f 2 unitIntervalMeasure := Lp.memLp q
    rwa [unitIntervalMeasure_def] at h
  let q' : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := hq_mem.toLp f
  have hbessel : Summable fun k : ℕ ↦ ⟪q', evenCosineModeLp k⟫_ℝ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using
      orthonormal_evenCosineModeLp.inner_products_summable q'
  have hterm_eq : ∀ k : ℕ, 1 ≤ k →
      (∫ t in (0 : ℝ)..1, q t * Real.cos (2 * (k : ℝ) * Real.pi * t)) ^ 2 =
        (1 / 2 : ℝ) * ⟪q', evenCosineModeLp k⟫_ℝ ^ 2 := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have hinner : ⟪q', evenCosineModeLp k⟫_ℝ =
        Real.sqrt 2 * ∫ t in (0 : ℝ)..1, q t * Real.cos (2 * (k : ℝ) * Real.pi * t) := by
      rw [MeasureTheory.L2.inner_def]
      have hae : (fun t ↦ ⟪q' t, evenCosineModeLp k t⟫_ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
          fun t ↦ Real.sqrt 2 * (q t * Real.cos (2 * (k : ℝ) * Real.pi * t)) := by
        filter_upwards [hq_mem.coeFn_toLp, coeFn_evenCosineModeLp k] with t hqt hkt
        rw [hqt, hkt, evenCosineMode_of_ne_zero hk0, Real.inner_apply]; ring
      rw [integral_congr_ae hae, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
    rw [hinner, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hshift : Summable fun k : ℕ ↦
      (∫ t in (0 : ℝ)..1, q t * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * Real.pi * t)) ^ 2 :=
    (((summable_nat_add_iff 1).mpr hbessel).mul_left (1 / 2)).congr
      fun k ↦ (hterm_eq (k + 1) (by omega)).symm
  exact (summable_nat_add_iff 1).mp hshift

/-- **Dirichlet eigenvalue asymptotic with `ℓ²` remainder**:
there exist `K₀ ≥ 1`, an eventually strictly increasing sequence of Dirichlet eigenvalues
`lamSeq k` for `k ≥ K₀`, and `C ≥ 0` such that
`α k = lamSeq k - (k π)² - ∫₀¹ q` satisfies
`|α k| ≤ |∫₀¹ q(t) cos(2kπt) dt| + C / k` for `k ≥ K₀` and `Summable (fun k ↦ (α k) ^ 2)`. -/
theorem exists_dirichletEigenvalueSeq_asymptotic (q : L2Unit ℝ) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∃ lamSeq : ℕ → ℝ, ∃ C : ℝ, 0 ≤ C ∧
      let α : ℕ → ℝ := fun k ↦ lamSeq k - ((k : ℝ) * Real.pi) ^ 2 - ∫ t in (0 : ℝ)..1, q t
      (∀ k ≥ K₀,
        IsSchrodingerDirichletEigenpair (⇑q) (lamSeq k) (schrodingerY2 q (lamSeq k)) ∧
        lamSeq k < lamSeq (k + 1) ∧
        |α k| ≤ |∫ t in (0 : ℝ)..1, q t * Real.cos (2 * (k : ℝ) * Real.pi * t)| + C / (k : ℝ)) ∧
      Summable (fun k : ℕ ↦ (α k) ^ 2) := by
  classical
  obtain ⟨K₀, hK₀, hspec⟩ := exists_dirichletEigenvalue_near_sq_pi q
  let qbar : ℝ := ∫ t in (0 : ℝ)..1, q t
  let q0 : L2Unit ℝ := q - constL2Unit qbar
  let C0 : ℝ := ‖q0‖ ^ 2 * Real.exp ‖q0‖
  let μSeq : ℕ → ℝ := fun k ↦
    if hk : K₀ ≤ k then (hspec k hk).choose else (k : ℝ) * Real.pi
  let lamSeq : ℕ → ℝ := fun k ↦ (μSeq k) ^ 2 + qbar
  let α : ℕ → ℝ := fun k ↦ lamSeq k - ((k : ℝ) * Real.pi) ^ 2 - qbar
  have hμ_mem : ∀ k, K₀ ≤ k →
      μSeq k ∈ Set.Icc ((k : ℝ) * Real.pi - Real.pi / 4) ((k : ℝ) * Real.pi + Real.pi / 4) := by
    intro k hk; dsimp only [μSeq]; split_ifs; exact (hspec k hk).choose_spec.1
  have hμ_eig : ∀ k, K₀ ≤ k →
      IsSchrodingerDirichletEigenpair (⇑q) (lamSeq k) (schrodingerY2 q (lamSeq k)) := by
    intro k hk; dsimp only [lamSeq, μSeq]; split_ifs; exact (hspec k hk).choose_spec.2
  let D : ℝ := (Real.pi / 4) * (‖q0‖ / 2 + C0)
  let C : ℝ := Real.pi * C0 / 2 + 2 * Real.pi * D ^ 2 + D ^ 2 + 3 * D * ‖q0‖ / 2
  have hC0 : 0 ≤ C := by positivity
  have hα_bd : ∀ k ≥ K₀,
      |α k| ≤ |∫ t in (0 : ℝ)..1, q t * Real.cos (2 * (k : ℝ) * Real.pi * t)| + C / (k : ℝ) := by
    intro k hk
    have hbd := dirichletEigenvalue_alpha_bound q (hK₀.trans hk) (hμ_mem k hk)
      ((isSchrodingerDirichletEigenpair_schrodingerY2_iff q (lamSeq k)).mp (hμ_eig k hk))
    have hα_eq : α k = (μSeq k) ^ 2 - ((k : ℝ) * Real.pi) ^ 2 := by
      dsimp only [α, lamSeq]; ring
    rwa [hα_eq]
  have hmono : ∀ k ≥ K₀, lamSeq k < lamSeq (k + 1) := by
    intro k hk
    have h1 := hμ_mem k hk
    have h2 := hμ_mem (k + 1) (by omega)
    have hμk_pos : 0 < μSeq k := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (hK₀.trans hk)
      nlinarith [Real.pi_gt_three, h1.1]
    have hμ_lt : μSeq k < μSeq (k + 1) := by
      have : (k : ℝ) * Real.pi + Real.pi / 4 < ((k + 1 : ℕ) : ℝ) * Real.pi - Real.pi / 4 := by
        push_cast; linarith [Real.pi_pos]
      linarith [h1.2, h2.1]
    have hsq : (μSeq k) ^ 2 < (μSeq (k + 1)) ^ 2 := sq_lt_sq' (by linarith) hμ_lt
    dsimp only [lamSeq]; linarith
  have hsumm_cos := summable_cos_integral_sq q
  have hsumm_inv : Summable fun k : ℕ ↦ (C / (k : ℝ)) ^ 2 :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (C ^ 2)).congr fun k ↦ by
      rcases eq_or_ne k 0 with rfl | hk <;> [simp; ring]
  have hsumm_alpha : Summable fun k : ℕ ↦ (α k) ^ 2 := by
    let cTerm : ℕ → ℝ := fun k ↦ |∫ t in (0 : ℝ)..1, q t * Real.cos (2 * (k : ℝ) * Real.pi * t)|
    have hsum_maj : Summable fun k : ℕ ↦
        2 * (cTerm (k + K₀)) ^ 2 + 2 * (C / ((k + K₀ : ℕ) : ℝ)) ^ 2 := by
      simpa only [cTerm, sq_abs] using
        (((summable_nat_add_iff K₀).mpr hsumm_cos).mul_left 2).add
          (((summable_nat_add_iff K₀).mpr hsumm_inv).mul_left 2)
    have hshift_le : Summable fun k : ℕ ↦ (α (k + K₀)) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hsum_maj
      have hsq : (α (k + K₀)) ^ 2 ≤ (cTerm (k + K₀) + C / ((k + K₀ : ℕ) : ℝ)) ^ 2 := by
        rw [← sq_abs (α (k + K₀))]
        exact pow_le_pow_left₀ (abs_nonneg _) (hα_bd (k + K₀) (by omega)) 2
      exact hsq.trans (by nlinarith [sq_nonneg (cTerm (k + K₀) - C / ((k + K₀ : ℕ) : ℝ))])
    exact (summable_nat_add_iff K₀).mp hshift_le
  exact ⟨K₀, hK₀, lamSeq, C, hC0, fun k hk ↦ ⟨hμ_eig k hk, hmono k hk, hα_bd k hk⟩, hsumm_alpha⟩

/-- **`O(1/k)` decay of even cosine Fourier coefficients** for `C¹` potentials on `[0, 1]` via
integration by parts. -/
theorem abs_cos_coeff_le_of_hasDerivAt {q q' : ℝ → ℝ}
    (hq : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt q (q' t) t)
    (hq' : IntervalIntegrable q' volume 0 1) {k : ℕ} (hk : 1 ≤ k) :
    |∫ t in (0 : ℝ)..1, q t * Real.cos (2 * (k : ℝ) * Real.pi * t)| ≤
      (∫ t in (0 : ℝ)..1, |q' t|) / (2 * Real.pi * (k : ℝ)) := by
  let c : ℝ := 2 * (k : ℝ) * Real.pi
  have hc_pos : 0 < c := by positivity
  have hcos_d : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Real.sin (c * s) / c) (Real.cos (c * t)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    refine (((Real.hasDerivAt_sin _).comp t hlin).div_const c).congr_deriv ?_
    field_simp [hc_pos.ne']
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht ↦ hq t (by rwa [Set.uIcc_of_le zero_le_one] at ht)) hcos_d hq'
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
  have hsin1 : Real.sin (c * 1) = 0 := by
    rw [mul_one, show c = ((2 * k : ℕ) : ℝ) * Real.pi by dsimp only [c]; push_cast; ring,
      Real.sin_nat_mul_pi]
  have hsin0 : Real.sin (c * 0) = 0 := by simp
  rw [hsin1, hsin0, zero_div, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have heq : ∫ t in (0 : ℝ)..1, q t * Real.cos (2 * (k : ℝ) * Real.pi * t) =
      -(∫ t in (0 : ℝ)..1, q' t * (Real.sin (c * t) / c)) := hibp
  rw [heq, abs_neg]
  have hcont_sin : IntervalIntegrable (fun t ↦ q' t * (Real.sin (c * t) / c)) volume 0 1 := by
    refine hq'.mul_continuousOn
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const c).continuousOn
  calc |∫ t in (0 : ℝ)..1, q' t * (Real.sin (c * t) / c)|
    _ ≤ ∫ t in (0 : ℝ)..1, |q' t * (Real.sin (c * t) / c)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, |q' t| / c :=
        intervalIntegral.integral_mono_on zero_le_one hcont_sin.norm (hq'.norm.div_const c)
          fun t _ ↦ by
            rw [abs_mul, abs_div, abs_of_pos hc_pos, div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)) (abs_nonneg _)
    _ = (∫ t in (0 : ℝ)..1, |q' t|) / (2 * Real.pi * (k : ℝ)) := by
        rw [intervalIntegral.integral_div]; dsimp only [c]; ring_nf

/-- **Relative precision bound for the tenth Dirichlet eigenvalue**: when
`|λ - (10π)²| ≤ 1/10`, the relative perturbation satisfies `1/10 / (10π)² < 1/9800` and
`|λ - (10π)²| / (10π)² < 1/9800`. -/
theorem tenth_eigenvalue_precision_lt {lam : ℝ}
    (h : |lam - (10 * Real.pi) ^ 2| ≤ 1 / 10) :
    1 / 10 / (10 * Real.pi) ^ 2 < 1 / 9800 ∧
      |lam - (10 * Real.pi) ^ 2| / (10 * Real.pi) ^ 2 < 1 / 9800 := by
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hsq : 980 < (10 * Real.pi) ^ 2 := by nlinarith
  have h1 : 1 / 10 / (10 * Real.pi) ^ 2 < 1 / 9800 := by
    rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact ⟨h1, (div_le_div_of_nonneg_right h (by positivity)).trans_lt h1⟩

end HighEnergyAsymptotics

end Papers.arxiv_2202_08191
