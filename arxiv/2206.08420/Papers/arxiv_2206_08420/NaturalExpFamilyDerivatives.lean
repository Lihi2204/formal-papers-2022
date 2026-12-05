module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Jeremias Knoblauch,
   François-Xavier Briol, Chris. J. Oates, "Generalised Bayesian Inference for Discrete
   Intractable Likelihood", arXiv:2206.08420 (v2), https://arxiv.org/abs/2206.08420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08420.Calibration
public import Papers.arxiv_2206_08420.ExpFamilyExamples

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Calibration Derivatives for Natural Exponential Families (`apx:example_2`)

Formalizes Appendix E.2 (`apx:example_2`, `supplement_text.tex:910-943`) computing exact gradients,
Euclidean Hessians, Hessian traces (`laplacianTrace`), and `optimalBeta` formulas for natural
exponential family models (`η = id`) under standard Lean axioms for `arXiv:2206.08420v2`.
-/

public section

namespace Papers.arxiv_2206_08420

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology

universe u

section ExpFamilyAppendixE2

variable {d k : ℕ} {S : Fin d → Type u}
variable [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]

/-- Outer product $v \otimes w \in \mathbb{R}^{\iota \times \iota}$ (`supplement_text.tex:929`). -/
def vecOuterProd {ι : Type*} (v w : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun a b ↦ v a * w b

/-- Unfolding equation for `vecOuterProd`. -/
theorem vecOuterProd_def {ι : Type*} (v w : EuclideanSpace ℝ ι) :
    vecOuterProd v w = Matrix.of fun a b ↦ v a * w b := by rfl

/-- Entrywise evaluation of `vecOuterProd`. -/
@[simp] theorem vecOuterProd_apply {ι : Type*} (v w : EuclideanSpace ℝ ι)
    (a b : ι) : vecOuterProd v w a b = v a * w b := by rfl

/-- Trace of the self outer product $v \otimes v$ equals `‖v‖ ^ 2`. -/
theorem trace_vecOuterProd_self {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) : (vecOuterProd v v).trace = ‖v‖ ^ 2 := by
  rw [Matrix.trace, EuclideanSpace.real_norm_sq_eq]
  simp [Matrix.diag, vecOuterProd_apply, sq]

/-- For a $C^2$ scalar function on `EuclideanSpace ℝ ι`, `laplacianTrace` equals the matrix trace
of `euclideanHessian`. -/
theorem laplacianTrace_eq_trace_euclideanHessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {θ : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f θ) :
    laplacianTrace f θ = (euclideanHessian f θ).trace := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) θ :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
  rw [laplacianTrace_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag, euclideanHessian_apply_eq_fderiv_eval hf' i i]

private lemma hasFDerivAt_exp_inner_add (v : EuclideanSpace ℝ (Fin k)) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (fun ϑ ↦ Real.exp (⟪ϑ, v⟫_ℝ + c))
      ((Real.exp (⟪θ, v⟫_ℝ + c)) • (innerSL ℝ v)) θ := by
  have h0 : HasFDerivAt (fun ϑ ↦ (innerSL ℝ v) ϑ + c) (innerSL ℝ v) θ :=
    (innerSL ℝ v).hasFDerivAt.add_const c
  refine (h0.congr_of_eventuallyEq (.of_forall fun ϑ ↦ ?_)).exp
  dsimp only; rw [innerSL_apply_apply, real_inner_comm]

private lemma contDiffAt_exp_inner_add (v : EuclideanSpace ℝ (Fin k)) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin k)) :
    ContDiffAt ℝ 2 (fun ϑ ↦ Real.exp (⟪ϑ, v⟫_ℝ + c)) θ := by
  have h0 : ContDiffAt ℝ 2 (fun ϑ ↦ Real.exp ((innerSL ℝ v) ϑ + c)) θ :=
    ((((innerSL ℝ v).contDiff (n := 2)).add (contDiff_const (c := c))).exp).contDiffAt
  refine h0.congr_of_eventuallyEq (.of_forall fun ϑ ↦ ?_)
  dsimp only; rw [innerSL_apply_apply, real_inner_comm]

private lemma hasFDerivAt_fderiv_exp_inner_add (v : EuclideanSpace ℝ (Fin k)) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (fderiv ℝ (fun ϑ ↦ Real.exp (⟪ϑ, v⟫_ℝ + c)))
      (((Real.exp (⟪θ, v⟫_ℝ + c)) • (innerSL ℝ v)).smulRight (innerSL ℝ v)) θ := by
  have hev : fderiv ℝ (fun ϑ ↦ Real.exp (⟪ϑ, v⟫_ℝ + c)) =ᶠ[𝓝 θ]
      fun ϑ ↦ (Real.exp (⟪ϑ, v⟫_ℝ + c)) • (innerSL ℝ v) :=
    Filter.Eventually.of_forall fun ϑ ↦ (hasFDerivAt_exp_inner_add v c ϑ).fderiv
  exact ((hasFDerivAt_exp_inner_add v c θ).smul_const (innerSL ℝ v)).congr_of_eventuallyEq hev

private lemma inner_single_one (v : EuclideanSpace ℝ (Fin k)) (a : Fin k) :
    ⟪v, EuclideanSpace.single a (1 : ℝ)⟫_ℝ = v a := by
  simp [PiLp.inner_apply, EuclideanSpace.single]

private lemma gradVec_exp_inner_add (v : EuclideanSpace ℝ (Fin k)) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin k)) :
    gradVec (fun ϑ ↦ Real.exp (⟪ϑ, v⟫_ℝ + c)) θ = Real.exp (⟪θ, v⟫_ℝ + c) • v := by
  ext a
  rw [gradVec_apply, (hasFDerivAt_exp_inner_add v c θ).fderiv, smul_apply, smul_eq_mul,
    innerSL_apply_apply, inner_single_one, PiLp.smul_apply, smul_eq_mul]

private lemma euclideanHessian_exp_inner_add (v : EuclideanSpace ℝ (Fin k)) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin k)) :
    euclideanHessian (fun ϑ ↦ Real.exp (⟪ϑ, v⟫_ℝ + c)) θ =
      Real.exp (⟪θ, v⟫_ℝ + c) • vecOuterProd v v := by
  ext a b
  rw [euclideanHessian_apply, (hasFDerivAt_fderiv_exp_inner_add v c θ).fderiv,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    innerSL_apply_apply, innerSL_apply_apply, inner_single_one, inner_single_one,
    Matrix.smul_apply, smul_eq_mul, vecOuterProd_apply, mul_assoc]

/-- Exact gradient of $r_{j+}(\bm{x}, \theta)$ (`supplement_text.tex:926`) for
$\eta(\theta) = \theta$. -/
theorem gradVec_rPlus_expFamilyUnnorm (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ)
    (j : Fin d) (x : X S) (θ : EuclideanSpace ℝ (Fin k)) :
    gradVec (rPlus (expFamilyUnnorm id T b) j x) θ =
      rPlus (expFamilyUnnorm id T b) j x θ • TPlus T j x := by
  have heq : rPlus (expFamilyUnnorm id T b) j x =
      fun ϑ ↦ Real.exp (⟪ϑ, TPlus T j x⟫_ℝ + bPlus b j x) :=
    funext fun ϑ ↦ rPlus_expFamilyUnnorm id T b j x ϑ
  conv_lhs => rw [heq, gradVec_exp_inner_add]
  rw [← congr_fun heq θ]

/-- Exact Euclidean Hessian of $r_{j+}(\bm{x}, \theta)$ (`supplement_text.tex:927`) for
$\eta(\theta) = \theta$. -/
theorem euclideanHessian_rPlus_expFamilyUnnorm (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ)
    (j : Fin d) (x : X S) (θ : EuclideanSpace ℝ (Fin k)) :
    euclideanHessian (rPlus (expFamilyUnnorm id T b) j x) θ =
      rPlus (expFamilyUnnorm id T b) j x θ • vecOuterProd (TPlus T j x) (TPlus T j x) := by
  have heq : rPlus (expFamilyUnnorm id T b) j x =
      fun ϑ ↦ Real.exp (⟪ϑ, TPlus T j x⟫_ℝ + bPlus b j x) :=
    funext fun ϑ ↦ rPlus_expFamilyUnnorm id T b j x ϑ
  conv_lhs => rw [heq, euclideanHessian_exp_inner_add]
  rw [← congr_fun heq θ]

/-- Exact gradient of $r_{j-}(\bm{x}, \theta)$ (`supplement_text.tex:924`) for
$\eta(\theta) = \theta$. -/
theorem gradVec_rMinus_expFamilyUnnorm (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ)
    (j : Fin d) (x : X S) (θ : EuclideanSpace ℝ (Fin k)) :
    gradVec (rMinus (expFamilyUnnorm id T b) j x) θ =
      rMinus (expFamilyUnnorm id T b) j x θ • TMinus T j x := by
  by_cases h : ∀ i, (coordMinus j (embedX x) i).isSome
  · let y : X S := fun i ↦ (coordMinus j (embedX x) i).get (h i)
    have heq : rMinus (expFamilyUnnorm id T b) j x =
        fun ϑ ↦ Real.exp (⟪ϑ, TMinus T j x⟫_ℝ + (b y - b x)) := funext fun ϑ ↦ by
      rw [rMinus_expFamilyUnnorm, bMinusExp_eq_exp_of_isSome b h, ← Real.exp_add]; rfl
    conv_lhs => rw [heq, gradVec_exp_inner_add]
    rw [← congr_fun heq θ]
  · have hzero : rMinus (expFamilyUnnorm id T b) j x = fun _ ↦ 0 :=
      funext fun ϑ ↦ by rw [rMinus_expFamilyUnnorm, bMinusExp_eq_zero_of_not_isSome b h, mul_zero]
    rw [hzero, TMinus_eq_zero_of_not_isSome T h]
    ext a; simp [gradVec_apply]

/-- Exact Euclidean Hessian of $r_{j-}(\bm{x}, \theta)$ (`supplement_text.tex:925`) for
$\eta(\theta) = \theta$. -/
theorem euclideanHessian_rMinus_expFamilyUnnorm (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ)
    (j : Fin d) (x : X S) (θ : EuclideanSpace ℝ (Fin k)) :
    euclideanHessian (rMinus (expFamilyUnnorm id T b) j x) θ =
      rMinus (expFamilyUnnorm id T b) j x θ • vecOuterProd (TMinus T j x) (TMinus T j x) := by
  by_cases h : ∀ i, (coordMinus j (embedX x) i).isSome
  · let y : X S := fun i ↦ (coordMinus j (embedX x) i).get (h i)
    have heq : rMinus (expFamilyUnnorm id T b) j x =
        fun ϑ ↦ Real.exp (⟪ϑ, TMinus T j x⟫_ℝ + (b y - b x)) := funext fun ϑ ↦ by
      rw [rMinus_expFamilyUnnorm, bMinusExp_eq_exp_of_isSome b h, ← Real.exp_add]; rfl
    conv_lhs => rw [heq, euclideanHessian_exp_inner_add]
    rw [← congr_fun heq θ]
  · have hzero : rMinus (expFamilyUnnorm id T b) j x = fun _ ↦ 0 :=
      funext fun ϑ ↦ by rw [rMinus_expFamilyUnnorm, bMinusExp_eq_zero_of_not_isSome b h, mul_zero]
    rw [hzero, TMinus_eq_zero_of_not_isSome T h]
    ext a b'; simp [euclideanHessian_apply]

private lemma rMinus_sq_eq_exp_of_isSome (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ)
    {j : Fin d} {x : X S} (h : ∀ i, (coordMinus j (embedX x) i).isSome) :
    (fun ϑ ↦ rMinus (expFamilyUnnorm id T b) j x ϑ ^ 2) =
      fun ϑ ↦ Real.exp (⟪ϑ, (2 : ℝ) • TMinus T j x⟫_ℝ +
        2 * (b (fun i ↦ (coordMinus j (embedX x) i).get (h i)) - b x)) := by
  funext ϑ
  rw [rMinus_expFamilyUnnorm, mul_pow, ← Real.exp_nat_mul, bMinusExp_eq_exp_of_isSome b h,
    ← Real.exp_nat_mul, ← Real.exp_add, inner_smul_right]
  push_cast; rfl

private lemma rMinus_sq_eq_zero_of_not_isSome (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ)
    {j : Fin d} {x : X S} (h : ¬ ∀ i, (coordMinus j (embedX x) i).isSome) :
    (fun ϑ ↦ rMinus (expFamilyUnnorm id T b) j x ϑ ^ 2) = fun _ ↦ 0 := by
  funext ϑ
  rw [rMinus_expFamilyUnnorm, bMinusExp_eq_zero_of_not_isSome b h, mul_zero,
    zero_pow (by norm_num)]

/-- Exact gradient of $r_{j-}(\bm{x}, \theta)^2$ (`supplement_text.tex:933-934`) for
$\eta(\theta) = \theta$. -/
theorem gradVec_rMinus_sq_expFamilyUnnorm (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ)
    (j : Fin d) (x : X S) (θ : EuclideanSpace ℝ (Fin k)) :
    gradVec (fun ϑ ↦ rMinus (expFamilyUnnorm id T b) j x ϑ ^ 2) θ =
      (2 * rMinus (expFamilyUnnorm id T b) j x θ ^ 2) • TMinus T j x := by
  by_cases h : ∀ i, (coordMinus j (embedX x) i).isSome
  · have heq := rMinus_sq_eq_exp_of_isSome T b h
    conv_lhs => rw [heq, gradVec_exp_inner_add]
    rw [← congr_fun heq θ, smul_smul, mul_comm _ (2 : ℝ)]
  · rw [rMinus_sq_eq_zero_of_not_isSome T b h, TMinus_eq_zero_of_not_isSome T h]
    ext a; simp [gradVec_apply]

/-- Exact Euclidean Hessian of $r_{j-}(\bm{x}, \theta)^2$ (`supplement_text.tex:940-941`) for
$\eta(\theta) = \theta$. -/
theorem euclideanHessian_rMinus_sq_expFamilyUnnorm (T : X S → EuclideanSpace ℝ (Fin k))
    (b : X S → ℝ) (j : Fin d) (x : X S) (θ : EuclideanSpace ℝ (Fin k)) :
    euclideanHessian (fun ϑ ↦ rMinus (expFamilyUnnorm id T b) j x ϑ ^ 2) θ =
      (4 * rMinus (expFamilyUnnorm id T b) j x θ ^ 2) •
        vecOuterProd (TMinus T j x) (TMinus T j x) := by
  by_cases h : ∀ i, (coordMinus j (embedX x) i).isSome
  · have heq := rMinus_sq_eq_exp_of_isSome T b h
    conv_lhs => rw [heq, euclideanHessian_exp_inner_add]
    rw [← congr_fun heq θ]
    ext a b'; simp only [Matrix.smul_apply, smul_eq_mul, vecOuterProd_apply, PiLp.smul_apply]
    ring
  · rw [rMinus_sq_eq_zero_of_not_isSome T b h, TMinus_eq_zero_of_not_isSome T h]
    ext a b'; simp [euclideanHessian_apply]

private lemma rPlus_expFamilyUnnorm_contDiffAt (T : X S → EuclideanSpace ℝ (Fin k))
    (b : X S → ℝ) (j : Fin d) (x : X S) (θ : EuclideanSpace ℝ (Fin k)) :
    ContDiffAt ℝ 2 (rPlus (expFamilyUnnorm id T b) j x) θ := by
  have heq : rPlus (expFamilyUnnorm id T b) j x =
      fun ϑ ↦ Real.exp (⟪ϑ, TPlus T j x⟫_ℝ + bPlus b j x) :=
    funext fun ϑ ↦ rPlus_expFamilyUnnorm id T b j x ϑ
  rw [heq]; exact contDiffAt_exp_inner_add _ _ _

private lemma rMinus_sq_expFamilyUnnorm_contDiffAt (T : X S → EuclideanSpace ℝ (Fin k))
    (b : X S → ℝ) (j : Fin d) (x : X S) (θ : EuclideanSpace ℝ (Fin k)) :
    ContDiffAt ℝ 2 (fun ϑ ↦ rMinus (expFamilyUnnorm id T b) j x ϑ ^ 2) θ := by
  by_cases h : ∀ i, (coordMinus j (embedX x) i).isSome
  · rw [rMinus_sq_eq_exp_of_isSome T b h]; exact contDiffAt_exp_inner_add _ _ _
  · rw [rMinus_sq_eq_zero_of_not_isSome T b h]; exact contDiffAt_const

private lemma dfdLoss_expFamily_eventuallyEq (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ)
    (data : ℕ → X S) (n : ℕ) {θ : EuclideanSpace ℝ (Fin k)}
    (hZ : ∀ᶠ ϑ in 𝓝 θ, expFamilyPartition id T b ϑ ≠ 0) :
    (fun ϑ ↦ empiricalDFDLoss (expFamilyPMF id T b ϑ) data n) =ᶠ[𝓝 θ]
      fun ϑ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, ∑ j : Fin d,
        (1 - 2 * rPlus (expFamilyUnnorm id T b) j (data m) ϑ +
          rMinus (expFamilyUnnorm id T b) j (data m) ϑ ^ 2) := by
  filter_upwards [hZ] with ϑ hZϑ
  rw [empiricalDFDLoss_apply]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [empiricalDFDIntegrand_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : expFamilyPMF id T b ϑ (data m) / expFamilyPMF id T b ϑ (coordPlusX j (data m)) =
      rPlus (expFamilyUnnorm id T b) j (data m) ϑ := by
    rw [← rPlus_apply (expFamilyPMF id T b), expFamilyPMF_def,
      rPlus_div (expFamilyUnnorm id T b) _ j (data m) hZϑ]
  have h2 : extZero (expFamilyPMF id T b ϑ) (coordMinus j (embedX (data m))) /
      expFamilyPMF id T b ϑ (data m) = rMinus (expFamilyUnnorm id T b) j (data m) ϑ := by
    rw [← rMinus_apply (expFamilyPMF id T b), expFamilyPMF_def,
      rMinus_div (expFamilyUnnorm id T b) _ j (data m) hZϑ]
  rw [h1, h2]

private lemma dfdLoss_expFamily_term_differentiableAt (T : X S → EuclideanSpace ℝ (Fin k))
    (b : X S → ℝ) (x : X S) (j : Fin d) (θ : EuclideanSpace ℝ (Fin k)) :
    DifferentiableAt ℝ (fun ϑ ↦
      1 - 2 * rPlus (expFamilyUnnorm id T b) j x ϑ +
        rMinus (expFamilyUnnorm id T b) j x ϑ ^ 2) θ :=
  ((differentiableAt_const _).sub
      (((rPlus_expFamilyUnnorm_contDiffAt T b j x θ).differentiableAt (by simp)).const_mul 2)).add
    ((rMinus_sq_expFamilyUnnorm_contDiffAt T b j x θ).differentiableAt (by simp))

private lemma dfdLoss_expFamily_term_contDiffAt (T : X S → EuclideanSpace ℝ (Fin k))
    (b : X S → ℝ) (x : X S) (j : Fin d) (θ : EuclideanSpace ℝ (Fin k)) :
    ContDiffAt ℝ 2 (fun ϑ ↦
      1 - 2 * rPlus (expFamilyUnnorm id T b) j x ϑ +
        rMinus (expFamilyUnnorm id T b) j x ϑ ^ 2) θ :=
  (contDiffAt_const.sub ((rPlus_expFamilyUnnorm_contDiffAt T b j x θ).const_smul (2 : ℝ))).add
    (rMinus_sq_expFamilyUnnorm_contDiffAt T b j x θ)

/-- Exact gradient of `empiricalDFDLoss (expFamilyPMF id T b ·) data n`
(`supplement_text.tex:934`) when `expFamilyPartition id T b` is locally nonzero near `θ`. -/
theorem gradVec_empiricalDFDLoss_expFamily (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ)
    (data : ℕ → X S) (n : ℕ) {θ : EuclideanSpace ℝ (Fin k)}
    (hZ : ∀ᶠ ϑ in 𝓝 θ, expFamilyPartition id T b ϑ ≠ 0) :
    gradVec (fun ϑ ↦ empiricalDFDLoss (expFamilyPMF id T b ϑ) data n) θ =
      ((2 : ℝ) / n) • ∑ m ∈ Finset.range n, ∑ j : Fin d,
        (rMinus (expFamilyUnnorm id T b) j (data m) θ ^ 2 • TMinus T j (data m) -
          rPlus (expFamilyUnnorm id T b) j (data m) θ • TPlus T j (data m)) := by
  rw [gradVec_congr_nhds (dfdLoss_expFamily_eventuallyEq T b data n hZ)]
  have hfdiff : ∀ m ∈ Finset.range n, ∀ j ∈ Finset.univ,
      DifferentiableAt ℝ (fun ϑ ↦
        1 - 2 * rPlus (expFamilyUnnorm id T b) j (data m) ϑ +
          rMinus (expFamilyUnnorm id T b) j (data m) ϑ ^ 2) θ :=
    fun m _ j _ ↦ dfdLoss_expFamily_term_differentiableAt T b (data m) j θ
  have hsum_diff : ∀ m ∈ Finset.range n,
      DifferentiableAt ℝ (fun ϑ ↦ ∑ j : Fin d,
        (1 - 2 * rPlus (expFamilyUnnorm id T b) j (data m) ϑ +
          rMinus (expFamilyUnnorm id T b) j (data m) ϑ ^ 2)) θ :=
    fun m hm ↦ DifferentiableAt.fun_sum fun j hj ↦ hfdiff m hm j hj
  ext a
  rw [gradVec_apply, fderiv_const_mul (DifferentiableAt.fun_sum hsum_diff) (n : ℝ)⁻¹,
    smul_apply, smul_eq_mul, fderiv_fun_sum hsum_diff, sum_apply,
    PiLp.smul_apply, smul_eq_mul]
  have hterm : ∀ m ∈ Finset.range n,
      (fderiv ℝ (fun ϑ ↦ ∑ j : Fin d, (1 - 2 * rPlus (expFamilyUnnorm id T b) j (data m) ϑ +
        rMinus (expFamilyUnnorm id T b) j (data m) ϑ ^ 2)) θ) (EuclideanSpace.single a 1) =
      2 * ∑ j : Fin d,
        (rMinus (expFamilyUnnorm id T b) j (data m) θ ^ 2 * TMinus T j (data m) a -
          rPlus (expFamilyUnnorm id T b) j (data m) θ * TPlus T j (data m) a) := by
    intro m hm
    rw [fderiv_fun_sum (hfdiff m hm), sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrp := (rPlus_expFamilyUnnorm_contDiffAt T b j (data m) θ).differentiableAt (by simp)
    have hrm := (rMinus_sq_expFamilyUnnorm_contDiffAt T b j (data m) θ).differentiableAt (by simp)
    have hd : fderiv ℝ (fun ϑ ↦ 1 - 2 * rPlus (expFamilyUnnorm id T b) j (data m) ϑ +
        rMinus (expFamilyUnnorm id T b) j (data m) ϑ ^ 2) θ =
        0 - (2 : ℝ) • fderiv ℝ (rPlus (expFamilyUnnorm id T b) j (data m)) θ +
          fderiv ℝ (fun ϑ ↦ rMinus (expFamilyUnnorm id T b) j (data m) ϑ ^ 2) θ :=
      (((hasFDerivAt_const (1 : ℝ) θ).sub (hrp.hasFDerivAt.const_mul 2)).add
        hrm.hasFDerivAt).fderiv
    rw [hd, add_apply, sub_apply, zero_apply, zero_sub, smul_apply, smul_eq_mul]
    have hgp := congr_arg (fun v : EuclideanSpace ℝ (Fin k) ↦ v a)
      (gradVec_rPlus_expFamilyUnnorm T b j (data m) θ)
    have hgm := congr_arg (fun v : EuclideanSpace ℝ (Fin k) ↦ v a)
      (gradVec_rMinus_sq_expFamilyUnnorm T b j (data m) θ)
    simp only [gradVec_apply, PiLp.smul_apply, smul_eq_mul] at hgp hgm
    rw [hgp, hgm]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  change (n : ℝ)⁻¹ * (2 * ∑ m ∈ Finset.range n, _) =
    (2 : ℝ) / n * (∑ m ∈ Finset.range n, ∑ j : Fin d,
      (rMinus (expFamilyUnnorm id T b) j (data m) θ ^ 2 • TMinus T j (data m) -
        rPlus (expFamilyUnnorm id T b) j (data m) θ • TPlus T j (data m))).ofLp a
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    div_eq_inv_mul]
  ring

/-- Exact Euclidean Hessian of `empiricalDFDLoss (expFamilyPMF id T b ·) data n`
(`supplement_text.tex:940-941`) when `expFamilyPartition id T b` is locally nonzero near `θ`. -/
theorem euclideanHessian_empiricalDFDLoss_expFamily (T : X S → EuclideanSpace ℝ (Fin k))
    (b : X S → ℝ) (data : ℕ → X S) (n : ℕ) {θ : EuclideanSpace ℝ (Fin k)}
    (hZ : ∀ᶠ ϑ in 𝓝 θ, expFamilyPartition id T b ϑ ≠ 0) :
    euclideanHessian (fun ϑ ↦ empiricalDFDLoss (expFamilyPMF id T b ϑ) data n) θ =
      ((2 : ℝ) / n) • ∑ m ∈ Finset.range n, ∑ j : Fin d,
        ((2 * rMinus (expFamilyUnnorm id T b) j (data m) θ ^ 2) •
            vecOuterProd (TMinus T j (data m)) (TMinus T j (data m)) -
          rPlus (expFamilyUnnorm id T b) j (data m) θ •
            vecOuterProd (TPlus T j (data m)) (TPlus T j (data m))) := by
  have hev := dfdLoss_expFamily_eventuallyEq T b data n hZ
  have hev_fd : fderiv ℝ (fun ϑ ↦ empiricalDFDLoss (expFamilyPMF id T b ϑ) data n) =ᶠ[𝓝 θ]
      fderiv ℝ (fun ϑ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, ∑ j : Fin d,
        (1 - 2 * rPlus (expFamilyUnnorm id T b) j (data m) ϑ +
          rMinus (expFamilyUnnorm id T b) j (data m) ϑ ^ 2)) := hev.fderiv
  have hcd_term : ∀ m j ϑ, ContDiffAt ℝ 2 (fun z ↦
      1 - 2 * rPlus (expFamilyUnnorm id T b) j (data m) z +
        rMinus (expFamilyUnnorm id T b) j (data m) z ^ 2) ϑ :=
    fun m j ϑ ↦ dfdLoss_expFamily_term_contDiffAt T b (data m) j ϑ
  have hfdiff_fd : ∀ m ∈ Finset.range n, ∀ j ∈ Finset.univ,
      DifferentiableAt ℝ (fderiv ℝ fun z ↦
        1 - 2 * rPlus (expFamilyUnnorm id T b) j (data m) z +
          rMinus (expFamilyUnnorm id T b) j (data m) z ^ 2) θ := fun m _ j _ ↦
    ((hcd_term m j θ).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by simp)
  let G : EuclideanSpace ℝ (Fin k) →
      (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) := fun ϑ ↦
    ∑ m ∈ Finset.range n, ∑ j : Fin d,
      fderiv ℝ (fun z ↦ 1 - 2 * rPlus (expFamilyUnnorm id T b) j (data m) z +
        rMinus (expFamilyUnnorm id T b) j (data m) z ^ 2) ϑ
  have hev_out : (fderiv ℝ fun ϑ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, ∑ j : Fin d,
        (1 - 2 * rPlus (expFamilyUnnorm id T b) j (data m) ϑ +
          rMinus (expFamilyUnnorm id T b) j (data m) ϑ ^ 2)) =ᶠ[𝓝 θ]
      fun ϑ ↦ (n : ℝ)⁻¹ • G ϑ :=
    Filter.Eventually.of_forall fun ϑ ↦ by
      have hm_diff : ∀ m ∈ Finset.range n, DifferentiableAt ℝ (fun z ↦ ∑ j : Fin d,
          (1 - 2 * rPlus (expFamilyUnnorm id T b) j (data m) z +
            rMinus (expFamilyUnnorm id T b) j (data m) z ^ 2)) ϑ := fun m _ ↦
        (ContDiffAt.sum fun j _ ↦ hcd_term m j ϑ).differentiableAt (by simp)
      rw [fderiv_const_mul (DifferentiableAt.fun_sum hm_diff), fderiv_fun_sum hm_diff]
      dsimp only [G]; congr 1
      refine Finset.sum_congr rfl fun m _ ↦ fderiv_fun_sum fun j _ ↦
        (hcd_term m j ϑ).differentiableAt (by simp)
  have hG_diff : DifferentiableAt ℝ G θ :=
    DifferentiableAt.fun_sum fun m hm ↦ DifferentiableAt.fun_sum fun j hj ↦ hfdiff_fd m hm j hj
  ext a b'
  rw [euclideanHessian_apply, hev_fd.fderiv_eq, hev_out.fderiv_eq]
  rw [show (fun ϑ ↦ (n : ℝ)⁻¹ • G ϑ) = (n : ℝ)⁻¹ • G from rfl,
    fderiv_const_smul hG_diff (n : ℝ)⁻¹, smul_apply, smul_apply, smul_eq_mul]
  dsimp only [G]
  rw [fderiv_fun_sum fun m hm ↦ DifferentiableAt.fun_sum fun j hj ↦ hfdiff_fd m hm j hj,
    sum_apply, sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ m ∈ Finset.range n,
      ((fderiv ℝ (fun ϑ ↦ ∑ j : Fin d, fderiv ℝ (fun z ↦
        1 - 2 * rPlus (expFamilyUnnorm id T b) j (data m) z +
          rMinus (expFamilyUnnorm id T b) j (data m) z ^ 2) ϑ) θ)
        (EuclideanSpace.single a 1)) (EuclideanSpace.single b' 1) =
      2 * ∑ j : Fin d,
        (2 * rMinus (expFamilyUnnorm id T b) j (data m) θ ^ 2 *
            (TMinus T j (data m) a * TMinus T j (data m) b') -
          rPlus (expFamilyUnnorm id T b) j (data m) θ *
            (TPlus T j (data m) a * TPlus T j (data m) b')) := by
    intro m hm
    rw [fderiv_fun_sum (fun j hj ↦ hfdiff_fd m hm j hj), sum_apply, sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hev_j : (fderiv ℝ fun z ↦
        1 - 2 * rPlus (expFamilyUnnorm id T b) j (data m) z +
          rMinus (expFamilyUnnorm id T b) j (data m) z ^ 2) =ᶠ[𝓝 θ]
        fun z ↦ (-2 : ℝ) • fderiv ℝ (rPlus (expFamilyUnnorm id T b) j (data m)) z +
          fderiv ℝ (fun w ↦ rMinus (expFamilyUnnorm id T b) j (data m) w ^ 2) z :=
      Filter.Eventually.of_forall fun z ↦ by
        have hp := (rPlus_expFamilyUnnorm_contDiffAt T b j (data m) z).differentiableAt (by simp)
        have hm' :=
          (rMinus_sq_expFamilyUnnorm_contDiffAt T b j (data m) z).differentiableAt (by simp)
        exact (((hasFDerivAt_const (1 : ℝ) z).sub (hp.hasFDerivAt.const_mul 2)).add
          hm'.hasFDerivAt).fderiv.trans <| by rw [zero_sub, ← neg_smul]
    have hp_d2 : DifferentiableAt ℝ (fderiv ℝ (rPlus (expFamilyUnnorm id T b) j (data m))) θ :=
      ((rPlus_expFamilyUnnorm_contDiffAt T b j (data m) θ).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
    have hm_d2 : DifferentiableAt ℝ
        (fderiv ℝ (fun w ↦ rMinus (expFamilyUnnorm id T b) j (data m) w ^ 2)) θ :=
      ((rMinus_sq_expFamilyUnnorm_contDiffAt T b j (data m) θ).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
    have hd2 : fderiv ℝ (fun z ↦ (-2 : ℝ) • fderiv ℝ (rPlus (expFamilyUnnorm id T b) j (data m)) z +
        fderiv ℝ (fun w ↦ rMinus (expFamilyUnnorm id T b) j (data m) w ^ 2) z) θ =
        (-2 : ℝ) • fderiv ℝ (fderiv ℝ (rPlus (expFamilyUnnorm id T b) j (data m))) θ +
          fderiv ℝ (fderiv ℝ (fun w ↦ rMinus (expFamilyUnnorm id T b) j (data m) w ^ 2)) θ :=
      ((hp_d2.hasFDerivAt.const_smul (-2 : ℝ)).add hm_d2.hasFDerivAt).fderiv
    rw [hev_j.fderiv_eq, hd2, add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul]
    have hhp := congr_fun (congr_fun
      (euclideanHessian_rPlus_expFamilyUnnorm T b j (data m) θ) a) b'
    have hhm := congr_fun (congr_fun
      (euclideanHessian_rMinus_sq_expFamilyUnnorm T b j (data m) θ) a) b'
    simp only [euclideanHessian_apply, Matrix.smul_apply, smul_eq_mul, vecOuterProd_apply]
      at hhp hhm
    rw [hhp, hhm]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    vecOuterProd_apply, div_eq_inv_mul]
  ring

/-- Exact Hessian trace `laplacianTrace` of `empiricalDFDLoss (expFamilyPMF id T b ·) data n`
(`supplement_text.tex:940-943`) for `optimalBeta`. -/
theorem laplacianTrace_empiricalDFDLoss_expFamily (T : X S → EuclideanSpace ℝ (Fin k))
    (b : X S → ℝ) (data : ℕ → X S) (n : ℕ) {θ : EuclideanSpace ℝ (Fin k)}
    (hZ : ∀ᶠ ϑ in 𝓝 θ, expFamilyPartition id T b ϑ ≠ 0) :
    laplacianTrace (fun ϑ ↦ empiricalDFDLoss (expFamilyPMF id T b ϑ) data n) θ =
      ((2 : ℝ) / n) * ∑ m ∈ Finset.range n, ∑ j : Fin d,
        (2 * rMinus (expFamilyUnnorm id T b) j (data m) θ ^ 2 * ‖TMinus T j (data m)‖ ^ 2 -
          rPlus (expFamilyUnnorm id T b) j (data m) θ * ‖TPlus T j (data m)‖ ^ 2) := by
  have hev := dfdLoss_expFamily_eventuallyEq T b data n hZ
  have hcd : ContDiffAt ℝ 2 (fun ϑ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, ∑ j : Fin d,
      (1 - 2 * rPlus (expFamilyUnnorm id T b) j (data m) ϑ +
        rMinus (expFamilyUnnorm id T b) j (data m) ϑ ^ 2)) θ :=
    contDiffAt_const.mul (ContDiffAt.sum fun m _ ↦ ContDiffAt.sum fun j _ ↦
      dfdLoss_expFamily_term_contDiffAt T b (data m) j θ)
  have hhess_eq :
      euclideanHessian (fun ϑ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, ∑ j : Fin d,
        (1 - 2 * rPlus (expFamilyUnnorm id T b) j (data m) ϑ +
          rMinus (expFamilyUnnorm id T b) j (data m) ϑ ^ 2)) θ =
      euclideanHessian (fun ϑ ↦ empiricalDFDLoss (expFamilyPMF id T b ϑ) data n) θ := by
    ext a b'; simp only [euclideanHessian_apply]; rw [hev.fderiv.fderiv_eq]
  rw [laplacianTrace_congr_nhds hev, laplacianTrace_eq_trace_euclideanHessian hcd, hhess_eq,
    euclideanHessian_empiricalDFDLoss_expFamily T b data n hZ]
  simp only [Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_sub, trace_vecOuterProd_self,
    smul_eq_mul]

/-- Closed-form `optimalBeta` formula (`supplement_text.tex:943`, `eq:beta_optimal`) for a natural
exponential family (`η = id`). -/
theorem optimalBeta_expFamily {B : ℕ} (π : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ) (data : ℕ → X S) (n : ℕ)
    (θ_boot : Fin B → EuclideanSpace ℝ (Fin k))
    (hZ : ∀ q : Fin B, ∀ᶠ ϑ in 𝓝 (θ_boot q), expFamilyPartition id T b ϑ ≠ 0) :
    let g := fun q : Fin B ↦ ((2 : ℝ) / n) • ∑ m ∈ Finset.range n, ∑ j : Fin d,
      (rMinus (expFamilyUnnorm id T b) j (data m) (θ_boot q) ^ 2 • TMinus T j (data m) -
        rPlus (expFamilyUnnorm id T b) j (data m) (θ_boot q) • TPlus T j (data m))
    let trH := fun q : Fin B ↦ ((2 : ℝ) / n) * ∑ m ∈ Finset.range n, ∑ j : Fin d,
      (2 * rMinus (expFamilyUnnorm id T b) j (data m) (θ_boot q) ^ 2 * ‖TMinus T j (data m)‖ ^ 2 -
        rPlus (expFamilyUnnorm id T b) j (data m) (θ_boot q) * ‖TPlus T j (data m)‖ ^ 2)
    optimalBeta π (fun ϑ ↦ empiricalDFDLoss (expFamilyPMF id T b ϑ) data n) θ_boot =
      (∑ q : Fin B, (⟪g q, gradVec (fun θ ↦ Real.log (π θ)) (θ_boot q)⟫_ℝ + trH q)) /
        (∑ q : Fin B, ‖g q‖ ^ 2) := by
  intro g trH
  rw [optimalBeta_apply]
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun q _ ↦ ?_) (Finset.sum_congr rfl fun q _ ↦ ?_)
  · rw [gradVec_empiricalDFDLoss_expFamily T b data n (hZ q),
      laplacianTrace_empiricalDFDLoss_expFamily T b data n (hZ q)]
  · rw [gradVec_empiricalDFDLoss_expFamily T b data n (hZ q)]

end ExpFamilyAppendixE2

end Papers.arxiv_2206_08420
