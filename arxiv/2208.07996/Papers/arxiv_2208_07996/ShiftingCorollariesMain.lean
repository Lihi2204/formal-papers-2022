module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.ShiftingMain
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Shifting Debiasing Corollaries for Quadratic Functions and Large Resampling Ratios

This module formalizes the two corollaries of the main shifting debiasing MSE reduction theorem
under standard Lean axioms: the quadratic-function MSE reduction corollary for symmetric
distributions and positive-definite quadratic forms, and the limiting large-$C_K$ MSE reduction
corollary for symmetric distributions.

## Main declarations

- `Papers.arxiv_2208_07996.shifting_quadratic_corollary`:
  Corollary 1 establishing strict MSE reduction for quadratic functions
  $F(\mathbf{x}) = \frac{1}{2} \mathbf{x}^T A \mathbf{x} + b$ with $A \succ 0$ and symmetric
  $\mu$ whenever $\frac{\mathrm{Tr}(A M_2)^2}{4} > \frac{(\mathbf{x}^*)^T A^T M_2 A
  \mathbf{x}^*}{C_K}$.
- `Papers.arxiv_2208_07996.shifting_limit_corollary`:
  Corollary 2 establishing that for symmetric $\mu$ and $-4 \sigma_4 < \sigma_2^2$, shifting
  debiasing achieves strict MSE reduction for all sufficiently large $C_K$ and $n$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{coro:quad}` (§3, Corollary 1): `shifting_quadratic_corollary`.
- `\label{coro:limit}` (§3, Corollary 2): `shifting_limit_corollary`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Calculus Helpers for Symmetric Quadratic Functions -/

private noncomputable def halfQuadDerivOp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  let l : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun a ↦ EuclideanSpace.proj (𝕜 := ℝ) a
  ∑ a : Fin d, ∑ c : Fin d, A a c • (l c).smulRight (l a)

private lemma halfQuadDerivOp_eval {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    halfQuadDerivOp A u v = ∑ a : Fin d, ∑ c : Fin d, A a c * u c * v a := by
  simp only [halfQuadDerivOp, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

private lemma halfQuad_eq_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * quadForm A x + b) = fun y ↦
      (1 / 2 : ℝ) • ∑ a : Fin d, ∑ c : Fin d,
        A a c • (EuclideanSpace.proj (𝕜 := ℝ) a y * EuclideanSpace.proj (𝕜 := ℝ) c y) + b := by
  ext y
  rw [quadForm_def]
  simp only [EuclideanSpace.coe_proj, smul_eq_mul]
  rw [show (∑ a : Fin d, ∑ c : Fin d, y a * A a c * y c) =
      ∑ a : Fin d, ∑ c : Fin d, A a c * (y a * y c) from
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring]

private lemma contDiff_halfQuad {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : ℝ) :
    ContDiff ℝ 4 (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * quadForm A x + b) := by
  rw [halfQuad_eq_sum]
  refine ContDiff.add (ContDiff.const_smul (1 / 2 : ℝ) (ContDiff.sum fun a _ ↦
    ContDiff.sum fun c _ ↦ ContDiff.const_smul (A a c)
      ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.mul
        (EuclideanSpace.proj (𝕜 := ℝ) c).contDiff))) contDiff_const

private lemma hasFDerivAt_halfQuad {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsymm : ∀ a c : Fin d, A a c = A c a) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * quadForm A y + b)
      (halfQuadDerivOp A x) x := by
  let l : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun a ↦ EuclideanSpace.proj (𝕜 := ℝ) a
  let Lraw : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • ∑ a : Fin d, ∑ c : Fin d, A a c • (l a x • l c + l c x • l a)
  have hderiv_raw :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * quadForm A y + b) Lraw x := by
    rw [halfQuad_eq_sum]
    have hsum : HasFDerivAt
        (fun y ↦ ∑ a : Fin d, ∑ c : Fin d, A a c • (l a y * l c y))
        (∑ a : Fin d, ∑ c : Fin d, A a c • (l a x • l c + l c x • l a)) x := by
      refine HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun c _ ↦ ?_
      exact ((l a).hasFDerivAt.mul (l c).hasFDerivAt).const_smul (A a c)
    exact (hsum.const_smul (1 / 2 : ℝ)).add_const b
  have hLraw_eq : Lraw = halfQuadDerivOp A x := by
    ext v
    simp only [Lraw, halfQuadDerivOp, sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    have hswap : (∑ a : Fin d, ∑ c : Fin d, A a c * (l a x * l c v)) =
        ∑ a : Fin d, ∑ c : Fin d, A a c * (l c x * l a v) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hAsymm c a]
    have hsplit : (∑ a : Fin d, ∑ c : Fin d, A a c * (l a x * l c v + l c x * l a v)) =
        (∑ a : Fin d, ∑ c : Fin d, A a c * (l a x * l c v)) +
          ∑ a : Fin d, ∑ c : Fin d, A a c * (l c x * l a v) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, hswap]
    ring
  rwa [hLraw_eq] at hderiv_raw

private lemma iteratedFDeriv_two_halfQuad {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsymm : ∀ a c : Fin d, A a c = A c a) (b : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (m : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 2 (fun y ↦ (1 / 2 : ℝ) * quadForm A y + b) x m =
      halfQuadDerivOp A (m 0) (m 1) := by
  have hfderiv : fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * quadForm A y + b) = halfQuadDerivOp A :=
    fderiv_eq (hasFDerivAt_halfQuad hAsymm b)
  rw [iteratedFDeriv_two_apply, hfderiv, (halfQuadDerivOp A).fderiv]

private lemma stdBasis_zero_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) : stdBasis j i = 0 := by
  rw [stdBasis_apply]
  split_ifs with heq
  · exact absurd heq hij
  · rfl

private lemma stdBasis_self {d : ℕ} (i : Fin d) : stdBasis i i = 1 := by
  rw [stdBasis_apply]
  split_ifs with heq
  · rfl
  · exact absurd rfl heq

private lemma halfQuadDerivOp_stdBasis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsymm : ∀ a c : Fin d, A a c = A c a) (a b : Fin d) :
    halfQuadDerivOp A (stdBasis a) (stdBasis b) = A a b := by
  rw [halfQuadDerivOp_eval]
  have hinner : ∀ i : Fin d,
      (∑ c : Fin d, A i c * stdBasis a c * stdBasis b i) = A i a * stdBasis b i := by
    intro i
    rw [Finset.sum_eq_single a
      (fun c _ hc ↦ by rw [stdBasis_zero_of_ne hc, mul_zero, zero_mul])
      (fun ha ↦ absurd (Finset.mem_univ a) ha), stdBasis_self, mul_one]
  simp_rw [hinner]
  rw [Finset.sum_eq_single b
    (fun i _ hi ↦ by rw [stdBasis_zero_of_ne hi, mul_zero])
    (fun hb ↦ absurd (Finset.mem_univ b) hb), stdBasis_self, mul_one]
  exact hAsymm b a

private lemma iteratedFDeriv_three_halfQuad {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsymm : ∀ a c : Fin d, A a c = A c a) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 3 (fun y ↦ (1 / 2 : ℝ) * quadForm A y + b) x = 0 := by
  have hdiff2 : DifferentiableAt ℝ
      (iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * quadForm A y + b))
      x :=
    (contDiff_halfQuad A b).contDiffAt.differentiableAt_iteratedFDeriv (by norm_num)
  ext m
  change iteratedFDeriv ℝ 3 (fun y ↦ (1 / 2 : ℝ) * quadForm A y + b) x m = 0
  rw [hdiff2.iteratedFDeriv_succ_apply_left']
  have hconst : (fun y : EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ 2 (fun z ↦ (1 / 2 : ℝ) * quadForm A z + b) y (Fin.tail m)) =
      fun _ ↦ halfQuadDerivOp A (Fin.tail m 0) (Fin.tail m 1) :=
    funext fun y ↦ iteratedFDeriv_two_halfQuad hAsymm b y (Fin.tail m)
  rw [hconst, fderiv_const_apply, zero_apply]

private lemma iteratedFDeriv_four_halfQuad {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsymm : ∀ a c : Fin d, A a c = A c a) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 4 (fun y ↦ (1 / 2 : ℝ) * quadForm A y + b) x = 0 := by
  have hdiff3 : DifferentiableAt ℝ
      (iteratedFDeriv ℝ 3 (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * quadForm A y + b))
      x :=
    (contDiff_halfQuad A b).contDiffAt.differentiableAt_iteratedFDeriv (by norm_num)
  ext m
  change iteratedFDeriv ℝ 4 (fun y ↦ (1 / 2 : ℝ) * quadForm A y + b) x m = 0
  rw [hdiff3.iteratedFDeriv_succ_apply_left']
  have hconst : (fun y : EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ 3 (fun z ↦ (1 / 2 : ℝ) * quadForm A z + b) y (Fin.tail m)) =
      fun _ ↦ (0 : ℝ) := by
    ext y
    rw [iteratedFDeriv_three_halfQuad hAsymm b y]
    rfl
  rw [hconst, fderiv_const_apply, zero_apply]

/-- For symmetric $A$, the quadratic function $F(\mathbf{x}) = \frac{1}{2} \mathbf{x}^T A
\mathbf{x} + b$ satisfies `HasBoundedFourthDeriv`. -/
lemma hasBoundedFourthDeriv_halfQuad {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsymm : ∀ a c : Fin d, A a c = A c a) (b : ℝ) :
    HasBoundedFourthDeriv (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * quadForm A x + b) := by
  rw [hasBoundedFourthDeriv_iff]
  refine ⟨contDiff_halfQuad A b, 0, le_rfl, fun x ↦ ?_⟩
  rw [iteratedFDeriv_four_halfQuad hAsymm b x, norm_zero]

private lemma gradVec_halfQuad {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsymm : ∀ a c : Fin d, A a c = A c a) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradVec (fun y ↦ (1 / 2 : ℝ) * quadForm A y + b) x =
      WithLp.toLp 2 (A *ᵥ (fun i : Fin d ↦ x i)) := by
  ext a
  rw [gradVec_apply, (hasFDerivAt_halfQuad hAsymm b x).fderiv, halfQuadDerivOp_eval]
  change (∑ i : Fin d, ∑ c : Fin d, A i c * x c * stdBasis a i) =
    (A *ᵥ (fun i : Fin d ↦ x i)) a
  rw [Finset.sum_eq_single a
    (fun i _ hi ↦ by simp only [stdBasis_zero_of_ne hi, mul_zero, Finset.sum_const_zero])
    (fun ha ↦ absurd (Finset.mem_univ a) ha)]
  simp only [stdBasis_self a, mul_one, Matrix.mulVec_apply_eq_sum]

private lemma hessianMatrix_halfQuad {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsymm : ∀ a c : Fin d, A a c = A c a) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (fun y ↦ (1 / 2 : ℝ) * quadForm A y + b) x = A := by
  ext a c
  rw [hessianMatrix_apply, iteratedFDeriv_two_halfQuad hAsymm b]
  exact halfQuadDerivOp_stdBasis hAsymm a c

/-- For symmetric $A$, the quadratic function $F(\mathbf{x}) = \frac{1}{2} \mathbf{x}^T A
\mathbf{x} + b$ has vanishing $\sigma_4$. -/
lemma sigma4_halfQuad {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsymm : ∀ a c : Fin d, A a c = A c a) (b : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    sigma4 (fun y ↦ (1 / 2 : ℝ) * quadForm A y + b) μ = 0 := by
  have hthird : ∀ a c e : Fin d,
      thirdDerivTensor (fun y ↦ (1 / 2 : ℝ) * quadForm A y + b) (xStar μ) a c e = 0 :=
    fun a c e ↦ by
      rw [thirdDerivTensor_apply, iteratedFDeriv_three_halfQuad hAsymm b]
      rfl
  simp only [sigma4_def, hthird, mul_zero, zero_mul, Finset.sum_const_zero]

/-- For symmetric $A$, $\sigma_1$ of $F(\mathbf{x}) = \frac{1}{2} \mathbf{x}^T A \mathbf{x} + b$
equals $(A \mathbf{x}^*)^T M_2 (A \mathbf{x}^*)$. -/
lemma sigma1_halfQuad {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsymm : ∀ a c : Fin d, A a c = A c a) (b : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    sigma1 (fun y ↦ (1 / 2 : ℝ) * quadForm A y + b) μ =
      quadForm (moment2Matrix μ) (WithLp.toLp 2 (A *ᵥ (fun i : Fin d ↦ xStar μ i))) := by
  rw [sigma1_eq_quadForm, gradVec_halfQuad hAsymm b]

/-- For symmetric $A$, $\sigma_2$ of $F(\mathbf{x}) = \frac{1}{2} \mathbf{x}^T A \mathbf{x} + b$
equals $\mathrm{Tr}(A M_2)$. -/
lemma sigma2_halfQuad {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsymm : ∀ a c : Fin d, A a c = A c a) (b : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    sigma2 (fun y ↦ (1 / 2 : ℝ) * quadForm A y + b) μ = Matrix.trace (A * moment2Matrix μ) := by
  rw [sigma2_eq_trace, hessianMatrix_halfQuad hAsymm b, Matrix.trace_mul_comm]

/-! ### Section 2: Shifting Debiasing Corollaries -/

/-- Corollary 1: for a quadratic function $F(\mathbf{x}) = \frac{1}{2} \mathbf{x}^T A \mathbf{x}
+ b$ with $A$ positive definite and $\mu$ symmetric about $\mathbf{x}^*$ with finite moments up
to order $8$, the shifting-debiased estimator achieves strictly smaller MSE than the plug-in
estimator for all sufficiently large $n$ and $K \ge C_K n$, whenever
$\frac{(\mathbf{x}^*)^T A^T M_2 A \mathbf{x}^*}{C_K} < \frac{\mathrm{Tr}(A M_2)^2}{4}$. -/
theorem shifting_quadratic_corollary {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (hsym : IsSymmetricAbout μ (xStar μ))
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) (b : ℝ)
    {C_K : ℝ} (hCK : 0 < C_K)
    (hcond : quadForm (moment2Matrix μ) (WithLp.toLp 2 (A *ᵥ (fun i : Fin d ↦ xStar μ i))) /
      C_K < (Matrix.trace (A * moment2Matrix μ)) ^ 2 / 4) :
    let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * quadForm A x + b
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (n K : ℕ), N ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦
          (shiftDebiasedEstimate F x k - F (xStar μ)) ^ 2) <
        ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n := by
  intro F
  have hAsymm : ∀ a c : Fin d, A a c = A c a :=
    fun a c ↦ hA.isHermitian.isSymm.apply c a
  have hF : HasBoundedFourthDeriv F := hasBoundedFourthDeriv_halfQuad hAsymm b
  have hsigma4 : sigma4 F μ = 0 := sigma4_halfQuad hAsymm b μ
  have hsigma3 : sigma3 F μ = 0 := sigma3_eq_zero_of_symmetric F hsym
  have hsigma1 : sigma1 F μ =
      quadForm (moment2Matrix μ) (WithLp.toLp 2 (A *ᵥ (fun i : Fin d ↦ xStar μ i))) :=
    sigma1_halfQuad hAsymm b μ
  have hsigma2 : sigma2 F μ = Matrix.trace (A * moment2Matrix μ) :=
    sigma2_halfQuad hAsymm b μ
  have hmain_cond :
      0 < (sigma2 F μ) ^ 2 / 4 + sigma3 F μ + sigma4 F μ - sigma1 F μ / C_K := by
    rw [hsigma1, hsigma2, hsigma3, hsigma4]
    linarith
  exact main_shifting_theorem μ hμ hF hCK hmain_cond

/-- Corollary 2: when $\mu$ is symmetric about $\mathbf{x}^*$ with finite moments up to order $8$,
$F$ satisfies `HasBoundedFourthDeriv`, and $-4 \sigma_4 < \sigma_2^2$, the shifting-debiased
estimator achieves strictly smaller MSE than the plug-in estimator for all sufficiently large $C_K$
and all sufficiently large $n$ with $K \ge C_K n$. -/
theorem shifting_limit_corollary {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F)
    (hsym : IsSymmetricAbout μ (xStar μ))
    (hcond : -4 * sigma4 F μ < (sigma2 F μ) ^ 2) :
    ∃ C_K₀ : ℝ, 0 < C_K₀ ∧ ∀ C_K : ℝ, C_K₀ ≤ C_K →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ (n K : ℕ), N ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
        jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦
            (shiftDebiasedEstimate F x k - F (xStar μ)) ^ 2) <
          ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n := by
  let δ : ℝ := (sigma2 F μ) ^ 2 / 4 + sigma4 F μ
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith [hcond]
  let C_K₀ : ℝ := max 1 (2 * |sigma1 F μ| / δ)
  have hCK₀_pos : 0 < C_K₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_K₀, hCK₀_pos, fun C_K hCK_ge ↦ ?_⟩
  have hCK : 0 < C_K := lt_of_lt_of_le hCK₀_pos hCK_ge
  have hsigma3 : sigma3 F μ = 0 := sigma3_eq_zero_of_symmetric F hsym
  have h2_le : 2 * |sigma1 F μ| / δ ≤ C_K := le_trans (le_max_right _ _) hCK_ge
  have hmul : 2 * |sigma1 F μ| ≤ C_K * δ := (div_le_iff₀ hδ).mp h2_le
  have hCKδ_pos : 0 < C_K * δ := mul_pos hCK hδ
  have hsig1_lt : sigma1 F μ < δ * C_K := by
    have habs : sigma1 F μ ≤ |sigma1 F μ| := le_abs_self _
    linarith
  have hdiv_lt : sigma1 F μ / C_K < δ := (div_lt_iff₀ hCK).mpr hsig1_lt
  have hmain_cond :
      0 < (sigma2 F μ) ^ 2 / 4 + sigma3 F μ + sigma4 F μ - sigma1 F μ / C_K := by
    rw [hsigma3]
    dsimp [δ] at hdiv_lt
    linarith
  exact main_shifting_theorem μ hμ hF hCK hmain_cond

end Papers.arxiv_2208_07996
