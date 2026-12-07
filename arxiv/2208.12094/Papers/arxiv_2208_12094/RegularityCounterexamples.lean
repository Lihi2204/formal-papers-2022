module

/- Source paper attribution (adapted work):
Manuel Berkemeier, Sebastian Peitz, "Multi-Objective Trust-Region Filter Method for Nonlinear
Constraints using Inexact Gradients", arXiv:2208.12094 (v2, 2023-04-19),
https://arxiv.org/abs/2208.12094. Copyright © 2022 Manuel Berkemeier, Sebastian Peitz.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import Papers.arxiv_2208_12094.Algorithm
public import Papers.arxiv_2208_12094.DecreaseBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Regularity and Domain Counterexamples

Formalization of three counterexamples witnessing regularity and domain omissions in Manuel
Berkemeier and Sebastian Peitz, *Multi-Objective Trust-Region Filter Method for Nonlinear
Constraints using Inexact Gradients* (`arXiv:2208.12094v2`,
`multiobjective_trust_region_filter_method_for_nonlinear_constraints_using_inexact_gradients.tex`):

1. **`hessNormBounded_linFeas_counterexample`** (Assumption 7, `.tex:1252-1264` vs. Lemma 9,
   `.tex:2366-2393`): restricting the surrogate Hessian bound `‖∇² m_f‖ ≤ H` only to
   `L̂_k(x^k) ∩ B_k` (rather than `[x^k, x_n^k]` / `B_k`) does not prevent large curvature
   between an infeasible `x^k ∉ L̂_k(x^k)` and `x_n^k`, violating the normal-step objective
   change upper bound `c_ubj ‖n^k‖ + (1/2) H ‖n^k‖²`.
2. **`literal_theorem5_counterexample`**: without local `C^2` smoothness on a neighborhood of the
   limit point `x̄` (not implied by `C^2` smoothness on an open neighborhood of the covering set
   `C(X)` alone), a 1D unconstrained sequence satisfies covering, smoothness on `C(X)`, enlarged
   full linearity, norm equivalence, and `n^k = 0 → 0` with `ω(x^k; f, L̂_k, ‖·‖₂) = 0 → 0`,
   yet `x̄ = 0` has genuine gradient `![1] ≠ 0` and fails `IsMultiobjectiveKKT`.
3. **`theorem5_without_normal_conv_counterexample`**: even for globally `C^∞` quadratic data with
   `x_n^k ∈ L̂_k` (without assuming `IsNormalStep`), omitting `n^k → 0` allows
   `ω(x_n^k; f, L̂_k, ‖·‖₂) = 0 → 0` while `x̄ = 0` is feasible, satisfies MFCQ, and fails
   `IsMultiobjectiveKKT`.

## Main declarations

- `Papers.arxiv_2208_12094.hessNormBounded_linFeas_counterexample`
- `Papers.arxiv_2208_12094.literal_theorem5_counterexample`
- `Papers.arxiv_2208_12094.theorem5_without_normal_conv_counterexample`
-/

public section

open Filter Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2208_12094

section HessNormCounterexample

private noncomputable def hcFun (t : ℝ) : ℝ :=
  -8 * (t - 1 / 2) / (1 + 4 * (t - 1 / 2) ^ 2)

private noncomputable def hcDeriv (t : ℝ) : ℝ :=
  -8 * (1 - 4 * (t - 1 / 2) ^ 2) / (1 + 4 * (t - 1 / 2) ^ 2) ^ 2

private noncomputable def hcSecond (t : ℝ) : ℝ :=
  64 * (t - 1 / 2) * (3 - 4 * (t - 1 / 2) ^ 2) / (1 + 4 * (t - 1 / 2) ^ 2) ^ 3

private lemma hcDenom_pos (t : ℝ) : 0 < 1 + 4 * (t - 1 / 2) ^ 2 := by
  nlinarith [sq_nonneg (t - 1 / 2)]

private lemma hasDerivAt_hcFun (t : ℝ) : HasDerivAt hcFun (hcDeriv t) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id t).sub_const (1 / 2)
  have hnum : HasDerivAt (fun s : ℝ ↦ -8 * (s - 1 / 2)) (-8) t := by
    simpa using hd.const_mul (-8 : ℝ)
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + 4 * (s - 1 / 2) ^ 2) (8 * (t - 1 / 2)) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2)
        ((2 : ℕ) * (t - 1 / 2) ^ (2 - 1) * 1) t := HasDerivAt.pow hd 2
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 + 4 * (s - 1 / 2) ^ 2)
        (0 + 4 * ((2 : ℕ) * (t - 1 / 2) ^ (2 - 1) * 1)) t :=
      (hasDerivAt_const t (1 : ℝ)).add (hp.const_mul 4)
    convert h2 using 1
    ring
  have hq := HasDerivAt.div hnum hden (hcDenom_pos t).ne'
  convert hq using 1
  · ext s; rfl
  · dsimp [hcDeriv]; ring

private lemma hasDerivAt_hcDeriv (t : ℝ) : HasDerivAt hcDeriv (hcSecond t) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id t).sub_const (1 / 2)
  have hsq : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2)
      ((2 : ℕ) * (t - 1 / 2) ^ (2 - 1) * 1) t := HasDerivAt.pow hd 2
  have hnum : HasDerivAt (fun s : ℝ ↦ -8 * (1 - 4 * (s - 1 / 2) ^ 2)) (64 * (t - 1 / 2)) t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).sub (hsq.const_mul 4)
    have h2 := h1.const_mul (-8 : ℝ)
    convert h2 using 1
    ring
  have hden0 : HasDerivAt (fun s : ℝ ↦ 1 + 4 * (s - 1 / 2) ^ 2) (8 * (t - 1 / 2)) t := by
    have h2 := (hasDerivAt_const t (1 : ℝ)).add (hsq.const_mul 4)
    convert h2 using 1
    ring
  have hden : HasDerivAt (fun s : ℝ ↦ (1 + 4 * (s - 1 / 2) ^ 2) ^ 2)
      (16 * (t - 1 / 2) * (1 + 4 * (t - 1 / 2) ^ 2)) t := by
    have hp := HasDerivAt.pow hden0 2
    convert hp using 1
    ring
  have hne : (1 + 4 * (t - 1 / 2) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (hcDenom_pos t).ne'
  have hq := HasDerivAt.div hnum hden hne
  convert hq using 1
  · ext s; rfl
  · have hpos : 0 < 1 + 4 * (t - 1 / 2) ^ 2 := hcDenom_pos t
    dsimp [hcSecond]
    field_simp [hpos.ne']
    ring

private lemma abs_hcSecond_le (t : ℝ) : |hcSecond t| ≤ 48 := by
  set u : ℝ := t - 1 / 2
  set d : ℝ := 1 + 4 * u ^ 2
  have hd_ge : 1 ≤ d := by dsimp [d]; nlinarith [sq_nonneg u]
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd_ge
  have h4u : 4 * |u| ≤ d := by
    have hsq : 0 ≤ (1 - 2 * |u|) ^ 2 := sq_nonneg _
    have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
    dsimp [d]; nlinarith
  have hpoly : |3 - 4 * u ^ 2| ≤ 3 * d := by
    rw [abs_le]
    constructor <;> dsimp [d] <;> nlinarith [sq_nonneg u]
  have hnum : |64 * u * (3 - 4 * u ^ 2)| ≤ 48 * d ^ 2 := by
    calc |64 * u * (3 - 4 * u ^ 2)|
        = 16 * (4 * |u|) * |3 - 4 * u ^ 2| := by
          rw [abs_mul, abs_mul, show |(64 : ℝ)| = 64 by norm_num]; ring
      _ ≤ 16 * d * (3 * d) := mul_le_mul (mul_le_mul_of_nonneg_left h4u (by norm_num))
          hpoly (abs_nonneg _) (by positivity)
      _ = 48 * d ^ 2 := by ring
  dsimp [hcSecond]
  rw [abs_div, abs_of_pos (pow_pos hd_pos 3), div_le_iff₀ (pow_pos hd_pos 3)]
  have hpow : d ^ 2 ≤ d ^ 3 := by
    calc d ^ 2 = d ^ 2 * 1 := (mul_one _).symm
      _ ≤ d ^ 2 * d := mul_le_mul_of_nonneg_left hd_ge (sq_nonneg d)
      _ = d ^ 3 := by ring
  nlinarith

private lemma contDiff_hcFun : ContDiff ℝ 2 hcFun := by
  have h1 : ContDiff ℝ 2 (fun t : ℝ ↦ -8 * (t - 1 / 2)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ 2 (fun t : ℝ ↦ 1 + 4 * (t - 1 / 2) ^ 2) :=
    contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
  exact h1.div h2 (fun t ↦ (hcDenom_pos t).ne')

private noncomputable def hcProb : MultiobjectiveProblem 1 1 1 0 where
  obj _ y := hcFun (y 0)
  eqCon _ y := y 0 - 1 / 2
  ineqCon j _ := Fin.elim0 j

private lemma hasGradientAt_hcObj (y : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (hcProb.obj 0) (WithLp.toLp 2 ![hcDeriv (y 0)]) y := by
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hf : HasFDerivAt (hcProb.obj 0) (hcDeriv (y 0) • p0) y := by
    simpa [hcProb, Function.comp_def, p0] using
      (hasDerivAt_hcFun (y 0)).comp_hasFDerivAt y (p0.hasFDerivAt (x := y))
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_one]
  simp [p0, smul_eq_mul, mul_comm]

private lemma gradient_hcObj (y : EuclideanSpace ℝ (Fin 1)) :
    gradient (hcProb.obj 0) y = WithLp.toLp 2 ![hcDeriv (y 0)] :=
  (hasGradientAt_hcObj y).gradient

private lemma lipschitzWith_gradient_hcObj :
    LipschitzWith (Real.toNNReal 48) (gradient (hcProb.obj 0)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hd_bd : ∀ t ∈ Set.univ, ‖deriv hcDeriv t‖ ≤ 48 := fun t _ ↦ by
    rw [(hasDerivAt_hcDeriv t).deriv, Real.norm_eq_abs]
    exact abs_hcSecond_le t
  have hdiff : ∀ t ∈ Set.univ, DifferentiableAt ℝ hcDeriv t := fun t _ ↦
    (hasDerivAt_hcDeriv t).differentiableAt
  have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff hd_bd
    (Set.mem_univ (y 0)) (Set.mem_univ (x 0))
  rw [dist_eq_norm, gradient_hcObj, gradient_hcObj]
  have hnorm_lhs :
      ‖WithLp.toLp 2 ![hcDeriv (x 0)] - WithLp.toLp 2 ![hcDeriv (y 0)]‖ =
        |hcDeriv (x 0) - hcDeriv (y 0)| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.sqrt_sq_eq_abs]
  have hnorm_rhs : |x 0 - y 0| ≤ dist x y := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.sqrt_sq_eq_abs]
  rw [hnorm_lhs]
  have hmv' : |hcDeriv (x 0) - hcDeriv (y 0)| ≤ 48 * |x 0 - y 0| := by
    simpa [Real.norm_eq_abs] using hmv
  have hle := hmv'.trans (mul_le_mul_of_nonneg_left hnorm_rhs (by norm_num))
  simpa using hle

private lemma gradient_hcEq (y : EuclideanSpace ℝ (Fin 1)) :
    gradient (hcProb.eqCon 0) y = WithLp.toLp 2 ![1] := by
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hf : HasFDerivAt (hcProb.eqCon 0) p0 y := by
    simpa [hcProb, p0] using (p0.hasFDerivAt (x := y)).sub_const (1 / 2 : ℝ)
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
  rw [toDual_gradient, hf.fderiv]
  ext v
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_one]
  simp [p0]

private lemma hcProb_mem_linFeas_iff (y : EuclideanSpace ℝ (Fin 1)) :
    y ∈ approxLinearizedFeasibleSet hcProb.eqCon hcProb.ineqCon 0 ↔ y = WithLp.toLp 2 ![1 / 2] := by
  rw [mem_approxLinearizedFeasibleSet_iff]
  constructor
  · rintro ⟨hEq, _⟩
    have h0 := hEq 0
    rw [gradient_hcEq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one] at h0
    simp only [hcProb, PiLp.zero_apply, zero_sub, star_trivial, PiLp.sub_apply,
      Matrix.cons_val_zero, mul_one] at h0
    ext m; fin_cases m; simp; linarith
  · rintro rfl
    refine ⟨fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [gradient_hcEq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp [hcProb]

/-- **Counterexample to restricting Assumption 7 (`.tex:1252-1264`) to `L̂_k(x^k) ∩ B_k`**:
on `f(y) = -8 (y₀ - 1/2) / (1 + 4 (y₀ - 1/2)²)` and `h(y) = y₀ - 1/2`, at `x = 0` (`x ∉ L̂(0)`)
with `Δ = 2`, `n = ![1/2]`, and exact surrogates (`L^f = L^{f̂} = 48`),
`L̂(0) ∩ B₂(0; 2) = {![1/2]}` is a singleton on which `∇² f = 0` (`‖∇² f‖ ≤ 1 = H` and
`1`-Lipschitz gradient), `‖∇ f(0)‖ = 0`, `n` is compatible (`c_Δ = 1/2`), yet
`|f(0) - f(0 + n)| = 2 > 5/8 = ‖n‖ + (1/2) H ‖n‖²`. -/
theorem hessNormBounded_linFeas_counterexample :
    ∃ (prob : MultiobjectiveProblem 1 1 1 0) (x nStep : EuclideanSpace ℝ (Fin 1))
      (Δ H cUbj cDelta cMu μ : ℝ),
      0 < Δ ∧ 0 < H ∧ 0 < cUbj ∧ 0 < cDelta ∧ cDelta < 1 ∧ 0 < cMu ∧ 0 < μ ∧ μ < 1 ∧
      IsSmoothLipGradOn (prob.obj 0) Set.univ 48 ∧
      IsFullyLinearOn (prob.obj 0) (prob.obj 0) Set.univ x Δ (normTwoSeminorm 1) 100 100 48 ∧
      IsEnlargedConstants 1 48 48 100 100 ∧
      IsNormalStep prob.eqCon prob.ineqCon x nStep ∧
      IsCompatibleNormalStep cDelta cMu μ (normTwoSeminorm 1) Δ nStep ∧
      ‖gradient (prob.obj 0) x‖ ≤ cUbj ∧
      (∀ z ∈ approxLinearizedFeasibleSet prob.eqCon prob.ineqCon x ∩
          trustRegionBall (normTwoSeminorm 1) x Δ,
        DifferentiableAt ℝ (prob.obj 0) z ∧
        ‖fderiv ℝ (gradient (prob.obj 0)) z‖ ≤ H) ∧
      LipschitzOnWith (Real.toNNReal H) (gradient (prob.obj 0))
        (approxLinearizedFeasibleSet prob.eqCon prob.ineqCon x ∩
          trustRegionBall (normTwoSeminorm 1) x Δ) ∧
      cUbj * ‖nStep‖ + (1 / 2 : ℝ) * H * ‖nStep‖ ^ 2 <
        |maxScalar prob.obj x - maxScalar prob.obj (x + nStep)| := by
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let nStep : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  have hsm : IsSmoothLipGradOn (hcProb.obj 0) Set.univ 48 := by
    rw [isSmoothLipGradOn_def]
    refine ⟨by norm_num, Set.univ, isOpen_univ, subset_rfl, ?_,
      lipschitzWith_gradient_hcObj.lipschitzOnWith⟩
    let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
    exact (contDiff_hcFun.comp p0.contDiff).contDiffOn
  have hfl : IsFullyLinearOn (hcProb.obj 0) (hcProb.obj 0) Set.univ x 2 (normTwoSeminorm 1)
      100 100 48 := by
    rw [isFullyLinearOn_def]
    refine ⟨by norm_num, by norm_num, by norm_num,
      fun z ↦ (hasGradientAt_hcObj z).differentiableAt, lipschitzWith_gradient_hcObj,
      fun ξ _ ↦ ?_⟩
    simp only [sub_self, norm_zero, abs_zero]
    exact ⟨by positivity, by positivity⟩
  have henl : IsEnlargedConstants 1 48 48 100 100 :=
    (isEnlargedConstants_def ..).mpr ⟨by norm_num, by norm_num⟩
  have hn_norm : ‖nStep‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [nStep]
  have hn : IsNormalStep hcProb.eqCon hcProb.ineqCon x nStep := by
    rw [isNormalStep_iff]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [show x + nStep = nStep from zero_add nStep]
      exact (hcProb_mem_linFeas_iff nStep).mpr rfl
    · have hv_eq : v = nStep := by
        have hv' : 0 + v = WithLp.toLp 2 ![1 / 2] := (hcProb_mem_linFeas_iff _).mp hv
        simpa [nStep] using hv'
      rw [hv_eq]
  have hcomp : IsCompatibleNormalStep (1 / 2) 1 (1 / 2) (normTwoSeminorm 1) 2 nStep := by
    rw [isCompatibleNormalStep_iff, normTwoSeminorm_apply, hn_norm]
    have hge1 : (1 : ℝ) ≤ 1 * (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [one_mul]
      exact Real.one_le_rpow (by norm_num) (by norm_num)
    rw [min_eq_left hge1]; norm_num
  have hgrad0 : ‖gradient (hcProb.obj 0) x‖ ≤ 1 := by
    rw [gradient_hcObj]
    have hd0 : hcDeriv (x 0) = 0 := by simp [x, hcDeriv]; norm_num
    rw [hd0, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp
  have hfderiv_half : fderiv ℝ (gradient (hcProb.obj 0)) nStep = 0 := by
    let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have heq : gradient (hcProb.obj 0) = fun z ↦ hcDeriv (p0 z) • e := by
      ext z i; fin_cases i
      rw [gradient_hcObj]; simp [p0, e, smul_eq_mul]
    have hd_comp : HasFDerivAt (fun z ↦ hcDeriv (p0 z)) (hcSecond (nStep 0) • p0) nStep := by
      simpa [Function.comp_def] using
        (hasDerivAt_hcDeriv (nStep 0)).comp_hasFDerivAt nStep (p0.hasFDerivAt (x := nStep))
    have hsmul := hd_comp.smul_const e
    have hsec0 : hcSecond (nStep 0) = 0 := by simp [nStep, hcSecond]
    rw [hsec0, zero_smul, ContinuousLinearMap.zero_smulRight] at hsmul
    rw [heq]; exact hsmul.fderiv
  have hdom_hess : ∀ z ∈ approxLinearizedFeasibleSet hcProb.eqCon hcProb.ineqCon x ∩
      trustRegionBall (normTwoSeminorm 1) x 2,
      DifferentiableAt ℝ (hcProb.obj 0) z ∧ ‖fderiv ℝ (gradient (hcProb.obj 0)) z‖ ≤ 1 := by
    intro z hz
    have hzn : z = nStep := (hcProb_mem_linFeas_iff z).mp hz.1
    subst hzn
    exact ⟨(hasGradientAt_hcObj nStep).differentiableAt, by rw [hfderiv_half, norm_zero]; norm_num⟩
  have hdom_lip : LipschitzOnWith (Real.toNNReal 1) (gradient (hcProb.obj 0))
      (approxLinearizedFeasibleSet hcProb.eqCon hcProb.ineqCon x ∩
        trustRegionBall (normTwoSeminorm 1) x 2) := by
    intro y hy z hz
    have hyn : y = nStep := (hcProb_mem_linFeas_iff y).mp hy.1
    have hzn : z = nStep := (hcProb_mem_linFeas_iff z).mp hz.1
    subst hyn; subst hzn
    simp
  have hmax_0 : maxScalar hcProb.obj x = 2 := by
    refine le_antisymm ?_ ?_
    · rw [maxScalar_le_iff]; intro l
      simp [hcProb, hcFun, x]; norm_num
    · refine (le_maxScalar hcProb.obj x 0).trans' ?_
      simp [hcProb, hcFun, x]; norm_num
  have hmax_n : maxScalar hcProb.obj (x + nStep) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [maxScalar_le_iff]; intro l
      simp [hcProb, hcFun, x, nStep]
    · refine (le_maxScalar hcProb.obj (x + nStep) 0).trans' ?_
      simp [hcProb, hcFun, x, nStep]
  refine ⟨hcProb, x, nStep, 2, 1, 1, 1 / 2, 1, 1 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hsm, hfl, henl, hn, hcomp, hgrad0, hdom_hess, hdom_lip, ?_⟩
  rw [hmax_0, hmax_n, hn_norm]
  norm_num

end HessNormCounterexample

section KKTRegularityCounterexamples

private noncomputable def th5C (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 2)

private noncomputable def th5X (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![th5C k]

private noncomputable def th5Δ (k : ℕ) : ℝ := (1 / 4 : ℝ) * (th5C k) ^ 2

private noncomputable def th5R (k : ℕ) : ℝ := (1 / 2 : ℝ) * (th5C k) ^ 2

private lemma th5C_pos (k : ℕ) : 0 < th5C k := by dsimp [th5C]; positivity

private lemma th5C_le_quarter (k : ℕ) : th5C k ≤ 1 / 4 := by
  dsimp [th5C]
  rw [pow_add, pow_two]
  have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma th5C_succ (k : ℕ) : th5C (k + 1) = (1 / 2 : ℝ) * th5C k := by
  dsimp [th5C]; rw [pow_succ']

private lemma th5C_le_of_le {j k : ℕ} (h : j ≤ k) : th5C k ≤ th5C j := by
  dsimp [th5C]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private lemma th5C_le_half_of_lt {j k : ℕ} (h : j < k) : th5C k ≤ (1 / 2 : ℝ) * th5C j := by
  calc th5C k ≤ th5C (j + 1) := th5C_le_of_le h
    _ = (1 / 2 : ℝ) * th5C j := th5C_succ j

private lemma th5R_le_eighth_c (k : ℕ) : th5R k ≤ (1 / 8 : ℝ) * th5C k := by
  dsimp [th5R]
  nlinarith [th5C_pos k, th5C_le_quarter k]

private lemma mem_ball_th5X_coord {k : ℕ} {y : EuclideanSpace ℝ (Fin 1)}
    (hy : y ∈ Metric.ball (th5X k) (th5R k)) :
    (7 / 8 : ℝ) * th5C k < y 0 ∧ y 0 < (9 / 8 : ℝ) * th5C k := by
  rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one] at hy
  simp only [th5X, PiLp.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs,
    Real.sqrt_sq (abs_nonneg _)] at hy
  have h1 : |y 0 - th5C k| < (1 / 8 : ℝ) * th5C k :=
    lt_of_lt_of_le hy (th5R_le_eighth_c k)
  rw [abs_sub_lt_iff] at h1
  constructor <;> linarith

private lemma ball_th5X_disjoint {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (Metric.ball (th5X j) (th5R j)) (Metric.ball (th5X k) (th5R k)) := by
  rw [Set.disjoint_left]
  intro y hyj hyk
  obtain ⟨hj_lo, hj_hi⟩ := mem_ball_th5X_coord hyj
  obtain ⟨hk_lo, hk_hi⟩ := mem_ball_th5X_coord hyk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hle := th5C_le_half_of_lt hlt
    linarith
  · have hle := th5C_le_half_of_lt hgt
    linarith

private noncomputable def th5F (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  @dite ℝ (∃ k : ℕ, y ∈ Metric.ball (th5X k) (th5R k)) (Classical.propDecidable _)
    (fun h ↦ th5C h.choose) (fun _ ↦ y 0)

private lemma th5F_eqOn_ball (k : ℕ) :
    Set.EqOn th5F (fun _ ↦ th5C k) (Metric.ball (th5X k) (th5R k)) := by
  intro y hy
  dsimp [th5F]
  split_ifs with hex
  · congr 1
    by_contra hne
    exact (Set.disjoint_left.mp (ball_th5X_disjoint hne)) hex.choose_spec hy
  · exact False.elim (hex ⟨k, hy⟩)

private lemma th5F_contDiffOn_iUnion :
    ContDiffOn ℝ 2 th5F (⋃ k : ℕ, Metric.ball (th5X k) (th5R k)) := by
  intro y hy
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
  have hmem : Metric.ball (th5X k) (th5R k) ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hk
  have hc : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ th5C k) y :=
    contDiff_const.contDiffAt
  have hcd : ContDiffAt ℝ 2 th5F y := hc.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hmem
    fun z hz ↦ th5F_eqOn_ball k hz)
  exact hcd.contDiffWithinAt

private lemma th5F_hasGradientAt_of_mem_iUnion {y : EuclideanSpace ℝ (Fin 1)}
    (hy : y ∈ ⋃ k : ℕ, Metric.ball (th5X k) (th5R k)) :
    HasGradientAt th5F 0 y := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
  have hmem : Metric.ball (th5X k) (th5R k) ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hk
  have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 1) ↦ th5C k)
      (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) y := hasFDerivAt_const (th5C k) y
  have hf : HasFDerivAt th5F (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) y :=
    hconst.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hmem fun z hz ↦ th5F_eqOn_ball k hz)
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa using hf

private lemma th5F_hasGradientAt_zero :
    HasGradientAt th5F (WithLp.toLp 2 ![1]) 0 := by
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hdiff_bound : ∀ y : EuclideanSpace ℝ (Fin 1), |th5F y - y 0| ≤ ‖y‖ ^ 2 := fun y ↦ by
    by_cases hy : ∃ k : ℕ, y ∈ Metric.ball (th5X k) (th5R k)
    · obtain ⟨k, hk⟩ := hy
      rw [th5F_eqOn_ball k hk]
      have hdist : |th5C k - y 0| < th5R k := by
        have hk' := hk
        rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one] at hk'
        simp only [th5X, PiLp.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs,
          Real.sqrt_sq (abs_nonneg _), abs_sub_comm] at hk'
        exact hk'
      obtain ⟨hlo, _⟩ := mem_ball_th5X_coord hk
      have hnorm_y : ‖y‖ = |y 0| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]
      have hy0_pos : 0 < y 0 := lt_trans (mul_pos (by norm_num) (th5C_pos k)) hlo
      have hc_le : th5C k ≤ (8 / 7 : ℝ) * ‖y‖ := by
        rw [hnorm_y, abs_of_pos hy0_pos]; linarith
      have hc_sq : (th5C k) ^ 2 ≤ (64 / 49 : ℝ) * ‖y‖ ^ 2 := by
        calc (th5C k) ^ 2 ≤ ((8 / 7 : ℝ) * ‖y‖) ^ 2 :=
              pow_le_pow_left₀ (th5C_pos k).le hc_le 2
          _ = (64 / 49 : ℝ) * ‖y‖ ^ 2 := by ring
      calc |th5C k - y 0| ≤ th5R k := hdist.le
        _ = (1 / 2 : ℝ) * (th5C k) ^ 2 := rfl
        _ ≤ (1 / 2 : ℝ) * ((64 / 49 : ℝ) * ‖y‖ ^ 2) := by linarith
        _ ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
    · dsimp [th5F]
      split_ifs
      simp
  have hlo : (fun y : EuclideanSpace ℝ (Fin 1) ↦ th5F y - th5F 0 - p0 (y - 0)) =o[𝓝 0]
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ y - 0) := by
    have h0_eq : th5F 0 = 0 := by
      have hnot0 : ¬ ∃ k : ℕ, (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball (th5X k) (th5R k) := by
        rintro ⟨k, hk⟩
        have h := (mem_ball_th5X_coord hk).1
        simp only [PiLp.zero_apply] at h
        linarith [th5C_pos k]
      dsimp [th5F]
      split_ifs
      simp
    have hbo : (fun y : EuclideanSpace ℝ (Fin 1) ↦ th5F y - th5F 0 - p0 (y - 0)) =O[𝓝 0]
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y ↦ ?_)
      rw [h0_eq, sub_zero, sub_zero, one_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (sq_nonneg ‖y‖)]
      exact hdiff_bound y
    have hpow_lo : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) =o[𝓝 0]
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ y - 0) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      rw [Metric.eventually_nhds_iff]
      refine ⟨c, hc, fun {y} hy ↦ ?_⟩
      rw [dist_zero_right] at hy
      rw [sub_zero, Real.norm_of_nonneg (sq_nonneg ‖y‖), pow_two]
      exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg y)
    exact hbo.trans_isLittleO hpow_lo
  have hf : HasFDerivAt th5F p0 0 := (hasFDerivAt_iff_isLittleO).mpr hlo
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_one]
  simp [p0]

private noncomputable def th5Prob : MultiobjectiveProblem 1 1 0 0 where
  obj _ := th5F
  eqCon i _ := Fin.elim0 i
  ineqCon j _ := Fin.elim0 j

/-- **Counterexample to KKT limit convergence without local `C^2` smoothness near the limit
point**: on the unconstrained 1D problem `th5Prob`, the sequence `x_k = ![2^{-(k+2)}]` and
`Δ_k = (1/4) 2^{-2(k+2)}` satisfies `AssCovering` (`S = C(X)`), `IsProblemSmoothOn` on `S`,
`IsUniformlyEquivNorms`, `IsFullyLinearProblemModels`, `IsInterpolatingVecAt`,
`AssNormalStepExistsBounded` (`n_k = 0 → 0`), `HasMFCQ 0`, `x_k → 0 ∈ feasibleSet`, `Δ_k → 0`,
and `ω(x_k; f, L̂_k, ‖·‖₂) = 0 → 0`, yet `HasGradientAt f ![1] 0` holds genuinely at `0`, so
`¬ prob.IsMultiobjectiveKKT 0`. -/
theorem literal_theorem5_counterexample :
    ∃ (prob : MultiobjectiveProblem 1 1 0 0)
      (xSeq : ℕ → EuclideanSpace ℝ (Fin 1)) (ΔSeq : ℕ → ℝ)
      (mf : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (mg : ℕ → Fin 0 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (mh : ℕ → Fin 0 → EuclideanSpace ℝ (Fin 1) → ℝ),
      let S := coveringSet xSeq (fun _ ↦ normTwoSeminorm 1) ΔSeq
      HasCoveringRadii 1 ΔSeq ΔSeq ∧
        IsProblemSmoothOn prob.obj prob.ineqCon prob.eqCon S 1 1 1 ∧
        IsUniformlyEquivNorms 1 (fun _ ↦ normTwoSeminorm 1) (fun _ ↦ normTwoSeminorm 1) ∧
        IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
          mf mg mh S xSeq ΔSeq (fun _ ↦ normTwoSeminorm 1) 1 1 1 1 2 2 1 2 2 1 2 2 1 ∧
        (∀ k, AssNormalStepExistsBounded prob 1 1 (xSeq k) (normTwoSeminorm 1) (mh k) (mg k)) ∧
        (∀ k, xSeq k ∈ S) ∧
        Tendsto xSeq atTop (𝓝 0) ∧
        Tendsto ΔSeq atTop (𝓝 0) ∧
        prob.IsFeasible 0 ∧
        prob.HasMFCQ 0 ∧
        (∀ k, critVal prob.obj (xSeq k) (approxLinearizedFeasibleSet (mh k) (mg k) (xSeq k))
          (normTwoSeminorm 1) = 0) ∧
        HasGradientAt (prob.obj 0) (WithLp.toLp 2 ![1]) 0 ∧
        ¬ prob.IsMultiobjectiveKKT 0 := by
  let S := coveringSet th5X (fun _ ↦ normTwoSeminorm 1) th5Δ
  let U : Set (EuclideanSpace ℝ (Fin 1)) := ⋃ k : ℕ, Metric.ball (th5X k) (th5R k)
  let mf : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun k _ _ ↦ th5C k
  let mg : ℕ → Fin 0 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ j _ ↦ Fin.elim0 j
  let mh : ℕ → Fin 0 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ i _ ↦ Fin.elim0 i
  have hΔ_pos : ∀ k, 0 < th5Δ k := fun k ↦ mul_pos (by norm_num) (pow_pos (th5C_pos k) 2)
  have hR_pos : ∀ k, 0 < th5R k := fun k ↦ mul_pos (by norm_num) (pow_pos (th5C_pos k) 2)
  have hcov_rad : HasCoveringRadii 1 th5Δ th5Δ := by
    rw [hasCoveringRadii_def]
    refine ⟨zero_lt_one, fun k ↦ ⟨hΔ_pos k, le_rfl, ?_⟩⟩
    dsimp [th5Δ]
    nlinarith [th5C_pos k, th5C_le_quarter k]
  have hS_sub_U : S ⊆ U := by
    intro y hy
    obtain ⟨k, hk⟩ := (mem_coveringSet_iff th5X (fun _ ↦ normTwoSeminorm 1) th5Δ y).mp hy
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    rw [normTwoSeminorm_apply] at hk
    have hlt : th5Δ k < th5R k := by
      dsimp [th5Δ, th5R]; nlinarith [th5C_pos k]
    exact hk.trans_lt hlt
  have hgrad_U : ∀ y ∈ U, gradient th5F y = 0 := fun y hy ↦
    (th5F_hasGradientAt_of_mem_iUnion hy).gradient
  have hsm : IsProblemSmoothOn th5Prob.obj th5Prob.ineqCon th5Prob.eqCon S 1 1 1 := by
    rw [isProblemSmoothOn_def, isSmoothLipGradFamilyOn_def, isSmoothLipGradFamilyOn_def,
      isSmoothLipGradFamilyOn_def]
    refine ⟨⟨zero_lt_one, fun l ↦ ?_⟩,
      ⟨zero_lt_one, fun j ↦ Fin.elim0 j⟩, ⟨zero_lt_one, fun i ↦ Fin.elim0 i⟩⟩
    obtain rfl : l = 0 := Subsingleton.elim l 0
    rw [isSmoothLipGradOn_def]
    refine ⟨zero_lt_one, U, isOpen_iUnion fun _ ↦ Metric.isOpen_ball,
      hS_sub_U, th5F_contDiffOn_iUnion, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [show th5Prob.obj 0 = th5F from rfl, hgrad_U x (hS_sub_U hx), hgrad_U y (hS_sub_U hy),
      dist_self]
    exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  have hnorms : IsUniformlyEquivNorms 1 (fun _ ↦ normTwoSeminorm 1) (fun _ ↦ normTwoSeminorm 1) :=
    (isUniformlyEquivNorms_def ..).mpr
      ⟨le_rfl, fun _ ↦ ⟨isEquivNorm_normTwoSeminorm 1, isEquivNorm_normTwoSeminorm 1⟩⟩
  have henl : IsEnlargedConstants 1 1 1 2 2 :=
    (isEnlargedConstants_def ..).mpr ⟨by norm_num, by norm_num⟩
  have hfl : IsFullyLinearProblemModels th5Prob.obj th5Prob.ineqCon th5Prob.eqCon
      mf mg mh S th5X th5Δ (fun _ ↦ normTwoSeminorm 1) 1 1 1 1 2 2 1 2 2 1 2 2 1 := by
    rw [isFullyLinearProblemModels_def]
    refine ⟨henl, henl, henl, fun k ↦ ?_⟩
    simp only [isFullyLinearVecOn_def, isFullyLinearOn_def, isInterpolatingVecAt_def]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, fun l ↦ ?_⟩,
      ⟨by norm_num, by norm_num, by norm_num, fun j ↦ Fin.elim0 j⟩,
      ⟨by norm_num, by norm_num, by norm_num, fun i ↦ Fin.elim0 i⟩,
      fun l ↦ ?_, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩
    · obtain rfl : l = 0 := Subsingleton.elim l 0
      refine ⟨by norm_num, by norm_num, by norm_num, fun _ ↦ differentiableAt_const _,
        ?_, fun ξ hξ ↦ ?_⟩
      · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
        have hg : ∀ z, gradient (mf k 0) z = 0 := fun z ↦
          (hasGradientAt_const z (th5C k)).gradient
        rw [hg x, hg y, dist_self]
        exact mul_nonneg (by norm_num) dist_nonneg
      · have hξ_ball : ξ ∈ Metric.ball (th5X k) (th5R k) := by
          have hmem := hξ.1
          rw [mem_trustRegionBall_iff, normTwoSeminorm_apply] at hmem
          rw [Metric.mem_ball, dist_eq_norm]
          exact hmem.trans_lt (by dsimp [th5Δ, th5R]; nlinarith [th5C_pos k])
        have hξ_U : ξ ∈ U := Set.mem_iUnion.mpr ⟨k, hξ_ball⟩
        have hf_eq : th5Prob.obj 0 ξ = th5C k := th5F_eqOn_ball k hξ_ball
        have hgf_eq : gradient (th5Prob.obj 0) ξ = 0 := hgrad_U ξ hξ_U
        have hgm_eq : gradient (mf k 0) ξ = 0 := (hasGradientAt_const ξ (th5C k)).gradient
        rw [hf_eq, hgf_eq, hgm_eq]
        simp only [mf, sub_self, abs_zero, norm_zero]
        exact ⟨mul_nonneg (by norm_num) (hΔ_pos k).le,
          mul_nonneg (by norm_num) (pow_nonneg (hΔ_pos k).le 2)⟩
    · obtain rfl : l = 0 := Subsingleton.elim l 0
      have hk_ball : th5X k ∈ Metric.ball (th5X k) (th5R k) := Metric.mem_ball_self (hR_pos k)
      exact (th5F_eqOn_ball k hk_ball).symm
  have hnorm_ass : ∀ k,
      AssNormalStepExistsBounded th5Prob 1 1 (th5X k) (normTwoSeminorm 1) (mh k) (mg k) := by
    intro k
    rw [assNormalStepExistsBounded_iff]
    intro _
    refine ⟨0, (isNormalStep_iff ..).mpr ⟨by
      rw [mem_approxLinearizedFeasibleSet_iff]
      exact ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩, fun _ _ ↦ by simp⟩, ?_⟩
    simpa [normTwoSeminorm_apply] using th5Prob.infeasibility_nonneg (th5X k)
  have hx_mem : ∀ k, th5X k ∈ S :=
    iterate_mem_coveringSet th5X (fun _ ↦ normTwoSeminorm 1) th5Δ th5Δ hcov_rad
  have hc_lim : Tendsto th5C atTop (𝓝 0) := by
    have hEq : th5C = fun k ↦ (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) := by
      ext k; dsimp [th5C]; rw [pow_add]; norm_num
    rw [hEq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const (1 / 4 : ℝ)
  have hx_lim : Tendsto th5X atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hc_lim
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [th5X, Real.sqrt_sq_eq_abs, abs_of_pos (th5C_pos k)]
  have hΔ_lim : Tendsto th5Δ atTop (𝓝 0) := by
    change Tendsto (fun k ↦ (1 / 4 : ℝ) * th5C k ^ 2) atTop (𝓝 0)
    simpa using (hc_lim.pow 2).const_mul (1 / 4 : ℝ)
  have hfeas0 : th5Prob.IsFeasible 0 :=
    (th5Prob.isFeasible_iff 0).mpr ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  have hmfcq0 : th5Prob.HasMFCQ 0 := by
    rw [th5Prob.hasMFCQ_iff]
    exact ⟨linearIndependent_empty_type, 0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  have hcrit : ∀ k, critVal th5Prob.obj (th5X k)
      (approxLinearizedFeasibleSet (mh k) (mg k) (th5X k)) (normTwoSeminorm 1) = 0 := by
    intro k
    have hmemk : th5X k ∈ approxLinearizedFeasibleSet (mh k) (mg k) (th5X k) := by
      rw [mem_approxLinearizedFeasibleSet_iff]; exact ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
    refine le_antisymm ?_ (critVal_nonneg hmemk (isEquivNorm_normTwoSeminorm 1))
    rw [critVal_def]
    have hbd := critRadiusVal_le_norm_gradient_mul (mf := th5Prob.obj) hmemk
      (isEquivNorm_normTwoSeminorm 1) zero_le_one (0 : Fin 1)
    have hxU : th5X k ∈ U := Set.mem_iUnion.mpr ⟨k, Metric.mem_ball_self (hR_pos k)⟩
    have hg0 : gradient (th5Prob.obj 0) (th5X k) = 0 := hgrad_U (th5X k) hxU
    rw [hg0, norm_zero, zero_mul, zero_mul] at hbd
    exact hbd
  have hnot_kkt : ¬ th5Prob.IsMultiobjectiveKKT 0 := by
    rw [th5Prob.isMultiobjectiveKKT_iff]
    rintro ⟨_, -, -, -, w, _, lam, hw_nn, hw_sum, hlam_nn, _, hstat⟩
    have hw0 : w 0 = 1 := by simpa [Fin.sum_univ_one] using hw_sum
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, hw0, one_smul] at hstat
    change gradient th5F 0 = 0 at hstat
    rw [th5F_hasGradientAt_zero.gradient] at hstat
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hstat
    norm_num at h0
  exact ⟨th5Prob, th5X, th5Δ, mf, mg, mh, hcov_rad, hsm, hnorms, hfl, hnorm_ass, hx_mem,
    hx_lim, hΔ_lim, hfeas0, hmfcq0, hcrit, th5F_hasGradientAt_zero, hnot_kkt⟩

private noncomputable def th5NoNormProb : MultiobjectiveProblem 1 1 0 1 where
  obj _ y := (y 0 + 1) ^ 2
  eqCon i _ := Fin.elim0 i
  ineqCon _ y := y 0

private lemma hasGradientAt_th5NoNorm_obj (y : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (th5NoNormProb.obj 0) (WithLp.toLp 2 ![2 * (y 0 + 1)]) y := by
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hadd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ p0 x + 1) p0 y :=
    p0.hasFDerivAt.add_const (1 : ℝ)
  have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ (p0 x + 1) ^ 2)
      (((2 : ℕ) • (p0 y + 1) ^ (2 - 1)) • p0) y := HasFDerivAt.pow hadd 2
  have hf : HasFDerivAt (th5NoNormProb.obj 0) ((2 * (y 0 + 1)) • p0) y := by
    rw [show (2 * (y 0 + 1)) • p0 = ((2 : ℕ) • (p0 y + 1) ^ (2 - 1)) • p0 by
      congr 1; simp [p0]; ring]
    exact hp
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_one]
  simp [p0, smul_eq_mul, mul_comm]

private lemma gradient_th5NoNorm_ineq (y : EuclideanSpace ℝ (Fin 1)) :
    gradient (th5NoNormProb.ineqCon 0) y = WithLp.toLp 2 ![1] := by
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hf : HasFDerivAt (th5NoNormProb.ineqCon 0) p0 y := p0.hasFDerivAt
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
  rw [toDual_gradient, hf.fderiv]
  ext v
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_one]
  simp [p0]

/-- **Counterexample to omitting `n^k → 0` under global `C^∞` smoothness**:
on `f(y) = (y₀ + 1)²`, `g(y) = y₀`, the constant sequence `x^k = 0` with `n^k = ![-1]` (`n^k ↛ 0`)
and `Δ_k = 2^{-(k+1)} → 0` satisfies `AssClosedBoundedSmooth`, `IsUniformlyEquivNorms`,
`IsFullyLinearProblemModels`, `x^k + n^k ∈ L̂_k`, `HasMFCQ 0`, and `ω(x_n^k; f, L̂_k, ‖·‖₂) = 0`,
yet `0` fails `IsMultiobjectiveKKT`. -/
theorem theorem5_without_normal_conv_counterexample :
    ∃ (prob : MultiobjectiveProblem 1 1 0 1)
      (xSeq nSeq : ℕ → EuclideanSpace ℝ (Fin 1)) (ΔSeq : ℕ → ℝ),
      let S := coveringSet xSeq (fun _ ↦ normTwoSeminorm 1) ΔSeq
      HasCoveringRadii 1 ΔSeq ΔSeq ∧
        AssClosedBoundedSmooth prob S 2 1 1 ∧
        IsUniformlyEquivNorms 1 (fun _ ↦ normTwoSeminorm 1) (fun _ ↦ normTwoSeminorm 1) ∧
        IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
          (fun _ ↦ prob.obj) (fun _ ↦ prob.ineqCon) (fun _ ↦ prob.eqCon)
          S xSeq ΔSeq (fun _ ↦ normTwoSeminorm 1) 1 2 1 1 4 4 2 4 4 1 4 4 1 ∧
        (∀ k, xSeq k ∈ S) ∧
        (∀ k, xSeq k + nSeq k ∈ approxLinearizedFeasibleSet prob.eqCon prob.ineqCon (xSeq k)) ∧
        Tendsto xSeq atTop (𝓝 0) ∧
        ¬ Tendsto nSeq atTop (𝓝 0) ∧
        Tendsto ΔSeq atTop (𝓝 0) ∧
        prob.IsFeasible 0 ∧
        prob.HasMFCQ 0 ∧
        (∀ k, critVal prob.obj (xSeq k + nSeq k)
          (approxLinearizedFeasibleSet prob.eqCon prob.ineqCon (xSeq k))
          (normTwoSeminorm 1) = 0) ∧
        ¬ prob.IsMultiobjectiveKKT 0 := by
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let nSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![-1]
  let ΔSeq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  let S := coveringSet xSeq (fun _ ↦ normTwoSeminorm 1) ΔSeq
  have hcov_rad : HasCoveringRadii 1 ΔSeq ΔSeq := by
    rw [hasCoveringRadii_def]
    refine ⟨zero_lt_one, fun k ↦ ⟨by dsimp [ΔSeq]; positivity, le_rfl, ?_⟩⟩
    dsimp [ΔSeq]
    rw [pow_succ']
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hx_mem : ∀ k, xSeq k ∈ S :=
    iterate_mem_coveringSet xSeq (fun _ ↦ normTwoSeminorm 1) ΔSeq ΔSeq hcov_rad
  have hS_sub : S ⊆ Metric.closedBall 0 1 := by
    intro y hy
    obtain ⟨k, hk⟩ := (mem_coveringSet_iff xSeq (fun _ ↦ normTwoSeminorm 1) ΔSeq y).mp hy
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [normTwoSeminorm_apply] at hk
    have hΔ : ΔSeq k ≤ 1 := by
      dsimp [ΔSeq]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    simpa [xSeq] using hk.trans hΔ
  have hlip_f : LipschitzWith (Real.toNNReal 2) (gradient (th5NoNormProb.obj 0)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [(hasGradientAt_th5NoNorm_obj x).gradient, (hasGradientAt_th5NoNorm_obj y).gradient,
      dist_eq_norm, dist_eq_norm]
    have h1 : ‖WithLp.toLp 2 ![2 * (x 0 + 1)] - WithLp.toLp 2 ![2 * (y 0 + 1)]‖ =
        2 * |x 0 - y 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, PiLp.sub_apply,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      rw [Real.sqrt_sq_eq_abs,
        show 2 * (x 0 + 1) - 2 * (y 0 + 1) = 2 * (x 0 - y 0) by ring, abs_mul]
      norm_num
    have h2 : |x 0 - y 0| ≤ ‖x - y‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]
    have hcoe : (Real.toNNReal 2 : ℝ) = 2 := Real.coe_toNNReal 2 (by norm_num)
    rw [h1, hcoe]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hlip_g : LipschitzWith (Real.toNNReal 1) (gradient (th5NoNormProb.ineqCon 0)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [gradient_th5NoNorm_ineq x, gradient_th5NoNorm_ineq y, dist_self]
    exact mul_nonneg (by norm_num) dist_nonneg
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hsm_prob : IsProblemSmoothOn th5NoNormProb.obj th5NoNormProb.ineqCon th5NoNormProb.eqCon
      (Metric.closedBall 0 1) 2 1 1 := by
    rw [isProblemSmoothOn_def, isSmoothLipGradFamilyOn_def, isSmoothLipGradFamilyOn_def,
      isSmoothLipGradFamilyOn_def]
    simp only [isSmoothLipGradOn_def]
    refine ⟨⟨by norm_num, fun l ↦ by
        obtain rfl : l = 0 := Subsingleton.elim l 0
        exact ⟨by norm_num, Set.univ, isOpen_univ, Set.subset_univ _,
          ((p0.contDiff.add contDiff_const).pow 2).contDiffOn, hlip_f.lipschitzOnWith⟩⟩,
      ⟨by norm_num, fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        exact ⟨by norm_num, Set.univ, isOpen_univ, Set.subset_univ _,
          p0.contDiff.contDiffOn, hlip_g.lipschitzOnWith⟩⟩,
      ⟨by norm_num, fun i ↦ Fin.elim0 i⟩⟩
  have hcb : AssClosedBoundedSmooth th5NoNormProb S 2 1 1 :=
    (assClosedBoundedSmooth_iff ..).mpr ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1,
      hS_sub, hsm_prob⟩
  have hnorms : IsUniformlyEquivNorms 1 (fun _ ↦ normTwoSeminorm 1) (fun _ ↦ normTwoSeminorm 1) :=
    (isUniformlyEquivNorms_def ..).mpr
      ⟨le_rfl, fun _ ↦ ⟨isEquivNorm_normTwoSeminorm 1, isEquivNorm_normTwoSeminorm 1⟩⟩
  have henlF : IsEnlargedConstants 1 2 2 4 4 :=
    (isEnlargedConstants_def ..).mpr ⟨by norm_num, by norm_num⟩
  have henlG : IsEnlargedConstants 1 1 1 4 4 :=
    (isEnlargedConstants_def ..).mpr ⟨by norm_num, by norm_num⟩
  have hfl : IsFullyLinearProblemModels th5NoNormProb.obj th5NoNormProb.ineqCon
      th5NoNormProb.eqCon (fun _ ↦ th5NoNormProb.obj) (fun _ ↦ th5NoNormProb.ineqCon)
      (fun _ ↦ th5NoNormProb.eqCon) S xSeq ΔSeq (fun _ ↦ normTwoSeminorm 1)
      1 2 1 1 4 4 2 4 4 1 4 4 1 := by
    rw [isFullyLinearProblemModels_def]
    refine ⟨henlF, henlG, henlG, fun k ↦ ?_⟩
    simp only [isFullyLinearVecOn_def, isFullyLinearOn_def, isInterpolatingVecAt_def]
    refine ⟨?_, ?_, ?_, fun _ ↦ trivial, fun _ ↦ trivial, fun i ↦ Fin.elim0 i⟩
    · refine ⟨by norm_num, by norm_num, by norm_num, fun l ↦ by
        obtain rfl : l = 0 := Subsingleton.elim l 0
        refine ⟨by norm_num, by norm_num, by norm_num,
          fun z ↦ (hasGradientAt_th5NoNorm_obj z).differentiableAt, hlip_f, fun ξ _ ↦ ?_⟩
        simp only [sub_self, norm_zero, abs_zero]
        exact ⟨by positivity, by positivity⟩⟩
    · refine ⟨by norm_num, by norm_num, by norm_num, fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        refine ⟨by norm_num, by norm_num, by norm_num,
          fun _ ↦ p0.differentiableAt, hlip_g, fun ξ _ ↦ ?_⟩
        simp only [sub_self, norm_zero, abs_zero]
        exact ⟨by positivity, by positivity⟩⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, fun i ↦ Fin.elim0 i⟩
  have hn_mem : ∀ k, xSeq k + nSeq k ∈
      approxLinearizedFeasibleSet th5NoNormProb.eqCon th5NoNormProb.ineqCon (xSeq k) := fun k ↦ by
    rw [mem_approxLinearizedFeasibleSet_iff]
    refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [gradient_th5NoNorm_ineq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_one]
    simp [th5NoNormProb, xSeq, nSeq]
  have hn_nlim : ¬ Tendsto nSeq atTop (𝓝 0) := fun hlim ↦ by
    have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    norm_num [nSeq] at hval
  have hΔ_lim : Tendsto ΔSeq atTop (𝓝 0) := by
    have hEq : ΔSeq = fun k ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := by
      ext k; dsimp [ΔSeq]; rw [pow_succ]
    rw [hEq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const (1 / 2 : ℝ)
  have hfeas0 : th5NoNormProb.IsFeasible 0 :=
    (th5NoNormProb.isFeasible_iff 0).mpr ⟨fun i ↦ Fin.elim0 i, fun j ↦ by simp [th5NoNormProb]⟩
  have hmfcq0 : th5NoNormProb.HasMFCQ 0 := by
    rw [th5NoNormProb.hasMFCQ_iff]
    refine ⟨linearIndependent_empty_type, WithLp.toLp 2 ![-1], fun i ↦ Fin.elim0 i, fun j _ ↦ ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [gradient_th5NoNorm_ineq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_one]
    simp
  have hcrit : ∀ k, critVal th5NoNormProb.obj (xSeq k + nSeq k)
      (approxLinearizedFeasibleSet th5NoNormProb.eqCon th5NoNormProb.ineqCon (xSeq k))
      (normTwoSeminorm 1) = 0 := fun k ↦ by
    refine le_antisymm ?_ (critVal_nonneg (hn_mem k) (isEquivNorm_normTwoSeminorm 1))
    rw [critVal_def]
    have hbd := critRadiusVal_le_norm_gradient_mul (mf := th5NoNormProb.obj) (hn_mem k)
      (isEquivNorm_normTwoSeminorm 1) zero_le_one (0 : Fin 1)
    have hg0 : gradient (th5NoNormProb.obj 0) (xSeq k + nSeq k) = 0 := by
      rw [(hasGradientAt_th5NoNorm_obj _).gradient]
      ext m; fin_cases m; simp [xSeq, nSeq]
    rw [hg0, norm_zero, zero_mul, zero_mul] at hbd
    exact hbd
  have hnot_kkt : ¬ th5NoNormProb.IsMultiobjectiveKKT 0 := by
    rw [th5NoNormProb.isMultiobjectiveKKT_iff]
    rintro ⟨_, -, -, -, w, _, lam, _, hw_sum, hlam_nn, _, hstat⟩
    have hw0 : w 0 = 1 := by simpa [Fin.sum_univ_one] using hw_sum
    have hg0 : gradient (th5NoNormProb.obj 0) 0 = WithLp.toLp 2 ![2] := by
      rw [(hasGradientAt_th5NoNorm_obj 0).gradient]
      ext m; fin_cases m; simp
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, hw0, one_smul, hg0,
      gradient_th5NoNorm_ineq] at hstat
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hstat
    have hlam0 : 0 ≤ lam 0 := hlam_nn 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      Matrix.cons_val_zero] at h0
    linarith
  exact ⟨th5NoNormProb, xSeq, nSeq, ΔSeq, hcov_rad, hcb, hnorms, hfl, hx_mem, hn_mem,
    tendsto_const_nhds, hn_nlim, hΔ_lim, hfeas0, hmfcq0, hcrit, hnot_kkt⟩

end KKTRegularityCounterexamples

end Papers.arxiv_2208_12094
