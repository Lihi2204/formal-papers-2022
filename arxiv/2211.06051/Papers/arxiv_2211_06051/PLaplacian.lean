module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Huhtanen, Olavi Nevanlinna,
   "Gradients of Quotients and Eigenvalue Problems", arXiv:2211.06051,
   https://arxiv.org/abs/2211.06051, DOI: https://doi.org/10.1007/s10543-025-01064-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06051.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Matrix `p`-Laplacian, Deflation Dichotomy, and Generalized `p`-Laplacian (Section 3, Part 2)

Formalizes Section 3, Part 2 (`folded.tex:782-925`) of Marko Huhtanen and Olavi Nevanlinna,
*"Gradients of Quotients and Eigenvalue Problems"* (`arXiv:2211.06051`), under standard Lean
axioms:

1. Differentiability and conjugate co-gradient of `pNormPow p` and `y ↦ pNormPow p (matMul M y)`
   for `1 < p`, together with `(p - 1, p - 1)`-homogeneity and gradient eigenvalue structure.
2. Theorem 3.5 (`folded.tex:785-804`): Rayleigh-type quotient identity for the matrix
   `p`-Laplacian, characterization of critical points as eigenvectors, and existence of largest
   and smallest eigenvalues attaining the maximum and minimum of the quotient.
3. Deflation dichotomy (`folded.tex:832-858`): dual vector `dualVec p u`, orthogonal-complement
   restriction via `W`, critical-point dichotomy (new eigenvector or residual parallel to
   `dualVec p u`), and attainment of extrema when `W` is injective.
4. `ℂ`-linearity of eigenvectors and `ℂ`-multiplicativity of `L(z) = |z|^{2-p} ∘ A(z)`
   (`folded.tex:869-876`).
5. Theorem 3.6 (`folded.tex:885-924`): realness and non-negativity of the spectrum when
   `M₃ = M₁ᴴ = M`; counterexample showing unboundedness of the spectrum for `1 < p < 2`; sharp
   boundedness repair for `2 ≤ p`; and the conjugate co-gradient of the trial quotient.
-/

namespace Papers.arxiv_2211_06051

open Complex Matrix
open scoped ComplexConjugate InnerProductSpace Topology

public section

variable {n m : ℕ}

/-! ### Helper lemmas for rectangular matrix maps and coordinatewise norms -/

private lemma differentiableAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hgx : g x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  have hinv : DifferentiableAt ℝ (fun y ↦ (g y)⁻¹) x :=
    ((hasDerivAt_inv hgx).comp_hasFDerivAt x hg.hasFDerivAt).differentiableAt
  have hmul : DifferentiableAt ℝ (fun y ↦ f y * (g y)⁻¹) x := hf.mul hinv
  simpa only [div_eq_mul_inv] using hmul

private lemma cInner_toEuclideanLin_left (W : Matrix (Fin n) (Fin m) ℂ)
    (u : EuclideanSpace ℂ (Fin m)) (v : EuclideanSpace ℂ (Fin n)) :
    cInner (Matrix.toEuclideanLin W u) v = cInner u (Matrix.toEuclideanLin Wᴴ v) := by
  rw [cInner_eq_star_dotProduct, cInner_eq_star_dotProduct]
  change star (WithLp.ofLp v) ⬝ᵥ (W *ᵥ WithLp.ofLp u) =
    star (Wᴴ *ᵥ WithLp.ofLp v) ⬝ᵥ WithLp.ofLp u
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

private lemma cInner_toEuclideanLin_right (W : Matrix (Fin n) (Fin m) ℂ)
    (u : EuclideanSpace ℂ (Fin n)) (v : EuclideanSpace ℂ (Fin m)) :
    cInner u (Matrix.toEuclideanLin W v) = cInner (Matrix.toEuclideanLin Wᴴ u) v := by
  rw [cInner_toEuclideanLin_left, Matrix.conjTranspose_conjTranspose]

private lemma toEuclideanLin_mul_apply (M : Matrix (Fin n) (Fin n) ℂ)
    (W : Matrix (Fin n) (Fin m) ℂ) (y : EuclideanSpace ℂ (Fin m)) :
    Matrix.toEuclideanLin (M * W) y = matMul M (Matrix.toEuclideanLin W y) := by
  ext i
  rw [matMul_apply]
  change ((M * W) *ᵥ WithLp.ofLp y) i = (M *ᵥ (W *ᵥ WithLp.ofLp y)) i
  rw [Matrix.mulVec_mulVec]

/-- Chain rule for `conjCoGrad` under a complex-linear map given by a rectangular matrix `W`. -/
theorem conjCoGrad_comp_toEuclideanLin {f : EuclideanSpace ℂ (Fin n) → ℝ}
    (W : Matrix (Fin n) (Fin m) ℂ) {w : EuclideanSpace ℂ (Fin m)}
    (hf : DifferentiableAt ℝ f (Matrix.toEuclideanLin W w)) :
    conjCoGrad (fun y ↦ f (Matrix.toEuclideanLin W y)) w =
      Matrix.toEuclideanLin Wᴴ (conjCoGrad f (Matrix.toEuclideanLin W w)) := by
  let L : EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    ((Matrix.toEuclideanLin W).toContinuousLinearMap).restrictScalars ℝ
  have hcomp : HasFDerivAt (fun y ↦ f (Matrix.toEuclideanLin W y))
      ((fderiv ℝ f (L w)).comp L) w :=
    hf.hasFDerivAt.comp w L.hasFDerivAt
  apply conjCoGrad_eq_of_fderiv hcomp.differentiableAt
  intro h
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (Matrix.toEuclideanLin W w) (Matrix.toEuclideanLin W h) = _
  rw [fderiv_eq_two_mul_re_cInner_conjCoGrad hf, cInner_toEuclideanLin_right]

private lemma hasFDerivAt_coord_norm_sq (i : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y i‖ ^ 2)
      ((2 : ℝ) • Complex.reCLM.comp
        (((innerSL ℂ (EuclideanSpace.single i (z i))).restrictScalars ℝ))) z := by
  let L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
    (2 : ℝ) • Complex.reCLM.comp ((innerSL ℂ (EuclideanSpace.single i (z i))).restrictScalars ℝ)
  have hL : ∀ h : EuclideanSpace ℂ (Fin n), L h = 2 * (z i * conj (h i)).re := by
    intro h
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
      smul_eq_mul]
    rw [EuclideanSpace.inner_single_left]
    have hconj : conj (conj (z i) * h i) = z i * conj (h i) := by
      simp [map_mul]
    rw [← Complex.conj_re (conj (z i) * h i), hconj]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h : EuclideanSpace ℂ (Fin n) ↦
      ‖(z + h) i‖ ^ 2 - ‖z i‖ ^ 2 - L h) = fun h ↦ ‖h i‖ ^ 2 := by
    ext h
    rw [hL h, PiLp.add_apply]
    have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = (w * conj w).re := fun w ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hsq (z i + h i), hsq (z i), hsq (h i)]
    have hexp : ((z i + h i) * conj (z i + h i)).re =
        (z i * conj (z i)).re + 2 * (z i * conj (h i)).re + (h i * conj (h i)).re := by
      rw [map_add, add_mul, mul_add, mul_add, Complex.add_re, Complex.add_re, Complex.add_re]
      have hsym : (h i * conj (z i)).re = (z i * conj (h i)).re := by
        rw [← Complex.conj_re (h i * conj (z i)), map_mul, starRingEnd_self_apply, mul_comm]
      linarith
    linarith
  rw [hrem]
  have hbound : (fun h : EuclideanSpace ℂ (Fin n) ↦ ‖h i‖ ^ 2)
      =O[𝓝 (0 : EuclideanSpace ℂ (Fin n))] (fun h ↦ ‖h‖ ^ 2) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ ?_)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    have hi : ‖h i‖ ≤ ‖h‖ := PiLp.norm_apply_le h i
    nlinarith [norm_nonneg (h i), norm_nonneg h]
  have hsq : (fun h : EuclideanSpace ℂ (Fin n) ↦ ‖h‖ ^ 2)
      =o[𝓝 (0 : EuclideanSpace ℂ (Fin n))] (fun h ↦ h) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    refine Metric.eventually_nhds_iff.mpr ⟨c, hc, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  exact hbound.trans_isLittleO hsq

private lemma coord_norm_rpow_eq_sq_rpow (p : ℝ) (c : ℂ) :
    ‖c‖ ^ p = (‖c‖ ^ 2) ^ (p / 2) := by
  rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg c)]
  congr 1
  ring

/-! ### 1. Differentiability and conjugate co-gradient of `pNormPow p` -/

/-- For `1 < p`, the coordinate `p`-th power `y ↦ ‖y i‖ ^ p` is Fréchet differentiable everywhere
on `EuclideanSpace ℂ (Fin n)`, with derivative `h ↦ p * ‖z i‖ ^ (p - 2) * Re (z i * conj (h i))`. -/
theorem hasFDerivAt_norm_rpow {p : ℝ} (hp : 1 < p) (i : Fin n)
    (z : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y i‖ ^ p)
      ((p * ‖z i‖ ^ (p - 2)) • Complex.reCLM.comp
        ((innerSL ℂ (EuclideanSpace.single i (z i))).restrictScalars ℝ)) z := by
  by_cases hzi : z i = 0
  · have hzero : ((p * ‖z i‖ ^ (p - 2)) • Complex.reCLM.comp
        ((innerSL ℂ (EuclideanSpace.single i (z i))).restrictScalars ℝ)) = 0 := by
      ext h
      simp [hzi, EuclideanSpace.inner_single_left]
    rw [hzero, hasFDerivAt_iff_isLittleO_nhds_zero]
    have hfun : (fun h : EuclideanSpace ℂ (Fin n) ↦
        ‖(z + h) i‖ ^ p - ‖z i‖ ^ p - (0 : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) h) =
        fun h ↦ ‖h i‖ ^ p := by
      ext h
      have hp0 : p ≠ 0 := by linarith
      simp [PiLp.add_apply, hzi, Real.zero_rpow hp0]
    rw [hfun, Asymptotics.isLittleO_iff]
    intro c hc
    have hp1 : 0 < p - 1 := by linarith
    have hpos : 0 < c ^ ((p - 1)⁻¹) := Real.rpow_pos_of_pos hc _
    refine Metric.eventually_nhds_iff.mpr ⟨c ^ ((p - 1)⁻¹), hpos, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hi : ‖h i‖ ≤ ‖h‖ := PiLp.norm_apply_le h i
    have h1 : ‖h i‖ ^ p ≤ ‖h‖ ^ p := Real.rpow_le_rpow (norm_nonneg _) hi (by linarith)
    have h2 : ‖h‖ ^ p = ‖h‖ ^ (p - 1) * ‖h‖ := by
      by_cases hh0 : ‖h‖ = 0
      · have hp0 : p ≠ 0 := by linarith
        have hp1' : p - 1 ≠ 0 := by linarith
        simp [hh0, Real.zero_rpow hp0, Real.zero_rpow hp1']
      · have hhpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
        conv_rhs => rhs; rw [← Real.rpow_one ‖h‖]
        rw [← Real.rpow_add hhpos]
        simp
    have h3 : ‖h‖ ^ (p - 1) ≤ c := by
      calc ‖h‖ ^ (p - 1)
          ≤ (c ^ ((p - 1)⁻¹)) ^ (p - 1) :=
            Real.rpow_le_rpow (norm_nonneg h) hh.le hp1.le
        _ = c := by
            rw [← Real.rpow_mul hc.le, inv_mul_cancel₀ hp1.ne', Real.rpow_one]
    calc ‖h i‖ ^ p ≤ ‖h‖ ^ p := h1
      _ = ‖h‖ ^ (p - 1) * ‖h‖ := h2
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg h)
  · have hpos : 0 < ‖z i‖ := norm_pos_iff.mpr hzi
    have hsqpos : 0 < ‖z i‖ ^ 2 := sq_pos_of_pos hpos
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (p / 2))
        ((p / 2) * (‖z i‖ ^ 2) ^ (p / 2 - 1)) (‖z i‖ ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hsqpos.ne')
    have hcomp := hpow.comp_hasFDerivAt z (hasFDerivAt_coord_norm_sq i z)
    convert hcomp using 1
    · ext y
      exact coord_norm_rpow_eq_sq_rpow p (y i)
    · ext h
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        Complex.reCLM_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
        smul_eq_mul]
      have hexp : (‖z i‖ ^ 2) ^ (p / 2 - 1) = ‖z i‖ ^ (p - 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hpos.le]
        congr 1
        ring
      rw [hexp]
      ring

/-- For `1 < p`, `pNormPow p` is Fréchet differentiable everywhere on `EuclideanSpace ℂ (Fin n)`. -/
theorem differentiable_pNormPow {p : ℝ} (hp : 1 < p) :
    Differentiable ℝ (pNormPow p (n := n)) := by
  intro z
  have hfun : pNormPow p (n := n) = fun y ↦ ∑ i : Fin n, ‖y i‖ ^ p := by
    ext y
    exact pNormPow_def p y
  rw [hfun]
  exact DifferentiableAt.fun_sum fun i _ ↦ (hasFDerivAt_norm_rpow hp i z).differentiableAt

/-- For `1 < p`, the conjugate co-gradient of `pNormPow p` is `(p / 2) • pLaplacianB p z`. -/
theorem conjCoGrad_pNormPow {p : ℝ} (hp : 1 < p) (z : EuclideanSpace ℂ (Fin n)) :
    conjCoGrad (pNormPow p) z = ((p / 2 : ℝ) : ℂ) • pLaplacianB p z := by
  have hfun : pNormPow p (n := n) = fun y ↦ ∑ i : Fin n, ‖y i‖ ^ p := by
    ext y
    exact pNormPow_def p y
  have hsum : HasFDerivAt (pNormPow p (n := n))
      (∑ i : Fin n, (p * ‖z i‖ ^ (p - 2)) • Complex.reCLM.comp
        ((innerSL ℂ (EuclideanSpace.single i (z i))).restrictScalars ℝ)) z := by
    rw [hfun]
    exact HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_norm_rpow hp i z
  apply conjCoGrad_eq_of_fderiv hsum.differentiableAt
  intro h
  rw [hsum.fderiv, FunLike.coe_sum, Finset.sum_apply,
    cInner_smul_left, Complex.re_ofReal_mul, cInner_eq_sum, Complex.re_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
    smul_eq_mul, pLaplacianB_def, pPowerVec_apply, mul_assoc, Complex.re_ofReal_mul]
  rw [EuclideanSpace.inner_single_left]
  have hconj : conj (conj (z i) * h i) = z i * conj (h i) := by
    simp [map_mul]
  rw [← Complex.conj_re (conj (z i) * h i), hconj]
  ring

/-- For `1 < p`, `y ↦ pNormPow p (matMul M y)` is Fréchet differentiable everywhere. -/
theorem differentiable_pNormPow_matMul {p : ℝ} (hp : 1 < p)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    Differentiable ℝ (fun y : EuclideanSpace ℂ (Fin n) ↦ pNormPow p (matMul M y)) := by
  intro z
  have hfun : (fun y : EuclideanSpace ℂ (Fin n) ↦ pNormPow p (matMul M y)) =
      fun y ↦ pNormPow p (Matrix.toEuclideanLin M y) := by
    ext y
    rw [matMul_def]
  rw [hfun]
  have hL : DifferentiableAt ℝ (fun y ↦ Matrix.toEuclideanLin M y) z :=
    (((Matrix.toEuclideanLin M).toContinuousLinearMap).restrictScalars ℝ).differentiableAt
  exact (differentiable_pNormPow hp (Matrix.toEuclideanLin M z)).comp z hL

/-- For `1 < p`, the conjugate co-gradient of `y ↦ pNormPow p (matMul M y)` is
`(p / 2) • pLaplacianA p M z`. -/
theorem conjCoGrad_pNormPow_matMul {p : ℝ} (hp : 1 < p)
    (M : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    conjCoGrad (fun y ↦ pNormPow p (matMul M y)) z = ((p / 2 : ℝ) : ℂ) • pLaplacianA p M z := by
  have hfun : (fun y : EuclideanSpace ℂ (Fin n) ↦ pNormPow p (matMul M y)) =
      fun y ↦ pNormPow p (Matrix.toEuclideanLin M y) := by
    ext y
    rw [matMul_def]
  rw [hfun]
  have h := conjCoGrad_comp_toEuclideanLin (f := pNormPow p) M
    (differentiable_pNormPow hp (Matrix.toEuclideanLin M z))
  rw [conjCoGrad_pNormPow hp] at h
  rw [h, map_smul, pLaplacianA_def, pLaplacianB_def, matMul_def, matMul_def]

/-- `pPowerVec p` scales by `|α|^{p-2} α` under scalar multiplication of both arguments. -/
lemma pPowerVec_smul_both (p : ℝ) (α : ℂ) (u v : EuclideanSpace ℂ (Fin n)) :
    pPowerVec p (α • u) (α • v) = (((‖α‖ ^ (p - 2) : ℝ) : ℂ) * α) • pPowerVec p u v := by
  ext i
  simp only [pPowerVec_apply, PiLp.smul_apply, smul_eq_mul, norm_mul,
    Real.mul_rpow (norm_nonneg α) (norm_nonneg (u i)), Complex.ofReal_mul]
  ring

/-- `pLaplacianA p M` and `pLaplacianB p` are `(p - 1, p - 1)`-homogeneous for `1 < p`. -/
theorem pLaplacian_isHomogeneous {p : ℝ} (hp : 1 < p) (M : Matrix (Fin n) (Fin n) ℂ) :
    IsHomogeneous (pLaplacianA p M) (pLaplacianB p) (p - 1) (p - 1) := by
  rw [isHomogeneous_iff]
  refine ⟨by linarith, by linarith, fun r hr z ↦ ?_⟩
  have hrpow : (r ^ (p - 2) : ℝ) * r = r ^ (p - 1) := by
    conv_lhs => rhs; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hnorm : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hcoeff : ((‖(r : ℂ)‖ ^ (p - 2) : ℝ) : ℂ) * (r : ℂ) = ((r ^ (p - 1) : ℝ) : ℂ) := by
    rw [hnorm, ← Complex.ofReal_mul, hrpow]
  constructor
  · rw [pLaplacianA_def, pLaplacianA_def, matMul_smul, pPowerVec_smul_both, hcoeff, matMul_smul]
  · rw [pLaplacianB_def, pLaplacianB_def, pPowerVec_smul_both, hcoeff]

/-- The matrix `p`-Laplacian is a gradient eigenvalue problem with potentials
`(2 / p) * ‖M z‖_p^p` and `(2 / p) * ‖z‖_p^p`. -/
theorem pLaplacian_isGradientEigenvalueProblem {p : ℝ} (hp : 1 < p)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    IsGradientEigenvalueProblem (pLaplacianA p M) (pLaplacianB p)
      (fun z ↦ (2 / p) * pNormPow p (matMul M z))
      (fun z ↦ (2 / p) * pNormPow p z) := by
  have hp0 : p ≠ 0 := by linarith
  have hzero : pNormPow p (0 : EuclideanSpace ℂ (Fin n)) = 0 := by
    rw [pNormPow_def]
    simp [Real.zero_rpow hp0]
  rw [isGradientEigenvalueProblem_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (differentiable_pNormPow_matMul hp M).const_mul (2 / p)
  · exact (differentiable_pNormPow hp).const_mul (2 / p)
  · simp [hzero]
  · simp [hzero]
  · intro z
    rw [conjCoGrad_const_mul (2 / p) (differentiable_pNormPow_matMul hp M z),
      conjCoGrad_pNormPow_matMul hp M z, smul_smul]
    have hmul : ((2 / p : ℝ) : ℂ) * ((p / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have h1 : (2 / p : ℝ) * (p / 2) = 1 := by field_simp [hp0]
      rw [h1, Complex.ofReal_one]
    rw [hmul, one_smul]
  · intro z
    rw [conjCoGrad_const_mul (2 / p) (differentiable_pNormPow hp z),
      conjCoGrad_pNormPow hp z, smul_smul]
    have hmul : ((2 / p : ℝ) : ℂ) * ((p / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have h1 : (2 / p : ℝ) * (p / 2) = 1 := by field_simp [hp0]
      rw [h1, Complex.ofReal_one]
    rw [hmul, one_smul]

/-! ### 2. Theorem 3.5: Matrix `p`-Laplacian quotients and extreme eigenvalues -/

lemma pNormPow_nonneg (p : ℝ) (z : EuclideanSpace ℂ (Fin n)) : 0 ≤ pNormPow p z := by
  rw [pNormPow_def]
  exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _

lemma pNormPow_pos (p : ℝ) {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    0 < pNormPow p z := by
  have hex : ∃ i : Fin n, z i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz (by ext i; exact hall i)
  rcases hex with ⟨i, hi⟩
  rw [pNormPow_def]
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) p)
    (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Finset.mem_univ i))

lemma pNormPow_smul (p : ℝ) (α : ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    pNormPow p (α • z) = ‖α‖ ^ p * pNormPow p z := by
  rw [pNormPow_def, pNormPow_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, norm_mul, Real.mul_rpow (norm_nonneg α) (norm_nonneg (z i))]

private lemma cInner_pLaplacianB_self {p : ℝ} (hp : 0 < p) (z : EuclideanSpace ℂ (Fin n)) :
    cInner (pLaplacianB p z) z = ((pNormPow p z : ℝ) : ℂ) := by
  rw [cInner_eq_sum, pNormPow_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pLaplacianB_def, pPowerVec_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul]
  congr 1
  by_cases hzi : z i = 0
  · simp [hzi, Real.zero_rpow hp.ne']
  · have hpos : 0 < ‖z i‖ := norm_pos_iff.mpr hzi
    rw [← Real.rpow_two, ← Real.rpow_add hpos]
    congr 1
    ring

/-- Theorem 3.5, first identity (`folded.tex:785-795`): `(A(z), z) = ‖M z‖_p^p` and
`(B(z), z) = ‖z‖_p^p`, hence `Re(A(z), z) / Re(B(z), z) = ‖M z‖_p^p / ‖z‖_p^p`. -/
theorem pLaplacian_quotient_eq {p : ℝ} (hp : 1 < p) (M : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    cInner (pLaplacianA p M z) z = ((pNormPow p (matMul M z) : ℝ) : ℂ) ∧
      cInner (pLaplacianB p z) z = ((pNormPow p z : ℝ) : ℂ) ∧
      (cInner (pLaplacianA p M z) z).re / (cInner (pLaplacianB p z) z).re =
        pNormPow p (matMul M z) / pNormPow p z := by
  have hp0 : 0 < p := by linarith
  have hB : cInner (pLaplacianB p z) z = ((pNormPow p z : ℝ) : ℂ) :=
    cInner_pLaplacianB_self hp0 z
  have hA : cInner (pLaplacianA p M z) z = ((pNormPow p (matMul M z) : ℝ) : ℂ) := by
    rw [pLaplacianA_def, cInner_matMul_left, Matrix.conjTranspose_conjTranspose, ← pLaplacianB_def]
    exact cInner_pLaplacianB_self hp0 (matMul M z)
  refine ⟨hA, hB, ?_⟩
  rw [hA, hB, Complex.ofReal_re, Complex.ofReal_re]

/-- Theorem 3.5 (`folded.tex:785-804`): every eigenvalue of the matrix `p`-Laplacian is real,
non-negative, and equals `‖M z‖_p^p / ‖z‖_p^p` at any associated eigenvector `z`. -/
theorem pLaplacian_eigenvalue_eq_quotient {p : ℝ} (hp : 1 < p)
    (M : Matrix (Fin n) (Fin n) ℂ) {lam : ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (heig : IsEigenvector (pLaplacianA p M) (pLaplacianB p) lam z) :
    lam.im = 0 ∧ 0 ≤ lam.re ∧ lam = ((pNormPow p (matMul M z) / pNormPow p z : ℝ) : ℂ) := by
  rw [isEigenvector_iff] at heig
  rcases heig with ⟨hz, heq⟩
  rcases pLaplacian_quotient_eq hp M z with ⟨hA, hB, _⟩
  have hinner : ((pNormPow p (matMul M z) : ℝ) : ℂ) = lam * ((pNormPow p z : ℝ) : ℂ) := by
    rw [← hA, heq, cInner_smul_left, hB]
  have hpos : 0 < pNormPow p z := pNormPow_pos p hz
  have hne : ((pNormPow p z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hlam : lam = ((pNormPow p (matMul M z) / pNormPow p z : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    exact (eq_div_iff hne).mpr hinner.symm
  refine ⟨?_, ?_, hlam⟩
  · rw [hlam, Complex.ofReal_im]
  · rw [hlam, Complex.ofReal_re]
    exact div_nonneg (pNormPow_nonneg p _) hpos.le

/-- Theorem 3.5 (`folded.tex:785-804`): for `1 < p` and `z ≠ 0`, `z` is a critical point of
`y ↦ ‖M y‖_p^p / ‖y‖_p^p` if and only if `z` is an eigenvector of the matrix `p`-Laplacian with
eigenvalue `‖M z‖_p^p / ‖z‖_p^p`. -/
theorem pLaplacian_critical_iff {p : ℝ} (hp : 1 < p) (M : Matrix (Fin n) (Fin n) ℂ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    conjCoGrad (fun y ↦ pNormPow p (matMul M y) / pNormPow p y) z = 0 ↔
      IsEigenvector (pLaplacianA p M) (pLaplacianB p)
        ((pNormPow p (matMul M z) / pNormPow p z : ℝ) : ℂ) z := by
  have hpos : 0 < pNormPow p z := pNormPow_pos p hz
  have hgrad : conjCoGrad (fun y ↦ pNormPow p (matMul M y) / pNormPow p y) z =
      (((pNormPow p z : ℂ)⁻¹) * ((p / 2 : ℝ) : ℂ)) •
        (pLaplacianA p M z -
          ((pNormPow p (matMul M z) / pNormPow p z : ℝ) : ℂ) • pLaplacianB p z) := by
    rw [conjCoGrad_div (differentiable_pNormPow_matMul hp M z) (differentiable_pNormPow hp z)
      hpos.ne', conjCoGrad_pNormPow_matMul hp M z, conjCoGrad_pNormPow hp z]
    rw [smul_comm ((pNormPow p (matMul M z) / pNormPow p z : ℝ) : ℂ) ((p / 2 : ℝ) : ℂ),
      ← smul_sub, smul_smul]
  have hscalar : ((pNormPow p z : ℂ)⁻¹) * ((p / 2 : ℝ) : ℂ) ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')) ?_
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  rw [hgrad, smul_eq_zero, or_iff_right_of_imp (fun h ↦ (hscalar h).elim), sub_eq_zero,
    isEigenvector_iff]
  exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩

/-- Theorem 3.5 (`folded.tex:785-804`): for `1 < p` and `0 < n`, there exist real eigenvalues
`lam_min` and `lam_max` of the matrix `p`-Laplacian that equal the minimum and maximum of the
quotient `‖M z‖_p^p / ‖z‖_p^p` over `z ≠ 0` (and hence are the smallest and largest eigenvalues). -/
theorem pLaplacian_max_min_eigenvalues {p : ℝ} (hp : 1 < p) (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ lam_min lam_max : ℝ,
      (lam_max : ℂ) ∈ finiteSpectrum (pLaplacianA p M) (pLaplacianB p) ∧
      (lam_min : ℂ) ∈ finiteSpectrum (pLaplacianA p M) (pLaplacianB p) ∧
      (∀ z : EuclideanSpace ℂ (Fin n), z ≠ 0 →
        lam_min ≤ pNormPow p (matMul M z) / pNormPow p z ∧
        pNormPow p (matMul M z) / pNormPow p z ≤ lam_max) ∧
      (∀ lam ∈ finiteSpectrum (pLaplacianA p M) (pLaplacianB p),
        lam.im = 0 ∧ lam_min ≤ lam.re ∧ lam.re ≤ lam_max) := by
  let q : EuclideanSpace ℂ (Fin n) → ℝ := fun y ↦ pNormPow p (matMul M y) / pNormPow p y
  have hq_diff : ∀ y : EuclideanSpace ℂ (Fin n), y ≠ 0 → DifferentiableAt ℝ q y := fun y hy ↦
    differentiableAt_div_real (differentiable_pNormPow_matMul hp M y)
      (differentiable_pNormPow hp y) (pNormPow_pos p hy).ne'
  have hq_cont : ContinuousOn q (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) := by
    intro y hy
    have hy0 : y ≠ 0 := by
      intro h0
      simp [h0] at hy
    exact (hq_diff y hy0).continuousAt.continuousWithinAt
  have hS_ne : (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ), ?_⟩
    simp
  have hS_comp : IsCompact (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) := isCompact_sphere 0 1
  rcases hS_comp.exists_isMaxOn hS_ne hq_cont with ⟨zmax, hzmaxS, hzmax⟩
  rcases hS_comp.exists_isMinOn hS_ne hq_cont with ⟨zmin, hzminS, hzmin⟩
  have hscale : ∀ z : EuclideanSpace ℂ (Fin n), z ≠ 0 →
      ∃ y ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, q z = q y := by
    intro z hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine ⟨((‖z‖⁻¹ : ℝ) : ℂ) • z, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hzn), inv_mul_cancel₀ hzn.ne']
    · simp only [q, matMul_smul, pNormPow_smul]
      have hfac : ‖((‖z‖⁻¹ : ℝ) : ℂ)‖ ^ p ≠ 0 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn)]
        exact (Real.rpow_pos_of_pos (inv_pos.mpr hzn) p).ne'
      exact (mul_div_mul_left _ _ hfac).symm
  have hzmax0 : zmax ≠ 0 := by
    intro h0
    simp [h0] at hzmaxS
  have hzmin0 : zmin ≠ 0 := by
    intro h0
    simp [h0] at hzminS
  have hbounds : ∀ z : EuclideanSpace ℂ (Fin n), z ≠ 0 → q zmin ≤ q z ∧ q z ≤ q zmax := by
    intro z hz
    rcases hscale z hz with ⟨y, hyS, hzy⟩
    rw [hzy]
    exact ⟨hzmin hyS, hzmax hyS⟩
  have hmax_crit : conjCoGrad q zmax = 0 := by
    have hloc : IsLocalMax q zmax := by
      have hopen : IsOpen {y : EuclideanSpace ℂ (Fin n) | y ≠ 0} := isOpen_ne
      exact Filter.eventually_of_mem (hopen.mem_nhds hzmax0) fun y hy ↦ (hbounds y hy).2
    rw [conjCoGrad_eq_zero_iff_fderiv_eq_zero (hq_diff zmax hzmax0)]
    exact hloc.fderiv_eq_zero
  have hmin_crit : conjCoGrad q zmin = 0 := by
    have hloc : IsLocalMin q zmin := by
      have hopen : IsOpen {y : EuclideanSpace ℂ (Fin n) | y ≠ 0} := isOpen_ne
      exact Filter.eventually_of_mem (hopen.mem_nhds hzmin0) fun y hy ↦ (hbounds y hy).1
    rw [conjCoGrad_eq_zero_iff_fderiv_eq_zero (hq_diff zmin hzmin0)]
    exact hloc.fderiv_eq_zero
  refine ⟨q zmin, q zmax, ?_, ?_, hbounds, ?_⟩
  · rw [mem_finiteSpectrum_iff]
    exact ⟨zmax, isEigenvector_iff.mp ((pLaplacian_critical_iff hp M hzmax0).mp hmax_crit)⟩
  · rw [mem_finiteSpectrum_iff]
    exact ⟨zmin, isEigenvector_iff.mp ((pLaplacian_critical_iff hp M hzmin0).mp hmin_crit)⟩
  · intro lam hlam
    rw [mem_finiteSpectrum_iff] at hlam
    rcases hlam with ⟨z, hz, heq⟩
    rcases pLaplacian_eigenvalue_eq_quotient hp M (isEigenvector_iff.mpr ⟨hz, heq⟩) with
      ⟨him, _, hlam⟩
    refine ⟨him, ?_, ?_⟩
    · rw [hlam, Complex.ofReal_re]
      exact (hbounds z hz).1
    · rw [hlam, Complex.ofReal_re]
      exact (hbounds z hz).2

/-! ### 3. Deflation dichotomy (`folded.tex:832-858`) -/

/-- Dual vector `j(u) = ‖u‖^{1-p} |u|^{p-2} ∘ u` (`folded.tex:832`). -/
noncomputable def dualVec (p : ℝ) (u : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  ((‖u‖ ^ (1 - p) : ℝ) : ℂ) • pLaplacianB p u

lemma dualVec_def (p : ℝ) (u : EuclideanSpace ℂ (Fin n)) :
    dualVec p u = ((‖u‖ ^ (1 - p) : ℝ) : ℂ) • pLaplacianB p u := by
  rfl

@[simp]
lemma dualVec_apply (p : ℝ) (u : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    dualVec p u i = ((‖u‖ ^ (1 - p) : ℝ) : ℂ) * ((‖u i‖ ^ (p - 2) : ℝ) : ℂ) * u i := by
  rw [dualVec_def, PiLp.smul_apply, smul_eq_mul, pLaplacianB_def, pPowerVec_apply, mul_assoc]

private lemma ker_conjTranspose_eq_span_of_range_eq_orthogonal
    (W : Matrix (Fin n) (Fin m) ℂ) (v : EuclideanSpace ℂ (Fin n))
    (hW : LinearMap.range (Matrix.toEuclideanLin W) = (Submodule.span ℂ ({v} : Set _))ᗮ)
    {x : EuclideanSpace ℂ (Fin n)} (hx : Matrix.toEuclideanLin Wᴴ x = 0) :
    ∃ c : ℂ, x = c • v := by
  have hx_orth : x ∈ ((Submodule.span ℂ ({v} : Set _))ᗮ)ᗮ := by
    rw [← hW, Submodule.mem_orthogonal]
    rintro y ⟨w, rfl⟩
    rw [← cInner_def, cInner_toEuclideanLin_right, hx, cInner_zero_left]
  rw [Submodule.orthogonal_orthogonal] at hx_orth
  rw [Submodule.mem_span_singleton] at hx_orth
  rcases hx_orth with ⟨c, hc⟩
  exact ⟨c, hc.symm⟩

/-- Deflation dichotomy (`folded.tex:832-858`, `\eqref{skew}` & `\eqref{genesis}`):
if `W` has range equal to the orthogonal complement of `dualVec p u`, and `w` is a critical point
of the deflated quotient `y ↦ ‖M W y‖_p^p / ‖W y‖_p^p` with `W w ≠ 0`, then
`Wᴴ (A(W w) - λ B(W w)) = 0` where `λ = ‖M W w‖_p^p / ‖W w‖_p^p`, and hence either `W w` is an
eigenvector of `(pLaplacianA p M, pLaplacianB p)` for `λ`, or the residual
`A(W w) - λ B(W w)` is a nonzero scalar multiple of `dualVec p u`. -/
theorem pLaplacian_deflation_dichotomy {p : ℝ} (hp : 1 < p)
    (M : Matrix (Fin n) (Fin n) ℂ) (u : EuclideanSpace ℂ (Fin n))
    (W : Matrix (Fin n) (Fin m) ℂ)
    (hW : LinearMap.range (Matrix.toEuclideanLin W) =
      (Submodule.span ℂ ({dualVec p u} : Set _))ᗮ)
    {w : EuclideanSpace ℂ (Fin m)} (hWw : Matrix.toEuclideanLin W w ≠ 0)
    (hcrit : conjCoGrad (fun y : EuclideanSpace ℂ (Fin m) ↦
      pNormPow p (Matrix.toEuclideanLin (M * W) y) /
        pNormPow p (Matrix.toEuclideanLin W y)) w = 0) :
    let z := Matrix.toEuclideanLin W w
    let lam : ℝ := pNormPow p (matMul M z) / pNormPow p z
    Matrix.toEuclideanLin Wᴴ (pLaplacianA p M z - (lam : ℂ) • pLaplacianB p z) = 0 ∧
      (IsEigenvector (pLaplacianA p M) (pLaplacianB p) (lam : ℂ) z ∨
        ∃ c : ℂ, c ≠ 0 ∧ pLaplacianA p M z - (lam : ℂ) • pLaplacianB p z = c • dualVec p u) := by
  intro z lam
  have hpos : 0 < pNormPow p z := pNormPow_pos p hWw
  let q : EuclideanSpace ℂ (Fin n) → ℝ := fun x ↦ pNormPow p (matMul M x) / pNormPow p x
  have hq_diff : DifferentiableAt ℝ q z :=
    differentiableAt_div_real (differentiable_pNormPow_matMul hp M z)
      (differentiable_pNormPow hp z) hpos.ne'
  have hfun : (fun y : EuclideanSpace ℂ (Fin m) ↦
      pNormPow p (Matrix.toEuclideanLin (M * W) y) /
        pNormPow p (Matrix.toEuclideanLin W y)) = fun y ↦ q (Matrix.toEuclideanLin W y) := by
    ext y
    simp only [q, toEuclideanLin_mul_apply]
  rw [hfun, conjCoGrad_comp_toEuclideanLin W hq_diff] at hcrit
  have hq_grad : conjCoGrad q z =
      (((pNormPow p z : ℂ)⁻¹) * ((p / 2 : ℝ) : ℂ)) •
        (pLaplacianA p M z - (lam : ℂ) • pLaplacianB p z) := by
    rw [conjCoGrad_div (differentiable_pNormPow_matMul hp M z) (differentiable_pNormPow hp z)
      hpos.ne', conjCoGrad_pNormPow_matMul hp M z, conjCoGrad_pNormPow hp z]
    rw [smul_comm (lam : ℂ) ((p / 2 : ℝ) : ℂ), ← smul_sub, smul_smul]
  rw [hq_grad, map_smul, smul_eq_zero] at hcrit
  have hscalar : ((pNormPow p z : ℂ)⁻¹) * ((p / 2 : ℝ) : ℂ) ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')) ?_
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hker : Matrix.toEuclideanLin Wᴴ (pLaplacianA p M z - (lam : ℂ) • pLaplacianB p z) = 0 :=
    hcrit.resolve_left hscalar
  refine ⟨hker, ?_⟩
  rcases ker_conjTranspose_eq_span_of_range_eq_orthogonal W (dualVec p u) hW hker with ⟨c, hc⟩
  by_cases hc0 : c = 0
  · left
    rw [hc0, zero_smul, sub_eq_zero] at hc
    rw [isEigenvector_iff]
    exact ⟨hWw, hc⟩
  · right
    exact ⟨c, hc0, hc⟩

/-- Existence of maximizer and minimizer (hence critical points) of the deflated quotient
`\eqref{skew}` whenever `0 < m` and `W` is injective. -/
theorem pLaplacian_deflation_exists_extrema {p : ℝ} (hp : 1 < p) (hm : 0 < m)
    (M : Matrix (Fin n) (Fin n) ℂ) (W : Matrix (Fin n) (Fin m) ℂ)
    (hWinj : Function.Injective (Matrix.toEuclideanLin W)) :
    let q : EuclideanSpace ℂ (Fin m) → ℝ := fun y ↦
      pNormPow p (Matrix.toEuclideanLin (M * W) y) / pNormPow p (Matrix.toEuclideanLin W y)
    ∃ wmin wmax : EuclideanSpace ℂ (Fin m),
      wmin ≠ 0 ∧ wmax ≠ 0 ∧
      Matrix.toEuclideanLin W wmin ≠ 0 ∧ Matrix.toEuclideanLin W wmax ≠ 0 ∧
      conjCoGrad q wmin = 0 ∧ conjCoGrad q wmax = 0 ∧
      ∀ w : EuclideanSpace ℂ (Fin m), w ≠ 0 → q wmin ≤ q w ∧ q w ≤ q wmax := by
  intro q
  have hWne : ∀ w : EuclideanSpace ℂ (Fin m), w ≠ 0 → Matrix.toEuclideanLin W w ≠ 0 := by
    intro w hw h0
    apply hw
    exact hWinj (by simpa using h0)
  have hq_diff : ∀ w : EuclideanSpace ℂ (Fin m), w ≠ 0 → DifferentiableAt ℝ q w := by
    intro w hw
    have hL : DifferentiableAt ℝ (fun y ↦ Matrix.toEuclideanLin W y) w :=
      (((Matrix.toEuclideanLin W).toContinuousLinearMap).restrictScalars ℝ).differentiableAt
    have hnum : DifferentiableAt ℝ (fun y ↦ pNormPow p (Matrix.toEuclideanLin (M * W) y)) w := by
      have h1 : (fun y ↦ pNormPow p (Matrix.toEuclideanLin (M * W) y)) =
          (fun y ↦ pNormPow p (matMul M (Matrix.toEuclideanLin W y))) := by
        ext y
        rw [toEuclideanLin_mul_apply]
      rw [h1]
      exact (differentiable_pNormPow_matMul hp M (Matrix.toEuclideanLin W w)).comp w hL
    have hden : DifferentiableAt ℝ (fun y ↦ pNormPow p (Matrix.toEuclideanLin W y)) w :=
      (differentiable_pNormPow hp (Matrix.toEuclideanLin W w)).comp w hL
    exact differentiableAt_div_real hnum hden (pNormPow_pos p (hWne w hw)).ne'
  have hq_cont : ContinuousOn q (Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1) := by
    intro w hw
    have hw0 : w ≠ 0 := by
      intro h0
      simp [h0] at hw
    exact (hq_diff w hw0).continuousAt.continuousWithinAt
  have hS_ne : (Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hm⟩ (1 : ℂ), ?_⟩
    simp
  have hS_comp : IsCompact (Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1) := isCompact_sphere 0 1
  rcases hS_comp.exists_isMaxOn hS_ne hq_cont with ⟨wmax, hwmaxS, hwmax⟩
  rcases hS_comp.exists_isMinOn hS_ne hq_cont with ⟨wmin, hwminS, hwmin⟩
  have hscale : ∀ w : EuclideanSpace ℂ (Fin m), w ≠ 0 →
      ∃ y ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1, q w = q y := by
    intro w hw
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
    · simp only [q, map_smul, pNormPow_smul]
      have hfac : ‖((‖w‖⁻¹ : ℝ) : ℂ)‖ ^ p ≠ 0 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn)]
        exact (Real.rpow_pos_of_pos (inv_pos.mpr hwn) p).ne'
      exact (mul_div_mul_left _ _ hfac).symm
  have hwmax0 : wmax ≠ 0 := by
    intro h0
    simp [h0] at hwmaxS
  have hwmin0 : wmin ≠ 0 := by
    intro h0
    simp [h0] at hwminS
  have hbounds : ∀ w : EuclideanSpace ℂ (Fin m), w ≠ 0 → q wmin ≤ q w ∧ q w ≤ q wmax := by
    intro w hw
    rcases hscale w hw with ⟨y, hyS, hwy⟩
    rw [hwy]
    exact ⟨hwmin hyS, hwmax hyS⟩
  have hmax_crit : conjCoGrad q wmax = 0 := by
    have hloc : IsLocalMax q wmax := by
      have hopen : IsOpen {y : EuclideanSpace ℂ (Fin m) | y ≠ 0} := isOpen_ne
      exact Filter.eventually_of_mem (hopen.mem_nhds hwmax0) fun y hy ↦ (hbounds y hy).2
    rw [conjCoGrad_eq_zero_iff_fderiv_eq_zero (hq_diff wmax hwmax0)]
    exact hloc.fderiv_eq_zero
  have hmin_crit : conjCoGrad q wmin = 0 := by
    have hloc : IsLocalMin q wmin := by
      have hopen : IsOpen {y : EuclideanSpace ℂ (Fin m) | y ≠ 0} := isOpen_ne
      exact Filter.eventually_of_mem (hopen.mem_nhds hwmin0) fun y hy ↦ (hbounds y hy).1
    rw [conjCoGrad_eq_zero_iff_fderiv_eq_zero (hq_diff wmin hwmin0)]
    exact hloc.fderiv_eq_zero
  exact ⟨wmin, wmax, hwmin0, hwmax0, hWne wmin hwmin0, hWne wmax hwmax0,
    hmin_crit, hmax_crit, hbounds⟩

/-! ### 4. `ℂ`-linearity of eigenvectors and `ℂ`-multiplicativity (`folded.tex:869-876`) -/

/-- `genPLaplacianA` scales by `|α|^{p-2} α` under complex scalar multiplication. -/
lemma genPLaplacianA_smul (p : ℝ) (M₁ M₂ M₃ : Matrix (Fin n) (Fin n) ℂ) (α : ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    genPLaplacianA p M₁ M₂ M₃ (α • z) =
      (((‖α‖ ^ (p - 2) : ℝ) : ℂ) * α) • genPLaplacianA p M₁ M₂ M₃ z := by
  rw [genPLaplacianA_def, genPLaplacianA_def, matMul_smul, matMul_smul,
    pPowerVec_smul_both, matMul_smul]

/-- `ℂ`-linearity of eigenvectors for the generalized `p`-Laplacian (`folded.tex:869-870`):
if `z` is an eigenvector with eigenvalue `λ`, then so is `α • z` for any `α ≠ 0`. -/
theorem genPLaplacian_smul_eigenvector (p : ℝ)
    (M₁ M₂ M₃ : Matrix (Fin n) (Fin n) ℂ) {lam α : ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hα : α ≠ 0) (heig : IsEigenvector (genPLaplacianA p M₁ M₂ M₃) (pLaplacianB p) lam z) :
    IsEigenvector (genPLaplacianA p M₁ M₂ M₃) (pLaplacianB p) lam (α • z) := by
  rw [isEigenvector_iff] at heig ⊢
  rcases heig with ⟨hz, heq⟩
  refine ⟨smul_ne_zero hα hz, ?_⟩
  rw [genPLaplacianA_smul, heq, pLaplacianB_def, pLaplacianB_def, pPowerVec_smul_both, smul_comm]

/-- The rescaled operator `L(z) = |z|^{2-p} ∘ M₁(|M₂ z|^{p-2} ∘ M₃ z)` (`folded.tex:874`). -/
noncomputable def cMultGenPLaplacian (p : ℝ) (M₁ M₂ M₃ : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  pPowerVec (4 - p) z (genPLaplacianA p M₁ M₂ M₃ z)

lemma cMultGenPLaplacian_def (p : ℝ) (M₁ M₂ M₃ : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    cMultGenPLaplacian p M₁ M₂ M₃ z = pPowerVec (4 - p) z (genPLaplacianA p M₁ M₂ M₃ z) := by
  rfl

@[simp]
lemma cMultGenPLaplacian_apply (p : ℝ) (M₁ M₂ M₃ : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    cMultGenPLaplacian p M₁ M₂ M₃ z i =
      ((‖z i‖ ^ (2 - p) : ℝ) : ℂ) * genPLaplacianA p M₁ M₂ M₃ z i := by
  rw [cMultGenPLaplacian_def, pPowerVec_apply]
  have h4 : (4 - p) - 2 = 2 - p := by ring
  rw [h4]

/-- `ℂ`-multiplicativity (`folded.tex:874-876`): `L(α • z) = α • L(z)` for all `α ≠ 0`. -/
theorem genPLaplacian_cMultiplicative (p : ℝ) (M₁ M₂ M₃ : Matrix (Fin n) (Fin n) ℂ)
    {α : ℂ} (hα : α ≠ 0) (z : EuclideanSpace ℂ (Fin n)) :
    cMultGenPLaplacian p M₁ M₂ M₃ (α • z) = α • cMultGenPLaplacian p M₁ M₂ M₃ z := by
  have hαpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hcancel : ‖α‖ ^ (2 - p) * ‖α‖ ^ (p - 2) = 1 := by
    rw [← Real.rpow_add hαpos]
    have h0 : (2 - p) + (p - 2) = 0 := by ring
    rw [h0, Real.rpow_zero]
  ext i
  simp only [cMultGenPLaplacian_apply, PiLp.smul_apply, smul_eq_mul, genPLaplacianA_smul,
    norm_mul, Real.mul_rpow (norm_nonneg α) (norm_nonneg (z i)), Complex.ofReal_mul]
  calc (((‖α‖ ^ (2 - p) : ℝ) : ℂ) * ((‖z i‖ ^ (2 - p) : ℝ) : ℂ)) *
        ((((‖α‖ ^ (p - 2) : ℝ) : ℂ) * α) * genPLaplacianA p M₁ M₂ M₃ z i)
      = (((‖α‖ ^ (2 - p) * ‖α‖ ^ (p - 2) : ℝ) : ℂ) * α) *
          (((‖z i‖ ^ (2 - p) : ℝ) : ℂ) * genPLaplacianA p M₁ M₂ M₃ z i) := by
          rw [Complex.ofReal_mul]
          ring
    _ = α * (((‖z i‖ ^ (2 - p) : ℝ) : ℂ) * genPLaplacianA p M₁ M₂ M₃ z i) := by
          rw [hcancel, Complex.ofReal_one, one_mul]

/-! ### 5. Theorem 3.6, Erratum 2 counterexample, sharp `2 ≤ p` repair, and trial quotient -/

/-- Diagonal factorization `\eqref{norsr}` (`folded.tex:895-900`):
`Mᴴ (|M₂ z|^{p-2} ∘ M z) = (Mᴴ D_{|M₂ z|^{p-2}} M) z`. -/
lemma genPLaplacianA_eq_mul_diagonal (p : ℝ) (M M₂ : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    genPLaplacianA p Mᴴ M₂ M z =
      matMul (Mᴴ * Matrix.diagonal (fun j ↦ ((‖matMul M₂ z j‖ ^ (p - 2) : ℝ) : ℂ)) * M) z := by
  rw [genPLaplacianA_def, matMul_mul, matMul_mul]
  congr 1
  ext j
  rw [matMul_apply (Matrix.diagonal _), Matrix.mulVec_diagonal, pPowerVec_apply]

/-- Real-valued trial numerator `(Mᴴ (|M₂ z|^{p-2} ∘ M z), z) = ∑ j, ‖(M₂ z)_j‖^{p-2} ‖(M z)_j‖²`.
-/
noncomputable def trialNum (p : ℝ) (M M₂ : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (cInner (genPLaplacianA p Mᴴ M₂ M z) z).re

lemma trialNum_def (p : ℝ) (M M₂ : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    trialNum p M M₂ z = (cInner (genPLaplacianA p Mᴴ M₂ M z) z).re := by
  rfl

lemma cInner_genPLaplacianA_self (p : ℝ) (M M₂ : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    cInner (genPLaplacianA p Mᴴ M₂ M z) z =
      ((∑ j : Fin n, ‖matMul M₂ z j‖ ^ (p - 2) * ‖matMul M z j‖ ^ 2 : ℝ) : ℂ) := by
  rw [genPLaplacianA_def, cInner_matMul_left, Matrix.conjTranspose_conjTranspose,
    cInner_eq_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pPowerVec_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]

lemma trialNum_eq_sum (p : ℝ) (M M₂ : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    trialNum p M M₂ z = ∑ j : Fin n, ‖matMul M₂ z j‖ ^ (p - 2) * ‖matMul M z j‖ ^ 2 := by
  rw [trialNum_def, cInner_genPLaplacianA_self, Complex.ofReal_re]

lemma trialNum_nonneg (p : ℝ) (M M₂ : Matrix (Fin n) (Fin n) ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    0 ≤ trialNum p M M₂ z := by
  rw [trialNum_eq_sum]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)

/-- Theorem 3.6, first part (`folded.tex:885-922`): for `1 < p` and `M₃ = M₁ᴴ = M`, every finite
eigenvalue of `Mᴴ (|M₂ z|^{p-2} ∘ M z) = λ |z|^{p-2} ∘ z` is real and non-negative. -/
theorem genPLaplacian_real_nonneg_of_adjoint {p : ℝ} (hp : 1 < p)
    (M M₂ : Matrix (Fin n) (Fin n) ℂ) {lam : ℂ}
    (hlam : lam ∈ finiteSpectrum (genPLaplacianA p Mᴴ M₂ M) (pLaplacianB p)) :
    lam.im = 0 ∧ 0 ≤ lam.re := by
  rw [mem_finiteSpectrum_iff] at hlam
  rcases hlam with ⟨z, hz, heq⟩
  have hpos : 0 < pNormPow p z := pNormPow_pos p hz
  have hne : ((pNormPow p z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hinner : ((trialNum p M M₂ z : ℝ) : ℂ) = lam * ((pNormPow p z : ℝ) : ℂ) := by
    rw [trialNum_eq_sum, ← cInner_genPLaplacianA_self, heq, cInner_smul_left,
      cInner_pLaplacianB_self (by linarith)]
  have hval : lam = ((trialNum p M M₂ z / pNormPow p z : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    exact (eq_div_iff hne).mpr hinner.symm
  refine ⟨?_, ?_⟩
  · rw [hval, Complex.ofReal_im]
  · rw [hval, Complex.ofReal_re]
    exact div_nonneg (trialNum_nonneg p M M₂ z) hpos.le

private lemma norm_one_sub_exp_I_mul_eq {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ = 2 * Real.sin (θ / 2) := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, Complex.sub_im, Complex.one_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, zero_add, zero_sub]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h1
      have hpy := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hpy0 := Real.sin_sq_add_cos_sq θ
    nlinarith
  nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I * θ)), hsin_pos]

/-- Erratum 2 counterexample (`folded.tex:886`): Theorem 3.6 claims boundedness of all eigenvalues
for `M₃ = M₁ᴴ = M`, which fails for every `1 < p < 2`. With `n = 2`, `M = 1`, and
`M₂ = ![![1, -1], ![1, -1]]`, the vectors `z(θ) = (1, e^{iθ})` (`0 < θ < π`) have all entries of
`z(θ)` and `M₂ z(θ)` nonzero and give eigenvalues `‖1 - e^{iθ}‖^{p-2} → +∞` as `θ → 0⁺`. -/
theorem erratum_thm3_6_unbounded_lt_two {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := 1
    let M₂ : Matrix (Fin 2) (Fin 2) ℂ := ![![1, -1], ![1, -1]]
    Differentiable ℝ (pNormPow p (n := 2)) ∧
      (∀ θ : ℝ, 0 < θ → θ < Real.pi →
        let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.exp (Complex.I * θ)]
        (∀ i : Fin 2, z i ≠ 0) ∧ (∀ j : Fin 2, matMul M₂ z j ≠ 0) ∧
        IsEigenvector (genPLaplacianA p Mᴴ M₂ M) (pLaplacianB p)
          ((‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ ^ (p - 2) : ℝ) : ℂ) z) ∧
      ¬ Bornology.IsBounded (finiteSpectrum (genPLaplacianA p Mᴴ M₂ M) (pLaplacianB p)) := by
  intro M M₂
  have hfamily : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
      let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.exp (Complex.I * θ)]
      (∀ i : Fin 2, z i ≠ 0) ∧ (∀ j : Fin 2, matMul M₂ z j ≠ 0) ∧
      IsEigenvector (genPLaplacianA p Mᴴ M₂ M) (pLaplacianB p)
        ((‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ ^ (p - 2) : ℝ) : ℂ) z := by
    intro θ hθ0 hθpi z
    have hnorm : ‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ = 2 * Real.sin (θ / 2) :=
      norm_one_sub_exp_I_mul_eq hθ0 hθpi
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hdiff_ne : (1 : ℂ) - Complex.exp (Complex.I * θ) ≠ 0 := by
      rw [← norm_pos_iff, hnorm]
      linarith
    have hM₂z : ∀ j : Fin 2, matMul M₂ z j = 1 - Complex.exp (Complex.I * θ) := by
      intro j
      rw [matMul_apply]
      fin_cases j <;>
        simp [M₂, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
    have hz_ne : ∀ i : Fin 2, z i ≠ 0 := by
      intro i
      fin_cases i
      · simp [z]
      · simp [z]
    have hz_norm : ∀ i : Fin 2, ‖z i‖ = 1 := by
      intro i
      fin_cases i
      · simp [z]
      · simp [z, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
    refine ⟨hz_ne, fun j ↦ by rw [hM₂z j]; exact hdiff_ne, isEigenvector_iff.mpr ⟨?_, ?_⟩⟩
    · intro h0
      exact hz_ne 0 (by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0)
    · ext i
      rw [genPLaplacianA_def, show Mᴴ = 1 by simp [M], one_matMul, pPowerVec_apply,
        show M = 1 by rfl, one_matMul, hM₂z i, PiLp.smul_apply, smul_eq_mul,
        pLaplacianB_def, pPowerVec_apply, hz_norm i, Real.one_rpow, Complex.ofReal_one, one_mul]
  refine ⟨differentiable_pNormPow hp1, hfamily, ?_⟩
  intro hbdd
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)] at hbdd
  rcases hbdd with ⟨R, hR⟩
  have h2p : 0 < 2 - p := by linarith
  set t : ℝ := max 2 ((max R 1) ^ ((2 - p)⁻¹) + 1)
  have ht2 : 2 ≤ t := le_max_left _ _
  have htpos : 0 < t := by linarith
  have hθ0 : 0 < t⁻¹ := inv_pos.mpr htpos
  have hθpi : t⁻¹ < Real.pi := by
    have h1 : t⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) ht2
    linarith [Real.two_le_pi]
  rcases hfamily t⁻¹ hθ0 hθpi with ⟨_, _, heig⟩
  have hmem : ((‖(1 : ℂ) - Complex.exp (Complex.I * (t⁻¹ : ℝ))‖ ^ (p - 2) : ℝ) : ℂ) ∈
      Metric.closedBall (0 : ℂ) R :=
    hR (mem_finiteSpectrum_iff.mpr ⟨_, isEigenvector_iff.mp heig⟩)
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hmem
  have hnorm_le : ‖(1 : ℂ) - Complex.exp (Complex.I * (t⁻¹ : ℝ))‖ ≤ t⁻¹ := by
    rw [norm_one_sub_exp_I_mul_eq hθ0 hθpi]
    have hle := Real.sin_le (by linarith : 0 ≤ t⁻¹ / 2)
    linarith
  have hnorm_pos : 0 < ‖(1 : ℂ) - Complex.exp (Complex.I * (t⁻¹ : ℝ))‖ := by
    rw [norm_one_sub_exp_I_mul_eq hθ0 hθpi]
    have hsin : 0 < Real.sin (t⁻¹ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith
  have hpow_ge : t ^ (2 - p) ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (t⁻¹ : ℝ))‖ ^ (p - 2) := by
    have h1 : (t⁻¹) ^ (p - 2) ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (t⁻¹ : ℝ))‖ ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos hnorm_pos hnorm_le (by linarith)
    have h2 : (t⁻¹) ^ (p - 2) = t ^ (2 - p) := by
      rw [Real.inv_rpow htpos.le, ← Real.rpow_neg htpos.le]
      congr 1
      ring
    linarith
  have hmaxR1_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have ht_gt : (max R 1) ^ ((2 - p)⁻¹) < t :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hbig : max R 1 < t ^ (2 - p) := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hmaxR1_pos.le _) ht_gt h2p
    rw [← Real.rpow_mul hmaxR1_pos.le, inv_mul_cancel₀ h2p.ne', Real.rpow_one] at h1
    exact h1
  linarith [le_max_left R 1]

/-- Sharp repair of Theorem 3.6 (`folded.tex:886`): for `2 ≤ p` and arbitrary `M, M₂`, the finite
spectrum of `Mᴴ (|M₂ z|^{p-2} ∘ M z) = λ |z|^{p-2} ∘ z` is bounded. -/
theorem genPLaplacian_bounded_of_two_le {p : ℝ} (hp : 2 ≤ p)
    (M M₂ : Matrix (Fin n) (Fin n) ℂ) :
    Bornology.IsBounded (finiteSpectrum (genPLaplacianA p Mᴴ M₂ M) (pLaplacianB p)) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  set C₁ : ℝ := ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖
  set C₂ : ℝ := ‖(Matrix.toEuclideanLin M₂).toContinuousLinearMap‖
  set B : ℝ := (n : ℝ) ^ (p / 2) * C₂ ^ (p - 2) * C₁ ^ 2
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨B, ?_⟩
  intro lam hlam
  rw [mem_finiteSpectrum_iff] at hlam
  rcases hlam with ⟨z, hz, heq⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpz : 0 < pNormPow p z := pNormPow_pos p hz
  have hne : ((pNormPow p z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpz.ne'
  have hinner : ((trialNum p M M₂ z : ℝ) : ℂ) = lam * ((pNormPow p z : ℝ) : ℂ) := by
    rw [trialNum_eq_sum, ← cInner_genPLaplacianA_self, heq, cInner_smul_left,
      cInner_pLaplacianB_self hp0]
  have hval : lam = ((trialNum p M M₂ z / pNormPow p z : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    exact (eq_div_iff hne).mpr hinner.symm
  rw [Metric.mem_closedBall, dist_zero_right, hval, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (trialNum_nonneg p M M₂ z) hpz.le)]
  have hnorm_sq : ‖z‖ ^ 2 = ∑ i : Fin n, ‖z i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hden_lb : ‖z‖ ^ p ≤ (n : ℝ) ^ (p / 2) * pNormPow p z := by
    have hsq_le : ‖z‖ ^ 2 ≤ (n : ℝ) * (pNormPow p z) ^ (2 / p) := by
      rw [hnorm_sq]
      calc ∑ i : Fin n, ‖z i‖ ^ 2
          ≤ ∑ _i : Fin n, (pNormPow p z) ^ (2 / p) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi : ‖z i‖ ^ p ≤ pNormPow p z := by
              rw [pNormPow_def]
              exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
                (Finset.mem_univ i)
            have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hi
              (show (0 : ℝ) ≤ 2 / p by positivity)
            rwa [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ 2 hp0.ne', Real.rpow_two] at h1
        _ = (n : ℝ) * (pNormPow p z) ^ (2 / p) := by
            simp
    have hr := Real.rpow_le_rpow (sq_nonneg ‖z‖) hsq_le (by positivity : (0 : ℝ) ≤ p / 2)
    rw [← Real.rpow_two, ← Real.rpow_mul hzn.le, show (2 : ℝ) * (p / 2) = p by ring] at hr
    rw [Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hpz.le _),
      ← Real.rpow_mul hpz.le, show (2 / p) * (p / 2) = 1 by field_simp [hp0.ne'],
      Real.rpow_one] at hr
    exact hr
  have hnum_ub : trialNum p M M₂ z ≤ C₂ ^ (p - 2) * C₁ ^ 2 * ‖z‖ ^ p := by
    rw [trialNum_eq_sum]
    have hM₂ : ∀ j : Fin n, ‖matMul M₂ z j‖ ^ (p - 2) ≤ C₂ ^ (p - 2) * ‖z‖ ^ (p - 2) := by
      intro j
      have hj : ‖matMul M₂ z j‖ ≤ C₂ * ‖z‖ :=
        (PiLp.norm_apply_le (matMul M₂ z) j).trans
          (by rw [matMul_def]; exact (Matrix.toEuclideanLin M₂).toContinuousLinearMap.le_opNorm z)
      calc ‖matMul M₂ z j‖ ^ (p - 2)
          ≤ (C₂ * ‖z‖) ^ (p - 2) := Real.rpow_le_rpow (norm_nonneg _) hj hp2
        _ = C₂ ^ (p - 2) * ‖z‖ ^ (p - 2) :=
            Real.mul_rpow (norm_nonneg _) hzn.le
    calc ∑ j : Fin n, ‖matMul M₂ z j‖ ^ (p - 2) * ‖matMul M z j‖ ^ 2
        ≤ ∑ j : Fin n, (C₂ ^ (p - 2) * ‖z‖ ^ (p - 2)) * ‖matMul M z j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hM₂ j) (sq_nonneg _)
      _ = C₂ ^ (p - 2) * ‖z‖ ^ (p - 2) * (∑ j : Fin n, ‖matMul M z j‖ ^ 2) := by
          rw [← Finset.mul_sum]
      _ = C₂ ^ (p - 2) * ‖z‖ ^ (p - 2) * ‖matMul M z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
      _ ≤ C₂ ^ (p - 2) * ‖z‖ ^ (p - 2) * (C₁ * ‖z‖) ^ 2 := by
          have hMz : ‖matMul M z‖ ≤ C₁ * ‖z‖ := by
            rw [matMul_def]
            exact (Matrix.toEuclideanLin M).toContinuousLinearMap.le_opNorm z
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hzn.le _))
          have hC₁ : 0 ≤ C₁ := norm_nonneg _
          nlinarith [norm_nonneg (matMul M z), hC₁, hzn]
      _ = C₂ ^ (p - 2) * C₁ ^ 2 * (‖z‖ ^ (p - 2) * ‖z‖ ^ 2) := by ring
      _ = C₂ ^ (p - 2) * C₁ ^ 2 * ‖z‖ ^ p := by
          congr 1
          rw [← Real.rpow_two, ← Real.rpow_add hzn]
          congr 1
          ring
  rw [div_le_iff₀ hpz]
  calc trialNum p M M₂ z
      ≤ C₂ ^ (p - 2) * C₁ ^ 2 * ‖z‖ ^ p := hnum_ub
    _ ≤ C₂ ^ (p - 2) * C₁ ^ 2 * ((n : ℝ) ^ (p / 2) * pNormPow p z) :=
        mul_le_mul_of_nonneg_left hden_lb
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
    _ = B * pNormPow p z := by
        simp only [B]
        ring

private lemma hasFDerivAt_matMul_coord_norm_sq (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n)
    (z : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖matMul M y j‖ ^ 2)
      (((2 : ℝ) • Complex.reCLM.comp
        ((innerSL ℂ (EuclideanSpace.single j (matMul M z j))).restrictScalars ℝ)).comp
        (((Matrix.toEuclideanLin M).toContinuousLinearMap).restrictScalars ℝ)) z := by
  let L : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    ((Matrix.toEuclideanLin M).toContinuousLinearMap).restrictScalars ℝ
  have hfun : (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖matMul M y j‖ ^ 2) =
      fun y ↦ ‖(L y) j‖ ^ 2 := by
    ext y
    simp only [L, ContinuousLinearMap.coe_restrictScalars', LinearMap.coe_toContinuousLinearMap',
      matMul_def]
  have hLz : L z = matMul M z := by
    simp only [L, ContinuousLinearMap.coe_restrictScalars', LinearMap.coe_toContinuousLinearMap',
      matMul_def]
  rw [hfun]
  have hcomp := (hasFDerivAt_coord_norm_sq j (L z)).comp z L.hasFDerivAt
  rw [hLz] at hcomp
  exact hcomp

private lemma hasFDerivAt_matMul_coord_rpow {p : ℝ} (M₂ : Matrix (Fin n) (Fin n) ℂ) (j : Fin n)
    {z : EuclideanSpace ℂ (Fin n)} (hj : matMul M₂ z j ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖matMul M₂ y j‖ ^ (p - 2))
      ((((p - 2) * ‖matMul M₂ z j‖ ^ (p - 4)) • Complex.reCLM.comp
        ((innerSL ℂ (EuclideanSpace.single j (matMul M₂ z j))).restrictScalars ℝ)).comp
        (((Matrix.toEuclideanLin M₂).toContinuousLinearMap).restrictScalars ℝ)) z := by
  have hpos : 0 < ‖matMul M₂ z j‖ := norm_pos_iff.mpr hj
  have hsqpos : 0 < ‖matMul M₂ z j‖ ^ 2 := sq_pos_of_pos hpos
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ ((p - 2) / 2))
      (((p - 2) / 2) * (‖matMul M₂ z j‖ ^ 2) ^ ((p - 2) / 2 - 1)) (‖matMul M₂ z j‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hsqpos.ne')
  have hcomp := hpow.comp_hasFDerivAt z (hasFDerivAt_matMul_coord_norm_sq M₂ j z)
  convert hcomp using 1
  · ext y
    exact coord_norm_rpow_eq_sq_rpow (p - 2) (matMul M₂ y j)
  · ext h
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      Complex.reCLM_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
      smul_eq_mul]
    have hexp : (‖matMul M₂ z j‖ ^ 2) ^ ((p - 2) / 2 - 1) = ‖matMul M₂ z j‖ ^ (p - 4) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hpos.le]
      congr 1
      ring
    rw [hexp]
    ring

/-- Theorem 3.6, trial quotient conjugate co-gradient (`folded.tex:886-891,923`, `\eqref{uusi}`):
at any `z ≠ 0` with `∀ j, matMul M₂ z j ≠ 0`, `trialNum p M M₂` is differentiable at `z` with
conjugate co-gradient matching `\eqref{uusi}`, and critical points of
`y ↦ trialNum p M M₂ y / pNormPow p y` satisfy `\eqref{uusi}` with
`λ = (p / 2) * (trialNum p M M₂ z / pNormPow p z)`. -/
theorem genPLaplacian_trial_quotient_conjCoGrad {p : ℝ} (hp : 1 < p)
    (M M₂ : Matrix (Fin n) (Fin n) ℂ) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ≠ 0) (hM₂ : ∀ j : Fin n, matMul M₂ z j ≠ 0) :
    let u : EuclideanSpace ℂ (Fin n) :=
      WithLp.toLp 2 fun j ↦
        ((‖matMul M₂ z j‖ ^ (p - 4) * ‖matMul M z j‖ ^ 2 : ℝ) : ℂ) * matMul M₂ z j
    DifferentiableAt ℝ (trialNum p M M₂) z ∧
      conjCoGrad (trialNum p M M₂) z =
        (((p - 2) / 2 : ℝ) : ℂ) • matMul M₂ᴴ u + genPLaplacianA p Mᴴ M₂ M z ∧
      (conjCoGrad (fun y ↦ trialNum p M M₂ y / pNormPow p y) z = 0 ↔
        (((p - 2) / 2 : ℝ) : ℂ) • matMul M₂ᴴ u + genPLaplacianA p Mᴴ M₂ M z =
          (((p / 2) * (trialNum p M M₂ z / pNormPow p z) : ℝ) : ℂ) • pLaplacianB p z) := by
  intro u
  have hterm : ∀ j : Fin n,
      HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦
        ‖matMul M₂ y j‖ ^ (p - 2) * ‖matMul M y j‖ ^ 2)
        ((‖matMul M₂ z j‖ ^ (p - 2)) •
            (((2 : ℝ) • Complex.reCLM.comp
              ((innerSL ℂ (EuclideanSpace.single j (matMul M z j))).restrictScalars ℝ)).comp
              (((Matrix.toEuclideanLin M).toContinuousLinearMap).restrictScalars ℝ)) +
          (‖matMul M z j‖ ^ 2) •
            ((((p - 2) * ‖matMul M₂ z j‖ ^ (p - 4)) • Complex.reCLM.comp
              ((innerSL ℂ (EuclideanSpace.single j (matMul M₂ z j))).restrictScalars ℝ)).comp
              (((Matrix.toEuclideanLin M₂).toContinuousLinearMap).restrictScalars ℝ))) z :=
    fun j ↦ (hasFDerivAt_matMul_coord_rpow M₂ j (hM₂ j)).mul
      (hasFDerivAt_matMul_coord_norm_sq M j z)
  have hsum : HasFDerivAt (trialNum p M M₂)
      (∑ j : Fin n,
        ((‖matMul M₂ z j‖ ^ (p - 2)) •
            (((2 : ℝ) • Complex.reCLM.comp
              ((innerSL ℂ (EuclideanSpace.single j (matMul M z j))).restrictScalars ℝ)).comp
              (((Matrix.toEuclideanLin M).toContinuousLinearMap).restrictScalars ℝ)) +
          (‖matMul M z j‖ ^ 2) •
            ((((p - 2) * ‖matMul M₂ z j‖ ^ (p - 4)) • Complex.reCLM.comp
              ((innerSL ℂ (EuclideanSpace.single j (matMul M₂ z j))).restrictScalars ℝ)).comp
              (((Matrix.toEuclideanLin M₂).toContinuousLinearMap).restrictScalars ℝ)))) z := by
    have hfun : trialNum p M M₂ =
        fun y ↦ ∑ j : Fin n, ‖matMul M₂ y j‖ ^ (p - 2) * ‖matMul M y j‖ ^ 2 := by
      ext y
      exact trialNum_eq_sum p M M₂ y
    rw [hfun]
    exact HasFDerivAt.fun_sum fun j _ ↦ hterm j
  have hgrad : conjCoGrad (trialNum p M M₂) z =
      (((p - 2) / 2 : ℝ) : ℂ) • matMul M₂ᴴ u + genPLaplacianA p Mᴴ M₂ M z := by
    apply conjCoGrad_eq_of_fderiv hsum.differentiableAt
    intro h
    rw [hsum.fderiv, FunLike.coe_sum, Finset.sum_apply,
      cInner_add_left, cInner_smul_left, Complex.add_re, Complex.re_ofReal_mul,
      genPLaplacianA_def, cInner_matMul_left, Matrix.conjTranspose_conjTranspose,
      cInner_matMul_left, Matrix.conjTranspose_conjTranspose,
      cInner_eq_sum, cInner_eq_sum, Complex.re_sum, Complex.re_sum,
      mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
      LinearMap.coe_toContinuousLinearMap', smul_eq_mul, pPowerVec_apply, ← matMul_def, u]
    have hre_inner : ∀ (a b : EuclideanSpace ℂ (Fin n)),
        (inner ℂ (EuclideanSpace.single j (a j)) b).re = (a j * conj (b j)).re := by
      intro a b
      rw [EuclideanSpace.inner_single_left]
      have hconj : conj (conj (a j) * b j) = a j * conj (b j) := by
        simp [map_mul]
      rw [← Complex.conj_re (conj (a j) * b j), hconj]
    rw [hre_inner (matMul M z) (matMul M h), hre_inner (matMul M₂ z) (matMul M₂ h)]
    simp only [mul_assoc, Complex.re_ofReal_mul]
    ring
  refine ⟨hsum.differentiableAt, hgrad, ?_⟩
  have hpos : 0 < pNormPow p z := pNormPow_pos p hz
  have hdiv : conjCoGrad (fun y ↦ trialNum p M M₂ y / pNormPow p y) z =
      ((pNormPow p z : ℂ)⁻¹) •
        ((((p - 2) / 2 : ℝ) : ℂ) • matMul M₂ᴴ u + genPLaplacianA p Mᴴ M₂ M z -
          (((p / 2) * (trialNum p M M₂ z / pNormPow p z) : ℝ) : ℂ) • pLaplacianB p z) := by
    rw [conjCoGrad_div hsum.differentiableAt (differentiable_pNormPow hp z) hpos.ne',
      hgrad, conjCoGrad_pNormPow hp z, smul_smul, ← Complex.ofReal_mul, mul_comm (p / 2)]
  have hinv_ne : (pNormPow p z : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')
  rw [hdiv, smul_eq_zero, or_iff_right_of_imp (fun h ↦ (hinv_ne h).elim), sub_eq_zero]

end

end Papers.arxiv_2211_06051
