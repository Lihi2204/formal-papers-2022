module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dyro, Edward Schmerling, Nikos
   Arechiga, Marco Pavone, "Second-Order Sensitivity Analysis for Bilevel Optimization",
   arXiv:2205.02329, https://arxiv.org/abs/2205.02329. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2205_02329.SecondOrderIFT

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Convexity-in-Parameter, Linearly Parameterized QPs, and Concrete Bilevel Witnesses

This module formalizes Appendix C (Additional Insights: Convexity-in-parameter) and the
analytical properties of the smooth models from Section 5 (Experiments) of
Dyro–Schmerling–Aréchiga–Pavone (`arXiv:2205.02329`):

1. **Hessian positive semidefiniteness and global convexity-in-parameter** (Appendix C):
   - `totalHessian_upper_posSemidef_of_stackedHessian_eq_zero`: when `H_p zStar = 0`, `f_U` has
     vanishing cross-partials `D_{pz} f_U = 0`, and `H_p f_U` and `H_z f_U` are positive
     semidefinite, the total Hessian `H_p f_U(zStar(p), p)` is positive semidefinite.
   - `convexOn_of_coordHessian_posSemidef`: a globally `C²` function `φ : (PIdx → ℝ) → ℝ` whose
     coordinate Hessian is everywhere positive semidefinite is globally convex
     (`ConvexOn ℝ Set.univ`).
   - `convexOn_upper_of_affine_solution`: combining the two, if `zStar` is affine in `p`
     (so `H_p zStar = 0`) and `f_U(z, p)` is globally `C²` with `D_{pz} f_U = 0` and
     everywhere PSD `H_p f_U` and `H_z f_U`, then `p ↦ f_U(zStar(p), p)` is globally convex.
   - `nonconvex_upper_of_nonlinear_solution_witness`: explicit smooth bilevel witness with
     convex `f_U` (even linear in `z`, with `D_{pz} f_U = 0`) and strictly convex `f_L` where
     `zStar(p)` is the unique lower-level minimizer and the weighted sum
     `((D_z f_U) ⊗ I) H_p zStar` has negative curvature, confirming Appendix C's observation
     that global PSD cannot be guaranteed in general when `H_p zStar ≠ 0`.
2. **Unconstrained Quadratic Program with Linear Parameterization (Appendix C & Section 5.3)**:
   - For the strongly convex quadratic lower objective `linearParamQPObj`
     `f_L(z, p) = 1/2 zᵀ Q z - (C p + d)ᵀ z` with `Q` symmetric positive definite,
     its `z`-gradient equals the first-order optimality residual `linearParamQPFOOC`
     `k(z, p) = Q z - (C p + d)` (`partialGradX_linearParamQPObj`), and `zStar(p) = Q⁻¹ (C p + d)`
     is the unique global minimizer (`linearParamQPObj_strict_min`), with constant Jacobian
     `D_p zStar = Q⁻¹ C` and vanishing stacked Hessian `H_p zStar = 0`.
   - When the upper objective is quadratic tracking loss `f_U(z, p) = ‖z - z_e‖₂²` (as in
     unconstrained Inverse Optimal Control, Section 5.3), the reduced upper objective
     `p ↦ f_U(zStar(p), p)` is globally convex (`convexOn_unconstrained_qp_tracking`).
3. **Log-Barrier Smoothness and Strict Convexity (Section 5.2 & Section 5.3)**:
   - `logBarrier`: `-Real.log (-α * x) / α` for `α > 0` on `{x : ℝ | x < 0}` (Section 5.2
     footnote 3 & Section 5.3), proved to be `C^∞` (`contDiffOn_logBarrier`) and strictly convex
     on `(-∞, 0)` (`strictConvexOn_logBarrier`).
4. **Joint Intended-Domain Non-Vacuity Witness**:
   - Concrete nontrivial $2 \times 2$ nonlinear bilevel problem (`n = m = 2`) where Theorem 1
     (first-order IFT), Theorem 2 (second-order IFT), the sensitivity-vector factorization,
     and the total upper Hessian formula are all simultaneously instantiated and verified.

## Main declarations

- `Papers.arxiv_2205_02329.totalHessian_upper_posSemidef_of_stackedHessian_eq_zero`
- `Papers.arxiv_2205_02329.convexOn_of_coordHessian_posSemidef`
- `Papers.arxiv_2205_02329.convexOn_upper_of_affine_solution`
- `Papers.arxiv_2205_02329.nonconvex_upper_of_nonlinear_solution_witness`
- `Papers.arxiv_2205_02329.linearParamQPObj`,
  `Papers.arxiv_2205_02329.partialGradX_linearParamQPObj`,
  `Papers.arxiv_2205_02329.linearParamQPObj_strict_min`
- `Papers.arxiv_2205_02329.linearParamQPFOOC`, `Papers.arxiv_2205_02329.linearParamQPSol`
- `Papers.arxiv_2205_02329.stackedHessianMap_linearParamQPSol`
- `Papers.arxiv_2205_02329.convexOn_unconstrained_qp_tracking`
- `Papers.arxiv_2205_02329.logBarrier`, `Papers.arxiv_2205_02329.contDiffOn_logBarrier`,
  `Papers.arxiv_2205_02329.strictConvexOn_logBarrier`
- `Papers.arxiv_2205_02329.bilevel_nonlinear_fin2_witness`

## Source correspondence

Corresponds to `sections/appendix.tex` (Appendix C, lines
232–243) and `sections/experiments.tex` (Section 5.2 log-barrier footnote, line 26; Section 5.3
unconstrained QP tracking, lines 37–56 & 87).

## Source notes

None (Appendix C's convexity observation relies on Eq. (3), which requires vanishing cross-partials
`hessUX fU = 0`; see `Papers/arxiv_2205_02329/README.md` under `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2205_02329

open AdjointSensitivity Filter Topology
open scoped Matrix Kronecker ContDiff

/-! ### 1. Positive Semidefinite Hessian and Global Convexity-in-Parameter (Appendix C) -/

section ConvexityInParameter

/-- Congruence preserves real positive semidefiniteness: if `H` is PSD, then `Jᵀ * H * J` is PSD. -/
private lemma posSemidef_transpose_mul_mul {ZIdx PIdx : Type*} [Fintype ZIdx] [Finite PIdx]
    {H : Matrix ZIdx ZIdx ℝ} (hH : H.PosSemidef) (J : Matrix ZIdx PIdx ℝ) :
    (Jᵀ * H * J).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same J

variable {ZIdx PIdx : Type*} [Fintype ZIdx] [Fintype PIdx] [DecidableEq ZIdx] [DecidableEq PIdx]

/-- **Appendix C (PSD total Hessian when `H_p zStar = 0`)**:
if `fU` and `zStar` are `C²`, `fU` has vanishing cross-partials (`hessUX fU = 0`),
`H_p zStar = 0`, and both `H_p fU` and `H_z fU` are positive semidefinite at `(zStar p, p)`,
then the total upper Hessian `coordHessian (fun p' ↦ fU (zStar p') p') p` is positive
semidefinite. -/
theorem totalHessian_upper_posSemidef_of_stackedHessian_eq_zero
    {fU : (ZIdx → ℝ) → (PIdx → ℝ) → ℝ} {zStar : (PIdx → ℝ) → (ZIdx → ℝ)} {p : PIdx → ℝ}
    (hfU : ContDiffAt ℝ 2 (Function.uncurry fU) (zStar p, p))
    (hz : ContDiffAt ℝ 2 zStar p)
    (hcross : hessUX fU (zStar p) p = 0)
    (hHz : stackedHessianMap zStar p = 0)
    (hHp : (hessUU fU (zStar p) p).PosSemidef)
    (hHzU : (hessXX fU (zStar p) p).PosSemidef) :
    (coordHessian (fun p' ↦ fU (zStar p') p') p).PosSemidef := by
  rw [totalHessian_upper_of_hessUX_eq_zero hfU hz hcross, hHz, Matrix.mul_zero]
  have hzero_mat : (Matrix.of fun (j l : PIdx) ↦ (0 : Matrix (Unit × PIdx) PIdx ℝ) ((), j) l) =
      (0 : Matrix PIdx PIdx ℝ) := by
    ext j l; simp
  rw [hzero_mat, add_zero]
  exact hHp.add (posSemidef_transpose_mul_mul hHzU (coordJacobian zStar p))

/-- Along any line `t ↦ x + t • d`, the second derivative of a `C²` function `φ : (PIdx → ℝ) → ℝ`
equals the quadratic form `d ⬝ᵥ (coordHessian φ (x + t • d) *ᵥ d)`. -/
private lemma deriv_deriv_line_eq_quadForm {φ : (PIdx → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (x d : PIdx → ℝ) (t : ℝ) :
    deriv (deriv fun s : ℝ ↦ φ (x + s • d)) t =
      dotProduct d (coordHessian φ (x + t • d) *ᵥ d) := by
  let γ : ℝ → (PIdx → ℝ) := fun s ↦ x + s • d
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ d s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ x + u • d) ((0 : PIdx → ℝ) + (1 : ℝ) • d) s :=
      (hasDerivAt_const s x).add ((hasDerivAt_id s).smul_const d)
    simpa [γ] using h1
  have h1 : ∀ s : ℝ, deriv (fun u ↦ φ (γ u)) s = dotProduct d (coordGrad φ (γ s)) := by
    intro s
    have hdiff : DifferentiableAt ℝ φ (γ s) :=
      (hφ.contDiffAt).differentiableAt (by norm_num)
    have hcomp : HasDerivAt (fun u ↦ φ (γ u)) (fderiv ℝ φ (γ s) d) s :=
      hdiff.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    rw [hcomp.deriv, fderiv_eq_dotProduct_coordGrad φ (γ s) d, dotProduct_comm]
  have hfun1 : (deriv fun u ↦ φ (γ u)) = fun s ↦ ∑ i : PIdx, d i * coordGrad φ (γ s) i := by
    funext s
    rw [h1 s, dotProduct]
  rw [show (fun s : ℝ ↦ φ (x + s • d)) = fun s ↦ φ (γ s) from rfl, hfun1]
  have hgrad_diff : ∀ i : PIdx, DifferentiableAt ℝ (fun y ↦ coordGrad φ y i) (γ t) := by
    intro i
    have hdf : DifferentiableAt ℝ (fderiv ℝ φ) (γ t) :=
      (hφ.contDiffAt.fderiv_right (le_rfl : (1 + 1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).differentiableAt.comp (γ t) hdf
  have hterm : ∀ i : PIdx, HasDerivAt (fun s ↦ d i * coordGrad φ (γ s) i)
      (d i * dotProduct (coordGrad (fun y ↦ coordGrad φ y i) (γ t)) d) t := by
    intro i
    have hci : HasDerivAt (fun s ↦ coordGrad φ (γ s) i)
        (fderiv ℝ (fun y ↦ coordGrad φ y i) (γ t) d) t :=
      (hgrad_diff i).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    rw [fderiv_eq_dotProduct_coordGrad _ (γ t) d] at hci
    exact hci.const_mul (d i)
  have hsum : HasDerivAt (fun s ↦ ∑ i : PIdx, d i * coordGrad φ (γ s) i)
      (∑ i : PIdx, d i * dotProduct (coordGrad (fun y ↦ coordGrad φ y i) (γ t)) d) t := by
    simpa only [Finset.sum_fn] using HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [hsum.deriv, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1

/-- **Second-derivative convexity criterion on `PIdx → ℝ`**: if `φ : (PIdx → ℝ) → ℝ` is globally
`C²` and its coordinate Hessian is everywhere positive semidefinite, then `φ` is globally convex
(`ConvexOn ℝ Set.univ φ`). -/
theorem convexOn_of_coordHessian_posSemidef {φ : (PIdx → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hpsd : ∀ p : PIdx → ℝ, (coordHessian φ p).PosSemidef) :
    ConvexOn ℝ Set.univ φ := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  -- Reduce to 1D convexity of `g(s) = φ (x + s • (y - x))` on `ℝ`
  let d : PIdx → ℝ := y - x
  let g : ℝ → ℝ := fun s ↦ φ (x + s • d)
  have hg_contDiff : ContDiff ℝ 2 g := by
    have hline : ContDiff ℝ 2 (fun s : ℝ ↦ x + s • d) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    exact hφ.comp hline
  have hg_diff : Differentiable ℝ g := hg_contDiff.differentiable (by norm_num)
  have hg'_diff : Differentiable ℝ (deriv g) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ g) :=
      hg_contDiff.fderiv_right (le_rfl : (1 + 1 : ℕ∞ω) ≤ 2)
    have h2 : deriv g = fun t ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ g t) :=
      funext fun _ ↦ rfl
    rw [h2]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp h1).differentiable one_ne_zero
  have hg''_nonneg : ∀ t : ℝ, 0 ≤ deriv (deriv g) t := by
    intro t
    rw [deriv_deriv_line_eq_quadForm hφ x d t]
    exact (hpsd (x + t • d)).dotProduct_mulVec_nonneg d
  have hg_convex : ConvexOn ℝ Set.univ g :=
    convexOn_of_deriv2_nonneg convex_univ hg_contDiff.continuous.continuousOn
      hg_diff.differentiableOn hg'_diff.differentiableOn fun t _ ↦ hg''_nonneg t
  have h1 := hg_convex.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
  have hg0 : g 0 = φ x := by simp [g]
  have hg1 : g 1 = φ y := by simp [g, d]
  have hgab : g (a • (0 : ℝ) + b • (1 : ℝ)) = φ (a • x + b • y) := by
    have hpt : x + (a • (0 : ℝ) + b • (1 : ℝ)) • d = a • x + b • y := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, d]
      have ha' : a = 1 - b := by linarith
      rw [ha']
      ring
    simp only [g, hpt]
  rw [hg0, hg1, hgab] at h1
  exact h1

/-- **Appendix C (Global convexity-in-parameter for affine lower-level solutions)**:
if `fU` is globally `C²` with everywhere vanishing cross-partials (`hessUX fU = 0`) and
everywhere PSD partial Hessians `hessUU fU` and `hessXX fU`, and `zStar` is globally `C²`
with `H_p zStar = 0` everywhere, then `p ↦ fU (zStar p) p` is globally convex on `PIdx → ℝ`. -/
theorem convexOn_upper_of_affine_solution
    {fU : (ZIdx → ℝ) → (PIdx → ℝ) → ℝ} {zStar : (PIdx → ℝ) → (ZIdx → ℝ)}
    (hfU : ContDiff ℝ 2 (Function.uncurry fU))
    (hz : ContDiff ℝ 2 zStar)
    (hcross : ∀ p, hessUX fU (zStar p) p = 0)
    (hHz : ∀ p, stackedHessianMap zStar p = 0)
    (hHp : ∀ p, (hessUU fU (zStar p) p).PosSemidef)
    (hHzU : ∀ p, (hessXX fU (zStar p) p).PosSemidef) :
    ConvexOn ℝ Set.univ (fun p ↦ fU (zStar p) p) := by
  have hcomp : ContDiff ℝ 2 (fun p ↦ fU (zStar p) p) :=
    hfU.comp (hz.prodMk contDiff_id)
  refine convexOn_of_coordHessian_posSemidef hcomp fun p ↦ ?_
  exact totalHessian_upper_posSemidef_of_stackedHessian_eq_zero
    hfU.contDiffAt hz.contDiffAt (hcross p) (hHz p) (hHp p) (hHzU p)

/-- **Appendix C (Non-convexity counterexample when `H_p zStar ≠ 0`)**:
for the linear (hence convex!) upper objective `fU(z, p) = -z₀` (with `hessUX fU = 0`) and the
smooth strictly convex lower problem `fL(z, p) = (1/2) (z₀ - p₀²)²` whose unique minimizer is
`zStar(p) = p₀²`, the reduced upper objective `p ↦ fU(zStar(p), p) = -p₀²` has strictly negative
total Hessian `-2` everywhere, illustrating Appendix C's observation that the contraction
`((D_z f_U) ⊗ I) H_p zStar` can break global positive semidefiniteness even when both `f_U` and
`f_L(·, p)` are convex. -/
theorem nonconvex_upper_of_nonlinear_solution_witness :
    let fU : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun z _ ↦ -(z 0)
    let fL : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun z p ↦ (1 / 2 : ℝ) * (z 0 - (p 0) ^ 2) ^ 2
    let zStar : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun p _ ↦ (p 0) ^ 2
    let p₀ : Fin 1 → ℝ := fun _ ↦ 0
    (∀ p z, z ≠ zStar p → fL (zStar p) p < fL z p) ∧
    ContDiff ℝ 2 (Function.uncurry fU) ∧
    ContDiff ℝ 2 zStar ∧
    (∀ p, hessUX fU (zStar p) p = 0) ∧
    (∀ p, (hessUU fU (zStar p) p).PosSemidef) ∧
    (∀ p, (hessXX fU (zStar p) p).PosSemidef) ∧
    coordHessian (fun p ↦ fU (zStar p) p) p₀ 0 0 = -2 ∧
    ¬ ConvexOn ℝ Set.univ (fun p ↦ fU (zStar p) p) := by
  intro fU fL zStar p₀
  let pr0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  have hfL_min : ∀ p z, z ≠ zStar p → fL (zStar p) p < fL z p := by
    intro p z hne
    have h0 : z 0 ≠ (p 0) ^ 2 := fun h ↦ hne (by ext i; fin_cases i; exact h)
    have hpos : 0 < (z 0 - (p 0) ^ 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h0)
    simp only [fL, zStar, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    positivity
  have hfU_cd : ContDiff ℝ 2 (Function.uncurry fU) := (pr0.contDiff.comp contDiff_fst).neg
  have hz_cd : ContDiff ℝ 2 zStar := contDiff_pi.mpr fun _ ↦ pr0.contDiff.pow 2
  have hgradU : ∀ (z q : Fin 1 → ℝ) (i : Fin 1), partialGradU fU z q i = 0 := fun z q i ↦ by
    rw [partialGradU_apply]
    change fderiv ℝ (fun _ : Fin 1 → ℝ ↦ -(z 0)) q (Pi.single i 1) = 0
    simp
  have hUX0 : ∀ p, hessUX fU (zStar p) p = 0 := fun p ↦ by
    ext i j; rw [hessUX_apply]; simp_rw [hgradU]; simp
  have hUU0 : ∀ p, hessUU fU (zStar p) p = 0 := fun p ↦ by
    ext i j; rw [hessUU_apply]; simp_rw [hgradU]; simp
  have hXX0 : ∀ p, hessXX fU (zStar p) p = 0 := fun p ↦ by
    ext i j; rw [hessXX_apply]
    have hconst : ∀ z, partialGradX fU z p i = -(if i = (0 : Fin 1) then (1 : ℝ) else 0) :=
      fun z ↦ by
        rw [partialGradX_apply]
        have hfd : HasFDerivAt (fun z' : Fin 1 → ℝ ↦ -(z' 0)) (-pr0) z := pr0.hasFDerivAt.neg
        rw [hfd.fderiv]; simp [pr0, Pi.single_apply, eq_comm]
    simp_rw [hconst]; simp
  refine ⟨hfL_min, hfU_cd, hz_cd, hUX0,
    fun p ↦ by rw [hUU0 p]; exact Matrix.PosSemidef.zero,
    fun p ↦ by rw [hXX0 p]; exact Matrix.PosSemidef.zero, ?_, ?_⟩
  · have hgrad : ∀ p : Fin 1 → ℝ, coordGrad (fun q ↦ fU (zStar q) q) p 0 = -(2 * p 0) := fun p ↦ by
      rw [coordGrad_apply]
      have hfun : (fun q : Fin 1 → ℝ ↦ fU (zStar q) q) = fun q ↦ -(q 0 * q 0) := by
        funext q; simp [fU, zStar, sq]
      have hfd : HasFDerivAt (fun q : Fin 1 → ℝ ↦ -(q 0 * q 0))
          (-(p 0 • pr0 + p 0 • pr0)) p :=
        ((pr0.hasFDerivAt (x := p)).mul (pr0.hasFDerivAt (x := p))).neg
      rw [hfun, hfd.fderiv]; simp [pr0, two_mul]
    rw [coordHessian_apply]; simp_rw [hgrad]
    have hfd2 : HasFDerivAt (fun q : Fin 1 → ℝ ↦ -(2 * q 0)) (-((2 : ℝ) • pr0)) p₀ :=
      (pr0.hasFDerivAt.const_mul (2 : ℝ)).neg
    rw [hfd2.fderiv]
    change -(((2 : ℝ) • pr0) (Pi.single 0 1)) = -2
    simp [pr0]
  · intro hconv
    have h := hconv.2 (Set.mem_univ (fun _ : Fin 1 ↦ (-1 : ℝ)))
      (Set.mem_univ (fun _ : Fin 1 ↦ (1 : ℝ)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [fU, zStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    norm_num at h

end ConvexityInParameter

/-! ### 2. Unconstrained Linearly Parameterized QPs and IOC Convexity (Appendix C & §5.3) -/

section LinearParamQP

variable {ZIdx PIdx : Type*} [Fintype ZIdx] [Fintype PIdx]

/-- Quadratic objective `f_L(z, p) = (1/2) zᵀ Q z - (C p + d)ᵀ z` for an unconstrained linearly
parameterized quadratic program. -/
noncomputable def linearParamQPObj (Q : Matrix ZIdx ZIdx ℝ) (C : Matrix ZIdx PIdx ℝ) (d : ZIdx → ℝ)
    (z : ZIdx → ℝ) (p : PIdx → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct z (Q *ᵥ z) - dotProduct (C *ᵥ p + d) z

/-- Definitional expansion of `Papers.arxiv_2205_02329.linearParamQPObj`. -/
theorem linearParamQPObj_def (Q : Matrix ZIdx ZIdx ℝ) (C : Matrix ZIdx PIdx ℝ) (d : ZIdx → ℝ)
    (z : ZIdx → ℝ) (p : PIdx → ℝ) :
    linearParamQPObj Q C d z p =
      (1 / 2 : ℝ) * dotProduct z (Q *ᵥ z) - dotProduct (C *ᵥ p + d) z := by rfl

/-- First-order optimality residual `k(z, p) = Q z - (C p + d)` for an unconstrained linearly
parameterized quadratic program `min_z (1/2) zᵀ Q z - (C p + d)ᵀ z`. -/
def linearParamQPFOOC (Q : Matrix ZIdx ZIdx ℝ) (C : Matrix ZIdx PIdx ℝ) (d : ZIdx → ℝ)
    (z : ZIdx → ℝ) (p : PIdx → ℝ) : ZIdx → ℝ :=
  Q *ᵥ z - (C *ᵥ p + d)

/-- Definitional expansion of `Papers.arxiv_2205_02329.linearParamQPFOOC`. -/
theorem linearParamQPFOOC_def (Q : Matrix ZIdx ZIdx ℝ) (C : Matrix ZIdx PIdx ℝ) (d : ZIdx → ℝ)
    (z : ZIdx → ℝ) (p : PIdx → ℝ) :
    linearParamQPFOOC Q C d z p = Q *ᵥ z - (C *ᵥ p + d) := by rfl

/-- Exact closed-form solution `zStar(p) = Q⁻¹ (C p + d)` for the unconstrained linearly
parameterized quadratic program. -/
noncomputable def linearParamQPSol [DecidableEq ZIdx]
    (Q : Matrix ZIdx ZIdx ℝ) (C : Matrix ZIdx PIdx ℝ)
    (d : ZIdx → ℝ) (p : PIdx → ℝ) : ZIdx → ℝ :=
  Q⁻¹ *ᵥ (C *ᵥ p + d)

/-- Definitional expansion of `Papers.arxiv_2205_02329.linearParamQPSol`. -/
theorem linearParamQPSol_def [DecidableEq ZIdx]
    (Q : Matrix ZIdx ZIdx ℝ) (C : Matrix ZIdx PIdx ℝ) (d : ZIdx → ℝ)
    (p : PIdx → ℝ) :
    linearParamQPSol Q C d p = Q⁻¹ *ᵥ (C *ᵥ p + d) := by rfl

/-- When `Q` is invertible, `zStar(p) = Q⁻¹ (C p + d)` solves `k(zStar(p), p) = 0` for all `p`. -/
theorem linearParamQPFOOC_sol [DecidableEq ZIdx] {Q : Matrix ZIdx ZIdx ℝ} (hQ : IsUnit Q.det)
    (C : Matrix ZIdx PIdx ℝ) (d : ZIdx → ℝ) (p : PIdx → ℝ) :
    linearParamQPFOOC Q C d (linearParamQPSol Q C d p) p = 0 := by
  rw [linearParamQPFOOC_def, linearParamQPSol_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv Q hQ, Matrix.one_mulVec, sub_self]

/-- Uniqueness of the stationary point for invertible `Q`. -/
theorem linearParamQPFOOC_eq_zero_iff [DecidableEq ZIdx]
    {Q : Matrix ZIdx ZIdx ℝ} (hQ : IsUnit Q.det)
    (C : Matrix ZIdx PIdx ℝ) (d : ZIdx → ℝ) (z : ZIdx → ℝ) (p : PIdx → ℝ) :
    linearParamQPFOOC Q C d z p = 0 ↔ z = linearParamQPSol Q C d p := by
  constructor
  · intro h
    rw [linearParamQPFOOC_def, sub_eq_zero] at h
    rw [linearParamQPSol_def, ← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ,
      Matrix.one_mulVec]
  · intro h
    rw [h]
    exact linearParamQPFOOC_sol hQ C d p

/-- For symmetric `Q`, the `z`-gradient of `linearParamQPObj Q C d` equals the first-order
optimality residual `linearParamQPFOOC Q C d`. -/
theorem partialGradX_linearParamQPObj [DecidableEq ZIdx]
    {Q : Matrix ZIdx ZIdx ℝ} (hQ : Q.IsSymm)
    (C : Matrix ZIdx PIdx ℝ) (d : ZIdx → ℝ) (z : ZIdx → ℝ) (p : PIdx → ℝ) :
    partialGradX (linearParamQPObj Q C d) z p = linearParamQPFOOC Q C d z p := by
  let b : ZIdx → ℝ := C *ᵥ p + d
  let pr : ZIdx → (ZIdx → ℝ) →L[ℝ] ℝ := fun j ↦ ContinuousLinearMap.proj (R := ℝ) j
  let M : ZIdx → (ZIdx → ℝ) →L[ℝ] ℝ := fun j ↦ (pr j).comp (Matrix.toLin' Q).toContinuousLinearMap
  have hquad : HasFDerivAt (fun z' : ZIdx → ℝ ↦ dotProduct z' (Q *ᵥ z'))
      (∑ j : ZIdx, (z j • M j + (Q *ᵥ z) j • pr j)) z := by
    have hterm : ∀ j : ZIdx, HasFDerivAt (fun z' : ZIdx → ℝ ↦ z' j * (Q *ᵥ z') j)
        (z j • M j + (Q *ᵥ z) j • pr j) z := fun j ↦ by
      simpa only [M, pr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using
        ((pr j).hasFDerivAt (x := z)).fun_mul ((M j).hasFDerivAt (x := z))
    simpa only [dotProduct, Finset.sum_fn] using
      HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  have hlin : HasFDerivAt (fun z' : ZIdx → ℝ ↦ dotProduct b z')
      (∑ j : ZIdx, b j • pr j) z := by
    have hterm : ∀ j : ZIdx, HasFDerivAt (fun z' : ZIdx → ℝ ↦ b j * z' j) (b j • pr j) z :=
      fun j ↦ ((pr j).hasFDerivAt (x := z)).const_mul (b j)
    simpa only [dotProduct, Finset.sum_fn] using
      HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  have hfd : HasFDerivAt (fun z' : ZIdx → ℝ ↦
        (1 / 2 : ℝ) * dotProduct z' (Q *ᵥ z') - dotProduct b z')
      ((1 / 2 : ℝ) • (∑ j : ZIdx, (z j • M j + (Q *ᵥ z) j • pr j)) -
        ∑ j : ZIdx, b j • pr j) z :=
    (hquad.const_mul (1 / 2 : ℝ)).sub hlin
  ext i
  rw [partialGradX_apply]
  change fderiv ℝ (fun z' : ZIdx → ℝ ↦
      (1 / 2 : ℝ) * dotProduct z' (Q *ᵥ z') - dotProduct b z') z (Pi.single i 1) = _
  rw [hfd.fderiv, sub_apply, smul_apply, sum_apply, sum_apply]
  have h1 : (∑ j : ZIdx, (z j • M j + (Q *ᵥ z) j • pr j) (Pi.single i 1)) = 2 * (Q *ᵥ z) i := by
    simp only [add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib, M, pr,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul, Matrix.col_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsym : ∑ j : ZIdx, z j * Q j i = (Q *ᵥ z) i := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hQ.apply j i, mul_comm]
    rw [hsym, two_mul]
  have h2 : (∑ j : ZIdx, (b j • pr j) (Pi.single i 1)) = b i := by
    simp [pr, Pi.single_apply]
  rw [h1, h2, linearParamQPFOOC_def]
  simp only [b, Pi.sub_apply, smul_eq_mul]
  ring

/-- For positive definite `Q`, `linearParamQPSol Q C d p` is the unique strict global minimizer
of `z ↦ linearParamQPObj Q C d z p`. -/
theorem linearParamQPObj_strict_min [DecidableEq ZIdx]
    {Q : Matrix ZIdx ZIdx ℝ} (hQ : Q.PosDef)
    (C : Matrix ZIdx PIdx ℝ) (d : ZIdx → ℝ) (p : PIdx → ℝ) :
    ∀ z : ZIdx → ℝ, z ≠ linearParamQPSol Q C d p →
      linearParamQPObj Q C d (linearParamQPSol Q C d p) p < linearParamQPObj Q C d z p := by
  intro z hz
  let zStar : ZIdx → ℝ := linearParamQPSol Q C d p
  have hQ_symm : Qᵀ = Q := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  have hQ_sol : Q *ᵥ zStar = C *ᵥ p + d :=
    sub_eq_zero.mp (linearParamQPFOOC_sol hQ.det_pos.ne'.isUnit C d p)
  have hcross : dotProduct zStar (Q *ᵥ z) = dotProduct z (Q *ᵥ zStar) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_symm, dotProduct_comm]
  have hdiff : linearParamQPObj Q C d z p - linearParamQPObj Q C d zStar p =
      (1 / 2 : ℝ) * dotProduct (z - zStar) (Q *ᵥ (z - zStar)) := by
    simp only [linearParamQPObj_def, ← hQ_sol, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
      hcross, dotProduct_comm (Q *ᵥ zStar) z, dotProduct_comm (Q *ᵥ zStar) zStar]
    ring
  have hpos : 0 < dotProduct (z - zStar) (Q *ᵥ (z - zStar)) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_pos (sub_ne_zero.mpr hz)
  linarith

/-- `linearParamQPSol Q C d` is `C^∞` (affine in `p`). -/
theorem contDiff_linearParamQPSol [DecidableEq ZIdx]
    (Q : Matrix ZIdx ZIdx ℝ) (C : Matrix ZIdx PIdx ℝ)
    (d : ZIdx → ℝ) : ContDiff ℝ 2 (linearParamQPSol Q C d) := by
  classical
  have hlin : (linearParamQPSol Q C d) =
      fun p ↦ (Matrix.toLin' (Q⁻¹ * C)).toContinuousLinearMap p + Q⁻¹ *ᵥ d := by
    funext p
    simp [linearParamQPSol_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.toLin'_apply]
  rw [hlin]
  exact (Matrix.toLin' (Q⁻¹ * C)).toContinuousLinearMap.contDiff.add contDiff_const

/-- The Jacobian of `linearParamQPSol Q C d` is the constant matrix `Q⁻¹ * C`. -/
theorem coordJacobian_linearParamQPSol [DecidableEq ZIdx] [DecidableEq PIdx]
    (Q : Matrix ZIdx ZIdx ℝ) (C : Matrix ZIdx PIdx ℝ)
    (d : ZIdx → ℝ) (p : PIdx → ℝ) :
    coordJacobian (linearParamQPSol Q C d) p = Q⁻¹ * C := by
  ext i j
  rw [coordJacobian_apply]
  let prI : (ZIdx → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  let L : (PIdx → ℝ) →L[ℝ] ℝ := prI.comp (Matrix.toLin' (Q⁻¹ * C)).toContinuousLinearMap
  have hfun : (fun p' ↦ linearParamQPSol Q C d p' i) = fun p' ↦ L p' + (Q⁻¹ *ᵥ d) i := by
    funext p'
    simp [L, prI, linearParamQPSol_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.toLin'_apply]
  rw [hfun]
  have hfd : HasFDerivAt (fun p' ↦ L p' + (Q⁻¹ *ᵥ d) i) L p :=
    L.hasFDerivAt.add_const ((Q⁻¹ *ᵥ d) i)
  rw [hfd.fderiv]
  simp [L, prI, Matrix.toLin'_apply, Matrix.mulVec_single, Matrix.mulVec, Matrix.mul_apply,
    dotProduct]

/-- **Appendix C & Section 5.3**: the stacked Hessian `H_p zStar` of any unconstrained linearly
parameterized quadratic program vanishes identically. -/
theorem stackedHessianMap_linearParamQPSol [DecidableEq ZIdx] [DecidableEq PIdx]
    (Q : Matrix ZIdx ZIdx ℝ) (C : Matrix ZIdx PIdx ℝ)
    (d : ZIdx → ℝ) (p : PIdx → ℝ) :
    stackedHessianMap (linearParamQPSol Q C d) p = 0 := by
  ext ⟨i, j⟩ l
  rw [stackedHessianMap_apply, coordHessian_apply]
  have hconst : ∀ p' : PIdx → ℝ,
      coordGrad (fun q ↦ linearParamQPSol Q C d q i) p' j = (Q⁻¹ * C) i j := fun p' ↦ by
    have h := congrFun (congrFun (coordJacobian_linearParamQPSol Q C d p') i) j
    exact h
  simp_rw [hconst]
  simp

/-- **Section 5.3 & Appendix C (Global convexity of unconstrained IOC / quadratic tracking)**:
for a quadratic upper objective `fU(z, p) = ∑ i, (z i - z_e i)^2` (as in unconstrained Inverse
Optimal Control, Section 5.3) and an unconstrained linearly parameterized QP lower level with
invertible `Q`, the reduced upper objective `p ↦ ∑ i, (zStar(p) i - z_e i)^2` is globally convex
in `p`. -/
theorem convexOn_unconstrained_qp_tracking [DecidableEq ZIdx]
    (Q : Matrix ZIdx ZIdx ℝ) (C : Matrix ZIdx PIdx ℝ)
    (d z_e : ZIdx → ℝ) :
    ConvexOn ℝ Set.univ
      (fun p : PIdx → ℝ ↦ ∑ i : ZIdx, (linearParamQPSol Q C d p i - z_e i) ^ 2) := by
  classical
  let fU : (ZIdx → ℝ) → (PIdx → ℝ) → ℝ := fun z _ ↦ ∑ i : ZIdx, (z i - z_e i) ^ 2
  have hfU : ContDiff ℝ 2 (Function.uncurry fU) :=
    ContDiff.sum fun i (_ : i ∈ Finset.univ) ↦
      (((ContinuousLinearMap.proj (R := ℝ) i : (ZIdx → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst).sub
        contDiff_const).pow 2
  have hgradX : ∀ (z : ZIdx → ℝ) (p : PIdx → ℝ) (i : ZIdx),
      partialGradX fU z p i = 2 * (z i - z_e i) := fun z p i ↦ by
    rw [partialGradX_apply]
    have hterm : ∀ r : ZIdx, HasFDerivAt (fun z' : ZIdx → ℝ ↦ (z' r - z_e r) ^ 2)
        ((2 * (z r - z_e r)) • (ContinuousLinearMap.proj (R := ℝ) r : (ZIdx → ℝ) →L[ℝ] ℝ)) z :=
      fun r ↦ by
        let prr : (ZIdx → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) r
        have hsub : HasFDerivAt (fun z' : ZIdx → ℝ ↦ z' r - z_e r) prr z :=
          prr.hasFDerivAt.sub_const (z_e r)
        simpa only [prr, pow_two, two_mul, add_smul] using hsub.fun_mul hsub
    have hsum : HasFDerivAt (fun z' : ZIdx → ℝ ↦ ∑ r : ZIdx, (z' r - z_e r) ^ 2)
        (∑ r : ZIdx, (2 * (z r - z_e r)) •
          (ContinuousLinearMap.proj (R := ℝ) r : (ZIdx → ℝ) →L[ℝ] ℝ)) z := by
      simpa only [Finset.sum_fn] using HasFDerivAt.sum fun r (_ : r ∈ Finset.univ) ↦ hterm r
    change fderiv ℝ (fun z' : ZIdx → ℝ ↦ ∑ r : ZIdx, (z' r - z_e r) ^ 2) z (Pi.single i 1) = _
    rw [hsum.fderiv, sum_apply]; simp [Pi.single_apply]
  have hgradU : ∀ (z : ZIdx → ℝ) (p : PIdx → ℝ) (j : PIdx), partialGradU fU z p j = 0 :=
    fun z p j ↦ by
      rw [partialGradU_apply]
      change fderiv ℝ (fun _ : PIdx → ℝ ↦ ∑ r : ZIdx, (z r - z_e r) ^ 2) p (Pi.single j 1) = 0
      simp
  have hUX : ∀ p, hessUX fU (linearParamQPSol Q C d p) p = 0 := fun p ↦ by
    ext j i; rw [hessUX_apply]; simp_rw [hgradU]; simp
  have hUU : ∀ p, (hessUU fU (linearParamQPSol Q C d p) p).PosSemidef := fun p ↦ by
    have h0 : hessUU fU (linearParamQPSol Q C d p) p = 0 := by
      ext j l; rw [hessUU_apply]; simp_rw [hgradU]; simp
    rw [h0]; exact Matrix.PosSemidef.zero
  have hXX : ∀ p, (hessXX fU (linearParamQPSol Q C d p) p).PosSemidef := fun p ↦ by
    have hdiag : hessXX fU (linearParamQPSol Q C d p) p =
        Matrix.diagonal (fun _ : ZIdx ↦ (2 : ℝ)) := by
      ext i r; rw [hessXX_apply]; simp_rw [hgradX]
      let pri : (ZIdx → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
      have hfd : HasFDerivAt (fun z' : ZIdx → ℝ ↦ 2 * (z' i - z_e i))
          ((2 : ℝ) • pri) (linearParamQPSol Q C d p) :=
        (pri.hasFDerivAt.sub_const (z_e i)).const_mul 2
      rw [hfd.fderiv]; simp [pri, Pi.single_apply, Matrix.diagonal_apply]
    rw [hdiag]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; simp [Matrix.diagonal_apply, eq_comm]
    · simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_nonneg fun i _ ↦ by nlinarith [sq_nonneg (x i)]
  exact convexOn_upper_of_affine_solution hfU (contDiff_linearParamQPSol Q C d) hUX
    (stackedHessianMap_linearParamQPSol Q C d) hUU hXX

end LinearParamQP

/-! ### 3. Log-Barrier Smoothness and Strict Convexity (Section 5.2 Footnote & Section 5.3) -/

section LogBarrier

/-- **Section 5.2 (footnote 3) & Section 5.3**: log-barrier penalty for an inequality constraint
`x ≤ 0` with refinement constant `α > 0`: `logBarrier α x = -Real.log (-α * x) / α`. -/
noncomputable def logBarrier (α x : ℝ) : ℝ :=
  -Real.log (-α * x) / α

/-- Definitional expansion of `Papers.arxiv_2205_02329.logBarrier`. -/
theorem logBarrier_def (α x : ℝ) : logBarrier α x = -Real.log (-α * x) / α := by rfl

/-- The log-barrier function `x ↦ -log(-α x) / α` is infinitely differentiable (`C^∞`) on
the strict interior `{x : ℝ | x < 0}` for any `α > 0` (Section 5.3). -/
theorem contDiffOn_logBarrier {α : ℝ} (hα : 0 < α) :
    ContDiffOn ℝ ⊤ (logBarrier α) {x : ℝ | x < 0} := by
  have hmul : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ -α * x) {x : ℝ | x < 0} :=
    contDiffOn_const.mul contDiffOn_id
  have hne : ∀ x ∈ ({x : ℝ | x < 0} : Set ℝ), -α * x ≠ 0 := fun x hx ↦
    (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hα) hx).ne'
  have hlog : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ Real.log (-α * x)) {x : ℝ | x < 0} :=
    ContDiffOn.log hmul hne
  exact (hlog.neg).div_const α

/-- First derivative of `logBarrier α` on `{x | x < 0}` is `-1 / (α * x)`. -/
theorem hasDerivAt_logBarrier {α x : ℝ} (hα : 0 < α) (hx : x < 0) :
    HasDerivAt (logBarrier α) (-1 / (α * x)) x := by
  have harg : -α * x ≠ 0 := (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hα) hx).ne'
  have hmul : HasDerivAt (fun y : ℝ ↦ -α * y) (-α) x := by
    simpa using (hasDerivAt_id x).const_mul (-α)
  have hbar := ((hmul.log harg).neg).div_const α
  have heq : -((-α) / (-α * x)) / α = -1 / (α * x) := by
    have hx0 : x ≠ 0 := hx.ne
    have hα0 : α ≠ 0 := hα.ne'
    field_simp
  rwa [heq] at hbar

/-- Second derivative of `logBarrier α` on `{x | x < 0}` is `1 / (α * x²) > 0`, proving
strict convexity of the log-barrier penalty. -/
theorem hasDerivAt_deriv_logBarrier {α x : ℝ} (hα : 0 < α) (hx : x < 0) :
    HasDerivAt (deriv (logBarrier α)) (1 / (α * x ^ 2)) x := by
  have hev : deriv (logBarrier α) =ᶠ[𝓝 x] fun y : ℝ ↦ -1 / (α * y) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    exact (hasDerivAt_logBarrier hα hy).deriv
  have hd : HasDerivAt (fun y : ℝ ↦ -1 / (α * y)) (1 / (α * x ^ 2)) x := by
    have hmul : HasDerivAt (fun y : ℝ ↦ α * y) α x := by
      simpa using (hasDerivAt_id x).const_mul α
    have hneg : HasDerivAt (fun y : ℝ ↦ -(α * y)⁻¹) (-(-α / (α * x) ^ 2)) x :=
      (hmul.inv (mul_ne_zero hα.ne' hx.ne)).neg
    have hfun : (fun y : ℝ ↦ -(α * y)⁻¹) = fun y ↦ -1 / (α * y) := by funext y; ring
    have hval : -(-α / (α * x) ^ 2) = 1 / (α * x ^ 2) := by
      have hα0 : α ≠ 0 := hα.ne'
      have hx0 : x ≠ 0 := hx.ne
      field_simp
    rwa [hfun, hval] at hneg
  exact hd.congr_of_eventuallyEq hev

/-- **Section 5.2 & Section 5.3**: for any `α > 0`, the log-barrier penalty `logBarrier α` is
strictly convex on the strict interior `{x : ℝ | x < 0}`. -/
theorem strictConvexOn_logBarrier {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ {x : ℝ | x < 0} (logBarrier α) := by
  refine strictConvexOn_of_deriv2_pos (convex_Iio (0 : ℝ))
    (contDiffOn_logBarrier hα).continuousOn fun x hx ↦ ?_
  have hx' : x < 0 := interior_subset hx
  change 0 < deriv (deriv (logBarrier α)) x
  rw [(hasDerivAt_deriv_logBarrier hα hx').deriv]
  exact div_pos one_pos (mul_pos hα (sq_pos_of_ne_zero hx'.ne))

end LogBarrier

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness (`Fin 2 → ℝ`) -/

section IntendedDomainWitness

/-- **Nontrivial 2D nonlinear bilevel witness**: on `ZIdx = PIdx = Fin 2`, consider the nonlinear
implicit FOOC `k(z, p) = (z₀ - p₀ - p₁², z₁ - 2 p₁ - p₀ p₁)` with exact solution
`zStar(p) = (p₀ + p₁², 2 p₁ + p₀ p₁)` (with nonzero curvature `H_p zStar ≠ 0` and coupled
`2 × 2` Jacobian) and upper objective `fU(z, p) = z₀² + z₁²`. At `p₀ = (1, 1)`, all hypotheses
of Theorem 1 (`firstOrder_ift_eq`), Theorem 2 (`secondOrder_ift_eq`), and the sensitivity-vector
factorization (`totalHessian_upper_via_sensitivity_vector`) hold simultaneously, with non-trivial
first- and second-order sensitivities `D_p zStar(1, 1) = !![1, 2; 1, 3]` and
`H_p (zStar₀)(1, 1) = !![0, 0; 0, 2]`, `H_p (zStar₁)(1, 1) = !![0, 1; 1, 0]`. -/
theorem bilevel_nonlinear_fin2_witness :
    let fU : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun z _ ↦ (z 0) ^ 2 + (z 1) ^ 2
    let k : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z p i ↦
      if i = 0 then z 0 - p 0 - (p 1) ^ 2 else z 1 - 2 * p 1 - p 0 * p 1
    let zStar : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p i ↦
      if i = 0 then p 0 + (p 1) ^ 2 else 2 * p 1 + p 0 * p 1
    let p₀ : Fin 2 → ℝ := fun _ ↦ 1
    let B :=
      stackedHessianSnd k (zStar p₀) p₀ +
        stackedMixedDerivSwap k (zStar p₀) p₀ * coordJacobian zStar p₀ +
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (coordJacobian zStar p₀)ᵀ) *
          stackedMixedDeriv k (zStar p₀) p₀ +
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (coordJacobian zStar p₀)ᵀ) *
          stackedHessianFst k (zStar p₀) p₀ * coordJacobian zStar p₀
    let vRow :=
      Matrix.replicateRow Unit (partialGradX fU (zStar p₀) p₀) *
        (partialJacX k (zStar p₀) p₀)⁻¹
    ContDiffAt ℝ 2 (Function.uncurry k) (zStar p₀, p₀) ∧
    ContDiffAt ℝ 2 zStar p₀ ∧
    (∀ p, k (zStar p) p = 0) ∧
    IsUnit (partialJacX k (zStar p₀) p₀).det ∧
    coordJacobian zStar p₀ = -(partialJacX k (zStar p₀) p₀)⁻¹ * partialJacU k (zStar p₀) p₀ ∧
    stackedHessianMap zStar p₀ =
      -((partialJacX k (zStar p₀) p₀)⁻¹ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * B ∧
    ((Matrix.replicateRow Unit (partialGradX fU (zStar p₀) p₀)) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) * stackedHessianMap zStar p₀ =
      -(vRow ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * B ∧
    stackedHessianMap zStar p₀ (0, 1) 1 = 2 ∧
    stackedHessianMap zStar p₀ (1, 0) 1 = 1 := by
  intro fU k zStar p₀ B vRow
  let pr0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hk_cont : ContDiff ℝ 2 (Function.uncurry k) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact ((pr0.contDiff.comp contDiff_fst).sub (pr0.contDiff.comp contDiff_snd)).sub
        ((pr1.contDiff.comp contDiff_snd).pow 2)
    · exact ((pr1.contDiff.comp contDiff_fst).sub
        (contDiff_const.mul (pr1.contDiff.comp contDiff_snd))).sub
        ((pr0.contDiff.comp contDiff_snd).mul (pr1.contDiff.comp contDiff_snd))
  have hz_cont : ContDiff ℝ 2 zStar := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact pr0.contDiff.add (pr1.contDiff.pow 2)
    · exact (contDiff_const.mul pr1.contDiff).add (pr0.contDiff.mul pr1.contDiff)
  have hzero : ∀ p, k (zStar p) p = 0 := fun p ↦ by ext i; fin_cases i <;> simp [k, zStar]
  have hJacX : partialJacX k (zStar p₀) p₀ = 1 := by
    ext i j; rw [partialJacX_apply]; fin_cases i
    · have hfun : (fun z' : Fin 2 → ℝ ↦ k z' p₀ ⟨0, by decide⟩) =
          fun z' ↦ z' 0 - (p₀ 0 + (p₀ 1) ^ 2) := by funext z'; simp [k]; ring
      have hfd : HasFDerivAt (fun z' : Fin 2 → ℝ ↦ z' 0 - (p₀ 0 + (p₀ 1) ^ 2)) pr0 (zStar p₀) :=
        (pr0.hasFDerivAt (x := zStar p₀)).sub_const (p₀ 0 + (p₀ 1) ^ 2)
      rw [hfun, hfd.fderiv]; fin_cases j <;> simp [pr0]
    · have hfun : (fun z' : Fin 2 → ℝ ↦ k z' p₀ ⟨1, by decide⟩) =
          fun z' ↦ z' 1 - (2 * p₀ 1 + p₀ 0 * p₀ 1) := by funext z'; simp [k]; ring
      have hfd : HasFDerivAt (fun z' : Fin 2 → ℝ ↦ z' 1 - (2 * p₀ 1 + p₀ 0 * p₀ 1))
          pr1 (zStar p₀) :=
        (pr1.hasFDerivAt (x := zStar p₀)).sub_const (2 * p₀ 1 + p₀ 0 * p₀ 1)
      rw [hfun, hfd.fderiv]; fin_cases j <;> simp [pr1]
  have hdet : IsUnit (partialJacX k (zStar p₀) p₀).det := by
    rw [hJacX, Matrix.det_one]; exact isUnit_one
  have hev : ∀ᶠ p' in 𝓝 p₀, k (zStar p') p' = 0 := Filter.Eventually.of_forall hzero
  have hIFT1 := firstOrder_ift_eq (hk_cont.contDiffAt.differentiableAt (by norm_num))
    (hz_cont.contDiffAt.differentiableAt (by norm_num)) hev hdet
  have hIFT2 := secondOrder_ift_eq hk_cont.contDiffAt hz_cont.contDiffAt hev hdet
  have hSens := totalHessian_upper_via_sensitivity_vector (fU := fU) hk_cont.contDiffAt
    hz_cont.contDiffAt hev hdet
  refine ⟨hk_cont.contDiffAt, hz_cont.contDiffAt, hzero, hdet, hIFT1, hIFT2, hSens, ?_, ?_⟩
  · have hgrad0 : ∀ p : Fin 2 → ℝ, coordGrad (fun q ↦ zStar q 0) p 1 = 2 * p 1 := fun p ↦ by
      rw [coordGrad_apply]
      have hfun : (fun q : Fin 2 → ℝ ↦ zStar q 0) = fun q ↦ q 0 + q 1 * q 1 := by
        funext q; simp [zStar, sq]
      have hfd : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 0 + q 1 * q 1)
          (pr0 + (p 1 • pr1 + p 1 • pr1)) p :=
        (pr0.hasFDerivAt (x := p)).add ((pr1.hasFDerivAt (x := p)).mul (pr1.hasFDerivAt (x := p)))
      rw [hfun, hfd.fderiv]; simp [pr0, pr1, two_mul]
    rw [stackedHessianMap_apply, coordHessian_apply]; simp_rw [hgrad0]
    have hfd2 : HasFDerivAt (fun z' : Fin 2 → ℝ ↦ 2 * z' 1) ((2 : ℝ) • pr1) p₀ :=
      (pr1.hasFDerivAt (x := p₀)).const_mul (2 : ℝ)
    rw [hfd2.fderiv]; simp [pr1]
  · have hgrad1 : ∀ p : Fin 2 → ℝ, coordGrad (fun q ↦ zStar q 1) p 0 = p 1 := fun p ↦ by
      rw [coordGrad_apply]
      have hfun : (fun q : Fin 2 → ℝ ↦ zStar q 1) = fun q ↦ 2 * q 1 + q 0 * q 1 := rfl
      have hfd : HasFDerivAt (fun q : Fin 2 → ℝ ↦ 2 * q 1 + q 0 * q 1)
          ((2 : ℝ) • pr1 + (p 0 • pr1 + p 1 • pr0)) p :=
        ((pr1.hasFDerivAt (x := p)).const_mul (2 : ℝ)).add
          ((pr0.hasFDerivAt (x := p)).mul (pr1.hasFDerivAt (x := p)))
      rw [hfun, hfd.fderiv]; simp [pr0, pr1]
    rw [stackedHessianMap_apply, coordHessian_apply]; simp_rw [hgrad1]
    change fderiv ℝ pr1 p₀ (Pi.single 1 1) = 1
    rw [pr1.hasFDerivAt.fderiv]; simp [pr1]

end IntendedDomainWitness

end Papers.arxiv_2205_02329
