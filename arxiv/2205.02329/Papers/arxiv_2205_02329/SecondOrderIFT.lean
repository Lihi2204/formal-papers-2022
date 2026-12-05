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

public import PaperLib.Analysis.Calculus.AdjointSensitivity.SecondOrder
public import Papers.arxiv_2205_02329.StackedCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# First- and Second-Order Implicit Function Theorem for Bilevel Sensitivity

This module formalizes Section 3 (Method) and Appendix A (Proof of Theorem 2) of
Dyro–Schmerling–Aréchiga–Pavone (`arXiv:2205.02329`):

1. **Total first and second derivatives of the upper objective** (Section 3.1, Eqs. (2)–(3)):
   - `totalGrad_upper`:
     $\mathtt{D}_p f_U(z^\star(p), p) = D_p f_U + (D_{z^\star} f_U)(D_p z^\star)$.
   - `totalHessian_upper`: full second-order chain rule
     $$\mathtt{H}_p f_U(z^\star(p), p) = H_p f_U + (D_{p z} f_U)(D_p z^\star)
       + (D_p z^\star)^\top (D_{z p} f_U) + (D_p z^\star)^\top (H_z f_U)(D_p z^\star)
       + ((D_z f_U) \otimes I) H_p z^\star$$
     and its cross-term-free specialization `totalHessian_upper_of_hessUX_eq_zero` matching Eq. (3)
     when $D_{z p} f_U = 0$ (e.g., separated $f_U(z, p) = g(z) + h(p)$ or parameter-independent
     $f_U$).
   - `totalHessian_upper_cross_term_counterexample`: explicit $C^\infty$ bilinear counterexample
     $f_U(z, p) = z p$ with $z^\star(p) = p$ showing that Eq. (3) omits the cross-partial terms
     $(D_{p z} f_U)(D_p z^\star) + (D_p z^\star)^\top (D_{z p} f_U)$ when $f_U$ couples $z$ and $p$.
2. **First-Order Implicit Function Theorem** (Section 3.2, Theorem 1):
   - `firstOrder_ift_eq`:
     $D_p z^\star(p) = -(D_{z^\star} k(z^\star(p), p))^{-1} D_p k(z^\star(p), p)$
     from $k(z^\star(p), p) = 0$ and invertibility of $D_{z^\star} k$, plus local existence and
     $C^n$ smoothness (`exists_implicit_solution_contDiffOn`) via `AdjointSensitivity`.
3. **Second-Order Implicit Function Theorem** (Section 3.3, Theorem 2 & Appendix A):
   - `secondOrder_ift_linear_eq` (Appendix A, Eq. (14)):
     $$H_p k + (D_{p z} k)(D_p z^\star) + (I \otimes (D_p z^\star)^\top)(D_{z p} k)
       + (I \otimes (D_p z^\star)^\top)(H_z k)(D_p z^\star)
       + ((D_z k) \otimes I)(H_p z^\star) = 0.$$
   - `secondOrder_ift_eq` (Theorem 2, Eq. (7)): solving Eq. (14) via $(D_z k \otimes I)^{-1} =
     (D_z k)^{-1} \otimes I$ yields the explicit IFT Hessian formula.
   - `secondOrder_ift_exists`: combining local $C^2$ implicit function existence with Eq. (7).
   - `totalHessian_upper_via_sensitivity_vector`: substituting Eq. (7) into the upper Hessian
     using the cached sensitivity row vector $v^\top = D_z f_U (D_z k)^{-1}$ (Section 4.1).

## Main declarations

- `Papers.arxiv_2205_02329.totalGrad_upper`, `Papers.arxiv_2205_02329.rowGrad_upper`
- `Papers.arxiv_2205_02329.totalHessian_upper`,
  `Papers.arxiv_2205_02329.totalHessian_upper_of_hessUX_eq_zero`
- `Papers.arxiv_2205_02329.totalHessian_upper_cross_term_counterexample`
- `Papers.arxiv_2205_02329.firstOrder_ift_linear_eq`,
  `Papers.arxiv_2205_02329.firstOrder_ift_eq`
- `Papers.arxiv_2205_02329.exists_implicit_solution_contDiffOn`
- `Papers.arxiv_2205_02329.secondOrder_ift_linear_eq`,
  `Papers.arxiv_2205_02329.secondOrder_ift_eq`
- `Papers.arxiv_2205_02329.secondOrder_ift_exists`
- `Papers.arxiv_2205_02329.totalHessian_upper_via_sensitivity_vector`

## Source correspondence

Corresponds to `sections/method.tex` (Section 3.1 Eqs. (2)–(3),
Section 3.2 Theorem 1, Section 3.3 Theorem 2 Eq. (7)), `sections/analysis.tex` (Section 4.1
Eq. (8)), and `sections/appendix.tex` (Appendix A, Theorem 2 proof).

## Source notes

See `Papers/arxiv_2205_02329/README.md` (`## Formalization Notes`) for the omitted mixed-partial
cross terms `(D_{p z} f_U)(D_p z^\star) + (D_p z^\star)^T (D_{z p} f_U)` in Eq. (3) (Section 3.1,
`sections/method.tex:12-14`, repeated in `sections/analysis.tex:11-12` and
`sections/appendix.tex:238-239`), verified by
`Papers.arxiv_2205_02329.totalHessian_upper_cross_term_counterexample`.
-/

public section

namespace Papers.arxiv_2205_02329

open AdjointSensitivity Filter Topology
open scoped Matrix Kronecker ContDiff

/-! ### 1. First- and Second-Order Chain Rules for the Upper Objective (Section 3.1) -/

section UpperObjectiveChainRule

variable {ZIdx PIdx : Type*}

/-- **Section 3.1, Eq. (2) (column form)**: Total gradient of the reduced upper objective
`p ↦ fU (zStar p) p` at `p`:
`∇_p (fU(zStar(p), p)) = ∇_p fU + (D_p zStar)ᵀ (∇_z fU)`. -/
theorem totalGrad_upper [Fintype ZIdx] [Finite PIdx] [DecidableEq ZIdx] [DecidableEq PIdx]
    {fU : (ZIdx → ℝ) → (PIdx → ℝ) → ℝ} {zStar : (PIdx → ℝ) → (ZIdx → ℝ)}
    {p : PIdx → ℝ}
    (hfU : DifferentiableAt ℝ (Function.uncurry fU) (zStar p, p))
    (hz : DifferentiableAt ℝ zStar p) :
    coordGrad (fun p' ↦ fU (zStar p') p') p =
      partialGradU fU (zStar p) p +
        (coordJacobian zStar p)ᵀ *ᵥ partialGradX fU (zStar p) p := by
  cases nonempty_fintype PIdx
  have h := coordGrad_comp_stateMap hfU hz
  simpa [add_comm] using h

/-- **Section 3.1, Eq. (2) (row-vector form)**:
`D_p (fU(zStar(p), p)) = D_p fU + (D_z fU) (D_p zStar)` as `1 × dim(p)` row matrices. -/
theorem rowGrad_upper [Fintype ZIdx] [Finite PIdx] [DecidableEq ZIdx] [DecidableEq PIdx]
    {fU : (ZIdx → ℝ) → (PIdx → ℝ) → ℝ} {zStar : (PIdx → ℝ) → (ZIdx → ℝ)}
    {p : PIdx → ℝ}
    (hfU : DifferentiableAt ℝ (Function.uncurry fU) (zStar p, p))
    (hz : DifferentiableAt ℝ zStar p) :
    Matrix.replicateRow Unit (coordGrad (fun p' ↦ fU (zStar p') p') p) =
      Matrix.replicateRow Unit (partialGradU fU (zStar p) p) +
        Matrix.replicateRow Unit (partialGradX fU (zStar p) p) * coordJacobian zStar p := by
  ext ⟨⟩ j
  rw [Matrix.add_apply, Matrix.replicateRow_apply, Matrix.replicateRow_apply, Matrix.mul_apply,
    totalGrad_upper hfU hz, Pi.add_apply, Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.transpose_apply, mul_comm]

/-- Helper: total derivative of `p' ↦ g (zStar p') p'` for a `C^1` scalar function `g` at `p`
along coordinate direction `l`. -/
private lemma fderiv_comp_pair_single [Fintype ZIdx] [Finite PIdx]
    [DecidableEq ZIdx] [DecidableEq PIdx]
    {g : (ZIdx → ℝ) → (PIdx → ℝ) → ℝ}
    {zStar : (PIdx → ℝ) → (ZIdx → ℝ)} {p : PIdx → ℝ}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (zStar p, p))
    (hz : DifferentiableAt ℝ zStar p) (l : PIdx) :
    fderiv ℝ (fun p' ↦ g (zStar p') p') p (Pi.single l 1) =
      partialGradU g (zStar p) p l +
        ∑ i : ZIdx, partialGradX g (zStar p) p i * coordJacobian zStar p i l := by
  have h := congrFun (totalGrad_upper hg hz) l
  rw [coordGrad_apply, Pi.add_apply, Matrix.mulVec, dotProduct] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.transpose_apply, mul_comm]

/-- Helper: entrywise differentiability of `q ↦ partialGradX fU q.1 q.2 i` for `C^2` `fU`. -/
private lemma hasFDerivAt_partialGradX_uncurry [Fintype ZIdx] [Fintype PIdx] [DecidableEq ZIdx]
    {fU : (ZIdx → ℝ) → (PIdx → ℝ) → ℝ} {z : ZIdx → ℝ} {p : PIdx → ℝ}
    (hfU : ContDiffAt ℝ 2 (Function.uncurry fU) (z, p)) (i : ZIdx) :
    DifferentiableAt ℝ (Function.uncurry fun z' p' ↦ partialGradX fU z' p' i) (z, p) := by
  have hev : ∀ᶠ q : (ZIdx → ℝ) × (PIdx → ℝ) in 𝓝 (z, p),
      partialGradX fU q.1 q.2 i = fderiv ℝ (Function.uncurry fU) q (Pi.single i 1, 0) := by
    have hdiff : ∀ᶠ q : (ZIdx → ℝ) × (PIdx → ℝ) in 𝓝 (z, p),
        DifferentiableAt ℝ (Function.uncurry fU) q :=
      ((hfU.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun q hq ↦
        hq.differentiableAt one_ne_zero
    filter_upwards [hdiff] with q hq
    have hx : HasFDerivAt (fun z' ↦ fU z' q.2)
        ((fderiv ℝ (Function.uncurry fU) q).comp (.inl ℝ (ZIdx → ℝ) (PIdx → ℝ))) q.1 :=
      HasFDerivAt.comp (g := Function.uncurry fU) (f := fun z' ↦ (z', q.2)) q.1 hq.hasFDerivAt
        ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))
    rw [partialGradX_apply, hx.fderiv]
    rfl
  have hdf : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry fU)) (z, p) :=
    (hfU.fderiv_right (le_rfl : (1 + 1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
  let ev : (((ZIdx → ℝ) × (PIdx → ℝ)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1, 0)
  have hfd := (ev.hasFDerivAt.comp (z, p) hdf.hasFDerivAt).congr_of_eventuallyEq hev
  exact hfd.differentiableAt

private lemma hasFDerivAt_partialGradU_uncurry [Fintype ZIdx] [Fintype PIdx] [DecidableEq PIdx]
    {fU : (ZIdx → ℝ) → (PIdx → ℝ) → ℝ} {z : ZIdx → ℝ} {p : PIdx → ℝ}
    (hfU : ContDiffAt ℝ 2 (Function.uncurry fU) (z, p)) (j : PIdx) :
    DifferentiableAt ℝ (Function.uncurry fun z' p' ↦ partialGradU fU z' p' j) (z, p) := by
  have hev : ∀ᶠ q : (ZIdx → ℝ) × (PIdx → ℝ) in 𝓝 (z, p),
      partialGradU fU q.1 q.2 j = fderiv ℝ (Function.uncurry fU) q (0, Pi.single j 1) := by
    have hdiff : ∀ᶠ q : (ZIdx → ℝ) × (PIdx → ℝ) in 𝓝 (z, p),
        DifferentiableAt ℝ (Function.uncurry fU) q :=
      ((hfU.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun q hq ↦
        hq.differentiableAt one_ne_zero
    filter_upwards [hdiff] with q hq
    have hu : HasFDerivAt (fun p' ↦ fU q.1 p')
        ((fderiv ℝ (Function.uncurry fU) q).comp (.inr ℝ (ZIdx → ℝ) (PIdx → ℝ))) q.2 :=
      HasFDerivAt.comp (g := Function.uncurry fU) (f := fun p' ↦ (q.1, p')) q.2 hq.hasFDerivAt
        ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))
    rw [partialGradU_apply, hu.fderiv]
    rfl
  have hdf : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry fU)) (z, p) :=
    (hfU.fderiv_right (le_rfl : (1 + 1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
  let ev : (((ZIdx → ℝ) × (PIdx → ℝ)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (0, Pi.single j 1)
  have hfd := (ev.hasFDerivAt.comp (z, p) hdf.hasFDerivAt).congr_of_eventuallyEq hev
  exact hfd.differentiableAt

private lemma differentiableAt_coordJacobian_entry [Fintype ZIdx] [Fintype PIdx] [DecidableEq PIdx]
    {zStar : (PIdx → ℝ) → (ZIdx → ℝ)} {p : PIdx → ℝ}
    (hz : ContDiffAt ℝ 2 zStar p) (i : ZIdx) (j : PIdx) :
    DifferentiableAt ℝ (fun p' ↦ coordJacobian zStar p' i j) p := by
  let pr : (ZIdx → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hi : ContDiffAt ℝ 2 (fun p' ↦ zStar p' i) p :=
    pr.contDiff.contDiffAt.comp p hz
  have hdf : DifferentiableAt ℝ (fderiv ℝ (fun p' ↦ zStar p' i)) p :=
    (hi.fderiv_right (le_rfl : (1 + 1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).differentiableAt.comp p hdf

/-- **Exact second-order total Hessian of the upper objective** (repaired Section 3.1, Eq. (3)):
for a $C^2$ upper objective `fU(z, p)` and $C^2$ implicit solution map `zStar(p)`,
$$\mathtt{H}_p f_U(z^\star(p), p) = H_p f_U + (D_{p z} f_U)(D_p z^\star)
  + (D_p z^\star)^\top (D_{z p} f_U) + (D_p z^\star)^\top (H_z f_U)(D_p z^\star)
  + \sum_i (\partial_{z_i} f_U) H_p (z^\star_i).$$
The last term equals the Kronecker contraction `((D_z f_U) ⊗ₖ I) * H_p zStar` entrywise via
`row_kronecker_one_mul_apply_eq_sum`. -/
theorem totalHessian_upper [Fintype ZIdx] [Fintype PIdx] [DecidableEq ZIdx] [DecidableEq PIdx]
    {fU : (ZIdx → ℝ) → (PIdx → ℝ) → ℝ}
    {zStar : (PIdx → ℝ) → (ZIdx → ℝ)} {p : PIdx → ℝ}
    (hfU : ContDiffAt ℝ 2 (Function.uncurry fU) (zStar p, p))
    (hz : ContDiffAt ℝ 2 zStar p) :
    coordHessian (fun p' ↦ fU (zStar p') p') p =
      hessUU fU (zStar p) p +
        hessUX fU (zStar p) p * coordJacobian zStar p +
        (coordJacobian zStar p)ᵀ * hessXU fU (zStar p) p +
        (coordJacobian zStar p)ᵀ * hessXX fU (zStar p) p * coordJacobian zStar p +
        Matrix.of fun j l ↦
          ((Matrix.replicateRow Unit (partialGradX fU (zStar p) p) ⊗ₖ
              (1 : Matrix PIdx PIdx ℝ)) *
            stackedHessianMap zStar p) ((), j) l := by
  have hpair_cont : ContinuousAt (fun p' ↦ (zStar p', p')) p :=
    hz.continuousAt.prodMk continuousAt_id
  have hev_fU : ∀ᶠ p' in 𝓝 p, DifferentiableAt ℝ (Function.uncurry fU) (zStar p', p') :=
    hpair_cont.eventually
      (((hfU.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun q hq ↦
        hq.differentiableAt one_ne_zero)
  have hev_z : ∀ᶠ p' in 𝓝 p, DifferentiableAt ℝ zStar p' :=
    ((hz.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun p' hp' ↦
      hp'.differentiableAt one_ne_zero
  have hev_grad : ∀ j : PIdx,
      (fun p' ↦ coordGrad (fun q ↦ fU (zStar q) q) p' j) =ᶠ[𝓝 p]
      (fun p' ↦ partialGradU fU (zStar p') p' j +
        ∑ i : ZIdx, partialGradX fU (zStar p') p' i * coordJacobian zStar p' i j) := by
    intro j
    filter_upwards [hev_fU, hev_z] with p' hfU' hz'
    have h := congrFun (totalGrad_upper hfU' hz') j
    rw [Pi.add_apply, Matrix.mulVec, dotProduct] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.transpose_apply, mul_comm]
  have hz_diff : DifferentiableAt ℝ zStar p := hz.differentiableAt (by norm_num)
  have hpair_diff : DifferentiableAt ℝ (fun p' ↦ (zStar p', p')) p :=
    hz_diff.prodMk differentiableAt_id
  ext j l
  rw [coordHessian_apply, (hev_grad j).fderiv_eq]
  have hdU : DifferentiableAt ℝ (fun p' ↦ partialGradU fU (zStar p') p' j) p :=
    DifferentiableAt.comp (f := fun p' ↦ (zStar p', p')) p
      (hasFDerivAt_partialGradU_uncurry hfU j) hpair_diff
  have hdX : ∀ i : ZIdx, DifferentiableAt ℝ (fun p' ↦ partialGradX fU (zStar p') p' i) p :=
    fun i ↦ DifferentiableAt.comp (f := fun p' ↦ (zStar p', p')) p
      (hasFDerivAt_partialGradX_uncurry hfU i) hpair_diff
  have hdJ : ∀ i : ZIdx, DifferentiableAt ℝ (fun p' ↦ coordJacobian zStar p' i j) p :=
    fun i ↦ differentiableAt_coordJacobian_entry hz i j
  have hdSum : DifferentiableAt ℝ
      (fun p' ↦ ∑ i : ZIdx, partialGradX fU (zStar p') p' i * coordJacobian zStar p' i j) p :=
    DifferentiableAt.fun_sum fun i _ ↦ (hdX i).mul (hdJ i)
  rw [fderiv_fun_add hdU hdSum, add_apply]
  have hterm1 : fderiv ℝ (fun p' ↦ partialGradU fU (zStar p') p' j) p (Pi.single l 1) =
      hessUU fU (zStar p) p j l +
        (hessUX fU (zStar p) p * coordJacobian zStar p) j l := by
    have h := fderiv_comp_pair_single (hasFDerivAt_partialGradU_uncurry hfU j) hz_diff l
    rw [h, Matrix.mul_apply]
    rfl
  have hterm2 :
      fderiv ℝ (fun p' ↦ ∑ i : ZIdx, partialGradX fU (zStar p') p' i *
        coordJacobian zStar p' i j) p (Pi.single l 1) =
      ((coordJacobian zStar p)ᵀ * hessXU fU (zStar p) p) j l +
        ((coordJacobian zStar p)ᵀ * hessXX fU (zStar p) p * coordJacobian zStar p) j l +
        ((Matrix.replicateRow Unit (partialGradX fU (zStar p) p) ⊗ₖ
            (1 : Matrix PIdx PIdx ℝ)) *
          stackedHessianMap zStar p) ((), j) l := by
    have hfd_sum : fderiv ℝ
        (fun p' ↦ ∑ i : ZIdx, partialGradX fU (zStar p') p' i * coordJacobian zStar p' i j) p =
        ∑ i : ZIdx, fderiv ℝ (fun p' ↦ partialGradX fU (zStar p') p' i *
          coordJacobian zStar p' i j) p :=
      fderiv_fun_sum fun i _ ↦ (hdX i).mul (hdJ i)
    rw [hfd_sum, sum_apply]
    have hsplit : ∀ i : ZIdx,
        fderiv ℝ (fun p' ↦ partialGradX fU (zStar p') p' i * coordJacobian zStar p' i j) p
          (Pi.single l 1) =
        coordJacobian zStar p i j * hessXU fU (zStar p) p i l +
        coordJacobian zStar p i j * (∑ r : ZIdx, hessXX fU (zStar p) p i r *
          coordJacobian zStar p r l) +
        partialGradX fU (zStar p) p i * coordHessian (fun p' ↦ zStar p' i) p j l := by
      intro i
      rw [fderiv_fun_mul (hdX i) (hdJ i), add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul]
      have hdx_i := fderiv_comp_pair_single (hasFDerivAt_partialGradX_uncurry hfU i) hz_diff l
      have hdj_i : fderiv ℝ (fun p' ↦ coordJacobian zStar p' i j) p (Pi.single l 1) =
          coordHessian (fun p' ↦ zStar p' i) p j l := rfl
      rw [hdx_i, hdj_i]
      change partialGradX fU (zStar p) p i * coordHessian (fun p' ↦ zStar p' i) p j l +
          coordJacobian zStar p i j *
            (hessXU fU (zStar p) p i l +
              ∑ r : ZIdx, hessXX fU (zStar p) p i r * coordJacobian zStar p r l) = _
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [row_kronecker_one_mul_apply_eq_sum]
    congr 1
    · congr 1
      trans ∑ i : ZIdx, ∑ r : ZIdx,
          coordJacobian zStar p i j * (hessXX fU (zStar p) p i r * coordJacobian zStar p r l)
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      · rw [Finset.sum_comm, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.transpose_apply]
        ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.replicateRow_apply, stackedHessianMap_apply]
  rw [hterm1, hterm2]
  simp only [Matrix.add_apply, Matrix.of_apply]
  ring

/-- **Section 3.1, Eq. (3) (exact under vanishing cross-partials)**: when the mixed second-order
partial Hessian `hessUX fU (zStar p) p = 0` (for example, when `fU(z, p) = g(z) + h(p)` or `fU`
does not depend explicitly on `p`), the total Hessian simplifies to Eq. (3):
`H_p f_U + (D_p zStar)ᵀ (H_z f_U) (D_p zStar) + ((D_z f_U) ⊗ I) H_p zStar`. -/
theorem totalHessian_upper_of_hessUX_eq_zero [Fintype ZIdx] [Fintype PIdx]
    [DecidableEq ZIdx] [DecidableEq PIdx]
    {fU : (ZIdx → ℝ) → (PIdx → ℝ) → ℝ}
    {zStar : (PIdx → ℝ) → (ZIdx → ℝ)} {p : PIdx → ℝ}
    (hfU : ContDiffAt ℝ 2 (Function.uncurry fU) (zStar p, p))
    (hz : ContDiffAt ℝ 2 zStar p)
    (hcross : hessUX fU (zStar p) p = 0) :
    coordHessian (fun p' ↦ fU (zStar p') p') p =
      hessUU fU (zStar p) p +
        (coordJacobian zStar p)ᵀ * hessXX fU (zStar p) p * coordJacobian zStar p +
        Matrix.of fun j l ↦
          ((Matrix.replicateRow Unit (partialGradX fU (zStar p) p) ⊗ₖ
              (1 : Matrix PIdx PIdx ℝ)) *
            stackedHessianMap zStar p) ((), j) l := by
  have hXU : hessXU fU (zStar p) p = 0 := by
    have htr := transpose_hessXU hfU
    rw [← Matrix.transpose_transpose (hessXU fU (zStar p) p), htr, hcross, Matrix.transpose_zero]
  rw [totalHessian_upper hfU hz, hcross, hXU, Matrix.zero_mul, Matrix.mul_zero, add_zero, add_zero]

/-- **Errata witness for Eq. (3) (`sections/method.tex:12-14`)**: for the smooth $C^\infty$
coupled upper objective `fU(z, p) = z₀ * p₀` on `ℝ × ℝ` and affine optimal solution
`zStar(p) = p` (which is the unique unconstrained minimizer of the strictly convex quadratic
`fL(z, p) = 1/2 * (z₀ - p₀)^2`), the true total Hessian of `p ↦ fU(zStar(p), p) = p₀^2` is `2`,
whereas Eq. (3) `H_p f_U + (D_p zStar)ᵀ (H_z f_U) (D_p zStar) + ((D_z f_U) ⊗ I) H_p zStar`
evaluates to `0 ≠ 2` because the mixed-partial terms `(D_{p z} f_U)(D_p zStar) +
(D_p zStar)ᵀ (D_{z p} f_U) = 1 + 1 = 2` are omitted. -/
theorem totalHessian_upper_cross_term_counterexample :
    let fU : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun z p ↦ z 0 * p 0
    let fL : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun z p ↦ (1 / 2 : ℝ) * (z 0 - p 0) ^ 2
    let zStar : (Fin 1 → ℝ) → (Fin 1 → ℝ) := id
    let p₀ : Fin 1 → ℝ := fun _ ↦ 0
    (∀ p z, z ≠ zStar p → fL (zStar p) p < fL z p) ∧
    ContDiff ℝ 2 (Function.uncurry fU) ∧
    ContDiff ℝ 2 zStar ∧
    coordHessian (fun p' ↦ fU (zStar p') p') p₀ 0 0 = 2 ∧
    (hessUU fU (zStar p₀) p₀ +
      (coordJacobian zStar p₀)ᵀ * hessXX fU (zStar p₀) p₀ * coordJacobian zStar p₀ +
      Matrix.of fun j l ↦
        ((Matrix.replicateRow Unit (partialGradX fU (zStar p₀) p₀) ⊗ₖ
            (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
          stackedHessianMap zStar p₀) ((), j) l) 0 0 = 0 := by
  intro fU fL zStar p₀
  let pr0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  have hmin : ∀ p z, z ≠ zStar p → fL (zStar p) p < fL z p := by
    intro p z hne
    have h0 : z 0 ≠ p 0 := by
      intro h
      apply hne
      ext i
      fin_cases i
      exact h
    have hpos : 0 < (z 0 - p 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h0)
    simp only [fL, zStar, id_eq, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    positivity
  have hfU : ContDiff ℝ 2 (Function.uncurry fU) := by
    have h1 : ContDiff ℝ 2 (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ q.1 0) :=
      pr0.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ 2 (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ q.2 0) :=
      pr0.contDiff.comp contDiff_snd
    exact h1.mul h2
  have hz : ContDiff ℝ 2 zStar := contDiff_id
  refine ⟨hmin, hfU, hz, ?_, ?_⟩
  · have hgrad : ∀ p' : Fin 1 → ℝ,
        coordGrad (fun q ↦ fU (zStar q) q) p' 0 = 2 * p' 0 := by
      intro p'
      have hfd : HasFDerivAt (fun q : Fin 1 → ℝ ↦ q 0 * q 0)
          ((p' 0) • pr0 + (p' 0) • pr0) p' := by
        exact (pr0.hasFDerivAt.mul pr0.hasFDerivAt :
          HasFDerivAt (fun q : Fin 1 → ℝ ↦ pr0 q * pr0 q) (pr0 p' • pr0 + pr0 p' • pr0) p')
      rw [coordGrad_apply]
      change fderiv ℝ (fun q : Fin 1 → ℝ ↦ q 0 * q 0) p' (Pi.single 0 1) = 2 * p' 0
      rw [hfd.fderiv]
      simp [pr0, two_mul]
    rw [coordHessian_apply]
    simp_rw [hgrad]
    have hfd2 : HasFDerivAt (fun p' : Fin 1 → ℝ ↦ (2 : ℝ) * p' 0) ((2 : ℝ) • pr0) p₀ :=
      pr0.hasFDerivAt.const_mul (2 : ℝ)
    rw [hfd2.fderiv]
    change (2 : ℝ) * pr0 (Pi.single 0 1) = 2
    simp [pr0]
  · have hgradU : ∀ p' : Fin 1 → ℝ, partialGradU fU (zStar p₀) p' 0 = 0 := by
      intro p'
      rw [partialGradU_apply]
      have hzero : (fun q : Fin 1 → ℝ ↦ fU (zStar p₀) q) = fun _ ↦ (0 : ℝ) := by
        funext q; simp [fU, zStar, p₀]
      rw [hzero]
      simp
    have hgradX : ∀ z' : Fin 1 → ℝ, partialGradX fU z' p₀ 0 = 0 := by
      intro z'
      rw [partialGradX_apply]
      have hzero : (fun q : Fin 1 → ℝ ↦ fU q p₀) = fun _ ↦ (0 : ℝ) := by
        funext q; simp [fU, p₀]
      rw [hzero]
      simp
    have hUU : hessUU fU (zStar p₀) p₀ 0 0 = 0 := by
      rw [hessUU_apply]
      simp_rw [hgradU]
      simp
    have hXX : hessXX fU (zStar p₀) p₀ 0 0 = 0 := by
      rw [hessXX_apply]
      simp_rw [hgradX]
      simp
    have hHz : stackedHessianMap zStar p₀ (0, 0) 0 = 0 := by
      rw [stackedHessianMap_apply, coordHessian_apply]
      have hconst : ∀ p' : Fin 1 → ℝ, coordGrad (fun q : Fin 1 → ℝ ↦ zStar q 0) p' 0 = 1 := by
        intro p'
        rw [coordGrad_apply]
        change fderiv ℝ pr0 p' (Pi.single 0 1) = 1
        rw [pr0.hasFDerivAt.fderiv]
        simp [pr0]
      simp_rw [hconst]
      simp
    have hXX0 : hessXX fU (zStar p₀) p₀ = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      exact hXX
    rw [hXX0, Matrix.mul_zero, Matrix.zero_mul]
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.zero_apply,
      row_kronecker_one_mul_apply_eq_sum, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hUU, hHz, mul_zero, zero_add]

end UpperObjectiveChainRule

/-! ### 2. First-Order Implicit Function Theorem (Section 3.2, Theorem 1) -/

section FirstOrderIFT

variable {ZIdx PIdx : Type*}

/-- **Section 3.2, Eq. (4) (linearized form)**: differentiating `k(zStar(p), p) = 0` at `p`
yields `D_p k(zStar(p), p) + D_z k(zStar(p), p) * D_p zStar(p) = 0`. -/
theorem firstOrder_ift_linear_eq [Fintype ZIdx] [Finite PIdx] [DecidableEq ZIdx] [DecidableEq PIdx]
    {k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)}
    {zStar : (PIdx → ℝ) → (ZIdx → ℝ)} {p : PIdx → ℝ}
    (hk : DifferentiableAt ℝ (Function.uncurry k) (zStar p, p))
    (hz : DifferentiableAt ℝ zStar p)
    (hzero : ∀ᶠ p' in 𝓝 p, k (zStar p') p' = 0) :
    partialJacU k (zStar p) p + partialJacX k (zStar p) p * coordJacobian zStar p = 0 := by
  cases nonempty_fintype PIdx
  have hcomp := coordJacobian_comp_stateMap hk hz
  have h0 : coordJacobian (fun p' ↦ k (zStar p') p') p = 0 := by
    rw [coordJacobian_congr hzero]
    ext i j
    simp [coordJacobian_apply]
  rw [h0] at hcomp
  exact hcomp.symm

/-- **Section 3.2, Theorem 1 (Implicit Function Theorem)**: if `k(zStar(p'), p') = 0` near `p`,
`k` and `zStar` are differentiable at `(zStar p, p)` and `p`, and `D_z k(zStar p, p)` is
invertible, then `D_p zStar(p) = -(D_z k(zStar p, p))⁻¹ * D_p k(zStar p, p)`. -/
theorem firstOrder_ift_eq [Fintype ZIdx] [Finite PIdx] [DecidableEq ZIdx] [DecidableEq PIdx]
    {k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)}
    {zStar : (PIdx → ℝ) → (ZIdx → ℝ)} {p : PIdx → ℝ}
    (hk : DifferentiableAt ℝ (Function.uncurry k) (zStar p, p))
    (hz : DifferentiableAt ℝ zStar p)
    (hzero : ∀ᶠ p' in 𝓝 p, k (zStar p') p' = 0)
    (hdet : IsUnit (partialJacX k (zStar p) p).det) :
    coordJacobian zStar p =
      -(partialJacX k (zStar p) p)⁻¹ * partialJacU k (zStar p) p := by
  have hlin := firstOrder_ift_linear_eq hk hz hzero
  have h1 : partialJacX k (zStar p) p * coordJacobian zStar p = -partialJacU k (zStar p) p :=
    eq_neg_of_add_eq_zero_right hlin
  calc coordJacobian zStar p
      = (partialJacX k (zStar p) p)⁻¹ * (partialJacX k (zStar p) p * coordJacobian zStar p) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (partialJacX k (zStar p) p)⁻¹ * (-partialJacU k (zStar p) p) := by rw [h1]
    _ = -(partialJacX k (zStar p) p)⁻¹ * partialJacU k (zStar p) p := by
          rw [Matrix.mul_neg, Matrix.neg_mul]

/-- Local $C^n$ existence of the implicit map `zStar(p)` from `k(z₀, p₀) = 0` and
`IsUnit (partialJacX k z₀ p₀).det`, packaging `AdjointSensitivity.exists_implicitStateMap`. -/
theorem exists_implicit_solution_contDiffOn [Fintype ZIdx] [Fintype PIdx] [DecidableEq ZIdx]
    {k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)}
    {Ω : Set ((ZIdx → ℝ) × (PIdx → ℝ))} {z₀ : ZIdx → ℝ} {p₀ : PIdx → ℝ} {n : ℕ∞ω}
    (hk : ContDiffOn ℝ n (Function.uncurry k) Ω) (hΩ : IsOpen Ω) (hmem : (z₀, p₀) ∈ Ω)
    (hn : n ≠ 0) (hzero : k z₀ p₀ = 0) (hdet : IsUnit (partialJacX k z₀ p₀).det) :
    ∃ (U : Set (PIdx → ℝ)) (zStar : (PIdx → ℝ) → (ZIdx → ℝ)),
      IsOpen U ∧ p₀ ∈ U ∧ zStar p₀ = z₀ ∧ ContDiffOn ℝ n zStar U ∧
      ∀ p ∈ U, (zStar p, p) ∈ Ω ∧ k (zStar p) p = 0 := by
  have hJ : IsUnit (partialJacX k z₀ p₀) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  obtain ⟨W, V, zStar, hW, _hV, _hmemV, hVsub, hp₀W, hz₀, hCont, hsol, _huniq⟩ :=
    exists_implicitStateMap hΩ hk hn hmem hzero hJ
  exact ⟨W, zStar, hW, hp₀W, hz₀, hCont, fun p hp ↦ ⟨hVsub (hsol p hp).1, (hsol p hp).2.1⟩⟩

end FirstOrderIFT

/-! ### 3. Second-Order Implicit Function Theorem (Section 3.3, Theorem 2 & Appendix A) -/

section SecondOrderIFT

variable {ZIdx PIdx : Type*}

/-- Helper: entrywise differentiability of `q ↦ partialJacX k q.1 q.2 i r` for `C^2` map `k`. -/
private lemma differentiableAt_partialJacX_uncurry [Fintype ZIdx] [Fintype PIdx] [DecidableEq ZIdx]
    {k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)}
    {z : ZIdx → ℝ} {p : PIdx → ℝ}
    (hk : ContDiffAt ℝ 2 (Function.uncurry k) (z, p)) (i r : ZIdx) :
    DifferentiableAt ℝ (Function.uncurry fun z' p' ↦ partialJacX k z' p' i r) (z, p) := by
  let pr : (ZIdx → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hki : ContDiffAt ℝ 2 (Function.uncurry fun z' p' ↦ k z' p' i) (z, p) :=
    pr.contDiff.contDiffAt.comp (z, p) hk
  exact hasFDerivAt_partialGradX_uncurry hki r

/-- Helper: entrywise differentiability of `q ↦ partialJacU k q.1 q.2 i j` for `C^2` map `k`. -/
private lemma differentiableAt_partialJacU_uncurry [Fintype ZIdx] [Fintype PIdx] [DecidableEq PIdx]
    {k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)}
    {z : ZIdx → ℝ} {p : PIdx → ℝ}
    (hk : ContDiffAt ℝ 2 (Function.uncurry k) (z, p)) (i : ZIdx) (j : PIdx) :
    DifferentiableAt ℝ (Function.uncurry fun z' p' ↦ partialJacU k z' p' i j) (z, p) := by
  let pr : (ZIdx → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hki : ContDiffAt ℝ 2 (Function.uncurry fun z' p' ↦ k z' p' i) (z, p) :=
    pr.contDiff.contDiffAt.comp (z, p) hk
  exact hasFDerivAt_partialGradU_uncurry hki j

/-- **Appendix A, Eq. (14)**: Differentiating the first-order implicit equation
`D_p k(zStar(p), p) + D_z k(zStar(p), p) * D_p zStar(p) = 0` in row-stacked coordinates gives
$$H_p k + (D_{p z} k)(D_p z^\star) + (I \otimes (D_p z^\star)^\top)(D_{z p} k)
  + (I \otimes (D_p z^\star)^\top)(H_z k)(D_p z^\star)
  + ((D_z k) \otimes I)(H_p z^\star) = 0.$$ -/
theorem secondOrder_ift_linear_eq [Fintype ZIdx] [Fintype PIdx]
    [DecidableEq ZIdx] [DecidableEq PIdx]
    {k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)}
    {zStar : (PIdx → ℝ) → (ZIdx → ℝ)} {p : PIdx → ℝ}
    (hk : ContDiffAt ℝ 2 (Function.uncurry k) (zStar p, p))
    (hz : ContDiffAt ℝ 2 zStar p)
    (hzero : ∀ᶠ p' in 𝓝 p, k (zStar p') p' = 0) :
    stackedHessianSnd k (zStar p) p +
      stackedMixedDerivSwap k (zStar p) p * coordJacobian zStar p +
      ((1 : Matrix ZIdx ZIdx ℝ) ⊗ₖ (coordJacobian zStar p)ᵀ) *
        stackedMixedDeriv k (zStar p) p +
      ((1 : Matrix ZIdx ZIdx ℝ) ⊗ₖ (coordJacobian zStar p)ᵀ) *
        stackedHessianFst k (zStar p) p * coordJacobian zStar p +
      (partialJacX k (zStar p) p ⊗ₖ (1 : Matrix PIdx PIdx ℝ)) *
        stackedHessianMap zStar p = 0 := by
  have hpair_cont : ContinuousAt (fun p' ↦ (zStar p', p')) p :=
    hz.continuousAt.prodMk continuousAt_id
  have hev_k : ∀ᶠ p' in 𝓝 p, DifferentiableAt ℝ (Function.uncurry k) (zStar p', p') :=
    hpair_cont.eventually
      (((hk.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun q hq ↦
        hq.differentiableAt one_ne_zero)
  have hev_z : ∀ᶠ p' in 𝓝 p, DifferentiableAt ℝ zStar p' :=
    ((hz.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun p' hp' ↦
      hp'.differentiableAt one_ne_zero
  have hev_lin :
      (fun p' ↦ partialJacU k (zStar p') p' +
        partialJacX k (zStar p') p' * coordJacobian zStar p') =ᶠ[𝓝 p]
      (fun _ ↦ (0 : Matrix ZIdx PIdx ℝ)) := by
    filter_upwards [hev_k, hev_z, hzero.eventually_nhds] with p' hk' hz' hz0'
    exact firstOrder_ift_linear_eq hk' hz' hz0'
  have hz_diff : DifferentiableAt ℝ zStar p := hz.differentiableAt (by norm_num)
  have hpair_diff : DifferentiableAt ℝ (fun p' ↦ (zStar p', p')) p :=
    hz_diff.prodMk differentiableAt_id
  have hdU : ∀ i j, DifferentiableAt ℝ (fun p' ↦ partialJacU k (zStar p') p' i j) p :=
    fun i j ↦ DifferentiableAt.comp (f := fun p' ↦ (zStar p', p')) p
      (differentiableAt_partialJacU_uncurry hk i j) hpair_diff
  have hdX : ∀ i r, DifferentiableAt ℝ (fun p' ↦ partialJacX k (zStar p') p' i r) p :=
    fun i r ↦ DifferentiableAt.comp (f := fun p' ↦ (zStar p', p')) p
      (differentiableAt_partialJacX_uncurry hk i r) hpair_diff
  have hdJ : ∀ r j, DifferentiableAt ℝ (fun p' ↦ coordJacobian zStar p' r j) p :=
    fun r j ↦ differentiableAt_coordJacobian_entry hz r j
  have hdProd : ∀ i j, DifferentiableAt ℝ
      (fun p' ↦ (partialJacX k (zStar p') p' * coordJacobian zStar p') i j) p := by
    intro i j
    have hfun : (fun p' ↦ (partialJacX k (zStar p') p' * coordJacobian zStar p') i j) =
        fun p' ↦ ∑ r : ZIdx, partialJacX k (zStar p') p' i r * coordJacobian zStar p' r j := by
      funext p'
      simp [Matrix.mul_apply]
    rw [hfun]
    exact DifferentiableAt.fun_sum fun r _ ↦ (hdX i r).mul (hdJ r j)
  have hSJ_zero : stackedJacobian
      (fun p' ↦ partialJacU k (zStar p') p' +
        partialJacX k (zStar p') p' * coordJacobian zStar p') p = 0 := by
    rw [stackedJacobian_congr hev_lin, stackedJacobian_const]
  rw [stackedJacobian_add hdU hdProd, stackedJacobian_mul hdX hdJ] at hSJ_zero
  -- Identify `stackedJacobian (fun p' ↦ partialJacU k (zStar p') p') p`
  have hSJ_U : stackedJacobian (fun p' ↦ partialJacU k (zStar p') p') p =
      stackedHessianSnd k (zStar p) p +
        stackedMixedDerivSwap k (zStar p) p * coordJacobian zStar p := by
    ext ⟨i, j⟩ l
    rw [stackedJacobian_apply, Matrix.add_apply, stackedHessianSnd_apply, Matrix.mul_apply]
    simp only [stackedMixedDerivSwap_apply]
    have h := fderiv_comp_pair_single (differentiableAt_partialJacU_uncurry hk i j) hz_diff l
    rw [h]
    rfl
  -- Identify `stackedJacobian (fun p' ↦ partialJacX k (zStar p') p') p`
  have hSJ_X : stackedJacobian (fun p' ↦ partialJacX k (zStar p') p') p =
      stackedMixedDeriv k (zStar p) p +
        stackedHessianFst k (zStar p) p * coordJacobian zStar p := by
    ext ⟨i, r⟩ l
    rw [stackedJacobian_apply, Matrix.add_apply, stackedMixedDeriv_apply, Matrix.mul_apply]
    simp only [stackedHessianFst_apply]
    have h := fderiv_comp_pair_single (differentiableAt_partialJacX_uncurry hk i r) hz_diff l
    rw [h]
    rfl
  rw [hSJ_U, hSJ_X, Matrix.mul_add, ← stackedHessianMap_eq_stackedJacobian] at hSJ_zero
  simpa only [add_assoc, Matrix.mul_assoc] using hSJ_zero

/-- **Section 3.3, Theorem 2 (Second-Order IFT, Eq. (7))**: if `k(zStar(p'), p') = 0` on a
neighborhood of `p`, `k` and `zStar` are $C^2$ at `(zStar p, p)` and `p`, and
`D_z k(zStar p, p)` is invertible, then the stacked Hessian `H_p zStar(p)` is given by
$$H_p z^\star = -\big[(D_{z^\star} k)^{-1} \otimes I\big] \Big[
  H_p k + (D_{p z^\star} k)(D_p z^\star)
  + \big(I \otimes (D_p z^\star)^\top\big)(D_{z^\star p} k)
  + \big(I \otimes (D_p z^\star)^\top\big)(H_{z^\star} k)(D_p z^\star) \Big].$$ -/
theorem secondOrder_ift_eq [Fintype ZIdx] [Fintype PIdx]
    [DecidableEq ZIdx] [DecidableEq PIdx]
    {k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)}
    {zStar : (PIdx → ℝ) → (ZIdx → ℝ)} {p : PIdx → ℝ}
    (hk : ContDiffAt ℝ 2 (Function.uncurry k) (zStar p, p))
    (hz : ContDiffAt ℝ 2 zStar p)
    (hzero : ∀ᶠ p' in 𝓝 p, k (zStar p') p' = 0)
    (hdet : IsUnit (partialJacX k (zStar p) p).det) :
    stackedHessianMap zStar p =
      -((partialJacX k (zStar p) p)⁻¹ ⊗ₖ (1 : Matrix PIdx PIdx ℝ)) *
        (stackedHessianSnd k (zStar p) p +
          stackedMixedDerivSwap k (zStar p) p * coordJacobian zStar p +
          ((1 : Matrix ZIdx ZIdx ℝ) ⊗ₖ (coordJacobian zStar p)ᵀ) *
            stackedMixedDeriv k (zStar p) p +
          ((1 : Matrix ZIdx ZIdx ℝ) ⊗ₖ (coordJacobian zStar p)ᵀ) *
            stackedHessianFst k (zStar p) p * coordJacobian zStar p) := by
  have hlin := secondOrder_ift_linear_eq hk hz hzero
  set A : Matrix ZIdx ZIdx ℝ := partialJacX k (zStar p) p
  set B : Matrix (ZIdx × PIdx) PIdx ℝ :=
    stackedHessianSnd k (zStar p) p +
      stackedMixedDerivSwap k (zStar p) p * coordJacobian zStar p +
      ((1 : Matrix ZIdx ZIdx ℝ) ⊗ₖ (coordJacobian zStar p)ᵀ) *
        stackedMixedDeriv k (zStar p) p +
      ((1 : Matrix ZIdx ZIdx ℝ) ⊗ₖ (coordJacobian zStar p)ᵀ) *
        stackedHessianFst k (zStar p) p * coordJacobian zStar p
  have hAB : (A ⊗ₖ (1 : Matrix PIdx PIdx ℝ)) * stackedHessianMap zStar p = -B :=
    eq_neg_of_add_eq_zero_right hlin
  calc stackedHessianMap zStar p
      = (A⁻¹ ⊗ₖ (1 : Matrix PIdx PIdx ℝ)) *
          ((A ⊗ₖ (1 : Matrix PIdx PIdx ℝ)) * stackedHessianMap zStar p) := by
          rw [← Matrix.mul_assoc, kronecker_one_inv_mul A hdet, Matrix.one_mul]
    _ = (A⁻¹ ⊗ₖ (1 : Matrix PIdx PIdx ℝ)) * (-B) := by rw [hAB]
    _ = -(A⁻¹ ⊗ₖ (1 : Matrix PIdx PIdx ℝ)) * B := by rw [Matrix.mul_neg, Matrix.neg_mul]

/-- **Existence + Second-Order IFT**: given a $C^2$ implicit equation `k(z₀, p₀) = 0` on an open
set `Ω` with invertible `D_z k(z₀, p₀)`, there exists a local $C^2$ solution `zStar` on an open
neighborhood `U` of `p₀` satisfying both the first-order IFT formula (Theorem 1) and the
second-order IFT Hessian formula (Theorem 2) at `p₀`. -/
theorem secondOrder_ift_exists [Fintype ZIdx] [Fintype PIdx]
    [DecidableEq ZIdx] [DecidableEq PIdx]
    {k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)}
    {Ω : Set ((ZIdx → ℝ) × (PIdx → ℝ))} {z₀ : ZIdx → ℝ} {p₀ : PIdx → ℝ}
    (hk : ContDiffOn ℝ 2 (Function.uncurry k) Ω) (hΩ : IsOpen Ω) (hmem : (z₀, p₀) ∈ Ω)
    (hzero : k z₀ p₀ = 0) (hdet : IsUnit (partialJacX k z₀ p₀).det) :
    ∃ (U : Set (PIdx → ℝ)) (zStar : (PIdx → ℝ) → (ZIdx → ℝ)),
      IsOpen U ∧ p₀ ∈ U ∧ zStar p₀ = z₀ ∧ ContDiffOn ℝ 2 zStar U ∧
      (∀ p ∈ U, (zStar p, p) ∈ Ω ∧ k (zStar p) p = 0) ∧
      coordJacobian zStar p₀ = -(partialJacX k z₀ p₀)⁻¹ * partialJacU k z₀ p₀ ∧
      stackedHessianMap zStar p₀ =
        -((partialJacX k z₀ p₀)⁻¹ ⊗ₖ (1 : Matrix PIdx PIdx ℝ)) *
          (stackedHessianSnd k z₀ p₀ +
            stackedMixedDerivSwap k z₀ p₀ * coordJacobian zStar p₀ +
            ((1 : Matrix ZIdx ZIdx ℝ) ⊗ₖ (coordJacobian zStar p₀)ᵀ) *
              stackedMixedDeriv k z₀ p₀ +
            ((1 : Matrix ZIdx ZIdx ℝ) ⊗ₖ (coordJacobian zStar p₀)ᵀ) *
              stackedHessianFst k z₀ p₀ * coordJacobian zStar p₀) := by
  obtain ⟨U, zStar, hU, hp₀, hz₀, hzCont, hsol⟩ :=
    exists_implicit_solution_contDiffOn hk hΩ hmem (by norm_num) hzero hdet
  have hkAt : ContDiffAt ℝ 2 (Function.uncurry k) (zStar p₀, p₀) := by
    rw [hz₀]
    exact hk.contDiffAt (hΩ.mem_nhds hmem)
  have hzAt : ContDiffAt ℝ 2 zStar p₀ := hzCont.contDiffAt (hU.mem_nhds hp₀)
  have hev0 : ∀ᶠ p' in 𝓝 p₀, k (zStar p') p' = 0 :=
    Filter.eventually_of_mem (hU.mem_nhds hp₀) fun p' hp' ↦ (hsol p' hp').2
  have hdet' : IsUnit (partialJacX k (zStar p₀) p₀).det := by rwa [hz₀]
  have h1 := firstOrder_ift_eq (hkAt.differentiableAt (by norm_num))
    (hzAt.differentiableAt (by norm_num)) hev0 hdet'
  have h2 := secondOrder_ift_eq hkAt hzAt hev0 hdet'
  rw [hz₀] at h1 h2
  exact ⟨U, zStar, hU, hp₀, hz₀, hzCont, hsol, h1, h2⟩

/-- **Section 4.1, Eq. (8) (Sensitivity-vector contraction in the total upper Hessian)**:
with `vᵀ = D_z f_U (D_z k)⁻¹ ∈ ℝ^{1 × dim(z)}`, the implicit-Hessian contribution
`((D_z f_U) ⊗ I) H_p zStar` factors as `-(vᵀ ⊗ I) B`, requiring only a single linear solve
for `vᵀ` rather than forming `(D_z k)⁻¹ ⊗ I`. -/
theorem totalHessian_upper_via_sensitivity_vector [Fintype ZIdx] [Fintype PIdx]
    [DecidableEq ZIdx] [DecidableEq PIdx]
    {fU : (ZIdx → ℝ) → (PIdx → ℝ) → ℝ}
    {k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)}
    {zStar : (PIdx → ℝ) → (ZIdx → ℝ)} {p : PIdx → ℝ}
    (hk : ContDiffAt ℝ 2 (Function.uncurry k) (zStar p, p))
    (hz : ContDiffAt ℝ 2 zStar p)
    (hzero : ∀ᶠ p' in 𝓝 p, k (zStar p') p' = 0)
    (hdet : IsUnit (partialJacX k (zStar p) p).det) :
    let vRow : Matrix Unit ZIdx ℝ :=
      Matrix.replicateRow Unit (partialGradX fU (zStar p) p) * (partialJacX k (zStar p) p)⁻¹
    let B : Matrix (ZIdx × PIdx) PIdx ℝ :=
      stackedHessianSnd k (zStar p) p +
        stackedMixedDerivSwap k (zStar p) p * coordJacobian zStar p +
        ((1 : Matrix ZIdx ZIdx ℝ) ⊗ₖ (coordJacobian zStar p)ᵀ) *
          stackedMixedDeriv k (zStar p) p +
        ((1 : Matrix ZIdx ZIdx ℝ) ⊗ₖ (coordJacobian zStar p)ᵀ) *
          stackedHessianFst k (zStar p) p * coordJacobian zStar p
    (Matrix.replicateRow Unit (partialGradX fU (zStar p) p) ⊗ₖ (1 : Matrix PIdx PIdx ℝ)) *
        stackedHessianMap zStar p =
      -(vRow ⊗ₖ (1 : Matrix PIdx PIdx ℝ)) * B := by
  intro vRow B
  rw [secondOrder_ift_eq hk hz hzero hdet]
  change (Matrix.replicateRow Unit (partialGradX fU (zStar p) p) ⊗ₖ (1 : Matrix PIdx PIdx ℝ)) *
      (-((partialJacX k (zStar p) p)⁻¹ ⊗ₖ (1 : Matrix PIdx PIdx ℝ)) * B) =
    -(vRow ⊗ₖ (1 : Matrix PIdx PIdx ℝ)) * B
  rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, sensitivity_kronecker_factorization,
    Matrix.neg_mul]

end SecondOrderIFT

end Papers.arxiv_2205_02329
