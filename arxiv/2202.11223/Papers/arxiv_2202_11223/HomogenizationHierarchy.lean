module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared C. Bronski, Lingyun Ding, Richard M.
   McLaughlin, "Correlation function of a random scalar field evolving with a rapidly
   fluctuating Gaussian process", arXiv:2202.11223v1, https://arxiv.org/abs/2202.11223. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11223.PeriodicHomogenization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Scale Homogenization Hierarchy, Cell Problem, and Effective Diffusivity

This module formalizes the two-scale differential chain rules, cell operator rigidity, cell
problem, and $O(\epsilon^0)$ effective diffusivity derivation of Section 6.1 (lines 491–551,
Equations (38)–(43)) of Jared C. Bronski, Lingyun Ding, and Richard M. McLaughlin, *"Correlation
function of a random scalar field evolving with a rapidly fluctuating Gaussian process"*
(`arXiv:2202.11223v1`), proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2202_11223.twoScaleEval`, `Papers.arxiv_2202_11223.partialDeriv_twoScale`,
  `Papers.arxiv_2202_11223.spatialGrad_twoScale`, `Papers.arxiv_2202_11223.laplacian_twoScale`,
  `Papers.arxiv_2202_11223.deriv_twoScale`, `Papers.arxiv_2202_11223.advectionOp_self_twoScale`:
  two-scale evaluation $\Phi(\mathbf{x}, \mathbf{x}/\epsilon, t, t/\epsilon^2)$ and exact two-scale
  differential chain rules (Equation (38)).
- `Papers.arxiv_2202_11223.homogCellOp`,
  `Papers.arxiv_2202_11223.spaceTimeCellAvg_homogCellOp_eq_zero`,
  `Papers.arxiv_2202_11223.homogCellOp_rigidity_periodic`,
  `Papers.arxiv_2202_11223.homogCellOp_rigidity_initial`: fast cell operator
  $\mathcal{L} = \partial_\tau - \Delta_{\mathbf{y}} -
  \mathrm{Pe}^2(\mathbf{v}\cdot\nabla_{\mathbf{y}})^2$, Fredholm solvability necessity, and energy
  rigidity showing $O(\epsilon^{-2})$ solutions are independent of $(\mathbf{y}, \tau)$.
- `Papers.arxiv_2202_11223.SolvesCellProblem`,
  `Papers.arxiv_2202_11223.spaceTimeCellAvg_eq_zero_of_solvesCellProblem_zero_init`,
  `Papers.arxiv_2202_11223.firstOrderCorrectorAnsatz`,
  `Papers.arxiv_2202_11223.homogCellOp_firstOrderCorrectorAnsatz`: the $O(\epsilon^{-1})$ cell
  problem (Equation (41)), zero-mean preservation, and verification of the first-order corrector
  $\Psi_1 = \boldsymbol{\theta}(\mathbf{y}, \tau) \cdot \nabla_{\mathbf{x}}\Psi_0 +
  C(\mathbf{x}, t)$.
- `Papers.arxiv_2202_11223.effectiveDiffusivityMatrix`,
  `Papers.arxiv_2202_11223.anisotropicDiffusionOp`, `Papers.arxiv_2202_11223.orderTwoRhs`,
  `Papers.arxiv_2202_11223.solvability_orderZero_iff_effectiveDiffusion`: effective diffusivity
  tensor $\Lambda_d$ (Equation (43)), anisotropic diffusion operator
  $\nabla_{\mathbf{x}} \cdot (\Lambda_d \nabla_{\mathbf{x}} \Psi_0)$, and equivalence between the
  $O(\epsilon^0)$ solvability condition and the effective diffusion equation.

## Source correspondence

- Section 6.1 (`MomentClosure.tex` lines 508–512, Equation (38)): `twoScaleEval`,
  `partialDeriv_twoScale`, `spatialGrad_twoScale`, `laplacian_twoScale`, `deriv_twoScale`,
  `advectionOp_self_twoScale`.
- Section 6.1 (`MomentClosure.tex` lines 513–535, Equations (39)–(41), ):
  `homogCellOp`, `spaceTimeCellAvg_homogCellOp_eq_zero`, `homogCellOp_rigidity_periodic`,
  `homogCellOp_rigidity_initial`, `SolvesCellProblem`,
  `spaceTimeCellAvg_eq_zero_of_solvesCellProblem_zero_init`, `firstOrderCorrectorAnsatz`,
  `homogCellOp_firstOrderCorrectorAnsatz`.
- Section 6.1 (`MomentClosure.tex` lines 536–550, Equations (42)–(43),
  ): `orderTwoRhs`, `effectiveDiffusivityMatrix`,
  `anisotropicDiffusionOp`, `solvability_orderZero_iff_effectiveDiffusion`.
  Note: in Equation (43), `MomentClosure.tex` line 546 writes $\mathrm{Pe}$ in the component
  formula for $(\Lambda_d)_{i, j}$ whereas line 547 writes the consistent $\mathrm{Pe}^2$ in the
  matrix formula for $\Lambda_d$, matching Equation (42) (lines 538–539).

## Formalization Notes

None in this module (the unsteady off-diagonal block analysis for Section 6.1, Equation (47) is in
`Papers/arxiv_2202_11223/PeriodicHomogenizationNPoint.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11223

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti PaperLib.Analysis.PDE
open scoped ContDiff Interval Matrix RealInnerProductSpace Topology

section PrivateHelpers

private lemma continuous_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s has ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma intervalIntegral_sum_aux {ι : Type*} (s : Finset ι) (a b : ℝ)
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    (∫ τ in a..b, ∑ i ∈ s, g i τ) = ∑ i ∈ s, ∫ τ in a..b, g i τ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons c s hcs ih =>
    simp_rw [Finset.sum_cons]
    rw [intervalIntegral.integral_add
        ((hg c (Finset.mem_cons_self c s)).intervalIntegrable a b)
        ((continuous_sum_aux s fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)).intervalIntegrable a b),
      ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)]

private lemma partialDeriv_const_mul_eq {d : ℕ} (c : ℝ) (i : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun z ↦ c * f z) x = c * partialDeriv i f x := by
  have hsm : (fun z ↦ c * f z) = c • f := by ext z; simp [Pi.smul_apply]
  rw [hsm, partialDeriv_apply, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul,
    ← partialDeriv_apply]

private lemma partialDeriv_finset_sum_const_mul {d : ℕ} {ι : Type*} (s : Finset ι) (i : Fin d)
    (c : ι → ℝ) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) :
    partialDeriv i (fun z ↦ ∑ j ∈ s, c j * f j z) x =
      ∑ j ∈ s, c j * partialDeriv i (f j) x := by
  rw [partialDeriv_sum s (f := fun j z ↦ c j * f j z) i
    (fun j hj ↦ (hf j hj).const_mul (c j))]
  exact Finset.sum_congr rfl fun j _ ↦ partialDeriv_const_mul_eq (c j) i (f j) x

private lemma advectionOp_finset_sum_const_mul {d : ℕ} {ι : Type*} (s : Finset ι)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) :
    advectionOp v (fun z ↦ ∑ j ∈ s, c j * f j z) x =
      ∑ j ∈ s, c j * advectionOp v (f j) x := by
  rw [advectionOp_eq_sum_partialDeriv]
  simp_rw [partialDeriv_finset_sum_const_mul s _ c hf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [advectionOp_eq_sum_partialDeriv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma laplacian_const_mul_at {d : ℕ} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f y) :
    (Δ (fun z ↦ c * f z)) y = c * (Δ f) y := by
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (contDiffAt_const.mul hf),
    laplacian_eq_sum_partialDeriv_of_contDiffAt hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : partialDeriv i (fun z ↦ c * f z) = fun z ↦ c * partialDeriv i f z :=
    funext (partialDeriv_const_mul_eq c i f)
  rw [h1, partialDeriv_const_mul_eq]

private lemma laplacian_add_at {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    (Δ (fun z ↦ f z + g z)) y = (Δ f) y + (Δ g) y := by
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (hf.add hg),
    laplacian_eq_sum_partialDeriv_of_contDiffAt hf,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : partialDeriv i (fun z ↦ f z + g z) =ᶠ[𝓝 y]
      fun z ↦ partialDeriv i f z + partialDeriv i g z := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz hgz
    exact partialDeriv_add i (hfz.differentiableAt (by norm_num))
      (hgz.differentiableAt (by norm_num))
  rw [partialDeriv_congr_nhds i hpi,
    partialDeriv_add i
      ((hf.partialDeriv (m := 1) (by norm_num) i).differentiableAt (by norm_num))
      ((hg.partialDeriv (m := 1) (by norm_num) i).differentiableAt (by norm_num))]

private lemma continuous_laplacian_of_contDiff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  have heq : (Δ f) = fun y ↦ ∑ i : Fin d, partialDeriv i (partialDeriv i f) y :=
    funext fun y ↦ laplacian_eq_sum_partialDeriv_of_contDiffAt hf.contDiffAt
  rw [heq]
  exact continuous_sum_aux Finset.univ fun i _ ↦
    ((hf.partialDeriv (m := 1) le_rfl i).partialDeriv (m := 0) le_rfl i).continuous

private lemma contDiff_one_advectionOp {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 1 v) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (advectionOp v f) := by
  have heq : advectionOp v f = fun y ↦ ∑ i : Fin d, v y i * partialDeriv i f y :=
    funext (advectionOp_eq_sum_partialDeriv v f)
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv).mul (hf.partialDeriv (m := 1) le_rfl i)

private lemma continuous_advectionOp {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Continuous v) (hf : ContDiff ℝ 1 f) :
    Continuous (advectionOp v f) := by
  have heq : advectionOp v f = fun y ↦ ∑ i : Fin d, v y i * partialDeriv i f y :=
    funext (advectionOp_eq_sum_partialDeriv v f)
  rw [heq]
  exact continuous_sum_aux Finset.univ fun i _ ↦
    continuous_mul.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv).prodMk
        (hf.partialDeriv (m := 0) le_rfl i).continuous)

private lemma differentiableAt_advectionOp {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hv : Differentiable ℝ v) (hf : ContDiff ℝ 2 f) :
    DifferentiableAt ℝ (advectionOp v f) x := by
  have heq : advectionOp v f = fun z ↦ ∑ i : Fin d, v z i * partialDeriv i f z :=
    funext (advectionOp_eq_sum_partialDeriv v f)
  rw [heq]
  exact DifferentiableAt.fun_sum fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x (hv x)).mul
      ((hf.partialDeriv (m := 1) le_rfl i).differentiable one_ne_zero x)

private lemma hasDerivAt_sq_aux {g : ℝ → ℝ} {τ : ℝ} (hg : DifferentiableAt ℝ g τ) :
    HasDerivAt (fun s ↦ (g s) ^ 2) (2 * g τ * deriv g τ) τ := by
  have hd := (hasDerivAt_pow 2 (g τ)).comp τ hg.hasDerivAt
  convert hd using 1 <;> [rfl; norm_num]

end PrivateHelpers

/-! ### Section 6.1.3: Two-Scale Evaluation and Differential Chain Rules (Equation (38)) -/

section TwoScaleChainRules

/-- Two-scale evaluation $\Phi^\epsilon(\mathbf{x}, t) =
\Phi(\mathbf{x}, \mathbf{x}/\epsilon, t, t/\epsilon^2)$ of a two-scale function
$\Phi(\mathbf{x}, \mathbf{y}, t, \tau)$. -/
def twoScaleEval {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  Φ x ((1 / ε) • x) t (t / ε ^ 2)

theorem twoScaleEval_def {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ) :
    twoScaleEval Φ = fun ε x t ↦ Φ x ((1 / ε) • x) t (t / ε ^ 2) := by rfl

@[simp, grind =]
theorem twoScaleEval_apply {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    twoScaleEval Φ ε x t = Φ x ((1 / ε) • x) t (t / ε ^ 2) := by rfl

private lemma partialDeriv_diag_twoScale {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (a : ℝ) (i : Fin d)
    (hF : DifferentiableAt ℝ F (x, a • x)) :
    partialDeriv i (fun z ↦ F (z, a • z)) x =
      partialDeriv i (fun z ↦ F (z, a • x)) x +
        a * partialDeriv i (fun y ↦ F (x, y)) (a • x) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ _).prod (a • ContinuousLinearMap.id ℝ _)
  have hcomp : HasFDerivAt (fun z ↦ F (z, a • z)) ((fderiv ℝ F (x, a • x)).comp L) x :=
    hF.hasFDerivAt.comp x L.hasFDerivAt
  have hinl : HasFDerivAt (fun z ↦ F (z, a • x))
      ((fderiv ℝ F (x, a • x)).comp (ContinuousLinearMap.inl ℝ _ _)) x :=
    hF.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (a • x) x))
  have hinr : HasFDerivAt (fun y ↦ F (x, y))
      ((fderiv ℝ F (x, a • x)).comp (ContinuousLinearMap.inr ℝ _ _)) (a • x) :=
    hF.hasFDerivAt.comp (a • x) ((hasFDerivAt_const x (a • x)).prodMk (hasFDerivAt_id (a • x)))
  rw [partialDeriv_apply, partialDeriv_apply, partialDeriv_apply,
    hcomp.fderiv, hinl.fderiv, hinr.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hsplit : L (EuclideanSpace.single i 1) =
      ContinuousLinearMap.inl ℝ _ _ (EuclideanSpace.single i 1) +
        a • ContinuousLinearMap.inr ℝ _ _ (EuclideanSpace.single i 1) := by
    ext <;> simp [L]
  rw [hsplit, map_add, map_smul, smul_eq_mul]

/-- **Two-scale partial derivative chain rule (Equation (38))**:
$\partial_{x_i}[\Phi(\mathbf{x}, \mathbf{x}/\epsilon, t, t/\epsilon^2)] =
(\partial_{x_i} + \epsilon^{-1} \partial_{y_i})\Phi$. -/
theorem partialDeriv_twoScale {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (i : Fin d)
    (hΦ : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ Φ p.1 p.2 t (t / ε ^ 2))
      (x, (1 / ε) • x)) :
    partialDeriv i (fun z ↦ twoScaleEval Φ ε z t) x =
      partialDeriv i (fun z ↦ Φ z ((1 / ε) • x) t (t / ε ^ 2)) x +
        (1 / ε) * partialDeriv i (fun y ↦ Φ x y t (t / ε ^ 2)) ((1 / ε) • x) :=
  partialDeriv_diag_twoScale (1 / ε) i hΦ

/-- **Two-scale gradient chain rule (Equation (38))**:
$\nabla_{\mathbf{x}}[\Phi^\epsilon] = (\nabla_{\mathbf{x}} + \epsilon^{-1} \nabla_{\mathbf{y}})
\Phi$. -/
theorem spatialGrad_twoScale {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hΦ : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ Φ p.1 p.2 t (t / ε ^ 2))
      (x, (1 / ε) • x)) :
    spatialGrad (fun z ↦ twoScaleEval Φ ε z t) x =
      spatialGrad (fun z ↦ Φ z ((1 / ε) • x) t (t / ε ^ 2)) x +
        (1 / ε) • spatialGrad (fun y ↦ Φ x y t (t / ε ^ 2)) ((1 / ε) • x) := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spatialGrad_apply]
  exact partialDeriv_twoScale i hΦ

/-- **Two-scale time derivative chain rule (Equation (38))**:
$\partial_t[\Phi(\mathbf{x}, \mathbf{y}, t, t/\epsilon^2)] =
(\partial_t + \epsilon^{-2} \partial_\tau)\Phi$. -/
theorem deriv_twoScale {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hΦ : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Φ x ((1 / ε) • x) p.1 p.2) (t, t / ε ^ 2)) :
    deriv (fun s ↦ Φ x ((1 / ε) • x) s (s / ε ^ 2)) t =
      deriv (fun s ↦ Φ x ((1 / ε) • x) s (t / ε ^ 2)) t +
        (1 / ε ^ 2) * deriv (fun τ ↦ Φ x ((1 / ε) • x) t τ) (t / ε ^ 2) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ Φ x ((1 / ε) • x) p.1 p.2
  let L : ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).prod ((ε ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  have hLt : L t = (t, t / ε ^ 2) := by ext <;> simp [L, div_eq_inv_mul]
  have hF : HasFDerivAt F (fderiv ℝ F (t, t / ε ^ 2)) (t, t / ε ^ 2) := hΦ.hasFDerivAt
  have hF_Lt : HasFDerivAt F (fderiv ℝ F (t, t / ε ^ 2)) (L t) := by rwa [hLt]
  have hcomp := (hF_Lt.comp t L.hasFDerivAt).hasDerivAt.deriv
  have hEq : F ∘ L = fun s ↦ Φ x ((1 / ε) • x) s (s / ε ^ 2) := by
    ext s; simp [F, L, div_eq_inv_mul]
  rw [hEq] at hcomp
  have h1 := (hF.comp t
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (t / ε ^ 2) t))).hasDerivAt.deriv
  have h2 := (hF.comp (t / ε ^ 2)
    ((hasFDerivAt_const t (t / ε ^ 2)).prodMk (hasFDerivAt_id (t / ε ^ 2)))).hasDerivAt.deriv
  change deriv (fun s ↦ Φ x ((1 / ε) • x) s (t / ε ^ 2)) t = _ at h1
  change deriv (fun τ ↦ Φ x ((1 / ε) • x) t τ) (t / ε ^ 2) = _ at h2
  rw [hcomp, h1, h2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  have hv : L 1 = (1, 0) + (1 / ε ^ 2) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [L, div_eq_inv_mul]
  rw [hv, map_add, map_smul, smul_eq_mul]

private lemma partialDeriv_prod_fst {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hF : Differentiable ℝ F)
    (i : Fin d) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun z ↦ F (z, p.2)) p.1 = fderiv ℝ F p (EuclideanSpace.single i 1, 0) := by
  have hc : HasFDerivAt (fun z ↦ F (z, p.2))
      ((fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ _ _)) p.1 :=
    (hF p).hasFDerivAt.comp p.1 ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
  rw [partialDeriv_apply, hc.fderiv, ContinuousLinearMap.comp_apply]; rfl

private lemma partialDeriv_prod_snd {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hF : Differentiable ℝ F)
    (j : Fin d) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    partialDeriv j (fun w ↦ F (p.1, w)) p.2 = fderiv ℝ F p (0, EuclideanSpace.single j 1) := by
  have hc : HasFDerivAt (fun w ↦ F (p.1, w))
      ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ _ _)) p.2 :=
    (hF p).hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
  rw [partialDeriv_apply, hc.fderiv, ContinuousLinearMap.comp_apply]; rfl

/-- Mixed partial derivative symmetry for a $C^2$ two-scale function:
$\partial_{x_i}\partial_{y_j} \Phi = \partial_{y_j}\partial_{x_i} \Phi$. -/
theorem partialDeriv_xy_comm {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 2 F) (i j : Fin d) :
    partialDeriv i (fun z ↦ partialDeriv j (fun w ↦ F (z, w)) y) x =
      partialDeriv j (fun w ↦ partialDeriv i (fun z ↦ F (z, w)) x) y := by
  let e_i : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := (EuclideanSpace.single i 1, 0)
  let e_j : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single j 1)
  have h1 : ∀ z, partialDeriv j (fun w ↦ F (z, w)) y = fderiv ℝ F (z, y) e_j :=
    fun z ↦ partialDeriv_prod_snd (hF.differentiable two_ne_zero) j (z, y)
  have h2 : ∀ w, partialDeriv i (fun z ↦ F (z, w)) x = fderiv ℝ F (x, w) e_i :=
    fun w ↦ partialDeriv_prod_fst (hF.differentiable two_ne_zero) i (x, w)
  simp_rw [h1, h2]
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) (x, y) :=
    (hF.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (x, y)
  have hinl : HasFDerivAt (fun z ↦ fderiv ℝ F (z, y))
      ((fderiv ℝ (fderiv ℝ F) (x, y)).comp (ContinuousLinearMap.inl ℝ _ _)) x :=
    hdf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  have hinr : HasFDerivAt (fun w ↦ fderiv ℝ F (x, w))
      ((fderiv ℝ (fderiv ℝ F) (x, y)).comp (ContinuousLinearMap.inr ℝ _ _)) y :=
    hdf.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  have hL : HasFDerivAt (fun z ↦ fderiv ℝ F (z, y) e_j)
      ((ContinuousLinearMap.apply ℝ ℝ e_j).comp
        ((fderiv ℝ (fderiv ℝ F) (x, y)).comp (ContinuousLinearMap.inl ℝ _ _))) x :=
    (ContinuousLinearMap.apply ℝ ℝ e_j).hasFDerivAt.comp x hinl
  have hR : HasFDerivAt (fun w ↦ fderiv ℝ F (x, w) e_i)
      ((ContinuousLinearMap.apply ℝ ℝ e_i).comp
        ((fderiv ℝ (fderiv ℝ F) (x, y)).comp (ContinuousLinearMap.inr ℝ _ _))) y :=
    (ContinuousLinearMap.apply ℝ ℝ e_i).hasFDerivAt.comp y hinr
  rw [partialDeriv_apply, partialDeriv_apply, hL.fderiv, hR.fderiv]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq e_i e_j

/-- **Two-scale Laplacian chain rule (Equation (38))**:
$\Delta_{\mathbf{x}}[\Phi^\epsilon] = \Delta_{\mathbf{x}}\Phi +
\frac{2}{\epsilon} \nabla_{\mathbf{x}} \cdot \nabla_{\mathbf{y}} \Phi +
\frac{1}{\epsilon^2} \Delta_{\mathbf{y}}\Phi$. -/
theorem laplacian_twoScale {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hΦ : ContDiff ℝ 2
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ Φ p.1 p.2 t (t / ε ^ 2))) :
    Δ (fun z ↦ twoScaleEval Φ ε z t) x =
      Δ (fun z ↦ Φ z ((1 / ε) • x) t (t / ε ^ 2)) x +
        (2 / ε) * (∑ i : Fin d,
          partialDeriv i (fun z ↦ partialDeriv i (fun y ↦ Φ z y t (t / ε ^ 2)) ((1 / ε) • x)) x) +
        (1 / ε ^ 2) * Δ (fun y ↦ Φ x y t (t / ε ^ 2)) ((1 / ε) • x) := by
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ Φ p.1 p.2 t (t / ε ^ 2)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ _).prod ((1 / ε) • ContinuousLinearMap.id ℝ _)
  have hcomp_cd : ContDiff ℝ 2 (fun z ↦ twoScaleEval Φ ε z t) := hΦ.comp L.contDiff
  have hFx_cd : ContDiff ℝ 2 (fun z ↦ F (z, (1 / ε) • x)) :=
    hΦ.comp (contDiff_id.prodMk contDiff_const)
  have hFy_cd : ContDiff ℝ 2 (fun y ↦ F (x, y)) :=
    hΦ.comp (contDiff_const.prodMk contDiff_id)
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hcomp_cd.contDiffAt,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hFx_cd.contDiffAt,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hFy_cd.contDiffAt]
  have hterm : ∀ i : Fin d,
      partialDeriv i (partialDeriv i (fun z ↦ twoScaleEval Φ ε z t)) x =
        partialDeriv i (partialDeriv i (fun z ↦ F (z, (1 / ε) • x))) x +
          (2 / ε) *
            partialDeriv i (fun z ↦ partialDeriv i (fun y ↦ Φ z y t (t / ε ^ 2)) ((1 / ε) • x)) x +
          (1 / ε ^ 2) * partialDeriv i (partialDeriv i (fun y ↦ F (x, y))) ((1 / ε) • x) := by
    intro i
    let G₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ partialDeriv i (fun z ↦ F (z, p.2)) p.1
    let G₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ partialDeriv i (fun y ↦ F (p.1, y)) p.2
    have hG₁_diff : DifferentiableAt ℝ G₁ (x, (1 / ε) • x) := by
      have heq : G₁ = fun p ↦ fderiv ℝ F p (EuclideanSpace.single i 1, 0) :=
        funext (partialDeriv_prod_fst (hΦ.differentiable two_ne_zero) i)
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1, 0)).differentiableAt.comp _
        ((hΦ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (x, (1 / ε) • x))
    have hG₂_diff : DifferentiableAt ℝ G₂ (x, (1 / ε) • x) := by
      have heq : G₂ = fun p ↦ fderiv ℝ F p (0, EuclideanSpace.single i 1) :=
        funext (partialDeriv_prod_snd (hΦ.differentiable two_ne_zero) i)
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single i 1)).differentiableAt.comp _
        ((hΦ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (x, (1 / ε) • x))
    have hfirst : partialDeriv i (fun z ↦ twoScaleEval Φ ε z t) =
        fun z ↦ G₁ (z, (1 / ε) • z) + (1 / ε) * G₂ (z, (1 / ε) • z) :=
      funext fun z ↦ partialDeriv_twoScale i (hΦ.differentiable two_ne_zero (z, (1 / ε) • z))
    have h1d : DifferentiableAt ℝ (G₁ ∘ L) x := hG₁_diff.comp x L.differentiableAt
    have h2d : DifferentiableAt ℝ (G₂ ∘ L) x := hG₂_diff.comp x L.differentiableAt
    rw [hfirst,
      partialDeriv_add (f := fun z ↦ G₁ (z, (1 / ε) • z))
        (g := fun z ↦ (1 / ε) * G₂ (z, (1 / ε) • z)) i h1d (h2d.const_mul (1 / ε)),
      partialDeriv_const_mul_eq (1 / ε) i (fun z ↦ G₂ (z, (1 / ε) • z)) x,
      partialDeriv_diag_twoScale (1 / ε) i hG₁_diff,
      partialDeriv_diag_twoScale (1 / ε) i hG₂_diff]
    have hcomm : partialDeriv i (fun y ↦ G₁ (x, y)) ((1 / ε) • x) =
        partialDeriv i (fun z ↦ G₂ (z, (1 / ε) • x)) x :=
      (partialDeriv_xy_comm hΦ i i).symm
    rw [hcomm]
    dsimp only [G₁, G₂, F]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Two-scale iterated advection chain rule (Equation (38))**:
$(\mathbf{v}^\epsilon \cdot \nabla_{\mathbf{x}})^2 \Phi^\epsilon =
(\mathbf{v}\cdot\nabla_{\mathbf{x}})^2 \Phi +
\frac{1}{\epsilon}\bigl[(\mathbf{v}\cdot\nabla_{\mathbf{x}})(\mathbf{v}\cdot\nabla_{\mathbf{y}})
+ (\mathbf{v}\cdot\nabla_{\mathbf{y}})(\mathbf{v}\cdot\nabla_{\mathbf{x}})\bigr]\Phi +
\frac{1}{\epsilon^2}(\mathbf{v}\cdot\nabla_{\mathbf{y}})^2 \Phi$. -/
theorem advectionOp_self_twoScale {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hv : Differentiable ℝ (fun y ↦ v y (t / ε ^ 2)))
    (hΦ : ContDiff ℝ 2
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ Φ p.1 p.2 t (t / ε ^ 2))) :
    let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ v ((1 / ε) • z) (t / ε ^ 2)
    let v_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ v y (t / ε ^ 2)
    let y₀ : EuclideanSpace ℝ (Fin d) := (1 / ε) • x
    advectionOp w (advectionOp w (fun z ↦ twoScaleEval Φ ε z t)) x =
      advectionOp (fun _ ↦ v_t y₀)
        (fun z ↦ advectionOp (fun _ ↦ v_t y₀) (fun z' ↦ Φ z' y₀ t (t / ε ^ 2)) z) x +
      (1 / ε) *
        (advectionOp (fun _ ↦ v_t y₀)
          (fun z ↦ advectionOp v_t (fun y ↦ Φ z y t (t / ε ^ 2)) y₀) x +
         advectionOp v_t
          (fun y ↦ advectionOp (fun _ ↦ v_t y) (fun z ↦ Φ z y t (t / ε ^ 2)) x) y₀) +
      (1 / ε ^ 2) *
        advectionOp v_t (advectionOp v_t (fun y ↦ Φ x y t (t / ε ^ 2))) y₀ := by
  intro w v_t y₀
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ Φ p.1 p.2 t (t / ε ^ 2)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ _).prod ((1 / ε) • ContinuousLinearMap.id ℝ _)
  let A_x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ advectionOp (fun _ ↦ v_t p.2) (fun z ↦ F (z, p.2)) p.1
  let A_y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ advectionOp v_t (fun y ↦ F (p.1, y)) p.2
  have hv_snd : ∀ i : Fin d,
      DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ v_t p.2 i)
        (x, y₀) := fun i ↦ by
    have hvt : DifferentiableAt ℝ (v_t ∘ Prod.snd) (x, y₀) :=
      (hv y₀).comp (x, y₀) differentiableAt_snd
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp (x, y₀) hvt
  have hA_x_diff : DifferentiableAt ℝ A_x (x, y₀) := by
    have heq : A_x =
        fun p ↦ ∑ i : Fin d, v_t p.2 i * fderiv ℝ F p (EuclideanSpace.single i 1, 0) := by
      ext p; dsimp only [A_x]; rw [advectionOp_eq_sum_partialDeriv]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [partialDeriv_prod_fst (hΦ.differentiable two_ne_zero) i p]
    rw [heq]
    refine DifferentiableAt.fun_sum fun i _ ↦ (hv_snd i).mul ?_
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1, 0)).differentiableAt.comp _
      ((hΦ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (x, y₀))
  have hA_y_diff : DifferentiableAt ℝ A_y (x, y₀) := by
    have heq : A_y =
        fun p ↦ ∑ i : Fin d, v_t p.2 i * fderiv ℝ F p (0, EuclideanSpace.single i 1) := by
      ext p; dsimp only [A_y]; rw [advectionOp_eq_sum_partialDeriv]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [partialDeriv_prod_snd (hΦ.differentiable two_ne_zero) i p]
    rw [heq]
    refine DifferentiableAt.fun_sum fun i _ ↦ (hv_snd i).mul ?_
    exact (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single i 1)).differentiableAt.comp _
      ((hΦ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (x, y₀))
  have hfirst : advectionOp w (fun z ↦ twoScaleEval Φ ε z t) =
      fun z ↦ A_x (z, (1 / ε) • z) + (1 / ε) * A_y (z, (1 / ε) • z) := by
    ext z
    rw [advectionOp_eq_sum_partialDeriv]
    simp_rw [partialDeriv_twoScale _ (hΦ.differentiable two_ne_zero (z, (1 / ε) • z)),
      mul_add, Finset.sum_add_distrib]
    congr 1
    · symm; dsimp only [A_x, F]; rw [advectionOp_eq_sum_partialDeriv]
    · symm; dsimp only [A_y, F]; rw [advectionOp_eq_sum_partialDeriv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [w, v_t]; ring
  have h1d : DifferentiableAt ℝ (A_x ∘ L) x := hA_x_diff.comp x L.differentiableAt
  have h2d : DifferentiableAt ℝ (A_y ∘ L) x := hA_y_diff.comp x L.differentiableAt
  rw [hfirst,
    advectionOp_add w (f := fun z ↦ A_x (z, (1 / ε) • z))
      (g := fun z ↦ (1 / ε) * A_y (z, (1 / ε) • z)) h1d (h2d.const_mul (1 / ε)),
    advectionOp_const_mul w (1 / ε) (f := fun z ↦ A_y (z, (1 / ε) • z)) h2d]
  have hstep : ∀ {G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ},
      DifferentiableAt ℝ G (x, y₀) →
      advectionOp w (fun z ↦ G (z, (1 / ε) • z)) x =
        advectionOp (fun _ ↦ v_t y₀) (fun z ↦ G (z, y₀)) x +
          (1 / ε) * advectionOp v_t (fun y ↦ G (x, y)) y₀ := by
    intro G hG
    rw [advectionOp_eq_sum_partialDeriv, advectionOp_eq_sum_partialDeriv,
      advectionOp_eq_sum_partialDeriv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDeriv_diag_twoScale (1 / ε) i hG]
    dsimp only [w, v_t, y₀]
    ring
  rw [hstep hA_x_diff, hstep hA_y_diff]
  dsimp only [A_x, A_y, F]
  ring

end TwoScaleChainRules

/-! ### Section 6.1.4: Fast Cell Operator $\mathcal{L}$, Energy Rigidity, and Cell Problem -/

section CellOperatorAndProblem

/-- Fast two-scale cell operator
$(\mathcal{L} \Phi)(\mathbf{y}, \tau) = \partial_\tau \Phi(\mathbf{y}, \tau) -
\Delta_{\mathbf{y}} \Phi(\mathbf{y}, \tau) -
\mathrm{Pe}^2 (\mathbf{v}(\mathbf{y}, \tau) \cdot \nabla_{\mathbf{y}})^2 \Phi(\mathbf{y}, \tau)$
(Section 6.1, Equation (39), line 519). -/
def homogCellOp {d : ℕ} (Pe : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  deriv (fun s ↦ Φ y s) τ - (Δ (fun z ↦ Φ z τ)) y -
    Pe ^ 2 * advectionOp (fun z ↦ v z τ) (advectionOp (fun z ↦ v z τ) (fun z ↦ Φ z τ)) y

theorem homogCellOp_def {d : ℕ} (Pe : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : homogCellOp Pe v =
      fun Φ y τ ↦ deriv (fun s ↦ Φ y s) τ - (Δ (fun z ↦ Φ z τ)) y -
        Pe ^ 2 * advectionOp (fun z ↦ v z τ) (advectionOp (fun z ↦ v z τ) (fun z ↦ Φ z τ)) y := by
  rfl

@[simp, grind =]
theorem homogCellOp_apply {d : ℕ} (Pe : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    homogCellOp Pe v Φ y τ = deriv (fun s ↦ Φ y s) τ - (Δ (fun z ↦ Φ z τ)) y -
      Pe ^ 2 * advectionOp (fun z ↦ v z τ) (advectionOp (fun z ↦ v z τ) (fun z ↦ Φ z τ)) y := by rfl

/-- Constant functions (independent of $(\mathbf{y}, \tau)$) lie in the kernel of `homogCellOp`. -/
theorem homogCellOp_const {d : ℕ} (Pe : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : homogCellOp Pe v (fun _ _ ↦ c) y τ = 0 := by
  rw [homogCellOp_apply, deriv_const, congrFun (laplacian_const (c := c)) y]
  rw [show advectionOp (fun z ↦ v z τ) (fun _ ↦ c) = 0 from funext (advectionOp_const _ c),
    advectionOp_zero_right]; simp

theorem homogCellOp_zero {d : ℕ} (Pe : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : homogCellOp Pe v (fun _ _ ↦ 0) y τ = 0 :=
  homogCellOp_const Pe v 0 y τ

/-- Scalar homogeneity of `homogCellOp`. -/
theorem homogCellOp_const_mul {d : ℕ} (Pe : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {y : EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (hΦ_t : DifferentiableAt ℝ (fun s ↦ Φ y s) τ) (hΦ_y : ContDiff ℝ 2 (fun z ↦ Φ z τ)) :
    homogCellOp Pe v (fun z s ↦ c * Φ z s) y τ = c * homogCellOp Pe v Φ y τ := by
  have hd : deriv (fun s ↦ c * Φ y s) τ = c * deriv (fun s ↦ Φ y s) τ :=
    (hΦ_t.hasDerivAt.const_mul c).deriv
  have hadv1 : advectionOp (fun z ↦ v z τ) (fun z ↦ c * Φ z τ) =
      fun z ↦ c * advectionOp (fun z' ↦ v z' τ) (fun z' ↦ Φ z' τ) z :=
    funext fun z ↦ advectionOp_const_mul (fun z' ↦ v z' τ) c (hΦ_y.differentiable two_ne_zero z)
  have hadv2 : advectionOp (fun z ↦ v z τ) (advectionOp (fun z ↦ v z τ) (fun z ↦ c * Φ z τ)) y =
      c * advectionOp (fun z ↦ v z τ) (advectionOp (fun z ↦ v z τ) (fun z ↦ Φ z τ)) y := by
    rw [hadv1, advectionOp_eq_sum_partialDeriv, advectionOp_eq_sum_partialDeriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDeriv_const_mul_eq]; ring
  rw [homogCellOp_apply, homogCellOp_apply, hd, laplacian_const_mul_at c hΦ_y.contDiffAt, hadv2]
  ring

/-- Additivity of `homogCellOp`. -/
theorem homogCellOp_add {d : ℕ} (Pe : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {y : EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (hv : Differentiable ℝ (fun z ↦ v z τ))
    (h₁_t : DifferentiableAt ℝ (fun s ↦ Φ₁ y s) τ) (h₂_t : DifferentiableAt ℝ (fun s ↦ Φ₂ y s) τ)
    (h₁_y : ContDiff ℝ 2 (fun z ↦ Φ₁ z τ)) (h₂_y : ContDiff ℝ 2 (fun z ↦ Φ₂ z τ)) :
    homogCellOp Pe v (fun z s ↦ Φ₁ z s + Φ₂ z s) y τ =
      homogCellOp Pe v Φ₁ y τ + homogCellOp Pe v Φ₂ y τ := by
  have hd : deriv (fun s ↦ Φ₁ y s + Φ₂ y s) τ =
      deriv (fun s ↦ Φ₁ y s) τ + deriv (fun s ↦ Φ₂ y s) τ :=
    (h₁_t.hasDerivAt.add h₂_t.hasDerivAt).deriv
  have hadv1 : advectionOp (fun z ↦ v z τ) (fun z ↦ Φ₁ z τ + Φ₂ z τ) =
      fun z ↦ advectionOp (fun z' ↦ v z' τ) (fun z' ↦ Φ₁ z' τ) z +
        advectionOp (fun z' ↦ v z' τ) (fun z' ↦ Φ₂ z' τ) z :=
    funext fun z ↦ advectionOp_add _ (h₁_y.differentiable two_ne_zero z)
      (h₂_y.differentiable two_ne_zero z)
  rw [homogCellOp_apply, homogCellOp_apply, homogCellOp_apply, hd,
    laplacian_add_at h₁_y.contDiffAt h₂_y.contDiffAt, hadv1,
    advectionOp_add _ (f := advectionOp (fun z' ↦ v z' τ) (fun z' ↦ Φ₁ z' τ))
      (g := advectionOp (fun z' ↦ v z' τ) (fun z' ↦ Φ₂ z' τ))
      (differentiableAt_advectionOp hv h₁_y) (differentiableAt_advectionOp hv h₂_y)]
  ring

/-- Finite-sum linearity of `homogCellOp`. -/
theorem homogCellOp_finset_sum_const_mul {d : ℕ} {ι : Type*} (s : Finset ι) (Pe : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ)
    {θ : ι → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {y : EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (hv : Differentiable ℝ (fun z ↦ v z τ))
    (hθ_dt : ∀ j ∈ s, DifferentiableAt ℝ (fun u ↦ θ j y u) τ)
    (hθ_cd : ∀ j ∈ s, ContDiff ℝ 2 (fun z ↦ θ j z τ)) :
    homogCellOp Pe v (fun z u ↦ ∑ j ∈ s, c j * θ j z u) y τ =
      ∑ j ∈ s, c j * homogCellOp Pe v (θ j) y τ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact homogCellOp_zero Pe v y τ
  | cons a s has ih =>
    simp_rw [Finset.sum_cons]
    have ha_dt := hθ_dt a (Finset.mem_cons_self a s)
    have ha_cd := hθ_cd a (Finset.mem_cons_self a s)
    have ha_mul_cd : ContDiff ℝ 2 (fun z ↦ c a * θ a z τ) :=
      (contDiff_const : ContDiff ℝ 2 fun _ ↦ c a).mul ha_cd
    have hs_dt : DifferentiableAt ℝ (fun u ↦ ∑ j ∈ s, c j * θ j y u) τ :=
      DifferentiableAt.fun_sum fun j hj ↦ (hθ_dt j (Finset.mem_cons_of_mem hj)).const_mul (c j)
    have hs_cd : ContDiff ℝ 2 (fun z ↦ ∑ j ∈ s, c j * θ j z τ) :=
      ContDiff.sum fun j hj ↦
        (contDiff_const : ContDiff ℝ 2 fun _ ↦ c j).mul (hθ_cd j (Finset.mem_cons_of_mem hj))
    rw [homogCellOp_add Pe v (Φ₁ := fun z u ↦ c a * θ a z u)
        (Φ₂ := fun z u ↦ ∑ j ∈ s, c j * θ j z u) hv (ha_dt.const_mul (c a)) hs_dt ha_mul_cd hs_cd,
      homogCellOp_const_mul Pe v (c a) ha_dt ha_cd,
      ih (fun j hj ↦ hθ_dt j (Finset.mem_cons_of_mem hj))
        (fun j hj ↦ hθ_cd j (Finset.mem_cons_of_mem hj))]

/-- Spatial cell average of `homogCellOp Pe v Φ` equals the spatial cell average of $\partial_\tau
\Phi$ (the diffusive and advective terms vanish under periodic integration by parts). -/
theorem spatialCellAvg_homogCellOp {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y) (Pe : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (τ : ℝ)
    (hv_per : IsSpatiallyPeriodic L_y (fun y ↦ v y τ))
    (hv_cd : ContDiff ℝ 1 (fun y ↦ v y τ))
    (hdiv : ∀ y, spatialDiv (fun z ↦ v z τ) y = 0)
    (hΦ_per : IsSpatiallyPeriodic L_y (fun y ↦ Φ y τ))
    (hΦ_cd : ContDiff ℝ 2 (fun y ↦ Φ y τ))
    (hΦ_dt_cont : Continuous (fun y ↦ deriv (fun s ↦ Φ y s) τ)) :
    spatialCellAvg L_y (fun y ↦ homogCellOp Pe v Φ y τ) =
      spatialCellAvg L_y (fun y ↦ deriv (fun s ↦ Φ y s) τ) := by
  have hΔ_cont : Continuous (fun y ↦ (Δ (fun z ↦ Φ z τ)) y) :=
    continuous_laplacian_of_contDiff hΦ_cd
  have hadv1_cd : ContDiff ℝ 1 (advectionOp (fun z ↦ v z τ) (fun z ↦ Φ z τ)) :=
    contDiff_one_advectionOp hv_cd hΦ_cd
  have hadv2_cont : Continuous (fun y ↦ Pe ^ 2 *
      advectionOp (fun z ↦ v z τ) (advectionOp (fun z ↦ v z τ) (fun z ↦ Φ z τ)) y) :=
    continuous_const.mul (continuous_advectionOp hv_cd.continuous hadv1_cd)
  have hdiff_cont : Continuous (fun y ↦ deriv (fun s ↦ Φ y s) τ - (Δ (fun z ↦ Φ z τ)) y) :=
    hΦ_dt_cont.sub hΔ_cont
  have heq : (fun y ↦ homogCellOp Pe v Φ y τ) =
      fun y ↦ (deriv (fun s ↦ Φ y s) τ - (Δ (fun z ↦ Φ z τ)) y) -
        Pe ^ 2 * advectionOp (fun z ↦ v z τ) (advectionOp (fun z ↦ v z τ) (fun z ↦ Φ z τ)) y :=
    funext fun y ↦ homogCellOp_apply Pe v Φ y τ
  have hsub1 := spatialCellAvg_sub L_y hdiff_cont hadv2_cont
  have hsub2 := spatialCellAvg_sub L_y hΦ_dt_cont hΔ_cont
  rw [heq, hsub1, hsub2, spatialCellAvg_const_mul,
    spatialCellAvg_laplacian_eq_zero hLy hΦ_per hΦ_cd,
    spatialCellAvg_advectionOp_eq_zero hLy hv_per hv_cd hdiv (hv_per.advectionOp hΦ_per) hadv1_cd]
  ring

/-- **Fredholm solvability necessity for $\mathcal{L}$**: for any smooth space-time periodic
function $\Phi$ and divergence-free spatially-periodic velocity field $\mathbf{v}$,
$\langle \mathcal{L} \Phi \rangle_{\mathbf{y}, \tau} = 0$. -/
theorem spaceTimeCellAvg_homogCellOp_eq_zero {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y) (L_τ Pe : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv_per : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ v y τ))
    (hv_cd : ∀ τ, ContDiff ℝ 1 (fun y ↦ v y τ))
    (hdiv : ∀ y τ, spatialDiv (fun z ↦ v z τ) y = 0)
    (hΦ_cont : Continuous (Function.uncurry Φ))
    (hΦ_dt : ∀ y τ, DifferentiableAt ℝ (fun s ↦ Φ y s) τ)
    (hΦ_dt_cont : Continuous (Function.uncurry fun y τ ↦ deriv (fun s ↦ Φ y s) τ))
    (hΦ_sp : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ Φ y τ))
    (hΦ_tm : ∀ y, IsTemporallyPeriodic L_τ (fun τ ↦ Φ y τ))
    (hΦ_cd : ∀ τ, ContDiff ℝ 2 (fun y ↦ Φ y τ)) :
    spaceTimeCellAvg L_y L_τ (homogCellOp Pe v Φ) = 0 := by
  have havg_eq : (fun τ ↦ spatialCellAvg L_y (fun y ↦ homogCellOp Pe v Φ y τ)) =
      fun τ ↦ spatialCellAvg L_y (fun y ↦ deriv (fun s ↦ Φ y s) τ) :=
    funext fun τ ↦ spatialCellAvg_homogCellOp hLy Pe τ (hv_per τ) (hv_cd τ) (fun y ↦ hdiv y τ)
      (hΦ_sp τ) (hΦ_cd τ) (hΦ_dt_cont.comp (continuous_id.prodMk continuous_const))
  rw [spaceTimeCellAvg_apply, havg_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ ↦ spatialCellAvg L_y (fun y ↦ Φ y τ))
      (f' := fun τ ↦ spatialCellAvg L_y (fun y ↦ deriv (fun s ↦ Φ y s) τ))
      (fun τ _ ↦ hasDerivAt_spatialCellAvg L_y hΦ_cont hΦ_dt_cont
        (fun y s ↦ (hΦ_dt y s).hasDerivAt) τ)
      ((continuous_spatialCellAvg L_y hΦ_dt_cont).intervalIntegrable 0 L_τ)]
  have hper0 : (fun y ↦ Φ y L_τ) = fun y ↦ Φ y 0 :=
    funext fun y ↦ by simpa [zero_add] using isTemporallyPeriodic_iff.mp (hΦ_tm y) 0
  rw [hper0, sub_self, mul_zero]

/-- **Energy dissipation identity for $\mathcal{L}$**: for any smooth spatially-periodic $\Phi$
satisfying $\mathcal{L} \Phi = 0$, the spatial $L^2$ energy
$E(\tau) = \frac{1}{2} \langle \Phi(\cdot, \tau)^2 \rangle_{\mathbf{y}}$ satisfies
$E'(\tau) = -\langle \lVert \nabla_{\mathbf{y}} \Phi \rVert^2 \rangle_{\mathbf{y}} -
\mathrm{Pe}^2 \langle ((\mathbf{v}\cdot\nabla_{\mathbf{y}}) \Phi)^2 \rangle_{\mathbf{y}} \le 0$. -/
theorem hasDerivAt_spatialCellAvg_sq_of_homogCellOp_eq_zero {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y)
    (Pe : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv_per : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ v y τ))
    (hv_cd : ∀ τ, ContDiff ℝ 1 (fun y ↦ v y τ))
    (hdiv : ∀ y τ, spatialDiv (fun z ↦ v z τ) y = 0)
    (hΦ_cont : Continuous (Function.uncurry Φ))
    (hΦ_dt : ∀ y τ, DifferentiableAt ℝ (fun s ↦ Φ y s) τ)
    (hΦ_dt_cont : Continuous (Function.uncurry fun y τ ↦ deriv (fun s ↦ Φ y s) τ))
    (hΦ_sp : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ Φ y τ))
    (hΦ_cd : ∀ τ, ContDiff ℝ 2 (fun y ↦ Φ y τ))
    (hker : ∀ y τ, homogCellOp Pe v Φ y τ = 0) (τ₀ : ℝ) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * spatialCellAvg L_y (fun y ↦ (Φ y τ) ^ 2))
      (-spatialCellAvg L_y (fun y ↦ ‖spatialGrad (fun z ↦ Φ z τ₀) y‖ ^ 2) -
        Pe ^ 2 * spatialCellAvg L_y
          (fun y ↦ (advectionOp (fun z ↦ v z τ₀) (fun z ↦ Φ z τ₀) y) ^ 2)) τ₀ := by
  have hsq_cont : Continuous (Function.uncurry fun y τ ↦ (Φ y τ) ^ 2) :=
    (continuous_pow 2).comp hΦ_cont
  have hprod_cont : Continuous (Function.uncurry fun y τ ↦ 2 * Φ y τ * deriv (fun s ↦ Φ y s) τ) :=
    continuous_mul.comp ((continuous_const.mul hΦ_cont).prodMk hΦ_dt_cont)
  have hhalf := (hasDerivAt_spatialCellAvg L_y hsq_cont hprod_cont
    (fun y τ ↦ hasDerivAt_sq_aux (hΦ_dt y τ)) τ₀).const_mul (1 / 2 : ℝ)
  have hrhs : (1 / 2 : ℝ) *
        spatialCellAvg L_y (fun y ↦ 2 * Φ y τ₀ * deriv (fun s ↦ Φ y s) τ₀) =
      -spatialCellAvg L_y (fun y ↦ ‖spatialGrad (fun z ↦ Φ z τ₀) y‖ ^ 2) -
        Pe ^ 2 * spatialCellAvg L_y
          (fun y ↦ (advectionOp (fun z ↦ v z τ₀) (fun z ↦ Φ z τ₀) y) ^ 2) := by
    have hdt_eq : ∀ y, deriv (fun s ↦ Φ y s) τ₀ =
        (Δ (fun z ↦ Φ z τ₀)) y + Pe ^ 2 *
          advectionOp (fun z ↦ v z τ₀) (advectionOp (fun z ↦ v z τ₀) (fun z ↦ Φ z τ₀)) y :=
      fun y ↦ by have hk := hker y τ₀; rw [homogCellOp_apply] at hk; linarith
    have hfn : (fun y ↦ 2 * Φ y τ₀ * deriv (fun s ↦ Φ y s) τ₀) =
        fun y ↦ 2 * (Φ y τ₀ * (Δ (fun z ↦ Φ z τ₀)) y + Pe ^ 2 *
          (Φ y τ₀ * advectionOp (fun z ↦ v z τ₀)
            (advectionOp (fun z ↦ v z τ₀) (fun z ↦ Φ z τ₀)) y)) :=
      funext fun y ↦ by rw [hdt_eq y]; ring
    have hΦτ_cont : Continuous (fun y ↦ Φ y τ₀) := (hΦ_cd τ₀).continuous
    have hmul1 : Continuous (fun y ↦ Φ y τ₀ * (Δ (fun z ↦ Φ z τ₀)) y) :=
      continuous_mul.comp (hΦτ_cont.prodMk (continuous_laplacian_of_contDiff (hΦ_cd τ₀)))
    have hmul2 : Continuous (fun y ↦ Pe ^ 2 * (Φ y τ₀ *
        advectionOp (fun z ↦ v z τ₀) (advectionOp (fun z ↦ v z τ₀) (fun z ↦ Φ z τ₀)) y)) :=
      continuous_const.mul (continuous_mul.comp (hΦτ_cont.prodMk
        (continuous_advectionOp (hv_cd τ₀).continuous
          (contDiff_one_advectionOp (hv_cd τ₀) (hΦ_cd τ₀)))))
    have hadd_avg := spatialCellAvg_add L_y hmul1 hmul2
    rw [hfn, spatialCellAvg_const_mul, hadd_avg, spatialCellAvg_const_mul,
      spatialCellAvg_mul_laplacian_eq_neg_norm_spatialGrad_sq hLy (hΦ_sp τ₀) (hΦ_cd τ₀),
      spatialCellAvg_mul_advectionOp_self_eq_neg_sq hLy (hv_per τ₀) (hv_cd τ₀)
        (fun y ↦ hdiv y τ₀) (hΦ_sp τ₀) (hΦ_cd τ₀)]
    ring
  rwa [hrhs] at hhalf

private lemma const_of_spatialGrad_eq_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (hgrad : ∀ y, spatialGrad f y = 0) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    f y₁ = f y₂ := by
  refine is_const_of_fderiv_eq_zero hf (fun y ↦ ?_) y₁ y₂
  ext v
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i 1 := by
    ext k
    have hk := _root_.map_sum (EuclideanSpace.proj (𝕜 := ℝ) k)
      (fun i : Fin d ↦ v i • EuclideanSpace.single i (1 : ℝ)) Finset.univ
    change v k = (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)) k
    rw [show (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)) k =
      ∑ i : Fin d, (v i • EuclideanSpace.single i (1 : ℝ)) k from hk]
    simp [PiLp.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← partialDeriv_apply, ← spatialGrad_apply, hgrad y]
  simp

/-- **$O(\epsilon^{-2})$ Cell-Operator Rigidity (Space-Time Periodic Case, Section 6.1, lines
514–520)**: any smooth space-time periodic solution of $\mathcal{L}\Phi = 0$ is constant in
$(\mathbf{y}, \tau)$. -/
theorem homogCellOp_rigidity_periodic {d : ℕ} {L_y L_τ : ℝ} (hLy : 0 < L_y) (hLτ : 0 < L_τ)
    (Pe : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv_per : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ v y τ))
    (hv_cd : ∀ τ, ContDiff ℝ 1 (fun y ↦ v y τ))
    (hdiv : ∀ y τ, spatialDiv (fun z ↦ v z τ) y = 0)
    (hΦ_cont : Continuous (Function.uncurry Φ))
    (hΦ_dt : ∀ y τ, DifferentiableAt ℝ (fun s ↦ Φ y s) τ)
    (hΦ_dt_cont : Continuous (Function.uncurry fun y τ ↦ deriv (fun s ↦ Φ y s) τ))
    (hΦ_sp : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ Φ y τ))
    (hΦ_tm : ∀ y, IsTemporallyPeriodic L_τ (fun τ ↦ Φ y τ))
    (hΦ_cd : ∀ τ, ContDiff ℝ 2 (fun y ↦ Φ y τ))
    (hker : ∀ y τ, homogCellOp Pe v Φ y τ = 0)
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) (τ₁ τ₂ : ℝ) :
    Φ y₁ τ₁ = Φ y₂ τ₂ := by
  let E : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * spatialCellAvg L_y (fun y ↦ (Φ y τ) ^ 2)
  let D : ℝ → ℝ := fun τ ↦
    spatialCellAvg L_y (fun y ↦ ‖spatialGrad (fun z ↦ Φ z τ) y‖ ^ 2) +
      Pe ^ 2 * spatialCellAvg L_y
        (fun y ↦ (advectionOp (fun z ↦ v z τ) (fun z ↦ Φ z τ) y) ^ 2)
  have hE_deriv : ∀ τ, HasDerivAt E (-D τ) τ := fun τ ↦ by
    convert hasDerivAt_spatialCellAvg_sq_of_homogCellOp_eq_zero hLy.le Pe hv_per hv_cd hdiv
      hΦ_cont hΦ_dt hΦ_dt_cont hΦ_sp hΦ_cd hker τ using 1
    dsimp only [D]; ring
  have hD_nonneg : ∀ τ, 0 ≤ D τ := fun τ ↦
    add_nonneg (spatialCellAvg_nonneg hLy.le fun _ ↦ sq_nonneg _)
      (mul_nonneg (sq_nonneg Pe) (spatialCellAvg_nonneg hLy.le fun _ ↦ sq_nonneg _))
  have hE_anti : Antitone E := by
    refine antitone_of_deriv_nonpos (fun τ ↦ (hE_deriv τ).differentiableAt) fun τ ↦ ?_
    rw [(hE_deriv τ).deriv]; linarith [hD_nonneg τ]
  have hE_per : ∀ τ, E (τ + L_τ) = E τ := fun τ ↦ by
    dsimp only [E]
    have hfn : (fun y ↦ (Φ y (τ + L_τ)) ^ 2) = fun y ↦ (Φ y τ) ^ 2 :=
      funext fun y ↦ by rw [isTemporallyPeriodic_iff.mp (hΦ_tm y) τ]
    rw [hfn]
  have hE_const : ∀ s₁ s₂ : ℝ, E s₁ = E s₂ := by
    have hstep : ∀ τ s, τ ≤ s → s ≤ τ + L_τ → E s = E τ := fun τ s h1 h2 ↦
      le_antisymm (hE_anti h1) (by rw [← hE_per τ]; exact hE_anti h2)
    have hlocal : ∀ τ : ℝ, E τ = E 0 := fun τ ↦ by
      obtain ⟨τ', hτ', heq⟩ := (isTemporallyPeriodic_iff.mpr hE_per).exists_mem_Icc hLτ τ
      rw [← heq]; exact hstep 0 τ' hτ'.1 (by linarith [hτ'.2])
    exact fun s₁ s₂ ↦ (hlocal s₁).trans (hlocal s₂).symm
  have hD_zero : ∀ τ, D τ = 0 := fun τ ↦ by
    have hd0 : deriv E τ = 0 := by
      rw [show E = fun _ ↦ E 0 from funext fun s ↦ hE_const s 0, deriv_const]
    linarith [(hE_deriv τ).deriv]
  have hgrad_zero : ∀ τ y, spatialGrad (fun z ↦ Φ z τ) y = 0 := fun τ y ↦ by
    have hD0 : spatialCellAvg L_y (fun z ↦ ‖spatialGrad (fun w ↦ Φ w τ) z‖ ^ 2) +
        Pe ^ 2 * spatialCellAvg L_y
          (fun z ↦ (advectionOp (fun w ↦ v w τ) (fun w ↦ Φ w τ) z) ^ 2) = 0 := hD_zero τ
    have h1 := spatialCellAvg_nonneg hLy.le (fun z ↦ sq_nonneg ‖spatialGrad (fun w ↦ Φ w τ) z‖)
    have h2 := mul_nonneg (sq_nonneg Pe) (spatialCellAvg_nonneg hLy.le
      (fun z ↦ sq_nonneg (advectionOp (fun w ↦ v w τ) (fun w ↦ Φ w τ) z)))
    have havg0 : spatialCellAvg L_y (fun z ↦ ‖spatialGrad (fun w ↦ Φ w τ) z‖ ^ 2) = 0 := by
      linarith
    have hgrad_cont : Continuous (fun z ↦ ‖spatialGrad (fun w ↦ Φ w τ) z‖ ^ 2) := by
      have hg : Continuous (spatialGrad (fun w ↦ Φ w τ)) := by
        have heq : spatialGrad (fun w ↦ Φ w τ) = fun z ↦
            (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ partialDeriv i (fun w ↦ Φ w τ) z) := by
          ext z i; simp [spatialGrad_apply]
        rw [heq]
        exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
          (continuous_pi fun i ↦ ((hΦ_cd τ).partialDeriv (m := 1) le_rfl i).continuous)
      exact (continuous_pow 2).comp hg.norm
    have hgrad_per : IsSpatiallyPeriodic L_y (fun z ↦ ‖spatialGrad (fun w ↦ Φ w τ) z‖ ^ 2) :=
      isSpatiallyPeriodic_iff.mpr fun z j ↦ by
        rw [isSpatiallyPeriodic_iff.mp (hΦ_sp τ).spatialGrad z j]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((spatialCellAvg_eq_zero_iff_of_nonneg hLy hgrad_cont hgrad_per
        (fun _ ↦ sq_nonneg _)).mp havg0 y))
  have hspatial_const : ∀ τ z₁ z₂, Φ z₁ τ = Φ z₂ τ := fun τ z₁ z₂ ↦
    const_of_spatialGrad_eq_zero ((hΦ_cd τ).differentiable two_ne_zero) (hgrad_zero τ) z₁ z₂
  have hdt_zero : ∀ z τ, deriv (fun s ↦ Φ z s) τ = 0 := fun z τ ↦ by
    have hfn : (fun w ↦ Φ w τ) = fun _ ↦ Φ z τ := funext fun w ↦ hspatial_const τ w z
    have hΔ0 : (Δ (fun w ↦ Φ w τ)) z = 0 := by
      rw [hfn, congrFun (laplacian_const (c := Φ z τ)) z]; rfl
    have hadv0 : advectionOp (fun w ↦ v w τ)
        (advectionOp (fun w ↦ v w τ) (fun w ↦ Φ w τ)) z = 0 := by
      rw [hfn, show advectionOp (fun w ↦ v w τ) (fun _ ↦ Φ z τ) = 0 from
        funext (advectionOp_const _ (Φ z τ)), advectionOp_zero_right]
    have hk := hker z τ
    rw [homogCellOp_apply, hΔ0, hadv0] at hk
    linarith
  exact (is_const_of_deriv_eq_zero (fun s ↦ hΦ_dt y₁ s) (hdt_zero y₁) τ₁ τ₂).trans
    (hspatial_const τ₂ y₁ y₂)

/-- **$O(\epsilon^{-2})$ Cell-Operator Rigidity (Initial-Value Case, Section 6.1, lines 515–520)**:
if a smooth spatially-periodic solution of $\mathcal{L}\Phi = 0$ satisfies $\Phi(\mathbf{y}, 0) =
c_0$ for all $\mathbf{y}$, then $\Phi(\mathbf{y}, \tau) = c_0$ for all $\mathbf{y} \in \mathbb{R}^d$
and all $\tau \ge 0$. -/
theorem homogCellOp_rigidity_initial {d : ℕ} {L_y : ℝ} (hLy : 0 < L_y) (Pe : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {c₀ : ℝ}
    (hv_per : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ v y τ))
    (hv_cd : ∀ τ, ContDiff ℝ 1 (fun y ↦ v y τ))
    (hdiv : ∀ y τ, spatialDiv (fun z ↦ v z τ) y = 0) (hΦ_cont : Continuous (Function.uncurry Φ))
    (hΦ_dt : ∀ y τ, DifferentiableAt ℝ (fun s ↦ Φ y s) τ)
    (hΦ_dt_cont : Continuous (Function.uncurry fun y τ ↦ deriv (fun s ↦ Φ y s) τ))
    (hΦ_sp : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ Φ y τ))
    (hΦ_cd : ∀ τ, ContDiff ℝ 2 (fun y ↦ Φ y τ))
    (hker : ∀ y τ, homogCellOp Pe v Φ y τ = 0) (hinit : ∀ y, Φ y 0 = c₀)
    (y : EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : 0 ≤ τ) : Φ y τ = c₀ := by
  let Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun z s ↦ Φ z s - c₀
  have hΨ_cont : Continuous (Function.uncurry Ψ) := hΦ_cont.sub continuous_const
  have hΨ_dt : ∀ z s, DifferentiableAt ℝ (fun u ↦ Ψ z u) s := fun z s ↦
    (hΦ_dt z s).sub (differentiableAt_const c₀)
  have hΨ_dt_cont : Continuous (Function.uncurry fun z s ↦ deriv (fun u ↦ Ψ z u) s) := by
    have heq : (Function.uncurry fun z s ↦ deriv (fun u ↦ Ψ z u) s) =
        Function.uncurry fun z s ↦ deriv (fun u ↦ Φ z u) s :=
      funext fun ⟨z, s⟩ ↦ ((hΦ_dt z s).hasDerivAt.sub_const c₀).deriv
    rwa [heq]
  have hΨ_sp : ∀ s, IsSpatiallyPeriodic L_y (fun z ↦ Ψ z s) := fun s ↦
    (hΦ_sp s).sub (IsSpatiallyPeriodic.const L_y c₀)
  have hΨ_cd : ∀ s, ContDiff ℝ 2 (fun z ↦ Ψ z s) := fun s ↦ (hΦ_cd s).sub contDiff_const
  have hΨ_ker : ∀ z s, homogCellOp Pe v Ψ z s = 0 := fun z s ↦ by
    have hsub : Ψ = fun w u ↦ Φ w u + (-c₀) := by ext w u; dsimp only [Ψ]; ring
    rw [hsub, homogCellOp_add Pe v (Φ₁ := Φ) (Φ₂ := fun _ _ ↦ -c₀)
      ((hv_cd s).differentiable one_ne_zero) (hΦ_dt z s) (differentiableAt_const _)
      (hΦ_cd s) contDiff_const, homogCellOp_const, hker z s, add_zero]
  let E : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * spatialCellAvg L_y (fun z ↦ (Ψ z s) ^ 2)
  have hE_deriv := hasDerivAt_spatialCellAvg_sq_of_homogCellOp_eq_zero hLy.le Pe hv_per hv_cd hdiv
    hΨ_cont hΨ_dt hΨ_dt_cont hΨ_sp hΨ_cd hΨ_ker
  have hE_anti : Antitone E := by
    refine antitone_of_deriv_nonpos (fun s ↦ (hE_deriv s).differentiableAt) fun s ↦ ?_
    rw [(hE_deriv s).deriv]
    have h1 := spatialCellAvg_nonneg hLy.le (fun z ↦ sq_nonneg ‖spatialGrad (fun w ↦ Ψ w s) z‖)
    have h2 := mul_nonneg (sq_nonneg Pe) (spatialCellAvg_nonneg hLy.le
      (fun z ↦ sq_nonneg (advectionOp (fun w ↦ v w s) (fun w ↦ Ψ w s) z)))
    linarith
  have hE0 : E 0 = 0 := by
    dsimp only [E, Ψ]
    rw [show (fun z ↦ (Φ z 0 - c₀) ^ 2) = 0 from funext fun z ↦ by simp [hinit z],
      spatialCellAvg_zero, mul_zero]
  have hEτ_le : E τ ≤ 0 := hE0 ▸ hE_anti hτ
  have hEτ_ge : 0 ≤ E τ :=
    mul_nonneg (by norm_num) (spatialCellAvg_nonneg hLy.le fun _ ↦ sq_nonneg _)
  have havg0 : spatialCellAvg L_y (fun z ↦ (Ψ z τ) ^ 2) = 0 := by
    dsimp only [E] at hEτ_le hEτ_ge; linarith
  have hsq0 := (spatialCellAvg_eq_zero_iff_of_nonneg hLy
    ((continuous_pow 2).comp (hΨ_cd τ).continuous)
    ((hΨ_sp τ).mul (hΨ_sp τ) |> fun h ↦ by simpa [sq] using h) (fun _ ↦ sq_nonneg _)).mp havg0 y
  have hΨ0 : Ψ y τ = 0 := sq_eq_zero_iff.mp hsq0
  dsimp only [Ψ] at hΨ0; linarith

/-- **$O(\epsilon^{-1})$ Cell Problem (Section 6.1, Equation (41), )**:
a vector field $\boldsymbol{\theta} : \mathrm{Fin}\,d \to \mathbb{R}^d \to \mathbb{R} \to
\mathbb{R}$ solves the cell problem for `(Pe, v)` if for each $i \in \mathrm{Fin}\,d$,
$\mathcal{L}\theta_i(\mathbf{y}, \tau) = \mathrm{Pe}^2 (\mathbf{v}(\mathbf{y}, \tau) \cdot
\nabla_{\mathbf{y}}) v_i(\mathbf{y}, \tau)$ and $\theta_i(\mathbf{y}, 0) = 0$. -/
structure SolvesCellProblem {d : ℕ} (Pe : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop where
  cell_eq : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) (τ : ℝ),
    homogCellOp Pe v (θ i) y τ = Pe ^ 2 * advectionOp (fun z ↦ v z τ) (fun z ↦ v z τ i) y
  init_eq : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)), θ i y 0 = 0

/-- **Zero-mean preservation of cell-problem solutions (Section 6.1, line 535)**:
if $\boldsymbol{\theta}$ solves the cell problem with $\theta_i(\mathbf{y}, 0) = 0$ for a
spatially $L_y$-periodic divergence-free velocity field $\mathbf{v}$, then
$\langle \theta_i(\cdot, \tau) \rangle_{\mathbf{y}} = 0$ for all $\tau$. -/
theorem spatialCellAvg_eq_zero_of_solvesCellProblem {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y) (Pe : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv_per : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ v y τ))
    (hv_cd : ∀ τ, ContDiff ℝ 1 (fun y ↦ v y τ))
    (hdiv : ∀ y τ, spatialDiv (fun z ↦ v z τ) y = 0) (hsol : SolvesCellProblem Pe v θ)
    (hθ_cont : ∀ i, Continuous (Function.uncurry (θ i)))
    (hθ_dt : ∀ i y τ, DifferentiableAt ℝ (fun s ↦ θ i y s) τ)
    (hθ_dt_cont : ∀ i, Continuous (Function.uncurry fun y τ ↦ deriv (fun s ↦ θ i y s) τ))
    (hθ_sp : ∀ i τ, IsSpatiallyPeriodic L_y (fun y ↦ θ i y τ))
    (hθ_cd : ∀ i τ, ContDiff ℝ 2 (fun y ↦ θ i y τ)) (i : Fin d) (τ : ℝ) :
    spatialCellAvg L_y (fun y ↦ θ i y τ) = 0 := by
  let m : ℝ → ℝ := fun s ↦ spatialCellAvg L_y (fun y ↦ θ i y s)
  have hm_deriv : ∀ s, HasDerivAt m 0 s := fun s ↦ by
    have h1 := hasDerivAt_spatialCellAvg L_y (hθ_cont i) (hθ_dt_cont i)
      (fun y u ↦ (hθ_dt i y u).hasDerivAt) s
    have h2 : spatialCellAvg L_y (fun y ↦ deriv (fun u ↦ θ i y u) s) = 0 := by
      rw [← spatialCellAvg_homogCellOp hLy Pe s (hv_per s) (hv_cd s) (fun y ↦ hdiv y s)
        (hθ_sp i s) (hθ_cd i s) ((hθ_dt_cont i).comp (continuous_id.prodMk continuous_const)),
        show (fun y ↦ homogCellOp Pe v (θ i) y s) =
          fun y ↦ Pe ^ 2 * advectionOp (fun z ↦ v z s) (fun z ↦ v z s i) y from
          funext fun y ↦ hsol.cell_eq i y s,
        spatialCellAvg_const_mul,
        spatialCellAvg_selfAdvection_eq_zero hLy (hv_per s) (hv_cd s) (fun y ↦ hdiv y s) i,
        mul_zero]
    rwa [h2] at h1
  have hm_const : m τ = m 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hm_deriv s).differentiableAt) (fun s ↦ (hm_deriv s).deriv) τ 0
  have hm0 : m 0 = 0 := by
    dsimp only [m]
    rw [show (fun y ↦ θ i y 0) = 0 from funext (hsol.init_eq i), spatialCellAvg_zero]
  exact hm_const.trans hm0

theorem spaceTimeCellAvg_eq_zero_of_solvesCellProblem_zero_init {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y)
    (L_τ Pe : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv_per : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ v y τ))
    (hv_cd : ∀ τ, ContDiff ℝ 1 (fun y ↦ v y τ))
    (hdiv : ∀ y τ, spatialDiv (fun z ↦ v z τ) y = 0) (hsol : SolvesCellProblem Pe v θ)
    (hθ_cont : ∀ i, Continuous (Function.uncurry (θ i)))
    (hθ_dt : ∀ i y τ, DifferentiableAt ℝ (fun s ↦ θ i y s) τ)
    (hθ_dt_cont : ∀ i, Continuous (Function.uncurry fun y τ ↦ deriv (fun s ↦ θ i y s) τ))
    (hθ_sp : ∀ i τ, IsSpatiallyPeriodic L_y (fun y ↦ θ i y τ))
    (hθ_cd : ∀ i τ, ContDiff ℝ 2 (fun y ↦ θ i y τ)) (i : Fin d) :
    spaceTimeCellAvg L_y L_τ (θ i) = 0 := by
  rw [spaceTimeCellAvg_apply]
  simp_rw [spatialCellAvg_eq_zero_of_solvesCellProblem hLy Pe hv_per hv_cd hdiv hsol
    hθ_cont hθ_dt hθ_dt_cont hθ_sp hθ_cd i]; simp

/-- First-order multiscale corrector ansatz
$\Psi_1(\mathbf{x}, \mathbf{y}, t, \tau) = \boldsymbol{\theta}(\mathbf{y}, \tau) \cdot
\nabla_{\mathbf{x}}\Psi_0(\mathbf{x}, t) + C(\mathbf{x}, t)$ (Section 6.1, line 530). -/
def firstOrderCorrectorAnsatz {d : ℕ} (θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ψ₀ C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin d)) (t τ : ℝ) : ℝ :=
  (∑ i : Fin d, θ i y τ * partialDeriv i (fun z ↦ Ψ₀ z t) x) + C x t

theorem firstOrderCorrectorAnsatz_def {d : ℕ} (θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ψ₀ C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : firstOrderCorrectorAnsatz θ Ψ₀ C =
      fun x y t τ ↦ (∑ i : Fin d, θ i y τ * partialDeriv i (fun z ↦ Ψ₀ z t) x) + C x t := by rfl

@[simp, grind =]
theorem firstOrderCorrectorAnsatz_apply {d : ℕ} (θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ψ₀ C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin d)) (t τ : ℝ) :
    firstOrderCorrectorAnsatz θ Ψ₀ C x y t τ =
      (∑ i : Fin d, θ i y τ * partialDeriv i (fun z ↦ Ψ₀ z t) x) + C x t := by rfl

/-- **$O(\epsilon^{-1})$ Corrector Verification (Section 6.1, Equation (40) $\Leftarrow$ Equation
(41))**: when $\boldsymbol{\theta}$ solves `SolvesCellProblem Pe v θ`,
$\Psi_1 = \boldsymbol{\theta} \cdot \nabla_{\mathbf{x}}\Psi_0 + C(\mathbf{x}, t)$ satisfies
$\mathcal{L}\Psi_1 = \mathrm{Pe}^2 (\mathbf{v}\cdot\nabla_{\mathbf{y}})(\mathbf{v}\cdot
\nabla_{\mathbf{x}}\Psi_0)$ for every $(\mathbf{x}, \mathbf{y}, t, \tau)$. -/
theorem homogCellOp_firstOrderCorrectorAnsatz {d : ℕ} (Pe : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (Ψ₀ C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (hsol : SolvesCellProblem Pe v θ)
    (hv : ∀ τ, Differentiable ℝ (fun z ↦ v z τ))
    (hθ_dt : ∀ i y τ, DifferentiableAt ℝ (fun s ↦ θ i y s) τ)
    (hθ_cd : ∀ i τ, ContDiff ℝ 2 (fun z ↦ θ i z τ))
    (x y : EuclideanSpace ℝ (Fin d)) (t τ : ℝ) :
    homogCellOp Pe v (fun z s ↦ firstOrderCorrectorAnsatz θ Ψ₀ C x z t s) y τ =
      Pe ^ 2 * advectionOp (fun z ↦ v z τ)
        (fun z ↦ advectionOp (fun _ ↦ v z τ) (fun w ↦ Ψ₀ w t) x) y := by
  let g : Fin d → ℝ := fun i ↦ partialDeriv i (fun w ↦ Ψ₀ w t) x
  have hfirst_eq : (fun z s ↦ firstOrderCorrectorAnsatz θ Ψ₀ C x z t s) =
      fun z s ↦ (∑ i : Fin d, g i * θ i z s) + C x t := by
    ext z s; simp only [firstOrderCorrectorAnsatz_apply, g, mul_comm]
  have hsum_dt : DifferentiableAt ℝ (fun u ↦ ∑ i : Fin d, g i * θ i y u) τ :=
    DifferentiableAt.fun_sum fun i _ ↦ (hθ_dt i y τ).const_mul (g i)
  have hsum_y : ContDiff ℝ 2 (fun z ↦ ∑ i : Fin d, g i * θ i z τ) :=
    ContDiff.sum fun i _ ↦ (contDiff_const (c := g i)).mul (hθ_cd i τ)
  rw [hfirst_eq, homogCellOp_add Pe v (hv τ) hsum_dt (differentiableAt_const _) hsum_y
      contDiff_const, homogCellOp_const, add_zero,
    homogCellOp_finset_sum_const_mul Finset.univ Pe v g (hv τ) (fun i _ ↦ hθ_dt i y τ)
      (fun i _ ↦ hθ_cd i τ)]
  simp_rw [hsol.cell_eq]
  have hinner : (fun z ↦ advectionOp (fun _ ↦ v z τ) (fun w ↦ Ψ₀ w t) x) =
      fun z ↦ ∑ i : Fin d, g i * v z τ i := by
    ext z; rw [advectionOp_eq_sum_partialDeriv]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner, advectionOp_finset_sum_const_mul Finset.univ (fun z ↦ v z τ) g
    (f := fun i z ↦ v z τ i)
    (fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp y (hv τ y)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end CellOperatorAndProblem

/-! ### Section 6.1.5: $O(\epsilon^0)$ Solvability and Effective Diffusivity Tensor $\Lambda_d$ -/

section EffectiveDiffusivity

/-- **Effective Diffusivity Tensor $\Lambda_d$ (Section 6.1, Equation (43),
)**:
$(\Lambda_d)_{i, j} = \delta_{i, j} + \mathrm{Pe}^2 \langle v_i v_j + v_i (\mathbf{v} \cdot
\nabla_{\mathbf{y}}) \theta_j \rangle_{\mathbf{y}, \tau}$. -/
def effectiveDiffusivityMatrix {d : ℕ} (L_y L_τ Pe : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.of fun i j ↦ Pe ^ 2 * spaceTimeCellAvg L_y L_τ
    (fun y τ ↦ v y τ i * v y τ j + v y τ i * advectionOp (fun z ↦ v z τ) (fun z ↦ θ j z τ) y)

theorem effectiveDiffusivityMatrix_def {d : ℕ} (L_y L_τ Pe : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    effectiveDiffusivityMatrix L_y L_τ Pe v θ = (1 : Matrix (Fin d) (Fin d) ℝ) +
      Matrix.of fun i j ↦ Pe ^ 2 * spaceTimeCellAvg L_y L_τ
        (fun y τ ↦ v y τ i * v y τ j +
          v y τ i * advectionOp (fun z ↦ v z τ) (fun z ↦ θ j z τ) y) := by rfl

@[simp, grind =]
theorem effectiveDiffusivityMatrix_apply {d : ℕ} (L_y L_τ Pe : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (i j : Fin d) :
    effectiveDiffusivityMatrix L_y L_τ Pe v θ i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j +
      Pe ^ 2 * spaceTimeCellAvg L_y L_τ
        (fun y τ ↦ v y τ i * v y τ j +
          v y τ i * advectionOp (fun z ↦ v z τ) (fun z ↦ θ j z τ) y) := by rfl

/-- Constant-coefficient anisotropic diffusion operator
$\nabla_{\mathbf{x}} \cdot (\Lambda_d \nabla_{\mathbf{x}} \Psi) =
\sum_{i, j=1}^d (\Lambda_d)_{i, j} \partial_{x_i} \partial_{x_j} \Psi$. -/
def anisotropicDiffusionOp {d : ℕ} (Λ : Matrix (Fin d) (Fin d) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, Λ i j * partialDeriv i (partialDeriv j Ψ) x

theorem anisotropicDiffusionOp_def {d : ℕ} (Λ : Matrix (Fin d) (Fin d) ℝ) :
    anisotropicDiffusionOp Λ =
      fun Ψ x ↦ ∑ i : Fin d, ∑ j : Fin d, Λ i j * partialDeriv i (partialDeriv j Ψ) x := by rfl

@[simp, grind =]
theorem anisotropicDiffusionOp_apply {d : ℕ} (Λ : Matrix (Fin d) (Fin d) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    anisotropicDiffusionOp Λ Ψ x =
      ∑ i : Fin d, ∑ j : Fin d, Λ i j * partialDeriv i (partialDeriv j Ψ) x := by rfl

/-- Divergence form $\nabla_{\mathbf{x}} \cdot (\Lambda_d \nabla_{\mathbf{x}} \Psi)$ agrees with
`anisotropicDiffusionOp Λ Ψ` on $C^2$ scalar fields. -/
theorem spatialDiv_matrix_spatialGrad_eq_anisotropicDiffusionOp {d : ℕ}
    (Λ : Matrix (Fin d) (Fin d) ℝ) {Ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hΨ : ContDiffAt ℝ 2 Ψ x) :
    spatialDiv (fun z ↦ Λ.toEuclideanLin (spatialGrad Ψ z)) x =
      anisotropicDiffusionOp Λ Ψ x := by
  rw [spatialDiv_apply, anisotropicDiffusionOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (fun z ↦ (Λ.toEuclideanLin (spatialGrad Ψ z)) i) =
      fun z ↦ ∑ j : Fin d, Λ i j * partialDeriv j Ψ z := by
    ext z; change (Λ.mulVec (spatialGrad Ψ z).ofLp) i = _
    simp [Matrix.mulVec, dotProduct, spatialGrad_apply]
  rw [hcoord, partialDeriv_finset_sum_const_mul Finset.univ i (Λ i)
    (fun j _ ↦ (hΨ.partialDeriv (m := 1) (by norm_num) j).differentiableAt (by norm_num))]

/-- Right-hand side of the $O(\epsilon^0)$ equation (Section 6.1, Equation (42), lines 538–539). -/
def orderTwoRhs {d : ℕ} (Pe : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (Ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ψ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (t τ : ℝ) : ℝ :=
  -deriv (fun s ↦ Ψ₀ x s) t + (Δ (fun z ↦ Ψ₀ z t)) x +
    Pe ^ 2 * advectionOp (fun _ ↦ v y τ)
      (fun z ↦ advectionOp (fun _ ↦ v y τ) (fun w ↦ Ψ₀ w t) z) x +
    2 * (∑ i : Fin d, partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ Ψ₁ z w t τ) y) x) +
    Pe ^ 2 * advectionOp (fun _ ↦ v y τ)
      (fun z ↦ advectionOp (fun w ↦ v w τ) (fun w ↦ Ψ₁ z w t τ) y) x +
    Pe ^ 2 * advectionOp (fun w ↦ v w τ)
      (fun w ↦ advectionOp (fun _ ↦ v w τ) (fun z ↦ Ψ₁ z w t τ) x) y

@[simp, grind =]
theorem orderTwoRhs_apply {d : ℕ} (Pe : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (Ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ψ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (t τ : ℝ) :
    orderTwoRhs Pe v Ψ₀ Ψ₁ x y t τ =
      -deriv (fun s ↦ Ψ₀ x s) t + (Δ (fun z ↦ Ψ₀ z t)) x +
        Pe ^ 2 * advectionOp (fun _ ↦ v y τ)
          (fun z ↦ advectionOp (fun _ ↦ v y τ) (fun w ↦ Ψ₀ w t) z) x +
        2 * (∑ i : Fin d, partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ Ψ₁ z w t τ) y) x) +
        Pe ^ 2 * advectionOp (fun _ ↦ v y τ)
          (fun z ↦ advectionOp (fun w ↦ v w τ) (fun w ↦ Ψ₁ z w t τ) y) x +
        Pe ^ 2 * advectionOp (fun w ↦ v w τ)
          (fun w ↦ advectionOp (fun _ ↦ v w τ) (fun z ↦ Ψ₁ z w t τ) x) y := by rfl

/-- **$O(\epsilon^0)$ Fredholm Solvability $\iff$ Effective Diffusion Equation (Section 6.1,
Equations (42)–(43))**: substituting $\Psi_1 = \boldsymbol{\theta} \cdot \nabla_{\mathbf{x}}\Psi_0
+ C(\mathbf{x}, t)$ into the $O(\epsilon^0)$ right-hand side and taking the space-time cell
average yields $\langle \mathrm{RHS}_2 \rangle_{\mathbf{y}, \tau} =
\nabla_{\mathbf{x}}\cdot(\Lambda_d \nabla_{\mathbf{x}}\Psi_0) - \partial_t \Psi_0$. -/
theorem spaceTimeCellAvg_orderTwoRhs_eq {d : ℕ} {L_y L_τ : ℝ} (hLy : 0 < L_y) (hLτ : 0 < L_τ)
    (Pe : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Ψ₀ C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hv_cont : Continuous (Function.uncurry v))
    (hv_sp : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ v y τ))
    (hv_cd : ∀ τ, ContDiff ℝ 1 (fun y ↦ v y τ))
    (hdiv : ∀ y τ, spatialDiv (fun z ↦ v z τ) y = 0)
    (hθ_sp : ∀ j τ, IsSpatiallyPeriodic L_y (fun y ↦ θ j y τ))
    (hθ_cd : ∀ j τ, ContDiff ℝ 2 (fun y ↦ θ j y τ))
    (hθ_grad_cont : ∀ j i, Continuous (Function.uncurry fun y τ ↦
      partialDeriv i (fun z ↦ θ j z τ) y))
    (hΨ₀_cd : ∀ t, ContDiff ℝ 2 (fun x ↦ Ψ₀ x t)) (hC_cd : ∀ t, ContDiff ℝ 1 (fun x ↦ C x t))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceTimeCellAvg L_y L_τ
        (fun y τ ↦ orderTwoRhs Pe v Ψ₀ (firstOrderCorrectorAnsatz θ Ψ₀ C) x y t τ) =
      anisotropicDiffusionOp (effectiveDiffusivityMatrix L_y L_τ Pe v θ) (fun z ↦ Ψ₀ z t) x -
        deriv (fun s ↦ Ψ₀ x s) t := by
  let Ψ₁ := firstOrderCorrectorAnsatz θ Ψ₀ C
  let H : Fin d → Fin d → ℝ := fun i j ↦ partialDeriv i (partialDeriv j (fun w ↦ Ψ₀ w t)) x
  have hadv_const_v : ∀ u : EuclideanSpace ℝ (Fin d),
      advectionOp (fun _ ↦ u) (fun z ↦ advectionOp (fun _ ↦ u) (fun w ↦ Ψ₀ w t) z) x =
        ∑ i : Fin d, ∑ j : Fin d, u i * u j * H i j := fun u ↦ by
    rw [advectionOp_self_comp (differentiableAt_const u) (hΨ₀_cd t).contDiffAt]; simp [H]
  have hΨ₁_y_pd : ∀ i z y τ, partialDeriv i (fun w ↦ Ψ₁ z w t τ) y =
      ∑ j : Fin d, partialDeriv j (fun w ↦ Ψ₀ w t) z * partialDeriv i (fun w ↦ θ j w τ) y := by
    intro i z y τ
    have heq : (fun w ↦ Ψ₁ z w t τ) =
        fun w ↦ (∑ j : Fin d, partialDeriv j (fun u ↦ Ψ₀ u t) z * θ j w τ) + C z t := by
      ext w; simp [Ψ₁, mul_comm]
    have hd_sum : DifferentiableAt ℝ
        (fun w ↦ ∑ j : Fin d, partialDeriv j (fun u ↦ Ψ₀ u t) z * θ j w τ) y :=
      DifferentiableAt.fun_sum fun j _ ↦ ((hθ_cd j τ).differentiable two_ne_zero y).const_mul _
    rw [heq, partialDeriv_add i hd_sum (differentiableAt_const _), partialDeriv_const, add_zero,
      partialDeriv_finset_sum_const_mul Finset.univ i _
        (fun j _ ↦ (hθ_cd j τ).differentiable two_ne_zero y)]
  have hterm3_eq : ∀ y τ,
      (∑ i : Fin d, partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ Ψ₁ z w t τ) y) x) =
        ∑ i : Fin d, ∑ j : Fin d, H i j * partialDeriv i (fun w ↦ θ j w τ) y := fun y τ ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (fun z ↦ partialDeriv i (fun w ↦ Ψ₁ z w t τ) y) =
        fun z ↦ ∑ j : Fin d, partialDeriv i (fun w ↦ θ j w τ) y *
          partialDeriv j (fun w ↦ Ψ₀ w t) z := by
      ext z; rw [hΨ₁_y_pd i z y τ]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [heq, partialDeriv_finset_sum_const_mul Finset.univ i _
      (fun j _ ↦ ((hΨ₀_cd t).partialDeriv (m := 1) le_rfl j).differentiable one_ne_zero x)]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hterm4_eq : ∀ y τ,
      advectionOp (fun _ ↦ v y τ)
        (fun z ↦ advectionOp (fun w ↦ v w τ) (fun w ↦ Ψ₁ z w t τ) y) x =
        ∑ i : Fin d, ∑ j : Fin d,
          v y τ i * advectionOp (fun w ↦ v w τ) (fun w ↦ θ j w τ) y * H i j := fun y τ ↦ by
    have hinner : (fun z ↦ advectionOp (fun w ↦ v w τ) (fun w ↦ Ψ₁ z w t τ) y) =
        fun z ↦ ∑ j : Fin d, advectionOp (fun w ↦ v w τ) (fun w ↦ θ j w τ) y *
          partialDeriv j (fun w ↦ Ψ₀ w t) z := by
      ext z
      have heq : (fun w ↦ Ψ₁ z w t τ) =
          fun w ↦ (∑ j : Fin d, partialDeriv j (fun u ↦ Ψ₀ u t) z * θ j w τ) + C z t := by
        ext w; simp [Ψ₁, mul_comm]
      have hd_sum : DifferentiableAt ℝ
          (fun w ↦ ∑ j : Fin d, partialDeriv j (fun u ↦ Ψ₀ u t) z * θ j w τ) y :=
        DifferentiableAt.fun_sum fun j _ ↦ ((hθ_cd j τ).differentiable two_ne_zero y).const_mul _
      rw [heq, advectionOp_add _ hd_sum (differentiableAt_const _), advectionOp_const, add_zero,
        advectionOp_finset_sum_const_mul Finset.univ _ _
          (fun j _ ↦ (hθ_cd j τ).differentiable two_ne_zero y)]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hinner, advectionOp_finset_sum_const_mul Finset.univ (fun _ ↦ v y τ) _
      (fun j _ ↦ ((hΨ₀_cd t).partialDeriv (m := 1) le_rfl j).differentiable one_ne_zero x)]
    have hexp : ∀ j : Fin d, advectionOp (fun _ ↦ v y τ) (partialDeriv j (fun w ↦ Ψ₀ w t)) x =
        ∑ i : Fin d, v y τ i * H i j := fun j ↦ advectionOp_eq_sum_partialDeriv _ _ x
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hΨ₁_x_cd : ∀ τ, ContDiff ℝ 1
      (fun w ↦ advectionOp (fun _ ↦ v w τ) (fun z ↦ Ψ₁ z w t τ) x) := fun τ ↦ by
    have hfn : (fun w ↦ advectionOp (fun _ ↦ v w τ) (fun z ↦ Ψ₁ z w t τ) x) =
        fun w ↦ ∑ i : Fin d, v w τ i *
          ((∑ j : Fin d, θ j w τ * H i j) + partialDeriv i (fun u ↦ C u t) x) := by
      ext w; rw [advectionOp_eq_sum_partialDeriv]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (v w τ i * ·) ?_
      have heq : (fun z ↦ Ψ₁ z w t τ) =
          fun z ↦ (∑ j : Fin d, θ j w τ * partialDeriv j (fun u ↦ Ψ₀ u t) z) + C z t := rfl
      have hd_sum : DifferentiableAt ℝ
          (fun z ↦ ∑ j : Fin d, θ j w τ * partialDeriv j (fun u ↦ Ψ₀ u t) z) x :=
        DifferentiableAt.fun_sum fun j _ ↦
          (((hΨ₀_cd t).partialDeriv (m := 1) le_rfl j).differentiable one_ne_zero x).const_mul _
      rw [heq, partialDeriv_add i hd_sum ((hC_cd t).differentiable one_ne_zero x),
        partialDeriv_finset_sum_const_mul Finset.univ i _
          (fun j _ ↦ ((hΨ₀_cd t).partialDeriv (m := 1) le_rfl j).differentiable one_ne_zero x)]
    rw [hfn]
    exact ContDiff.sum fun i _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hv_cd τ)).mul
      ((ContDiff.sum fun j _ ↦
        ((hθ_cd j τ).of_le (by norm_num)).mul contDiff_const).add contDiff_const)
  have hΨ₁_x_per : ∀ τ, IsSpatiallyPeriodic L_y
      (fun w ↦ advectionOp (fun _ ↦ v w τ) (fun z ↦ Ψ₁ z w t τ) x) := fun τ ↦ by
    rw [isSpatiallyPeriodic_iff]; intro y k
    have hΨ₁_eq : (fun z ↦ Ψ₁ z (y + L_y • EuclideanSpace.single k 1) t τ) =
        fun z ↦ Ψ₁ z y t τ := by
      ext z; simp only [Ψ₁, firstOrderCorrectorAnsatz_apply]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [isSpatiallyPeriodic_iff.mp (hθ_sp j τ) y k]
    rw [isSpatiallyPeriodic_iff.mp (hv_sp τ) y k, hΨ₁_eq]
  let K : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
    fun i j y τ ↦ v y τ i * v y τ j + v y τ i * advectionOp (fun z ↦ v z τ) (fun z ↦ θ j z τ) y
  have hslice : ∀ τ, spatialCellAvg L_y (fun y ↦ orderTwoRhs Pe v Ψ₀ Ψ₁ x y t τ) =
      (-deriv (fun s ↦ Ψ₀ x s) t + (Δ (fun z ↦ Ψ₀ z t)) x) +
        Pe ^ 2 * ∑ i : Fin d, ∑ j : Fin d, H i j * spatialCellAvg L_y (fun y ↦ K i j y τ) := by
    intro τ
    have hvi_cont : ∀ i : Fin d, Continuous (fun y ↦ v y τ i) := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hv_cd τ).continuous
    have hadvθ_cont : ∀ j : Fin d, Continuous (advectionOp (fun w ↦ v w τ) (fun w ↦ θ j w τ)) :=
      fun j ↦ continuous_advectionOp (hv_cd τ).continuous ((hθ_cd j τ).of_le (by norm_num))
    have hK_cont : ∀ i j, Continuous (fun y ↦ K i j y τ) := fun i j ↦
      (continuous_mul.comp ((hvi_cont i).prodMk (hvi_cont j))).add
        (continuous_mul.comp ((hvi_cont i).prodMk (hadvθ_cont j)))
    have hterm5_cont : Continuous (fun y ↦ Pe ^ 2 * advectionOp (fun w ↦ v w τ)
        (fun w ↦ advectionOp (fun _ ↦ v w τ) (fun z ↦ Ψ₁ z w t τ) x) y) :=
      continuous_const.mul (continuous_advectionOp (hv_cd τ).continuous (hΨ₁_x_cd τ))
    have hterm3_cont : Continuous (fun y ↦ 2 *
        (∑ i : Fin d, partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ Ψ₁ z w t τ) y) x)) := by
      simp_rw [hterm3_eq _ τ]
      exact continuous_const.mul (continuous_sum_aux Finset.univ fun i _ ↦
        continuous_sum_aux Finset.univ fun j _ ↦
          continuous_const.mul (((hθ_cd j τ).partialDeriv (m := 1) le_rfl i).continuous))
    have hcomb_cont : Continuous (fun y ↦ Pe ^ 2 *
        ∑ i : Fin d, ∑ j : Fin d, H i j * K i j y τ) :=
      continuous_const.mul (continuous_sum_aux Finset.univ fun i _ ↦
        continuous_sum_aux Finset.univ fun j _ ↦ continuous_const.mul (hK_cont i j))
    have hc_a : Continuous (fun _ : EuclideanSpace ℝ (Fin d) ↦
        -deriv (fun s ↦ Ψ₀ x s) t + (Δ (fun z ↦ Ψ₀ z t)) x) := continuous_const
    have hc_ab : Continuous (fun y ↦ (-deriv (fun s ↦ Ψ₀ x s) t + (Δ (fun z ↦ Ψ₀ z t)) x) +
        Pe ^ 2 * ∑ i : Fin d, ∑ j : Fin d, H i j * K i j y τ) := hc_a.add hcomb_cont
    have hc_abc : Continuous (fun y ↦ ((-deriv (fun s ↦ Ψ₀ x s) t + (Δ (fun z ↦ Ψ₀ z t)) x) +
        Pe ^ 2 * ∑ i : Fin d, ∑ j : Fin d, H i j * K i j y τ) +
        2 * ∑ i : Fin d, partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ Ψ₁ z w t τ) y) x) :=
      hc_ab.add hterm3_cont
    have hfn : (fun y ↦ orderTwoRhs Pe v Ψ₀ Ψ₁ x y t τ) =
        fun y ↦ (((-deriv (fun s ↦ Ψ₀ x s) t + (Δ (fun z ↦ Ψ₀ z t)) x) +
          Pe ^ 2 * ∑ i : Fin d, ∑ j : Fin d, H i j * K i j y τ) +
          2 * (∑ i : Fin d, partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ Ψ₁ z w t τ) y) x)) +
          Pe ^ 2 * advectionOp (fun w ↦ v w τ)
            (fun w ↦ advectionOp (fun _ ↦ v w τ) (fun z ↦ Ψ₁ z w t τ) x) y := by
      ext y; rw [orderTwoRhs_apply, hadv_const_v (v y τ), hterm4_eq y τ]
      have hcomb : (∑ i : Fin d, ∑ j : Fin d, v y τ i * v y τ j * H i j) +
          (∑ i : Fin d, ∑ j : Fin d,
            v y τ i * advectionOp (fun w ↦ v w τ) (fun w ↦ θ j w τ) y * H i j) =
          ∑ i : Fin d, ∑ j : Fin d, H i j * K i j y τ := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp only [K]; ring
      linear_combination Pe ^ 2 * hcomb
    rw [hfn, spatialCellAvg_add L_y hc_abc hterm5_cont,
      spatialCellAvg_add L_y hc_ab hterm3_cont,
      spatialCellAvg_add L_y hc_a hcomb_cont,
      spatialCellAvg_const hLy]
    have hHθ_cont : ∀ i j : Fin d,
        Continuous (fun y ↦ H i j * partialDeriv i (fun w ↦ θ j w τ) y) := fun i j ↦
      continuous_const.mul (((hθ_cd j τ).partialDeriv (m := 1) le_rfl i).continuous)
    have hHK_ycont : ∀ i j : Fin d, Continuous (fun y ↦ H i j * K i j y τ) := fun i j ↦
      continuous_const.mul (hK_cont i j)
    have hzero3 : spatialCellAvg L_y (fun y ↦ 2 *
        (∑ i : Fin d, partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ Ψ₁ z w t τ) y) x)) = 0 := by
      simp_rw [hterm3_eq _ τ]
      rw [spatialCellAvg_const_mul, spatialCellAvg_sum Finset.univ L_y
        (fun i _ ↦ continuous_sum_aux Finset.univ fun j _ ↦ hHθ_cont i j)]
      have hz : (∑ i : Fin d, spatialCellAvg L_y
          (fun y ↦ ∑ j : Fin d, H i j * partialDeriv i (fun w ↦ θ j w τ) y)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [spatialCellAvg_sum Finset.univ L_y (fun j _ ↦ hHθ_cont i j)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [spatialCellAvg_const_mul,
          spatialCellAvg_partialDeriv_eq_zero hLy.le i (hθ_sp j τ)
            ((hθ_cd j τ).of_le (by norm_num)), mul_zero]
      rw [hz, mul_zero]
    have hzero5 : spatialCellAvg L_y (fun y ↦ Pe ^ 2 * advectionOp (fun w ↦ v w τ)
        (fun w ↦ advectionOp (fun _ ↦ v w τ) (fun z ↦ Ψ₁ z w t τ) x) y) = 0 := by
      rw [spatialCellAvg_const_mul,
        spatialCellAvg_advectionOp_eq_zero hLy.le (hv_sp τ) (hv_cd τ) (fun y ↦ hdiv y τ)
          (hΨ₁_x_per τ) (hΨ₁_x_cd τ), mul_zero]
    rw [hzero3, hzero5, add_zero, add_zero, spatialCellAvg_const_mul,
      spatialCellAvg_sum Finset.univ L_y (fun i _ ↦ continuous_sum_aux Finset.univ fun j _ ↦
        hHK_ycont i j)]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [spatialCellAvg_sum Finset.univ L_y (fun j _ ↦ hHK_ycont i j)]
    exact Finset.sum_congr rfl fun j _ ↦ spatialCellAvg_const_mul L_y _ _
  have hvi_jcont : ∀ i : Fin d, Continuous (Function.uncurry fun y τ ↦ v y τ i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv_cont
  have hK_jcont : ∀ i j : Fin d, Continuous (Function.uncurry (K i j)) := fun i j ↦ by
    have hadv_j : Continuous (Function.uncurry fun y τ ↦
        advectionOp (fun z ↦ v z τ) (fun z ↦ θ j z τ) y) := by
      have heq : (Function.uncurry fun y τ ↦ advectionOp (fun z ↦ v z τ) (fun z ↦ θ j z τ) y) =
          fun p ↦ ∑ k : Fin d, v p.1 p.2 k * partialDeriv k (fun z ↦ θ j z p.2) p.1 := by
        ext ⟨y, τ⟩; dsimp only [Function.uncurry]; exact advectionOp_eq_sum_partialDeriv _ _ y
      rw [heq]
      exact continuous_sum_aux Finset.univ fun k _ ↦
        continuous_mul.comp ((hvi_jcont k).prodMk (hθ_grad_cont j k))
    exact (continuous_mul.comp ((hvi_jcont i).prodMk (hvi_jcont j))).add
      (continuous_mul.comp ((hvi_jcont i).prodMk hadv_j))
  have hslice_eq : (fun τ ↦ spatialCellAvg L_y
        (fun y ↦ orderTwoRhs Pe v Ψ₀ (firstOrderCorrectorAnsatz θ Ψ₀ C) x y t τ)) =
      fun τ ↦ (-deriv (fun s ↦ Ψ₀ x s) t + (Δ (fun z ↦ Ψ₀ z t)) x) +
        Pe ^ 2 * ∑ i : Fin d, ∑ j : Fin d, H i j * spatialCellAvg L_y (fun y ↦ K i j y τ) :=
    funext hslice
  rw [spaceTimeCellAvg_apply, hslice_eq]
  have hHK_tcont : ∀ i j : Fin d,
      Continuous (fun τ ↦ H i j * spatialCellAvg L_y (fun y ↦ K i j y τ)) := fun i j ↦
    continuous_const.mul (continuous_spatialCellAvg L_y (hK_jcont i j))
  have hcont_big : Continuous (fun τ ↦ Pe ^ 2 *
      ∑ i : Fin d, ∑ j : Fin d, H i j * spatialCellAvg L_y (fun y ↦ K i j y τ)) :=
    continuous_const.mul (continuous_sum_aux Finset.univ fun i _ ↦
      continuous_sum_aux Finset.univ fun j _ ↦ hHK_tcont i j)
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 L_τ)
      (hcont_big.intervalIntegrable 0 L_τ),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral_sum_aux Finset.univ 0 L_τ (fun i _ ↦
      continuous_sum_aux Finset.univ fun j _ ↦ hHK_tcont i j)]
  have hinner_int : ∀ i : Fin d,
      (∫ τ in (0 : ℝ)..L_τ, ∑ j : Fin d, H i j * spatialCellAvg L_y (fun y ↦ K i j y τ)) =
        ∑ j : Fin d, H i j * ∫ τ in (0 : ℝ)..L_τ, spatialCellAvg L_y (fun y ↦ K i j y τ) := by
    intro i
    rw [intervalIntegral_sum_aux Finset.univ 0 L_τ (fun j _ ↦ hHK_tcont i j)]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  simp_rw [hinner_int]
  rw [anisotropicDiffusionOp_apply]
  have hdiag : (Δ (fun z ↦ Ψ₀ z t)) x =
      ∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j * H i j := by
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (hΨ₀_cd t).contDiffAt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [H]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsplit_aniso : (∑ i : Fin d, ∑ j : Fin d,
        effectiveDiffusivityMatrix L_y L_τ Pe v θ i j * H i j) =
      (Δ (fun z ↦ Ψ₀ z t)) x +
        Pe ^ 2 * ∑ i : Fin d, ∑ j : Fin d, H i j * spaceTimeCellAvg L_y L_τ (K i j) := by
    rw [hdiag, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [effectiveDiffusivityMatrix_apply]; dsimp only [K]; ring
  change L_τ⁻¹ * _ = (∑ i : Fin d, ∑ j : Fin d,
    effectiveDiffusivityMatrix L_y L_τ Pe v θ i j * H i j) - deriv (fun s ↦ Ψ₀ x s) t
  rw [hsplit_aniso, mul_add]
  have hLτ0 : L_τ ≠ 0 := hLτ.ne'
  have hfirst_c : L_τ⁻¹ * (L_τ * (-deriv (fun s ↦ Ψ₀ x s) t + (Δ (fun z ↦ Ψ₀ z t)) x)) =
      (Δ (fun z ↦ Ψ₀ z t)) x - deriv (fun s ↦ Ψ₀ x s) t := by field_simp [hLτ0]; ring
  have hsecond_c : L_τ⁻¹ * (Pe ^ 2 * ∑ i : Fin d, ∑ j : Fin d,
        H i j * ∫ τ in (0 : ℝ)..L_τ, spatialCellAvg L_y (fun y ↦ K i j y τ)) =
      Pe ^ 2 * ∑ i : Fin d, ∑ j : Fin d, H i j * spaceTimeCellAvg L_y L_τ (K i j) := by
    rw [← mul_assoc, mul_comm L_τ⁻¹ (Pe ^ 2), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [spaceTimeCellAvg_apply]; ring
  rw [hfirst_c, hsecond_c]; ring

/-- Equivalence of the $O(\epsilon^0)$ Fredholm solvability condition with the effective diffusion
equation $\partial_t \Psi_0 = \nabla_{\mathbf{x}}\cdot(\Lambda_d \nabla_{\mathbf{x}}\Psi_0)$
(Section 6.1, Equations (42)–(43)). -/
theorem solvability_orderZero_iff_effectiveDiffusion {d : ℕ} {L_y L_τ : ℝ}
    (hLy : 0 < L_y) (hLτ : 0 < L_τ) (Pe : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Ψ₀ C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hv_cont : Continuous (Function.uncurry v))
    (hv_sp : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ v y τ))
    (hv_cd : ∀ τ, ContDiff ℝ 1 (fun y ↦ v y τ))
    (hdiv : ∀ y τ, spatialDiv (fun z ↦ v z τ) y = 0)
    (hθ_sp : ∀ j τ, IsSpatiallyPeriodic L_y (fun y ↦ θ j y τ))
    (hθ_cd : ∀ j τ, ContDiff ℝ 2 (fun y ↦ θ j y τ))
    (hθ_grad_cont : ∀ j i, Continuous (Function.uncurry fun y τ ↦
      partialDeriv i (fun z ↦ θ j z τ) y))
    (hΨ₀_cd : ∀ t, ContDiff ℝ 2 (fun x ↦ Ψ₀ x t)) (hC_cd : ∀ t, ContDiff ℝ 1 (fun x ↦ C x t))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceTimeCellAvg L_y L_τ
        (fun y τ ↦ orderTwoRhs Pe v Ψ₀ (firstOrderCorrectorAnsatz θ Ψ₀ C) x y t τ) = 0 ↔
      deriv (fun s ↦ Ψ₀ x s) t =
        anisotropicDiffusionOp (effectiveDiffusivityMatrix L_y L_τ Pe v θ) (fun z ↦ Ψ₀ z t) x := by
  rw [spaceTimeCellAvg_orderTwoRhs_eq hLy hLτ Pe hv_cont hv_sp hv_cd hdiv
    hθ_sp hθ_cd hθ_grad_cont hΨ₀_cd hC_cd x t, sub_eq_zero, eq_comm]

end EffectiveDiffusivity

end Papers.arxiv_2202_11223
