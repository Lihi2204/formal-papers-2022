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

public import Papers.arxiv_2202_11223.HomogenizationHierarchy

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Enhanced Diffusivity Coercivity, Multiscale Residual, and $N$-Point Periodic Homogenization

This module completes Section 6.1 (`MomentClosure.tex` lines 491–597, Equations (35), (37), and
(43)–(48)) of Jared C. Bronski, Lingyun Ding, and Richard M. McLaughlin, *"Correlation function
of a random scalar field evolving with a rapidly fluctuating Gaussian process"*
(`arXiv:2202.11223v1`), under standard Lean axioms.

## Main declarations & source correspondence

- Section 6.1 (`MomentClosure.tex` lines 491–507, 544–551, Eqs. (35), (37), (43)):
  `effectiveDiffusivityMatrix_quadForm_eq`, `effectiveDiffusivityMatrix_quadForm_ge` (enhanced
  diffusivity $\boldsymbol{\xi}^T \Lambda_d \boldsymbol{\xi} \ge \lVert\boldsymbol{\xi}\rVert^2$);
  `multiscaleAnsatz3`, `spaceTimeCellAvg_multiscaleAnsatz3`, `rescaledMomentResidual`,
  `rescaledMomentResidual_multiscaleAnsatz3`, `rescaledMomentResidual_multiscaleAnsatz3_isBigO`
  ($O(\epsilon)$ PDE residual bound); `obliqueFlow2D`,
  `obliqueFlow2D_cellProblem_and_effectiveDiffusivity` (non-shear 2D periodic witness).
- Section 6.1 (`MomentClosure.tex` lines 553–577, Eqs. (44)–(46), ):
  `nPointPeriodicVelocity`, `swapConfigSlots`, `nPointCellCorrector`,
  `nPointCellCorrector_slotZero_swap`, `solvesCellProblem_nPointCellCorrector`,
  `solvesCellProblem_nPointCellCorrector_two`. Note: display Eq. (45) (lines 564, 566) writes
  $\mathrm{Pe}$ instead of $\mathrm{Pe}^2$ inside $\mathcal{L}$, whereas line 519 defines
  $\mathcal{L}$ with $\mathrm{Pe}^2$; `SolvesCellProblem` uses `homogCellOp Pe w` from line 519.
- Section 6.1 (`MomentClosure.tex` lines 578–597, Eqs. (47)–(48) and unsteady shear flow):
  `effectiveDiffusivityMatrix_nPoint_diag`, `effectiveDiffusivityMatrix_nPoint_diag_two_entries`,
  `effectiveDiffusivityMatrix_nPoint_offDiag`, `printedEq47OffDiagEntry`,
  `effectiveDiffusivityMatrix_nPoint_offDiag_eq_printedEq47_of_steady`, `periodicShear2D`,
  `solvesCellProblem_zero_periodicShear2D`, `eq_zero_of_solvesCellProblem_periodicShear2D`,
  `effectiveDiffusivityMatrix_nPoint_periodicShear2D`,
  `printed_eq47_offDiag_discrepancy_unsteadyShear`.

## Formalization Notes

- Section 6.1, display Eq. (47) (`MomentClosure.tex` lines 580–585, `arXiv:2202.11223v1`): for
  $i \neq j$, all $N$ slots share the single fast time $\tau = t/\epsilon^2$ with independent
  spatial variables $\mathbf{y}_1, \dots, \mathbf{y}_N \in [0, L_y]^2$, so spatial Fubini
  factorization occurs inside the $\tau$-integral (`effectiveDiffusivityMatrix_nPoint_offDiag`).
  This agrees with printed Eq. (47) when steady
  (`effectiveDiffusivityMatrix_nPoint_offDiag_eq_printedEq47_of_steady`), whereas on the smooth
  $1$-periodic divergence-free unsteady shear $\mathbf{w}(\mathbf{y},\tau) = (\cos(2\pi\tau), 0)$
  ($\mathrm{Pe} \neq 0$, $N = 2$), printed Eq. (47) gives $0$ while the true entry (matching line
  596) is $\mathrm{Pe}^2 / 2 \neq 0$ (`printed_eq47_offDiag_discrepancy_unsteadyShear`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11223

open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open TauCeti PaperLib.Analysis.PDE
open scoped ContDiff Interval Matrix RealInnerProductSpace Topology

section PrivateHelpers

private lemma continuous_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma partialDeriv_const_mul_eq {d : ℕ} (c : ℝ) (i : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun z ↦ c * f z) x = c * partialDeriv i f x := by
  rw [show (fun z ↦ c * f z) = c • f by ext z; simp [Pi.smul_apply], partialDeriv_apply,
    fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul, ← partialDeriv_apply]

private lemma partialDeriv_finset_sum_const_mul {d : ℕ} {ι : Type*} (s : Finset ι) (i : Fin d)
    (c : ι → ℝ) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) :
    partialDeriv i (fun z ↦ ∑ j ∈ s, c j * f j z) x = ∑ j ∈ s, c j * partialDeriv i (f j) x := by
  rw [partialDeriv_sum s (f := fun j z ↦ c j * f j z) i (fun j hj ↦ (hf j hj).const_mul (c j))]
  exact Finset.sum_congr rfl fun j _ ↦ partialDeriv_const_mul_eq (c j) i (f j) x

private lemma advectionOp_finset_sum_const_mul {d : ℕ} {ι : Type*} (s : Finset ι)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) :
    advectionOp v (fun z ↦ ∑ j ∈ s, c j * f j z) x = ∑ j ∈ s, c j * advectionOp v (f j) x := by
  rw [advectionOp_eq_sum_partialDeriv]
  simp_rw [partialDeriv_finset_sum_const_mul s _ c hf, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [advectionOp_eq_sum_partialDeriv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma laplacian_const_mul_at {d : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f y) :
    (Δ (fun z ↦ c * f z)) y = c * (Δ f) y := by
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (contDiffAt_const.mul hf),
    laplacian_eq_sum_partialDeriv_of_contDiffAt hf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [funext (partialDeriv_const_mul_eq c i f), partialDeriv_const_mul_eq]

private lemma laplacian_add_at {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    (Δ (fun z ↦ f z + g z)) y = (Δ f) y + (Δ g) y := by
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (hf.add hg),
    laplacian_eq_sum_partialDeriv_of_contDiffAt hf,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : partialDeriv i (fun z ↦ f z + g z) =ᶠ[𝓝 y]
      fun z ↦ partialDeriv i f z + partialDeriv i g z := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz hgz
    exact partialDeriv_add i (hfz.differentiableAt two_ne_zero) (hgz.differentiableAt two_ne_zero)
  rw [partialDeriv_congr_nhds i hpi, partialDeriv_add i
    ((hf.partialDeriv (m := 1) le_rfl i).differentiableAt one_ne_zero)
    ((hg.partialDeriv (m := 1) le_rfl i).differentiableAt one_ne_zero)]

private lemma continuous_laplacian_of_contDiff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  change Continuous fun y ↦ (Δ f) y
  rw [funext fun y ↦ laplacian_eq_sum_partialDeriv_of_contDiffAt hf.contDiffAt]
  exact continuous_sum_aux Finset.univ fun i _ ↦
    ((hf.partialDeriv (m := 1) le_rfl i).partialDeriv (m := 0) le_rfl i).continuous

private lemma contDiff_one_advectionOp {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 1 v) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (advectionOp v f) := by
  rw [funext (advectionOp_eq_sum_partialDeriv v f)]
  exact ContDiff.sum fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv).mul (hf.partialDeriv (m := 1) le_rfl i)

private lemma continuous_advectionOp {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Continuous v) (hf : ContDiff ℝ 1 f) :
    Continuous (advectionOp v f) := by
  rw [funext (advectionOp_eq_sum_partialDeriv v f)]
  exact continuous_sum_aux Finset.univ fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv).mul
      (hf.partialDeriv (m := 0) le_rfl i).continuous

private lemma differentiableAt_advectionOp {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hv : Differentiable ℝ v) (hf : ContDiff ℝ 2 f) : DifferentiableAt ℝ (advectionOp v f) x := by
  rw [funext (advectionOp_eq_sum_partialDeriv v f)]
  exact DifferentiableAt.fun_sum fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x (hv x)).mul
      ((hf.partialDeriv (m := 1) le_rfl i).differentiable one_ne_zero x)

private lemma hasDerivAt_sq_aux {g : ℝ → ℝ} {τ : ℝ} (hg : DifferentiableAt ℝ g τ) :
    HasDerivAt (fun s ↦ (g s) ^ 2) (2 * g τ * deriv g τ) τ := by
  convert (hasDerivAt_pow 2 (g τ)).comp τ hg.hasDerivAt using 1 <;> [rfl; norm_num]

end PrivateHelpers

/-! ### Enhanced-Diffusivity Coercivity, Multiscale Residual, and Non-Shear 2D Witness -/

section SingleSpaceCoercivityAndResidual

/-- **Enhanced-Diffusivity Quadratic-Form Identity**: for any space-time periodic solution
$\boldsymbol{\theta}$ of `SolvesCellProblem Pe v θ` and any direction
$\boldsymbol{\xi} \in \mathbb{R}^d$, $\boldsymbol{\xi}^T \Lambda_d \boldsymbol{\xi} =
\lVert \boldsymbol{\xi} \rVert^2 + \langle \lVert \nabla_{\mathbf{y}} \phi_{\boldsymbol{\xi}}
\rVert^2 \rangle_{\mathbf{y}, \tau} + \mathrm{Pe}^2 \langle (\mathbf{v}\cdot\boldsymbol{\xi} +
(\mathbf{v}\cdot\nabla_{\mathbf{y}}) \phi_{\boldsymbol{\xi}})^2 \rangle_{\mathbf{y}, \tau}$,
where $\phi_{\boldsymbol{\xi}}(\mathbf{y}, \tau) = \sum_j \xi_j \theta_j(\mathbf{y}, \tau)$. -/
theorem effectiveDiffusivityMatrix_quadForm_eq {d : ℕ} {L_y : ℝ}
    (hLy : 0 < L_y) (L_τ Pe : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hv_cont : Continuous (Function.uncurry v))
    (hv_sp : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ v y τ))
    (hv_cd : ∀ τ, ContDiff ℝ 1 (fun y ↦ v y τ))
    (hdiv : ∀ y τ, spatialDiv (fun z ↦ v z τ) y = 0) (hsol : SolvesCellProblem Pe v θ)
    (hθ_cont : ∀ j, Continuous (Function.uncurry (θ j)))
    (hθ_dt : ∀ j y τ, DifferentiableAt ℝ (fun s ↦ θ j y s) τ)
    (hθ_dt_cont : ∀ j, Continuous (Function.uncurry fun y τ ↦ deriv (fun s ↦ θ j y s) τ))
    (hθ_sp : ∀ j τ, IsSpatiallyPeriodic L_y (fun y ↦ θ j y τ))
    (hθ_tm : ∀ j y, IsTemporallyPeriodic L_τ (fun τ ↦ θ j y τ))
    (hθ_cd : ∀ j τ, ContDiff ℝ 2 (fun y ↦ θ j y τ))
    (hθ_grad_cont : ∀ j i, Continuous (Function.uncurry fun y τ ↦
      partialDeriv i (fun z ↦ θ j z τ) y)) (ξ : EuclideanSpace ℝ (Fin d)) :
    let φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y τ ↦ ∑ j : Fin d, ξ j * θ j y τ
    (∑ i : Fin d, ∑ j : Fin d, ξ i * effectiveDiffusivityMatrix L_y L_τ Pe v θ i j * ξ j) =
      ‖ξ‖ ^ 2 + spaceTimeCellAvg L_y L_τ (fun y τ ↦ ‖spatialGrad (fun z ↦ φ z τ) y‖ ^ 2) +
        Pe ^ 2 * spaceTimeCellAvg L_y L_τ
          (fun y τ ↦ (⟪v y τ, ξ⟫_ℝ + advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) ^ 2) := by
  intro φ
  have hφ_cont : Continuous (Function.uncurry φ) :=
    continuous_sum_aux Finset.univ fun j _ ↦ continuous_const.mul (hθ_cont j)
  have hφ_dt : ∀ y τ, DifferentiableAt ℝ (fun s ↦ φ y s) τ := fun y τ ↦
    DifferentiableAt.fun_sum fun j _ ↦ (hθ_dt j y τ).const_mul (ξ j)
  have hφ_dt_cont : Continuous (Function.uncurry fun y τ ↦ deriv (fun s ↦ φ y s) τ) := by
    rw [show (Function.uncurry fun y τ ↦ deriv (fun s ↦ φ y s) τ) =
      fun p ↦ ∑ j : Fin d, ξ j * deriv (fun s ↦ θ j p.1 s) p.2 from funext fun ⟨y, τ⟩ ↦
        (HasDerivAt.fun_sum fun j _ ↦ (hθ_dt j y τ).hasDerivAt.const_mul (ξ j)).deriv]
    exact continuous_sum_aux Finset.univ fun j _ ↦ continuous_const.mul (hθ_dt_cont j)
  have hφ_sp : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ φ y τ) := fun τ ↦
    isSpatiallyPeriodic_iff.mpr fun y k ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [isSpatiallyPeriodic_iff.mp (hθ_sp j τ) y k]
  have hφ_tm : ∀ y, IsTemporallyPeriodic L_τ (fun τ ↦ φ y τ) := fun y ↦
    isTemporallyPeriodic_iff.mpr fun τ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [isTemporallyPeriodic_iff.mp (hθ_tm j y) τ]
  have hφ_cd : ∀ τ, ContDiff ℝ 2 (fun y ↦ φ y τ) := fun τ ↦
    ContDiff.sum fun j _ ↦ (contDiff_const : ContDiff ℝ 2 fun _ ↦ ξ j).mul (hθ_cd j τ)
  have hφ_cell : ∀ y τ, homogCellOp Pe v φ y τ =
      Pe ^ 2 * advectionOp (fun z ↦ v z τ) (fun z ↦ ⟪v z τ, ξ⟫_ℝ) y := fun y τ ↦ by
    change homogCellOp Pe v (fun z u ↦ ∑ j : Fin d, ξ j * θ j z u) y τ = _
    rw [homogCellOp_finset_sum_const_mul Finset.univ Pe v (fun j ↦ ξ j)
      ((hv_cd τ).differentiable one_ne_zero) (fun j _ ↦ hθ_dt j y τ) (fun j _ ↦ hθ_cd j τ)]
    simp_rw [hsol.cell_eq]
    have hinner_eq : (fun z ↦ ⟪v z τ, ξ⟫_ℝ) = fun z ↦ ∑ j : Fin d, ξ j * v z τ j := by
      ext z; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
    rw [hinner_eq, advectionOp_finset_sum_const_mul Finset.univ (fun z ↦ v z τ) (fun j ↦ ξ j)
      (f := fun j z ↦ v z τ j) (fun j _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp y
        ((hv_cd τ).differentiable one_ne_zero y)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hvi_jcont : ∀ i : Fin d, Continuous (Function.uncurry fun y τ ↦ v y τ i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv_cont
  have hvξ_jcont : Continuous (Function.uncurry fun y τ ↦ ⟪v y τ, ξ⟫_ℝ) :=
    Continuous.inner hv_cont continuous_const
  have hadvφ_eq : ∀ y τ, advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y =
      ∑ j : Fin d, ξ j * advectionOp (fun z ↦ v z τ) (fun z ↦ θ j z τ) y := fun y τ ↦
    advectionOp_finset_sum_const_mul Finset.univ (fun z ↦ v z τ) (fun j ↦ ξ j)
      (fun j _ ↦ (hθ_cd j τ).differentiable two_ne_zero y)
  have hadv_j_cont : ∀ j : Fin d, Continuous (Function.uncurry fun y τ ↦
      advectionOp (fun z ↦ v z τ) (fun z ↦ θ j z τ) y) := fun j ↦ by
    rw [show (Function.uncurry fun y τ ↦ advectionOp (fun z ↦ v z τ) (fun z ↦ θ j z τ) y) =
      fun p ↦ ∑ k : Fin d, v p.1 p.2 k * partialDeriv k (fun z ↦ θ j z p.2) p.1 from funext
        fun ⟨y, τ⟩ ↦ advectionOp_eq_sum_partialDeriv (fun z ↦ v z τ) (fun z ↦ θ j z τ) y]
    exact continuous_sum_aux Finset.univ fun k _ ↦ (hvi_jcont k).mul (hθ_grad_cont j k)
  have hadvφ_jcont : Continuous (Function.uncurry fun y τ ↦
      advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) := by
    rw [show (Function.uncurry fun y τ ↦ advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) =
      fun p ↦ ∑ j : Fin d, ξ j * advectionOp (fun z ↦ v z p.2) (fun z ↦ θ j z p.2) p.1 from
        funext fun ⟨y, τ⟩ ↦ hadvφ_eq y τ]
    exact continuous_sum_aux Finset.univ fun j _ ↦ continuous_const.mul (hadv_j_cont j)
  have hgradφ_jcont : Continuous (Function.uncurry fun y τ ↦
      ‖spatialGrad (fun z ↦ φ z τ) y‖ ^ 2) := by
    have heq : (Function.uncurry fun y τ ↦ ‖spatialGrad (fun z ↦ φ z τ) y‖ ^ 2) =
        fun p ↦ ∑ k : Fin d, (∑ j : Fin d, ξ j * partialDeriv k (fun z ↦ θ j z p.2) p.1) ^ 2 := by
      ext ⟨y, τ⟩; dsimp only [Function.uncurry]; rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs, spatialGrad_apply]
      exact congrArg (· ^ 2) (partialDeriv_finset_sum_const_mul Finset.univ k (fun j ↦ ξ j)
        (fun j _ ↦ (hθ_cd j τ).differentiable two_ne_zero y))
    rw [heq]; exact continuous_sum_aux Finset.univ fun k _ ↦
      (continuous_sum_aux Finset.univ fun j _ ↦ continuous_const.mul (hθ_grad_cont j k)).pow 2
  have henergy :
      spaceTimeCellAvg L_y L_τ (fun y τ ↦ ‖spatialGrad (fun z ↦ φ z τ) y‖ ^ 2) +
        Pe ^ 2 * spaceTimeCellAvg L_y L_τ
          (fun y τ ↦ (advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) ^ 2) =
      -Pe ^ 2 * spaceTimeCellAvg L_y L_τ
        (fun y τ ↦ ⟪v y τ, ξ⟫_ℝ * advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) := by
    have hslice : ∀ τ,
        spatialCellAvg L_y (fun y ↦ φ y τ * deriv (fun s ↦ φ y s) τ) +
          spatialCellAvg L_y (fun y ↦ ‖spatialGrad (fun z ↦ φ z τ) y‖ ^ 2) +
          Pe ^ 2 * spatialCellAvg L_y
            (fun y ↦ (advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) ^ 2) =
        -Pe ^ 2 * spatialCellAvg L_y
          (fun y ↦ ⟪v y τ, ξ⟫_ℝ * advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) := fun τ ↦ by
      have hφτ_cont : Continuous (fun y ↦ φ y τ) := (hφ_cd τ).continuous
      have hdt_cont : Continuous (fun y ↦ deriv (fun s ↦ φ y s) τ) :=
        hφ_dt_cont.comp (continuous_id.prodMk continuous_const)
      have hΔ_cont : Continuous fun y ↦ (Δ (fun z ↦ φ z τ)) y :=
        continuous_laplacian_of_contDiff (hφ_cd τ)
      have hadv2_cont : Continuous (fun y ↦ Pe ^ 2 * (φ y τ * advectionOp (fun z ↦ v z τ)
          (advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ)) y)) :=
        continuous_const.mul (hφτ_cont.mul (continuous_advectionOp (hv_cd τ).continuous
          (contDiff_one_advectionOp (hv_cd τ) (hφ_cd τ))))
      have hlhs : spatialCellAvg L_y (fun y ↦ φ y τ * homogCellOp Pe v φ y τ) =
          spatialCellAvg L_y (fun y ↦ φ y τ * deriv (fun s ↦ φ y s) τ) +
            spatialCellAvg L_y (fun y ↦ ‖spatialGrad (fun z ↦ φ z τ) y‖ ^ 2) +
            Pe ^ 2 * spatialCellAvg L_y
              (fun y ↦ (advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) ^ 2) := by
        have hm_dt : Continuous fun y ↦ φ y τ * deriv (fun s ↦ φ y s) τ := hφτ_cont.mul hdt_cont
        have hm_Δ : Continuous fun y ↦ φ y τ * (Δ (fun z ↦ φ z τ)) y := hφτ_cont.mul hΔ_cont
        have hm_sub : Continuous fun y ↦ φ y τ * deriv (fun s ↦ φ y s) τ -
            φ y τ * (Δ (fun z ↦ φ z τ)) y := hm_dt.sub hm_Δ
        have hfn : (fun y ↦ φ y τ * homogCellOp Pe v φ y τ) = fun y ↦
            (φ y τ * deriv (fun s ↦ φ y s) τ - φ y τ * (Δ (fun z ↦ φ z τ)) y) -
              Pe ^ 2 * (φ y τ * advectionOp (fun z ↦ v z τ)
                (advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ)) y) :=
          funext fun y ↦ by rw [homogCellOp_apply]; ring
        rw [hfn, spatialCellAvg_sub L_y hm_sub hadv2_cont, spatialCellAvg_sub L_y hm_dt hm_Δ,
          spatialCellAvg_const_mul, spatialCellAvg_mul_laplacian_eq_neg_norm_spatialGrad_sq hLy.le
            (hφ_sp τ) (hφ_cd τ), spatialCellAvg_mul_advectionOp_self_eq_neg_sq hLy.le (hv_sp τ)
            (hv_cd τ) (fun y ↦ hdiv y τ) (hφ_sp τ) (hφ_cd τ)]; ring
      have hrhs : spatialCellAvg L_y (fun y ↦ φ y τ * homogCellOp Pe v φ y τ) =
          -Pe ^ 2 * spatialCellAvg L_y
            (fun y ↦ ⟪v y τ, ξ⟫_ℝ * advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) := by
        have hvξ_per : IsSpatiallyPeriodic L_y (fun z ↦ ⟪v z τ, ξ⟫_ℝ) :=
          isSpatiallyPeriodic_iff.mpr fun y k ↦ by rw [isSpatiallyPeriodic_iff.mp (hv_sp τ) y k]
        have hvξ_cd : ContDiff ℝ 1 (fun z ↦ ⟪v z τ, ξ⟫_ℝ) := by
          rw [show (fun z ↦ ⟪v z τ, ξ⟫_ℝ) = fun z ↦ ∑ j : Fin d, ξ j * v z τ j from funext fun z ↦
            by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct] ]
          exact ContDiff.sum fun j _ ↦
            contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hv_cd τ))
        rw [show (fun y ↦ φ y τ * homogCellOp Pe v φ y τ) =
            fun y ↦ Pe ^ 2 * (φ y τ * advectionOp (fun z ↦ v z τ) (fun z ↦ ⟪v z τ, ξ⟫_ℝ) y) from
            funext fun y ↦ by rw [hφ_cell y τ]; ring, spatialCellAvg_const_mul,
          spatialCellAvg_mul_advectionOp_eq_neg hLy.le (hv_sp τ) (hv_cd τ) (fun y ↦ hdiv y τ)
            (hφ_sp τ) ((hφ_cd τ).of_le (by norm_num)) hvξ_per hvξ_cd,
          show (fun y ↦ advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y * ⟪v y τ, ξ⟫_ℝ) =
            fun y ↦ ⟪v y τ, ξ⟫_ℝ * advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y from
            funext fun _ ↦ mul_comm _ _]; ring
      linarith
    have hprod_cont : Continuous (Function.uncurry fun y τ ↦ φ y τ * deriv (fun s ↦ φ y s) τ) :=
      hφ_cont.mul hφ_dt_cont
    have hdt_zero : spaceTimeCellAvg L_y L_τ (fun y τ ↦ φ y τ * deriv (fun s ↦ φ y s) τ) = 0 := by
      have hsq_cont : Continuous (Function.uncurry fun y τ ↦ (1 / 2 : ℝ) * (φ y τ) ^ 2) :=
        continuous_const.mul (hφ_cont.pow 2)
      rw [spaceTimeCellAvg_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ ↦ spatialCellAvg L_y (fun y ↦ (1 / 2 : ℝ) * (φ y τ) ^ 2))
        (f' := fun τ ↦ spatialCellAvg L_y (fun y ↦ φ y τ * deriv (fun s ↦ φ y s) τ))
        (fun τ _ ↦ hasDerivAt_spatialCellAvg L_y hsq_cont hprod_cont (fun y s ↦ by
          convert (hasDerivAt_sq_aux (hφ_dt y s)).const_mul (1 / 2 : ℝ) using 1; ring) τ)
        ((continuous_spatialCellAvg L_y hprod_cont).intervalIntegrable 0 L_τ),
        show (fun y ↦ (1 / 2 : ℝ) * (φ y L_τ) ^ 2) = fun y ↦ (1 / 2 : ℝ) * (φ y 0) ^ 2 from
          funext fun y ↦ by rw [← zero_add L_τ, isTemporallyPeriodic_iff.mp (hφ_tm y) 0],
        sub_self, mul_zero]
    have hint_eq :=
      intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := L_τ) fun τ _ ↦ hslice τ
    have hc1 := continuous_spatialCellAvg L_y hprod_cont
    have hc2 := continuous_spatialCellAvg L_y hgradφ_jcont
    have hc3 : Continuous (fun τ ↦ Pe ^ 2 * spatialCellAvg L_y
        (fun y ↦ (advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) ^ 2)) :=
      continuous_const.mul (continuous_spatialCellAvg L_y (hadvφ_jcont.pow 2))
    rw [intervalIntegral.integral_add ((hc1.fun_add hc2).intervalIntegrable 0 L_τ)
        (hc3.intervalIntegrable 0 L_τ),
      intervalIntegral.integral_add (hc1.intervalIntegrable 0 L_τ)
        (hc2.intervalIntegrable 0 L_τ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_eq
    have h1 : spaceTimeCellAvg L_y L_τ (fun y τ ↦ φ y τ * deriv (fun s ↦ φ y s) τ) +
        spaceTimeCellAvg L_y L_τ (fun y τ ↦ ‖spatialGrad (fun z ↦ φ z τ) y‖ ^ 2) +
        Pe ^ 2 * spaceTimeCellAvg L_y L_τ
          (fun y τ ↦ (advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) ^ 2) =
        -Pe ^ 2 * spaceTimeCellAvg L_y L_τ
          (fun y τ ↦ ⟪v y τ, ξ⟫_ℝ * advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) := by
      simp only [spaceTimeCellAvg_apply]; linear_combination L_τ⁻¹ * hint_eq
    linarith
  have hlhs_expand :
      (∑ i : Fin d, ∑ j : Fin d, ξ i * effectiveDiffusivityMatrix L_y L_τ Pe v θ i j * ξ j) =
        ‖ξ‖ ^ 2 + Pe ^ 2 * spaceTimeCellAvg L_y L_τ (fun y τ ↦ ⟪v y τ, ξ⟫_ℝ ^ 2 +
          ⟪v y τ, ξ⟫_ℝ * advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) := by
    have h1_part : (∑ i : Fin d, ∑ j : Fin d,
          ξ i * (1 : Matrix (Fin d) (Fin d) ℝ) i j * ξ j) = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [Real.norm_eq_abs, sq]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hij_cont : ∀ i j : Fin d, Continuous (Function.uncurry fun y τ ↦ ξ i * ξ j *
        (v y τ i * v y τ j + v y τ i * advectionOp (fun z ↦ v z τ) (fun z ↦ θ j z τ) y)) :=
      fun i j ↦ continuous_const.mul
        (((hvi_jcont i).mul (hvi_jcont j)).add ((hvi_jcont i).mul (hadv_j_cont j)))
    have h2_part : (∑ i : Fin d, ∑ j : Fin d, ξ i * (Pe ^ 2 * spaceTimeCellAvg L_y L_τ
          (fun y τ ↦ v y τ i * v y τ j +
            v y τ i * advectionOp (fun z ↦ v z τ) (fun z ↦ θ j z τ) y)) * ξ j) =
        Pe ^ 2 * spaceTimeCellAvg L_y L_τ (fun y τ ↦ ⟪v y τ, ξ⟫_ℝ ^ 2 +
          ⟪v y τ, ξ⟫_ℝ * advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) := by
      have hsum_fn : (fun y τ ↦ ⟪v y τ, ξ⟫_ℝ ^ 2 +
            ⟪v y τ, ξ⟫_ℝ * advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) =
          fun y τ ↦ ∑ i : Fin d, ∑ j : Fin d, ξ i * ξ j *
            (v y τ i * v y τ j + v y τ i * advectionOp (fun z ↦ v z τ) (fun z ↦ θ j z τ) y) := by
        ext y τ; have hdot : ⟪v y τ, ξ⟫_ℝ = ∑ i : Fin d, ξ i * v y τ i := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
        rw [hdot, hadvφ_eq y τ, sq, Finset.sum_mul, Finset.sum_mul]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_fn, spaceTimeCellAvg_sum Finset.univ L_y L_τ
        (fun i _ ↦ continuous_sum_aux Finset.univ fun j _ ↦ hij_cont i j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [spaceTimeCellAvg_sum Finset.univ L_y L_τ (fun j _ ↦ hij_cont i j), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [spaceTimeCellAvg_const_mul]; ring
    have hsplit : (∑ i : Fin d, ∑ j : Fin d,
          ξ i * effectiveDiffusivityMatrix L_y L_τ Pe v θ i j * ξ j) =
        (∑ i : Fin d, ∑ j : Fin d, ξ i * (1 : Matrix (Fin d) (Fin d) ℝ) i j * ξ j) +
        (∑ i : Fin d, ∑ j : Fin d, ξ i * (Pe ^ 2 * spaceTimeCellAvg L_y L_τ (fun y τ ↦
          v y τ i * v y τ j +
            v y τ i * advectionOp (fun z ↦ v z τ) (fun z ↦ θ j z τ) y)) * ξ j) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [effectiveDiffusivityMatrix_apply]; ring
    rw [hsplit, h1_part, h2_part]
  have hc_sq1 : Continuous (Function.uncurry fun y τ ↦ ⟪v y τ, ξ⟫_ℝ ^ 2) := hvξ_jcont.pow 2
  have hc_cross : Continuous (Function.uncurry fun y τ ↦
      ⟪v y τ, ξ⟫_ℝ * advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) := hvξ_jcont.mul hadvφ_jcont
  have hc_sq2 : Continuous (Function.uncurry fun y τ ↦
      (advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) ^ 2) := hadvφ_jcont.pow 2
  have hsq_expand : spaceTimeCellAvg L_y L_τ
        (fun y τ ↦ (⟪v y τ, ξ⟫_ℝ + advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) ^ 2) =
      spaceTimeCellAvg L_y L_τ (fun y τ ↦ ⟪v y τ, ξ⟫_ℝ ^ 2) + 2 * spaceTimeCellAvg L_y L_τ
        (fun y τ ↦ ⟪v y τ, ξ⟫_ℝ * advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) +
        spaceTimeCellAvg L_y L_τ
          (fun y τ ↦ (advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) ^ 2) := by
    have hc_2cross : Continuous (Function.uncurry fun y τ ↦
        2 * (⟪v y τ, ξ⟫_ℝ * advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y)) :=
      continuous_const.mul hc_cross
    have hc_s12 : Continuous (Function.uncurry fun y τ ↦ ⟪v y τ, ξ⟫_ℝ ^ 2 +
        2 * (⟪v y τ, ξ⟫_ℝ * advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y)) :=
      hc_sq1.add hc_2cross
    rw [show (fun y τ ↦ (⟪v y τ, ξ⟫_ℝ + advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) ^ 2) =
        fun y τ ↦ (⟪v y τ, ξ⟫_ℝ ^ 2 +
          2 * (⟪v y τ, ξ⟫_ℝ * advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y)) +
          (advectionOp (fun z ↦ v z τ) (fun z ↦ φ z τ) y) ^ 2 by ext y τ; ring,
      spaceTimeCellAvg_add L_y L_τ hc_s12 hc_sq2,
      spaceTimeCellAvg_add L_y L_τ hc_sq1 hc_2cross, spaceTimeCellAvg_const_mul]
  rw [hlhs_expand, spaceTimeCellAvg_add L_y L_τ hc_sq1 hc_cross, hsq_expand]; linarith

/-- **Enhanced-Diffusivity Coercivity**: under the hypotheses of
`effectiveDiffusivityMatrix_quadForm_eq` with $L_\tau > 0$, the effective diffusivity tensor
satisfies $\boldsymbol{\xi}^T \Lambda_d \boldsymbol{\xi} \ge \lVert \boldsymbol{\xi} \rVert^2$
for every $\boldsymbol{\xi} \in \mathbb{R}^d$. -/
theorem effectiveDiffusivityMatrix_quadForm_ge {d : ℕ} {L_y L_τ : ℝ}
    (hLy : 0 < L_y) (hLτ : 0 < L_τ) (Pe : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hv_cont : Continuous (Function.uncurry v))
    (hv_sp : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ v y τ))
    (hv_cd : ∀ τ, ContDiff ℝ 1 (fun y ↦ v y τ))
    (hdiv : ∀ y τ, spatialDiv (fun z ↦ v z τ) y = 0) (hsol : SolvesCellProblem Pe v θ)
    (hθ_cont : ∀ j, Continuous (Function.uncurry (θ j)))
    (hθ_dt : ∀ j y τ, DifferentiableAt ℝ (fun s ↦ θ j y s) τ)
    (hθ_dt_cont : ∀ j, Continuous (Function.uncurry fun y τ ↦ deriv (fun s ↦ θ j y s) τ))
    (hθ_sp : ∀ j τ, IsSpatiallyPeriodic L_y (fun y ↦ θ j y τ))
    (hθ_tm : ∀ j y, IsTemporallyPeriodic L_τ (fun τ ↦ θ j y τ))
    (hθ_cd : ∀ j τ, ContDiff ℝ 2 (fun y ↦ θ j y τ))
    (hθ_grad_cont : ∀ j i, Continuous (Function.uncurry fun y τ ↦
      partialDeriv i (fun z ↦ θ j z τ) y)) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖ξ‖ ^ 2 ≤
      ∑ i : Fin d, ∑ j : Fin d, ξ i * effectiveDiffusivityMatrix L_y L_τ Pe v θ i j * ξ j := by
  rw [effectiveDiffusivityMatrix_quadForm_eq hLy L_τ Pe hv_cont hv_sp hv_cd hdiv hsol
    hθ_cont hθ_dt hθ_dt_cont hθ_sp hθ_tm hθ_cd hθ_grad_cont ξ]
  have h1 := spaceTimeCellAvg_nonneg hLy.le hLτ.le
    (fun y τ ↦ sq_nonneg ‖spatialGrad (fun z ↦ ∑ j : Fin d, ξ j * θ j z τ) y‖)
  have h2 := mul_nonneg (sq_nonneg Pe) (spaceTimeCellAvg_nonneg hLy.le hLτ.le fun y τ ↦
    sq_nonneg (⟪v y τ, ξ⟫_ℝ + advectionOp (fun z ↦ v z τ) (fun z ↦ ∑ j : Fin d, ξ j * θ j z τ) y))
  linarith

/-- Three-term two-scale asymptotic ansatz
$\Psi^\epsilon(\mathbf{x}, t) = \Psi_0(\mathbf{x}, t) +
\epsilon \Psi_1(\mathbf{x}, \mathbf{x}/\epsilon, t, t/\epsilon^2) +
\epsilon^2 \Psi_2(\mathbf{x}, \mathbf{x}/\epsilon, t, t/\epsilon^2)$. -/
def multiscaleAnsatz3 {d : ℕ} (Ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ψ₁ Ψ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  Ψ₀ x t + ε * twoScaleEval Ψ₁ ε x t + ε ^ 2 * twoScaleEval Ψ₂ ε x t

theorem multiscaleAnsatz3_def {d : ℕ} (Ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ψ₁ Ψ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ) :
    multiscaleAnsatz3 Ψ₀ Ψ₁ Ψ₂ =
      fun ε x t ↦ Ψ₀ x t + ε * twoScaleEval Ψ₁ ε x t + ε ^ 2 * twoScaleEval Ψ₂ ε x t := by rfl

@[simp, grind =] theorem multiscaleAnsatz3_apply {d : ℕ} (Ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ψ₁ Ψ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : multiscaleAnsatz3 Ψ₀ Ψ₁ Ψ₂ ε x t =
      Ψ₀ x t + ε * twoScaleEval Ψ₁ ε x t + ε ^ 2 * twoScaleEval Ψ₂ ε x t := by rfl

/-- Space-time cell average of the three-term two-scale expansion. -/
theorem spaceTimeCellAvg_multiscaleAnsatz3 {d : ℕ} {L_y L_τ : ℝ}
    (hLy : 0 < L_y) (hLτ : 0 < L_τ) (ε : ℝ) {Ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Ψ₁ Ψ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (h₁_cont : Continuous (Function.uncurry fun y τ ↦ Ψ₁ x y t τ))
    (h₂_cont : Continuous (Function.uncurry fun y τ ↦ Ψ₂ x y t τ)) :
    spaceTimeCellAvg L_y L_τ (fun y τ ↦ Ψ₀ x t + ε * Ψ₁ x y t τ + ε ^ 2 * Ψ₂ x y t τ) =
      Ψ₀ x t + ε * spaceTimeCellAvg L_y L_τ (fun y τ ↦ Ψ₁ x y t τ) +
        ε ^ 2 * spaceTimeCellAvg L_y L_τ (fun y τ ↦ Ψ₂ x y t τ) := by
  have hc1 : Continuous (Function.uncurry fun y τ ↦ ε * Ψ₁ x y t τ) :=
    continuous_const.mul h₁_cont
  have hc2 : Continuous (Function.uncurry fun y τ ↦ ε ^ 2 * Ψ₂ x y t τ) :=
    continuous_const.mul h₂_cont
  rw [spaceTimeCellAvg_add L_y L_τ ((continuous_const : Continuous fun _ :
        EuclideanSpace ℝ (Fin d) × ℝ ↦ Ψ₀ x t).add hc1) hc2,
    spaceTimeCellAvg_add L_y L_τ (f := fun _ _ ↦ Ψ₀ x t) continuous_const hc1,
    spaceTimeCellAvg_const hLy hLτ, spaceTimeCellAvg_const_mul, spaceTimeCellAvg_const_mul]

/-- PDE residual $(\partial_t - \Delta - \mathrm{Pe}^2(\mathbf{v}^\epsilon\cdot\nabla)^2)\Psi$
of the nondimensionalized moment equation. -/
def rescaledMomentResidual {d : ℕ} (Pe ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ Ψ x s) t - homogRescaledMomentOp Pe ε v t (fun z ↦ Ψ z t) x

theorem rescaledMomentResidual_def {d : ℕ} (Pe ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    rescaledMomentResidual Pe ε v = fun Ψ x t ↦
      deriv (fun s ↦ Ψ x s) t - homogRescaledMomentOp Pe ε v t (fun z ↦ Ψ z t) x := by rfl

@[simp, grind =] theorem rescaledMomentResidual_apply {d : ℕ} (Pe ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    rescaledMomentResidual Pe ε v Ψ x t =
      deriv (fun s ↦ Ψ x s) t - homogRescaledMomentOp Pe ε v t (fun z ↦ Ψ z t) x := by rfl

/-- **Exact $\epsilon$-Power Decomposition of the 3-Term Multiscale Residual**:
if $\Psi_1$ solves the $O(\epsilon^{-1})$ cell equation and $\Psi_2$ solves the $O(\epsilon^0)$
equation $\mathcal{L}\Psi_2 = \mathrm{RHS}_2$, the PDE residual of `multiscaleAnsatz3` cancels
identically at orders $O(\epsilon^{-2})$, $O(\epsilon^{-1})$, and $O(\epsilon^0)$. -/
theorem rescaledMomentResidual_multiscaleAnsatz3 {d : ℕ} (Pe : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {Ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Ψ₁ Ψ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (hv : Differentiable ℝ (fun y ↦ v y (t / ε ^ 2)))
    (hΨ₀_t : DifferentiableAt ℝ (fun s ↦ Ψ₀ x s) t) (hΨ₀_x : ContDiff ℝ 2 (fun z ↦ Ψ₀ z t))
    (hΨ₁_t : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Ψ₁ x ((1 / ε) • x) p.1 p.2) (t, t / ε ^ 2))
    (hΨ₁_x : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Ψ₁ p.1 p.2 t (t / ε ^ 2)))
    (hΨ₂_t : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Ψ₂ x ((1 / ε) • x) p.1 p.2) (t, t / ε ^ 2))
    (hΨ₂_x : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Ψ₂ p.1 p.2 t (t / ε ^ 2)))
    (hord1 : homogCellOp Pe v (fun y τ ↦ Ψ₁ x y t τ) ((1 / ε) • x) (t / ε ^ 2) =
      Pe ^ 2 * advectionOp (fun y ↦ v y (t / ε ^ 2))
        (fun y ↦ advectionOp (fun _ ↦ v y (t / ε ^ 2)) (fun z ↦ Ψ₀ z t) x) ((1 / ε) • x))
    (hord2 : homogCellOp Pe v (fun y τ ↦ Ψ₂ x y t τ) ((1 / ε) • x) (t / ε ^ 2) =
      orderTwoRhs Pe v Ψ₀ Ψ₁ x ((1 / ε) • x) t (t / ε ^ 2)) :
    let y := (1 / ε) • x; let τ := t / ε ^ 2; let v_τ := fun z ↦ v z τ
    rescaledMomentResidual Pe ε v (multiscaleAnsatz3 Ψ₀ Ψ₁ Ψ₂ ε) x t =
      ε * (deriv (fun s ↦ Ψ₁ x y s τ) t - (Δ (fun z ↦ Ψ₁ z y t τ)) x -
        Pe ^ 2 * advectionOp (fun _ ↦ v_τ y)
          (fun z ↦ advectionOp (fun _ ↦ v_τ y) (fun w ↦ Ψ₁ w y t τ) z) x -
        2 * (∑ i : Fin d, partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ Ψ₂ z w t τ) y) x) -
        Pe ^ 2 * (advectionOp (fun _ ↦ v_τ y)
            (fun z ↦ advectionOp v_τ (fun w ↦ Ψ₂ z w t τ) y) x +
          advectionOp v_τ (fun w ↦ advectionOp (fun _ ↦ v_τ w) (fun z ↦ Ψ₂ z w t τ) x) y)) +
      ε ^ 2 * (deriv (fun s ↦ Ψ₂ x y s τ) t - (Δ (fun z ↦ Ψ₂ z y t τ)) x -
        Pe ^ 2 * advectionOp (fun _ ↦ v_τ y)
          (fun z ↦ advectionOp (fun _ ↦ v_τ y) (fun w ↦ Ψ₂ w y t τ) z) x) := by
  intro y τ v_τ
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ _).prod ((1 / ε) • ContinuousLinearMap.id ℝ _)
  let Lt : ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).prod ((ε ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ v ((1 / ε) • z) τ
  have hw_diff : Differentiable ℝ w :=
    hv.comp ((1 / ε) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).differentiable
  have hΨ₁_ts_cd : ContDiff ℝ 2 (fun z ↦ twoScaleEval Ψ₁ ε z t) := by
    simp only [twoScaleEval_apply]; exact hΨ₁_x.comp L.contDiff
  have hΨ₂_ts_cd : ContDiff ℝ 2 (fun z ↦ twoScaleEval Ψ₂ ε z t) := by
    simp only [twoScaleEval_apply]; exact hΨ₂_x.comp L.contDiff
  have hLt : Lt t = (t, τ) := by ext <;> simp [Lt, τ, div_eq_inv_mul]
  have hdt₁ : DifferentiableAt ℝ (fun s ↦ twoScaleEval Ψ₁ ε x s) t := by
    rw [show (fun s ↦ twoScaleEval Ψ₁ ε x s) = (fun p : ℝ × ℝ ↦ Ψ₁ x y p.1 p.2) ∘ Lt by
      ext s; simp [twoScaleEval_apply, y, Lt, div_eq_inv_mul] ]
    exact (hLt ▸ hΨ₁_t).comp t Lt.differentiableAt
  have hdt₂ : DifferentiableAt ℝ (fun s ↦ twoScaleEval Ψ₂ ε x s) t := by
    rw [show (fun s ↦ twoScaleEval Ψ₂ ε x s) = (fun p : ℝ × ℝ ↦ Ψ₂ x y p.1 p.2) ∘ Lt by
      ext s; simp [twoScaleEval_apply, y, Lt, div_eq_inv_mul] ]
    exact (hLt ▸ hΨ₂_t).comp t Lt.differentiableAt
  have hdt_tot : deriv (fun s ↦ multiscaleAnsatz3 Ψ₀ Ψ₁ Ψ₂ ε x s) t =
      deriv (fun s ↦ Ψ₀ x s) t + ε * deriv (fun s ↦ twoScaleEval Ψ₁ ε x s) t +
        ε ^ 2 * deriv (fun s ↦ twoScaleEval Ψ₂ ε x s) t :=
    ((hΨ₀_t.hasDerivAt.add (hdt₁.hasDerivAt.const_mul ε)).add
      (hdt₂.hasDerivAt.const_mul (ε ^ 2))).deriv
  have hΔ_tot : (Δ (fun z ↦ multiscaleAnsatz3 Ψ₀ Ψ₁ Ψ₂ ε z t)) x =
      (Δ (fun z ↦ Ψ₀ z t)) x + ε * (Δ (fun z ↦ twoScaleEval Ψ₁ ε z t)) x +
        ε ^ 2 * (Δ (fun z ↦ twoScaleEval Ψ₂ ε z t)) x := by
    have h1 := (contDiffAt_const.mul hΨ₁_ts_cd.contDiffAt : ContDiffAt ℝ 2 (fun z ↦
      ε * twoScaleEval Ψ₁ ε z t) x)
    have h2 := (contDiffAt_const.mul hΨ₂_ts_cd.contDiffAt : ContDiffAt ℝ 2 (fun z ↦
      ε ^ 2 * twoScaleEval Ψ₂ ε z t) x)
    rw [show (fun z ↦ multiscaleAnsatz3 Ψ₀ Ψ₁ Ψ₂ ε z t) =
        fun z ↦ (Ψ₀ z t + ε * twoScaleEval Ψ₁ ε z t) + ε ^ 2 * twoScaleEval Ψ₂ ε z t from rfl,
      laplacian_add_at (hΨ₀_x.contDiffAt.add h1) h2, laplacian_add_at hΨ₀_x.contDiffAt h1,
      laplacian_const_mul_at ε hΨ₁_ts_cd.contDiffAt,
      laplacian_const_mul_at (ε ^ 2) hΨ₂_ts_cd.contDiffAt]
  have hadv2_tot : advectionOp w (advectionOp w (fun z ↦ multiscaleAnsatz3 Ψ₀ Ψ₁ Ψ₂ ε z t)) x =
      advectionOp w (advectionOp w (fun z ↦ Ψ₀ z t)) x +
        ε * advectionOp w (advectionOp w (fun z ↦ twoScaleEval Ψ₁ ε z t)) x +
        ε ^ 2 * advectionOp w (advectionOp w (fun z ↦ twoScaleEval Ψ₂ ε z t)) x := by
    have hadv1 : advectionOp w (fun z ↦ multiscaleAnsatz3 Ψ₀ Ψ₁ Ψ₂ ε z t) =
        fun z ↦ (advectionOp w (fun u ↦ Ψ₀ u t) z +
          ε * advectionOp w (fun u ↦ twoScaleEval Ψ₁ ε u t) z) +
          ε ^ 2 * advectionOp w (fun u ↦ twoScaleEval Ψ₂ ε u t) z := by
      ext z; have h0d := hΨ₀_x.differentiable two_ne_zero z
      have h1d := hΨ₁_ts_cd.differentiable two_ne_zero z
      have h2d := hΨ₂_ts_cd.differentiable two_ne_zero z
      rw [show (fun u ↦ multiscaleAnsatz3 Ψ₀ Ψ₁ Ψ₂ ε u t) =
          fun u ↦ (Ψ₀ u t + ε * twoScaleEval Ψ₁ ε u t) + ε ^ 2 * twoScaleEval Ψ₂ ε u t from rfl,
        advectionOp_add w (f := fun u ↦ Ψ₀ u t + ε * twoScaleEval Ψ₁ ε u t)
          (h0d.add (h1d.const_mul ε)) (h2d.const_mul (ε ^ 2)),
        advectionOp_add w (f := fun u ↦ Ψ₀ u t) h0d (h1d.const_mul ε),
        advectionOp_const_mul w ε h1d, advectionOp_const_mul w (ε ^ 2) h2d]
    have hd0 := differentiableAt_advectionOp (x := x) hw_diff hΨ₀_x
    have hd1 := differentiableAt_advectionOp (x := x) hw_diff hΨ₁_ts_cd
    have hd2 := differentiableAt_advectionOp (x := x) hw_diff hΨ₂_ts_cd
    rw [hadv1, advectionOp_add w (f := fun z ↦ advectionOp w (fun u ↦ Ψ₀ u t) z +
          ε * advectionOp w (fun u ↦ twoScaleEval Ψ₁ ε u t) z)
        (hd0.add (hd1.const_mul ε)) (hd2.const_mul (ε ^ 2)),
      advectionOp_add w (f := advectionOp w (fun u ↦ Ψ₀ u t)) hd0 (hd1.const_mul ε),
      advectionOp_const_mul w ε hd1, advectionOp_const_mul w (ε ^ 2) hd2]
  have hadv0 : advectionOp w (advectionOp w (fun z ↦ Ψ₀ z t)) x =
      advectionOp (fun _ ↦ v_τ y) (fun z ↦ advectionOp (fun _ ↦ v_τ y) (fun u ↦ Ψ₀ u t) z) x +
        (1 / ε) * advectionOp v_τ (fun u ↦ advectionOp (fun _ ↦ v_τ u) (fun z ↦ Ψ₀ z t) x) y := by
    have h0 := advectionOp_self_twoScale (v := v) (Φ := fun z _ s _ ↦ Ψ₀ z s) (ε := ε)
      (x := x) (t := t) hv (hΨ₀_x.comp contDiff_fst)
    dsimp only at h0; simp only [twoScaleEval_apply] at h0
    have hzero_y : (fun z ↦ advectionOp v_τ (fun _ ↦ Ψ₀ z t) y) = 0 :=
      funext fun z ↦ advectionOp_const v_τ (Ψ₀ z t) y
    have hzero_yy : advectionOp v_τ (advectionOp v_τ (fun _ ↦ Ψ₀ x t)) y = 0 := by
      rw [show advectionOp v_τ (fun _ ↦ Ψ₀ x t) = 0 from funext (advectionOp_const _ _),
        advectionOp_zero_right]
    change advectionOp w (advectionOp w (fun z ↦ Ψ₀ z t)) x = _ at h0
    rw [h0, hzero_y, advectionOp_zero_right, zero_add, hzero_yy, mul_zero, add_zero]
  have hdt₁_eq : deriv (fun s ↦ twoScaleEval Ψ₁ ε x s) t =
      deriv (fun s ↦ Ψ₁ x y s τ) t + (1 / ε ^ 2) * deriv (fun s ↦ Ψ₁ x y t s) τ := by
    simp only [twoScaleEval_apply]; exact deriv_twoScale hΨ₁_t
  have hdt₂_eq : deriv (fun s ↦ twoScaleEval Ψ₂ ε x s) t =
      deriv (fun s ↦ Ψ₂ x y s τ) t + (1 / ε ^ 2) * deriv (fun s ↦ Ψ₂ x y t s) τ := by
    simp only [twoScaleEval_apply]; exact deriv_twoScale hΨ₂_t
  rw [rescaledMomentResidual_apply, homogRescaledMomentOp_apply,
    show (fun z ↦ v ((1 / ε) • z) (t / ε ^ 2)) = w from rfl, hdt_tot, hΔ_tot, hadv2_tot,
    hadv0, hdt₁_eq, hdt₂_eq, laplacian_twoScale hΨ₁_x, laplacian_twoScale hΨ₂_x,
    advectionOp_self_twoScale hv hΨ₁_x, advectionOp_self_twoScale hv hΨ₂_x]
  rw [homogCellOp_apply] at hord1 hord2; rw [orderTwoRhs_apply] at hord2
  dsimp only [y, τ, v_τ] at *; field_simp [hε]; linear_combination hord1 + ε * hord2

/-- **$O(\epsilon)$ Asymptotic PDE Residual Bound**: when the $O(\epsilon^{-1})$ and
$O(\epsilon^0)$ equations hold everywhere and the two-scale remainder coefficients are bounded on
fast space-time, the PDE residual of `multiscaleAnsatz3` is $O(\epsilon)$ as
$\epsilon \to 0^+$ (`𝓝[>] 0`). -/
theorem rescaledMomentResidual_multiscaleAnsatz3_isBigO {d : ℕ} (Pe : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {Ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Ψ₁ Ψ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (hv : ∀ τ, Differentiable ℝ (fun y ↦ v y τ))
    (hΨ₀_t : DifferentiableAt ℝ (fun s ↦ Ψ₀ x s) t) (hΨ₀_x : ContDiff ℝ 2 (fun z ↦ Ψ₀ z t))
    (hΨ₁_t : ∀ y τ, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Ψ₁ x y p.1 p.2) (t, τ))
    (hΨ₁_x : ∀ τ, ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Ψ₁ p.1 p.2 t τ))
    (hΨ₂_t : ∀ y τ, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Ψ₂ x y p.1 p.2) (t, τ))
    (hΨ₂_x : ∀ τ, ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Ψ₂ p.1 p.2 t τ))
    (hord1 : ∀ y τ, homogCellOp Pe v (fun z s ↦ Ψ₁ x z t s) y τ =
      Pe ^ 2 * advectionOp (fun z ↦ v z τ)
        (fun z ↦ advectionOp (fun _ ↦ v z τ) (fun w ↦ Ψ₀ w t) x) y)
    (hord2 : ∀ y τ, homogCellOp Pe v (fun z s ↦ Ψ₂ x z t s) y τ =
      orderTwoRhs Pe v Ψ₀ Ψ₁ x y t τ) {M₁ M₂ : ℝ}
    (hbdd₁ : ∀ y τ, |deriv (fun s ↦ Ψ₁ x y s τ) t - (Δ (fun z ↦ Ψ₁ z y t τ)) x -
        Pe ^ 2 * advectionOp (fun _ ↦ v y τ)
          (fun z ↦ advectionOp (fun _ ↦ v y τ) (fun w ↦ Ψ₁ w y t τ) z) x -
        2 * (∑ i : Fin d, partialDeriv i (fun z ↦ partialDeriv i (fun w ↦ Ψ₂ z w t τ) y) x) -
        Pe ^ 2 * (advectionOp (fun _ ↦ v y τ)
            (fun z ↦ advectionOp (fun w ↦ v w τ) (fun w ↦ Ψ₂ z w t τ) y) x +
          advectionOp (fun w ↦ v w τ)
            (fun w ↦ advectionOp (fun _ ↦ v w τ) (fun z ↦ Ψ₂ z w t τ) x) y)| ≤ M₁)
    (hbdd₂ : ∀ y τ, |deriv (fun s ↦ Ψ₂ x y s τ) t - (Δ (fun z ↦ Ψ₂ z y t τ)) x -
        Pe ^ 2 * advectionOp (fun _ ↦ v y τ)
          (fun z ↦ advectionOp (fun _ ↦ v y τ) (fun w ↦ Ψ₂ w y t τ) z) x| ≤ M₂) :
    (fun ε : ℝ ↦ rescaledMomentResidual Pe ε v (multiscaleAnsatz3 Ψ₀ Ψ₁ Ψ₂ ε) x t)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hbdd₂ 0 0)
  refine Asymptotics.IsBigO.of_bound (M₁ + M₂) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [rescaledMomentResidual_multiscaleAnsatz3 Pe hε.1.ne' x t (hv _) hΨ₀_t hΨ₀_x
    (hΨ₁_t _ _) (hΨ₁_x _) (hΨ₂_t _ _) (hΨ₂_x _) (hord1 _ _) (hord2 _ _)]
  simp only [Real.norm_eq_abs, abs_of_pos hε.1]
  have hb1 := hbdd₁ ((1 / ε) • x) (t / ε ^ 2); have hb2 := hbdd₂ ((1 / ε) • x) (t / ε ^ 2)
  have hsq_le : ε ^ 2 ≤ ε := by nlinarith [hε.1, hε.2]
  calc |ε * _ + ε ^ 2 * _| ≤ |ε * _| + |ε ^ 2 * _| := abs_add_le _ _
    _ = ε * _ + ε ^ 2 * _ := by rw [abs_mul, abs_mul, abs_pow, abs_of_pos hε.1]
    _ ≤ ε * M₁ + ε * M₂ := add_le_add (mul_le_mul_of_nonneg_left hb1 hε.1.le)
        ((mul_le_mul_of_nonneg_left hb2 (sq_nonneg ε)).trans
          (mul_le_mul_of_nonneg_right hsq_le hM₂))
    _ = (M₁ + M₂) * ε := by ring

/-- Smooth $2\pi$-periodic non-shear 2D incompressible velocity field
$\mathbf{v}(y_1, y_2, \tau) = (\cos(y_1 - y_2), \cos(y_1 - y_2))$. -/
def obliqueFlow2D (y : EuclideanSpace ℝ (Fin 2)) (_τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (Real.cos (y 0 - y 1)) (Real.cos (y 0 - y 1))

theorem obliqueFlow2D_def :
    obliqueFlow2D = fun y _ ↦ vec2 (Real.cos (y 0 - y 1)) (Real.cos (y 0 - y 1)) := by rfl

@[simp, grind =] theorem obliqueFlow2D_zero (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    obliqueFlow2D y τ 0 = Real.cos (y 0 - y 1) := by simp [obliqueFlow2D]

@[simp, grind =] theorem obliqueFlow2D_one (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    obliqueFlow2D y τ 1 = Real.cos (y 0 - y 1) := by simp [obliqueFlow2D]

private lemma partialDeriv_cos_diff (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv i (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (z 0 - z 1)) y =
      if i = 0 then -Real.sin (y 0 - y 1) else Real.sin (y 0 - y 1) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hcos : HasFDerivAt (Real.cos ∘ L) ((-Real.sin (L y)) • L) y :=
    (Real.hasDerivAt_cos (L y)).comp_hasFDerivAt y L.hasFDerivAt
  change partialDeriv i (Real.cos ∘ L) y = _
  rw [partialDeriv_apply, hcos.fderiv, smul_apply, smul_eq_mul]; fin_cases i <;> simp [L]

private lemma spatialCellAvg_cos_diff_sq :
    spatialCellAvg (2 * Real.pi)
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (Real.cos (y 0 - y 1)) ^ 2) = 1 / 2 := by
  let I : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e2 volume (volume.prod volume) := volume_preserving_finTwoArrow ℝ
  have hpre : e2 ⁻¹' (I ×ˢ I) = Set.univ.pi (fun _ : Fin 2 ↦ I) := by
    ext y; simp only [mem_preimage, mem_prod, Set.mem_pi, mem_univ, forall_true_left,
      Fin.forall_fin_two]; rfl
  have hint := hmp.setIntegral_preimage_emb e2.measurableEmbedding
    (fun p : ℝ × ℝ ↦ (Real.cos (p.1 - p.2)) ^ 2) (I ×ˢ I)
  have hsame : (∫ y in e2 ⁻¹' (I ×ˢ I), (Real.cos (((WithLp.equiv 2 (Fin 2 → ℝ)).symm y) 0 -
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm y) 1)) ^ 2) =
      ∫ p in I ×ˢ I, (Real.cos (p.1 - p.2)) ^ 2 ∂(volume.prod volume) := by
    rw [← hint]; refine setIntegral_congr_fun
      (e2.measurable (isClosed_Icc.measurableSet.prod isClosed_Icc.measurableSet)) fun y _ ↦ ?_
    simp [e2]
  have hf_int : IntegrableOn (fun p : ℝ × ℝ ↦ (Real.cos (p.1 - p.2)) ^ 2) (I ×ˢ I)
      (volume.prod volume) := ((Real.continuous_cos.comp (continuous_fst.sub continuous_snd)).pow
        2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hinner : ∀ a : ℝ, ∫ b in (0 : ℝ)..(2 * Real.pi), (Real.cos (a - b)) ^ 2 = Real.pi := by
    intro a
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun b ↦ b / 2 - Real.sin (2 * (a - b)) / 4) ((Real.cos (a - x)) ^ 2) x := by
      intro x _
      have h1 : HasDerivAt (fun b : ℝ ↦ b / 2) (1 / 2) x := by
        simpa using (hasDerivAt_id x).div_const 2
      have hb := ((Real.hasDerivAt_sin (2 * (a - x))).comp x
        (((hasDerivAt_id x).const_sub a).const_mul 2)).div_const 4
      have h2 : HasDerivAt (fun b : ℝ ↦ Real.sin (2 * (a - b)) / 4)
          (-Real.cos (2 * (a - x)) / 2) x := by convert hb using 1 <;> [rfl; ring]
      convert h1.sub h2 using 1; linarith [Real.cos_two_mul (a - x)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((Real.continuous_cos.comp
        (continuous_const.sub continuous_id)).pow 2).intervalIntegrable _ _),
      show 2 * (a - 2 * Real.pi) = (2 * a - 2 * Real.pi) - 2 * Real.pi by ring, sub_zero,
      Real.sin_sub_two_pi, Real.sin_sub_two_pi]; ring
  rw [spatialCellAvg_apply, ← hpre, hsame, MeasureTheory.setIntegral_prod _ hf_int]
  have houter : (∫ a in I, ∫ b in I, (Real.cos (a - b)) ^ 2) =
      ∫ a in (0 : ℝ)..(2 * Real.pi), Real.pi := by
    rw [intervalIntegral.integral_of_le h2pi, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun isClosed_Icc.measurableSet fun a _ ↦ ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2pi, hinner a]
  rw [houter, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

/-- **Concrete Non-Shear 2D Periodic Witness**: for the genuinely two-dimensional non-shear
incompressible $2\pi$-periodic flow `obliqueFlow2D` ($\mathbf{v}(y_1, y_2) = (\cos(y_1 - y_2),
\cos(y_1 - y_2))$), $\nabla \cdot \mathbf{v} = 0$, $\boldsymbol{\theta} = \mathbf{0}$ solves
`SolvesCellProblem Pe obliqueFlow2D (fun _ _ _ ↦ 0)`, and the effective diffusivity matrix is
$\Lambda_2 = I_2 + \frac{\mathrm{Pe}^2}{2} \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$. -/
theorem obliqueFlow2D_cellProblem_and_effectiveDiffusivity (Pe : ℝ) :
    (∀ τ, IsSpatiallyPeriodic (2 * Real.pi) (fun y ↦ obliqueFlow2D y τ)) ∧
    (∀ y τ, spatialDiv (fun z ↦ obliqueFlow2D z τ) y = 0) ∧
    SolvesCellProblem Pe obliqueFlow2D (fun _ _ _ ↦ 0) ∧
    effectiveDiffusivityMatrix (2 * Real.pi) 1 Pe obliqueFlow2D (fun _ _ _ ↦ 0) =
      !![1 + Pe ^ 2 / 2, Pe ^ 2 / 2; Pe ^ 2 / 2, 1 + Pe ^ 2 / 2] := by
  have hper : ∀ τ, IsSpatiallyPeriodic (2 * Real.pi) (fun y ↦ obliqueFlow2D y τ) := fun τ ↦ by
    rw [isSpatiallyPeriodic_iff]; intro y i; ext k; fin_cases i <;> fin_cases k <;>
      simp [obliqueFlow2D, add_sub_right_comm, sub_add_eq_sub_sub, Real.cos_add_two_pi,
        Real.cos_sub_two_pi]
  have hdiv : ∀ y τ, spatialDiv (fun z ↦ obliqueFlow2D z τ) y = 0 := fun y τ ↦ by
    rw [spatialDiv_apply, Fin.sum_univ_two,
      show (fun z ↦ obliqueFlow2D z τ 0) = fun z ↦ Real.cos (z 0 - z 1) from
        funext fun z ↦ by simp,
      show (fun z ↦ obliqueFlow2D z τ 1) = fun z ↦ Real.cos (z 0 - z 1) from
        funext fun z ↦ by simp,
      partialDeriv_cos_diff 0 y, partialDeriv_cos_diff 1 y]; simp
  have hsol : SolvesCellProblem Pe obliqueFlow2D (fun _ _ _ ↦ 0) := by
    refine ⟨fun i y τ ↦ ?_, fun _ _ ↦ rfl⟩
    rw [homogCellOp_zero, advectionOp_eq_sum_partialDeriv, Fin.sum_univ_two,
      show (fun z ↦ obliqueFlow2D z τ i) = fun z ↦ Real.cos (z 0 - z 1) from
        funext fun z ↦ by fin_cases i <;> simp,
      partialDeriv_cos_diff 0 y, partialDeriv_cos_diff 1 y]; simp [obliqueFlow2D]
  have hmat : effectiveDiffusivityMatrix (2 * Real.pi) 1 Pe obliqueFlow2D (fun _ _ _ ↦ 0) =
      !![1 + Pe ^ 2 / 2, Pe ^ 2 / 2; Pe ^ 2 / 2, 1 + Pe ^ 2 / 2] := by
    ext i j; rw [effectiveDiffusivityMatrix_apply,
      show (fun y τ ↦ obliqueFlow2D y τ i * obliqueFlow2D y τ j +
          obliqueFlow2D y τ i * advectionOp (fun z ↦ obliqueFlow2D z τ) (fun _ ↦ 0) y) =
        fun y _ ↦ (Real.cos (y 0 - y 1)) ^ 2 by
      ext y τ; rw [advectionOp_const _ 0 y, mul_zero, add_zero]
      fin_cases i <;> fin_cases j <;> simp [sq], spaceTimeCellAvg_apply]
    simp_rw [spatialCellAvg_cos_diff_sq]; fin_cases i <;> fin_cases j <;> simp <;> ring
  exact ⟨hper, hdiv, hsol, hmat⟩

end SingleSpaceCoercivityAndResidual

/-! ### Enlarged $N$-Point Periodic Flow and Cell-Problem Reduction -/

section NPointCellProblem

/-- Time-dependent $N$-point configuration velocity field
$\mathbf{V}_N(\mathbf{z}, \tau) = (\mathbf{w}(\mathbf{z}_1, \tau), \dots,
\mathbf{w}(\mathbf{z}_N, \tau))$ on $\mathbb{R}^{N d}$. -/
def nPointPeriodicVelocity (N : ℕ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin (N * d))) (τ : ℝ) : EuclideanSpace ℝ (Fin (N * d)) :=
  nPointVelocityField (fun y ↦ w y τ) X

theorem nPointPeriodicVelocity_def (N : ℕ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    nPointPeriodicVelocity N w = fun X τ ↦ nPointVelocityField (fun y ↦ w y τ) X := by rfl

@[grind =] theorem nPointPeriodicVelocity_apply (N : ℕ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin (N * d))) (τ : ℝ) :
    nPointPeriodicVelocity N w X τ = nPointVelocityField (fun y ↦ w y τ) X := by rfl

@[simp, grind =] theorem nPointPeriodicVelocity_finProdFinEquiv (N : ℕ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin (N * d))) (τ : ℝ) (j : Fin N) (c : Fin d) :
    nPointPeriodicVelocity N w X τ (finProdFinEquiv (j, c)) = w (unflattenConfig X j) τ c := by
  rw [nPointPeriodicVelocity_apply]
  change (flattenConfig fun m ↦ w (unflattenConfig X m) τ) (finProdFinEquiv (j, c)) = _; simp

private lemma unflattenConfig_add_single {N d : ℕ} (X : EuclideanSpace ℝ (Fin (N * d)))
    (a : ℝ) (m j : Fin N) (l : Fin d) :
    unflattenConfig (X + a • EuclideanSpace.single (finProdFinEquiv (m, l)) 1) j =
      if j = m then unflattenConfig X m + a • EuclideanSpace.single l 1
      else unflattenConfig X j := by
  ext c; by_cases hjm : j = m
  · subst hjm; simp only [ite_true, unflattenConfig_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul]; congr 2
    by_cases hcl : c = l
    · subst hcl; simp
    · simp [hcl, show finProdFinEquiv (j, c) ≠ finProdFinEquiv (j, l) from
        fun h ↦ hcl (Prod.mk.inj (finProdFinEquiv.injective h)).2]
  · simp only [hjm, ite_false, unflattenConfig_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul]
    simp [show finProdFinEquiv (j, c) ≠ finProdFinEquiv (m, l) from
      fun h ↦ hjm (Prod.mk.inj (finProdFinEquiv.injective h)).1]

/-- Spatial periodicity lifts from $\mathbb{R}^d$ to `nPointVelocityField` on
$\mathbb{R}^{N d}$. -/
theorem isSpatiallyPeriodic_nPointVelocityField {N d : ℕ} {L_y : ℝ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hw : IsSpatiallyPeriodic L_y w) :
    IsSpatiallyPeriodic L_y (nPointVelocityField (N := N) w) := by
  rw [isSpatiallyPeriodic_iff]; intro X p; obtain ⟨⟨m, l⟩, rfl⟩ := finProdFinEquiv.surjective p
  ext q; obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective q
  change (flattenConfig fun r ↦ w (unflattenConfig _ r)) (finProdFinEquiv (j, c)) =
    (flattenConfig fun r ↦ w (unflattenConfig X r)) (finProdFinEquiv (j, c))
  simp only [flattenConfig_apply, Equiv.symm_apply_apply, unflattenConfig_add_single]
  by_cases hjm : j = m
  · subst hjm; simp [isSpatiallyPeriodic_iff.mp hw (unflattenConfig X j) l]
  · simp [hjm]

/-- Spatial periodicity of `nPointPeriodicVelocity`. -/
theorem isSpatiallyPeriodic_nPointPeriodicVelocity (N : ℕ) {d : ℕ} {L_y : ℝ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (hw : IsSpatiallyPeriodic L_y (fun y ↦ w y τ)) :
    IsSpatiallyPeriodic L_y (fun X ↦ nPointPeriodicVelocity N w X τ) :=
  isSpatiallyPeriodic_nPointVelocityField hw

/-- Temporal periodicity of `nPointPeriodicVelocity`. -/
theorem isTemporallyPeriodic_nPointPeriodicVelocity (N : ℕ) {d : ℕ} {L_τ : ℝ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hw : ∀ y, IsTemporallyPeriodic L_τ (fun τ ↦ w y τ)) (X : EuclideanSpace ℝ (Fin (N * d))) :
    IsTemporallyPeriodic L_τ (fun τ ↦ nPointPeriodicVelocity N w X τ) := by
  rw [isTemporallyPeriodic_iff]; intro τ; ext q
  obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [nPointPeriodicVelocity_finProdFinEquiv, nPointPeriodicVelocity_finProdFinEquiv,
    isTemporallyPeriodic_iff.mp (hw (unflattenConfig X j)) τ]

/-- Smoothness lifts from $\mathbb{R}^d$ to `nPointVelocityField` on $\mathbb{R}^{N d}$. -/
theorem contDiff_nPointVelocityField {N d : ℕ} {n : WithTop ℕ∞}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hw : ContDiff ℝ n w) :
    ContDiff ℝ n (nPointVelocityField (N := N) w) := by
  let flatCLM : (Fin N → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin (N * d)) :=
    (EuclideanSpace.equiv (Fin (N * d)) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv.symm k).2).comp
          (ContinuousLinearMap.proj (finProdFinEquiv.symm k).1))
  rw [show nPointVelocityField (N := N) w =
    fun X ↦ flatCLM (fun j ↦ w (unflattenConfigCLM N d X j)) by ext X k; rfl]
  exact flatCLM.contDiff.comp (contDiff_pi.mpr fun j ↦ hw.comp ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) j).contDiff.comp
      (unflattenConfigCLM N d).contDiff))

/-- Incompressibility ($\nabla \cdot \mathbf{w} = 0$) lifts to `nPointVelocityField` on
$\mathbb{R}^{N d}$. -/
theorem spatialDiv_nPointVelocityField {N d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hw : Differentiable ℝ w)
    (hdiv : ∀ y, spatialDiv w y = 0) (X : EuclideanSpace ℝ (Fin (N * d))) :
    spatialDiv (nPointVelocityField (N := N) w) X = 0 := by
  let xs := unflattenConfig X
  rw [show X = flattenConfig xs from (flattenConfig_unflattenConfig X).symm, spatialDiv_apply,
    ← finProdFinEquiv.sum_comp, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hcoord : ∀ c : Fin d, partialDeriv (finProdFinEquiv (j, c))
        (fun Z ↦ nPointVelocityField w Z (finProdFinEquiv (j, c))) (flattenConfig xs) =
      partialDeriv c (fun y ↦ w y c) (xs j) := fun c ↦ by
    let Φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun zs ↦ w (zs j) c
    have hw_j : DifferentiableAt ℝ (fun zs : Fin N → EuclideanSpace ℝ (Fin d) ↦ w (zs j)) xs :=
      (hw (xs j)).comp xs (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) j).differentiableAt
    have hΦ_diff : DifferentiableAt ℝ Φ xs :=
      (EuclideanSpace.proj (𝕜 := ℝ) c).differentiableAt.comp xs hw_j
    rw [show (fun Z ↦ nPointVelocityField w Z (finProdFinEquiv (j, c))) = Φ ∘ unflattenConfig by
        ext Z; change (flattenConfig fun m ↦ w (unflattenConfig Z m)) (finProdFinEquiv (j, c)) =
          Φ (unflattenConfig Z); simp [Φ],
      partialDeriv_comp_unflattenConfig j c hΦ_diff, slotLiftOp_apply]; simp [Φ]
  simp_rw [hcoord, ← spatialDiv_apply, hdiv (xs j)]

/-- Incompressibility of `nPointPeriodicVelocity`. -/
theorem spatialDiv_nPointPeriodicVelocity (N : ℕ) {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hw : ∀ τ, Differentiable ℝ (fun y ↦ w y τ)) (hdiv : ∀ y τ, spatialDiv (fun z ↦ w z τ) y = 0)
    (X : EuclideanSpace ℝ (Fin (N * d))) (τ : ℝ) :
    spatialDiv (fun Z ↦ nPointPeriodicVelocity N w Z τ) X = 0 :=
  spatialDiv_nPointVelocityField (hw τ) (fun y ↦ hdiv y τ) X

/-- Swaps configuration slots $i$ and $j$ of a flattened vector in $\mathbb{R}^{N d}$. -/
def swapConfigSlots {N d : ℕ} (i j : Fin N)
    (X : EuclideanSpace ℝ (Fin (N * d))) : EuclideanSpace ℝ (Fin (N * d)) :=
  flattenConfig fun m ↦ unflattenConfig X (Equiv.swap i j m)

theorem swapConfigSlots_def {N d : ℕ} (i j : Fin N) : swapConfigSlots (d := d) i j =
    fun X ↦ flattenConfig fun m ↦ unflattenConfig X (Equiv.swap i j m) := by rfl

@[simp, grind =] theorem swapConfigSlots_apply {N d : ℕ} (i j : Fin N)
    (X : EuclideanSpace ℝ (Fin (N * d))) (k : Fin (N * d)) : swapConfigSlots i j X k =
      unflattenConfig X (Equiv.swap i j (finProdFinEquiv.symm k).1)
        (finProdFinEquiv.symm k).2 := by rfl

@[simp] theorem unflattenConfig_swapConfigSlots {N d : ℕ} (i j m : Fin N)
    (X : EuclideanSpace ℝ (Fin (N * d))) :
    unflattenConfig (swapConfigSlots i j X) m = unflattenConfig X (Equiv.swap i j m) := by
  simp [swapConfigSlots_def]

/-- Enlarged $N$-point cell-problem corrector lifted from a single-particle cell corrector
$\boldsymbol{\theta} : \mathrm{Fin}\,d \to \mathbb{R}^d \to \mathbb{R} \to \mathbb{R}$ by
$\Theta_{(j, c)}(\mathbf{z}_1, \dots, \mathbf{z}_N, \tau) = \theta_c(\mathbf{z}_j, \tau)$. -/
def nPointCellCorrector (N : ℕ) {d : ℕ} (θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (k : Fin (N * d)) (X : EuclideanSpace ℝ (Fin (N * d))) (τ : ℝ) : ℝ :=
  θ (finProdFinEquiv.symm k).2 (unflattenConfig X (finProdFinEquiv.symm k).1) τ

theorem nPointCellCorrector_def (N : ℕ) {d : ℕ} (θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    nPointCellCorrector N θ = fun k X τ ↦
      θ (finProdFinEquiv.symm k).2 (unflattenConfig X (finProdFinEquiv.symm k).1) τ := by rfl

@[grind =] theorem nPointCellCorrector_apply (N : ℕ) {d : ℕ}
    (θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (k : Fin (N * d)) (X : EuclideanSpace ℝ (Fin (N * d))) (τ : ℝ) :
    nPointCellCorrector N θ k X τ =
      θ (finProdFinEquiv.symm k).2 (unflattenConfig X (finProdFinEquiv.symm k).1) τ := by rfl

@[simp, grind =] theorem nPointCellCorrector_finProdFinEquiv (N : ℕ) {d : ℕ}
    (θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (j : Fin N) (c : Fin d)
    (X : EuclideanSpace ℝ (Fin (N * d))) (τ : ℝ) :
    nPointCellCorrector N θ (finProdFinEquiv (j, c)) X τ = θ c (unflattenConfig X j) τ := by
  simp [nPointCellCorrector_apply]

/-- **Slot-Permutation Symmetry of `nPointCellCorrector`**: exchanging configuration slots $i$ and
$j$ maps component $(i, c)$ to component $(j, c)$. -/
theorem nPointCellCorrector_swapConfigSlots {N d : ℕ}
    (θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (i j : Fin N) (c : Fin d)
    (X : EuclideanSpace ℝ (Fin (N * d))) (τ : ℝ) :
    nPointCellCorrector N θ (finProdFinEquiv (j, c)) X τ =
      nPointCellCorrector N θ (finProdFinEquiv (i, c)) (swapConfigSlots i j X) τ := by
  simp [unflattenConfig_swapConfigSlots]

/-- **2D Slot-$0$ Permutation Symmetry**: for $N \ge 1$ and $d = 2$, component $(j, c)$ of
`nPointCellCorrector N θ` equals component $(0, c)$ evaluated with slot $0$ and slot $j$
swapped. -/
theorem nPointCellCorrector_slotZero_swap {N : ℕ} [NeZero N]
    (θ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (j : Fin N) (c : Fin 2)
    (X : EuclideanSpace ℝ (Fin (N * 2))) (τ : ℝ) :
    nPointCellCorrector N θ (finProdFinEquiv (j, c)) X τ =
      nPointCellCorrector N θ (finProdFinEquiv (0, c)) (swapConfigSlots 0 j X) τ :=
  nPointCellCorrector_swapConfigSlots θ 0 j c X τ

/-- Spatial periodicity of `nPointCellCorrector`. -/
theorem isSpatiallyPeriodic_nPointCellCorrector (N : ℕ) {d : ℕ} {L_y : ℝ}
    {θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hθ : ∀ c τ, IsSpatiallyPeriodic L_y (fun y ↦ θ c y τ)) (k : Fin (N * d)) (τ : ℝ) :
    IsSpatiallyPeriodic L_y (fun X ↦ nPointCellCorrector N θ k X τ) := by
  obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [isSpatiallyPeriodic_iff]; intro X p; obtain ⟨⟨m, l⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [nPointCellCorrector_finProdFinEquiv, unflattenConfig_add_single]
  by_cases hjm : j = m
  · subst hjm; simp [isSpatiallyPeriodic_iff.mp (hθ c τ) (unflattenConfig X j) l]
  · simp [hjm]

/-- Zero-mean preservation of `nPointCellCorrector` under `spaceTimeCellAvg`. -/
theorem spaceTimeCellAvg_nPointCellCorrector (N : ℕ) {d : ℕ} {L_y : ℝ} (hLy : 0 < L_y) (L_τ : ℝ)
    (θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (j : Fin N) (c : Fin d) :
    spaceTimeCellAvg L_y L_τ (nPointCellCorrector N θ (finProdFinEquiv (j, c))) =
      spaceTimeCellAvg L_y L_τ (θ c) := by
  rw [spaceTimeCellAvg_apply, spaceTimeCellAvg_apply]; congr 1
  refine intervalIntegral.integral_congr (μ := volume) fun τ _ ↦ ?_
  simp only [nPointCellCorrector_finProdFinEquiv]
  exact spatialCellAvg_comp_unflattenConfig hLy j (fun y ↦ θ c y τ)

private lemma advectionOp_nPointVelocityField_singleSlot {N d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (j : Fin N)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Differentiable ℝ g)
    (X : EuclideanSpace ℝ (Fin (N * d))) :
    advectionOp (nPointVelocityField u) (fun Z ↦ g (unflattenConfig Z j)) X =
      advectionOp u g (unflattenConfig X j) := by
  let xs := unflattenConfig X; let G : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun zs ↦ g (zs j)
  have hG : DifferentiableAt ℝ G xs := (hg (xs j)).comp xs (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) j).differentiableAt
  rw [show X = flattenConfig xs from (flattenConfig_unflattenConfig X).symm,
    show (fun Z ↦ g (unflattenConfig Z j)) = G ∘ unflattenConfig from rfl,
    advectionOp_nPointVelocityField u hG, nPointSumOp_apply, Finset.sum_eq_single j]
  · simp [slotLiftOp_apply, G]
  · intro m _ hmj; rw [slotLiftOp_apply,
      show (fun y ↦ G (Function.update xs m y)) = fun _ ↦ g (xs j) by
        ext y; simp [G, Function.update_of_ne hmj.symm], advectionOp_const]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma laplacian_singleSlot {N d : ℕ} (j : Fin N)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g)
    (X : EuclideanSpace ℝ (Fin (N * d))) :
    (Δ (fun Z : EuclideanSpace ℝ (Fin (N * d)) ↦ g (unflattenConfig Z j))) X =
      (Δ g) (unflattenConfig X j) := by
  let xs := unflattenConfig X; let G : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun zs ↦ g (zs j)
  have hG : ContDiff ℝ 2 G := hg.comp (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) j).contDiff
  rw [show X = flattenConfig xs from (flattenConfig_unflattenConfig X).symm,
    show (fun Z ↦ g (unflattenConfig Z j)) = G ∘ unflattenConfig from rfl,
    laplacian_comp_unflattenConfig hG, nPointSumOp_apply, Finset.sum_eq_single j]
  · simp [slotLiftOp_apply, G]
  · intro m _ hmj; rw [slotLiftOp_apply,
      show (fun y ↦ G (Function.update xs m y)) = fun _ ↦ g (xs j) by
        ext y; simp [G, Function.update_of_ne hmj.symm],
      congrFun (laplacian_const (c := g (xs j))) (xs m)]; rfl
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma homogCellOp_singleSlot {N d : ℕ} (Pe : ℝ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} (j : Fin N)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hw : ∀ τ, Differentiable ℝ (fun y ↦ w y τ))
    (hf : ∀ τ, ContDiff ℝ 2 (fun y ↦ f y τ)) (X : EuclideanSpace ℝ (Fin (N * d))) (τ : ℝ) :
    homogCellOp Pe (nPointPeriodicVelocity N w) (fun Z s ↦ f (unflattenConfig Z j) s) X τ =
      homogCellOp Pe w f (unflattenConfig X j) τ := by
  have hadv1 : advectionOp (fun Z ↦ nPointPeriodicVelocity N w Z τ)
        (fun Z ↦ f (unflattenConfig Z j) τ) =
      fun Z ↦ advectionOp (fun y ↦ w y τ) (fun y ↦ f y τ) (unflattenConfig Z j) :=
    funext fun Z ↦ advectionOp_nPointVelocityField_singleSlot (fun y ↦ w y τ) j
      ((hf τ).differentiable two_ne_zero) Z
  rw [homogCellOp_apply, homogCellOp_apply, laplacian_singleSlot j (hf τ) X, hadv1,
    show (fun z ↦ nPointPeriodicVelocity N w z τ) = nPointVelocityField (fun y ↦ w y τ) from rfl,
    advectionOp_nPointVelocityField_singleSlot (fun y ↦ w y τ) j
      (fun y ↦ differentiableAt_advectionOp (hw τ) (hf τ)) X]

/-- **Enlarged $N$-Point Cell Problem Reduction**: if $\boldsymbol{\theta}$ solves the $d$-D cell
problem `SolvesCellProblem Pe w θ`, then `nPointCellCorrector N θ` solves the $(N d)$-dimensional
cell problem for `nPointPeriodicVelocity N w` for every $N \in \mathbb{N}$. -/
theorem solvesCellProblem_nPointCellCorrector (N : ℕ) {d : ℕ} (Pe : ℝ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hw : ∀ τ, Differentiable ℝ (fun y ↦ w y τ))
    (hθ_cd : ∀ c τ, ContDiff ℝ 2 (fun y ↦ θ c y τ)) (hsol : SolvesCellProblem Pe w θ) :
    SolvesCellProblem Pe (nPointPeriodicVelocity N w) (nPointCellCorrector N θ) where
  cell_eq k X τ := by
    obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective k
    have hw_c : Differentiable ℝ (fun y ↦ w y τ c) :=
      fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) c).differentiableAt.comp y (hw τ y)
    rw [show nPointCellCorrector N θ (finProdFinEquiv (j, c)) =
        fun Z s ↦ θ c (unflattenConfig Z j) s by ext Z s; simp,
      homogCellOp_singleSlot Pe j hw (hθ_cd c) X τ,
      funext fun Z ↦ nPointPeriodicVelocity_finProdFinEquiv N w Z τ j c,
      show (fun z ↦ nPointPeriodicVelocity N w z τ) =
        nPointVelocityField (fun y ↦ w y τ) from rfl,
      advectionOp_nPointVelocityField_singleSlot (fun y ↦ w y τ) j hw_c X,
      hsol.cell_eq c (unflattenConfig X j) τ]
  init_eq k X := by
    obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp [hsol.init_eq c (unflattenConfig X j)]

/-- **2D Single-Slot Cell Problem Lifting to $\mathbb{R}^{2N}$**: solving the 2D cell problem for
$(\theta_1, \theta_2)$ immediately yields the $2N$-dimensional cell corrector for arbitrary
$N$. -/
theorem solvesCellProblem_nPointCellCorrector_two (N : ℕ) (Pe : ℝ)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {θ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hw : ∀ τ, Differentiable ℝ (fun y ↦ w y τ))
    (hθ_cd : ∀ c τ, ContDiff ℝ 2 (fun y ↦ θ c y τ)) (hsol : SolvesCellProblem Pe w θ) :
    SolvesCellProblem Pe (nPointPeriodicVelocity N w) (nPointCellCorrector N θ) :=
  solvesCellProblem_nPointCellCorrector N Pe hw hθ_cd hsol

end NPointCellProblem

/-! ### Block Structure of $\Lambda_{2N}$, Steady Factorization, and Unsteady Discrepancy -/

section NPointEffectiveDiffusivity

/-- **Diagonal Blocks of the $N$-Point Effective Diffusivity Tensor ($i = j$)**: for every
particle slot $i \in \mathrm{Fin}\,N$ and coordinate pair $(a, b)$, the $(i, i)$ block of
$\Lambda_{N d}$ coincides identically with the single-particle effective diffusivity tensor
$\Lambda_d$ (for all unsteady space-time periodic flows). -/
theorem effectiveDiffusivityMatrix_nPoint_diag (N : ℕ) {d : ℕ} {L_y : ℝ} (hLy : 0 < L_y)
    (L_τ Pe : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    {θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hθ_diff : ∀ b τ, Differentiable ℝ (fun y ↦ θ b y τ)) (i : Fin N) (a b : Fin d) :
    effectiveDiffusivityMatrix L_y L_τ Pe (nPointPeriodicVelocity N w) (nPointCellCorrector N θ)
        (finProdFinEquiv (i, a)) (finProdFinEquiv (i, b)) =
      effectiveDiffusivityMatrix L_y L_τ Pe w θ a b := by
  rw [effectiveDiffusivityMatrix_apply, effectiveDiffusivityMatrix_apply]
  have hone : (1 : Matrix (Fin (N * d)) (Fin (N * d)) ℝ) (finProdFinEquiv (i, a))
        (finProdFinEquiv (i, b)) = (1 : Matrix (Fin d) (Fin d) ℝ) a b := by
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, show finProdFinEquiv (i, a) ≠ finProdFinEquiv (i, b) from
        fun h ↦ hab (Prod.mk.inj (finProdFinEquiv.injective h)).2]
  have havg : spaceTimeCellAvg L_y L_τ
        (fun X τ ↦ nPointPeriodicVelocity N w X τ (finProdFinEquiv (i, a)) *
            nPointPeriodicVelocity N w X τ (finProdFinEquiv (i, b)) +
          nPointPeriodicVelocity N w X τ (finProdFinEquiv (i, a)) *
            advectionOp (fun Z ↦ nPointPeriodicVelocity N w Z τ)
              (fun Z ↦ nPointCellCorrector N θ (finProdFinEquiv (i, b)) Z τ) X) =
      spaceTimeCellAvg L_y L_τ (fun y τ ↦ w y τ a * w y τ b +
        w y τ a * advectionOp (fun z ↦ w z τ) (fun z ↦ θ b z τ) y) := by
    rw [spaceTimeCellAvg_apply, spaceTimeCellAvg_apply]; congr 1
    refine intervalIntegral.integral_congr (μ := volume) fun τ _ ↦ ?_
    let g : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ w y τ a * w y τ b + w y τ a * advectionOp (fun z ↦ w z τ) (fun z ↦ θ b z τ) y
    have hfn : (fun X : EuclideanSpace ℝ (Fin (N * d)) ↦
          nPointPeriodicVelocity N w X τ (finProdFinEquiv (i, a)) *
            nPointPeriodicVelocity N w X τ (finProdFinEquiv (i, b)) +
          nPointPeriodicVelocity N w X τ (finProdFinEquiv (i, a)) *
            advectionOp (fun Z ↦ nPointPeriodicVelocity N w Z τ)
              (fun Z ↦ nPointCellCorrector N θ (finProdFinEquiv (i, b)) Z τ) X) =
        fun X ↦ g (unflattenConfig X i) := by
      ext X; simp only [g, nPointPeriodicVelocity_finProdFinEquiv,
        nPointCellCorrector_finProdFinEquiv]
      rw [show (fun Z ↦ nPointPeriodicVelocity N w Z τ) = nPointVelocityField (fun z ↦ w z τ) from
        rfl, advectionOp_nPointVelocityField_singleSlot (fun z ↦ w z τ) i (hθ_diff b τ) X]
    rw [hfn]; exact spatialCellAvg_comp_unflattenConfig hLy i g
  rw [hone, havg]

/-- **2D Diagonal $2 \times 2$ Block Formulas**: explicit component expansion of all four entries
of the $(i, i)$ diagonal block of $\Lambda_{2N}$. -/
theorem effectiveDiffusivityMatrix_nPoint_diag_two_entries (N : ℕ) {L_y : ℝ} (hLy : 0 < L_y)
    (L_τ Pe : ℝ) (w : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    {θ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hθ_diff : ∀ b τ, Differentiable ℝ (fun y ↦ θ b y τ)) (i : Fin N) :
    let Λ := effectiveDiffusivityMatrix L_y L_τ Pe
      (nPointPeriodicVelocity N w) (nPointCellCorrector N θ)
    Λ (finProdFinEquiv (i, 0)) (finProdFinEquiv (i, 0)) = 1 + Pe ^ 2 * spaceTimeCellAvg L_y L_τ
      (fun y τ ↦ (w y τ 0) ^ 2 + w y τ 0 * advectionOp (fun z ↦ w z τ) (fun z ↦ θ 0 z τ) y) ∧
    Λ (finProdFinEquiv (i, 0)) (finProdFinEquiv (i, 1)) = Pe ^ 2 * spaceTimeCellAvg L_y L_τ
      (fun y τ ↦ w y τ 0 * w y τ 1 + w y τ 0 * advectionOp (fun z ↦ w z τ) (fun z ↦ θ 1 z τ) y) ∧
    Λ (finProdFinEquiv (i, 1)) (finProdFinEquiv (i, 0)) = Pe ^ 2 * spaceTimeCellAvg L_y L_τ
      (fun y τ ↦ w y τ 1 * w y τ 0 + w y τ 1 * advectionOp (fun z ↦ w z τ) (fun z ↦ θ 0 z τ) y) ∧
    Λ (finProdFinEquiv (i, 1)) (finProdFinEquiv (i, 1)) = 1 + Pe ^ 2 * spaceTimeCellAvg L_y L_τ
      (fun y τ ↦ (w y τ 1) ^ 2 + w y τ 1 * advectionOp (fun z ↦ w z τ) (fun z ↦ θ 1 z τ) y) := by
  intro Λ; refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    dsimp only [Λ]
    rw [effectiveDiffusivityMatrix_nPoint_diag N hLy L_τ Pe w hθ_diff i,
      effectiveDiffusivityMatrix_apply]
    simp [sq])

/-- **Exact General (Unsteady) Off-Diagonal Blocks of $\Lambda_{N d}$ ($i \neq j$)**: because all
$N$ configuration points share the single fast time $\tau = t / \epsilon^2$ while having
independent spatial cell variables $\mathbf{y}_1, \dots, \mathbf{y}_N \in [0, L_y]^d$, spatial
Fubini factorization occurs inside the fast-time integral over $[0, L_\tau]$. -/
theorem effectiveDiffusivityMatrix_nPoint_offDiag (N : ℕ) {d : ℕ} {L_y : ℝ} (hLy : 0 < L_y)
    (L_τ Pe : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    {θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hθ_diff : ∀ b τ, Differentiable ℝ (fun y ↦ θ b y τ))
    {i j : Fin N} (hij : i ≠ j) (a b : Fin d) :
    effectiveDiffusivityMatrix L_y L_τ Pe (nPointPeriodicVelocity N w) (nPointCellCorrector N θ)
        (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      Pe ^ 2 * (L_τ⁻¹ * ∫ τ in (0 : ℝ)..L_τ, spatialCellAvg L_y (fun y ↦ w y τ a) *
        spatialCellAvg L_y
          (fun y ↦ w y τ b + advectionOp (fun z ↦ w z τ) (fun z ↦ θ b z τ) y)) := by
  have hne : finProdFinEquiv (i, a) ≠ finProdFinEquiv (j, b) :=
    fun h ↦ hij (Prod.mk.inj (finProdFinEquiv.injective h)).1
  rw [effectiveDiffusivityMatrix_apply, Matrix.one_apply_ne hne, zero_add, spaceTimeCellAvg_apply]
  congr 2; refine intervalIntegral.integral_congr (μ := volume) fun τ _ ↦ ?_
  let f1 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ w y τ a
  let f2 : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ w y τ b + advectionOp (fun z ↦ w z τ) (fun z ↦ θ b z τ) y
  have hfn : (fun X : EuclideanSpace ℝ (Fin (N * d)) ↦
        nPointPeriodicVelocity N w X τ (finProdFinEquiv (i, a)) *
          nPointPeriodicVelocity N w X τ (finProdFinEquiv (j, b)) +
        nPointPeriodicVelocity N w X τ (finProdFinEquiv (i, a)) *
          advectionOp (fun Z ↦ nPointPeriodicVelocity N w Z τ)
            (fun Z ↦ nPointCellCorrector N θ (finProdFinEquiv (j, b)) Z τ) X) =
      fun X ↦ f1 (unflattenConfig X i) * f2 (unflattenConfig X j) := by
    ext X; simp only [f1, f2, nPointPeriodicVelocity_finProdFinEquiv,
      nPointCellCorrector_finProdFinEquiv]
    rw [show (fun Z ↦ nPointPeriodicVelocity N w Z τ) = nPointVelocityField (fun z ↦ w z τ) from
      rfl, advectionOp_nPointVelocityField_singleSlot (fun z ↦ w z τ) j (hθ_diff b τ) X, mul_add]
  rw [hfn]; exact spatialCellAvg_mul_unflattenConfig_of_ne hLy hij f1 f2

/-- Off-diagonal entry expression with full space-time averages factored across both $\mathbf{y}$
and $\tau$: $\mathrm{Pe}^2 (\langle w_a \rangle_{\mathbf{y},\tau} \langle w_b
\rangle_{\mathbf{y},\tau} + \langle w_a \rangle_{\mathbf{y},\tau} \langle (\mathbf{w}\cdot\nabla)
\theta_b \rangle_{\mathbf{y},\tau})$. -/
def printedEq47OffDiagEntry {d : ℕ} (L_y L_τ Pe : ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (a b : Fin d) : ℝ :=
  Pe ^ 2 * (spaceTimeCellAvg L_y L_τ (fun y τ ↦ w y τ a) *
      spaceTimeCellAvg L_y L_τ (fun y τ ↦ w y τ b) +
    spaceTimeCellAvg L_y L_τ (fun y τ ↦ w y τ a) *
      spaceTimeCellAvg L_y L_τ (fun y τ ↦ advectionOp (fun z ↦ w z τ) (fun z ↦ θ b z τ) y))

theorem printedEq47OffDiagEntry_def {d : ℕ} (L_y L_τ Pe : ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : printedEq47OffDiagEntry L_y L_τ Pe w θ =
      fun a b ↦ Pe ^ 2 * (spaceTimeCellAvg L_y L_τ (fun y τ ↦ w y τ a) *
          spaceTimeCellAvg L_y L_τ (fun y τ ↦ w y τ b) +
        spaceTimeCellAvg L_y L_τ (fun y τ ↦ w y τ a) * spaceTimeCellAvg L_y L_τ
          (fun y τ ↦ advectionOp (fun z ↦ w z τ) (fun z ↦ θ b z τ) y)) := by rfl

@[simp, grind =] theorem printedEq47OffDiagEntry_apply {d : ℕ} (L_y L_τ Pe : ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (a b : Fin d) :
    printedEq47OffDiagEntry L_y L_τ Pe w θ a b =
      Pe ^ 2 * (spaceTimeCellAvg L_y L_τ (fun y τ ↦ w y τ a) *
          spaceTimeCellAvg L_y L_τ (fun y τ ↦ w y τ b) +
        spaceTimeCellAvg L_y L_τ (fun y τ ↦ w y τ a) * spaceTimeCellAvg L_y L_τ
          (fun y τ ↦ advectionOp (fun z ↦ w z τ) (fun z ↦ θ b z τ) y)) := by rfl

/-- **Steady Agreement with Factored Off-Diagonal Formula**: when $\mathbf{w}$ and
$\boldsymbol{\theta}$ are steady (independent of fast time $\tau$), the exact off-diagonal block
entry of $\Lambda_{N d}$ reduces identically to `printedEq47OffDiagEntry`. -/
theorem effectiveDiffusivityMatrix_nPoint_offDiag_eq_printedEq47_of_steady (N : ℕ) {d : ℕ}
    {L_y L_τ : ℝ} (hLy : 0 < L_y) (hLτ : 0 < L_τ) (Pe : ℝ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {w₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {θ₀ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_steady : ∀ y τ, w y τ = w₀ y) (hθ_steady : ∀ b y τ, θ b y τ = θ₀ b y)
    (hw₀_cont : Continuous w₀) (hθ₀_cd : ∀ b, ContDiff ℝ 1 (θ₀ b))
    {i j : Fin N} (hij : i ≠ j) (a b : Fin d) :
    effectiveDiffusivityMatrix L_y L_τ Pe (nPointPeriodicVelocity N w) (nPointCellCorrector N θ)
        (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      printedEq47OffDiagEntry L_y L_τ Pe w θ a b := by
  have hθ_diff : ∀ c τ, Differentiable ℝ (fun y ↦ θ c y τ) := fun c τ ↦ by
    rw [show (fun y ↦ θ c y τ) = θ₀ c from funext fun y ↦ hθ_steady c y τ]
    exact (hθ₀_cd c).differentiable one_ne_zero
  have hst_const : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
      spaceTimeCellAvg L_y L_τ (fun y _ ↦ g y) = spatialCellAvg L_y g := fun g ↦ by
    rw [spaceTimeCellAvg_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hLτ.ne']
  rw [effectiveDiffusivityMatrix_nPoint_offDiag N hLy L_τ Pe w hθ_diff hij a b,
    printedEq47OffDiagEntry_apply]
  have hint_const : (∫ τ in (0 : ℝ)..L_τ, spatialCellAvg L_y (fun y ↦ w y τ a) *
        spatialCellAvg L_y (fun y ↦ w y τ b + advectionOp (fun z ↦ w z τ) (fun z ↦ θ b z τ) y)) =
      ∫ _ in (0 : ℝ)..L_τ, spatialCellAvg L_y (fun y ↦ w₀ y a) *
        spatialCellAvg L_y (fun y ↦ w₀ y b + advectionOp w₀ (θ₀ b) y) :=
    intervalIntegral.integral_congr (μ := volume) fun τ _ ↦ by
      simp_rw [hw_steady _ τ, hθ_steady b _ τ]
  have hwb_cont : Continuous (fun y ↦ w₀ y b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.comp hw₀_cont
  rw [hint_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    show L_τ⁻¹ * (L_τ * (spatialCellAvg L_y (fun y ↦ w₀ y a) *
        spatialCellAvg L_y (fun y ↦ w₀ y b + advectionOp w₀ (θ₀ b) y))) =
      spatialCellAvg L_y (fun y ↦ w₀ y a) *
        spatialCellAvg L_y (fun y ↦ w₀ y b + advectionOp w₀ (θ₀ b) y) by field_simp [hLτ.ne'],
    spatialCellAvg_add L_y hwb_cont (continuous_advectionOp hw₀_cont (hθ₀_cd b)), mul_add,
    show (fun y (τ : ℝ) ↦ w y τ a) = fun y _ ↦ w₀ y a from funext fun y ↦ funext fun τ ↦
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v a) (hw_steady y τ),
    show (fun y (τ : ℝ) ↦ w y τ b) = fun y _ ↦ w₀ y b from funext fun y ↦ funext fun τ ↦
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v b) (hw_steady y τ),
    show (fun y (τ : ℝ) ↦ advectionOp (fun z ↦ w z τ) (fun z ↦ θ b z τ) y) =
      fun y _ ↦ advectionOp w₀ (θ₀ b) y by ext y τ; simp_rw [hw_steady _ τ, hθ_steady b _ τ],
    hst_const, hst_const, hst_const]

/-! ### Unsteady Periodic Shear Specialization and Off-Diagonal Counterexample -/

/-- General unsteady 2D shear velocity field $\mathbf{w}(x, y, \tau) = (u(y, \tau), 0)$. -/
def periodicShear2D (u : ℝ → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 2) := vec2 (u (y 1) τ) 0

theorem periodicShear2D_def (u : ℝ → ℝ → ℝ) :
    periodicShear2D u = fun y τ ↦ vec2 (u (y 1) τ) 0 := by rfl

@[simp, grind =] theorem periodicShear2D_zero (u : ℝ → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (τ : ℝ) : periodicShear2D u y τ 0 = u (y 1) τ := by simp [periodicShear2D]

@[simp, grind =] theorem periodicShear2D_one (u : ℝ → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (τ : ℝ) : periodicShear2D u y τ 1 = 0 := by simp [periodicShear2D]

private lemma partialDeriv_zero_comp_snd {g : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ g (y 1)) :
    partialDeriv 0 (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z 1)) y = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hf : HasFDerivAt (g ∘ L) (deriv g (y 1) • L) y :=
    hg.hasDerivAt.comp_hasFDerivAt y L.hasFDerivAt
  change partialDeriv 0 (g ∘ L) y = 0
  rw [partialDeriv_apply, hf.fderiv, smul_apply, smul_eq_mul]; simp [L]

/-- Spatial periodicity of `periodicShear2D u` when $u(\cdot, \tau)$ has period $L_y$. -/
theorem isSpatiallyPeriodic_periodicShear2D {L_y : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ∀ s τ, u (s + L_y) τ = u s τ) (τ : ℝ) :
    IsSpatiallyPeriodic L_y (fun y ↦ periodicShear2D u y τ) := by
  rw [isSpatiallyPeriodic_iff]; intro y i; ext k
  fin_cases i <;> fin_cases k <;> simp [periodicShear2D, hu (y 1) τ]

/-- Temporal periodicity of `periodicShear2D u` when $u(s, \cdot)$ has period $L_\tau$. -/
theorem isTemporallyPeriodic_periodicShear2D {L_τ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ∀ s τ, u s (τ + L_τ) = u s τ) (y : EuclideanSpace ℝ (Fin 2)) :
    IsTemporallyPeriodic L_τ (fun τ ↦ periodicShear2D u y τ) := by
  rw [isTemporallyPeriodic_iff]; intro τ; ext k
  fin_cases k <;> simp [periodicShear2D, hu (y 1) τ]

/-- Every differentiable unsteady 2D shear flow `periodicShear2D u` is divergence-free. -/
theorem spatialDiv_periodicShear2D {u : ℝ → ℝ → ℝ}
    (hu : ∀ τ, Differentiable ℝ (fun s ↦ u s τ)) (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    spatialDiv (fun z ↦ periodicShear2D u z τ) y = 0 := by
  rw [spatialDiv_apply, Fin.sum_univ_two,
    show (fun z ↦ periodicShear2D u z τ 0) = fun z ↦ u (z 1) τ from funext fun z ↦ by simp,
    show (fun z ↦ periodicShear2D u z τ 1) = fun _ ↦ (0 : ℝ) from funext fun z ↦ by simp,
    partialDeriv_zero_comp_snd (hu τ (y 1)), partialDeriv_const, add_zero]

/-- Self-advection $(\mathbf{w}\cdot\nabla) w_c$ vanishes identically for any differentiable
unsteady 2D shear flow `periodicShear2D u`. -/
theorem advectionOp_periodicShear2D_self {u : ℝ → ℝ → ℝ}
    (hu : ∀ τ, Differentiable ℝ (fun s ↦ u s τ))
    (c : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    advectionOp (fun z ↦ periodicShear2D u z τ) (fun z ↦ periodicShear2D u z τ c) y = 0 := by
  rw [advectionOp_eq_sum_partialDeriv, Fin.sum_univ_two]
  fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, periodicShear2D_zero, periodicShear2D_one]
  · rw [partialDeriv_zero_comp_snd (hu τ (y 1))]; ring
  · rw [partialDeriv_const, partialDeriv_const]; ring

/-- **Trivial Cell Solution for Unsteady 2D Shear Flow**: $(\theta_1, \theta_2) = (0, 0)$ solves
the 2D cell problem `SolvesCellProblem Pe (periodicShear2D u) (fun _ _ _ ↦ 0)`. -/
theorem solvesCellProblem_zero_periodicShear2D (Pe : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : ∀ τ, Differentiable ℝ (fun s ↦ u s τ)) :
    SolvesCellProblem Pe (periodicShear2D u) (fun _ _ _ ↦ 0) where
  cell_eq c y τ := by rw [homogCellOp_zero, advectionOp_periodicShear2D_self hu c y τ, mul_zero]
  init_eq _ _ := rfl

/-- **Uniqueness of the Trivial Cell Solution for Unsteady Periodic 2D Shear Flow**: every smooth
spatially $L_y$-periodic solution $\boldsymbol{\theta}$ of `SolvesCellProblem Pe (periodicShear2D
u) θ` vanishes identically for all $\tau \ge 0$. -/
theorem eq_zero_of_solvesCellProblem_periodicShear2D {L_y : ℝ} (hLy : 0 < L_y) (Pe : ℝ)
    {u : ℝ → ℝ → ℝ} {θ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu_per : ∀ s τ, u (s + L_y) τ = u s τ) (hu_cd : ∀ τ, ContDiff ℝ 1 (fun s ↦ u s τ))
    (hsol : SolvesCellProblem Pe (periodicShear2D u) θ)
    (hθ_cont : ∀ c, Continuous (Function.uncurry (θ c)))
    (hθ_dt : ∀ c y τ, DifferentiableAt ℝ (fun s ↦ θ c y s) τ)
    (hθ_dt_cont : ∀ c, Continuous (Function.uncurry fun y τ ↦ deriv (fun s ↦ θ c y s) τ))
    (hθ_sp : ∀ c τ, IsSpatiallyPeriodic L_y (fun y ↦ θ c y τ))
    (hθ_cd : ∀ c τ, ContDiff ℝ 2 (fun y ↦ θ c y τ))
    (c : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) {τ : ℝ} (hτ : 0 ≤ τ) : θ c y τ = 0 := by
  have hu_diff : ∀ s, Differentiable ℝ (fun r ↦ u r s) :=
    fun s ↦ (hu_cd s).differentiable one_ne_zero
  have hw_cd : ∀ s, ContDiff ℝ 1 (fun z ↦ periodicShear2D u z s) := fun s ↦ by
    rw [show (fun z ↦ periodicShear2D u z s) = fun z ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun k ↦ if k = 0 then u (z 1) s else 0) by
        ext z k; fin_cases k <;> simp [periodicShear2D] ]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k ↦ ?_)
    fin_cases k
    · exact (hu_cd s).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · exact contDiff_const
  exact homogCellOp_rigidity_initial hLy Pe (fun s ↦ isSpatiallyPeriodic_periodicShear2D hu_per s)
    hw_cd (fun z s ↦ spatialDiv_periodicShear2D hu_diff z s) (hθ_cont c) (hθ_dt c) (hθ_dt_cont c)
    (hθ_sp c) (hθ_cd c) (fun z s ↦ by
      rw [hsol.cell_eq c z s, advectionOp_periodicShear2D_self hu_diff c z s, mul_zero])
    (hsol.init_eq c) y hτ

/-- **$2N \times 2N$ Effective Diffusivity Tensor for Unsteady Periodic Shear Flow**: when
$\mathbf{w} = (u(y, \tau), 0)$ and $\boldsymbol{\theta} = \mathbf{0}$, the $N$-point effective
diffusivity tensor simplifies to $\Lambda_{2N} = I_{2N} + \mathrm{Pe}^2 \langle
\mathbf{V}(\mathbf{z}, \tau)^T \mathbf{V}(\mathbf{z}, \tau) \rangle_{\mathbf{z}, \tau}$. -/
theorem effectiveDiffusivityMatrix_nPoint_periodicShear2D (N : ℕ) (L_y L_τ Pe : ℝ)
    (u : ℝ → ℝ → ℝ) :
    let V := nPointPeriodicVelocity N (periodicShear2D u)
    effectiveDiffusivityMatrix L_y L_τ Pe V (nPointCellCorrector N (fun _ _ _ ↦ 0)) =
      (1 : Matrix (Fin (N * 2)) (Fin (N * 2)) ℝ) +
        Matrix.of fun p q ↦ Pe ^ 2 * spaceTimeCellAvg L_y L_τ (fun X τ ↦ V X τ p * V X τ q) := by
  intro V; ext p q; rw [effectiveDiffusivityMatrix_apply, Matrix.add_apply, Matrix.of_apply,
    show (fun X τ ↦ V X τ p * V X τ q + V X τ p * advectionOp (fun Z ↦ V Z τ)
        (fun Z ↦ nPointCellCorrector N (fun _ _ _ ↦ 0) q Z τ) X) =
      fun X τ ↦ V X τ p * V X τ q by
      ext X τ; rw [nPointCellCorrector_def]; dsimp only
      rw [advectionOp_const, mul_zero, add_zero] ]

/-- Smooth $1$-periodic divergence-free unsteady 2D shear flow
$\mathbf{w}(\mathbf{y}, \tau) = (\cos(2\pi \tau), 0)$. -/
def unsteadyCosShear2D (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  periodicShear2D (fun _ s ↦ Real.cos (2 * Real.pi * s)) y τ

theorem unsteadyCosShear2D_def :
    unsteadyCosShear2D = periodicShear2D (fun _ s ↦ Real.cos (2 * Real.pi * s)) := by rfl

@[simp, grind =] theorem unsteadyCosShear2D_apply (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    unsteadyCosShear2D y τ = vec2 (Real.cos (2 * Real.pi * τ)) 0 := by rfl

private lemma integral_cos_two_pi : ∫ τ in (0 : ℝ)..1, Real.cos (2 * Real.pi * τ) = 0 := by
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun τ ↦ Real.sin (2 * Real.pi * τ) / (2 * Real.pi)) (Real.cos (2 * Real.pi * x)) x :=
    fun x _ ↦ by
      have hd := ((hasDerivAt_id' x).const_mul (2 * Real.pi)).sin.div_const (2 * Real.pi)
      convert hd using 1; field_simp [hpi]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  simp [Real.sin_two_pi]

private lemma integral_cos_two_pi_sq :
    ∫ τ in (0 : ℝ)..1, (Real.cos (2 * Real.pi * τ)) ^ 2 = 1 / 2 := by
  have hpi : 8 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun τ ↦ τ / 2 + Real.sin (4 * Real.pi * τ) / (8 * Real.pi))
      ((Real.cos (2 * Real.pi * x)) ^ 2) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id' x).div_const 2
    have h2 := ((hasDerivAt_id' x).const_mul (4 * Real.pi)).sin.div_const (8 * Real.pi)
    have h2' : HasDerivAt (fun τ ↦ Real.sin (4 * Real.pi * τ) / (8 * Real.pi))
        (Real.cos (2 * (2 * Real.pi * x)) / 2) x := by
      convert h2 using 1; rw [show 2 * (2 * Real.pi * x) = 4 * Real.pi * x by ring]
      field_simp [hpi]; ring
    convert h1.add h2' using 1; linarith [Real.cos_two_mul (2 * Real.pi * x)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 1),
    show 4 * Real.pi * (1 : ℝ) = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
    Real.sin_two_pi]; simp

/-- **Unsteady Off-Diagonal Discrepancy Witness (`unsteadyCosShear2D`)**: for the smooth,
$1$-spatially periodic, $1$-temporally periodic, divergence-free unsteady 2D shear flow
$\mathbf{w}(\mathbf{y}, \tau) = (\cos(2\pi \tau), 0)$ with $\mathrm{Pe} \neq 0$ and $N = 2$,
$\boldsymbol{\theta} = \mathbf{0}$ solves the cell problem with zero mean, the factored formula
`printedEq47OffDiagEntry` gives $0$, whereas the true off-diagonal $(1, 1)$ entry of $\Lambda_4$
equals $\mathrm{Pe}^2 / 2 \neq 0$. -/
theorem printed_eq47_offDiag_discrepancy_unsteadyShear {Pe : ℝ} (hPe : Pe ≠ 0) :
    let θ0 : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ _ ↦ 0
    ContDiff ℝ ∞ (Function.uncurry unsteadyCosShear2D) ∧
      (∀ τ, IsSpatiallyPeriodic 1 (fun y ↦ unsteadyCosShear2D y τ)) ∧
      (∀ y, IsTemporallyPeriodic 1 (fun τ ↦ unsteadyCosShear2D y τ)) ∧
      (∀ y τ, spatialDiv (fun z ↦ unsteadyCosShear2D z τ) y = 0) ∧
      SolvesCellProblem Pe unsteadyCosShear2D θ0 ∧ (∀ c, spaceTimeCellAvg 1 1 (θ0 c) = 0) ∧
      printedEq47OffDiagEntry 1 1 Pe unsteadyCosShear2D θ0 0 0 = 0 ∧
      effectiveDiffusivityMatrix 1 1 Pe (nPointPeriodicVelocity 2 unsteadyCosShear2D)
          (nPointCellCorrector 2 θ0) (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))
          (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) = Pe ^ 2 / 2 ∧
      effectiveDiffusivityMatrix 1 1 Pe (nPointPeriodicVelocity 2 unsteadyCosShear2D)
          (nPointCellCorrector 2 θ0) (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))
          (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) ≠
        printedEq47OffDiagEntry 1 1 Pe unsteadyCosShear2D θ0 0 0 := by
  intro θ0
  have hcd : ContDiff ℝ ∞ (Function.uncurry unsteadyCosShear2D) := by
    rw [show Function.uncurry unsteadyCosShear2D = fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun k ↦ if k = 0 then Real.cos (2 * Real.pi * p.2) else 0) by
        ext ⟨y, τ⟩ k; fin_cases k <;> simp [unsteadyCosShear2D, periodicShear2D] ]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k ↦ ?_)
    fin_cases k
    · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
    · exact contDiff_const
  have hsol : SolvesCellProblem Pe unsteadyCosShear2D θ0 := by
    rw [unsteadyCosShear2D_def]
    exact solvesCellProblem_zero_periodicShear2D Pe fun _ ↦ differentiable_const _
  have havg_u : spaceTimeCellAvg 1 1 (fun y τ ↦ unsteadyCosShear2D y τ 0) = 0 := by
    rw [spaceTimeCellAvg_apply]
    have hsp_c : ∀ τ, spatialCellAvg 1 (fun y ↦ unsteadyCosShear2D y τ 0) =
        Real.cos (2 * Real.pi * τ) := fun τ ↦ by
      rw [show (fun y ↦ unsteadyCosShear2D y τ 0) = fun _ ↦ Real.cos (2 * Real.pi * τ) from rfl,
        spatialCellAvg_const zero_lt_one]
    simp_rw [hsp_c, integral_cos_two_pi, mul_zero]
  have hprint : printedEq47OffDiagEntry 1 1 Pe unsteadyCosShear2D θ0 0 0 = 0 := by
    rw [printedEq47OffDiagEntry_apply, havg_u]; ring
  have htrue : effectiveDiffusivityMatrix 1 1 Pe (nPointPeriodicVelocity 2 unsteadyCosShear2D)
        (nPointCellCorrector 2 θ0) (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))
        (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) = Pe ^ 2 / 2 := by
    rw [effectiveDiffusivityMatrix_nPoint_offDiag 2 zero_lt_one 1 Pe unsteadyCosShear2D
      (fun _ _ ↦ differentiable_const 0) (by decide : (0 : Fin 2) ≠ 1) 0 0]
    have hslice : ∀ τ, spatialCellAvg 1 (fun y ↦ unsteadyCosShear2D y τ 0) * spatialCellAvg 1
        (fun y ↦ unsteadyCosShear2D y τ 0 + advectionOp (fun z ↦ unsteadyCosShear2D z τ)
          (fun _ ↦ 0) y) = (Real.cos (2 * Real.pi * τ)) ^ 2 := fun τ ↦ by
      rw [show (fun y ↦ unsteadyCosShear2D y τ 0) = fun _ ↦ Real.cos (2 * Real.pi * τ) from rfl,
        show (fun y ↦ unsteadyCosShear2D y τ 0 + advectionOp (fun z ↦ unsteadyCosShear2D z τ)
          (fun _ ↦ 0) y) = fun _ ↦ Real.cos (2 * Real.pi * τ) by
          ext y; rw [advectionOp_const, add_zero]; rfl, spatialCellAvg_const zero_lt_one, sq]
    simp_rw [hslice, integral_cos_two_pi_sq]; ring
  exact ⟨hcd, fun τ ↦ isSpatiallyPeriodic_periodicShear2D (fun _ _ ↦ rfl) τ,
    isTemporallyPeriodic_periodicShear2D fun _ τ ↦ by rw [mul_add, mul_one, Real.cos_add_two_pi],
    spatialDiv_periodicShear2D fun _ ↦ differentiable_const _, hsol,
    fun _ ↦ spaceTimeCellAvg_zero 1 1, hprint, htrue,
    by rw [htrue, hprint]; exact div_ne_zero (pow_ne_zero 2 hPe) two_ne_zero⟩

end NPointEffectiveDiffusivity

end Papers.arxiv_2202_11223
