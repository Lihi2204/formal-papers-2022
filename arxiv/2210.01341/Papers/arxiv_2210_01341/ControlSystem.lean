module

/- Source paper attribution (adapted work):
   Adapted from: Kehan Long, Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov,
   "Safe and Stable Control Synthesis for Uncertain System Models via Distributionally Robust
   Optimization", arXiv:2210.01341 (v1), https://arxiv.org/abs/2210.01341v1.
   Copyright (c) 2022 Kehan Long, Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.ExtendedClassK
public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Control-Affine Dynamics, CLF/CBF-QP, Kronecker Uncertainty, and SOCP Objective

Formalization of the control-affine system foundations, certificate conditions, baseline quadratic
program, Kronecker perturbation vectorization, and rotated second-order cone objective equivalence
from Kehan Long, Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov, *Safe and Stable Control
Synthesis for Uncertain System Models via Distributionally Robust Optimization*
(`arXiv:2210.01341v1`):

1. **Augmented input space and control-affine dynamics**:
   `Papers.arxiv_2210_01341.augmentedControl`, `Papers.arxiv_2210_01341.augmentedInputSet`,
   `Papers.arxiv_2210_01341.systemMatrix`, and
   `Papers.arxiv_2210_01341.systemMatrix_mulVec_augmentedControl`.
2. **Extended class $\mathcal{K}_\infty$, Lie derivatives, CLF, CBF, and baseline CLF-CBF-QP**:
   `ODE.IsExtendedClassKInf`, `Papers.arxiv_2210_01341.lieDerivVec`,
   `Papers.arxiv_2210_01341.lieDerivMat`, `Papers.arxiv_2210_01341.clcVal`,
   `Papers.arxiv_2210_01341.IsPositiveDefiniteFn`,
   `Papers.arxiv_2210_01341.IsControlLyapunovFunction`,
   `Papers.arxiv_2210_01341.cbfZeroSuperlevelSet`, `Papers.arxiv_2210_01341.cbcVal`,
   `Papers.arxiv_2210_01341.IsControlBarrierFunction`, exact `EReal` Artstein characterizations
   (`Papers.arxiv_2210_01341.iInf_clcVal_le_zero_iff`,
   `Papers.arxiv_2210_01341.exists_clcVal_nonpos_iff_iInf_le_zero`,
   `Papers.arxiv_2210_01341.zero_le_iSup_cbcVal_iff`,
   `Papers.arxiv_2210_01341.exists_cbcVal_nonneg_iff_zero_le_iSup`), and the baseline QP
   (`Papers.arxiv_2210_01341.IsBaselineCLFCBFQPFeasible`,
   `Papers.arxiv_2210_01341.baselineCLFCBFQPObj`,
   `Papers.arxiv_2210_01341.IsBaselineCLFCBFQPOptimal`,
   `Papers.arxiv_2210_01341.isBaselineCLFCBFQPOptimal_of_mem_zero_slack`).
3. **Uncertain system model and Kronecker vectorization**:
   `Papers.arxiv_2210_01341.uncertainSystemMatrix`, `Papers.arxiv_2210_01341.uncertainCBC`,
   `Papers.arxiv_2210_01341.uncertainCLC`, `Papers.arxiv_2210_01341.perturbationVecMatrix`,
   `Papers.arxiv_2210_01341.vec_uncertainSystemMatrix`, `Papers.arxiv_2210_01341.gradRowMatrix`,
   `Papers.arxiv_2210_01341.kroneckerNomVec`, `Papers.arxiv_2210_01341.kroneckerPertMat`,
   `Papers.arxiv_2210_01341.uncertainCBC_eq_kronecker`,
   `Papers.arxiv_2210_01341.uncertainCLC_eq_kronecker`, and
   `Papers.arxiv_2210_01341.affineUncertainConstraint`.
4. **Rotated second-order cone objective equivalence**:
   `Papers.arxiv_2210_01341.socObjectiveIneq`,
   `Papers.arxiv_2210_01341.socObjectiveIneq_iff_norm_sq_le`,
   `Papers.arxiv_2210_01341.socObjectiveIneq_iff_mem_secondOrderCone`, and
   `Papers.arxiv_2210_01341.socObjectiveIneq_iff_mem_rotatedSecondOrderCone`.
5. **Planar `EuclideanSpace ℝ (Fin 2)` positive and negative witnesses**: underactuated planar
   CLF, CBF, joint baseline QP feasibility, non-CLF, and non-CBF witnesses.

## Main declarations

- `Papers.arxiv_2210_01341.augmentedControl`, `Papers.arxiv_2210_01341.augmentedInputSet`,
  `Papers.arxiv_2210_01341.systemMatrix`,
  `Papers.arxiv_2210_01341.systemMatrix_mulVec_augmentedControl`.
- `ODE.IsExtendedClassKInf`, `Papers.arxiv_2210_01341.lieDerivVec`,
  `Papers.arxiv_2210_01341.lieDerivMat`, `Papers.arxiv_2210_01341.clcVal`,
  `Papers.arxiv_2210_01341.IsPositiveDefiniteFn`,
  `Papers.arxiv_2210_01341.IsControlLyapunovFunction`,
  `Papers.arxiv_2210_01341.iInf_clcVal_le_zero_iff`,
  `Papers.arxiv_2210_01341.exists_clcVal_nonpos_iff_iInf_le_zero`.
- `Papers.arxiv_2210_01341.cbfZeroSuperlevelSet`, `Papers.arxiv_2210_01341.cbcVal`,
  `Papers.arxiv_2210_01341.IsControlBarrierFunction`,
  `Papers.arxiv_2210_01341.zero_le_iSup_cbcVal_iff`,
  `Papers.arxiv_2210_01341.exists_cbcVal_nonneg_iff_zero_le_iSup`,
  `Papers.arxiv_2210_01341.IsBaselineCLFCBFQPFeasible`,
  `Papers.arxiv_2210_01341.baselineCLFCBFQPObj`,
  `Papers.arxiv_2210_01341.IsBaselineCLFCBFQPOptimal`,
  `Papers.arxiv_2210_01341.isBaselineCLFCBFQPOptimal_of_mem_zero_slack`.
- `Papers.arxiv_2210_01341.uncertainSystemMatrix`, `Papers.arxiv_2210_01341.uncertainCBC`,
  `Papers.arxiv_2210_01341.uncertainCLC`, `Papers.arxiv_2210_01341.perturbationVecMatrix`,
  `Papers.arxiv_2210_01341.vec_uncertainSystemMatrix`, `Papers.arxiv_2210_01341.gradRowMatrix`,
  `Papers.arxiv_2210_01341.kroneckerNomVec`, `Papers.arxiv_2210_01341.kroneckerPertMat`,
  `Papers.arxiv_2210_01341.uncertainCBC_eq_kronecker`,
  `Papers.arxiv_2210_01341.uncertainCLC_eq_kronecker`,
  `Papers.arxiv_2210_01341.affineUncertainConstraint`.
- `Papers.arxiv_2210_01341.socObjectiveIneq`,
  `Papers.arxiv_2210_01341.socObjectiveIneq_iff_norm_sq_le`,
  `Papers.arxiv_2210_01341.socObjectiveIneq_iff_mem_secondOrderCone`,
  `Papers.arxiv_2210_01341.socObjectiveIneq_iff_mem_rotatedSecondOrderCone`.
- `Papers.arxiv_2210_01341.isControlLyapunovFunction_planarWitness`,
  `Papers.arxiv_2210_01341.not_isControlLyapunovFunction_planarUnstable`,
  `Papers.arxiv_2210_01341.isControlBarrierFunction_planarWitness`,
  `Papers.arxiv_2210_01341.not_isControlBarrierFunction_planarOutward`.

## Source correspondence

- `tex/Background.tex` (Section II-A):
  - Eq. (1): `Papers.arxiv_2210_01341.augmentedControl`,
    `Papers.arxiv_2210_01341.augmentedInputSet`, `Papers.arxiv_2210_01341.systemMatrix`,
    `Papers.arxiv_2210_01341.systemMatrix_mulVec_augmentedControl`,
    `Papers.arxiv_2210_01341.systemMatrix_mulVec_augmentedControl_apply`.
  - Footnote 1 (line 26): `ODE.IsClassK` (`PaperLib.Analysis.ODE.ControlBarrier`),
    `ODE.IsExtendedClassKInf` (`PaperLib.Analysis.ODE.ExtendedClassK`).
  - Definition 2.1, Eq. (2), and Eq. (3):
    `Papers.arxiv_2210_01341.clcVal`, `Papers.arxiv_2210_01341.clcVal_augmentedControl`,
    `Papers.arxiv_2210_01341.IsPositiveDefiniteFn`,
    `Papers.arxiv_2210_01341.IsControlLyapunovFunction`,
    `Papers.arxiv_2210_01341.iInf_clcVal_le_zero_iff`,
    `Papers.arxiv_2210_01341.exists_clcVal_nonpos_iff_iInf_le_zero`.
  - Definition 2.2, Eq. (4), and Eq. (5):
    `Papers.arxiv_2210_01341.cbfZeroSuperlevelSet`,
    `Papers.arxiv_2210_01341.cbcVal`, `Papers.arxiv_2210_01341.cbcVal_augmentedControl`,
    `Papers.arxiv_2210_01341.IsControlBarrierFunction`,
    `Papers.arxiv_2210_01341.zero_le_iSup_cbcVal_iff`,
    `Papers.arxiv_2210_01341.exists_cbcVal_nonneg_iff_zero_le_iSup`.
  - Eq. (6): `Papers.arxiv_2210_01341.IsBaselineCLFCBFQPFeasible`,
    `Papers.arxiv_2210_01341.baselineCLFCBFQPObj`,
    `Papers.arxiv_2210_01341.IsBaselineCLFCBFQPOptimal`,
    `Papers.arxiv_2210_01341.isBaselineCLFCBFQPOptimal_def`,
    `Papers.arxiv_2210_01341.isBaselineCLFCBFQPOptimal_iff`,
    `Papers.arxiv_2210_01341.isBaselineCLFCBFQPOptimal_of_mem_zero_slack`,
    `Papers.arxiv_2210_01341.convex_baselineCLFCBFQPFeasibleSet`,
    `Papers.arxiv_2210_01341.convexOn_baselineCLFCBFQPObj`,
    `Papers.arxiv_2210_01341.isBaselineCLFCBFQPFeasible_max_zero_of_cbcVal_nonneg`,
    `Papers.arxiv_2210_01341.exists_baselineCLFCBFQPFeasible_of_exists_cbcVal_nonneg`.
- `tex/Problem_formulation.tex`:
  `Papers.arxiv_2210_01341.uncertainSystemMatrix`, `Papers.arxiv_2210_01341.uncertainCBC`,
  `Papers.arxiv_2210_01341.uncertainCLC`.
- `tex/Approach.tex`:
  - Eq. (17): `Papers.arxiv_2210_01341.perturbationVecMatrix`,
    `Papers.arxiv_2210_01341.vec_uncertainSystemMatrix`.
  - Eq. (18):
    `Papers.arxiv_2210_01341.gradRowMatrix`, `Papers.arxiv_2210_01341.kroneckerNomVec`,
    `Papers.arxiv_2210_01341.kroneckerPertMat`,
    `Papers.arxiv_2210_01341.uncertainCBC_eq_kronecker`,
    `Papers.arxiv_2210_01341.uncertainCLC_eq_kronecker`.
  - Eq. (20): `Papers.arxiv_2210_01341.affineUncertainConstraint`,
    `Papers.arxiv_2210_01341.dotProduct_mulVec_eq_transpose_mulVec_dotProduct`,
    `Papers.arxiv_2210_01341.neg_uncertainCBC_eq_affineUncertainConstraint`,
    `Papers.arxiv_2210_01341.uncertainCLC_sub_eq_affineUncertainConstraint`.
  - Eq. (21) and Eq. (26) (lines 364–365, 602–603):
    `Papers.arxiv_2210_01341.socObjectiveIneq`,
    `Papers.arxiv_2210_01341.socObjectiveIneq_iff_norm_sq_le`,
    `Papers.arxiv_2210_01341.socObjectiveIneq_iff_mem_secondOrderCone`,
    `Papers.arxiv_2210_01341.socObjectiveIneq_iff_mem_rotatedSecondOrderCone`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_01341

open Filter Metric Set Topology ODE ProperCone
open scoped Matrix Kronecker

/-! ## 1. Augmented Input Space and Control-Affine Dynamics -/

section AugmentedControl

/-- Augmented control vector `[1; u]` in `EuclideanSpace ℝ (Fin (m + 1))` associated with an
unconstrained control input `u : EuclideanSpace ℝ (Fin m)`. -/
@[expose]
noncomputable def augmentedControl {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons 1 (WithLp.ofLp u))
theorem augmentedControl_def {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    augmentedControl u = WithLp.toLp 2 (Fin.cons 1 (WithLp.ofLp u)) := rfl
@[simp, grind =] theorem augmentedControl_zero {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    augmentedControl u 0 = 1 := rfl
@[simp, grind =] theorem augmentedControl_succ {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    augmentedControl u j.succ = u j := rfl

/-- `Papers.arxiv_2210_01341.augmentedControl` is injective. -/
theorem augmentedControl_injective {m : ℕ} : Function.Injective (augmentedControl (m := m)) := by
  intro u v huv; ext j
  simpa only [augmentedControl_succ] using
    congr_arg (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦ w j.succ) huv
@[simp, grind =] theorem augmentedControl_inj {m : ℕ} {u v : EuclideanSpace ℝ (Fin m)} :
    augmentedControl u = augmentedControl v ↔ u = v := augmentedControl_injective.eq_iff

/-- `Papers.arxiv_2210_01341.augmentedControl` preserves Euclidean norm differences:
`‖augmentedControl u - augmentedControl v‖ = ‖u - v‖`. -/
@[simp, grind =] theorem norm_augmentedControl_sub {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    ‖augmentedControl u - augmentedControl v‖ = ‖u - v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp

/-- Augmented control input hyperplane `{uBar : EuclideanSpace ℝ (Fin (m + 1)) | uBar 0 = 1}`
representing `{1} × ℝ^m`. -/
@[expose]
def augmentedInputSet (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) := {uBar | uBar 0 = 1}
theorem augmentedInputSet_def (m : ℕ) : augmentedInputSet m = {uBar | uBar 0 = 1} := rfl
@[simp, grind =] theorem mem_augmentedInputSet_iff {m : ℕ} {uBar : EuclideanSpace ℝ (Fin (m + 1))} :
    uBar ∈ augmentedInputSet m ↔ uBar 0 = 1 := Iff.rfl
/-- Every `Papers.arxiv_2210_01341.augmentedControl u` belongs to
`Papers.arxiv_2210_01341.augmentedInputSet m`. -/
theorem augmentedControl_mem_augmentedInputSet {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    augmentedControl u ∈ augmentedInputSet m := augmentedControl_zero u

/-- The hyperplane `Papers.arxiv_2210_01341.augmentedInputSet m` coincides with the range of
`Papers.arxiv_2210_01341.augmentedControl`. -/
theorem augmentedInputSet_eq_range_augmentedControl (m : ℕ) :
    augmentedInputSet m = Set.range (augmentedControl (m := m)) := by
  ext uBar
  refine ⟨fun hu ↦ ⟨WithLp.toLp 2 (fun j : Fin m ↦ uBar j.succ), ?_⟩, ?_⟩
  · ext i; exact Fin.cases hu.symm (fun _ ↦ rfl) i
  · rintro ⟨u, rfl⟩; exact augmentedControl_mem_augmentedInputSet u

/-- The augmented input set `Papers.arxiv_2210_01341.augmentedInputSet m` is convex over `ℝ`. -/
theorem convex_augmentedInputSet (m : ℕ) : Convex ℝ (augmentedInputSet m) := by
  intro u hu v hv a b _ _ hab
  rw [mem_augmentedInputSet_iff] at hu hv ⊢
  simp [hu, hv, hab]

/-- The augmented input set `Papers.arxiv_2210_01341.augmentedInputSet m` is topologically
closed. -/
theorem isClosed_augmentedInputSet (m : ℕ) : IsClosed (augmentedInputSet m) :=
  isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const

/-- The augmented input set `Papers.arxiv_2210_01341.augmentedInputSet m` is nonempty. -/
theorem augmentedInputSet_nonempty (m : ℕ) : (augmentedInputSet m).Nonempty :=
  ⟨augmentedControl 0, augmentedControl_mem_augmentedInputSet 0⟩

/-- Augmented control-affine system matrix `F(x) = [f(x)  g(x)]` in
`Matrix (Fin n) (Fin (m + 1)) ℝ`. -/
@[expose]
def systemMatrix {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (f x i) (fun l ↦ g x i l) j
theorem systemMatrix_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    systemMatrix f g x = Matrix.of fun i j ↦ Fin.cases (f x i) (fun l ↦ g x i l) j := rfl
@[simp, grind =] theorem systemMatrix_zero {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : systemMatrix f g x i 0 = f x i := rfl
@[simp, grind =] theorem systemMatrix_succ {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (l : Fin m) :
    systemMatrix f g x i l.succ = g x i l := rfl

/-- Coordinatewise control-affine dynamics identity: multiplying
`Papers.arxiv_2210_01341.systemMatrix f g x` by `Papers.arxiv_2210_01341.augmentedControl u`
yields `f x i + (g x *ᵥ u) i`. -/
@[simp, grind =] theorem systemMatrix_mulVec_augmentedControl_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (systemMatrix f g x *ᵥ WithLp.ofLp (augmentedControl u)) i =
      f x i + (g x *ᵥ WithLp.ofLp u) i := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, systemMatrix_zero, systemMatrix_succ]
  change f x i * augmentedControl u 0 + ∑ l : Fin m, g x i l * augmentedControl u l.succ =
    f x i + ∑ l : Fin m, g x i l * u l
  simp

/-- Vector control-affine dynamics identity:
`F(x) [1; u] = f(x) + g(x) u` in `EuclideanSpace ℝ (Fin n)`. -/
theorem systemMatrix_mulVec_augmentedControl {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (systemMatrix f g x *ᵥ WithLp.ofLp (augmentedControl u)) =
      f x + WithLp.toLp 2 (g x *ᵥ WithLp.ofLp u) := by
  ext i; exact systemMatrix_mulVec_augmentedControl_apply f g x u i

end AugmentedControl

/-! ## 2. Extended Class $\mathcal{K}_\infty$, Lie Derivatives, CLF, CBF, and Baseline QP -/

section CertificatesAndBaselineQP

/-- Lie derivative `ℒ_f J(x) = ⟨∇J(x), f(x)⟩` of a scalar function `J` along a vector field `f`
on `EuclideanSpace ℝ (Fin n)`. -/
@[expose]
noncomputable def lieDerivVec {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ (gradient J x) (f x)
theorem lieDerivVec_def {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivVec J f x = inner ℝ (gradient J x) (f x) := rfl
@[simp, grind =] theorem lieDerivVec_apply {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivVec J f x = inner ℝ (gradient J x) (f x) := rfl

/-- When `J` is differentiable at `x`, `Papers.arxiv_2210_01341.lieDerivVec J f x` coincides with
the Fréchet directional derivative `fderiv ℝ J x (f x)`. -/
theorem lieDerivVec_eq_fderiv {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hJ : DifferentiableAt ℝ J x) :
    lieDerivVec J f x = fderiv ℝ J x (f x) :=
  hJ.hasGradientAt.fderiv_apply.symm

/-- Coordinate dot-product representation of `Papers.arxiv_2210_01341.lieDerivVec`. -/
theorem lieDerivVec_eq_dotProduct {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivVec J f x = WithLp.ofLp (gradient J x) ⬝ᵥ WithLp.ofLp (f x) := by
  rw [lieDerivVec_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Row vector `ℒ_g J(x) = ∇J(x)ᵀ g(x)` (indexed by `Fin m → ℝ`) of Lie derivatives of `J` along
the columns of the control matrix `g(x)`. -/
@[expose]
noncomputable def lieDerivMat {n m : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  fun j ↦ ∑ i : Fin n, gradient J x i * g x i j
theorem lieDerivMat_def {n m : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivMat J g x = fun j ↦ ∑ i : Fin n, gradient J x i * g x i j := rfl
@[simp, grind =] theorem lieDerivMat_apply {n m : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    lieDerivMat J g x j = ∑ i : Fin n, gradient J x i * g x i j := rfl

/-- `Papers.arxiv_2210_01341.lieDerivMat J g x` is the vector-matrix product `∇J(x)ᵀ g(x)`. -/
theorem lieDerivMat_eq_vecMul {n m : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivMat J g x = WithLp.ofLp (gradient J x) ᵥ* g x := rfl

/-- Taking the dot product of `Papers.arxiv_2210_01341.lieDerivMat J g x` with `u` equals
`∇J(x)ᵀ (g(x) u)`. -/
theorem lieDerivMat_dotProduct {n m : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : Fin m → ℝ) :
    lieDerivMat J g x ⬝ᵥ u = WithLp.ofLp (gradient J x) ⬝ᵥ (g x *ᵥ u) := by
  rw [lieDerivMat_eq_vecMul, Matrix.dotProduct_mulVec]

/-- Control Lyapunov condition value `CLC(x, uBar) = ∇V(x)ᵀ F(x) uBar + α_V(V(x))`. -/
@[expose]
noncomputable def clcVal {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (αV : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  WithLp.ofLp (gradient V x) ⬝ᵥ (systemMatrix f g x *ᵥ WithLp.ofLp uBar) + αV (V x)
theorem clcVal_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (αV : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    clcVal f g V αV x uBar =
      WithLp.ofLp (gradient V x) ⬝ᵥ (systemMatrix f g x *ᵥ WithLp.ofLp uBar) + αV (V x) := rfl
@[simp, grind =] theorem clcVal_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (αV : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    clcVal f g V αV x uBar =
      WithLp.ofLp (gradient V x) ⬝ᵥ (systemMatrix f g x *ᵥ WithLp.ofLp uBar) + αV (V x) := rfl

/-- Evaluating `Papers.arxiv_2210_01341.clcVal` at
`Papers.arxiv_2210_01341.augmentedControl u` recovers the Lie-derivative expansion
`ℒ_f V(x) + ℒ_g V(x) u + α_V(V(x))`. -/
theorem clcVal_augmentedControl {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    clcVal f g V αV x (augmentedControl u) =
      lieDerivVec V f x + lieDerivMat V g x ⬝ᵥ WithLp.ofLp u + αV (V x) := by
  have hmul : systemMatrix f g x *ᵥ WithLp.ofLp (augmentedControl u) =
      WithLp.ofLp (f x) + g x *ᵥ WithLp.ofLp u :=
    funext (systemMatrix_mulVec_augmentedControl_apply f g x u)
  rw [clcVal_def, hmul, dotProduct_add, ← lieDerivVec_eq_dotProduct, ← lieDerivMat_dotProduct]

/-- Positive definiteness of a scalar function `V : EuclideanSpace ℝ (Fin n) → ℝ`:
`V 0 = 0` and `0 < V x` for all `x ≠ 0`. -/
@[expose]
def IsPositiveDefiniteFn {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  V 0 = 0 ∧ ∀ x, x ≠ 0 → 0 < V x
theorem isPositiveDefiniteFn_def {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPositiveDefiniteFn V = (V 0 = 0 ∧ ∀ x, x ≠ 0 → 0 < V x) := rfl
@[simp, grind =] theorem isPositiveDefiniteFn_iff {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsPositiveDefiniteFn V ↔ V 0 = 0 ∧ ∀ x, x ≠ 0 → 0 < V x := Iff.rfl

namespace IsPositiveDefiniteFn
variable {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
theorem map_zero (hV : IsPositiveDefiniteFn V) : V 0 = 0 := hV.1
theorem pos (hV : IsPositiveDefiniteFn V) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < V x :=
  hV.2 x hx
/-- Every positive-definite function is globally nonnegative. -/
theorem nonneg (hV : IsPositiveDefiniteFn V) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ V x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hV.map_zero]
  · exact (hV.pos hx).le
/-- A positive-definite function vanishes at `x` if and only if `x = 0`. -/
theorem eq_zero_iff (hV : IsPositiveDefiniteFn V) {x : EuclideanSpace ℝ (Fin n)} :
    V x = 0 ↔ x = 0 :=
  ⟨fun hx ↦ by_contra fun hne ↦ (hV.pos hne).ne' hx, fun hx ↦ hx ▸ hV.map_zero⟩
end IsPositiveDefiniteFn

/-- Control Lyapunov Function (CLF) on `X` for the control-affine system `(f, g)`: continuously
differentiable, positive definite, and admitting a class-$\mathcal{K}$ comparison function `αV`
such that the `EReal`-valued infimum of `Papers.arxiv_2210_01341.clcVal` over
`Papers.arxiv_2210_01341.augmentedInputSet m` is nonpositive on `X \ {0}`. -/
@[expose]
def IsControlLyapunovFunction {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 V ∧ IsPositiveDefiniteFn V ∧ ∃ αV : ℝ → ℝ, IsClassK αV ∧
    ∀ x ∈ X, x ≠ 0 → (⨅ uBar ∈ augmentedInputSet m, (clcVal f g V αV x uBar : EReal)) ≤ 0
theorem isControlLyapunovFunction_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (V : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsControlLyapunovFunction f g X V =
      (ContDiff ℝ 1 V ∧ IsPositiveDefiniteFn V ∧ ∃ αV : ℝ → ℝ, IsClassK αV ∧ ∀ x ∈ X, x ≠ 0 →
        (⨅ uBar ∈ augmentedInputSet m, (clcVal f g V αV x uBar : EReal)) ≤ 0) := rfl
@[simp, grind =] theorem isControlLyapunovFunction_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsControlLyapunovFunction f g X V ↔
      ContDiff ℝ 1 V ∧ IsPositiveDefiniteFn V ∧ ∃ αV : ℝ → ℝ, IsClassK αV ∧ ∀ x ∈ X, x ≠ 0 →
        (⨅ uBar ∈ augmentedInputSet m, (clcVal f g V αV x uBar : EReal)) ≤ 0 := Iff.rfl

private lemma dotProduct_self_pos_of_ne_zero {m : ℕ} {b : Fin m → ℝ} (hb : b ≠ 0) :
    0 < b ⬝ᵥ b := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, b j₀ ≠ 0 := Function.ne_iff.mp hb
  rw [dotProduct]
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (b j))
    ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩

private lemma exists_clcVal_nonpos_of_artstein {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hcond : lieDerivMat V g x = 0 → lieDerivVec V f x + αV (V x) ≤ 0) :
    ∃ uBar ∈ augmentedInputSet m, clcVal f g V αV x uBar ≤ 0 := by
  by_cases hb0 : lieDerivMat V g x = 0
  · refine ⟨augmentedControl 0, augmentedControl_mem_augmentedInputSet 0, ?_⟩
    rw [clcVal_augmentedControl, hb0, zero_dotProduct, add_zero]
    exact hcond hb0
  · have hbb : 0 < lieDerivMat V g x ⬝ᵥ lieDerivMat V g x := dotProduct_self_pos_of_ne_zero hb0
    let a : ℝ := lieDerivVec V f x + αV (V x)
    let c : ℝ := -(max a 0 / (lieDerivMat V g x ⬝ᵥ lieDerivMat V g x))
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (c • lieDerivMat V g x)
    refine ⟨augmentedControl u, augmentedControl_mem_augmentedInputSet u, ?_⟩
    have hdot : lieDerivMat V g x ⬝ᵥ WithLp.ofLp u = -max a 0 := by
      change lieDerivMat V g x ⬝ᵥ (c • lieDerivMat V g x) = -max a 0
      rw [dotProduct_smul, smul_eq_mul]; dsimp [c]; field_simp [hbb.ne']
    rw [clcVal_augmentedControl, hdot]; linarith [le_max_left a 0]

/-- Exact Artstein characterization of the CLF infimum condition: the `EReal` infimum of
`Papers.arxiv_2210_01341.clcVal` over `Papers.arxiv_2210_01341.augmentedInputSet m` is
nonpositive if and only if `lieDerivVec V f x + αV (V x) ≤ 0` whenever
`lieDerivMat V g x = 0`. -/
theorem iInf_clcVal_le_zero_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (⨅ uBar ∈ augmentedInputSet m, (clcVal f g V αV x uBar : EReal)) ≤ 0 ↔
      (lieDerivMat V g x = 0 → lieDerivVec V f x + αV (V x) ≤ 0) := by
  constructor
  · intro hinf hb0
    have hle : ((lieDerivVec V f x + αV (V x) : ℝ) : EReal) ≤
        ⨅ uBar ∈ augmentedInputSet m, (clcVal f g V αV x uBar : EReal) := by
      refine le_iInf₂ fun uBar hu ↦ ?_
      rw [augmentedInputSet_eq_range_augmentedControl] at hu
      rcases hu with ⟨u, rfl⟩
      rw [clcVal_augmentedControl, hb0, zero_dotProduct, add_zero]
    exact EReal.coe_le_coe_iff.mp (hle.trans hinf)
  · intro hcond
    rcases exists_clcVal_nonpos_of_artstein f g V αV x hcond with ⟨uBar, hu, hval⟩
    exact iInf₂_le_of_le uBar hu (EReal.coe_le_coe_iff.mpr hval)

/-- Artstein reformulation of `Papers.arxiv_2210_01341.IsControlLyapunovFunction`. -/
theorem isControlLyapunovFunction_iff_artstein {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsControlLyapunovFunction f g X V ↔
      ContDiff ℝ 1 V ∧ IsPositiveDefiniteFn V ∧
        ∃ αV : ℝ → ℝ, IsClassK αV ∧
          ∀ x ∈ X, x ≠ 0 → lieDerivMat V g x = 0 → lieDerivVec V f x + αV (V x) ≤ 0 := by
  simp_rw [isControlLyapunovFunction_iff, iInf_clcVal_le_zero_iff]

/-- Over `Papers.arxiv_2210_01341.augmentedInputSet m`, the infimum condition
`(⨅ uBar ∈ augmentedInputSet m, (clcVal f g V αV x uBar : EReal)) ≤ 0` is equivalent to the
existence of `uBar ∈ augmentedInputSet m` satisfying `clcVal f g V αV x uBar ≤ 0`. -/
theorem exists_clcVal_nonpos_iff_iInf_le_zero {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (∃ uBar ∈ augmentedInputSet m, clcVal f g V αV x uBar ≤ 0) ↔
      (⨅ uBar ∈ augmentedInputSet m, (clcVal f g V αV x uBar : EReal)) ≤ 0 := by
  constructor
  · rintro ⟨uBar, hu, hval⟩
    exact iInf₂_le_of_le uBar hu (EReal.coe_le_coe_iff.mpr hval)
  · intro hinf
    exact exists_clcVal_nonpos_of_artstein f g V αV x
      ((iInf_clcVal_le_zero_iff f g V αV x).mp hinf)

/-- Safe set `{x : EuclideanSpace ℝ (Fin n) | 0 ≤ h x}` specified as the zero superlevel set of a
barrier candidate `h`. -/
@[expose]
def cbfZeroSuperlevelSet {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ h x}
theorem cbfZeroSuperlevelSet_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    cbfZeroSuperlevelSet h = {x | 0 ≤ h x} := rfl
@[simp, grind =] theorem mem_cbfZeroSuperlevelSet_iff {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ cbfZeroSuperlevelSet h ↔ 0 ≤ h x := Iff.rfl

/-- When `h` is continuous, `Papers.arxiv_2210_01341.cbfZeroSuperlevelSet h` is closed. -/
theorem isClosed_cbfZeroSuperlevelSet {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Continuous h) : IsClosed (cbfZeroSuperlevelSet h) :=
  isClosed_le continuous_const hh

/-- Control barrier condition value `CBC(x, uBar) = ∇h(x)ᵀ F(x) uBar + α_h(h(x))`. -/
@[expose]
noncomputable def cbcVal {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (αh : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  WithLp.ofLp (gradient h x) ⬝ᵥ (systemMatrix f g x *ᵥ WithLp.ofLp uBar) + αh (h x)
theorem cbcVal_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (αh : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    cbcVal f g h αh x uBar =
      WithLp.ofLp (gradient h x) ⬝ᵥ (systemMatrix f g x *ᵥ WithLp.ofLp uBar) + αh (h x) := rfl
@[simp, grind =] theorem cbcVal_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (αh : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    cbcVal f g h αh x uBar =
      WithLp.ofLp (gradient h x) ⬝ᵥ (systemMatrix f g x *ᵥ WithLp.ofLp uBar) + αh (h x) := rfl

private lemma cbcVal_eq_clcVal {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    cbcVal f g h αh x uBar = clcVal f g h αh x uBar := rfl

/-- Evaluating `Papers.arxiv_2210_01341.cbcVal` at
`Papers.arxiv_2210_01341.augmentedControl u` recovers the Lie-derivative expansion
`ℒ_f h(x) + ℒ_g h(x) u + α_h(h(x))`. -/
theorem cbcVal_augmentedControl {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    cbcVal f g h αh x (augmentedControl u) =
      lieDerivVec h f x + lieDerivMat h g x ⬝ᵥ WithLp.ofLp u + αh (h x) := by
  rw [cbcVal_eq_clcVal, clcVal_augmentedControl]

/-- Control Barrier Function (CBF) on `X` for the control-affine system `(f, g)`: continuously
differentiable and admitting an extended class-$\mathcal{K}_\infty$ function `αh` such that the
`EReal`-valued supremum of `Papers.arxiv_2210_01341.cbcVal` over
`Papers.arxiv_2210_01341.augmentedInputSet m` is nonnegative throughout `X`. -/
@[expose]
def IsControlBarrierFunction {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ ∃ αh : ℝ → ℝ, ODE.IsExtendedClassKInf αh ∧
    ∀ x ∈ X, (0 : EReal) ≤ ⨆ uBar ∈ augmentedInputSet m, (cbcVal f g h αh x uBar : EReal)
theorem isControlBarrierFunction_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsControlBarrierFunction f g X h =
      (ContDiff ℝ 1 h ∧ ∃ αh : ℝ → ℝ, ODE.IsExtendedClassKInf αh ∧ ∀ x ∈ X,
        (0 : EReal) ≤ ⨆ uBar ∈ augmentedInputSet m, (cbcVal f g h αh x uBar : EReal)) := rfl
@[simp, grind =] theorem isControlBarrierFunction_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsControlBarrierFunction f g X h ↔
      ContDiff ℝ 1 h ∧ ∃ αh : ℝ → ℝ, ODE.IsExtendedClassKInf αh ∧ ∀ x ∈ X,
        (0 : EReal) ≤ ⨆ uBar ∈ augmentedInputSet m, (cbcVal f g h αh x uBar : EReal) := Iff.rfl

private lemma exists_cbcVal_nonneg_of_artstein {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hcond : lieDerivMat h g x = 0 → 0 ≤ lieDerivVec h f x + αh (h x)) :
    ∃ uBar ∈ augmentedInputSet m, 0 ≤ cbcVal f g h αh x uBar := by
  by_cases hb0 : lieDerivMat h g x = 0
  · refine ⟨augmentedControl 0, augmentedControl_mem_augmentedInputSet 0, ?_⟩
    rw [cbcVal_augmentedControl, hb0, zero_dotProduct, add_zero]
    exact hcond hb0
  · have hbb : 0 < lieDerivMat h g x ⬝ᵥ lieDerivMat h g x := dotProduct_self_pos_of_ne_zero hb0
    let a : ℝ := lieDerivVec h f x + αh (h x)
    let c : ℝ := max (-a) 0 / (lieDerivMat h g x ⬝ᵥ lieDerivMat h g x)
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (c • lieDerivMat h g x)
    refine ⟨augmentedControl u, augmentedControl_mem_augmentedInputSet u, ?_⟩
    have hdot : lieDerivMat h g x ⬝ᵥ WithLp.ofLp u = max (-a) 0 := by
      change lieDerivMat h g x ⬝ᵥ (c • lieDerivMat h g x) = max (-a) 0
      rw [dotProduct_smul, smul_eq_mul]; dsimp [c]; field_simp [hbb.ne']
    rw [cbcVal_augmentedControl, hdot]; linarith [le_max_left (-a) 0]

/-- Exact Artstein characterization of the CBF supremum condition: the `EReal` supremum of
`Papers.arxiv_2210_01341.cbcVal` over `Papers.arxiv_2210_01341.augmentedInputSet m` is
nonnegative if and only if `0 ≤ lieDerivVec h f x + αh (h x)` whenever
`lieDerivMat h g x = 0`. -/
theorem zero_le_iSup_cbcVal_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (0 : EReal) ≤ ⨆ uBar ∈ augmentedInputSet m, (cbcVal f g h αh x uBar : EReal) ↔
      (lieDerivMat h g x = 0 → 0 ≤ lieDerivVec h f x + αh (h x)) := by
  constructor
  · intro hsup hb0
    have hge : (⨆ uBar ∈ augmentedInputSet m, (cbcVal f g h αh x uBar : EReal)) ≤
        ((lieDerivVec h f x + αh (h x) : ℝ) : EReal) := by
      refine iSup₂_le fun uBar hu ↦ ?_
      rw [augmentedInputSet_eq_range_augmentedControl] at hu
      rcases hu with ⟨u, rfl⟩
      rw [cbcVal_augmentedControl, hb0, zero_dotProduct, add_zero]
    exact EReal.coe_le_coe_iff.mp (hsup.trans hge)
  · intro hcond
    rcases exists_cbcVal_nonneg_of_artstein f g h αh x hcond with ⟨uBar, hu, hval⟩
    exact le_iSup₂_of_le uBar hu (EReal.coe_le_coe_iff.mpr hval)

/-- Artstein reformulation of `Papers.arxiv_2210_01341.IsControlBarrierFunction`. -/
theorem isControlBarrierFunction_iff_artstein {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsControlBarrierFunction f g X h ↔
      ContDiff ℝ 1 h ∧
        ∃ αh : ℝ → ℝ, ODE.IsExtendedClassKInf αh ∧
          ∀ x ∈ X, lieDerivMat h g x = 0 → 0 ≤ lieDerivVec h f x + αh (h x) := by
  simp_rw [isControlBarrierFunction_iff, zero_le_iSup_cbcVal_iff]

/-- Over `Papers.arxiv_2210_01341.augmentedInputSet m`, the supremum condition
`0 ≤ ⨆ uBar ∈ augmentedInputSet m, (cbcVal f g h αh x uBar : EReal)` is equivalent to the
existence of `uBar ∈ augmentedInputSet m` satisfying `0 ≤ cbcVal f g h αh x uBar`. -/
theorem exists_cbcVal_nonneg_iff_zero_le_iSup {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (∃ uBar ∈ augmentedInputSet m, 0 ≤ cbcVal f g h αh x uBar) ↔
      (0 : EReal) ≤ ⨆ uBar ∈ augmentedInputSet m, (cbcVal f g h αh x uBar : EReal) := by
  constructor
  · rintro ⟨uBar, hu, hval⟩
    exact le_iSup₂_of_le uBar hu (EReal.coe_le_coe_iff.mpr hval)
  · intro hsup
    exact exists_cbcVal_nonneg_of_artstein f g h αh x
      ((zero_le_iSup_cbcVal_iff f g h αh x).mp hsup)

/-- Feasibility predicate for the baseline CLF-CBF-QP at state `x`:
`uBar ∈ U`, `0 ≤ δ`, `clcVal f g V αV x uBar ≤ δ`, and `0 ≤ cbcVal f g h αh x uBar`. -/
@[expose]
def IsBaselineCLFCBFQPFeasible {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) : Prop :=
  uBar ∈ U ∧ 0 ≤ δ ∧ clcVal f g V αV x uBar ≤ δ ∧ 0 ≤ cbcVal f g h αh x uBar
theorem isBaselineCLFCBFQPFeasible_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) :
    IsBaselineCLFCBFQPFeasible f g V αV h αh U x uBar δ =
      (uBar ∈ U ∧ 0 ≤ δ ∧ clcVal f g V αV x uBar ≤ δ ∧ 0 ≤ cbcVal f g h αh x uBar) := rfl
@[simp, grind =] theorem isBaselineCLFCBFQPFeasible_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {αV : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {αh : ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x : EuclideanSpace ℝ (Fin n)}
    {uBar : EuclideanSpace ℝ (Fin (m + 1))} {δ : ℝ} :
    IsBaselineCLFCBFQPFeasible f g V αV h αh U x uBar δ ↔
      uBar ∈ U ∧ 0 ≤ δ ∧ clcVal f g V αV x uBar ≤ δ ∧ 0 ≤ cbcVal f g h αh x uBar := Iff.rfl

/-- Objective `‖uBar - kBar‖ ^ 2 + lam * δ ^ 2` of the baseline CLF-CBF-QP. -/
@[expose]
noncomputable def baselineCLFCBFQPObj {m : ℕ} (kBar : EuclideanSpace ℝ (Fin (m + 1))) (lam : ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) : ℝ :=
  ‖uBar - kBar‖ ^ 2 + lam * δ ^ 2
theorem baselineCLFCBFQPObj_def {m : ℕ} (kBar : EuclideanSpace ℝ (Fin (m + 1))) (lam : ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) :
    baselineCLFCBFQPObj kBar lam uBar δ = ‖uBar - kBar‖ ^ 2 + lam * δ ^ 2 := rfl
@[simp, grind =] theorem baselineCLFCBFQPObj_apply {m : ℕ} (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (lam : ℝ) (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) :
    baselineCLFCBFQPObj kBar lam uBar δ = ‖uBar - kBar‖ ^ 2 + lam * δ ^ 2 := rfl

/-- For `0 ≤ lam`, `Papers.arxiv_2210_01341.baselineCLFCBFQPObj` is globally nonnegative. -/
theorem baselineCLFCBFQPObj_nonneg {m : ℕ} (kBar : EuclideanSpace ℝ (Fin (m + 1))) {lam : ℝ}
    (hlam : 0 ≤ lam) (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) :
    0 ≤ baselineCLFCBFQPObj kBar lam uBar δ := by
  rw [baselineCLFCBFQPObj_def]; positivity

/-- Global optimality predicate for the baseline CLF-CBF-QP at state `x`: `(uBar, δ)` is feasible
and minimizes `Papers.arxiv_2210_01341.baselineCLFCBFQPObj kBar lam` over all feasible pairs. -/
@[expose]
def IsBaselineCLFCBFQPOptimal {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) : Prop :=
  IsBaselineCLFCBFQPFeasible f g V αV h αh U x uBar δ ∧
    ∀ uBar' δ', IsBaselineCLFCBFQPFeasible f g V αV h αh U x uBar' δ' →
      baselineCLFCBFQPObj kBar lam uBar δ ≤ baselineCLFCBFQPObj kBar lam uBar' δ'

theorem isBaselineCLFCBFQPOptimal_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) :
    IsBaselineCLFCBFQPOptimal f g V αV h αh U kBar lam x uBar δ =
      (IsBaselineCLFCBFQPFeasible f g V αV h αh U x uBar δ ∧
        ∀ uBar' δ', IsBaselineCLFCBFQPFeasible f g V αV h αh U x uBar' δ' →
          baselineCLFCBFQPObj kBar lam uBar δ ≤ baselineCLFCBFQPObj kBar lam uBar' δ') := rfl

@[simp, grind =] theorem isBaselineCLFCBFQPOptimal_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {αV : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {αh : ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} {kBar : EuclideanSpace ℝ (Fin (m + 1))}
    {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {uBar : EuclideanSpace ℝ (Fin (m + 1))} {δ : ℝ} :
    IsBaselineCLFCBFQPOptimal f g V αV h αh U kBar lam x uBar δ ↔
      IsBaselineCLFCBFQPFeasible f g V αV h αh U x uBar δ ∧
        ∀ uBar' δ', IsBaselineCLFCBFQPFeasible f g V αV h αh U x uBar' δ' →
          baselineCLFCBFQPObj kBar lam uBar δ ≤ baselineCLFCBFQPObj kBar lam uBar' δ' := Iff.rfl

/-- Whenever the nominal reference control `kBar` belongs to `U` and satisfies both
`clcVal f g V αV x kBar ≤ 0` and `0 ≤ cbcVal f g h αh x kBar`, the zero-slack pair `(kBar, 0)` is
globally optimal for the baseline CLF-CBF-QP for any `0 ≤ lam`. -/
theorem isBaselineCLFCBFQPOptimal_of_mem_zero_slack {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {αV : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {αh : ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} {kBar : EuclideanSpace ℝ (Fin (m + 1))}
    {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hk : kBar ∈ U) (hclc : clcVal f g V αV x kBar ≤ 0)
    (hcbc : 0 ≤ cbcVal f g h αh x kBar) (hlam : 0 ≤ lam) :
    IsBaselineCLFCBFQPOptimal f g V αV h αh U kBar lam x kBar 0 := by
  refine ⟨⟨hk, le_rfl, hclc, hcbc⟩, fun uBar' δ' _ ↦ ?_⟩
  have hzero : baselineCLFCBFQPObj kBar lam kBar 0 = 0 := by simp [baselineCLFCBFQPObj_apply]
  rw [hzero]
  exact baselineCLFCBFQPObj_nonneg kBar hlam uBar' δ'

private lemma clcVal_combo {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (J : EuclideanSpace ℝ (Fin n) → ℝ) (αJ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u₁ u₂ : EuclideanSpace ℝ (Fin (m + 1))) {a b : ℝ} (hab : a + b = 1) :
    clcVal f g J αJ x (a • u₁ + b • u₂) =
      a * clcVal f g J αJ x u₁ + b * clcVal f g J αJ x u₂ := by
  have hof : WithLp.ofLp (a • u₁ + b • u₂) = a • WithLp.ofLp u₁ + b • WithLp.ofLp u₂ := rfl
  rw [clcVal_def, clcVal_def, clcVal_def, hof, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linear_combination αJ (J x) * hab.symm

/-- Whenever the admissible control set `U` is convex, the feasible set of `(uBar, δ)` pairs for
the baseline CLF-CBF-QP is convex over `ℝ`. -/
theorem convex_baselineCLFCBFQPFeasibleSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (x : EuclideanSpace ℝ (Fin n))
    (hU : Convex ℝ U) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ |
      IsBaselineCLFCBFQPFeasible f g V αV h αh U x p.1 p.2} := by
  rintro ⟨u₁, δ₁⟩ ⟨hu₁, hδ₁, hclc₁, hcbc₁⟩ ⟨u₂, δ₂⟩ ⟨hu₂, hδ₂, hclc₂, hcbc₂⟩ a b ha hb hab
  refine ⟨hU hu₁ hu₂ ha hb hab, add_nonneg (mul_nonneg ha hδ₁) (mul_nonneg hb hδ₂), ?_, ?_⟩
  · change clcVal f g V αV x (a • u₁ + b • u₂) ≤ a * δ₁ + b * δ₂
    rw [clcVal_combo f g V αV x u₁ u₂ hab]; nlinarith
  · change 0 ≤ cbcVal f g h αh x (a • u₁ + b • u₂)
    rw [cbcVal_eq_clcVal, clcVal_combo f g h αh x u₁ u₂ hab, ← cbcVal_eq_clcVal,
      ← cbcVal_eq_clcVal]
    nlinarith

/-- For `0 ≤ lam`, the baseline CLF-CBF-QP objective is convex on
`EuclideanSpace ℝ (Fin (m + 1)) × ℝ`. -/
theorem convexOn_baselineCLFCBFQPObj {m : ℕ}
    (kBar : EuclideanSpace ℝ (Fin (m + 1))) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦ baselineCLFCBFQPObj kBar lam p.1 p.2) := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨u₁, δ₁⟩ - ⟨u₂, δ₂⟩ - a b ha hb hab
  simp only [baselineCLFCBFQPObj_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  have hsub : (a • u₁ + b • u₂) - kBar = a • (u₁ - kBar) + b • (u₂ - kBar) := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (kBar i) * hab
  have htri : ‖(a • u₁ + b • u₂) - kBar‖ ≤ a * ‖u₁ - kBar‖ + b * ‖u₂ - kBar‖ := by
    rw [hsub]
    calc
      ‖a • (u₁ - kBar) + b • (u₂ - kBar)‖ ≤ ‖a • (u₁ - kBar)‖ + ‖b • (u₂ - kBar)‖ :=
        norm_add_le _ _
      _ = a * ‖u₁ - kBar‖ + b * ‖u₂ - kBar‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hnorm_sq :
      ‖(a • u₁ + b • u₂) - kBar‖ ^ 2 ≤ a * ‖u₁ - kBar‖ ^ 2 + b * ‖u₂ - kBar‖ ^ 2 := by
    have hsq1 : ‖(a • u₁ + b • u₂) - kBar‖ ^ 2 ≤ (a * ‖u₁ - kBar‖ + b * ‖u₂ - kBar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff :
        a * ‖u₁ - kBar‖ ^ 2 + b * ‖u₂ - kBar‖ ^ 2 - (a * ‖u₁ - kBar‖ + b * ‖u₂ - kBar‖) ^ 2 =
          a * b * (‖u₁ - kBar‖ - ‖u₂ - kBar‖) ^ 2 := by
      linear_combination (a * ‖u₁ - kBar‖ ^ 2 + b * ‖u₂ - kBar‖ ^ 2) * hab.symm
    have hnn : 0 ≤ a * b * (‖u₁ - kBar‖ - ‖u₂ - kBar‖) ^ 2 := by positivity
    linarith
  have hdelta_sq : (a * δ₁ + b * δ₂) ^ 2 ≤ a * δ₁ ^ 2 + b * δ₂ ^ 2 := by
    have hdiff : a * δ₁ ^ 2 + b * δ₂ ^ 2 - (a * δ₁ + b * δ₂) ^ 2 = a * b * (δ₁ - δ₂) ^ 2 := by
      linear_combination (a * δ₁ ^ 2 + b * δ₂ ^ 2) * hab.symm
    have hnn : 0 ≤ a * b * (δ₁ - δ₂) ^ 2 := by positivity
    linarith
  linarith [mul_le_mul_of_nonneg_left hdelta_sq hlam]

/-- Slack-relaxation feasibility: for any `uBar ∈ U` satisfying `0 ≤ cbcVal f g h αh x uBar`,
choosing `δ = max (clcVal f g V αV x uBar) 0` makes `(uBar, δ)` feasible for the baseline
CLF-CBF-QP. -/
theorem isBaselineCLFCBFQPFeasible_max_zero_of_cbcVal_nonneg {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x : EuclideanSpace ℝ (Fin n)}
    {uBar : EuclideanSpace ℝ (Fin (m + 1))}
    (hu : uBar ∈ U) (hcbc : 0 ≤ cbcVal f g h αh x uBar) :
    IsBaselineCLFCBFQPFeasible f g V αV h αh U x uBar (max (clcVal f g V αV x uBar) 0) :=
  ⟨hu, le_max_right _ _, le_max_left _ _, hcbc⟩

/-- Whenever there exists `uBar ∈ U` satisfying `0 ≤ cbcVal f g h αh x uBar`, the baseline
CLF-CBF-QP admits a feasible `(uBar, δ)` pair. -/
theorem exists_baselineCLFCBFQPFeasible_of_exists_cbcVal_nonneg {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x : EuclideanSpace ℝ (Fin n)}
    (hex : ∃ uBar ∈ U, 0 ≤ cbcVal f g h αh x uBar) :
    ∃ uBar δ, IsBaselineCLFCBFQPFeasible f g V αV h αh U x uBar δ := by
  rcases hex with ⟨uBar, hu, hcbc⟩
  exact ⟨uBar, max (clcVal f g V αV x uBar) 0,
    isBaselineCLFCBFQPFeasible_max_zero_of_cbcVal_nonneg f g V αV h αh hu hcbc⟩

/-- If `h` is a CBF on `X` for `(f, g)`, then there exists an extended class-$\mathcal{K}_\infty$
function `αh` such that for every `V`, `αV`, and `x ∈ X`, the baseline CLF-CBF-QP over
`Papers.arxiv_2210_01341.augmentedInputSet m` is feasible at `x`. -/
theorem IsControlBarrierFunction.exists_baselineCLFCBFQPFeasible {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : IsControlBarrierFunction f g X h) :
    ∃ αh : ℝ → ℝ, ODE.IsExtendedClassKInf αh ∧
      ∀ (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ),
        ∀ x ∈ X, ∃ uBar δ,
          IsBaselineCLFCBFQPFeasible f g V αV h αh (augmentedInputSet m) x uBar δ := by
  rcases hh with ⟨_, αh, hαh, hsup⟩
  exact ⟨αh, hαh, fun V αV x hx ↦
    exists_baselineCLFCBFQPFeasible_of_exists_cbcVal_nonneg f g V αV h αh
      ((exists_cbcVal_nonneg_iff_zero_le_iSup f g h αh x).mpr (hsup x hx))⟩

end CertificatesAndBaselineQP

/-! ## 3. Uncertain System Model and Kronecker Vectorization -/

section UncertainKronecker

/-- Uncertain control-affine system matrix `F(x, ξ) = Ftilde(x) + ∑ j, ξ_j W_j(x)`. -/
@[expose]
def uncertainSystemMatrix {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : Fin k → ℝ) : Matrix (Fin n) (Fin (m + 1)) ℝ :=
  Ftilde x + ∑ j : Fin k, ξ j • W j x
theorem uncertainSystemMatrix_def {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : Fin k → ℝ) :
    uncertainSystemMatrix Ftilde W x ξ = Ftilde x + ∑ j : Fin k, ξ j • W j x := rfl
@[simp, grind =] theorem uncertainSystemMatrix_apply {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : Fin k → ℝ) (i : Fin n) (c : Fin (m + 1)) :
    uncertainSystemMatrix Ftilde W x ξ i c =
      Ftilde x i c + ∑ j : Fin k, ξ j * W j x i c := by
  simp [uncertainSystemMatrix_def, Matrix.sum_apply]
@[simp, grind =] theorem uncertainSystemMatrix_zero_right {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : uncertainSystemMatrix Ftilde W x 0 = Ftilde x := by
  simp [uncertainSystemMatrix_def]

/-- Uncertain control barrier condition
`CBC(x, uBar, ξ) = ∇h(x)ᵀ F(x, ξ) uBar + α_h(h(x))`. -/
@[expose]
noncomputable def uncertainCBC {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) : ℝ :=
  WithLp.ofLp (gradient h x) ⬝ᵥ (uncertainSystemMatrix Ftilde W x ξ *ᵥ WithLp.ofLp uBar) +
    αh (h x)
theorem uncertainCBC_def {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) :
    uncertainCBC Ftilde W h αh x uBar ξ =
      WithLp.ofLp (gradient h x) ⬝ᵥ (uncertainSystemMatrix Ftilde W x ξ *ᵥ WithLp.ofLp uBar) +
        αh (h x) := rfl
@[simp, grind =] theorem uncertainCBC_apply {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) :
    uncertainCBC Ftilde W h αh x uBar ξ =
      WithLp.ofLp (gradient h x) ⬝ᵥ (uncertainSystemMatrix Ftilde W x ξ *ᵥ WithLp.ofLp uBar) +
        αh (h x) := rfl

/-- Uncertain control Lyapunov condition
`CLC(x, uBar, ξ) = ∇V(x)ᵀ F(x, ξ) uBar + α_V(V(x))`. -/
@[expose]
noncomputable def uncertainCLC {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) : ℝ :=
  WithLp.ofLp (gradient V x) ⬝ᵥ (uncertainSystemMatrix Ftilde W x ξ *ᵥ WithLp.ofLp uBar) +
    αV (V x)
theorem uncertainCLC_def {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) :
    uncertainCLC Ftilde W V αV x uBar ξ =
      WithLp.ofLp (gradient V x) ⬝ᵥ (uncertainSystemMatrix Ftilde W x ξ *ᵥ WithLp.ofLp uBar) +
        αV (V x) := rfl
@[simp, grind =] theorem uncertainCLC_apply {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) :
    uncertainCLC Ftilde W V αV x uBar ξ =
      WithLp.ofLp (gradient V x) ⬝ᵥ (uncertainSystemMatrix Ftilde W x ξ *ᵥ WithLp.ofLp uBar) +
        αV (V x) := rfl

/-- At zero disturbance `ξ = 0` with `Ftilde = systemMatrix f g`,
`Papers.arxiv_2210_01341.uncertainCBC` reduces to `Papers.arxiv_2210_01341.cbcVal`. -/
theorem uncertainCBC_systemMatrix_zero {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    uncertainCBC (systemMatrix f g) W h αh x uBar 0 = cbcVal f g h αh x uBar := by
  simp only [uncertainCBC_apply, uncertainSystemMatrix_zero_right, cbcVal_apply]

/-- At zero disturbance `ξ = 0` with `Ftilde = systemMatrix f g`,
`Papers.arxiv_2210_01341.uncertainCLC` reduces to `Papers.arxiv_2210_01341.clcVal`. -/
theorem uncertainCLC_systemMatrix_zero {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    uncertainCLC (systemMatrix f g) W V αV x uBar 0 = clcVal f g V αV x uBar := by
  simp only [uncertainCLC_apply, uncertainSystemMatrix_zero_right, clcVal_apply]

/-- Column-stacked perturbation matrix
`W(x) = [vec(W_1(x)) ⋯ vec(W_k(x))]` in `Matrix (Fin (m + 1) × Fin n) (Fin k) ℝ`. -/
@[expose]
def perturbationVecMatrix {n m k : ℕ}
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin (m + 1) × Fin n) (Fin k) ℝ :=
  Matrix.of fun cr j ↦ Matrix.vec (W j x) cr
theorem perturbationVecMatrix_def {n m k : ℕ}
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    perturbationVecMatrix W x = Matrix.of fun cr j ↦ Matrix.vec (W j x) cr := rfl
@[simp, grind =] theorem perturbationVecMatrix_apply {n m k : ℕ}
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (cr : Fin (m + 1) × Fin n) (j : Fin k) :
    perturbationVecMatrix W x cr j = W j x cr.2 cr.1 := rfl

/-- Column-stacking vectorization identity: `vec(F(x, ξ)) = vec(Ftilde(x)) + W(x) ξ`. -/
theorem vec_uncertainSystemMatrix {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : Fin k → ℝ) :
    Matrix.vec (uncertainSystemMatrix Ftilde W x ξ) =
      Matrix.vec (Ftilde x) + perturbationVecMatrix W x *ᵥ ξ := by
  rw [uncertainSystemMatrix_def, Matrix.vec_add, Matrix.vec_sum]
  ext cr; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- `1 × n` gradient row matrix `[∇J(x)]ᵀ` in `Matrix (Fin 1) (Fin n) ℝ`. -/
@[expose]
noncomputable def gradRowMatrix {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin 1) (Fin n) ℝ :=
  Matrix.of fun _ i ↦ gradient J x i
theorem gradRowMatrix_def {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : gradRowMatrix J x = Matrix.of fun _ i ↦ gradient J x i := rfl
@[simp, grind =] theorem gradRowMatrix_apply {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (r : Fin 1) (i : Fin n) :
    gradRowMatrix J x r i = gradient J x i := rfl

/-- Nominal Kronecker coefficient vector `q_J(x) = (I_{m+1} ⊗ [∇J(x)]ᵀ) vec(Ftilde(x))`. -/
@[expose]
noncomputable def kroneckerNomVec {n m : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin (m + 1) → ℝ :=
  fun c ↦ (((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ⊗ₖ gradRowMatrix J x) *ᵥ
    Matrix.vec (Ftilde x)) (c, 0)
theorem kroneckerNomVec_def {n m : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    kroneckerNomVec J Ftilde x = fun c ↦
      (((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ⊗ₖ gradRowMatrix J x) *ᵥ
        Matrix.vec (Ftilde x)) (c, 0) := rfl
@[simp, grind =] theorem kroneckerNomVec_apply {n m : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (c : Fin (m + 1)) :
    kroneckerNomVec J Ftilde x c =
      (((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ⊗ₖ gradRowMatrix J x) *ᵥ
        Matrix.vec (Ftilde x)) (c, 0) := rfl

/-- Perturbation Kronecker coefficient matrix `R_J(x) = (I_{m+1} ⊗ [∇J(x)]ᵀ) W(x)`. -/
@[expose]
noncomputable def kroneckerPertMat {n m k : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin (m + 1)) (Fin k) ℝ :=
  Matrix.of fun c j ↦ (((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ⊗ₖ gradRowMatrix J x) *
    perturbationVecMatrix W x) (c, 0) j
theorem kroneckerPertMat_def {n m k : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    kroneckerPertMat J W x = Matrix.of fun c j ↦
      (((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ⊗ₖ gradRowMatrix J x) *
        perturbationVecMatrix W x) (c, 0) j := rfl
@[simp, grind =] theorem kroneckerPertMat_apply {n m k : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (c : Fin (m + 1)) (j : Fin k) :
    kroneckerPertMat J W x c j =
      (((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ⊗ₖ gradRowMatrix J x) *
        perturbationVecMatrix W x) (c, 0) j := rfl

/-- Applying `I_{m+1} ⊗ [∇J(x)]ᵀ` to `vec(X)` yields `[∇J(x)]ᵀ X` via
`Matrix.kronecker_mulVec_vec`. -/
theorem kronecker_gradRowMatrix_mulVec_vec {n m : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (X : Matrix (Fin n) (Fin (m + 1)) ℝ) (c : Fin (m + 1)) :
    (((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ⊗ₖ gradRowMatrix J x) *ᵥ Matrix.vec X) (c, 0) =
      (WithLp.ofLp (gradient J x) ᵥ* X) c := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one]
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- Explicit matrix-vector product formula for `Papers.arxiv_2210_01341.kroneckerNomVec`. -/
theorem kroneckerNomVec_eq_vecMul {n m : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    kroneckerNomVec J Ftilde x = WithLp.ofLp (gradient J x) ᵥ* Ftilde x :=
  funext (kronecker_gradRowMatrix_mulVec_vec J x (Ftilde x))

private lemma grad_dotProduct_uncertainSystemMatrix_eq_kronecker {n m k : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) :
    WithLp.ofLp (gradient J x) ⬝ᵥ (uncertainSystemMatrix Ftilde W x ξ *ᵥ WithLp.ofLp uBar) =
      WithLp.ofLp uBar ⬝ᵥ kroneckerNomVec J Ftilde x +
        WithLp.ofLp uBar ⬝ᵥ (kroneckerPertMat J W x *ᵥ ξ) := by
  have hvec :
      WithLp.ofLp (gradient J x) ᵥ* uncertainSystemMatrix Ftilde W x ξ =
        kroneckerNomVec J Ftilde x + kroneckerPertMat J W x *ᵥ ξ := by
    ext c
    rw [← kronecker_gradRowMatrix_mulVec_vec J x (uncertainSystemMatrix Ftilde W x ξ) c,
      vec_uncertainSystemMatrix, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    rfl
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, hvec, dotProduct_add]

/-- Kronecker bilinear decomposition of `Papers.arxiv_2210_01341.uncertainCBC`:
`CBC(x, uBar, ξ) = uBarᵀ q_h(x) + uBarᵀ R_h(x) ξ + α_h(h(x))`. -/
theorem uncertainCBC_eq_kronecker {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) :
    uncertainCBC Ftilde W h αh x uBar ξ =
      WithLp.ofLp uBar ⬝ᵥ kroneckerNomVec h Ftilde x +
        WithLp.ofLp uBar ⬝ᵥ (kroneckerPertMat h W x *ᵥ ξ) + αh (h x) := by
  rw [uncertainCBC_def, grad_dotProduct_uncertainSystemMatrix_eq_kronecker]

/-- Kronecker bilinear decomposition of `Papers.arxiv_2210_01341.uncertainCLC`:
`CLC(x, uBar, ξ) = uBarᵀ q_V(x) + uBarᵀ R_V(x) ξ + α_V(V(x))`. -/
theorem uncertainCLC_eq_kronecker {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) :
    uncertainCLC Ftilde W V αV x uBar ξ =
      WithLp.ofLp uBar ⬝ᵥ kroneckerNomVec V Ftilde x +
        WithLp.ofLp uBar ⬝ᵥ (kroneckerPertMat V W x *ᵥ ξ) + αV (V x) := by
  rw [uncertainCLC_def, grad_dotProduct_uncertainSystemMatrix_eq_kronecker]

/-- General bi-affine uncertain constraint function
`G(uBar, ξ) = uBarᵀ qVec + uBarᵀ RMat ξ + offset`. -/
@[expose]
def affineUncertainConstraint {m k : ℕ} (qVec : Fin (m + 1) → ℝ)
    (RMat : Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) : ℝ :=
  WithLp.ofLp uBar ⬝ᵥ qVec + WithLp.ofLp uBar ⬝ᵥ (RMat *ᵥ ξ) + offset
theorem affineUncertainConstraint_def {m k : ℕ} (qVec : Fin (m + 1) → ℝ)
    (RMat : Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) :
    affineUncertainConstraint qVec RMat offset uBar ξ =
      WithLp.ofLp uBar ⬝ᵥ qVec + WithLp.ofLp uBar ⬝ᵥ (RMat *ᵥ ξ) + offset := rfl
@[simp, grind =] theorem affineUncertainConstraint_apply {m k : ℕ} (qVec : Fin (m + 1) → ℝ)
    (RMat : Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) :
    affineUncertainConstraint qVec RMat offset uBar ξ =
      WithLp.ofLp uBar ⬝ᵥ qVec + WithLp.ofLp uBar ⬝ᵥ (RMat *ᵥ ξ) + offset := rfl

/-- Transpose bilinear identity `uBarᵀ (RMat ξ) = (RMatᵀ uBar)ᵀ ξ`. -/
theorem dotProduct_mulVec_eq_transpose_mulVec_dotProduct {m k : ℕ}
    (RMat : Matrix (Fin (m + 1)) (Fin k) ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) :
    WithLp.ofLp uBar ⬝ᵥ (RMat *ᵥ ξ) = (RMatᵀ *ᵥ WithLp.ofLp uBar) ⬝ᵥ ξ := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Transpose representation of `Papers.arxiv_2210_01341.affineUncertainConstraint` isolating
`RMatᵀ uBar`. -/
theorem affineUncertainConstraint_eq_transpose {m k : ℕ} (qVec : Fin (m + 1) → ℝ)
    (RMat : Matrix (Fin (m + 1)) (Fin k) ℝ) (offset : ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) :
    affineUncertainConstraint qVec RMat offset uBar ξ =
      WithLp.ofLp uBar ⬝ᵥ qVec + (RMatᵀ *ᵥ WithLp.ofLp uBar) ⬝ᵥ ξ + offset := by
  rw [affineUncertainConstraint_def, dotProduct_mulVec_eq_transpose_mulVec_dotProduct]

/-- `Papers.arxiv_2210_01341.uncertainCBC` is an instance of
`Papers.arxiv_2210_01341.affineUncertainConstraint`. -/
theorem uncertainCBC_eq_affineUncertainConstraint {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) :
    uncertainCBC Ftilde W h αh x uBar ξ =
      affineUncertainConstraint (kroneckerNomVec h Ftilde x) (kroneckerPertMat h W x) (αh (h x))
        uBar ξ :=
  uncertainCBC_eq_kronecker Ftilde W h αh x uBar ξ

/-- `Papers.arxiv_2210_01341.uncertainCLC` is an instance of
`Papers.arxiv_2210_01341.affineUncertainConstraint`. -/
theorem uncertainCLC_eq_affineUncertainConstraint {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) :
    uncertainCLC Ftilde W V αV x uBar ξ =
      affineUncertainConstraint (kroneckerNomVec V Ftilde x) (kroneckerPertMat V W x) (αV (V x))
        uBar ξ :=
  uncertainCLC_eq_kronecker Ftilde W V αV x uBar ξ

/-- The negated safety residual `-CBC(x, uBar, ξ)` equals
`Papers.arxiv_2210_01341.affineUncertainConstraint` with negated Kronecker coefficients and
offset `-α_h(h(x))`. -/
theorem neg_uncertainCBC_eq_affineUncertainConstraint {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) :
    -uncertainCBC Ftilde W h αh x uBar ξ =
      affineUncertainConstraint (-kroneckerNomVec h Ftilde x) (-kroneckerPertMat h W x)
        (-αh (h x)) uBar ξ := by
  rw [uncertainCBC_eq_kronecker, affineUncertainConstraint_def, dotProduct_neg, Matrix.neg_mulVec,
    dotProduct_neg]
  ring

/-- The slack-shifted stability residual `CLC(x, uBar, ξ) - δ` equals
`Papers.arxiv_2210_01341.affineUncertainConstraint` with offset `α_V(V(x)) - δ`. -/
theorem uncertainCLC_sub_eq_affineUncertainConstraint {n m k : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (ξ : Fin k → ℝ) :
    uncertainCLC Ftilde W V αV x uBar ξ - δ =
      affineUncertainConstraint (kroneckerNomVec V Ftilde x) (kroneckerPertMat V W x)
        (αV (V x) - δ) uBar ξ := by
  rw [uncertainCLC_eq_kronecker, affineUncertainConstraint_def]; ring

end UncertainKronecker

/-! ## 4. Rotated Second-Order Cone Objective Equivalence -/

section SOCObjective

/-- Second-order cone epigraph inequality
`√(‖2 • (uBar - kBar)‖ ^ 2 + (y - 1) ^ 2) ≤ y + 1` reformulating the quadratic objective bound
`‖uBar - kBar‖ ^ 2 ≤ y`. -/
@[expose]
def socObjectiveIneq {m : ℕ} (kBar uBar : EuclideanSpace ℝ (Fin (m + 1))) (y : ℝ) : Prop :=
  Real.sqrt (‖(2 : ℝ) • (uBar - kBar)‖ ^ 2 + (y - 1) ^ 2) ≤ y + 1
theorem socObjectiveIneq_def {m : ℕ} (kBar uBar : EuclideanSpace ℝ (Fin (m + 1))) (y : ℝ) :
    socObjectiveIneq kBar uBar y =
      (Real.sqrt (‖(2 : ℝ) • (uBar - kBar)‖ ^ 2 + (y - 1) ^ 2) ≤ y + 1) := rfl
@[simp, grind =] theorem socObjectiveIneq_iff {m : ℕ}
    {kBar uBar : EuclideanSpace ℝ (Fin (m + 1))} {y : ℝ} :
    socObjectiveIneq kBar uBar y ↔
      Real.sqrt (‖(2 : ℝ) • (uBar - kBar)‖ ^ 2 + (y - 1) ^ 2) ≤ y + 1 := Iff.rfl

/-- Exact equivalence between the second-order cone inequality
`Papers.arxiv_2210_01341.socObjectiveIneq kBar uBar y` and the quadratic epigraph bound
`‖uBar - kBar‖ ^ 2 ≤ y` for all `kBar`, `uBar`, and `y : ℝ`. -/
theorem socObjectiveIneq_iff_norm_sq_le {m : ℕ}
    (kBar uBar : EuclideanSpace ℝ (Fin (m + 1))) (y : ℝ) :
    socObjectiveIneq kBar uBar y ↔ ‖uBar - kBar‖ ^ 2 ≤ y := by
  rw [socObjectiveIneq_def, Real.sqrt_le_iff]
  have hnorm : ‖(2 : ℝ) • (uBar - kBar)‖ ^ 2 = 4 * ‖uBar - kBar‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]; ring
  rw [hnorm]
  exact ⟨fun ⟨_, hsq⟩ ↦ by nlinarith,
    fun hle ↦ ⟨by nlinarith [sq_nonneg ‖uBar - kBar‖], by nlinarith⟩⟩

/-- Canonical Lorentz cone bridge: `Papers.arxiv_2210_01341.socObjectiveIneq kBar uBar y` holds if
and only if `(y + 1, (y - 1, 2 • (uBar - kBar)))` belongs to `ProperCone.secondOrderCone`. -/
theorem socObjectiveIneq_iff_mem_secondOrderCone {m : ℕ}
    (kBar uBar : EuclideanSpace ℝ (Fin (m + 1))) (y : ℝ) :
    socObjectiveIneq kBar uBar y ↔
      WithLp.toLp 2 (y + 1, WithLp.toLp 2 (y - 1, (2 : ℝ) • (uBar - kBar))) ∈
        ProperCone.secondOrderCone
          (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m + 1)))) := by
  rw [ProperCone.mem_secondOrderCone_iff, socObjectiveIneq_def]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have hnorm_eq :
      ‖(WithLp.toLp 2 (y - 1, (2 : ℝ) • (uBar - kBar)) :
          WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m + 1))))‖ =
        Real.sqrt (‖(2 : ℝ) • (uBar - kBar)‖ ^ 2 + (y - 1) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
    rw [add_comm]
  rw [hnorm_eq]

/-- Companion rotated Lorentz cone bridge: `Papers.arxiv_2210_01341.socObjectiveIneq kBar uBar y`
holds if and only if `((y, 1 / 2), uBar - kBar)` belongs to
`ProperCone.rotatedSecondOrderCone`. -/
theorem socObjectiveIneq_iff_mem_rotatedSecondOrderCone {m : ℕ}
    (kBar uBar : EuclideanSpace ℝ (Fin (m + 1))) (y : ℝ) :
    socObjectiveIneq kBar uBar y ↔
      WithLp.toLp 2 (WithLp.toLp 2 (y, (1 / 2 : ℝ)), uBar - kBar) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin (m + 1))) := by
  rw [socObjectiveIneq_iff_norm_sq_le, ProperCone.mem_rotatedSecondOrderCone_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  exact ⟨fun hle ↦ ⟨(sq_nonneg ‖uBar - kBar‖).trans hle, by positivity, by linarith⟩,
    fun ⟨_, _, hle⟩ ↦ by linarith⟩

end SOCObjective

/-! ## 5. Concrete `EuclideanSpace ℝ (Fin 2)` Positive and Negative Witnesses -/

section PlanarWitnesses

private lemma hasGradientAt_half_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hident :
      (fun h : EuclideanSpace ℝ (Fin n) ↦
          (1 / 2 : ℝ) * ‖x + h‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - inner ℝ x h) =
        fun h ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    ext h; rw [norm_add_sq_real]; ring
  rw [hident, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n))
    (mul_pos two_pos hc)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]

private lemma gradient_one_sub_half_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 - (1 / 2 : ℝ) * ‖z‖ ^ 2) x = -x := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hident :
      (fun h : EuclideanSpace ℝ (Fin n) ↦
          (1 - (1 / 2 : ℝ) * ‖x + h‖ ^ 2) - (1 - (1 / 2 : ℝ) * ‖x‖ ^ 2) - inner ℝ (-x) h) =
        fun h ↦ -(1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    ext h; rw [norm_add_sq_real, inner_neg_left]; ring
  rw [hident, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n))
    (mul_pos two_pos hc)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [norm_nonneg h, sq_nonneg ‖h‖]

/-- Coupled planar drift `f(x) = (-x₀, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def planarCoupledDrift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 0, x 0]
theorem planarCoupledDrift_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarCoupledDrift x = WithLp.toLp 2 ![-x 0, x 0] := rfl
@[simp, grind =] theorem planarCoupledDrift_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarCoupledDrift x 0 = -x 0 := rfl
@[simp, grind =] theorem planarCoupledDrift_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarCoupledDrift x 1 = x 0 := rfl

/-- Unstable unactuated planar drift `f(x) = (x₀, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def planarUnstableDrift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, 0]
theorem planarUnstableDrift_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarUnstableDrift x = WithLp.toLp 2 ![x 0, 0] := rfl
@[simp, grind =] theorem planarUnstableDrift_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarUnstableDrift x 0 = x 0 := rfl
@[simp, grind =] theorem planarUnstableDrift_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarUnstableDrift x 1 = 0 := rfl

/-- Outward unactuated planar drift `f(x) = (2 x₀, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def planarOutwardDrift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * x 0, 0]
theorem planarOutwardDrift_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarOutwardDrift x = WithLp.toLp 2 ![2 * x 0, 0] := rfl
@[simp, grind =] theorem planarOutwardDrift_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarOutwardDrift x 0 = 2 * x 0 := rfl
@[simp, grind =] theorem planarOutwardDrift_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarOutwardDrift x 1 = 0 := rfl

/-- Rank-1 planar input matrix actuating the second coordinate: `g(x) = [0; 1]`. -/
@[expose]
def planarSecondInputMat (_ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else 1
theorem planarSecondInputMat_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarSecondInputMat x = Matrix.of fun i _ ↦ if i = 0 then 0 else 1 := rfl
@[simp, grind =] theorem planarSecondInputMat_apply (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) (j : Fin 1) : planarSecondInputMat x i j = if i = 0 then 0 else 1 := rfl

/-- Planar quadratic energy `V(x) = (1 / 2) ‖x‖²` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def planarQuadCLF (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2
theorem planarQuadCLF_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuadCLF x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl
@[simp, grind =] theorem planarQuadCLF_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuadCLF x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

/-- Planar disk barrier function `h(x) = 1 - (1 / 2) ‖x‖²` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def planarDiskCBF (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 - (1 / 2 : ℝ) * ‖x‖ ^ 2
theorem planarDiskCBF_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiskCBF x = 1 - (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl
@[simp, grind =] theorem planarDiskCBF_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiskCBF x = 1 - (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

private lemma gradient_planarQuadCLF (x : EuclideanSpace ℝ (Fin 2)) :
    gradient planarQuadCLF x = x := (hasGradientAt_half_norm_sq x).gradient

private lemma gradient_planarDiskCBF (x : EuclideanSpace ℝ (Fin 2)) :
    gradient planarDiskCBF x = -x := gradient_one_sub_half_norm_sq x

private lemma planarDiskCBF_artstein (x : EuclideanSpace ℝ (Fin 2))
    (hlg : lieDerivMat planarDiskCBF planarSecondInputMat x = 0) :
    0 ≤ lieDerivVec planarDiskCBF planarCoupledDrift x + 2 * planarDiskCBF x := by
  have hx1 : x 1 = 0 := by
    have h0 := congr_fun hlg 0
    rw [lieDerivMat_apply, gradient_planarDiskCBF, Fin.sum_univ_two] at h0
    have hneg : -x 1 = 0 := by simpa [planarSecondInputMat] using h0
    linarith
  have hlf : lieDerivVec planarDiskCBF planarCoupledDrift x = (x 0) ^ 2 := by
    rw [lieDerivVec_eq_dotProduct, gradient_planarDiskCBF]
    simp only [dotProduct, Fin.sum_univ_two, planarCoupledDrift, PiLp.neg_apply, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, hx1]
    ring
  have hh : planarDiskCBF x = 1 - (1 / 2 : ℝ) * (x 0) ^ 2 := by
    simp [planarDiskCBF, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx1]
  rw [hlf, hh]; linarith

/-- Positive planar CLF witness: `Papers.arxiv_2210_01341.planarQuadCLF` is a global Control
Lyapunov Function on `EuclideanSpace ℝ (Fin 2)` for the underactuated coupled system
`(planarCoupledDrift, planarSecondInputMat)`. -/
theorem isControlLyapunovFunction_planarWitness :
    IsControlLyapunovFunction planarCoupledDrift planarSecondInputMat Set.univ planarQuadCLF := by
  rw [isControlLyapunovFunction_iff_artstein]
  refine ⟨contDiff_const.mul (contDiff_norm_sq ℝ), ?_, ⟨id, isClassK_id, ?_⟩⟩
  · refine ⟨by simp [planarQuadCLF], fun x hx ↦ ?_⟩
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    dsimp [planarQuadCLF]; positivity
  · intro x _ _ hlg
    have hx1 : x 1 = 0 := by
      have h0 := congr_fun hlg 0
      rw [lieDerivMat_apply, gradient_planarQuadCLF, Fin.sum_univ_two] at h0
      simpa [planarSecondInputMat] using h0
    have hlf : lieDerivVec planarQuadCLF planarCoupledDrift x = -(x 0) ^ 2 := by
      rw [lieDerivVec_eq_dotProduct, gradient_planarQuadCLF]
      simp only [dotProduct, Fin.sum_univ_two, planarCoupledDrift, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, hx1]
      ring
    have hV : planarQuadCLF x = (1 / 2 : ℝ) * (x 0) ^ 2 := by
      simp [planarQuadCLF, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx1]
    rw [hlf, id_eq, hV]; nlinarith [sq_nonneg (x 0)]

/-- Negative planar non-CLF witness: `Papers.arxiv_2210_01341.planarQuadCLF` fails to be a
Control Lyapunov Function for `(planarUnstableDrift, planarSecondInputMat)` on `Set.univ`. -/
theorem not_isControlLyapunovFunction_planarUnstable :
    ¬ IsControlLyapunovFunction planarUnstableDrift planarSecondInputMat Set.univ
        planarQuadCLF := by
  rw [isControlLyapunovFunction_iff_artstein]
  rintro ⟨_, _, αV, hαV, hcond⟩
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hxne : xStar ≠ 0 := by
    intro h0
    have h00 : xStar 0 = 0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    norm_num [xStar] at h00
  have hlg : lieDerivMat planarQuadCLF planarSecondInputMat xStar = 0 := by
    ext j; fin_cases j
    rw [lieDerivMat_apply, gradient_planarQuadCLF, Fin.sum_univ_two]
    simp [planarSecondInputMat, xStar]
  have hle := hcond xStar (Set.mem_univ xStar) hxne hlg
  have hlf : lieDerivVec planarQuadCLF planarUnstableDrift xStar = 1 := by
    rw [lieDerivVec_eq_dotProduct, gradient_planarQuadCLF]
    simp [dotProduct, Fin.sum_univ_two, planarUnstableDrift, xStar]
  have hVpos : 0 < planarQuadCLF xStar := by
    simp [planarQuadCLF, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, xStar]
  linarith [hαV.pos hVpos]

/-- Positive planar CBF witness: `Papers.arxiv_2210_01341.planarDiskCBF` is a Control Barrier
Function on `Set.univ` (and hence on `cbfZeroSuperlevelSet planarDiskCBF`) for
`(planarCoupledDrift, planarSecondInputMat)`. -/
theorem isControlBarrierFunction_planarWitness :
    IsControlBarrierFunction planarCoupledDrift planarSecondInputMat Set.univ planarDiskCBF := by
  rw [isControlBarrierFunction_iff_artstein]
  exact ⟨contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)),
    ⟨fun r ↦ 2 * r, ODE.isExtendedClassKInf_mul_left zero_lt_two,
      fun x _ ↦ planarDiskCBF_artstein x⟩⟩

/-- Sharp boundary witness: no function `αh : ℝ → ℝ` with `αh 0 = 0` can make
`Papers.arxiv_2210_01341.planarDiskCBF` satisfy the control barrier condition on
`cbfZeroSuperlevelSet planarDiskCBF` for `(planarOutwardDrift, planarSecondInputMat)`. -/
theorem not_exists_zero_at_zero_cbc_planarOutward :
    ¬ ∃ αh : ℝ → ℝ, αh 0 = 0 ∧ ∀ x ∈ cbfZeroSuperlevelSet planarDiskCBF,
      (0 : EReal) ≤ ⨆ uBar ∈ augmentedInputSet 1,
        (cbcVal planarOutwardDrift planarSecondInputMat planarDiskCBF αh x uBar : EReal) := by
  simp_rw [zero_le_iSup_cbcVal_iff]
  rintro ⟨αh, hα0, hcond⟩
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 2, 0]
  have hh0 : planarDiskCBF xStar = 0 := by
    simp [planarDiskCBF, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, xStar]
  have hxmem : xStar ∈ cbfZeroSuperlevelSet planarDiskCBF := by
    rw [mem_cbfZeroSuperlevelSet_iff, hh0]
  have hlg : lieDerivMat planarDiskCBF planarSecondInputMat xStar = 0 := by
    ext j; fin_cases j
    rw [lieDerivMat_apply, gradient_planarDiskCBF, Fin.sum_univ_two]
    simp [planarSecondInputMat, xStar]
  have hge := hcond xStar hxmem hlg
  have hlf : lieDerivVec planarDiskCBF planarOutwardDrift xStar = -4 := by
    rw [lieDerivVec_eq_dotProduct, gradient_planarDiskCBF]
    have hmul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    simp only [dotProduct, Fin.sum_univ_two, planarOutwardDrift, PiLp.neg_apply, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, xStar]
    linarith
  rw [hlf, hh0, hα0] at hge
  linarith

/-- Negative planar non-CBF witness: `Papers.arxiv_2210_01341.planarDiskCBF` fails to be a
Control Barrier Function on its own safe set `cbfZeroSuperlevelSet planarDiskCBF` for
`(planarOutwardDrift, planarSecondInputMat)`. -/
theorem not_isControlBarrierFunction_planarOutward :
    ¬ IsControlBarrierFunction planarOutwardDrift planarSecondInputMat
        (cbfZeroSuperlevelSet planarDiskCBF) planarDiskCBF := by
  rw [isControlBarrierFunction_iff]
  rintro ⟨_, αh, hαh, hcond⟩
  exact not_exists_zero_at_zero_cbc_planarOutward ⟨αh, hαh.map_zero, hcond⟩

/-- Joint planar CLF-CBF-QP witness: at every state `x : EuclideanSpace ℝ (Fin 2)`, the baseline
CLF-CBF-QP combining `Papers.arxiv_2210_01341.planarQuadCLF` and
`Papers.arxiv_2210_01341.planarDiskCBF` for `(planarCoupledDrift, planarSecondInputMat)` admits a
feasible `(uBar, δ)` pair over `Papers.arxiv_2210_01341.augmentedInputSet 1`. -/
theorem exists_baselineCLFCBFQPFeasible_planarWitness (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ uBar δ, IsBaselineCLFCBFQPFeasible planarCoupledDrift planarSecondInputMat
      planarQuadCLF id planarDiskCBF (fun r ↦ 2 * r) (augmentedInputSet 1) x uBar δ := by
  refine exists_baselineCLFCBFQPFeasible_of_exists_cbcVal_nonneg _ _ _ _ _ _ ?_
  rw [exists_cbcVal_nonneg_iff_zero_le_iSup, zero_le_iSup_cbcVal_iff]
  exact planarDiskCBF_artstein x

end PlanarWitnesses

end Papers.arxiv_2210_01341
