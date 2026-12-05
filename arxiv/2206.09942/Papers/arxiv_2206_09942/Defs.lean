module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshu Wen, Matthew J. Zahr, "A globally
   convergent method to accelerate large-scale optimization using on-the-fly model
   hyperreduction: application to shape optimization", arXiv:2206.09942,
   https://arxiv.org/abs/2206.09942, DOI: https://doi.org/10.1016/j.jcp.2023.112082. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Optimization-Aware Model Hyperreduction

This module formalizes the foundational mathematical objects and structural identities for
large-scale PDE-constrained optimization and projection-based model reduction (ROM) from
Wen and Zahr (`arXiv:2206.09942`), under standard Lean axioms.

## Main Definitions and Results

1. **Infinity norms on Euclidean spaces and linear maps**: `linftyNorm` and `matMaxNorm`,
   together with norm equivalence inequalities `linftyNorm_le_norm` and
   `norm_le_sqrt_mul_linftyNorm`.
2. **Partial Fréchet derivatives and partial gradients**: `partDeriv₁` (`partDeriv₁_def`),
   `partDeriv₂` (`partDeriv₂_def`), `partGrad₁` (`partGrad₁_def`), and `partGrad₂`
   (`partGrad₂_def`) on product Hilbert spaces, with chain-rule (`partGrad₂_comp_linear_left`)
   and linearity API.
3. **Reduced-space optimization operators**: `reducedQoI`, `adjointResidual`, `gradReconstruct`,
   and `sensResidual`, together with the adjoint gradient identity
   `gradient_reducedQoI_eq_gradReconstruct` and sensitivity equation
   `sensResidual_fderiv_eq_zero`.
4. **Galerkin projection ROM operators**: `romResidual`, `romQoI`, and projection identities
   `adjointResidual_rom_eq_proj`, `gradReconstruct_rom_eq`, and `sensResidual_rom_eq_proj`.
-/

public section

namespace Papers.arxiv_2206_09942

open scoped InnerProductSpace Topology

/-! ## 1. Infinity Norms on Finite-Dimensional Euclidean Spaces -/

/-- The $\ell_\infty$ norm on `EuclideanSpace ℝ (Fin d)`, defined as the supremum of absolute
values of coordinates (and `0` when `d = 0`). -/
noncomputable def linftyNorm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖WithLp.ofLp v‖

/-- Definitional unfolding of `linftyNorm`. -/
theorem linftyNorm_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    linftyNorm v = ‖WithLp.ofLp v‖ := by
  rfl

/-- The $\ell_\infty$ norm is nonnegative. -/
theorem linftyNorm_nonneg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ linftyNorm v :=
  norm_nonneg _

/-- The $\ell_\infty$ norm of the zero vector is zero. -/
@[simp]
theorem linftyNorm_zero {d : ℕ} :
    linftyNorm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [linftyNorm_def]

/-- Negation preserves the $\ell_\infty$ norm. -/
@[simp]
theorem linftyNorm_neg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    linftyNorm (-v) = linftyNorm v := by
  simp [linftyNorm_def]

/-- Symmetry of the $\ell_\infty$ distance. -/
theorem linftyNorm_sub_comm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    linftyNorm (u - v) = linftyNorm (v - u) := by
  simpa [neg_sub] using (linftyNorm_neg (u - v)).symm

/-- Triangle inequality for `linftyNorm`. -/
theorem linftyNorm_triangle {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    linftyNorm (u + v) ≤ linftyNorm u + linftyNorm v :=
  norm_add_le (WithLp.ofLp u) (WithLp.ofLp v)

/-- Homogeneity of `linftyNorm` under scalar multiplication. -/
theorem linftyNorm_smul {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    linftyNorm (c • v) = |c| * linftyNorm v := by
  simpa [linftyNorm_def, Real.norm_eq_abs] using norm_smul c (WithLp.ofLp v)

/-- Each coordinate magnitude is bounded by `linftyNorm`. -/
theorem abs_apply_le_linftyNorm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |v i| ≤ linftyNorm v := by
  simpa [linftyNorm_def, Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp v) i

/-- Characterization of an upper bound on `linftyNorm` via coordinate bounds. -/
theorem linftyNorm_le_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r) :
    linftyNorm v ≤ r ↔ ∀ i : Fin d, |v i| ≤ r := by
  rw [linftyNorm_def, pi_norm_le_iff_of_nonneg hr]
  simp [Real.norm_eq_abs]

/-- A vector has zero $\ell_\infty$ norm if and only if it is zero. -/
@[simp]
theorem linftyNorm_eq_zero_iff {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    linftyNorm v = 0 ↔ v = 0 := by
  rw [linftyNorm_def, norm_eq_zero]
  constructor
  · intro h
    ext i
    simpa using congrFun h i
  · rintro rfl
    rfl

/-- The $\ell_\infty$ norm is bounded above by the Euclidean $\ell_2$ norm. -/
theorem linftyNorm_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    linftyNorm v ≤ ‖v‖ := by
  rw [linftyNorm_le_iff (norm_nonneg v)]
  intro i
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

/-- The Euclidean $\ell_2$ norm is bounded above by $\sqrt{d}$ times the $\ell_\infty$ norm. -/
theorem norm_le_sqrt_mul_linftyNorm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ Real.sqrt d * linftyNorm v := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt d * linftyNorm v) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      ∑ i : Fin d, ‖v i‖ ^ 2
          ≤ ∑ _i : Fin d, (linftyNorm v) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 : |v i| ≤ linftyNorm v := abs_apply_le_linftyNorm v i
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (d : ℝ) * (linftyNorm v) ^ 2 := by
            simp
  have hnonneg : 0 ≤ Real.sqrt d * linftyNorm v :=
    mul_nonneg (Real.sqrt_nonneg _) (linftyNorm_nonneg v)
  nlinarith [norm_nonneg v]

/-- Entrywise maximum norm of a linear map between finite-dimensional Euclidean spaces,
computed in the standard orthonormal bases. -/
noncomputable def matMaxNorm {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖fun p : Fin n × Fin m ↦ A (EuclideanSpace.single p.2 1) p.1‖

/-- Definitional unfolding of `matMaxNorm`. -/
theorem matMaxNorm_def {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    matMaxNorm A = ‖fun p : Fin n × Fin m ↦ A (EuclideanSpace.single p.2 1) p.1‖ := by
  rfl

/-- `matMaxNorm` is nonnegative. -/
theorem matMaxNorm_nonneg {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    0 ≤ matMaxNorm A :=
  norm_nonneg _

/-- `matMaxNorm` of the zero linear map is zero. -/
@[simp]
theorem matMaxNorm_zero {m n : ℕ} :
    matMaxNorm (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [matMaxNorm_def]
  change ‖(0 : Fin n × Fin m → ℝ)‖ = 0
  simp

/-- Negation preserves `matMaxNorm`. -/
@[simp]
theorem matMaxNorm_neg {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    matMaxNorm (-A) = matMaxNorm A := by
  have hfun : (fun p : Fin n × Fin m ↦ (-A) (EuclideanSpace.single p.2 1) p.1) =
      -(fun p : Fin n × Fin m ↦ A (EuclideanSpace.single p.2 1) p.1) := by
    ext p
    simp
  rw [matMaxNorm_def, matMaxNorm_def, hfun, norm_neg]

/-- Symmetry of the `matMaxNorm` distance. -/
theorem matMaxNorm_sub_comm {m n : ℕ}
    (A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    matMaxNorm (A - B) = matMaxNorm (B - A) := by
  simpa [neg_sub] using (matMaxNorm_neg (A - B)).symm

/-- Characterization of an upper bound on `matMaxNorm` via matrix entries. -/
theorem matMaxNorm_le_iff {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r) :
    matMaxNorm A ≤ r ↔ ∀ i j, |A (EuclideanSpace.single j 1) i| ≤ r := by
  rw [matMaxNorm_def, pi_norm_le_iff_of_nonneg hr]
  simp [Real.norm_eq_abs, Prod.forall]

/-- A linear map has zero `matMaxNorm` if and only if it is the zero map. -/
@[simp]
theorem matMaxNorm_eq_zero_iff {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    matMaxNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hentry : ∀ i j, A (EuclideanSpace.single j 1) i = 0 := by
      have hle : matMaxNorm A ≤ 0 := le_of_eq h
      rw [matMaxNorm_le_iff le_rfl] at hle
      intro i j
      exact abs_nonpos_iff.mp (hle i j)
    ext x i
    have hx : x = ∑ j : Fin m, x j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp [EuclideanSpace.single, Pi.single_apply]
    rw [hx, map_sum]
    simp only [map_smul, zero_apply, PiLp.zero_apply]
    have hsum : (∑ j : Fin m, x j • A (EuclideanSpace.single j 1)) i =
        ∑ j : Fin m, x j * A (EuclideanSpace.single j 1) i := by
      simp
    rw [hsum]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hentry i j]
  · rintro rfl
    exact matMaxNorm_zero

/-! ## 2. Partial Fréchet Derivatives and Partial Gradients -/

section PartialCalculus

variable {E F G H K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Partial Fréchet derivative with respect to the first variable of a map `E × F → G`. -/
noncomputable def partDeriv₁ (g : E × F → G) (u : E) (μ : F) : E →L[ℝ] G :=
  (fderiv ℝ g (u, μ)).comp (ContinuousLinearMap.inl ℝ E F)

/-- Partial Fréchet derivative with respect to the second variable of a map `E × F → G`. -/
noncomputable def partDeriv₂ (g : E × F → G) (u : E) (μ : F) : F →L[ℝ] G :=
  (fderiv ℝ g (u, μ)).comp (ContinuousLinearMap.inr ℝ E F)

/-- Definitional unfolding of `partDeriv₁`. -/
theorem partDeriv₁_def (g : E × F → G) (u : E) (μ : F) :
    partDeriv₁ g u μ = (fderiv ℝ g (u, μ)).comp (ContinuousLinearMap.inl ℝ E F) := by
  rfl

/-- Definitional unfolding of `partDeriv₂`. -/
theorem partDeriv₂_def (g : E × F → G) (u : E) (μ : F) :
    partDeriv₂ g u μ = (fderiv ℝ g (u, μ)).comp (ContinuousLinearMap.inr ℝ E F) := by
  rfl

/-- Application of `partDeriv₁` to a direction vector. -/
@[simp]
theorem partDeriv₁_apply (g : E × F → G) (u : E) (μ : F) (v : E) :
    partDeriv₁ g u μ v = fderiv ℝ g (u, μ) (v, 0) := by
  rfl

/-- Application of `partDeriv₂` to a direction vector. -/
@[simp]
theorem partDeriv₂_apply (g : E × F → G) (u : E) (μ : F) (w : F) :
    partDeriv₂ g u μ w = fderiv ℝ g (u, μ) (0, w) := by
  rfl

/-- Splitting the total Fréchet derivative on `E × F` into `partDeriv₁` and `partDeriv₂`. -/
theorem fderiv_apply_eq_partDeriv₁_add_partDeriv₂ (g : E × F → G) (u : E) (μ : F)
    (v : E) (w : F) :
    fderiv ℝ g (u, μ) (v, w) = partDeriv₁ g u μ v + partDeriv₂ g u μ w := by
  have hpair : (v, w) = (v, (0 : F)) + ((0 : E), w) := by ext <;> simp
  rw [hpair, map_add, partDeriv₁_apply, partDeriv₂_apply]

/-- `partDeriv₁` equals the Fréchet derivative of the first-variable slice when `g` is
differentiable at `(u, μ)`. -/
theorem partDeriv₁_eq_fderiv {g : E × F → G} {u : E} {μ : F}
    (hg : DifferentiableAt ℝ g (u, μ)) :
    partDeriv₁ g u μ = fderiv ℝ (fun u' ↦ g (u', μ)) u := by
  have hcomp : HasFDerivAt (fun u' ↦ g (u', μ))
      ((fderiv ℝ g (u, μ)).comp (ContinuousLinearMap.inl ℝ E F)) u :=
    hg.hasFDerivAt.comp u (hasFDerivAt_prodMk_left u μ)
  rw [partDeriv₁_def]
  exact hcomp.fderiv.symm

/-- `partDeriv₂` equals the Fréchet derivative of the second-variable slice when `g` is
differentiable at `(u, μ)`. -/
theorem partDeriv₂_eq_fderiv {g : E × F → G} {u : E} {μ : F}
    (hg : DifferentiableAt ℝ g (u, μ)) :
    partDeriv₂ g u μ = fderiv ℝ (fun μ' ↦ g (u, μ')) μ := by
  have hcomp : HasFDerivAt (fun μ' ↦ g (u, μ'))
      ((fderiv ℝ g (u, μ)).comp (ContinuousLinearMap.inr ℝ E F)) μ :=
    hg.hasFDerivAt.comp μ (hasFDerivAt_prodMk_right u μ)
  rw [partDeriv₂_def]
  exact hcomp.fderiv.symm

/-- Total Fréchet derivative of `μ' ↦ g (uStar μ', μ')` via `partDeriv₁` and `partDeriv₂`. -/
theorem hasFDerivAt_comp_prod {g : E × F → G} {uStar : F → E} {μ : F}
    (hg : DifferentiableAt ℝ g (uStar μ, μ)) (hu : DifferentiableAt ℝ uStar μ) :
    HasFDerivAt (fun μ' ↦ g (uStar μ', μ'))
      ((partDeriv₁ g (uStar μ) μ).comp (fderiv ℝ uStar μ) + partDeriv₂ g (uStar μ) μ) μ := by
  have hprod : HasFDerivAt (fun μ' ↦ (uStar μ', μ'))
      ((fderiv ℝ uStar μ).prod (ContinuousLinearMap.id ℝ F)) μ :=
    hu.hasFDerivAt.prodMk (hasFDerivAt_id μ)
  have hcomp : HasFDerivAt (fun μ' ↦ g (uStar μ', μ'))
      ((fderiv ℝ g (uStar μ, μ)).comp
        ((fderiv ℝ uStar μ).prod (ContinuousLinearMap.id ℝ F))) μ :=
    HasFDerivAt.comp (g := g) (f := fun μ' ↦ (uStar μ', μ')) μ hg.hasFDerivAt hprod
  convert hcomp using 1
  ext w
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply]
  exact (fderiv_apply_eq_partDeriv₁_add_partDeriv₂ g (uStar μ) μ (fderiv ℝ uStar μ w) w).symm

/-- Chain rule for `partDeriv₁` under pre- and post-composition with continuous linear maps. -/
theorem partDeriv₁_comp_linear_left {g : E × F → G} (A : H →L[ℝ] E) (B : G →L[ℝ] K)
    {y : H} {μ : F} (hg : DifferentiableAt ℝ g (A y, μ)) :
    partDeriv₁ (fun p : H × F ↦ B (g (A p.1, p.2))) y μ =
      B.comp ((partDeriv₁ g (A y) μ).comp A) := by
  have hinner : HasFDerivAt (fun p : H × F ↦ (A p.1, p.2))
      (A.prodMap (ContinuousLinearMap.id ℝ F)) (y, μ) :=
    (A.hasFDerivAt.comp (y, μ) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hcomp : HasFDerivAt (fun p : H × F ↦ B (g (A p.1, p.2)))
      (B.comp ((fderiv ℝ g (A y, μ)).comp (A.prodMap (ContinuousLinearMap.id ℝ F)))) (y, μ) :=
    B.hasFDerivAt.comp (y, μ) (hg.hasFDerivAt.comp (y, μ) hinner)
  rw [partDeriv₁_def, hcomp.fderiv]
  ext v
  simp [partDeriv₁_apply]

/-- Chain rule for `partDeriv₂` under pre- and post-composition with continuous linear maps. -/
theorem partDeriv₂_comp_linear_left {g : E × F → G} (A : H →L[ℝ] E) (B : G →L[ℝ] K)
    {y : H} {μ : F} (hg : DifferentiableAt ℝ g (A y, μ)) :
    partDeriv₂ (fun p : H × F ↦ B (g (A p.1, p.2))) y μ =
      B.comp (partDeriv₂ g (A y) μ) := by
  have hinner : HasFDerivAt (fun p : H × F ↦ (A p.1, p.2))
      (A.prodMap (ContinuousLinearMap.id ℝ F)) (y, μ) :=
    (A.hasFDerivAt.comp (y, μ) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hcomp : HasFDerivAt (fun p : H × F ↦ B (g (A p.1, p.2)))
      (B.comp ((fderiv ℝ g (A y, μ)).comp (A.prodMap (ContinuousLinearMap.id ℝ F)))) (y, μ) :=
    B.hasFDerivAt.comp (y, μ) (hg.hasFDerivAt.comp (y, μ) hinner)
  rw [partDeriv₂_def, hcomp.fderiv]
  ext w
  simp [partDeriv₂_apply]

/-- `partDeriv₁` of a finite sum of differentiable functions. -/
theorem partDeriv₁_sum {ι : Type*} (s : Finset ι) (g : ι → E × F → G) {u : E} {μ : F}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) (u, μ)) :
    partDeriv₁ (fun p ↦ ∑ i ∈ s, g i p) u μ = ∑ i ∈ s, partDeriv₁ (g i) u μ := by
  have hsum : HasFDerivAt (fun p ↦ ∑ i ∈ s, g i p) (∑ i ∈ s, fderiv ℝ (g i) (u, μ)) (u, μ) :=
    HasFDerivAt.fun_sum fun i hi ↦ (hg i hi).hasFDerivAt
  rw [partDeriv₁_def, hsum.fderiv]
  ext v
  simp [partDeriv₁_apply]

/-- `partDeriv₂` of a finite sum of differentiable functions. -/
theorem partDeriv₂_sum {ι : Type*} (s : Finset ι) (g : ι → E × F → G) {u : E} {μ : F}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) (u, μ)) :
    partDeriv₂ (fun p ↦ ∑ i ∈ s, g i p) u μ = ∑ i ∈ s, partDeriv₂ (g i) u μ := by
  have hsum : HasFDerivAt (fun p ↦ ∑ i ∈ s, g i p) (∑ i ∈ s, fderiv ℝ (g i) (u, μ)) (u, μ) :=
    HasFDerivAt.fun_sum fun i hi ↦ (hg i hi).hasFDerivAt
  rw [partDeriv₂_def, hsum.fderiv]
  ext w
  simp [partDeriv₂_apply]

/-- `partDeriv₁` of a scalar multiple of a differentiable function. -/
theorem partDeriv₁_smul (c : ℝ) {g : E × F → G} {u : E} {μ : F}
    (hg : DifferentiableAt ℝ g (u, μ)) :
    partDeriv₁ (fun p ↦ c • g p) u μ = c • partDeriv₁ g u μ := by
  have hsmul : HasFDerivAt (fun p ↦ c • g p) (c • fderiv ℝ g (u, μ)) (u, μ) :=
    hg.hasFDerivAt.const_smul c
  rw [partDeriv₁_def, hsmul.fderiv]
  ext v
  simp [partDeriv₁_apply]

/-- `partDeriv₂` of a scalar multiple of a differentiable function. -/
theorem partDeriv₂_smul (c : ℝ) {g : E × F → G} {u : E} {μ : F}
    (hg : DifferentiableAt ℝ g (u, μ)) :
    partDeriv₂ (fun p ↦ c • g p) u μ = c • partDeriv₂ g u μ := by
  have hsmul : HasFDerivAt (fun p ↦ c • g p) (c • fderiv ℝ g (u, μ)) (u, μ) :=
    hg.hasFDerivAt.const_smul c
  rw [partDeriv₂_def, hsmul.fderiv]
  ext w
  simp [partDeriv₂_apply]

end PartialCalculus

section PartialGradient

/-- Partial gradient with respect to the first variable of a scalar function `E × F → ℝ`. -/
noncomputable def partGrad₁ {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (j : E × F → ℝ) (u : E) (μ : F) : E :=
  gradient (fun u' ↦ j (u', μ)) u

/-- Partial gradient with respect to the second variable of a scalar function `E × F → ℝ`. -/
noncomputable def partGrad₂ {E F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (j : E × F → ℝ) (u : E) (μ : F) : F :=
  gradient (fun μ' ↦ j (u, μ')) μ

/-- Definitional unfolding of `partGrad₁`. -/
theorem partGrad₁_def {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (j : E × F → ℝ) (u : E) (μ : F) :
    partGrad₁ j u μ = gradient (fun u' ↦ j (u', μ)) u := by
  rfl

/-- Definitional unfolding of `partGrad₂`. -/
theorem partGrad₂_def {E F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (j : E × F → ℝ) (u : E) (μ : F) :
    partGrad₂ j u μ = gradient (fun μ' ↦ j (u, μ')) μ := by
  rfl

/-- Inner product with `partGrad₁` equals `partDeriv₁` at differentiable points. -/
theorem inner_partGrad₁_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : E × F → ℝ} {u : E} {μ : F} (hj : DifferentiableAt ℝ j (u, μ)) (v : E) :
    ⟪partGrad₁ j u μ, v⟫_ℝ = partDeriv₁ j u μ v := by
  have h1 : DifferentiableAt ℝ (fun u' ↦ j (u', μ)) u :=
    hj.comp u (hasFDerivAt_prodMk_left u μ).differentiableAt
  rw [partGrad₁_def, partDeriv₁_eq_fderiv hj]
  have hfd := h1.hasGradientAt.hasFDerivAt.fderiv
  have hval := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hfd
  rw [InnerProductSpace.toDual_apply_apply] at hval
  exact hval.symm

/-- Inner product with `partGrad₂` equals `partDeriv₂` at differentiable points. -/
theorem inner_partGrad₂_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {j : E × F → ℝ} {u : E} {μ : F} (hj : DifferentiableAt ℝ j (u, μ)) (w : F) :
    ⟪partGrad₂ j u μ, w⟫_ℝ = partDeriv₂ j u μ w := by
  have h2 : DifferentiableAt ℝ (fun μ' ↦ j (u, μ')) μ :=
    hj.comp μ (hasFDerivAt_prodMk_right u μ).differentiableAt
  rw [partGrad₂_def, partDeriv₂_eq_fderiv hj]
  have hfd := h2.hasGradientAt.hasFDerivAt.fderiv
  have hval := congrArg (fun L : F →L[ℝ] ℝ ↦ L w) hfd
  rw [InnerProductSpace.toDual_apply_apply] at hval
  exact hval.symm

/-- Chain rule for `partGrad₁` under pre-composition with a continuous linear map. -/
theorem partGrad₁_comp_linear_left {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {j : E × F → ℝ} (A : H →L[ℝ] E) {y : H} {μ : F}
    (hj : DifferentiableAt ℝ j (A y, μ)) :
    partGrad₁ (fun p : H × F ↦ j (A p.1, p.2)) y μ = A.adjoint (partGrad₁ j (A y) μ) := by
  have hcomp : DifferentiableAt ℝ (fun p : H × F ↦ j (A p.1, p.2)) (y, μ) :=
    hj.comp (y, μ) ((A.differentiableAt.comp (y, μ) differentiableAt_fst).prodMk
      differentiableAt_snd)
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_partGrad₁_eq hcomp v, ContinuousLinearMap.adjoint_inner_left,
    inner_partGrad₁_eq hj (A v)]
  have hpd := partDeriv₁_comp_linear_left (g := j) A (ContinuousLinearMap.id ℝ ℝ) hj
  simpa using congrArg (fun L : H →L[ℝ] ℝ ↦ L v) hpd

/-- Chain rule for `partGrad₂` under pre-composition with a continuous linear map in the first
argument. -/
theorem partGrad₂_comp_linear_left {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (j : E × F → ℝ) (A : H →L[ℝ] E) (y : H) (μ : F) :
    partGrad₂ (fun p : H × F ↦ j (A p.1, p.2)) y μ = partGrad₂ j (A y) μ := by
  rfl

/-- `partGrad₁` of a finite sum of differentiable scalar functions. -/
theorem partGrad₁_sum {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (j : ι → E × F → ℝ) {u : E} {μ : F}
    (hj : ∀ i ∈ s, DifferentiableAt ℝ (j i) (u, μ)) :
    partGrad₁ (fun p ↦ ∑ i ∈ s, j i p) u μ = ∑ i ∈ s, partGrad₁ (j i) u μ := by
  have hsum : DifferentiableAt ℝ (fun p ↦ ∑ i ∈ s, j i p) (u, μ) :=
    DifferentiableAt.fun_sum hj
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_partGrad₁_eq hsum v, partDeriv₁_sum s j hj, FunLike.coe_sum,
    Finset.sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact (inner_partGrad₁_eq (hj i hi) v).symm

/-- `partGrad₂` of a finite sum of differentiable scalar functions. -/
theorem partGrad₂_sum {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (s : Finset ι) (j : ι → E × F → ℝ) {u : E} {μ : F}
    (hj : ∀ i ∈ s, DifferentiableAt ℝ (j i) (u, μ)) :
    partGrad₂ (fun p ↦ ∑ i ∈ s, j i p) u μ = ∑ i ∈ s, partGrad₂ (j i) u μ := by
  have hsum : DifferentiableAt ℝ (fun p ↦ ∑ i ∈ s, j i p) (u, μ) :=
    DifferentiableAt.fun_sum hj
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_partGrad₂_eq hsum w, partDeriv₂_sum s j hj, FunLike.coe_sum,
    Finset.sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact (inner_partGrad₂_eq (hj i hi) w).symm

/-- `partGrad₁` of a scalar multiple of a differentiable scalar function. -/
theorem partGrad₁_smul {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) {j : E × F → ℝ} {u : E} {μ : F} (hj : DifferentiableAt ℝ j (u, μ)) :
    partGrad₁ (fun p ↦ c * j p) u μ = c • partGrad₁ j u μ := by
  have hsmul : DifferentiableAt ℝ (fun p ↦ c • j p) (u, μ) := hj.const_smul c
  refine ext_inner_right ℝ fun v ↦ ?_
  change ⟪partGrad₁ (fun p ↦ c • j p) u μ, v⟫_ℝ = ⟪c • partGrad₁ j u μ, v⟫_ℝ
  rw [inner_partGrad₁_eq hsmul v, partDeriv₁_smul c hj, smul_apply,
    real_inner_smul_left, inner_partGrad₁_eq hj v, smul_eq_mul]

/-- `partGrad₂` of a scalar multiple of a differentiable scalar function. -/
theorem partGrad₂_smul {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (c : ℝ) {j : E × F → ℝ} {u : E} {μ : F} (hj : DifferentiableAt ℝ j (u, μ)) :
    partGrad₂ (fun p ↦ c * j p) u μ = c • partGrad₂ j u μ := by
  have hsmul : DifferentiableAt ℝ (fun p ↦ c • j p) (u, μ) := hj.const_smul c
  refine ext_inner_right ℝ fun w ↦ ?_
  change ⟪partGrad₂ (fun p ↦ c • j p) u μ, w⟫_ℝ = ⟪c • partGrad₂ j u μ, w⟫_ℝ
  rw [inner_partGrad₂_eq hsmul w, partDeriv₂_smul c hj, smul_apply,
    real_inner_smul_left, inner_partGrad₂_eq hj w, smul_eq_mul]

end PartialGradient

/-! ## 3. General Nonlinear Optimization Operators -/

section OptimizationOperators

/-- Reduced-space quantity of interest obtained by restricting `j` to the implicit state
solution manifold `uStar`. -/
def reducedQoI {E F : Type*} (j : E × F → ℝ) (uStar : F → E) (μ : F) : ℝ :=
  j (uStar μ, μ)

/-- Unapplied definitional unfolding of `reducedQoI`. -/
theorem reducedQoI_def {E F : Type*} (j : E × F → ℝ) (uStar : F → E) :
    reducedQoI j uStar = fun μ ↦ j (uStar μ, μ) := by
  rfl

/-- Evaluation of `reducedQoI`. -/
@[simp]
theorem reducedQoI_apply {E F : Type*} (j : E × F → ℝ) (uStar : F → E) (μ : F) :
    reducedQoI j uStar μ = j (uStar μ, μ) := by
  rfl

/-- Generalized adjoint residual operator $\partial_u r(u, \mu)^* \lambda - \nabla_u j(u, \mu)$. -/
noncomputable def adjointResidual {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : E × F → E) (j : E × F → ℝ) (lam u : E) (μ : F) : E :=
  (partDeriv₁ r u μ).adjoint lam - partGrad₁ j u μ

/-- Definitional unfolding of `adjointResidual`. -/
theorem adjointResidual_def {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : E × F → E) (j : E × F → ℝ) (lam u : E) (μ : F) :
    adjointResidual r j lam u μ = (partDeriv₁ r u μ).adjoint lam - partGrad₁ j u μ := by
  rfl

/-- Adjoint-based gradient reconstruction operator
$\nabla_\mu j(u, \mu) - \partial_\mu r(u, \mu)^* \lambda$. -/
noncomputable def gradReconstruct {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (r : E × F → E) (j : E × F → ℝ) (lam u : E) (μ : F) : F :=
  partGrad₂ j u μ - (partDeriv₂ r u μ).adjoint lam

/-- Definitional unfolding of `gradReconstruct`. -/
theorem gradReconstruct_def {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (r : E × F → E) (j : E × F → ℝ) (lam u : E) (μ : F) :
    gradReconstruct r j lam u μ = partGrad₂ j u μ - (partDeriv₂ r u μ).adjoint lam := by
  rfl

/-- Generalized sensitivity residual operator $\partial_u r(u, \mu) w + \partial_\mu r(u, \mu)$. -/
noncomputable def sensResidual {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : E × F → E) (w : F →L[ℝ] E) (u : E) (μ : F) : F →L[ℝ] E :=
  (partDeriv₁ r u μ).comp w + partDeriv₂ r u μ

/-- Definitional unfolding of `sensResidual`. -/
theorem sensResidual_def {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : E × F → E) (w : F →L[ℝ] E) (u : E) (μ : F) :
    sensResidual r w u μ = (partDeriv₁ r u μ).comp w + partDeriv₂ r u μ := by
  rfl

/-- Differentiating the implicit state equation `r (uStar μ', μ') = 0` shows that the state
sensitivity `fderiv ℝ uStar μ` annihilates the sensitivity residual. -/
theorem sensResidual_fderiv_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E × F → E} {uStar : F → E} {μ : F}
    (hr : DifferentiableAt ℝ r (uStar μ, μ))
    (hu : DifferentiableAt ℝ uStar μ)
    (hres : ∀ᶠ μ' in 𝓝 μ, r (uStar μ', μ') = 0) :
    sensResidual r (fderiv ℝ uStar μ) (uStar μ) μ = 0 := by
  have hcomp : HasFDerivAt (fun μ' ↦ r (uStar μ', μ'))
      (sensResidual r (fderiv ℝ uStar μ) (uStar μ) μ) μ := by
    rw [sensResidual_def]
    exact hasFDerivAt_comp_prod hr hu
  have hzero : HasFDerivAt (fun μ' ↦ r (uStar μ', μ')) 0 μ :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : E) μ).congr_of_eventuallyEq hres
  exact hcomp.unique hzero

/-- Adjoint gradient identity: at any parameter `μ` where the state equation holds locally and
the adjoint residual vanishes, the gradient of the reduced quantity of interest equals
`gradReconstruct`. -/
theorem gradient_reducedQoI_eq_gradReconstruct {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {r : E × F → E} {j : E × F → ℝ} {uStar lamStar : F → E} {μ : F}
    (hr : DifferentiableAt ℝ r (uStar μ, μ))
    (hj : DifferentiableAt ℝ j (uStar μ, μ))
    (hu : DifferentiableAt ℝ uStar μ)
    (hres : ∀ᶠ μ' in 𝓝 μ, r (uStar μ', μ') = 0)
    (hadj : adjointResidual r j (lamStar μ) (uStar μ) μ = 0) :
    gradient (reducedQoI j uStar) μ = gradReconstruct r j (lamStar μ) (uStar μ) μ := by
  have hsens : sensResidual r (fderiv ℝ uStar μ) (uStar μ) μ = 0 :=
    sensResidual_fderiv_eq_zero hr hu hres
  have hf_fderiv : HasFDerivAt (reducedQoI j uStar)
      ((partDeriv₁ j (uStar μ) μ).comp (fderiv ℝ uStar μ) + partDeriv₂ j (uStar μ) μ) μ := by
    rw [reducedQoI_def]
    exact hasFDerivAt_comp_prod hj hu
  have hadj_eq : partGrad₁ j (uStar μ) μ = (partDeriv₁ r (uStar μ) μ).adjoint (lamStar μ) := by
    rw [adjointResidual_def] at hadj
    exact (sub_eq_zero.mp hadj).symm
  have hgrad : HasGradientAt (reducedQoI j uStar)
      (gradReconstruct r j (lamStar μ) (uStar μ) μ) μ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hf_fderiv using 1
    ext v
    rw [InnerProductSpace.toDual_apply_apply, gradReconstruct_def, inner_sub_left,
      inner_partGrad₂_eq hj v, ContinuousLinearMap.adjoint_inner_left]
    simp only [add_apply, ContinuousLinearMap.comp_apply]
    have hsens_v : partDeriv₁ r (uStar μ) μ (fderiv ℝ uStar μ v) +
        partDeriv₂ r (uStar μ) μ v = 0 := by
      have hval := congrArg (fun L : F →L[ℝ] E ↦ L v) hsens
      simpa [sensResidual_def] using hval
    have hneg : partDeriv₂ r (uStar μ) μ v =
        -(partDeriv₁ r (uStar μ) μ (fderiv ℝ uStar μ v)) :=
      eq_neg_of_add_eq_zero_right hsens_v
    rw [hneg, inner_neg_right, sub_neg_eq_add,
      ← ContinuousLinearMap.adjoint_inner_left, ← hadj_eq,
      inner_partGrad₁_eq hj (fderiv ℝ uStar μ v), add_comm]
  exact hgrad.gradient

end OptimizationOperators

/-! ## 4. Galerkin Projection Reduced-Order Model Operators -/

section ROMGeneral

/-- Galerkin projection reduced-order model residual `(y, μ) ↦ Φ* (r (Φ y, μ))`. -/
noncomputable def romResidual {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (r : E × F → E) (Φ : H →L[ℝ] E) (p : H × F) : H :=
  Φ.adjoint (r (Φ p.1, p.2))

/-- Definitional unfolding of `romResidual`. -/
theorem romResidual_def {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (r : E × F → E) (Φ : H →L[ℝ] E) :
    romResidual r Φ = fun p ↦ Φ.adjoint (r (Φ p.1, p.2)) := by
  rfl

/-- Evaluation of `romResidual`. -/
@[simp]
theorem romResidual_apply {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (r : E × F → E) (Φ : H →L[ℝ] E) (y : H) (μ : F) :
    romResidual r Φ (y, μ) = Φ.adjoint (r (Φ y, μ)) := by
  rfl

/-- Reduced-order model quantity of interest `(y, μ) ↦ j (Φ y, μ)`. -/
def romQoI {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (j : E × F → ℝ) (Φ : H →L[ℝ] E) (p : H × F) : ℝ :=
  j (Φ p.1, p.2)

/-- Definitional unfolding of `romQoI`. -/
theorem romQoI_def {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (j : E × F → ℝ) (Φ : H →L[ℝ] E) :
    romQoI j Φ = fun p ↦ j (Φ p.1, p.2) := by
  rfl

/-- Evaluation of `romQoI`. -/
@[simp]
theorem romQoI_apply {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (j : E × F → ℝ) (Φ : H →L[ℝ] E) (y : H) (μ : F) :
    romQoI j Φ (y, μ) = j (Φ y, μ) := by
  rfl

/-- The ROM adjoint residual equals the Galerkin projection of the full adjoint residual. -/
theorem adjointResidual_rom_eq_proj {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {r : E × F → E} {j : E × F → ℝ} (Φ : H →L[ℝ] E)
    {z y : H} {μ : F}
    (hr : DifferentiableAt ℝ r (Φ y, μ)) (hj : DifferentiableAt ℝ j (Φ y, μ)) :
    adjointResidual (romResidual r Φ) (romQoI j Φ) z y μ =
      Φ.adjoint (adjointResidual r j (Φ z) (Φ y) μ) := by
  rw [adjointResidual_def, adjointResidual_def, map_sub]
  have hr1 : partDeriv₁ (romResidual r Φ) y μ =
      Φ.adjoint.comp ((partDeriv₁ r (Φ y) μ).comp Φ) := by
    rw [romResidual_def]
    exact partDeriv₁_comp_linear_left Φ Φ.adjoint hr
  have hj1 : partGrad₁ (romQoI j Φ) y μ = Φ.adjoint (partGrad₁ j (Φ y) μ) := by
    rw [romQoI_def]
    exact partGrad₁_comp_linear_left Φ hj
  rw [hr1, hj1, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  simp

/-- The ROM gradient reconstruction equals the full gradient reconstruction evaluated on the
lifted state and adjoint vectors. -/
theorem gradReconstruct_rom_eq {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {r : E × F → E} {j : E × F → ℝ} (Φ : H →L[ℝ] E)
    {z y : H} {μ : F} (hr : DifferentiableAt ℝ r (Φ y, μ)) :
    gradReconstruct (romResidual r Φ) (romQoI j Φ) z y μ =
      gradReconstruct r j (Φ z) (Φ y) μ := by
  rw [gradReconstruct_def, gradReconstruct_def]
  have hr2 : partDeriv₂ (romResidual r Φ) y μ = Φ.adjoint.comp (partDeriv₂ r (Φ y) μ) := by
    rw [romResidual_def]
    exact partDeriv₂_comp_linear_left Φ Φ.adjoint hr
  have hj2 : partGrad₂ (romQoI j Φ) y μ = partGrad₂ j (Φ y) μ := by
    rw [romQoI_def]
    exact partGrad₂_comp_linear_left j Φ y μ
  rw [hr2, hj2, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  simp

/-- The ROM sensitivity residual equals the Galerkin projection of the full sensitivity
residual applied to the lifted sensitivity matrix. -/
theorem sensResidual_rom_eq_proj {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {r : E × F → E} (Φ : H →L[ℝ] E)
    (w : F →L[ℝ] H) {y : H} {μ : F} (hr : DifferentiableAt ℝ r (Φ y, μ)) :
    sensResidual (romResidual r Φ) w y μ =
      Φ.adjoint.comp (sensResidual r (Φ.comp w) (Φ y) μ) := by
  rw [sensResidual_def, sensResidual_def, romResidual_def,
    partDeriv₁_comp_linear_left Φ Φ.adjoint hr,
    partDeriv₂_comp_linear_left Φ Φ.adjoint hr]
  ext v
  simp

end ROMGeneral

end Papers.arxiv_2206_09942
