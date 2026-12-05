module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Regularized Interior
   Point Methods for Constrained Optimization and Control", arXiv:2210.15825 (v1),
   https://arxiv.org/abs/2210.15825. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15825.BarriersAndSubproblems
public import PaperLib.Analysis.Calculus.JacobianHessian.Matrices
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Regularized Newton Linear Systems and Symmetric Quasi-Definiteness

Lagrangian gradient identity for the BCL barrier subproblem (`\eqref{eq:Pbarrier_BCL}`), block
elimination between the reduced BCL Newton system, the $3 \times 3$ regularized Newton system, and
the condensed $2 \times 2$ saddle-point system (`\eqref{eq:linsys}`), and symmetric
quasi-definiteness (`arXiv:2210.15825v1`, Section 3).

## Main declarations

- BCL Lagrangian & gradient: `bclMultiplierEst`, `bclLagrangian`, `gradient_bclLagrangian`,
  `bclLagrangian_contDiffAt_two`, `gradient_bclBarrierObj`.
- Block Newton systems & condensation: `condensedNewtonMatrix`,
  `bclReducedSystem_iff_blockSystem`, `IsProxy3x3NewtonStep`,
  `proxy3x3System_iff_condensedSystem`, `condensedSystem_eq_bclBlockSystem_at_yRho`.
- Symmetric quasi-definiteness: `IsSymmetricQuasiDefinite`,
  `isSymmetricQuasiDefinite_iff`, `condensedNewtonMatrix_isSymm`,
  `condensedNewtonMatrix_isSymm_euclideanHessian`,
  `condensedNewtonMatrix_isSymmetricQuasiDefinite`, `schurComplement_posDef`,
  `condensedNewtonMatrix_mulVec_eq_zero_iff`, `condensedNewtonMatrix_isUnit_det`.

## Source correspondence

Formalizes Section 3 (`TeX/Text/approach.tex`, lines 64–114) of
`arXiv:2210.15825v1`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2210_15825

/-! ### 1. BCL Multiplier Map and Barrier Lagrangian Gradient -/

section BCLLagrangian
variable {n m : ℕ}

/-- BCL multiplier estimate $y_k(x) := \hat{y} + \rho^{-1} c(x)$. -/
noncomputable def bclMultiplierEst (ρ : ℝ) (yHat : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  yHat + ρ⁻¹ • c x
theorem bclMultiplierEst_def (ρ : ℝ) (yHat : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    bclMultiplierEst ρ yHat c x = yHat + ρ⁻¹ • c x := rfl
@[simp, grind =] theorem bclMultiplierEst_apply (ρ : ℝ) (yHat : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    bclMultiplierEst ρ yHat c x = yHat + ρ⁻¹ • c x := rfl

/-- Barrier Lagrangian $\mathcal{L}_k(x, y) := f(x) + \mu b(x) + \langle y, c(x) \rangle$. -/
noncomputable def bclLagrangian (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin n → ℝ → WithTop ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  f x + μ * realPart (coordBarrier b) x + ⟪y, c x⟫_ℝ
theorem bclLagrangian_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin n → ℝ → WithTop ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    bclLagrangian f c b μ x y = f x + μ * realPart (coordBarrier b) x + ⟪y, c x⟫_ℝ := rfl
@[simp, grind =] theorem bclLagrangian_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin n → ℝ → WithTop ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    bclLagrangian f c b μ x y = f x + μ * realPart (coordBarrier b) x + ⟪y, c x⟫_ℝ := rfl

/-- Gradient of `x ↦ bclLagrangian f c b μ x y` at `x > 0`. -/
theorem gradient_bclLagrangian {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin n → ℝ → WithTop ℝ} {μ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hc : DifferentiableAt ℝ c x)
    (hb : ∀ i, IsScalarBarrier (b i)) (hx : ∀ i, 0 < x.ofLp i)
    (y : EuclideanSpace ℝ (Fin m)) :
    ∇ (fun z ↦ bclLagrangian f c b μ z y) x =
      ∇ f x + (fderiv ℝ c x).adjoint y + μ • barrierGrad b x := by
  have hf_fd := hasGradientAt_iff_hasFDerivAt.1 hf.hasGradientAt
  have hb_fd : HasFDerivAt (fun z ↦ μ * realPart (coordBarrier b) z)
      (InnerProductSpace.toDual ℝ _ (μ • barrierGrad b x)) x := by
    have h0 := hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_realPart_coordBarrier hb hx)
    rw [← (hasGradientAt_realPart_coordBarrier hb hx).gradient, ← barrierGrad_def] at h0
    simpa [map_smul] using h0.fun_const_smul μ
  have hc_fd : HasFDerivAt (fun z ↦ ⟪y, c z⟫_ℝ)
      (InnerProductSpace.toDual ℝ _ ((fderiv ℝ c x).adjoint y)) x := by
    let hlin : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ y
    have hcomp := hlin.hasFDerivAt.comp x hc.hasFDerivAt
    have hlin_eq : InnerProductSpace.toDual ℝ _ ((fderiv ℝ c x).adjoint y) =
        hlin ∘SL fderiv ℝ c x := by
      ext v
      simp [hlin, ContinuousLinearMap.adjoint_inner_left]
    rw [hlin_eq]
    exact hcomp
  have hsum := (hf_fd.fun_add hb_fd).fun_add hc_fd
  have hL : (InnerProductSpace.toDual ℝ _ (∇ f x) +
      InnerProductSpace.toDual ℝ _ (μ • barrierGrad b x)) +
      InnerProductSpace.toDual ℝ _ ((fderiv ℝ c x).adjoint y) =
      InnerProductSpace.toDual ℝ _ (∇ f x + (fderiv ℝ c x).adjoint y + μ • barrierGrad b x) := by
    rw [← map_add, ← map_add]; congr 1; abel
  rw [hL] at hsum; exact (hasGradientAt_iff_hasFDerivAt.2 hsum).gradient

/-- Local $C^2$ regularity of `z ↦ bclLagrangian f c b μ z y` at `x > 0` when $f$, $c$, and each
scalar barrier $b_i$ are $C^2$ at $x$. -/
theorem bclLagrangian_contDiffAt_two {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin n → ℝ → WithTop ℝ} {μ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hc : ContDiffAt ℝ 2 c x)
    (hb : ∀ i, IsScalarBarrier (b i))
    (hb2 : ∀ i, ContDiffAt ℝ 2 (realPart (b i)) (x.ofLp i))
    (hx : ∀ i, 0 < x.ofLp i) (y : EuclideanSpace ℝ (Fin m)) :
    ContDiffAt ℝ 2 (fun z ↦ bclLagrangian f c b μ z y) x := by
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < z.ofLp i} := by
    have heq : {z : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < z.ofLp i} =
        ⋂ i : Fin n, (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) ⁻¹' Ioi 0 := by
      ext z; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hev : realPart (coordBarrier b) =ᶠ[𝓝 x]
      fun z ↦ ∑ i : Fin n, realPart (b i) (z.ofLp i) := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    exact realPart_coordBarrier_eq_sum hb hz
  have hsum : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, realPart (b i) (z.ofLp i)) x := ContDiffAt.sum fun i _ ↦ by
    let p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    exact ContDiffAt.comp (g := realPart (b i)) x (hb2 i) (p.contDiff (n := 2)).contDiffAt
  have hb_cd : ContDiffAt ℝ 2 (realPart (coordBarrier b)) x :=
    hsum.congr_of_eventuallyEq hev
  have hc_cd : ContDiffAt ℝ 2 (fun z ↦ ⟪y, c z⟫_ℝ) x :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) y).contDiff (n := 2)).contDiffAt.comp
      x hc
  simpa only [bclLagrangian_apply] using (hf.add (contDiffAt_const.mul hb_cd)).add hc_cd

/-- Gradient identity $\nabla_x \psi_{\mathrm{BCL}}(x) = \nabla_x \mathcal{L}_k(x, y_k(x))$
for the BCL barrier objective when $\rho \ne 0$ and $x > 0$. -/
theorem gradient_bclBarrierObj {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin n → ℝ → WithTop ℝ} {ρ μ : ℝ} {yHat : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hρ : ρ ≠ 0) (hf : DifferentiableAt ℝ f x) (hc : DifferentiableAt ℝ c x)
    (hb : ∀ i, IsScalarBarrier (b i)) (hx : ∀ i, 0 < x.ofLp i) :
    ∇ (bclBarrierObj f c b ρ μ yHat) x =
      ∇ (fun z ↦ bclLagrangian f c b μ z (bclMultiplierEst ρ yHat c x)) x := by
  rw [gradient_bclLagrangian hf hc hb hx]
  have hf_fd := hasGradientAt_iff_hasFDerivAt.1 hf.hasGradientAt
  have hshift : DifferentiableAt ℝ (fun z ↦ c z + ρ • yHat) x :=
    hc.add (differentiableAt_const _)
  have hfderiv_shift : fderiv ℝ (fun z ↦ c z + ρ • yHat) x = fderiv ℝ c x :=
    (hc.hasFDerivAt.add_const (ρ • yHat)).fderiv
  have hpen_fd : HasFDerivAt (fun z ↦ (1 / (2 * ρ)) * ‖c z + ρ • yHat‖ ^ 2)
      (InnerProductSpace.toDual ℝ _
        ((fderiv ℝ c x).adjoint (bclMultiplierEst ρ yHat c x))) x := by
    have h0 := (hasGradientAt_iff_hasFDerivAt.1
      (hasGradientAt_half_norm_sq_comp hshift)).fun_const_smul ρ⁻¹
    rw [hfderiv_shift] at h0
    have hfun : (fun z ↦ ρ⁻¹ • ((1 / 2 : ℝ) * ‖c z + ρ • yHat‖ ^ 2)) =
        fun z ↦ (1 / (2 * ρ)) * ‖c z + ρ • yHat‖ ^ 2 := by
      ext z; simp only [smul_eq_mul]; field_simp [hρ]
    rw [hfun] at h0
    have hpen_eq : InnerProductSpace.toDual ℝ _
        ((fderiv ℝ c x).adjoint (bclMultiplierEst ρ yHat c x)) =
        ρ⁻¹ • InnerProductSpace.toDual ℝ _
          ((fderiv ℝ c x).adjoint (c x + ρ • yHat)) := by
      ext v
      simp only [bclMultiplierEst_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      field_simp [hρ]; ring
    rw [hpen_eq]
    exact h0
  have hb_fd : HasFDerivAt (fun z ↦ μ * realPart (coordBarrier b) z)
      (InnerProductSpace.toDual ℝ _ (μ • barrierGrad b x)) x := by
    have h0 := hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_realPart_coordBarrier hb hx)
    rw [← (hasGradientAt_realPart_coordBarrier hb hx).gradient, ← barrierGrad_def] at h0
    simpa [map_smul] using h0.fun_const_smul μ
  have htot := (hf_fd.fun_add hpen_fd).fun_add hb_fd
  have hL : (InnerProductSpace.toDual ℝ _ (∇ f x) +
      InnerProductSpace.toDual ℝ _ ((fderiv ℝ c x).adjoint (bclMultiplierEst ρ yHat c x))) +
      InnerProductSpace.toDual ℝ _ (μ • barrierGrad b x) =
      InnerProductSpace.toDual ℝ _
        (∇ f x + (fderiv ℝ c x).adjoint (bclMultiplierEst ρ yHat c x) + μ • barrierGrad b x) := by
    rw [← map_add, ← map_add]
  rw [hL] at htot; exact (hasGradientAt_iff_hasFDerivAt.2 htot).gradient
end BCLLagrangian

/-! ### 2. Condensed Block Newton Systems (`\eqref{eq:linsys}`) -/

section BlockNewtonSystems
variable {n m : ℕ}

/-- Condensed $2 \times 2$ block Newton matrix
$\begin{bmatrix} H & J^\top \\ J & -\rho I \end{bmatrix}$ (`\eqref{eq:linsys}`). -/
def condensedNewtonMatrix (H : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin m) (Fin n) ℝ)
    (ρ : ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks H Jᵀ J (-ρ • (1 : Matrix (Fin m) (Fin m) ℝ))
theorem condensedNewtonMatrix_def (H : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) :
    condensedNewtonMatrix H J ρ =
      Matrix.fromBlocks H Jᵀ J (-ρ • (1 : Matrix (Fin m) (Fin m) ℝ)) := rfl

private lemma condensedNewtonMatrix_mulVec_elim (H : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) (dx : Fin n → ℝ) (dy : Fin m → ℝ) :
    condensedNewtonMatrix H J ρ *ᵥ Sum.elim dx dy =
      Sum.elim (H *ᵥ dx + Jᵀ *ᵥ dy) (J *ᵥ dx - ρ • dy) := by
  rw [condensedNewtonMatrix_def, fromBlocks_mulVec]
  ext s
  rcases s with i | j
  · simp
  · simp [neg_mulVec, smul_mulVec, sub_eq_add_neg]

/-- Equivalence between the reduced BCL Newton system $(H + \rho^{-1} J^\top J)\delta x = -g$
and the $2 \times 2$ block system
$\begin{bmatrix} H & J^\top \\ J & -\rho I \end{bmatrix}
\begin{bmatrix} \delta x \\ \delta y \end{bmatrix} = -\begin{bmatrix} g \\ 0 \end{bmatrix}$
for $\rho \ne 0$. -/
theorem bclReducedSystem_iff_blockSystem (H : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (g : Fin n → ℝ) (dx : Fin n → ℝ) :
    (H + ρ⁻¹ • (Jᵀ * J)) *ᵥ dx = -g ↔
      ∃ dy : Fin m → ℝ, condensedNewtonMatrix H J ρ *ᵥ Sum.elim dx dy = -Sum.elim g 0 := by
  rw [add_mulVec, smul_mulVec, ← mulVec_mulVec]
  refine ⟨fun h ↦ ⟨ρ⁻¹ • (J *ᵥ dx), ?_⟩, fun ⟨dy, hsys⟩ ↦ ?_⟩
  · rw [condensedNewtonMatrix_mulVec_elim]
    ext s
    rcases s with i | j
    · simp only [Sum.elim_inl, Pi.neg_apply]
      have hi := congr_fun h i
      simpa [mulVec_smul] using hi
    · simp only [Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
        Pi.zero_apply, neg_zero]
      have hmul : ρ * (ρ⁻¹ * (J *ᵥ dx) j) = (J *ᵥ dx) j := by
        rw [← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
      linarith
  · rw [condensedNewtonMatrix_mulVec_elim] at hsys
    have hdy : dy = ρ⁻¹ • (J *ᵥ dx) := by
      ext j
      have hj := congr_fun hsys (Sum.inr j)
      simp only [Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
        Pi.zero_apply, neg_zero] at hj
      have : ρ * dy j = (J *ᵥ dx) j := by linarith
      calc dy j = ρ⁻¹ * (ρ * dy j) := by field_simp [hρ]
        _ = ρ⁻¹ * (J *ᵥ dx) j := by rw [this]
    ext i
    have hi := congr_fun hsys (Sum.inl i)
    simp only [Sum.elim_inl, Pi.add_apply, Pi.neg_apply] at hi
    rw [hdy, mulVec_smul] at hi
    simpa using hi

/-- The $3 \times 3$ Newton linear system for the regularized barrier subproblem
`\eqref{eq:PproxyBarrier}` (`TeX/Text/approach.tex`, eq. (84)). -/
def IsProxy3x3NewtonStep (H : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin m) (Fin n) ℝ)
    (ρ : ℝ) (g : Fin n → ℝ) (lam y cVal yHat : Fin m → ℝ) (dx : Fin n → ℝ)
    (dlam dy : Fin m → ℝ) : Prop :=
  H *ᵥ dx + Jᵀ *ᵥ dy = -g ∧
    ρ • dlam - ρ • dy = -(ρ • (lam - y)) ∧
    J *ᵥ dx - ρ • dlam = -(cVal + ρ • (yHat - lam))
theorem isProxy3x3NewtonStep_def (H : Matrix (Fin n) (Fin n) ℝ) (J : Matrix (Fin m) (Fin n) ℝ)
    (ρ : ℝ) (g : Fin n → ℝ) (lam y cVal yHat : Fin m → ℝ) (dx : Fin n → ℝ)
    (dlam dy : Fin m → ℝ) :
    IsProxy3x3NewtonStep H J ρ g lam y cVal yHat dx dlam dy =
      (H *ᵥ dx + Jᵀ *ᵥ dy = -g ∧
        ρ • dlam - ρ • dy = -(ρ • (lam - y)) ∧
        J *ᵥ dx - ρ • dlam = -(cVal + ρ • (yHat - lam))) := rfl

/-- Condensation equivalence (`\eqref{eq:linsys}`): for $\rho \ne 0$, solving the $3 \times 3$
Newton system for $(\delta x, \delta\lambda, \delta y)$ is equivalent to solving the condensed
$2 \times 2$ block system for $(\delta x, \delta y)$ with
$\delta\lambda = \delta y - (\lambda - y)$. -/
theorem proxy3x3System_iff_condensedSystem (H : Matrix (Fin n) (Fin n) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (g : Fin n → ℝ)
    (lam y cVal yHat : Fin m → ℝ) (dx : Fin n → ℝ) (dy : Fin m → ℝ) :
    (∃ dlam : Fin m → ℝ, IsProxy3x3NewtonStep H J ρ g lam y cVal yHat dx dlam dy) ↔
      condensedNewtonMatrix H J ρ *ᵥ Sum.elim dx dy =
        -Sum.elim g (cVal + ρ • (yHat - y)) := by
  rw [condensedNewtonMatrix_mulVec_elim]
  refine ⟨fun ⟨dlam, h1, h2, h3⟩ ↦ ?_, fun hcond ↦ ⟨dy - (lam - y), ?_, ?_, ?_⟩⟩
  · have hdlam : dlam = dy - (lam - y) := by
      ext j
      have hj := congr_fun h2 j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hj
      have hmul : ρ * (dlam j - (dy j - (lam j - y j))) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hρ)
    ext s
    rcases s with i | j
    · simpa using congr_fun h1 i
    · have hj3 := congr_fun h3 j
      rw [hdlam] at hj3
      simp only [Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
        Pi.add_apply] at hj3 ⊢
      linarith
  · ext i; simpa using congr_fun hcond (Sum.inl i)
  · ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]; ring
  · ext j
    have hj := congr_fun hcond (Sum.inr j)
    simp only [Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
      Pi.add_apply] at hj ⊢
    linarith

/-- Hidden-constraint specialization: at $y = \hat{y} + \rho^{-1} c(x)$ ($\rho \ne 0$), the
condensed system `\eqref{eq:linsys}` has zero bottom right-hand side and matches the BCL block
system. -/
theorem condensedSystem_eq_bclBlockSystem_at_yRho {ρ : ℝ} (hρ : ρ ≠ 0)
    (cVal yHat : Fin m → ℝ) :
    cVal + ρ • (yHat - (yHat + ρ⁻¹ • cVal)) = 0 := by
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
  have hmul : ρ * (ρ⁻¹ * cVal j) = cVal j := by rw [← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
  linarith
end BlockNewtonSystems

/-! ### 3. Symmetric Quasi-Definiteness and Nonsingularity -/

section QuasiDefinite
variable {n m : ℕ}

/-- Symmetric quasi-definiteness of a `(n + m) × (n + m)` block matrix `M`: `M` is symmetric,
its `(1,1)` block is positive definite, and its negated `(2,2)` block is positive definite
(`TeX/Text/approach.tex`, line 114; Vanderbei 1995). -/
def IsSymmetricQuasiDefinite (M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) : Prop :=
  M.IsSymm ∧ M.toBlocks₁₁.PosDef ∧ (-M.toBlocks₂₂).PosDef
theorem isSymmetricQuasiDefinite_def (M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) :
    IsSymmetricQuasiDefinite M = (M.IsSymm ∧ M.toBlocks₁₁.PosDef ∧ (-M.toBlocks₂₂).PosDef) := rfl
@[simp, grind =] theorem isSymmetricQuasiDefinite_iff
    {M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ} :
    IsSymmetricQuasiDefinite M ↔ M.IsSymm ∧ M.toBlocks₁₁.PosDef ∧ (-M.toBlocks₂₂).PosDef :=
  Iff.rfl

/-- Symmetry of `condensedNewtonMatrix H J ρ` when `H` is symmetric. -/
theorem condensedNewtonMatrix_isSymm {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (J : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ) :
    (condensedNewtonMatrix H J ρ).IsSymm := by
  rw [condensedNewtonMatrix_def, IsSymm, fromBlocks_transpose, transpose_transpose, hH.eq,
    transpose_smul, transpose_one]

/-- Symmetry of `condensedNewtonMatrix` instantiated with the exact Hessian
$\nabla_{xx}^2 \mathcal{L}_k(x, y)$ (`TeX/Text/approach.tex`, line 70) when $f$, $c$, and each
scalar barrier $b_i$ are $C^2$ at $x > 0$. -/
theorem condensedNewtonMatrix_isSymm_euclideanHessian {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin n → ℝ → WithTop ℝ} {μ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hc : ContDiffAt ℝ 2 c x)
    (hb : ∀ i, IsScalarBarrier (b i))
    (hb2 : ∀ i, ContDiffAt ℝ 2 (realPart (b i)) (x.ofLp i))
    (hx : ∀ i, 0 < x.ofLp i) (y : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) :
    (condensedNewtonMatrix
      (CalculusMatrix.euclideanHessianMat (fun z ↦ bclLagrangian f c b μ z y) x)
      (euclideanJacobian c x) ρ).IsSymm :=
  condensedNewtonMatrix_isSymm
    (CalculusMatrix.isSymm_euclideanHessianMat
      (bclLagrangian_contDiffAt_two hf hc hb hb2 hx y))
    (euclideanJacobian c x) ρ

/-- Symmetric quasi-definiteness of `condensedNewtonMatrix H J ρ` when `H` is positive definite
and $\rho > 0$. -/
theorem condensedNewtonMatrix_isSymmetricQuasiDefinite {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (J : Matrix (Fin m) (Fin n) ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsSymmetricQuasiDefinite (condensedNewtonMatrix H J ρ) := by
  refine ⟨condensedNewtonMatrix_isSymm hH.isHermitian J ρ, ?_, ?_⟩
  · rw [condensedNewtonMatrix_def, toBlocks_fromBlocks₁₁]
    exact hH
  · rw [condensedNewtonMatrix_def, toBlocks_fromBlocks₂₂, neg_smul, neg_neg]
    exact Matrix.PosDef.one.smul hρ

/-- Positive definiteness of the Schur complement $H + \rho^{-1} J^\top J$ when `H` is positive
definite and $\rho > 0$. -/
theorem schurComplement_posDef {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (J : Matrix (Fin m) (Fin n) ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (H + ρ⁻¹ • (Jᵀ * J)).PosDef := by
  have hJtJ : (Jᵀ * J).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self J
  exact hH.add_posSemidef (hJtJ.smul (inv_nonneg.2 hρ.le))

/-- Nonsingularity (trivial kernel) of `condensedNewtonMatrix H J ρ` when `H` is positive definite
and $\rho > 0$. -/
theorem condensedNewtonMatrix_mulVec_eq_zero_iff {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (J : Matrix (Fin m) (Fin n) ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (w : Fin n ⊕ Fin m → ℝ) :
    condensedNewtonMatrix H J ρ *ᵥ w = 0 ↔ w = 0 := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ by simp [hw]⟩
  have hw_elim : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by
    ext s; rcases s with i | j <;> rfl
  rw [← hw_elim] at hw
  have hsys : condensedNewtonMatrix H J ρ *ᵥ Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) =
      -Sum.elim (0 : Fin n → ℝ) 0 := by simpa using hw
  have hschur : (H + ρ⁻¹ • (Jᵀ * J)) *ᵥ (w ∘ Sum.inl) = -(0 : Fin n → ℝ) :=
    (bclReducedSystem_iff_blockSystem H J hρ.ne' 0 (w ∘ Sum.inl)).2 ⟨w ∘ Sum.inr, hsys⟩
  have hu0 : w ∘ Sum.inl = 0 :=
    (schurComplement_posDef hH J hρ).mulVec_injective (by simpa using hschur)
  rw [condensedNewtonMatrix_mulVec_elim, hu0] at hw
  have hv0 : w ∘ Sum.inr = 0 := by
    ext j
    have hj := congr_fun hw (Sum.inr j)
    simp only [Sum.elim_inr, mulVec_zero, zero_sub, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, neg_eq_zero] at hj
    exact (mul_eq_zero.1 hj).resolve_left hρ.ne'
  ext s
  rcases s with i | j
  · exact congr_fun hu0 i
  · exact congr_fun hv0 j

/-- Invertibility (unit determinant) of `condensedNewtonMatrix H J ρ` when `H` is positive
definite and $\rho > 0$. -/
theorem condensedNewtonMatrix_isUnit_det {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (J : Matrix (Fin m) (Fin n) ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsUnit (condensedNewtonMatrix H J ρ).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨w, hw_ne, hw_mul⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := condensedNewtonMatrix H J ρ)).2 hdet
  exact hw_ne ((condensedNewtonMatrix_mulVec_eq_zero_iff hH J hρ w).1 hw_mul)
end QuasiDefinite

end Papers.arxiv_2210_15825
